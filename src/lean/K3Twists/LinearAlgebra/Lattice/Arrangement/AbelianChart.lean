/-
Copyright (c) 2026 Chris Dare. All rights reserved.
Released under the MIT license.
-/
import K3Twists.Analysis.Convex.StarRescale
import K3Twists.LinearAlgebra.BilinearForm.NullCone
import K3Twists.LinearAlgebra.Lattice.Arrangement.Projection
import K3Twists.LinearAlgebra.Lattice.Mukai.PeriodRecovery

/-!
# The closure of the period domain of signature `(2, ρ)` in an affine chart

Let `N` be a real quadratic space of signature `(2, ρ)`, `ρ ≥ 1`. A central charge
`Ω = a + i b ∈ N_ℂ` acts on classes by `Z_Ω(v) = (a, v) + i (b, v)`. For an abelian surface `A`
with Picard number `ρ`, Bridgeland's theorem (arXiv:math/0307164, Theorem 15.2) identifies the
stability conditions of the distinguished component modulo `ℂ` with the open set
`U⁺ = 𝒫⁺/ℂ*` of the projective space of charges, where `𝒫⁺` is a component of the charges whose
real and imaginary parts span a positive plane; and every semirigid object is stable at every
stability condition, with mass `‖Z_Ω(v)‖` (Huybrechts–Macrì–Stellari, arXiv:math/0608430,
Corollary 2.10). This file is the linear algebra and topology of the resulting mass closure.

## The model and the chart

Take `N = ℂ × ℝ^ρ` with `((x, y), (x', y')) = Re(x̄ x') - Σ y_j y'_j` (`form`): the first factor
is a positive plane `P₀` and the second its negative definite orthogonal complement. For a chart
point `p = (z, u) ∈ ℂ × ℂ^ρ` the charge is

  `charge p (x, y) = (x + z x̄)/2 - Σ u_j y_j`,

the charge of `Ω = ((1 + z)/2, i(1 - z)/2, u)`, whose real and imaginary parts are `reVec p` and
`imVec p` (`re_charge`, `im_charge`). Every charge `Ω` with `w₂ = ζ₁ - i ζ₂ ≠ 0` is `w₂` times
the charge of the chart point `(w₁/w₂, η/w₂)`, `w₁ = ζ₁ + i ζ₂`, and the pairings of
`Ω = ((1 + z)/2, i(1 - z)/2, u)` are

  `(Ω, Ω̄) = (1 + ‖z‖²)/2 - Σ ‖u_j‖²`,  `(Ω, Ω) = z - Σ u_j²`

(`periodA_eq`, `periodC_eq`). A pair spans a positive semidefinite space iff `(Ω, Ω̄) ≥ ‖(Ω, Ω)‖`
and a positive plane iff the inequality is strict (`nonneg_of_norm_periodC_le`,
`isPosPlane_of_norm_periodC_lt`). The orientation of the plane against `P₀` is
`(1 - ‖z‖²)/4`. So the chart image of `U⁺` is the open set

  `U = {‖z‖ < 1, ‖z - Σ u_j²‖ < (1 + ‖z‖²)/2 - Σ ‖u_j‖²}`

(`mem_chartDomain_iff`), and the closure `M` of the frames (`chartClosure`) is the same set with
both inequalities weak.

## The closed ball

* `smul_mem_chartDomain`: the chart closure `M` is strictly star-shaped about the origin,
  `s • M ⊆ U` for `0 ≤ s < 1`. The proof is one estimate:
  `‖sz - s²S‖ ≤ s(‖z - S‖ + (1 - s)‖S‖)` and `‖S‖ ≤ Σ ‖u_j‖²` for `S = Σ u_j²`, then
  `s(1 + r²) < 1 + s²r²` for `r = ‖z‖ ≤ 1`.
* `isCompact_chartClosure`, `interior_chartClosure`, `closure_chartDomain`: `M` is compact,
  its interior is `U` and it is the closure of `U`.
* `exists_homeomorph_chartClosure`: **`M` is a closed ball of real dimension `2ρ + 2`**, with
  `U` its interior (`exists_homeomorph_euclidean_of_smul_subset_interior`).

## Masses determine the point

* `Mukai.exists_circle_of_forall_norm_eq`: if `‖Z' v‖ = c ‖Z v‖` for every `v`, then
  `Z' = c a Z` or `Z' = c a Z̄` with `‖a‖ = 1`, for any real-linear charges; the library's
  `Mukai.exists_circle_of_norm_eq` is the case of a surjective `Z`. `forall_norm_eq_iff`: the
  period forms `‖Z‖²` and `‖Z'‖²` agree iff `Z' ∈ U(1) Z ∪ U(1) Z̄`.
* `eq_of_forall_norm_eq`: two points of `M` whose charges have proportional moduli are equal.
  The case `Z' = c a Z̄` forces `‖z‖ = 1`, where every point of `M` has `u = z ū`
  (`eq_mul_conj_of_mem_chartClosure`).
* `Mukai.DeterminesForm B I`: a symmetric bilinear form vanishing on `I` is a multiple of `B`.
  The null cone of a form with a hyperbolic pair determines it
  (`determinesForm_of_subset`, from `LinearMap.BilinForm.exists_eq_smul_of_isotropic`).
* `eq_of_norm_eq_on`: if `I` determines the form and the moduli are proportional on `I`, the
  points are equal. The difference of the two period forms vanishes on `I`, so it is a multiple
  of the form, and the multiple is zero by `LinearMap.BilinForm.eq_zero_of_sub_eq_smul`.

## The mass profile

For a family of classes `cls : Obj → N` and a finite set `F` of objects whose classes span `N`,
the normalized profile `profile cls F p E = ‖charge p (cls E)‖ / Σ_{E' ∈ F} ‖charge p (cls E')‖`
is continuous (`continuous_profile`). If the classes determine the form, it is injective on `M`
(`injOn_profile`), so a closed embedding of `M` (`isClosedEmbedding_profile`) whose image is the
closure of the image of `U` (`image_profile_chartClosure`).
-/

open Metric Set Filter Topology Module ComplexConjugate Pointwise

namespace Mukai

section Circle

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- **The charge from its modulus, in every rank.** If `‖Z' x‖ = c ‖Z x‖` for every `x`, with
`c > 0`, there is `a` on the unit circle with `Z' = c a Z` or `Z' = c a Z̄`. For a surjective `Z`
this is `Mukai.exists_circle_of_norm_eq`; otherwise all values of `Z` lie on one real line. -/
theorem exists_circle_of_forall_norm_eq {Z Z' : V →ₗ[ℝ] ℂ} {c : ℝ} (hc : 0 < c)
    (h : ∀ x, ‖Z' x‖ = c * ‖Z x‖) :
    ∃ a : Circle, (∀ x, Z' x = c * a * Z x) ∨ ∀ x, Z' x = c * a * conj (Z x) := by
  by_cases hZ : Function.Surjective Z
  · exact exists_circle_of_norm_eq hZ hc h
  by_cases h0 : ∀ x, Z x = 0
  · refine ⟨1, Or.inl fun x => ?_⟩
    have : ‖Z' x‖ = 0 := by rw [h, h0, norm_zero, mul_zero]
    rw [norm_eq_zero.1 this, h0, mul_zero]
  push Not at h0
  obtain ⟨x₀, hx₀⟩ := h0
  set p := Z x₀ with hp
  -- every value of `Z` is a real multiple of `p`
  have hreal : ∀ x, (Z x / p).im = 0 := by
    intro x
    by_contra hd
    apply hZ
    intro t
    set w := Z x / p
    set β := (t / p).im / w.im
    set α := (t / p).re - β * w.re
    refine ⟨α • x₀ + β • x, ?_⟩
    have hw : Z x = w * p := by rw [div_mul_cancel₀ _ hx₀]
    have ht : t = t / p * p := by rw [div_mul_cancel₀ _ hx₀]
    rw [map_add, map_smul, map_smul, Complex.real_smul, Complex.real_smul, ← hp, hw, ht,
      ← mul_assoc, ← add_mul]
    congr 1
    apply Complex.ext
    · simp only [Complex.add_re, Complex.ofReal_re, Complex.ofReal_im, Complex.mul_re, zero_mul,
        sub_zero, α, β]
      ring
    · simp only [Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, Complex.mul_im, zero_mul,
        add_zero, zero_add, β]
      field_simp
  set r : V → ℝ := fun x => (Z x / p).re
  have hZr : ∀ x, Z x = r x * p := fun x => by
    have : Z x / p = r x := Complex.ext (by simp [r]) (by simp [hreal x])
    rw [← this, div_mul_cancel₀ _ hx₀]
  have hZ'r : ∀ x, Z' x = r x * Z' x₀ := by
    intro x
    have hk : Z (x - r x • x₀) = 0 := by
      rw [map_sub, map_smul, Complex.real_smul, ← hp, hZr x, sub_self]
    have : ‖Z' (x - r x • x₀)‖ = 0 := by rw [h, hk, norm_zero, mul_zero]
    rw [norm_eq_zero, map_sub, map_smul, Complex.real_smul, sub_eq_zero] at this
    exact this
  have hp0 : ‖p‖ ≠ 0 := norm_ne_zero_iff.2 hx₀
  have hna : ‖Z' x₀ / (c * p)‖ = 1 := by
    rw [norm_div, h, norm_mul, Complex.norm_real, Real.norm_of_nonneg hc.le, ← hp,
      div_self (mul_ne_zero hc.ne' hp0)]
  refine ⟨⟨Z' x₀ / (c * p), mem_sphere_zero_iff_norm.2 hna⟩, Or.inl fun x => ?_⟩
  change Z' x = c * (Z' x₀ / (c * p)) * Z x
  rw [hZ'r x, hZr x]
  have hc' : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hc.ne'
  field_simp

/-- **Equal period forms.** Two real-linear charges have the same modulus everywhere iff they
differ by a rotation or a rotation after conjugation: `q_Ω = q_Ω'` iff
`Ω' ∈ U(1) Ω ∪ U(1) Ω̄`. -/
theorem forall_norm_eq_iff {Z Z' : V →ₗ[ℝ] ℂ} :
    (∀ x, ‖Z' x‖ = ‖Z x‖) ↔
      ∃ a : Circle, (∀ x, Z' x = a * Z x) ∨ ∀ x, Z' x = a * conj (Z x) := by
  constructor
  · intro h
    obtain ⟨a, ha⟩ := exists_circle_of_forall_norm_eq (Z := Z) (Z' := Z') one_pos (c := 1)
      fun x => by rw [h, one_mul]
    exact ⟨a, by simpa using ha⟩
  · rintro ⟨a, ha | ha⟩ x
    · rw [ha, norm_mul, Circle.norm_coe, one_mul]
    · rw [ha, norm_mul, Circle.norm_coe, one_mul, Complex.norm_conj]

/-- `I` **determines the form** `B`: every symmetric bilinear form vanishing on the squares of the
vectors of `I` is a multiple of `B`. -/
def DeterminesForm (B : LinearMap.BilinForm ℝ V) (I : Set V) : Prop :=
  ∀ β : LinearMap.BilinForm ℝ V, (∀ x y, β x y = β y x) → (∀ v ∈ I, β v v = 0) →
    ∃ γ : ℝ, β = γ • B

/-- A set containing the null cone of a symmetric form with a hyperbolic pair determines it. -/
theorem determinesForm_of_subset {B : LinearMap.BilinForm ℝ V} (hB : ∀ x y, B x y = B y x)
    {e f : V} (he : B e e = 0) (hf : B f f = 0) (hef : B e f ≠ 0) {I : Set V}
    (hI : {v | B v v = 0} ⊆ I) : DeterminesForm B I := fun β hβ hv =>
  LinearMap.BilinForm.exists_eq_smul_of_isotropic B β hB hβ he hf hef fun x hx =>
    hv x (hI hx)

end Circle

/-- The squared modulus `‖Z(x)‖²` of a charge with real and imaginary parts `B(a, ·)` and
`B(b, ·)`, as the bilinear form `B(a, x) B(a, y) + B(b, x) B(b, y)`. -/
def periodBilin {V : Type*} [AddCommGroup V] [Module ℝ V] (B : LinearMap.BilinForm ℝ V)
    (a b : V) : LinearMap.BilinForm ℝ V :=
  LinearMap.smulRight (B a) (B a) + LinearMap.smulRight (B b) (B b)

@[simp]
theorem periodBilin_apply {V : Type*} [AddCommGroup V] [Module ℝ V]
    (B : LinearMap.BilinForm ℝ V) (a b x y : V) :
    periodBilin B a b x y = B a x * B a y + B b x * B b y := by
  simp [periodBilin]

namespace AbelianChart

variable {ρ : ℕ}

/-! ### The model space and its charges -/

/-- The quadratic space `ℂ × ℝ^ρ` of signature `(2, ρ)`:
`((x, y), (x', y')) = Re x Re x' + Im x Im x' - Σ y_j y'_j`. -/
noncomputable def form (ρ : ℕ) : LinearMap.BilinForm ℝ (ℂ × (Fin ρ → ℝ)) :=
  LinearMap.mk₂ ℝ (fun v w => v.1.re * w.1.re + v.1.im * w.1.im - ∑ j, v.2 j * w.2 j)
    (fun v v' w => by simp only [Prod.fst_add, Prod.snd_add, Complex.add_re, Complex.add_im,
        Pi.add_apply, add_mul, Finset.sum_add_distrib]; ring)
    (fun r v w => by simp only [Prod.smul_fst, Prod.smul_snd, Complex.smul_re, Complex.smul_im,
        Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum]; ring_nf)
    (fun v w w' => by simp only [Prod.fst_add, Prod.snd_add, Complex.add_re, Complex.add_im,
        Pi.add_apply, mul_add, Finset.sum_add_distrib]; ring)
    (fun r v w => by simp only [Prod.smul_fst, Prod.smul_snd, Complex.smul_re, Complex.smul_im,
        Pi.smul_apply, smul_eq_mul, mul_left_comm _ r, ← Finset.mul_sum]; ring_nf)

@[simp]
theorem form_apply (v w : ℂ × (Fin ρ → ℝ)) :
    form ρ v w = v.1.re * w.1.re + v.1.im * w.1.im - ∑ j, v.2 j * w.2 j := rfl

theorem form_comm (v w : ℂ × (Fin ρ → ℝ)) : form ρ v w = form ρ w v := by
  simp only [form_apply]; rw [Finset.sum_congr rfl fun j _ => mul_comm (v.2 j) (w.2 j)]; ring

/-- The model form is nondegenerate. -/
theorem form_nondegenerate (v : ℂ × (Fin ρ → ℝ)) (hv : ∀ w, form ρ v w = 0) : v = 0 := by
  have h1 := hv (1, 0)
  have h2 := hv (Complex.I, 0)
  simp only [form_apply, Complex.one_re, Complex.one_im, Pi.zero_apply, mul_zero,
    Finset.sum_const_zero, sub_zero, mul_one, add_zero, Complex.I_re, Complex.I_im,
    zero_add] at h1 h2
  have h3 : ∀ j, v.2 j = 0 := fun j => by
    have := hv (0, Pi.single j 1)
    simpa [form_apply, Pi.single_apply] using this
  exact Prod.ext (Complex.ext (by simpa using h1) (by simpa using h2)) (funext h3)

/-- For `ρ ≥ 1` the model form takes a negative value. -/
theorem form_neg (hρ : 0 < ρ) : form ρ (0, Pi.single ⟨0, hρ⟩ 1) (0, Pi.single ⟨0, hρ⟩ 1) < 0 := by
  simp [form_apply, Pi.single_apply]

/-- For `ρ ≥ 1` the model form has a hyperbolic pair `(1, ±e₀)`. -/
theorem form_hyperbolic (hρ : 0 < ρ) :
    form ρ (1, Pi.single ⟨0, hρ⟩ 1) (1, Pi.single ⟨0, hρ⟩ 1) = 0 ∧
      form ρ (1, -Pi.single ⟨0, hρ⟩ 1) (1, -Pi.single ⟨0, hρ⟩ 1) = 0 ∧
      form ρ (1, Pi.single ⟨0, hρ⟩ 1) (1, -Pi.single ⟨0, hρ⟩ 1) ≠ 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> simp [form_apply, Pi.single_apply]

/-- The charge of the chart point `p = (z, u)`: `(x, y) ↦ (x + z x̄)/2 - Σ u_j y_j`. -/
noncomputable def charge (p : ℂ × (Fin ρ → ℂ)) : (ℂ × (Fin ρ → ℝ)) →ₗ[ℝ] ℂ where
  toFun v := (v.1 + p.1 * conj v.1) / 2 - ∑ j, p.2 j * v.2 j
  map_add' v w := by
    simp only [Prod.fst_add, Prod.snd_add, map_add, Pi.add_apply, Complex.ofReal_add, mul_add,
      Finset.sum_add_distrib]
    ring
  map_smul' r v := by
    simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, Complex.real_smul, map_mul,
      Complex.conj_ofReal, smul_eq_mul, Complex.ofReal_mul, RingHom.id_apply,
      mul_left_comm _ (r : ℂ), ← Finset.mul_sum]
    ring

@[simp]
theorem charge_apply (p : ℂ × (Fin ρ → ℂ)) (v : ℂ × (Fin ρ → ℝ)) :
    charge p v = (v.1 + p.1 * conj v.1) / 2 - ∑ j, p.2 j * v.2 j := rfl

/-- The real part of the charge `Ω = ((1 + z)/2, i(1 - z)/2, u)`. -/
noncomputable def reVec (p : ℂ × (Fin ρ → ℂ)) : ℂ × (Fin ρ → ℝ) :=
  ((1 + p.1) / 2, fun j => (p.2 j).re)

/-- The imaginary part of the charge `Ω = ((1 + z)/2, i(1 - z)/2, u)`. -/
noncomputable def imVec (p : ℂ × (Fin ρ → ℂ)) : ℂ × (Fin ρ → ℝ) :=
  (Complex.I * (1 - p.1) / 2, fun j => (p.2 j).im)

theorem re_charge (p : ℂ × (Fin ρ → ℂ)) (v : ℂ × (Fin ρ → ℝ)) :
    (charge p v).re = form ρ (reVec p) v := by
  simp only [charge_apply, form_apply, reVec, Complex.sub_re, Complex.div_ofNat_re,
    Complex.add_re, Complex.mul_re, Complex.conj_re, Complex.conj_im, Complex.re_sum,
    Complex.ofReal_re, Complex.ofReal_im, Complex.div_ofNat_im, Complex.add_im, Complex.one_re,
    Complex.one_im]
  ring_nf

theorem im_charge (p : ℂ × (Fin ρ → ℂ)) (v : ℂ × (Fin ρ → ℝ)) :
    (charge p v).im = form ρ (imVec p) v := by
  simp only [charge_apply, form_apply, imVec, Complex.sub_im, Complex.div_ofNat_im,
    Complex.add_im, Complex.mul_im, Complex.conj_re, Complex.conj_im, Complex.im_sum,
    Complex.ofReal_re, Complex.ofReal_im, Complex.div_ofNat_re, Complex.mul_re, Complex.sub_re,
    Complex.sub_im, Complex.one_re, Complex.one_im, Complex.I_re, Complex.I_im]
  ring_nf

theorem charge_eq_form (p : ℂ × (Fin ρ → ℂ)) (v : ℂ × (Fin ρ → ℝ)) :
    charge p v = form ρ (reVec p) v + form ρ (imVec p) v * Complex.I := by
  apply Complex.ext
  · rw [re_charge]; simp
  · rw [im_charge]; simp

theorem sq_norm_charge (p : ℂ × (Fin ρ → ℂ)) (v : ℂ × (Fin ρ → ℝ)) :
    ‖charge p v‖ ^ 2 = form ρ (reVec p) v ^ 2 + form ρ (imVec p) v ^ 2 := by
  rw [charge_eq_form, Complex.sq_norm, Complex.normSq_add_mul_I]

/-- `(Ω, Ω̄) = (1 + ‖z‖²)/2 - Σ ‖u_j‖²`. -/
theorem periodA_eq (p : ℂ × (Fin ρ → ℂ)) :
    periodA (form ρ) (reVec p) (imVec p) = (1 + ‖p.1‖ ^ 2) / 2 - ∑ j, ‖p.2 j‖ ^ 2 := by
  simp only [periodA, form_apply, reVec, imVec, Complex.sq_norm, Complex.normSq_apply,
    Complex.div_ofNat_re, Complex.div_ofNat_im, Complex.add_re, Complex.add_im, Complex.mul_re,
    Complex.mul_im, Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im, Complex.I_re,
    Complex.I_im]
  rw [Finset.sum_add_distrib]
  ring

/-- `(Ω, Ω) = z - Σ u_j²`. -/
theorem periodC_eq (p : ℂ × (Fin ρ → ℂ)) :
    periodC (form ρ) (reVec p) (imVec p) = p.1 - ∑ j, p.2 j ^ 2 := by
  apply Complex.ext
  · simp only [periodC, form_apply, reVec, imVec, Complex.div_ofNat_re, Complex.div_ofNat_im,
      Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.sub_re,
      Complex.sub_im, Complex.one_re, Complex.one_im, Complex.I_re, Complex.I_im, Complex.re_sum,
      sq]
    rw [Finset.sum_sub_distrib]
    ring
  · simp only [periodC, form_apply, reVec, imVec, Complex.div_ofNat_re, Complex.div_ofNat_im,
      Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.sub_re,
      Complex.sub_im, Complex.one_re, Complex.one_im, Complex.I_re, Complex.I_im, Complex.im_sum,
      sq]
    rw [Finset.sum_add_distrib, Finset.sum_congr rfl fun x _ => mul_comm (p.2 x).im (p.2 x).re]
    ring

end AbelianChart

/-! ### Positive semidefinite pairs from the two pairings -/

section Pairs

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- **A pair with `(Ω, Ω̄) ≥ ‖(Ω, Ω)‖` spans a positive semidefinite space.** -/
theorem nonneg_of_norm_periodC_le {B : LinearMap.BilinForm ℝ V} (hB : ∀ x y, B x y = B y x)
    {Ω₁ Ω₂ : V} (h : ‖periodC B Ω₁ Ω₂‖ ≤ periodA B Ω₁ Ω₂) (s t : ℝ) :
    0 ≤ B (s • Ω₁ + t • Ω₂) (s • Ω₁ + t • Ω₂) := by
  have hA : 0 ≤ periodA B Ω₁ Ω₂ := (norm_nonneg _).trans h
  have h2 := (sq_le_sq₀ (norm_nonneg _) hA).2 h
  rw [Complex.sq_norm, Complex.normSq_apply] at h2
  simp only [periodC, periodA] at h2 hA
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
    hB Ω₂ Ω₁]
  have hdet : B Ω₁ Ω₂ ^ 2 ≤ B Ω₁ Ω₁ * B Ω₂ Ω₂ := by nlinarith
  have h11 : 0 ≤ B Ω₁ Ω₁ := by nlinarith [sq_nonneg (B Ω₁ Ω₂)]
  have h22 : 0 ≤ B Ω₂ Ω₂ := by nlinarith [sq_nonneg (B Ω₁ Ω₂)]
  -- `B₁₁ Q(s Ω₁ + t Ω₂) = (s B₁₁ + t B₁₂)² + t² (B₁₁ B₂₂ - B₁₂²)`
  have key : B Ω₁ Ω₁ * (s * (s * B Ω₁ Ω₁ + t * B Ω₁ Ω₂) + t * (s * B Ω₁ Ω₂ + t * B Ω₂ Ω₂)) =
      (s * B Ω₁ Ω₁ + t * B Ω₁ Ω₂) ^ 2 + t ^ 2 * (B Ω₁ Ω₁ * B Ω₂ Ω₂ - B Ω₁ Ω₂ ^ 2) := by ring
  rcases h11.lt_or_eq with h11 | h11
  · have hpos : 0 ≤ B Ω₁ Ω₁ * (s * (s * B Ω₁ Ω₁ + t * B Ω₁ Ω₂) +
        t * (s * B Ω₁ Ω₂ + t * B Ω₂ Ω₂)) := by
      rw [key]; nlinarith [sq_nonneg (s * B Ω₁ Ω₁ + t * B Ω₁ Ω₂), sq_nonneg t]
    exact nonneg_of_mul_nonneg_right hpos h11
  · have h12 : B Ω₁ Ω₂ = 0 := by
      rw [← h11, zero_mul] at hdet; exact pow_eq_zero_iff (two_ne_zero) |>.1 (le_antisymm hdet
        (sq_nonneg _))
    rw [← h11, h12]
    nlinarith [mul_nonneg h22 (sq_nonneg t)]

/-- **A pair with `(Ω, Ω̄) > ‖(Ω, Ω)‖` spans a positive plane**, the converse of
`Mukai.norm_periodC_lt`. -/
theorem isPosPlane_of_norm_periodC_lt {B : LinearMap.BilinForm ℝ V} (hB : ∀ x y, B x y = B y x)
    {Ω₁ Ω₂ : V} (h : ‖periodC B Ω₁ Ω₂‖ < periodA B Ω₁ Ω₂) : IsPosPlane B Ω₁ Ω₂ := by
  intro s t hst
  have hA : 0 < periodA B Ω₁ Ω₂ := (norm_nonneg _).trans_lt h
  have h2 := (sq_lt_sq₀ (norm_nonneg _) hA.le).2 h
  rw [Complex.sq_norm, Complex.normSq_apply] at h2
  simp only [periodC, periodA] at h2 hA
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
    hB Ω₂ Ω₁]
  have hdet : B Ω₁ Ω₂ ^ 2 < B Ω₁ Ω₁ * B Ω₂ Ω₂ := by nlinarith
  have h11 : 0 < B Ω₁ Ω₁ := by nlinarith [sq_nonneg (B Ω₁ Ω₂)]
  have hs : 0 < s ^ 2 + t ^ 2 := by
    rcases hst with hs | ht
    · have := pow_pos (abs_pos.2 hs) 2; rw [sq_abs] at this; positivity
    · have := pow_pos (abs_pos.2 ht) 2; rw [sq_abs] at this; positivity
  -- `B₁₁ Q(s Ω₁ + t Ω₂) = (s B₁₁ + t B₁₂)² + t² (B₁₁ B₂₂ - B₁₂²)`
  have key : B Ω₁ Ω₁ * (s * (s * B Ω₁ Ω₁ + t * B Ω₁ Ω₂) + t * (s * B Ω₁ Ω₂ + t * B Ω₂ Ω₂)) =
      (s * B Ω₁ Ω₁ + t * B Ω₁ Ω₂) ^ 2 + t ^ 2 * (B Ω₁ Ω₁ * B Ω₂ Ω₂ - B Ω₁ Ω₂ ^ 2) := by ring
  rcases eq_or_ne t 0 with rfl | ht
  · have hs0 : s ≠ 0 := by rintro rfl; simp at hs
    simp only [zero_mul, add_zero]
    have := pow_pos (abs_pos.2 hs0) 2; rw [sq_abs] at this
    nlinarith
  · have := pow_pos (abs_pos.2 ht) 2; rw [sq_abs] at this
    have hpos : 0 < B Ω₁ Ω₁ * (s * (s * B Ω₁ Ω₁ + t * B Ω₁ Ω₂) +
        t * (s * B Ω₁ Ω₂ + t * B Ω₂ Ω₂)) := by
      rw [key]; nlinarith [sq_nonneg (s * B Ω₁ Ω₁ + t * B Ω₁ Ω₂)]
    have := pos_of_mul_pos_right hpos h11.le
    linarith

end Pairs

namespace AbelianChart

variable {ρ : ℕ}

/-! ### The closure in the chart -/

/-- The chart image of the closure of the positive frames:
`‖z‖ ≤ 1` and `‖z - Σ u_j²‖ ≤ (1 + ‖z‖²)/2 - Σ ‖u_j‖²`. -/
def chartClosure (ρ : ℕ) : Set (ℂ × (Fin ρ → ℂ)) :=
  {p | ‖p.1‖ ≤ 1 ∧ ‖p.1 - ∑ j, p.2 j ^ 2‖ ≤ (1 + ‖p.1‖ ^ 2) / 2 - ∑ j, ‖p.2 j‖ ^ 2}

/-- The chart image of the positive frames modulo `ℂ*`: both inequalities of `chartClosure`
strict. -/
def chartDomain (ρ : ℕ) : Set (ℂ × (Fin ρ → ℂ)) :=
  {p | ‖p.1‖ < 1 ∧ ‖p.1 - ∑ j, p.2 j ^ 2‖ < (1 + ‖p.1‖ ^ 2) / 2 - ∑ j, ‖p.2 j‖ ^ 2}

/-- **The chart image of the period domain.** A chart point lies in `chartDomain` iff the real
and imaginary parts of its charge span a positive plane oriented as `P₀` (`‖z‖ < 1`). -/
theorem mem_chartDomain_iff (p : ℂ × (Fin ρ → ℂ)) :
    p ∈ chartDomain ρ ↔ ‖p.1‖ < 1 ∧ IsPosPlane (form ρ) (reVec p) (imVec p) := by
  rw [chartDomain, mem_ofPred_eq, ← periodA_eq, ← periodC_eq]
  exact and_congr_right fun _ => ⟨isPosPlane_of_norm_periodC_lt form_comm,
    norm_periodC_lt form_comm⟩

/-- At a point of `chartClosure`, the real and imaginary parts of the charge span a positive
semidefinite space. -/
theorem nonneg_of_mem_chartClosure {p : ℂ × (Fin ρ → ℂ)} (hp : p ∈ chartClosure ρ) (s t : ℝ) :
    0 ≤ form ρ (s • reVec p + t • imVec p) (s • reVec p + t • imVec p) := by
  refine nonneg_of_norm_periodC_le form_comm ?_ s t
  rw [periodA_eq, periodC_eq]; exact hp.2

theorem chartDomain_subset : chartDomain ρ ⊆ chartClosure ρ := fun _ hp => ⟨hp.1.le, hp.2.le⟩

theorem zero_mem_chartClosure : (0 : ℂ × (Fin ρ → ℂ)) ∈ chartClosure ρ := by
  simp [chartClosure]

private lemma continuous_sum_sq : Continuous fun p : ℂ × (Fin ρ → ℂ) => ∑ j, p.2 j ^ 2 :=
  continuous_finsetSum _ fun j _ => ((continuous_apply j).comp continuous_snd).pow 2

private lemma continuous_sum_norm_sq :
    Continuous fun p : ℂ × (Fin ρ → ℂ) => ∑ j, ‖p.2 j‖ ^ 2 :=
  continuous_finsetSum _ fun j _ => ((continuous_apply j).comp continuous_snd).norm.pow 2

theorem isOpen_chartDomain : IsOpen (chartDomain ρ) :=
  (isOpen_lt continuous_fst.norm continuous_const).inter (isOpen_lt
    (continuous_fst.sub continuous_sum_sq).norm
    (((continuous_const.add (continuous_fst.norm.pow 2)).div_const 2).sub continuous_sum_norm_sq))

theorem isClosed_chartClosure : IsClosed (chartClosure ρ) :=
  (isClosed_le continuous_fst.norm continuous_const).inter (isClosed_le
    (continuous_fst.sub continuous_sum_sq).norm
    (((continuous_const.add (continuous_fst.norm.pow 2)).div_const 2).sub continuous_sum_norm_sq))

/-- `chartClosure` is compact: `‖z‖ ≤ 1` and `‖u_j‖² ≤ Σ ‖u_j‖² ≤ (1 + ‖z‖²)/2 ≤ 1`. -/
theorem isCompact_chartClosure : IsCompact (chartClosure ρ) := by
  refine Metric.isCompact_of_isClosed_isBounded isClosed_chartClosure ?_
  refine (isBounded_iff_forall_norm_le).2 ⟨1, fun p hp => ?_⟩
  obtain ⟨h1, h2⟩ := hp
  have hsum : ∑ j, ‖p.2 j‖ ^ 2 ≤ 1 := by
    have := norm_nonneg (p.1 - ∑ j, p.2 j ^ 2)
    nlinarith [norm_nonneg p.1]
  refine norm_prod_le_iff.2 ⟨h1, (pi_norm_le_iff_of_nonneg zero_le_one).2 fun j => ?_⟩
  have hj : ‖p.2 j‖ ^ 2 ≤ 1 :=
    (Finset.single_le_sum (fun i _ => sq_nonneg ‖p.2 i‖) (Finset.mem_univ j)).trans hsum
  nlinarith [norm_nonneg (p.2 j)]

/-- **The chart closure is strictly star-shaped**: `s • M ⊆ U` for `0 ≤ s < 1`. -/
theorem smul_mem_chartDomain {p : ℂ × (Fin ρ → ℂ)} (hp : p ∈ chartClosure ρ) {s : ℝ}
    (hs : s ∈ Ico (0 : ℝ) 1) : s • p ∈ chartDomain ρ := by
  obtain ⟨hs0, hs1⟩ := hs
  obtain ⟨h1, h2⟩ := hp
  set r := ‖p.1‖
  set S := ∑ j, p.2 j ^ 2
  set A := ∑ j, ‖p.2 j‖ ^ 2
  have hSA : ‖S‖ ≤ A := (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => (norm_pow _ _).le)
  have hfst : (s • p).1 = s • p.1 := rfl
  have hsnd : ∀ j, (s • p).2 j = s • p.2 j := fun j => rfl
  have hnorm : ‖(s • p).1‖ = s * r := by rw [hfst, norm_smul, Real.norm_of_nonneg hs0]
  have hS' : ∑ j, (s • p).2 j ^ 2 = s ^ 2 • S := by
    simp only [hsnd, smul_pow]; rw [← Finset.smul_sum]
  have hA' : ∑ j, ‖(s • p).2 j‖ ^ 2 = s ^ 2 * A := by
    simp only [hsnd, norm_smul, Real.norm_of_nonneg hs0, mul_pow]; rw [← Finset.mul_sum]
  refine ⟨by rw [hnorm]; nlinarith [norm_nonneg p.1], ?_⟩
  rw [hnorm, hS', hA', hfst]
  -- `‖s z - s² S‖ = s ‖z - s S‖ ≤ s (‖z - S‖ + (1 - s) ‖S‖)`
  have e1 : s • p.1 - s ^ 2 • S = s • (p.1 - S + (1 - s) • S) := by
    simp only [smul_sub, smul_add, smul_smul, sub_smul, one_smul]; module
  have e2 : ‖s • p.1 - s ^ 2 • S‖ ≤ s * (‖p.1 - S‖ + (1 - s) * ‖S‖) := by
    rw [e1, norm_smul, Real.norm_of_nonneg hs0]
    refine mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans ?_) hs0
    rw [norm_smul, Real.norm_of_nonneg (by linarith)]
  have hr : r ≤ 1 := h1
  have hr0 : 0 ≤ r := norm_nonneg _
  calc ‖s • p.1 - s ^ 2 • S‖ ≤ s * (‖p.1 - S‖ + (1 - s) * ‖S‖) := e2
    _ ≤ s * ((1 + r ^ 2) / 2 - A + (1 - s) * A) := by
        refine mul_le_mul_of_nonneg_left (add_le_add h2 ?_) hs0
        exact mul_le_mul_of_nonneg_left hSA (by linarith)
    _ < (1 + (s * r) ^ 2) / 2 - s ^ 2 * A := by
        have hr2 : s * r ^ 2 ≤ s := mul_le_of_le_one_right hs0 (by nlinarith)
        have : 0 < (1 - s) * (1 - s * r ^ 2) := mul_pos (by linarith) (by linarith)
        nlinarith

theorem smul_subset_interior_chartClosure (s : ℝ) (hs : s ∈ Ico (0 : ℝ) 1) :
    s • chartClosure ρ ⊆ interior (chartClosure ρ) := by
  rintro _ ⟨p, hp, rfl⟩
  exact interior_maximal chartDomain_subset isOpen_chartDomain (smul_mem_chartDomain hp hs)

/-- **The interior of the chart closure is the chart domain.** -/
theorem interior_chartClosure : interior (chartClosure ρ) = chartDomain ρ := by
  refine Subset.antisymm (fun x hx => ?_) (interior_maximal chartDomain_subset isOpen_chartDomain)
  have ht : Tendsto (fun t : ℝ => t • x) (𝓝[>] 1) (𝓝 x) := by
    have : Tendsto (fun t : ℝ => t • x) (𝓝 1) (𝓝 ((1 : ℝ) • x)) :=
      (continuous_id.smul continuous_const).tendsto 1
    rw [one_smul] at this
    exact this.mono_left nhdsWithin_le_nhds
  obtain ⟨t, htM, ht1⟩ := ((ht.eventually (mem_interior_iff_mem_nhds.1 hx)).and
    (self_mem_nhdsWithin (s := Ioi (1 : ℝ)))).exists
  have ht0 : 0 < t := lt_trans one_pos ht1
  have := smul_mem_chartDomain htM (s := t⁻¹) ⟨inv_nonneg.2 ht0.le, inv_lt_one_of_one_lt₀ ht1⟩
  rwa [smul_smul, inv_mul_cancel₀ ht0.ne', one_smul] at this

/-- **The chart closure is the closure of the chart domain.** -/
theorem closure_chartDomain : closure (chartDomain ρ) = chartClosure ρ := by
  refine Subset.antisymm (closure_minimal chartDomain_subset isClosed_chartClosure)
    fun x hx => ?_
  have ht : Tendsto (fun t : ℝ => t • x) (𝓝[<] 1) (𝓝 x) := by
    have : Tendsto (fun t : ℝ => t • x) (𝓝 1) (𝓝 ((1 : ℝ) • x)) :=
      (continuous_id.smul continuous_const).tendsto 1
    rw [one_smul] at this
    exact this.mono_left nhdsWithin_le_nhds
  refine mem_closure_of_tendsto ht ?_
  filter_upwards [Ioo_mem_nhdsLT (show (0 : ℝ) < 1 by norm_num)] with t ht
  exact smul_mem_chartDomain hx ⟨ht.1.le, ht.2⟩

theorem finrank_chart : finrank ℝ (ℂ × (Fin ρ → ℂ)) = 2 * ρ + 2 := by
  simp [Module.finrank_prod, Module.finrank_pi_fintype, Complex.finrank_real_complex]; ring

/-- **The chart closure is a closed ball of dimension `2ρ + 2`.** A homeomorphism onto the
Euclidean space of dimension `2ρ + 2` carries the closure of the positive frames onto the closed
unit ball and the period domain onto the open unit ball. -/
theorem exists_homeomorph_chartClosure :
    ∃ h : (ℂ × (Fin ρ → ℂ)) ≃ₜ EuclideanSpace ℝ (Fin (2 * ρ + 2)),
      h '' chartClosure ρ = closedBall 0 1 ∧ h '' chartDomain ρ = ball 0 1 := by
  obtain ⟨h, h1, h2⟩ := exists_homeomorph_euclidean_of_smul_subset_interior finrank_chart
    isCompact_chartClosure smul_subset_interior_chartClosure ⟨0, zero_mem_chartClosure⟩
  exact ⟨h, h1, interior_chartClosure (ρ := ρ) ▸ h2⟩

/-! ### Masses determine the point -/

theorem charge_one_sub_I (p : ℂ × (Fin ρ → ℂ)) :
    charge p (1, 0) - Complex.I * charge p (Complex.I, 0) = 1 := by
  simp only [charge_apply, map_one, mul_one, Pi.zero_apply, Complex.ofReal_zero, mul_zero,
    Finset.sum_const_zero, sub_zero, Complex.conj_I]
  ring_nf; rw [Complex.I_sq]; ring

theorem charge_one_add_I (p : ℂ × (Fin ρ → ℂ)) :
    charge p (1, 0) + Complex.I * charge p (Complex.I, 0) = p.1 := by
  simp only [charge_apply, map_one, mul_one, Pi.zero_apply, Complex.ofReal_zero, mul_zero,
    Finset.sum_const_zero, sub_zero, Complex.conj_I]
  ring_nf; rw [Complex.I_sq]; ring

theorem charge_single (p : ℂ × (Fin ρ → ℂ)) (j : Fin ρ) :
    charge p (0, Pi.single j 1) = -p.2 j := by
  simp [charge_apply, Pi.single_apply, apply_ite (fun x : ℝ => (x : ℂ)), mul_ite]

/-- **A boundary point with `‖z‖ = 1` has `u = z ū`.** There `‖z - Σ u_j²‖ ≤ 1 - Σ ‖u_j‖²`,
while `Σ ‖u_j - z ū_j‖² = 2 Σ ‖u_j‖² - 2 Re(z̄ Σ u_j²)`. -/
theorem eq_mul_conj_of_mem_chartClosure {p : ℂ × (Fin ρ → ℂ)} (hp : p ∈ chartClosure ρ)
    (hz : ‖p.1‖ = 1) (j : Fin ρ) : p.2 j = p.1 * conj (p.2 j) := by
  obtain ⟨-, h2⟩ := hp
  set z := p.1
  set S := ∑ j, p.2 j ^ 2
  set A := ∑ j, ‖p.2 j‖ ^ 2
  rw [hz] at h2
  have hzz : conj z * z = 1 := by
    rw [Complex.conj_mul', hz]; norm_num
  -- `Re(z̄ S) ≥ A`
  have hre : A ≤ (conj z * S).re := by
    have e : conj z * S = 1 - conj z * (z - S) := by rw [mul_sub, hzz]; ring
    have hn : ‖conj z * (z - S)‖ = ‖z - S‖ := by rw [norm_mul, Complex.norm_conj, hz, one_mul]
    rw [e, Complex.sub_re, Complex.one_re]
    linarith [Complex.re_le_norm (conj z * (z - S))]
  have hterm : ∀ i, ‖p.2 i - z * conj (p.2 i)‖ ^ 2 =
      2 * ‖p.2 i‖ ^ 2 - 2 * (conj z * p.2 i ^ 2).re := by
    intro i
    rw [Complex.sq_norm, Complex.normSq_sub, Complex.normSq_mul, Complex.normSq_conj,
      Complex.normSq_eq_norm_sq z, hz, ← Complex.sq_norm, map_mul, Complex.conj_conj]
    ring_nf
  have hsum : ∑ i, ‖p.2 i - z * conj (p.2 i)‖ ^ 2 = 2 * A - 2 * (conj z * S).re := by
    have : (conj z * S).re = ∑ i, (conj z * p.2 i ^ 2).re := by
      rw [Finset.mul_sum, Complex.re_sum]
    rw [this, Finset.sum_congr rfl fun i _ => hterm i, Finset.sum_sub_distrib, ← Finset.mul_sum,
      ← Finset.mul_sum]
  have hle : ∑ i, ‖p.2 i - z * conj (p.2 i)‖ ^ 2 ≤ 0 := by rw [hsum]; linarith
  have hzero := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => sq_nonneg _).1
    (le_antisymm hle (Finset.sum_nonneg fun i _ => sq_nonneg _)) j (Finset.mem_univ j)
  rwa [sq_eq_zero_iff, norm_eq_zero, sub_eq_zero] at hzero

/-- **Moduli of charges determine the point of the chart closure.** If `‖charge p' v‖ =
c ‖charge p v‖` for every class `v`, with `c > 0`, then `p' = p`. -/
theorem eq_of_forall_norm_eq {p p' : ℂ × (Fin ρ → ℂ)} (hp : p ∈ chartClosure ρ)
    (hp' : p' ∈ chartClosure ρ) {c : ℝ} (hc : 0 < c)
    (h : ∀ v, ‖charge p' v‖ = c * ‖charge p v‖) : p' = p := by
  obtain ⟨a, ha | ha⟩ := exists_circle_of_forall_norm_eq hc h
  · -- `Z' = λ Z`: then `λ = 1`
    have hl : (c : ℂ) * a = 1 := by
      have := charge_one_sub_I p'
      rw [ha, ha, mul_left_comm Complex.I, ← mul_sub, charge_one_sub_I, mul_one] at this
      exact this
    have hZ : ∀ v, charge p' v = charge p v := fun v => by rw [ha, hl, one_mul]
    refine Prod.ext ?_ (funext fun j => ?_)
    · rw [← charge_one_add_I p', ← charge_one_add_I p, hZ, hZ]
    · have := hZ (0, Pi.single j 1)
      rwa [charge_single, charge_single, neg_inj] at this
  · -- `Z' = λ Z̄`: then `λ = z'`, `z' z̄ = 1`, so `‖z‖ = 1` and `z' = z`
    set l : ℂ := c * a
    have h1 : 1 = l * conj p.1 := by
      have := charge_one_sub_I p'
      rw [ha, ha, mul_left_comm Complex.I, ← mul_sub] at this
      have e : conj (charge p (1, 0)) - Complex.I * conj (charge p (Complex.I, 0)) =
          conj p.1 := by
        rw [← charge_one_add_I p, map_add, map_mul, Complex.conj_I]; ring
      rw [e] at this; exact this.symm
    have h2 : p'.1 = l := by
      have := charge_one_add_I p'
      rw [ha, ha, mul_left_comm Complex.I, ← mul_add] at this
      have e : conj (charge p (1, 0)) + Complex.I * conj (charge p (Complex.I, 0)) =
          conj (charge p (1, 0) - Complex.I * charge p (Complex.I, 0)) := by
        rw [map_sub, map_mul, Complex.conj_I]; ring
      rw [e, charge_one_sub_I, map_one, mul_one] at this; exact this.symm
    have hnorm : ‖p'.1‖ * ‖p.1‖ = 1 := by
      rw [h2, ← Complex.norm_conj p.1, ← norm_mul, ← h1, norm_one]
    have hz : ‖p.1‖ = 1 := by
      have := hp.1; have := hp'.1
      nlinarith [norm_nonneg p.1, norm_nonneg p'.1]
    have hz' : p'.1 = p.1 := by
      have hzz : conj p.1 * p.1 = 1 := by rw [Complex.conj_mul', hz]; norm_num
      have hne : conj p.1 ≠ 0 := by
        intro h0; rw [h0, zero_mul] at hzz; exact zero_ne_one hzz
      apply mul_right_cancel₀ hne
      rw [h2, ← h1, mul_comm, hzz]
    refine Prod.ext hz' (funext fun j => ?_)
    have := ha (0, Pi.single j 1)
    rw [charge_single, charge_single, map_neg, mul_neg, neg_inj] at this
    rw [this, ← h2, hz', ← eq_mul_conj_of_mem_chartClosure hp hz j]

/-- **Moduli on a determining set of classes determine the point.** Let `I` determine the model
form. If `‖charge p' v‖ = c ‖charge p v‖`, with `c > 0`, for every `v ∈ I`, at two points of the
chart closure, then the points are equal. -/
theorem eq_of_norm_eq_on {I : Set (ℂ × (Fin ρ → ℝ))} (hI : DeterminesForm (form ρ) I)
    (hρ : 0 < ρ) {p p' : ℂ × (Fin ρ → ℂ)} (hp : p ∈ chartClosure ρ) (hp' : p' ∈ chartClosure ρ)
    {c : ℝ} (hc : 0 < c) (h : ∀ v ∈ I, ‖charge p' v‖ = c * ‖charge p v‖) : p' = p := by
  set β := periodBilin (form ρ) (reVec p') (imVec p') -
    c ^ 2 • periodBilin (form ρ) (reVec p) (imVec p)
  have hβ : ∀ x y, β x y = β y x := fun x y => by
    simp only [β, LinearMap.sub_apply, LinearMap.smul_apply, periodBilin_apply, smul_eq_mul]
    ring
  have hβv : ∀ v, β v v = ‖charge p' v‖ ^ 2 - c ^ 2 * ‖charge p v‖ ^ 2 := fun v => by
    simp only [β, LinearMap.sub_apply, LinearMap.smul_apply, periodBilin_apply, smul_eq_mul,
      sq_norm_charge]
    ring
  obtain ⟨γ, hγ⟩ := hI β hβ fun v hv => by rw [hβv, h v hv]; ring
  have hγ0 : γ = 0 := by
    refine LinearMap.BilinForm.eq_zero_of_sub_eq_smul (form ρ) form_comm form_nondegenerate
      (form_neg hρ) (nonneg_of_mem_chartClosure hp') (a' := c • reVec p) (b' := c • imVec p)
      (fun s t => ?_) fun v => ?_
    · rw [smul_smul, smul_smul]; exact nonneg_of_mem_chartClosure hp _ _
    · have := LinearMap.congr_fun₂ hγ v v
      rw [hβv] at this
      simp only [LinearMap.smul_apply, smul_eq_mul, map_smul] at this ⊢
      rw [sq_norm_charge, sq_norm_charge] at this
      linear_combination this
  refine eq_of_forall_norm_eq hp hp' hc fun v => ?_
  have := LinearMap.congr_fun₂ hγ v v
  rw [hβv, hγ0, zero_smul, LinearMap.zero_apply, LinearMap.zero_apply, sub_eq_zero,
    ← mul_pow] at this
  exact (pow_left_inj₀ (norm_nonneg _) (mul_nonneg hc.le (norm_nonneg _)) two_ne_zero).1 this

/-! ### The normalized mass profile -/

section Profile

variable {Obj : Type*} (cls : Obj → ℂ × (Fin ρ → ℝ)) (F : Finset Obj)

/-- The total modulus `Σ_{E ∈ F} ‖charge p (cls E)‖` over a finite set of objects. -/
noncomputable def profileDenom (p : ℂ × (Fin ρ → ℂ)) : ℝ := ∑ E ∈ F, ‖charge p (cls E)‖

/-- The **normalized profile** `E ↦ ‖charge p (cls E)‖ / Σ_{E' ∈ F} ‖charge p (cls E')‖`. -/
noncomputable def profile (p : ℂ × (Fin ρ → ℂ)) : Obj → ℝ :=
  fun E => ‖charge p (cls E)‖ / profileDenom cls F p

variable {cls F}

theorem continuous_charge_apply (v : ℂ × (Fin ρ → ℝ)) :
    Continuous fun p : ℂ × (Fin ρ → ℂ) => charge p v := by
  simp only [charge_apply]
  exact ((continuous_const.add (continuous_fst.mul continuous_const)).div_const 2).sub
    (continuous_finsetSum _ fun j _ =>
      ((continuous_apply j).comp continuous_snd).mul continuous_const)

/-- The denominator is positive when the classes of `F` span. -/
theorem profileDenom_pos (hF : Submodule.span ℝ (cls '' F) = ⊤) (p : ℂ × (Fin ρ → ℂ)) :
    0 < profileDenom cls F p := by
  refine lt_of_le_of_ne (Finset.sum_nonneg fun _ _ => norm_nonneg _) fun h0 => ?_
  have hzero := (Finset.sum_eq_zero_iff_of_nonneg fun E _ => norm_nonneg _).1 h0.symm
  have hZ : charge p = 0 := LinearMap.ext_on hF fun v ⟨E, hE, hv⟩ => by
    rw [← hv, LinearMap.zero_apply, ← norm_eq_zero]; exact hzero E hE
  have := charge_one_sub_I p
  rw [hZ, LinearMap.zero_apply, LinearMap.zero_apply, mul_zero, sub_zero] at this
  exact zero_ne_one this

theorem continuous_profile (hF : Submodule.span ℝ (cls '' F) = ⊤) :
    Continuous (profile cls F) :=
  continuous_pi fun E => (continuous_charge_apply (cls E)).norm.div
    (continuous_finsetSum _ fun E' _ => (continuous_charge_apply (cls E')).norm)
    fun p => (profileDenom_pos hF p).ne'

/-- **The profile is injective on the chart closure** when the classes determine the form. -/
theorem injOn_profile (hρ : 0 < ρ) (hI : DeterminesForm (form ρ) (range cls))
    (hF : Submodule.span ℝ (cls '' F) = ⊤) : InjOn (profile cls F) (chartClosure ρ) := by
  intro p hp p' hp' hpp'
  refine eq_of_norm_eq_on hI hρ hp hp' (c := profileDenom cls F p' / profileDenom cls F p)
    (div_pos (profileDenom_pos hF p') (profileDenom_pos hF p)) ?_ |>.symm
  rintro _ ⟨E, rfl⟩
  have := congr_fun hpp' E
  simp only [profile] at this
  rw [div_eq_div_iff (profileDenom_pos hF p).ne' (profileDenom_pos hF p').ne'] at this
  field_simp [(profileDenom_pos hF p).ne']
  linarith

/-- **The profile is a closed embedding of the chart closure.** -/
theorem isClosedEmbedding_profile (hρ : 0 < ρ) (hI : DeterminesForm (form ρ) (range cls))
    (hF : Submodule.span ℝ (cls '' F) = ⊤) :
    Topology.IsClosedEmbedding ((chartClosure ρ).domRestrict (profile cls F)) := by
  have := isCompact_iff_compactSpace.1 (isCompact_chartClosure (ρ := ρ))
  exact ((continuous_profile hF).comp continuous_subtype_val).isClosedEmbedding
    ((injOn_profile hρ hI hF).injective)

/-- **The image of the chart closure is the closure of the image of the period domain.** -/
theorem image_profile_chartClosure (hF : Submodule.span ℝ (cls '' F) = ⊤) :
    profile cls F '' chartClosure ρ = closure (profile cls F '' chartDomain ρ) := by
  refine Subset.antisymm ?_ (closure_minimal (image_mono chartDomain_subset)
    (isCompact_chartClosure.image (continuous_profile hF)).isClosed)
  rw [← closure_chartDomain]
  exact image_closure_subset_closure_image (continuous_profile hF)

end Profile

end AbelianChart

end Mukai
