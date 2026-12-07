/-
Copyright (c) 2026 Chris Dare. All rights reserved.
Released under the MIT license.
-/
import Mathlib.Data.Pi.Interval
import Mathlib.Algebra.Order.Star.Real
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Analysis.Normed.Module.FiniteDimension
import K3Twists.Combinatorics.Quiver.FiniteTypeRoots
import K3Twists.GroupTheory.Coxeter.Deletion

/-!
# The Weyl group acts transitively on chambers in finite type and on alcoves in affine type

Let `e` be a symmetric loopless quiver with root form `rootForm e` on `ℤ^σ`.

* **Finiteness of the roots in finite type.** If the root form is negative definite on `ℤ^σ`
  (`Quiver.IsFiniteType`, a Dynkin diagram of type ADE), it is negative definite on `ℝ^σ` as well
  (`Quiver.IsFiniteType.realQuad_pos`): it is so on `ℚ^σ` by clearing denominators, hence
  semidefinite on `ℝ^σ` by density, and a real isotropic vector lies in the kernel of the Cartan
  matrix, whose determinant is an integer, so the kernel has an integral vector. A compactness
  argument on the unit sphere then bounds the coordinates of the vectors of bounded norm, so
  there are finitely many of them (`Quiver.IsFiniteType.finite_setOf_le_rootForm`); in
  particular finitely many roots (`Quiver.IsFiniteType.finite_roots`).
* **Descent.** For a sign-coherent root form, an additive form `y` that vanishes on no root and is
  negative on finitely many positive roots, under a condition stable by the simple reflections,
  becomes positive on every simple root after a word `ω` of simple reflections
  (`Quiver.exists_stdWord_pos_of_descent`). If `y(eᵢ) < 0`, the reflection `sᵢ` permutes the
  positive roots other than `eᵢ` and sends `eᵢ` to `-eᵢ`, so `y ∘ sᵢ` is negative on fewer
  positive roots.
* **Chambers.** In finite type every form vanishing on no root lies in an open Weyl chamber, and
  the Weyl group moves it to the fundamental one (`Quiver.exists_stdWord_pos_of_isFiniteType`).
* **Alcoves.** In affine type with null root `δ` (`Quiver.IsAffineType`), a form with `y(δ) > 0`
  vanishing on no real root (`y / y(δ)` in an open alcove) is moved to the fundamental alcove
  (`Quiver.IsAffineType.exists_stdWord_pos`); the words fix `δ`
  (`Quiver.IsAffineType.stdWord_null`). Finiteness of the positive roots of negative charge
  (`Quiver.IsAffineType.finite_setOf_neg`) comes from finite type off a vertex `i₀`: for such a
  root `α`, `δ(i₀) α - α(i₀) δ` vanishes at `i₀` and has norm `-2 δ(i₀)²`, and `y(δ) > 0` bounds
  `α(i₀)`. The full subquiver off `i₀` has finite type (`Quiver.IsAffineType.isFiniteType_restrict`,
  `Quiver.rootForm_restrict`).
* **The roots of positive charge.** For such a word, the roots on which `y` is positive are the
  images under `ω` of the positive vectors of norm `-2`, that is, the nonnegative integral
  combinations of the classes `sᵢ = ω(eᵢ)` which are roots
  (`Quiver.pos_iff_isPositiveVector_of_stdWord_pos`).

These are the steps of the proof of Lemma 31.2 (`lem:kleinian-hearts`) which put the imaginary
part of a generic central charge in the fundamental chamber, for the Dynkin category `D`, or in
the fundamental alcove, for the affine category `D̂`.
-/

open CoxeterMatrix BilinearForm Matrix

namespace Quiver

variable {σ : Type*} [Fintype σ] [DecidableEq σ] {e : σ → σ → ℕ}

/-! ### The real root form -/

/-- The Cartan matrix `-rootMatrix e` over `ℝ`. -/
noncomputable def realCartan (e : σ → σ → ℕ) : Matrix σ σ ℝ :=
  (-rootMatrix e).map (Int.cast : ℤ → ℝ)

/-- The real Tits form `x ↦ xᵀ C x`, twice the Tits form and minus the root form. -/
noncomputable def realQuad (e : σ → σ → ℕ) (x : σ → ℝ) : ℝ := x ⬝ᵥ realCartan e *ᵥ x

theorem realQuad_intCast (v : σ → ℤ) :
    realQuad e (fun i => (v i : ℝ)) = -(rootForm e v v : ℝ) := by
  rw [rootForm_apply_self]
  simp only [realQuad, realCartan, dotProduct, mulVec, Matrix.map_apply, Matrix.neg_apply,
    Int.cast_sum, Int.cast_mul, Int.cast_neg, neg_mul, Finset.sum_neg_distrib, mul_neg]

theorem realQuad_smul (t : ℝ) (x : σ → ℝ) : realQuad e (t • x) = t ^ 2 * realQuad e x := by
  simp only [realQuad, mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul]
  ring

theorem continuous_realQuad : Continuous (realQuad e) :=
  continuous_id.dotProduct (continuous_const.matrix_mulVec continuous_id)

omit [Fintype σ] in
theorem realCartan_isHermitian (he : ∀ i j, e i j = e j i) : (realCartan e).IsHermitian := by
  ext i j
  simp only [realCartan, conjTranspose_apply, Matrix.map_apply, Matrix.neg_apply, rootMatrix,
    Matrix.of_apply, star_trivial, eq_comm (a := j), he j i]

omit [DecidableEq σ] in
/-- A rational vector is a rational multiple of an integral one. -/
theorem exists_intCast_eq_smul (q : σ → ℚ) :
    ∃ N : ℕ, 0 < N ∧ ∃ v : σ → ℤ, (fun i => (q i : ℝ)) = (N : ℝ)⁻¹ • fun i => (v i : ℝ) := by
  set N := ∏ j, (q j).den with hN
  have hpos : 0 < N := Finset.prod_pos fun j _ => (q j).den_pos
  refine ⟨N, hpos, fun i => (q i).num * ((N / (q i).den : ℕ) : ℤ), ?_⟩
  ext i
  have hdvd : (q i).den ∣ N := Finset.dvd_prod_of_mem _ (Finset.mem_univ i)
  have hq : ((q i).num : ℚ) = q i * (q i).den := (Rat.mul_den_eq_num (q i)).symm
  have hdiv : ((N / (q i).den : ℕ) : ℚ) = N / (q i).den :=
    Nat.cast_div hdvd (by exact_mod_cast (q i).den_ne_zero)
  have hden : ((q i).den : ℚ) ≠ 0 := by exact_mod_cast (q i).den_ne_zero
  have hcast : (((q i).num * ((N / (q i).den : ℕ) : ℤ) : ℤ) : ℚ) = N * q i := by
    rw [Int.cast_mul, Int.cast_natCast, hdiv, hq]
    field_simp
  have hN0 : (N : ℝ) ≠ 0 := by exact_mod_cast hpos.ne'
  have hR : ((((q i).num * ((N / (q i).den : ℕ) : ℤ) : ℤ) : ℚ) : ℝ) = N * (q i : ℝ) := by
    rw [hcast]; push_cast; ring
  simp only [Pi.smul_apply, smul_eq_mul]
  rw [← Rat.cast_intCast, hR]
  field_simp

section FiniteType

variable (he : ∀ i j, e i j = e j i) (hfin : IsFiniteType e)
include he hfin

omit he in
/-- **The real Tits form is positive semidefinite.** -/
theorem IsFiniteType.realQuad_nonneg (x : σ → ℝ) : 0 ≤ realQuad e x := by
  have hd : DenseRange (Pi.map fun _ : σ => ((↑) : ℚ → ℝ)) :=
    DenseRange.piMap fun _ => Rat.denseRange_cast
  refine hd.induction_on (p := fun x => 0 ≤ realQuad e x) x
    (isClosed_le continuous_const continuous_realQuad) fun q => ?_
  obtain ⟨N, -, v, hv⟩ := exists_intCast_eq_smul q
  change 0 ≤ realQuad e (fun i => (q i : ℝ))
  rw [hv, realQuad_smul, realQuad_intCast]
  refine mul_nonneg (sq_nonneg _) (neg_nonneg.2 ?_)
  by_cases h0 : v = 0
  · subst h0; simp
  · exact_mod_cast (hfin v h0).le

/-- **The real Tits form is positive definite.** -/
theorem IsFiniteType.realQuad_pos {x : σ → ℝ} (hx : x ≠ 0) : 0 < realQuad e x := by
  refine lt_of_le_of_ne (hfin.realQuad_nonneg x) fun h0 => hx ?_
  have hpsd : (realCartan e).PosSemidef :=
    PosSemidef.of_dotProduct_mulVec_nonneg (realCartan_isHermitian he) fun y => by
      simpa [realQuad] using hfin.realQuad_nonneg y
  have hker : realCartan e *ᵥ x = 0 :=
    hpsd.dotProduct_mulVec_zero_iff.1 (by simpa [realQuad] using h0.symm)
  by_contra hx0
  have hdet : (realCartan e).det = 0 := exists_mulVec_eq_zero_iff.1 ⟨x, hx0, hker⟩
  have hdetZ : (-rootMatrix e).det = 0 := by
    have : (Int.castRingHom ℝ) (-rootMatrix e).det = 0 := by
      rw [RingHom.map_det]; exact hdet
    simpa using this
  obtain ⟨v, hv0, hv⟩ := exists_mulVec_eq_zero_iff.2 hdetZ
  have := hfin v hv0
  rw [rootForm_apply_self, ← neg_neg (rootMatrix e), neg_mulVec, hv, neg_zero,
    dotProduct_zero] at this
  exact lt_irrefl _ this

/-- **Vectors of bounded norm are finitely many.** For every `k`, there are finitely many
integral vectors `v` with `-k ≤ ⟨v, v⟩`. -/
theorem IsFiniteType.finite_setOf_le_rootForm (k : ℤ) :
    {v : σ → ℤ | -k ≤ rootForm e v v}.Finite := by
  rcases isEmpty_or_nonempty σ with hσ | hσ
  · exact Set.toFinite _
  obtain ⟨x₀, hx₀, hmin⟩ := (isCompact_sphere (0 : σ → ℝ) 1).exists_isMinOn
    (NormedSpace.sphere_nonempty.2 zero_le_one) continuous_realQuad.continuousOn
  have hx₀0 : x₀ ≠ 0 := ne_zero_of_mem_unit_sphere ⟨x₀, hx₀⟩
  set c := realQuad e x₀
  have hc : 0 < c := hfin.realQuad_pos he hx₀0
  -- `realQuad e x ≥ c ‖x‖²`
  have hlow : ∀ x : σ → ℝ, c * ‖x‖ ^ 2 ≤ realQuad e x := by
    intro x
    rcases eq_or_ne x 0 with rfl | hx
    · simp [realQuad]
    have hn : 0 < ‖x‖ := norm_pos_iff.2 hx
    have hu : ‖x‖⁻¹ • x ∈ Metric.sphere (0 : σ → ℝ) 1 := by
      rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn.ne']
    have hxu : x = ‖x‖ • (‖x‖⁻¹ • x) := by rw [smul_smul, mul_inv_cancel₀ hn.ne', one_smul]
    have : c ≤ realQuad e (‖x‖⁻¹ • x) := hmin hu
    rw [hxu, realQuad_smul, norm_smul, norm_norm, norm_smul, norm_inv, norm_norm,
      inv_mul_cancel₀ hn.ne', mul_one, mul_comm]
    exact mul_le_mul_of_nonneg_left this (sq_nonneg _)
  set R : ℕ := ⌈(k : ℝ) / c⌉₊
  refine (Set.finite_Icc (-(R : σ → ℤ)) (R : σ → ℤ)).subset fun v hv => ?_
  have hv : -k ≤ rootForm e v v := hv
  have hbound : ∀ i, |v i| ≤ R := by
    intro i
    have h1 : c * ‖(fun j => (v j : ℝ))‖ ^ 2 ≤ k := by
      have := hlow fun j => (v j : ℝ)
      rw [realQuad_intCast] at this
      have : (-k : ℝ) ≤ rootForm e v v := by exact_mod_cast hv
      linarith
    have h2 : |(v i : ℝ)| ≤ ‖(fun j => (v j : ℝ))‖ := by
      simpa [Real.norm_eq_abs] using norm_le_pi_norm (fun j => (v j : ℝ)) i
    have h3 : (|v i| : ℝ) ^ 2 ≤ k / c := by
      rw [le_div_iff₀ hc]
      have h2' := pow_le_pow_left₀ (abs_nonneg _) h2 2
      nlinarith [mul_le_mul_of_nonneg_left h2' hc.le]
    have h4 : (|v i| : ℝ) ≤ R := by
      have : (|v i| : ℝ) ≤ (|v i| : ℝ) ^ 2 := by
        rcases eq_or_ne (v i) 0 with h | h
        · simp [h]
        · have : (1 : ℝ) ≤ |(v i : ℝ)| := by
            rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs h
          exact le_self_pow₀ this two_ne_zero
      exact this.trans (h3.trans (Nat.le_ceil _))
    exact_mod_cast h4
  constructor
  · intro i; have := abs_le.1 (hbound i); simp only [Pi.neg_apply, Pi.natCast_apply]; omega
  · intro i; have := abs_le.1 (hbound i); simp only [Pi.natCast_apply]; omega

/-- **Finitely many roots.** -/
theorem IsFiniteType.finite_roots : {v : σ → ℤ | rootForm e v v = -2}.Finite :=
  (hfin.finite_setOf_le_rootForm he 2).subset fun v (hv : rootForm e v v = -2) =>
    show -2 ≤ rootForm e v v from hv.ge

end FiniteType

/-! ### Descent on the negative positive roots -/

theorem stdReflect_stdRoot_self (i : σ) : stdReflect e i (stdRoot i) = -stdRoot i := by
  rw [← reflect_rootForm, reflect_self _ _ (rootForm_stdRoot_self e i)]

theorem stdReflect_apply_of_ne {i j : σ} (h : j ≠ i) (v : σ → ℤ) :
    stdReflect e i v j = v j := by
  simp [stdReflect, h]

theorem stdReflect_stdReflect (i : σ) (v : σ → ℤ) : stdReflect e i (stdReflect e i v) = v := by
  rw [← reflect_rootForm, ← reflect_rootForm]
  exact reflect_reflect _ _ (rootForm_stdRoot_self e i) v

theorem rootForm_stdWord (he : ∀ i j, e i j = e j i) (ω : List σ) (v : σ → ℤ) :
    rootForm e (stdWord e ω v) (stdWord e ω v) = rootForm e v v := by
  induction ω with
  | nil => rfl
  | cons i ω ih => rw [stdWord_cons, rootForm_stdReflect e he, ih]

/-- **The simple reflection `sᵢ` permutes the positive roots other than `eᵢ`**, for a
sign-coherent root form. -/
theorem isPositiveVector_stdReflect (he : ∀ i j, e i j = e j i) (hsc : IsSignCoherent e)
    {i : σ} {v : σ → ℤ} (hv : IsPositiveVector v) (hn : rootForm e v v = -2)
    (hne : v ≠ stdRoot i) : IsPositiveVector (stdReflect e i v) := by
  obtain ⟨j, hji, hj⟩ : ∃ j, j ≠ i ∧ 0 < v j := by
    by_contra! h
    have hv0 : ∀ k, k ≠ i → v k = 0 := fun k hk => le_antisymm (h k hk) (hv.1 k)
    have hvc : v = v i • (stdRoot i : σ → ℤ) := by
      ext k
      by_cases hk : k = i
      · subst hk; simp
      · simp [hk, hv0 k hk]
    have hcc : v i * (v i * -2) = -2 := by
      have := hn
      rw [hvc] at this
      simpa only [map_zsmul, LinearMap.smul_apply, rootForm_stdRoot_self, smul_eq_mul] using this
    have hvi : 0 < v i := lt_of_le_of_ne (hv.1 i) fun h0 => by
      rw [← h0] at hcc; norm_num at hcc
    have h1 : v i = 1 := by nlinarith
    exact hne (by rw [hvc, h1, one_smul])
  have hj' : 0 < stdReflect e i v j := by rwa [stdReflect_apply_of_ne hji]
  have hn' : rootForm e (stdReflect e i v) (stdReflect e i v) = -2 := by
    rw [rootForm_stdReflect e he, hn]
  rcases hsc _ hn' with h | h
  · exact ⟨h, fun h0 => by simp [h0] at hj'⟩
  · exact absurd (h j) (not_le.2 hj')

/-- The form `y ∘ sᵢ`, for an additive form `y` on `ℤ^σ`. -/
def reflectForm (i : σ) (y : (σ → ℤ) →+ ℝ) : (σ → ℤ) →+ ℝ :=
  y.comp (reflectHom (rootForm e) (stdRoot i)).toAddMonoidHom

theorem reflectForm_apply (i : σ) (y : (σ → ℤ) →+ ℝ) (v : σ → ℤ) :
    reflectForm (e := e) i y v = y (stdReflect e i v) := by
  simp [reflectForm, reflect_rootForm]

/-- **Descent.** Let the root form be sign coherent, and let `P` be a property of additive forms
on `ℤ^σ`, stable under the simple reflections, under which a form vanishes on no root and is
negative on finitely many positive roots. Then for every form `y` with `P`, some word `ω` of
simple reflections makes `y ∘ ω` positive on every simple root. The proof is descent on the number
of positive roots on which `y` is negative: if `y(eᵢ) < 0`, the reflection `sᵢ` permutes the
positive roots other than `eᵢ` and sends `eᵢ` to `-eᵢ`, so `y ∘ sᵢ` is negative on fewer. -/
theorem exists_stdWord_pos_of_descent (he : ∀ i j, e i j = e j i) (hsc : IsSignCoherent e)
    (P : ((σ → ℤ) →+ ℝ) → Prop) (hP : ∀ i y, P y → P (reflectForm (e := e) i y))
    (hroot : ∀ y, P y → ∀ v, rootForm e v v = -2 → y v ≠ 0)
    (hfinite : ∀ y, P y →
      {v : σ → ℤ | IsPositiveVector v ∧ rootForm e v v = -2 ∧ y v < 0}.Finite)
    (y : (σ → ℤ) →+ ℝ) (hy : P y) :
    ∃ ω : List σ, ∀ i, 0 < y (stdWord e ω (stdRoot i)) := by
  classical
  let A : ∀ y : (σ → ℤ) →+ ℝ, P y → Finset (σ → ℤ) := fun y hy => (hfinite y hy).toFinset
  have hA : ∀ y hy v, v ∈ A y hy ↔ IsPositiveVector v ∧ rootForm e v v = -2 ∧ y v < 0 :=
    fun y hy v => Set.Finite.mem_toFinset _
  suffices key : ∀ (n : ℕ) (y : (σ → ℤ) →+ ℝ) (hy : P y), (A y hy).card = n →
      ∃ ω : List σ, ∀ i, 0 < y (stdWord e ω (stdRoot i)) from
    key _ y hy rfl
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro y hy hn
  by_cases hpos : ∀ i, 0 < y (stdRoot i)
  · exact ⟨[], hpos⟩
  push Not at hpos
  obtain ⟨i, hi⟩ := hpos
  have hi' : y (stdRoot i) < 0 :=
    lt_of_le_of_ne hi (hroot y hy _ (rootForm_stdRoot_self e i))
  have hy' := hP i y hy
  have hlt : (A _ hy').card < (A y hy).card := by
    have hmem : stdRoot i ∈ A y hy :=
      (hA y hy _).2 ⟨isPositiveVector_stdRoot i, rootForm_stdRoot_self e i, hi'⟩
    have hsub : (A _ hy').image (stdReflect e i) ⊆ (A y hy).erase (stdRoot i) := by
      intro w hw
      obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 hw
      obtain ⟨hvpos, hvR, hvneg⟩ := (hA _ hy' v).1 hv
      rw [reflectForm_apply] at hvneg
      have hne : v ≠ stdRoot i := by
        rintro rfl
        rw [stdReflect_stdRoot_self, map_neg] at hvneg
        linarith
      refine Finset.mem_erase.2 ⟨fun h => ?_, (hA y hy _).2 ⟨?_, ?_, hvneg⟩⟩
      · have hv' : v = -stdRoot i := by
          rw [← stdReflect_stdReflect i v, h, stdReflect_stdRoot_self]
        have := hvpos.1 i
        simp [hv'] at this
      · exact isPositiveVector_stdReflect he hsc hvpos hvR hne
      · rw [rootForm_stdReflect e he, hvR]
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_image_of_injective _
      (Function.LeftInverse.injective (stdReflect_stdReflect i)),
      Finset.card_erase_of_mem hmem] at hcard
    have := Finset.card_pos.2 ⟨_, hmem⟩
    omega
  obtain ⟨ω, hω⟩ := ih _ (hn ▸ hlt) _ hy' rfl
  exact ⟨i :: ω, fun j => by rw [stdWord_cons, ← reflectForm_apply]; exact hω j⟩

/-- **The Weyl group of finite type acts transitively on the chambers.** Let `y` be an additive
form on `ℤ^σ` which vanishes on no root (a vector of norm `-2`). Then some word `ω` of simple
reflections makes `y ∘ ω` positive on every simple root. -/
theorem exists_stdWord_pos_of_isFiniteType (he : ∀ i j, e i j = e j i) (hfin : IsFiniteType e)
    (y : (σ → ℤ) →+ ℝ) (hy : ∀ v, rootForm e v v = -2 → y v ≠ 0) :
    ∃ ω : List σ, ∀ i, 0 < y (stdWord e ω (stdRoot i)) :=
  exists_stdWord_pos_of_descent he (hfin.isSignCoherent he)
    (fun y => ∀ v, rootForm e v v = -2 → y v ≠ 0)
    (fun i y hy v hv => by
      rw [reflectForm_apply]; exact hy _ (by rw [rootForm_stdReflect e he, hv]))
    (fun _ hy => hy)
    (fun _ _ => (hfin.finite_roots he).subset fun _ hv => hv.2.1) y hy

theorem stdWord_sum (ω : List σ) (n : σ → ℤ) :
    stdWord e ω n = ∑ i, n i • stdWord e ω (stdRoot i) := by
  simp only [← reflectWord_rootForm]
  conv_lhs => rw [show n = ∑ i, n i • (stdRoot i : σ → ℤ) by ext k; simp [Finset.sum_apply,
    Pi.single_apply]]
  rw [map_sum]
  simp only [map_zsmul]

/-- **The roots of positive charge.** For a sign-coherent root form, if a word `ω` makes `y ∘ ω`
positive on the simple roots, a root `β` has `y(β) > 0` if and only if it is `ω(n)` for a positive
vector `n`: a combination of the classes `ω(eᵢ)` with nonnegative integral coefficients, not all
zero. -/
theorem pos_iff_isPositiveVector_of_stdWord_pos (he : ∀ i j, e i j = e j i)
    (hsc : IsSignCoherent e) (y : (σ → ℤ) →+ ℝ) {ω : List σ}
    (hω : ∀ i, 0 < y (stdWord e ω (stdRoot i))) {β : σ → ℤ} (hβ : rootForm e β β = -2) :
    0 < y β ↔ ∃ n, IsPositiveVector n ∧ β = stdWord e ω n := by
  have hy : ∀ n, y (stdWord e ω n) = ∑ i, n i * y (stdWord e ω (stdRoot i)) := fun n => by
    rw [stdWord_sum, map_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [map_zsmul, zsmul_eq_mul]
  constructor
  · intro hpos
    set n := stdWord e ω.reverse β
    have hβn : stdWord e ω n = β := by
      simp only [n, ← reflectWord_rootForm]
      simpa using reflectWord_reverse_apply (b := rootForm e) (α := stdRoot)
        (fun i => rootForm_stdRoot_self e i) ω.reverse β
    have hn : rootForm e n n = -2 := by rw [← rootForm_stdWord he ω n, hβn, hβ]
    refine ⟨n, ?_, hβn.symm⟩
    rcases hsc _ hn with h | h
    · exact ⟨h, fun h0 => by simp [h0] at hn⟩
    · exfalso
      rw [← hβn, hy] at hpos
      have : ∑ i, (n i : ℝ) * y (stdWord e ω (stdRoot i)) ≤ 0 :=
        Finset.sum_nonpos fun i _ => mul_nonpos_of_nonpos_of_nonneg (by exact_mod_cast h i)
          (hω i).le
      linarith
  · rintro ⟨n, hn, rfl⟩
    rw [hy]
    obtain ⟨j, hj⟩ : ∃ j, n j ≠ 0 := by
      by_contra! h
      exact hn.2 (funext h)
    refine Finset.sum_pos' (fun i _ => mul_nonneg (by exact_mod_cast hn.1 i) (hω i).le)
      ⟨j, Finset.mem_univ j, mul_pos ?_ (hω j)⟩
    exact_mod_cast lt_of_le_of_ne (hn.1 j) (Ne.symm hj)

/-! ### Affine type: transitivity on alcoves -/

/-- **The root form of a full subquiver.** For a vector vanishing at a vertex `i₀`, the root
form is that of the full subquiver on the other vertices. -/
theorem rootForm_restrict {i₀ : σ} {v : σ → ℤ} (hv : v i₀ = 0) :
    rootForm e v v =
      rootForm (fun a b : {j // j ≠ i₀} => e a b) (fun a => v a) (fun a => v a) := by
  have hsum : ∀ f : σ → ℤ, f i₀ = 0 → ∑ i, f i = ∑ a : {j // j ≠ i₀}, f a := by
    intro f hf
    rw [← Fintype.sum_subtype_add_sum_subtype (fun j => j ≠ i₀) f]
    have : ∑ a : {j // ¬j ≠ i₀}, f a = 0 := Finset.sum_eq_zero fun a _ => by
      rw [show (a : σ) = i₀ from not_not.1 a.2, hf]
    rw [this, add_zero]
  rw [rootForm_apply_self, rootForm_apply_self]
  simp only [dotProduct, mulVec]
  rw [hsum _ (by simp [hv])]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [hsum _ (by simp [hv])]
  congr 1
  refine Finset.sum_congr rfl fun b _ => ?_
  simp [rootMatrix, Subtype.ext_iff]

/-- **Affine type** with null root `δ`: the root form is negative semidefinite, `δ` has positive
coordinates and lies in its radical, and every isotropic vector is an integral multiple of `δ`.
This is a connected affine (extended Dynkin) diagram. -/
structure IsAffineType (e : σ → σ → ℕ) (δ : σ → ℤ) : Prop where
  pos : ∀ i, 0 < δ i
  nonpos : ∀ v : σ → ℤ, rootForm e v v ≤ 0
  radical : ∀ v : σ → ℤ, rootForm e δ v = 0
  eq_smul_of_isotropic : ∀ v : σ → ℤ, rootForm e v v = 0 → ∃ k : ℤ, v = k • δ

namespace IsAffineType

variable {δ : σ → ℤ} (h : IsAffineType e δ) (he : ∀ i j, e i j = e j i)
include h he

/-- An affine root form is sign coherent. -/
theorem isSignCoherent : IsSignCoherent e :=
  isSignCoherent_of_posSemidef e he h.nonpos fun v hv => by
    obtain ⟨k, rfl⟩ := h.eq_smul_of_isotropic v hv
    rcases eq_or_ne k 0 with rfl | hk
    · exact Or.inl (zero_smul _ _)
    · exact Or.inr fun i => by simp [hk, (h.pos i).ne']

omit he in
/-- The simple reflections fix the null root. -/
theorem stdReflect_null (i : σ) : stdReflect e i δ = δ := by
  rw [← reflect_rootForm, reflect_apply, h.radical, zero_smul, add_zero]

omit he in
/-- The root form restricted to the vectors vanishing at a vertex `i₀`, as the root form of the
full subquiver on the other vertices, is negative definite. -/
theorem isFiniteType_restrict (i₀ : σ) :
    IsFiniteType (fun a b : {j // j ≠ i₀} => e a b) := by
  intro v' hv'
  let v : σ → ℤ := fun j => if hj : j = i₀ then 0 else v' ⟨j, hj⟩
  have hvi : v i₀ = 0 := by simp [v]
  have hrestr : (fun a : {j // j ≠ i₀} => v a) = v' := funext fun a => by simp [v, a.2]
  rw [← hrestr, ← rootForm_restrict hvi]
  refine lt_of_le_of_ne (h.nonpos v) fun h0 => hv' ?_
  obtain ⟨k, hk⟩ := h.eq_smul_of_isotropic v h0
  have hk0 : k = 0 := by
    have := congr_fun hk i₀
    simp only [hvi, Pi.smul_apply, smul_eq_mul, zero_eq_mul] at this
    exact this.resolve_right (h.pos i₀).ne'
  rw [← hrestr, hk, hk0, zero_smul]
  rfl

/-- **Finitely many positive roots of negative charge.** If `y(δ) > 0`, the form `y` is negative
on finitely many positive roots. Fix a vertex `i₀` and put `c = δ(i₀)`. For such a root `α`, the
vector `β = c α - α(i₀) δ` vanishes at `i₀` and has norm `-2c²`, so it lies in a finite set by
negative definiteness off `i₀`; and `α(i₀) y(δ) = c y(α) - y(β) < -y(β)` bounds `α(i₀)`. The pair
`(β, α(i₀))` determines `α`. -/
theorem finite_setOf_neg (y : (σ → ℤ) →+ ℝ) (hδ : 0 < y δ) :
    {v : σ → ℤ | IsPositiveVector v ∧ rootForm e v v = -2 ∧ y v < 0}.Finite := by
  rcases isEmpty_or_nonempty σ with hσ | ⟨⟨i₀⟩⟩
  · exact Set.toFinite _
  set c := δ i₀ with hc
  have hc0 : 0 < c := h.pos i₀
  let r : (σ → ℤ) → ({j // j ≠ i₀} → ℤ) := fun v a => v a
  let ext : ({j // j ≠ i₀} → ℤ) → σ → ℤ := fun β' j => if hj : j = i₀ then 0 else β' ⟨j, hj⟩
  let φ : (σ → ℤ) → ({j // j ≠ i₀} → ℤ) × ℤ := fun α => (r (c • α - α i₀ • δ), α i₀)
  have hS := (h.isFiniteType_restrict i₀).finite_setOf_le_rootForm
    (fun _ _ => he _ _) (2 * c ^ 2)
  obtain ⟨m, hm⟩ := (hS.image fun β' => y (ext β')).bddBelow
  set M : ℕ := ⌈-m / y δ⌉₊
  have hinj : Function.Injective φ := by
    intro α α' hαα'
    simp only [φ, Prod.mk.injEq] at hαα'
    obtain ⟨h1, h2⟩ := hαα'
    ext j
    by_cases hj : j = i₀
    · subst hj; exact h2
    · have := congr_fun h1 ⟨j, hj⟩
      simp only [r, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, h2] at this
      exact mul_left_cancel₀ hc0.ne' (by linarith)
  refine ((hS.prod (Set.finite_Icc (0 : ℤ) M)).preimage hinj.injOn).subset ?_
  rintro α ⟨hpos, hn, hneg⟩
  set β := c • α - α i₀ • δ with hβ
  have hβi : β i₀ = 0 := by simp [hβ, hc, mul_comm]
  have hrad' : ∀ v, rootForm e v δ = 0 := fun v => by rw [rootForm_symm e he, h.radical]
  have hβn : rootForm e β β = -2 * c ^ 2 := by
    simp only [hβ, map_sub, map_zsmul, LinearMap.sub_apply, LinearMap.smul_apply, h.radical,
      hrad', smul_eq_mul, hn]
    ring
  have hextβ : ext (r β) = β := funext fun j => by
    by_cases hj : j = i₀
    · subst hj; simp [ext, hβi]
    · simp [ext, r, hj]
  have hmβ : m ≤ y β := by
    have := hm ⟨r β, ?_, rfl⟩
    · change m ≤ y (ext (r β)) at this
      rwa [hextβ] at this
    · show -(2 * c ^ 2) ≤ rootForm _ (r β) (r β)
      rw [← rootForm_restrict hβi, hβn]
      linarith
  have hyβ : y β = c * y α - α i₀ * y δ := by
    rw [hβ, map_sub, map_zsmul, map_zsmul, zsmul_eq_mul, zsmul_eq_mul]
  refine ⟨?_, hpos.1 i₀, ?_⟩
  · show -(2 * c ^ 2) ≤ rootForm _ (r β) (r β)
    rw [← rootForm_restrict hβi, hβn]
    linarith
  · have hlt : (α i₀ : ℝ) * y δ < -m := by
      have : (c : ℝ) * y α < 0 := mul_neg_of_pos_of_neg (by exact_mod_cast hc0) hneg
      linarith
    have hle : (α i₀ : ℝ) ≤ M :=
      ((lt_div_iff₀ hδ).2 (by linarith)).le.trans (Nat.le_ceil _)
    exact_mod_cast hle

/-- **The affine Weyl group acts transitively on the alcoves.** Let `y` be an additive form on
`ℤ^σ` with `y(δ) > 0` which vanishes on no real root (a vector of norm `-2`); then `y / y(δ)` lies
in an open alcove. Some word `ω` of simple reflections makes `y ∘ ω` positive on every simple
root, and `y ∘ ω` takes the same value `y(δ)` at `δ`. -/
theorem exists_stdWord_pos (y : (σ → ℤ) →+ ℝ) (hδ : 0 < y δ)
    (hy : ∀ v, rootForm e v v = -2 → y v ≠ 0) :
    ∃ ω : List σ, ∀ i, 0 < y (stdWord e ω (stdRoot i)) :=
  exists_stdWord_pos_of_descent he (h.isSignCoherent he)
    (fun y => 0 < y δ ∧ ∀ v, rootForm e v v = -2 → y v ≠ 0)
    (fun i y hy => ⟨by rw [reflectForm_apply, h.stdReflect_null]; exact hy.1,
      fun v hv => by
        rw [reflectForm_apply]; exact hy.2 _ (by rw [rootForm_stdReflect e he, hv])⟩)
    (fun _ hy => hy.2) (fun y hy => h.finite_setOf_neg he y hy.1) y ⟨hδ, hy⟩

omit he in
/-- Words of simple reflections fix the null root. -/
theorem stdWord_null (ω : List σ) : stdWord e ω δ = δ := by
  induction ω with
  | nil => rfl
  | cons i ω ih => rw [stdWord_cons, ih, h.stdReflect_null]

end IsAffineType

end Quiver
