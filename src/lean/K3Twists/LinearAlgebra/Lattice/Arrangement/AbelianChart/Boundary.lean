/-
Copyright (c) 2026 Chris Dare. All rights reserved.
Released under the MIT license.
-/
import K3Twists.LinearAlgebra.Lattice.Arrangement.AbelianChart

/-!
# The boundary of the closure of the positive frames

Let `B` be a symmetric bilinear form on a real space `V` and `Ω = a + i b` a charge whose real
and imaginary parts span a positive semidefinite space `W` (`IsPosSemidefPair`). In the chart of
`LinearAlgebra/Lattice/Arrangement/AbelianChart.lean` these are the frames of the points of the
closure `M` of the period domain of signature `(2, ρ)`, and the boundary `∂M` is where `W` is
not a positive plane. This file classifies the boundary points, gives their limit masses, and
shows where the period map of the period domain does not extend to `M`.

## The boundary strata

By `(dim W, dim rad W)` the frames fall into five types (`isPosSemidefPair_cases`), each with a
normal form of `Ω` up to `ℂ*`:

| type | `(dim W, dim rad W)` | normal form | predicate |
|---|---|---|---|
| interior | `(2, 0)` | | `IsPosPlane` |
| I | `(1, 0)` | `c w`, `B(w, w) > 0` | `IsPosLine` |
| II | `(1, 1)` | `c n`, `B(n, n) = 0` | `IsNullLine` |
| III | `(2, 1)` | `c (n + τ w)`, `n ⊥ w`, `τ ∉ ℝ` | `IsDegeneratePlane` |
| IV | `(2, 2)` | `n₁ + i n₂`, isotropic plane | `IsIsotropicPlane` |

The types are told apart by linear independence of `a, b` and the Gram matrix (`invariants`
lemmas, e.g. `IsDegeneratePlane.invariants`), and the radical of `W` is its set of null vectors
(`IsPosSemidefPair.bilin_eq_zero`). The **limit mass** of a class `v` at a point
`c (n + τ w)` is `‖c‖ ‖(n, v) + τ (w, v)‖` (`norm_pairCharge_of_eq`), so the classes of `n` are
massless at type III and the classes of the plane at type IV.

In the chart: a point of `M` lies in the period domain iff its frame spans a positive plane
(`AbelianChart.mem_chartDomain_iff_isPosPlane`: on the circle `‖z‖ = 1` there is none,
`AbelianChart.not_isPosPlane_of_norm_eq_one`), so the frame of a boundary point is of type I–IV
(`AbelianChart.boundary_cases`, with the converse `AbelianChart.not_mem_chartDomain_of_boundary`)
and its limit mass is `AbelianChart.norm_charge_of_eq`. **Type III is dense in the boundary** at
the level of frames (`AbelianChart.mem_closure_isDegeneratePlane`, for `ρ ≥ 1`): a point `c w` of
type I is the limit of `c (w + i r n)` for a null `n ⊥ w`, a point `c n` of type II of
`c (n + i r w)` for a positive `w ⊥ n`, and an isotropic plane `n₁ + i n₂` of
`n₁ + i (n₂ + r w')` for `w' ⊥ n₁` with `(n₂, w') > 0` (`mem_closure_isDegeneratePlane_of_posLine`
and its two companions); the vectors `n`, `w` and `w'` exist in signature `(2, ρ)`.

## The period point

For a frame `(a, b)` with Gram matrix `G` the period point of the plane `P = ⟨a, b⟩` is the class
of the symmetric tensor `Σ (adj G)^{ij} e_i ⊗ e_j` (`adjGramForm`). **The adjugate-Gram formula**
`adjGramForm_eq_bilin_adjGramProj` writes it as `B(adjGramProj x, y)`, where `adjGramProj / det G`
is the orthogonal projection `π_P` (`bilin_adjGramProj_left`, `bilin_adjGramProj_right`,
`adjGramProj_smul_add`); a change of frame multiplies it by `(det g)²`
(`adjGramForm_smul_add_smul`). It is continuous in the frame (`continuous_adjGramForm`), nonzero
on positive planes (`adjGramForm_ne_zero`), and zero at the points of types I, II and IV
(`adjGramForm_eq_zero_of_not_linearIndependent`, `IsIsotropicPlane.adjGramForm_eq_zero`). Limits
of the period point are limits up to positive scale (`TendstoUpToScale`), which are unique up to
scale (`TendstoUpToScale.exists_eq_smul`).

* **Type III**: at `c (n + τ w)` the period form is `(‖c‖² Im τ)² B(w, w) n ⊗ n`
  (`adjGramForm_of_normalForm`), so along any frames tending to it the period tends to `[n ⊗ n]`
  (`tendstoUpToScale_of_tendsto_normalForm`): the period map extends continuously there.
* **Type I**: along `w + (i/k) w'` and `w + (i/k) w''`, both tending to `w`
  (`tendsto_inv_smul_family`), the periods are the constant planes `⟨w, w'⟩` and `⟨w, w''⟩`, and
  for different planes and nondegenerate `B` no form is a limit of both
  (`not_exists_tendstoUpToScale_posLine`): the period map does not extend at any point of type I.
* **Type IV**: along `(n₁ + t ε n₁') + i (n₂ + t η n₂')`, `t → 0⁺`, with `(n_i, n_j') = δ_ij`
  (`IsotropicFrame`), all tending to `n₁ + i n₂` (`tendsto_isotropic_family`) and positive planes
  for small `t` (`eventually_isPosPlane_isotropic`), the period tends to
  `[η n₁ ⊗ n₁ + ε n₂ ⊗ n₂]` (`tendsto_adjGramForm_isotropic`), which depends on `ε : η`
  (`not_exists_tendstoUpToScale_isotropic`): the period map does not extend at an isotropic plane.

Not here: the orbit statements for `SO₀(2, ρ)` (each type a single orbit, the dimensions), the
density of type III in the boundary of the chart closure itself rather than among frames (it
needs the chart of a frame and the orientation of the approximating frames), and the
non-extension at type II for `ρ ≥ 2`.
-/

open Filter Topology Set

namespace Mukai

section Pairs

variable {V : Type*} [AddCommGroup V] [Module ℝ V] (B : LinearMap.BilinForm ℝ V)

/-- The charge `v ↦ B(a, v) + i B(b, v)` of `Ω = a + i b`. -/
def pairCharge (a b v : V) : ℂ := (B a v : ℂ) + B b v * Complex.I

/-- The real span of `a` and `b` is **positive semidefinite**. -/
def IsPosSemidefPair (a b : V) : Prop :=
  ∀ s t : ℝ, 0 ≤ B (s • a + t • b) (s • a + t • b)

/-- **Type I**: `Ω = a + i b = c w` with `B(w, w) > 0`, `c ∈ ℂ*`; the span is a positive line. -/
def IsPosLine (a b : V) : Prop :=
  ∃ (w : V) (c : ℂ), 0 < B w w ∧ c ≠ 0 ∧ a = c.re • w ∧ b = c.im • w

/-- **Type II**: `Ω = c n` with `n ≠ 0` null, `c ∈ ℂ*`; the span is a null line. -/
def IsNullLine (a b : V) : Prop :=
  ∃ (n : V) (c : ℂ), n ≠ 0 ∧ B n n = 0 ∧ c ≠ 0 ∧ a = c.re • n ∧ b = c.im • n

/-- **Type III**: `Ω = c (n + τ w)` with `n ≠ 0` null, `n ⊥ w`, `B(w, w) > 0`, `c ∈ ℂ*` and
`τ ∉ ℝ`; the span is a degenerate plane whose radical is the line of `n`. -/
def IsDegeneratePlane (a b : V) : Prop :=
  ∃ (n w : V) (c τ : ℂ), n ≠ 0 ∧ B n n = 0 ∧ B n w = 0 ∧ 0 < B w w ∧ c ≠ 0 ∧ τ.im ≠ 0 ∧
    a = c.re • n + (c * τ).re • w ∧ b = c.im • n + (c * τ).im • w

/-- **Type IV**: `a` and `b` are independent and span an isotropic plane. Its normal form is
`Ω = n₁ + τ n₂` with `n₁ = a`, `n₂ = b`, `τ = i`. -/
def IsIsotropicPlane (a b : V) : Prop :=
  LinearIndependent ℝ ![a, b] ∧ B a a = 0 ∧ B a b = 0 ∧ B b b = 0

variable {B}

theorem bilin_smul_add_smul_self (hB : ∀ x y, B x y = B y x) (a b : V) (s t : ℝ) :
    B (s • a + t • b) (s • a + t • b) = s ^ 2 * B a a + 2 * s * t * B a b + t ^ 2 * B b b := by
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, hB b a]
  ring

/-- **The limit mass in normal form.** If `Ω = a + i b = c (n + τ w)`, the charge of a class `v`
is `c ((n, v) + τ (w, v))`. -/
theorem pairCharge_of_eq {a b n w : V} {c τ : ℂ} (ha : a = c.re • n + (c * τ).re • w)
    (hb : b = c.im • n + (c * τ).im • w) (v : V) :
    pairCharge B a b v = c * (B n v + τ * B w v) := by
  subst ha hb
  apply Complex.ext <;>
    simp [pairCharge, Complex.mul_re, Complex.mul_im] <;> ring

/-- The limit mass `‖Z(v)‖ = ‖c‖ ‖(n, v) + τ (w, v)‖` at a point in normal form. -/
theorem norm_pairCharge_of_eq {a b n w : V} {c τ : ℂ} (ha : a = c.re • n + (c * τ).re • w)
    (hb : b = c.im • n + (c * τ).im • w) (v : V) :
    ‖pairCharge B a b v‖ = ‖c‖ * ‖(B n v : ℂ) + τ * B w v‖ := by
  rw [pairCharge_of_eq ha hb, norm_mul]

/-- A positive semidefinite pair, in terms of its Gram matrix. -/
theorem isPosSemidefPair_iff (hB : ∀ x y, B x y = B y x) {a b : V} :
    IsPosSemidefPair B a b ↔ 0 ≤ B a a ∧ 0 ≤ B b b ∧ B a b ^ 2 ≤ B a a * B b b := by
  constructor
  · intro h
    have h11 : 0 ≤ B a a := by simpa using h 1 0
    have h22 : 0 ≤ B b b := by simpa using h 0 1
    refine ⟨h11, h22, ?_⟩
    rcases h11.lt_or_eq with h11 | h11
    · have := h (B a b) (-B a a)
      rw [bilin_smul_add_smul_self hB] at this
      have e : (B a b) ^ 2 * B a a + 2 * B a b * -B a a * B a b + (-B a a) ^ 2 * B b b =
          B a a * (B a a * B b b - B a b ^ 2) := by ring
      rw [e] at this
      nlinarith [nonneg_of_mul_nonneg_right this h11]
    · rw [← h11, zero_mul]
      by_contra hne
      have h12 : B a b ≠ 0 := fun h0 => hne (by rw [h0]; simp)
      have := h (-(B b b + 1) / (2 * B a b)) 1
      rw [bilin_smul_add_smul_self hB, ← h11] at this
      have e : (-(B b b + 1) / (2 * B a b)) ^ 2 * 0 + 2 * (-(B b b + 1) / (2 * B a b)) * 1 *
          B a b + 1 ^ 2 * B b b = -1 := by field_simp; ring
      linarith
  · rintro ⟨h11, h22, hdet⟩ s t
    rw [bilin_smul_add_smul_self hB]
    rcases h11.lt_or_eq with h11 | h11
    · have key : B a a * (s ^ 2 * B a a + 2 * s * t * B a b + t ^ 2 * B b b) =
          (s * B a a + t * B a b) ^ 2 + t ^ 2 * (B a a * B b b - B a b ^ 2) := by ring
      have : 0 ≤ B a a * (s ^ 2 * B a a + 2 * s * t * B a b + t ^ 2 * B b b) := by
        rw [key]; nlinarith [sq_nonneg (s * B a a + t * B a b), sq_nonneg t]
      exact nonneg_of_mul_nonneg_right this h11
    · have h12 : B a b = 0 := by
        rw [← h11, zero_mul] at hdet; exact pow_eq_zero_iff two_ne_zero |>.1
          (le_antisymm hdet (sq_nonneg _))
      rw [← h11, h12]; nlinarith [sq_nonneg t]

/-- A positive plane, in terms of its Gram matrix. -/
theorem isPosPlane_iff (hB : ∀ x y, B x y = B y x) {a b : V} :
    IsPosPlane B a b ↔ 0 < B a a ∧ B a b ^ 2 < B a a * B b b := by
  constructor
  · intro h
    exact ⟨by simpa using h 1 0 (Or.inl one_ne_zero), by
      have := gram_det_pos_of_isPosPlane hB h; linarith⟩
  · rintro ⟨h11, hdet⟩ s t hst
    rw [bilin_smul_add_smul_self hB]
    have key : B a a * (s ^ 2 * B a a + 2 * s * t * B a b + t ^ 2 * B b b) =
        (s * B a a + t * B a b) ^ 2 + t ^ 2 * (B a a * B b b - B a b ^ 2) := by ring
    rcases eq_or_ne t 0 with rfl | ht
    · have hs : s ≠ 0 := hst.resolve_right (by simp)
      have := pow_pos (abs_pos.2 hs) 2; rw [sq_abs] at this
      simp only [mul_zero, zero_mul, add_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
        zero_pow]
      positivity
    · have := pow_pos (abs_pos.2 ht) 2; rw [sq_abs] at this
      have : 0 < B a a * (s ^ 2 * B a a + 2 * s * t * B a b + t ^ 2 * B b b) := by
        rw [key]; nlinarith [sq_nonneg (s * B a a + t * B a b)]
      exact pos_of_mul_pos_right this h11.le

/-- **Null vectors of a positive semidefinite span lie in its radical.** So the radical of the
span `W` of `a, b` is its set of null vectors: `0` for a positive plane and type I, the line of
`n` for type III, and all of `W` for types II and IV. -/
theorem IsPosSemidefPair.bilin_eq_zero (hB : ∀ x y, B x y = B y x) {a b : V}
    (h : IsPosSemidefPair B a b) {s t : ℝ} (hx : B (s • a + t • b) (s • a + t • b) = 0)
    (s' t' : ℝ) : B (s • a + t • b) (s' • a + t' • b) = 0 := by
  set x := s • a + t • b
  set y := s' • a + t' • b
  have hy : 0 ≤ B y y := h s' t'
  have key : ∀ r : ℝ, 0 ≤ 2 * r * B x y + r ^ 2 * B y y := by
    intro r
    have := h (s + r * s') (t + r * t')
    have e : (s + r * s') • a + (t + r * t') • b = x + r • y := by
      simp only [x, y]; module
    rw [e] at this
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, hx,
      hB y x] at this
    linarith
  have h1 := key (-B x y / (B y y + 1))
  have hpos : 0 < B y y + 1 := by linarith
  have e : 2 * (-B x y / (B y y + 1)) * B x y + (-B x y / (B y y + 1)) ^ 2 * B y y =
      -(B x y ^ 2 * (B y y + 2)) / (B y y + 1) ^ 2 := by
    field_simp; ring
  rw [e] at h1
  have h2 : 0 ≤ -(B x y ^ 2 * (B y y + 2)) := by
    have := mul_nonneg h1 (sq_nonneg (B y y + 1))
    rwa [div_mul_cancel₀ _ (pow_ne_zero 2 hpos.ne')] at this
  have h3 : B x y ^ 2 ≤ 0 := by nlinarith [sq_nonneg (B x y)]
  exact pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm h3 (sq_nonneg _))

/-! ### The five types and their invariants -/

theorem not_linearIndependent_of_eq {a b w : V} {c : ℂ} (hc : c ≠ 0) (ha : a = c.re • w)
    (hb : b = c.im • w) : ¬LinearIndependent ℝ ![a, b] := by
  rw [LinearIndependent.pair_iff]
  intro h
  have := h c.im (-c.re) (by rw [ha, hb]; module)
  exact hc (Complex.ext (by simpa using this.2) (by simpa using this.1))

/-- A positive line is spanned by dependent vectors, and its Gram matrix is not zero. -/
theorem IsPosLine.invariants {a b : V} (h : IsPosLine B a b) :
    ¬LinearIndependent ℝ ![a, b] ∧ ¬(B a a = 0 ∧ B b b = 0) := by
  obtain ⟨w, c, hw, hc, ha, hb⟩ := h
  refine ⟨not_linearIndependent_of_eq hc ha hb, fun ⟨h1, h2⟩ => hc ?_⟩
  rw [ha] at h1; rw [hb] at h2
  simp only [map_smul, LinearMap.smul_apply, smul_eq_mul] at h1 h2
  have h1' : c.re = 0 := by
    rcases mul_eq_zero.1 h1 with h | h
    · exact h
    · rcases mul_eq_zero.1 h with h | h
      · exact h
      · exact absurd h hw.ne'
  have h2' : c.im = 0 := by
    rcases mul_eq_zero.1 h2 with h | h
    · exact h
    · rcases mul_eq_zero.1 h with h | h
      · exact h
      · exact absurd h hw.ne'
  exact Complex.ext h1' h2'

/-- A null line is spanned by dependent vectors, and its Gram matrix is zero. -/
theorem IsNullLine.invariants {a b : V} (h : IsNullLine B a b) :
    ¬LinearIndependent ℝ ![a, b] ∧ B a a = 0 ∧ B a b = 0 ∧ B b b = 0 := by
  obtain ⟨n, c, -, hn, hc, ha, hb⟩ := h
  refine ⟨not_linearIndependent_of_eq hc ha hb, ?_, ?_, ?_⟩ <;>
    simp [ha, hb, hn]

theorem linearIndependent_of_frame {n w : V} (hn : n ≠ 0) (hnw : B n w = 0) (hw : 0 < B w w)
    {α β γ δ : ℝ} (hdet : α * δ - β * γ ≠ 0) :
    LinearIndependent ℝ ![α • n + β • w, γ • n + δ • w] := by
  rw [LinearIndependent.pair_iff]
  intro s t hst
  have e : (s * α + t * γ) • n + (s * β + t * δ) • w = 0 := by
    rw [← hst]; module
  have hw' : s * β + t * δ = 0 := by
    have := congrArg (fun x => B x w) e
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, hnw,
      mul_zero, zero_add, map_zero, LinearMap.zero_apply] at this
    exact (mul_eq_zero.1 this).resolve_right hw.ne'
  have hn' : s * α + t * γ = 0 := by
    rw [hw', zero_smul, add_zero] at e
    exact (smul_eq_zero.1 e).resolve_right hn
  constructor
  · by_contra hs
    apply hdet
    have h1 : α = -(t * γ) / s := by field_simp; linarith
    have h2 : β = -(t * δ) / s := by field_simp; linarith
    rw [h1, h2]; field_simp; ring
  · by_contra ht
    apply hdet
    have h1 : γ = -(s * α) / t := by field_simp; linarith
    have h2 : δ = -(s * β) / t := by field_simp; linarith
    rw [h1, h2]; field_simp; ring

theorem normSq_mul_im_eq (c τ : ℂ) :
    c.re * (c * τ).im - (c * τ).re * c.im = Complex.normSq c * τ.im := by
  simp only [Complex.mul_im, Complex.mul_re, Complex.normSq_apply]; ring

/-- A degenerate plane is spanned by independent vectors, and its Gram matrix is nonzero of
determinant zero. -/
theorem IsDegeneratePlane.invariants (hB : ∀ x y, B x y = B y x) {a b : V}
    (h : IsDegeneratePlane B a b) :
    LinearIndependent ℝ ![a, b] ∧ B a b ^ 2 = B a a * B b b ∧ ¬(B a a = 0 ∧ B b b = 0) := by
  obtain ⟨n, w, c, τ, hn0, hn, hnw, hw, hc, hτ, ha, hb⟩ := h
  have hwn : B w n = 0 := by rw [hB]; exact hnw
  have hdet : c.re * (c * τ).im - (c * τ).re * c.im ≠ 0 := by
    rw [normSq_mul_im_eq]
    exact mul_ne_zero (Complex.normSq_pos.2 hc).ne' hτ
  refine ⟨ha ▸ hb ▸ linearIndependent_of_frame hn0 hnw hw hdet, ?_, fun ⟨h1, h2⟩ => ?_⟩
  · rw [ha, hb]
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, hn,
      hnw, hwn]
    ring
  · rw [ha] at h1; rw [hb] at h2
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, hn,
      hnw, hwn, mul_zero, zero_add, add_zero] at h1 h2
    have h1' : (c * τ).re = 0 := by
      rcases mul_eq_zero.1 h1 with h | h
      · exact h
      · rcases mul_eq_zero.1 h with h | h
        · exact h
        · exact absurd h hw.ne'
    have h2' : (c * τ).im = 0 := by
      rcases mul_eq_zero.1 h2 with h | h
      · exact h
      · rcases mul_eq_zero.1 h with h | h
        · exact h
        · exact absurd h hw.ne'
    apply hdet; rw [h1', h2']; ring

/-- A positive plane is spanned by independent vectors, with Gram determinant positive. -/
theorem IsPosPlane.invariants (hB : ∀ x y, B x y = B y x) {a b : V} (h : IsPosPlane B a b) :
    LinearIndependent ℝ ![a, b] ∧ B a b ^ 2 < B a a * B b b := by
  refine ⟨LinearIndependent.pair_iff.2 fun s t hst => ?_, ((isPosPlane_iff hB).1 h).2⟩
  by_contra hne
  have := h s t (by tauto)
  rw [hst] at this
  simp at this

/-- The four boundary types are not positive planes. -/
theorem not_isPosPlane_of_boundary (hB : ∀ x y, B x y = B y x) {a b : V}
    (h : IsPosLine B a b ∨ IsNullLine B a b ∨ IsDegeneratePlane B a b ∨
      IsIsotropicPlane B a b) : ¬IsPosPlane B a b := by
  intro hP
  obtain ⟨hind, hdet⟩ := hP.invariants hB
  rcases h with h | h | h | h
  · exact h.invariants.1 hind
  · exact h.invariants.1 hind
  · linarith [(h.invariants hB).2.1]
  · obtain ⟨-, h1, h2, h3⟩ := h
    rw [h1, h2, h3] at hdet; norm_num at hdet

/-! ### The classification -/

/-- Dependent vectors, not both zero, are real multiples `c.re • w`, `c.im • w` of one vector. -/
theorem exists_line_of_not_linearIndependent {a b : V} (h : ¬LinearIndependent ℝ ![a, b])
    (h0 : a ≠ 0 ∨ b ≠ 0) : ∃ (w : V) (c : ℂ), w ≠ 0 ∧ c ≠ 0 ∧ a = c.re • w ∧ b = c.im • w := by
  rw [LinearIndependent.pair_iff] at h
  push Not at h
  obtain ⟨s, t, hst, hne⟩ := h
  by_cases ha : a = 0
  · refine ⟨b, Complex.I, h0.resolve_left (not_not.2 ha), Complex.I_ne_zero, ?_, ?_⟩ <;>
      simp [ha]
  · have ht : t ≠ 0 := by
      rintro rfl
      rw [zero_smul, add_zero] at hst
      exact hne (smul_eq_zero.1 hst |>.resolve_right ha) rfl
    refine ⟨a, ⟨1, -s / t⟩, ha, fun h => by simpa using congrArg Complex.re h, by simp, ?_⟩
    show b = (-s / t) • a
    have : t • b = -(s • a) := eq_neg_of_add_eq_zero_right hst
    calc b = t⁻¹ • (t • b) := by rw [smul_smul, inv_mul_cancel₀ ht, one_smul]
      _ = (-s / t) • a := by rw [this, smul_neg, smul_smul, ← neg_smul, neg_div, div_eq_inv_mul]

/-- **The classification of the closure.** A positive semidefinite pair `(a, b) ≠ 0` spans a
positive plane (an interior point), or is of type I (a positive line), II (a null line), III (a
degenerate plane with one null direction) or IV (an isotropic plane). In terms of
`(dim W, dim rad W)` these are `(2, 0)`, `(1, 0)`, `(1, 1)`, `(2, 1)` and `(2, 2)`. -/
theorem isPosSemidefPair_cases (hB : ∀ x y, B x y = B y x) {a b : V}
    (h : IsPosSemidefPair B a b) (h0 : a ≠ 0 ∨ b ≠ 0) :
    IsPosPlane B a b ∨ IsPosLine B a b ∨ IsNullLine B a b ∨ IsDegeneratePlane B a b ∨
      IsIsotropicPlane B a b := by
  obtain ⟨h11, h22, hdet⟩ := (isPosSemidefPair_iff hB).1 h
  by_cases hind : LinearIndependent ℝ ![a, b]
  · by_cases hpos : B a b ^ 2 < B a a * B b b
    · left
      refine (isPosPlane_iff hB).2 ⟨lt_of_le_of_ne h11 fun h => ?_, hpos⟩
      rw [← h, zero_mul] at hpos; exact absurd hpos (not_lt.2 (sq_nonneg _))
    have hdet0 : B a b ^ 2 = B a a * B b b := le_antisymm hdet (not_lt.1 hpos)
    have ha0 : a ≠ 0 := hind.ne_zero 0
    rcases h11.lt_or_eq with h11 | h11
    · -- type III with `n = B(a, a) b - B(a, b) a` and `w = a`
      right; right; right; left
      refine ⟨B a a • b - B a b • a, a, ⟨0, 1 / B a a⟩, ⟨B a b, -B a a⟩, ?_, ?_, ?_, h11,
        fun h => by simpa [h11.ne'] using congrArg Complex.im h, by simp [h11.ne'], ?_, ?_⟩
      · intro h
        have := (LinearIndependent.pair_iff.1 hind) (-B a b) (B a a)
          (by rw [← h]; module)
        exact h11.ne' this.2
      · simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul,
          hB b a]
        linear_combination (-B a a) * hdet0
      · simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul,
          hB b a]
        ring
      · simp only [Complex.mul_re, zero_mul, one_div, zero_sub, mul_neg, neg_neg,
          inv_mul_cancel₀ h11.ne', zero_smul, zero_add, one_smul]
      · simp only [Complex.mul_im, zero_mul, one_div, zero_add]
        rw [smul_sub, smul_smul, smul_smul, inv_mul_cancel₀ h11.ne', one_smul, sub_add_cancel]
    · have h12 : B a b = 0 := by
        rw [← h11, zero_mul] at hdet; exact pow_eq_zero_iff two_ne_zero |>.1
          (le_antisymm hdet (sq_nonneg _))
      rcases h22.lt_or_eq with h22 | h22
      · -- type III with `n = a`, `w = b`, `Ω = n + i w`
        right; right; right; left
        refine ⟨a, b, 1, Complex.I, ha0, h11.symm, h12, h22, one_ne_zero, by simp, ?_, ?_⟩ <;>
          simp
      · right; right; right; right
        exact ⟨hind, h11.symm, h12, h22.symm⟩
  · obtain ⟨w, c, hw0, hc, ha, hb⟩ := exists_line_of_not_linearIndependent hind h0
    have hww : 0 ≤ B w w := by
      have e1 : B a a = c.re ^ 2 * B w w := by
        rw [ha]; simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]; ring
      have e2 : B b b = c.im ^ 2 * B w w := by
        rw [hb]; simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]; ring
      by_contra hneg
      push Not at hneg
      have hr : c.re = 0 := by
        by_contra hr
        have := pow_pos (abs_pos.2 hr) 2; rw [sq_abs] at this; nlinarith
      have hi : c.im = 0 := by
        by_contra hi
        have := pow_pos (abs_pos.2 hi) 2; rw [sq_abs] at this; nlinarith
      exact hc (Complex.ext hr hi)
    rcases hww.lt_or_eq with hww | hww
    · exact Or.inr (Or.inl ⟨w, c, hww, hc, ha, hb⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨w, c, hw0, hww.symm, hc, ha, hb⟩))

/-! ### The period point: the adjugate of the Gram matrix -/

variable (B) in
/-- The Gram determinant `B(a, a) B(b, b) - B(a, b)²` of a pair. -/
def gramDet (a b : V) : ℝ := B a a * B b b - B a b ^ 2

variable (B) in
/-- `det G` times the orthogonal projection of `x` onto the plane of `a, b`: the coefficients of
`a` and `b` are the entries of `adj G` applied to `(B(a, x), B(b, x))`. -/
def adjGramProj (a b x : V) : V :=
  (B b b * B a x - B a b * B b x) • a + (B a a * B b x - B a b * B a x) • b

variable (B) in
/-- **The period point of a pair**: the symmetric tensor `Σ (adj G)^{ij} e_i ⊗ e_j` for the frame
`(e₁, e₂) = (a, b)` with Gram matrix `G`, as the bilinear form
`(x, y) ↦ Σ (adj G)^{ij} B(e_i, x) B(e_j, y)`. For a positive plane `P` it is `det G` times the
form `B(π_P x, y)` of the orthogonal projection (`adjGramForm_eq_bilin_adjGramProj`), and up to
positive scale it depends only on the plane (`adjGramForm_smul_add_smul`). -/
def adjGramForm (a b x y : V) : ℝ :=
  B b b * (B a x * B a y) - B a b * (B a x * B b y + B b x * B a y) + B a a * (B b x * B b y)

/-- **The adjugate-Gram formula**: the period form is `B(adj-projection of x, y)`. -/
theorem adjGramForm_eq_bilin_adjGramProj (a b x y : V) :
    adjGramForm B a b x y = B (adjGramProj B a b x) y := by
  simp only [adjGramForm, adjGramProj, map_add, map_smul, LinearMap.add_apply,
    LinearMap.smul_apply, smul_eq_mul]
  ring

/-- `x - adjGramProj x / det G` is orthogonal to `a`. -/
theorem bilin_adjGramProj_left (hB : ∀ x y, B x y = B y x) (a b x : V) :
    B (adjGramProj B a b x) a = gramDet B a b * B a x := by
  simp only [adjGramProj, gramDet, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
    smul_eq_mul, hB b a]
  ring

/-- `x - adjGramProj x / det G` is orthogonal to `b`. -/
theorem bilin_adjGramProj_right (a b x : V) :
    B (adjGramProj B a b x) b = gramDet B a b * B b x := by
  simp only [adjGramProj, gramDet, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
    smul_eq_mul]
  ring

/-- On the plane itself the adjugate projection is `det G` times the identity, so for a positive
plane `adjGramProj / det G` is the orthogonal projection onto it. -/
theorem adjGramProj_smul_add (hB : ∀ x y, B x y = B y x) (a b : V) (s t : ℝ) :
    adjGramProj B a b (s • a + t • b) = gramDet B a b • (s • a + t • b) := by
  simp only [adjGramProj, gramDet, map_add, map_smul, smul_eq_mul, hB b a]
  module

/-- **The period depends only on the plane**: a change of frame by a matrix `g` multiplies the
period form by `(det g)²`. -/
theorem adjGramForm_smul_add_smul (hB : ∀ x y, B x y = B y x) (n w : V) (α β γ δ : ℝ)
    (x y : V) :
    adjGramForm B (α • n + β • w) (γ • n + δ • w) x y =
      (α * δ - β * γ) ^ 2 * adjGramForm B n w x y := by
  simp only [adjGramForm, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
    smul_eq_mul, hB w n]
  ring

theorem adjGramForm_smul_right (a b : V) (k : ℝ) (x y : V) :
    adjGramForm B a (k • b) x y = k ^ 2 * adjGramForm B a b x y := by
  simp only [adjGramForm, map_smul, LinearMap.smul_apply, smul_eq_mul]
  ring

/-- At a frame `(n, w)` of a degenerate plane the period form is `B(w, w) n ⊗ n`. -/
theorem adjGramForm_of_frame {n w : V} (hn : B n n = 0) (hnw : B n w = 0) (x y : V) :
    adjGramForm B n w x y = B w w * (B n x * B n y) := by
  simp only [adjGramForm, hn, hnw]; ring

/-- **The period at a point of type III**: for `Ω = c (n + τ w)` the period form is
`(‖c‖² Im τ)² B(w, w) n ⊗ n`, a positive multiple of `n ⊗ n`. -/
theorem adjGramForm_of_normalForm (hB : ∀ x y, B x y = B y x) {a b n w : V} {c τ : ℂ}
    (hn : B n n = 0) (hnw : B n w = 0) (ha : a = c.re • n + (c * τ).re • w)
    (hb : b = c.im • n + (c * τ).im • w) (x y : V) :
    adjGramForm B a b x y = (Complex.normSq c * τ.im) ^ 2 * B w w * (B n x * B n y) := by
  rw [ha, hb, adjGramForm_smul_add_smul hB, normSq_mul_im_eq, adjGramForm_of_frame hn hnw]
  ring

/-- On a positive plane the period form is positive at `(a, a)`: `B(a, a) det G > 0`. -/
theorem adjGramForm_self_pos (hB : ∀ x y, B x y = B y x) {a b : V} (h : IsPosPlane B a b) :
    0 < adjGramForm B a b a a := by
  obtain ⟨h11, hdet⟩ := (isPosPlane_iff hB).1 h
  have e : adjGramForm B a b a a = B a a * (B a a * B b b - B a b ^ 2) := by
    simp only [adjGramForm, hB b a]; ring
  rw [e]; exact mul_pos h11 (by linarith)

theorem adjGramForm_ne_zero (hB : ∀ x y, B x y = B y x) {a b : V} (h : IsPosPlane B a b) :
    adjGramForm B a b ≠ 0 := fun h0 => by
  have := adjGramForm_self_pos hB h
  rw [h0] at this; exact lt_irrefl _ this

/-- **No period at a line**: the period form vanishes on dependent pairs (types I and II), so
the period point is not defined there. -/
theorem adjGramForm_eq_zero_of_not_linearIndependent {a b : V}
    (h : ¬LinearIndependent ℝ ![a, b]) : adjGramForm B a b = 0 := by
  by_cases h0 : a ≠ 0 ∨ b ≠ 0
  · obtain ⟨w, c, -, -, ha, hb⟩ := exists_line_of_not_linearIndependent h h0
    funext x y
    simp only [ha, hb, adjGramForm, map_smul, LinearMap.smul_apply, smul_eq_mul, Pi.zero_apply]
    ring
  · push Not at h0
    funext x y
    simp [adjGramForm, h0.1, h0.2]

/-- **No period at an isotropic plane**: the period form vanishes there (type IV). -/
theorem IsIsotropicPlane.adjGramForm_eq_zero {a b : V} (h : IsIsotropicPlane B a b) :
    adjGramForm B a b = 0 := by
  obtain ⟨-, h1, h2, h3⟩ := h
  funext x y
  simp [adjGramForm, h1, h2, h3]

end Pairs

/-! ### Limits of the period up to positive scale -/

section ScaleLimits

variable {V : Type*}

/-- The family of forms `F k` **tends to `L` up to positive scale** along `l`: some positive
multiples `s k • F k` converge to `L` at every pair of vectors. With `L ≠ 0` this is convergence
of the point `[F k]` of the projectivized space of forms to `[L]`. -/
def TendstoUpToScale {ι : Type*} (F : ι → V → V → ℝ) (l : Filter ι) (L : V → V → ℝ) : Prop :=
  ∃ s : ι → ℝ, (∀ᶠ k in l, 0 < s k) ∧ ∀ x y, Tendsto (fun k => s k * F k x y) l (𝓝 (L x y))

/-- **Limits up to scale are unique up to scale.** -/
theorem TendstoUpToScale.exists_eq_smul {ι : Type*} {F : ι → V → V → ℝ} {l : Filter ι}
    [l.NeBot] {L₁ L₂ : V → V → ℝ} (h₁ : TendstoUpToScale F l L₁) (h₂ : TendstoUpToScale F l L₂)
    (hL : L₁ ≠ 0) : ∃ μ : ℝ, 0 ≤ μ ∧ L₂ = μ • L₁ := by
  obtain ⟨s₁, hs₁, h₁⟩ := h₁
  obtain ⟨s₂, hs₂, h₂⟩ := h₂
  obtain ⟨x₀, y₀, hxy⟩ : ∃ x y, L₁ x y ≠ 0 := by
    by_contra h
    push Not at h
    exact hL (funext fun x => funext fun y => h x y)
  have hne : ∀ᶠ k in l, s₁ k * F k x₀ y₀ ≠ 0 := (h₁ x₀ y₀).eventually_ne hxy
  have hr : Tendsto (fun k => s₂ k / s₁ k) l (𝓝 (L₂ x₀ y₀ / L₁ x₀ y₀)) := by
    refine ((h₂ x₀ y₀).div (h₁ x₀ y₀) hxy).congr' ?_
    filter_upwards [hne] with k hk
    have hF : F k x₀ y₀ ≠ 0 := right_ne_zero_of_mul hk
    have hs : s₁ k ≠ 0 := left_ne_zero_of_mul hk
    simp only [Pi.div_apply]
    field_simp
  refine ⟨L₂ x₀ y₀ / L₁ x₀ y₀, ge_of_tendsto hr ?_, ?_⟩
  · filter_upwards [hs₁, hs₂] with k h1 h2
    exact (div_pos h2 h1).le
  · funext x y
    refine tendsto_nhds_unique (h₂ x y) ?_
    have h3 := hr.mul (h₁ x y)
    rw [show ((L₂ x₀ y₀ / L₁ x₀ y₀) • L₁) x y = L₂ x₀ y₀ / L₁ x₀ y₀ * L₁ x y from rfl]
    refine h3.congr' ?_
    filter_upwards [hs₁] with k hk
    field_simp

/-- **Two families with non-proportional limits have no common limit up to scale.** If `F` tends
to `L₁ ≠ 0` and `G` to `L₂ ≠ 0` up to scale, and `L₂` is no multiple of `L₁`, then no nonzero
form is a limit up to scale of both: a map that is continuous at a common limit point of the
two families cannot extend the period there. -/
theorem not_exists_tendstoUpToScale_both {ι ι' : Type*} {F : ι → V → V → ℝ}
    {G : ι' → V → V → ℝ} {l : Filter ι} {l' : Filter ι'} [l.NeBot] [l'.NeBot]
    {L₁ L₂ : V → V → ℝ} (hF : TendstoUpToScale F l L₁) (hG : TendstoUpToScale G l' L₂)
    (hL₁ : L₁ ≠ 0) (hL₂ : L₂ ≠ 0) (hne : ∀ μ : ℝ, L₂ ≠ μ • L₁) :
    ¬∃ L : V → V → ℝ, L ≠ 0 ∧ TendstoUpToScale F l L ∧ TendstoUpToScale G l' L := by
  rintro ⟨L, hL, h1, h2⟩
  obtain ⟨μ, -, hμ⟩ := hF.exists_eq_smul h1 hL₁
  obtain ⟨ν, -, hν⟩ := hG.exists_eq_smul h2 hL₂
  have hν0 : ν ≠ 0 := by
    rintro rfl
    exact hL (by rw [hν, zero_smul])
  apply hne (ν⁻¹ * μ)
  rw [mul_smul, ← hμ, hν, smul_smul, inv_mul_cancel₀ hν0, one_smul]

end ScaleLimits

section Extension

variable {V : Type*} [AddCommGroup V] [Module ℝ V] {B : LinearMap.BilinForm ℝ V}

/-! ### Where the period does not extend: a point of type I -/

theorem IsPosPlane.smul_right {a b : V} (h : IsPosPlane B a b) {k : ℝ} (hk : 0 < k) :
    IsPosPlane B a (k • b) := fun s t hst => by
  simpa [smul_smul, mul_comm] using h s (t * k) (hst.imp id fun ht => mul_ne_zero ht hk.ne')

/-- Along `Ω_k = a + (i/k) b` the period is constant: it tends up to scale to the period of
the plane of `a, b`. -/
theorem tendstoUpToScale_inv_smul (a b : V) :
    TendstoUpToScale (fun k : ℕ => adjGramForm B a ((k : ℝ)⁻¹ • b)) atTop (adjGramForm B a b) := by
  refine ⟨fun k => (k : ℝ) ^ 2, ?_, fun x y => tendsto_const_nhds.congr' ?_⟩
  · filter_upwards [eventually_gt_atTop 0] with k hk
    have : (0 : ℝ) < k := Nat.cast_pos.2 hk
    positivity
  · filter_upwards [eventually_gt_atTop 0] with k hk
    have : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hk.ne'
    rw [adjGramForm_smul_right]
    field_simp

/-- Two positive planes through `w` with `w'' ∉ ⟨w, w'⟩` have non-proportional periods, if `B`
is nondegenerate. -/
theorem adjGramForm_ne_smul (hB : ∀ x y, B x y = B y x) (hnd : ∀ v, (∀ y, B v y = 0) → v = 0)
    {w w' w'' : V} (h'' : IsPosPlane B w w'') (hw'' : ∀ s t : ℝ, w'' ≠ s • w + t • w') (μ : ℝ) :
    adjGramForm B w w'' ≠ μ • adjGramForm B w w' := by
  intro h
  have hdet : gramDet B w w'' ≠ 0 := by
    have := ((isPosPlane_iff hB).1 h'').2
    unfold gramDet; linarith
  have e : adjGramProj B w w'' w'' = gramDet B w w'' • w'' := by
    simpa using adjGramProj_smul_add hB w w'' 0 1
  have key : ∀ y, B (gramDet B w w'' • w'' - μ • adjGramProj B w w' w'') y = 0 := by
    intro y
    have := congrFun (congrFun h w'') y
    rw [Pi.smul_apply, Pi.smul_apply, smul_eq_mul, adjGramForm_eq_bilin_adjGramProj,
      adjGramForm_eq_bilin_adjGramProj, e] at this
    simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul]
    simp only [map_smul, LinearMap.smul_apply, smul_eq_mul] at this
    linarith
  have h0 : gramDet B w w'' • w'' = μ • adjGramProj B w w' w'' := sub_eq_zero.1 (hnd _ key)
  apply hw'' ((gramDet B w w'')⁻¹ * μ * (B w' w' * B w w'' - B w w' * B w' w''))
    ((gramDet B w w'')⁻¹ * μ * (B w w * B w' w'' - B w w' * B w w''))
  calc w'' = (gramDet B w w'')⁻¹ • (gramDet B w w'' • w'') := by
        rw [smul_smul, inv_mul_cancel₀ hdet, one_smul]
    _ = _ := by rw [h0, adjGramProj]; module

/-- **The period does not extend at a point of type I.** Let `w ≠ 0` span a positive line and
`w', w''` complete it to two positive planes, different (`w'' ∉ ⟨w, w'⟩`), for a nondegenerate
`B`. The pairs `(w, k⁻¹ w')` and `(w, k⁻¹ w'')`, the charges `w + (i/k) w'` and `w + (i/k) w''`,
are positive planes and tend to the same point `(w, 0)` of type I
(`tendsto_inv_smul_family`), while their periods have no common limit up to scale. -/
theorem not_exists_tendstoUpToScale_posLine (hB : ∀ x y, B x y = B y x)
    (hnd : ∀ v, (∀ y, B v y = 0) → v = 0) {w w' w'' : V} (h' : IsPosPlane B w w')
    (h'' : IsPosPlane B w w'') (hw'' : ∀ s t : ℝ, w'' ≠ s • w + t • w') :
    ¬∃ L : V → V → ℝ, L ≠ 0 ∧
      TendstoUpToScale (fun k : ℕ => adjGramForm B w ((k : ℝ)⁻¹ • w')) atTop L ∧
      TendstoUpToScale (fun k : ℕ => adjGramForm B w ((k : ℝ)⁻¹ • w'')) atTop L :=
  not_exists_tendstoUpToScale_both (tendstoUpToScale_inv_smul w w')
    (tendstoUpToScale_inv_smul w w'') (adjGramForm_ne_zero hB h') (adjGramForm_ne_zero hB h'')
    (adjGramForm_ne_smul hB hnd h'' hw'')

/-! ### Where the period does not extend: a point of type IV -/

variable (B) in
/-- The limit `η n₁ ⊗ n₁ + ε n₂ ⊗ n₂` of the period along `(n₁ + ε n₁') + i (n₂ + η n₂')`. -/
def isotropicLimitForm (n₁ n₂ : V) (ε η : ℝ) (x y : V) : ℝ :=
  η * (B n₁ x * B n₁ y) + ε * (B n₂ x * B n₂ y)

section Isotropic

variable {n₁ n₂ n₁' n₂' : V}

/-- The isotropic plane `⟨n₁, n₂⟩` with a dual pair `n₁', n₂'`. -/
structure IsotropicFrame (B : LinearMap.BilinForm ℝ V) (n₁ n₂ n₁' n₂' : V) : Prop where
  self₁ : B n₁ n₁ = 0
  self₁₂ : B n₁ n₂ = 0
  self₂ : B n₂ n₂ = 0
  dual₁ : B n₁ n₁' = 1
  dual₂ : B n₂ n₂' = 1
  dual₁₂ : B n₁ n₂' = 0
  dual₂₁ : B n₂ n₁' = 0

/-- The exact period along the family: `adjGramForm = 2t E(t)` with `E` polynomial in `t`. -/
theorem adjGramForm_isotropic (hB : ∀ x y, B x y = B y x) (h : IsotropicFrame B n₁ n₂ n₁' n₂')
    (ε η t : ℝ) (x y : V) :
    adjGramForm B (n₁ + (t * ε) • n₁') (n₂ + (t * η) • n₂') x y = 2 * t *
      ((η + t * η ^ 2 * B n₂' n₂' / 2) *
          ((B n₁ x + t * ε * B n₁' x) * (B n₁ y + t * ε * B n₁' y)) -
        t * ε * η * B n₁' n₂' / 2 *
          ((B n₁ x + t * ε * B n₁' x) * (B n₂ y + t * η * B n₂' y) +
            (B n₂ x + t * η * B n₂' x) * (B n₁ y + t * ε * B n₁' y)) +
        (ε + t * ε ^ 2 * B n₁' n₁' / 2) *
          ((B n₂ x + t * η * B n₂' x) * (B n₂ y + t * η * B n₂' y))) := by
  have s2 : B n₁' n₁ = 1 := by rw [hB]; exact h.dual₁
  have s3 : B n₂' n₂ = 1 := by rw [hB]; exact h.dual₂
  have s5 : B n₁' n₂ = 0 := by rw [hB]; exact h.dual₂₁
  simp only [adjGramForm, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
    smul_eq_mul, h.self₁, h.self₁₂, h.self₂, h.dual₁, h.dual₂, h.dual₁₂, s2, s3, s5]
  ring

/-- **The limit of the period at an isotropic plane.** Along
`Ω_t = (n₁ + t ε n₁') + i (n₂ + t η n₂')`, `t → 0`, the period form divided by `2t` tends to
`η n₁ ⊗ n₁ + ε n₂ ⊗ n₂`. -/
theorem tendsto_adjGramForm_isotropic (hB : ∀ x y, B x y = B y x)
    (h : IsotropicFrame B n₁ n₂ n₁' n₂') (ε η : ℝ) (x y : V) :
    Tendsto (fun t : ℝ => (2 * t)⁻¹ *
        adjGramForm B (n₁ + (t * ε) • n₁') (n₂ + (t * η) • n₂') x y)
      (𝓝[≠] 0) (𝓝 (isotropicLimitForm B n₁ n₂ ε η x y)) := by
  set E : ℝ → ℝ := fun t =>
    (η + t * η ^ 2 * B n₂' n₂' / 2) *
          ((B n₁ x + t * ε * B n₁' x) * (B n₁ y + t * ε * B n₁' y)) -
        t * ε * η * B n₁' n₂' / 2 *
          ((B n₁ x + t * ε * B n₁' x) * (B n₂ y + t * η * B n₂' y) +
            (B n₂ x + t * η * B n₂' x) * (B n₁ y + t * ε * B n₁' y)) +
        (ε + t * ε ^ 2 * B n₁' n₁' / 2) *
          ((B n₂ x + t * η * B n₂' x) * (B n₂ y + t * η * B n₂' y)) with hE
  have hc : Continuous E := by rw [hE]; fun_prop
  have h0 : E 0 = isotropicLimitForm B n₁ n₂ ε η x y := by
    simp only [hE, isotropicLimitForm]; ring
  rw [← h0]
  refine ((hc.tendsto 0).mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t (ht : t ≠ 0)
  rw [adjGramForm_isotropic hB h, ← mul_assoc, inv_mul_cancel₀ (by positivity), one_mul]

theorem tendstoUpToScale_isotropic (hB : ∀ x y, B x y = B y x)
    (h : IsotropicFrame B n₁ n₂ n₁' n₂') (ε η : ℝ) :
    TendstoUpToScale (fun t : ℝ => adjGramForm B (n₁ + (t * ε) • n₁') (n₂ + (t * η) • n₂'))
      (𝓝[>] 0) (isotropicLimitForm B n₁ n₂ ε η) :=
  ⟨fun t => (2 * t)⁻¹, by
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    positivity,
    fun x y => (tendsto_adjGramForm_isotropic hB h ε η x y).mono_left
      (nhdsWithin_mono _ fun t (ht : 0 < t) => ht.ne')⟩

theorem isotropicLimitForm_dual₁ (h : IsotropicFrame B n₁ n₂ n₁' n₂') (ε η : ℝ) :
    isotropicLimitForm B n₁ n₂ ε η n₁' n₁' = η := by
  simp [isotropicLimitForm, h.dual₁, h.dual₂₁]

theorem isotropicLimitForm_dual₂ (h : IsotropicFrame B n₁ n₂ n₁' n₂') (ε η : ℝ) :
    isotropicLimitForm B n₁ n₂ ε η n₂' n₂' = ε := by
  simp [isotropicLimitForm, h.dual₂, h.dual₁₂]

theorem isotropicLimitForm_ne_zero (h : IsotropicFrame B n₁ n₂ n₁' n₂') {ε η : ℝ}
    (hεη : ε ≠ 0 ∨ η ≠ 0) : isotropicLimitForm B n₁ n₂ ε η ≠ 0 := fun h0 => by
  rcases hεη with hε | hη
  · exact hε (by rw [← isotropicLimitForm_dual₂ h ε η, h0]; rfl)
  · exact hη (by rw [← isotropicLimitForm_dual₁ h ε η, h0]; rfl)

/-- The limits for two ratios `ε : η` are proportional only if the ratios agree. -/
theorem isotropicLimitForm_ne_smul (h : IsotropicFrame B n₁ n₂ n₁' n₂') {ε η ε' η' : ℝ}
    (hne : ε * η' ≠ ε' * η) (μ : ℝ) :
    isotropicLimitForm B n₁ n₂ ε' η' ≠ μ • isotropicLimitForm B n₁ n₂ ε η := fun h0 => by
  have h1 := congrFun (congrFun h0 n₁') n₁'
  have h2 := congrFun (congrFun h0 n₂') n₂'
  simp only [Pi.smul_apply, smul_eq_mul, isotropicLimitForm_dual₁ h,
    isotropicLimitForm_dual₂ h] at h1 h2
  apply hne; rw [h1, h2]; ring

/-- **The period does not extend at a point of type IV.** At an isotropic plane `⟨n₁, n₂⟩` the
families `(n₁ + t ε n₁') + i (n₂ + t η n₂')` all tend to the same point `(n₁, n₂)` as `t → 0`
(`tendsto_isotropic_family`), but for two ratios `ε : η ≠ ε' : η'` their periods have no
common limit up to scale: the limit `η n₁ ⊗ n₁ + ε n₂ ⊗ n₂` depends on the ratio. -/
theorem not_exists_tendstoUpToScale_isotropic (hB : ∀ x y, B x y = B y x)
    (h : IsotropicFrame B n₁ n₂ n₁' n₂') {ε η ε' η' : ℝ} (hεη : ε ≠ 0 ∨ η ≠ 0)
    (hεη' : ε' ≠ 0 ∨ η' ≠ 0) (hne : ε * η' ≠ ε' * η) :
    ¬∃ L : V → V → ℝ, L ≠ 0 ∧
      TendstoUpToScale
        (fun t : ℝ => adjGramForm B (n₁ + (t * ε) • n₁') (n₂ + (t * η) • n₂')) (𝓝[>] 0) L ∧
      TendstoUpToScale
        (fun t : ℝ => adjGramForm B (n₁ + (t * ε') • n₁') (n₂ + (t * η') • n₂')) (𝓝[>] 0) L :=
  not_exists_tendstoUpToScale_both (tendstoUpToScale_isotropic hB h ε η)
    (tendstoUpToScale_isotropic hB h ε' η') (isotropicLimitForm_ne_zero h hεη)
    (isotropicLimitForm_ne_zero h hεη') (isotropicLimitForm_ne_smul h hne)

/-- For `ε, η > 0` the family is a family of positive planes for small `t > 0`. -/
theorem eventually_isPosPlane_isotropic (hB : ∀ x y, B x y = B y x)
    (h : IsotropicFrame B n₁ n₂ n₁' n₂') {ε η : ℝ} (hε : 0 < ε) (hη : 0 < η) :
    ∀ᶠ t in 𝓝[>] 0, IsPosPlane B (n₁ + (t * ε) • n₁') (n₂ + (t * η) • n₂') := by
  have s2 : B n₁' n₁ = 1 := by rw [hB]; exact h.dual₁
  have s3 : B n₂' n₂ = 1 := by rw [hB]; exact h.dual₂
  have s5 : B n₁' n₂ = 0 := by rw [hB]; exact h.dual₂₁
  set f₁ : ℝ → ℝ := fun t => 2 * ε + t * ε ^ 2 * B n₁' n₁' with hf₁
  set f₂ : ℝ → ℝ := fun t => (2 * ε + t * ε ^ 2 * B n₁' n₁') * (2 * η + t * η ^ 2 * B n₂' n₂') -
    t ^ 2 * (ε * η * B n₁' n₂') ^ 2 with hf₂
  have c₁ : Continuous f₁ := by rw [hf₁]; fun_prop
  have c₂ : Continuous f₂ := by rw [hf₂]; fun_prop
  have e₁ : ∀ᶠ t in 𝓝 (0 : ℝ), 0 < f₁ t :=
    (c₁.tendsto 0).eventually (lt_mem_nhds (by simp [hf₁]; positivity))
  have e₂ : ∀ᶠ t in 𝓝 (0 : ℝ), 0 < f₂ t :=
    (c₂.tendsto 0).eventually (lt_mem_nhds (by simp [hf₂]; positivity))
  filter_upwards [nhdsWithin_le_nhds e₁, nhdsWithin_le_nhds e₂, self_mem_nhdsWithin]
    with t h₁ h₂ (ht : 0 < t)
  rw [isPosPlane_iff hB]
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, h.self₁,
    h.self₁₂, h.self₂, h.dual₁, h.dual₂, h.dual₁₂, s2, s3, s5]
  simp only [hf₁, hf₂] at h₁ h₂
  constructor
  · nlinarith
  · have : 0 < t ^ 2 * f₂ t := by positivity
    simp only [hf₂] at this
    nlinarith

end Isotropic

end Extension

/-! ### Points of type III approximate the other types -/

section Approximation

variable {V : Type*} [AddCommGroup V] [Module ℝ V] {B : LinearMap.BilinForm ℝ V}

/-- A frame `(n, w)` with `α ≠ 0` and `β ∉ ℝ α` gives the point `α n + β w` of type III. -/
theorem isDegeneratePlane_of_frame {n w : V} (hn0 : n ≠ 0) (hn : B n n = 0) (hnw : B n w = 0)
    (hw : 0 < B w w) {α β : ℂ} (hα : α ≠ 0) (hαβ : (starRingEnd ℂ α * β).im ≠ 0) :
    IsDegeneratePlane B (α.re • n + β.re • w) (α.im • n + β.im • w) := by
  have e : (β / α).im * Complex.normSq α = (starRingEnd ℂ α * β).im := by
    rw [Complex.div_im]
    simp only [Complex.mul_im, Complex.conj_re, Complex.conj_im]
    field_simp [(Complex.normSq_pos.2 hα).ne']
    ring
  refine ⟨n, w, α, β / α, hn0, hn, hnw, hw, hα, fun h => hαβ (by rw [← e, h, zero_mul]), ?_,
    ?_⟩ <;> rw [mul_div_cancel₀ _ hα]

theorem im_conj_mul_mul_I (c : ℂ) (r : ℝ) :
    (starRingEnd ℂ (c * (r * Complex.I)) * c).im = -(r * Complex.normSq c) := by
  simp only [Complex.mul_im, Complex.mul_re, map_mul, Complex.conj_re, Complex.conj_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.conj_ofReal,
    Complex.conj_I, Complex.normSq_apply, Complex.neg_re, Complex.neg_im]
  ring

theorem im_conj_mul_mul_mul_I (c : ℂ) (r : ℝ) :
    (starRingEnd ℂ c * (c * (r * Complex.I))).im = r * Complex.normSq c := by
  simp only [Complex.mul_im, Complex.mul_re, Complex.conj_re, Complex.conj_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.normSq_apply]
  ring

/-- For a nondegenerate form, two independent vectors have a vector `y` with `B(a, y) = 0` and
`B(b, y) = 1`. -/
theorem exists_bilin_eq_zero_eq_one (hnd : ∀ v, (∀ y, B v y = 0) → v = 0) {a b : V}
    (h : LinearIndependent ℝ ![a, b]) : ∃ y, B a y = 0 ∧ B b y = 1 := by
  have ha : a ≠ 0 := h.ne_zero 0
  obtain ⟨y₁, hy₁⟩ : ∃ y, B a y ≠ 0 := by
    by_contra h'
    push Not at h'
    exact ha (hnd a h')
  by_cases hex : ∃ y, B a y = 0 ∧ B b y ≠ 0
  · obtain ⟨y, h1, h2⟩ := hex
    exact ⟨(B b y)⁻¹ • y, by simp [h1], by simp [h2]⟩
  · push Not at hex
    exfalso
    have key : ∀ y, B (b - (B b y₁ / B a y₁) • a) y = 0 := by
      intro y
      have hz : B a (y - (B a y / B a y₁) • y₁) = 0 := by
        simp only [map_sub, map_smul, smul_eq_mul]
        rw [div_mul_cancel₀ _ hy₁, sub_self]
      have := hex _ hz
      simp only [map_sub, map_smul, smul_eq_mul] at this
      simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul]
      linear_combination this
    have h0 := hnd _ key
    have := (LinearIndependent.pair_iff.1 h) (-(B b y₁ / B a y₁)) 1
      (by rw [neg_smul, one_smul, neg_add_eq_sub, h0])
    exact one_ne_zero this.2

end Approximation

section Topology

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {B : LinearMap.BilinForm ℝ V}

variable (B) in
theorem continuous_bilin_apply_prod : Continuous fun p : V × V => B p.1 p.2 := by
  let B' : V →ₗ[ℝ] V →L[ℝ] ℝ := LinearMap.toContinuousLinearMap.toLinearMap ∘ₗ B
  exact ((LinearMap.continuous_of_finiteDimensional B').comp continuous_fst).clm_apply
    continuous_snd

variable (B) in
/-- The period form is continuous in the frame. -/
theorem continuous_adjGramForm (x y : V) :
    Continuous fun p : V × V => adjGramForm B p.1 p.2 x y := by
  have f : ∀ {g h : V × V → V}, Continuous g → Continuous h →
      Continuous fun p => B (g p) (h p) := fun hg hh =>
    (continuous_bilin_apply_prod B).comp (hg.prodMk hh)
  have h11 : Continuous fun p : V × V => B p.1 p.1 := f continuous_fst continuous_fst
  have h12 : Continuous fun p : V × V => B p.1 p.2 := f continuous_fst continuous_snd
  have h22 : Continuous fun p : V × V => B p.2 p.2 := f continuous_snd continuous_snd
  have hax : Continuous fun p : V × V => B p.1 x := f continuous_fst continuous_const
  have hay : Continuous fun p : V × V => B p.1 y := f continuous_fst continuous_const
  have hbx : Continuous fun p : V × V => B p.2 x := f continuous_snd continuous_const
  have hby : Continuous fun p : V × V => B p.2 y := f continuous_snd continuous_const
  exact ((h22.mul (hax.mul hay)).sub (h12.mul ((hax.mul hby).add (hbx.mul hay)))).add
    (h11.mul (hbx.mul hby))

/-- **The period extends continuously to type III.** Along any frames tending to a point
`Ω = c (n + τ w)` of type III, the period tends up to scale to `n ⊗ n`: the period point
`[n ⊗ n]` of the null line of `n`. -/
theorem tendstoUpToScale_of_tendsto_normalForm (hB : ∀ x y, B x y = B y x) {ι : Type*}
    {l : Filter ι} {P : ι → V × V} {a b n w : V} {c τ : ℂ} (hn : B n n = 0) (hnw : B n w = 0)
    (hw : 0 < B w w) (hc : c ≠ 0) (hτ : τ.im ≠ 0) (ha : a = c.re • n + (c * τ).re • w)
    (hb : b = c.im • n + (c * τ).im • w) (hP : Tendsto P l (𝓝 (a, b))) :
    TendstoUpToScale (fun k => adjGramForm B (P k).1 (P k).2) l (fun x y => B n x * B n y) := by
  have hm : Complex.normSq c * τ.im ≠ 0 := mul_ne_zero (Complex.normSq_pos.2 hc).ne' hτ
  have hl : 0 < (Complex.normSq c * τ.im) ^ 2 * B w w :=
    mul_pos (lt_of_le_of_ne (sq_nonneg _) (pow_ne_zero 2 hm).symm) hw
  refine ⟨fun _ => ((Complex.normSq c * τ.im) ^ 2 * B w w)⁻¹,
    Eventually.of_forall fun _ => inv_pos.2 hl, fun x y => ?_⟩
  have h := (((continuous_adjGramForm B x y).tendsto (a, b)).comp hP).const_mul
    ((Complex.normSq c * τ.im) ^ 2 * B w w)⁻¹
  rw [show adjGramForm B (a, b).1 (a, b).2 x y = _ from
    adjGramForm_of_normalForm hB hn hnw ha hb x y, ← mul_assoc, inv_mul_cancel₀ hl.ne',
    one_mul] at h
  exact h

omit [FiniteDimensional ℝ V] in
/-- The charges `w + (i/k) w'` tend to `w`. -/
theorem tendsto_inv_smul_family (w w' : V) :
    Tendsto (fun k : ℕ => (w, (k : ℝ)⁻¹ • w')) atTop (𝓝 (w, 0)) := by
  refine tendsto_const_nhds.prodMk_nhds ?_
  simpa using (tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ)).smul_const w'

omit [FiniteDimensional ℝ V] in
/-- The charges `(n₁ + t ε n₁') + i (n₂ + t η n₂')` tend to `n₁ + i n₂` for every `ε, η`. -/
theorem tendsto_isotropic_family (n₁ n₂ n₁' n₂' : V) (ε η : ℝ) :
    Tendsto (fun t : ℝ => (n₁ + (t * ε) • n₁', n₂ + (t * η) • n₂')) (𝓝 0) (𝓝 (n₁, n₂)) := by
  have : Continuous fun t : ℝ => (n₁ + (t * ε) • n₁', n₂ + (t * η) • n₂') := by fun_prop
  simpa using this.tendsto 0

omit [FiniteDimensional ℝ V] in
/-- **A point of type I is a limit of points of type III**: `c w = lim c (w + i r n)`, `r → 0`,
for a null `n ≠ 0` orthogonal to `w`. -/
theorem mem_closure_isDegeneratePlane_of_posLine {n w : V} (hn0 : n ≠ 0) (hn : B n n = 0)
    (hnw : B n w = 0) (hw : 0 < B w w) {c : ℂ} (hc : c ≠ 0) :
    (c.re • w, c.im • w) ∈ closure {p : V × V | IsDegeneratePlane B p.1 p.2} := by
  set f : ℝ → V × V := fun r => ((c * (r * Complex.I)).re • n + c.re • w,
    (c * (r * Complex.I)).im • n + c.im • w) with hf
  have hcont : Continuous f := by rw [hf]; fun_prop
  have h0 : Tendsto f (𝓝 0) (𝓝 (c.re • w, c.im • w)) := by
    have := hcont.tendsto 0
    rwa [show f 0 = (c.re • w, c.im • w) by simp [hf]] at this
  refine mem_closure_of_tendsto (h0.mono_left (nhdsWithin_le_nhds (s := {0}ᶜ))) ?_
  filter_upwards [self_mem_nhdsWithin] with r (hr : r ≠ 0)
  exact isDegeneratePlane_of_frame hn0 hn hnw hw
    (mul_ne_zero hc (mul_ne_zero (Complex.ofReal_ne_zero.2 hr) Complex.I_ne_zero))
    (by rw [im_conj_mul_mul_I]; exact neg_ne_zero.2 (mul_ne_zero hr (Complex.normSq_pos.2 hc).ne'))

omit [FiniteDimensional ℝ V] in
/-- **A point of type II is a limit of points of type III**: `c n = lim c (n + i r w)`, `r → 0`,
for `w` orthogonal to `n` with `B(w, w) > 0`. -/
theorem mem_closure_isDegeneratePlane_of_nullLine {n w : V} (hn0 : n ≠ 0) (hn : B n n = 0)
    (hnw : B n w = 0) (hw : 0 < B w w) {c : ℂ} (hc : c ≠ 0) :
    (c.re • n, c.im • n) ∈ closure {p : V × V | IsDegeneratePlane B p.1 p.2} := by
  set f : ℝ → V × V := fun r => (c.re • n + (c * (r * Complex.I)).re • w,
    c.im • n + (c * (r * Complex.I)).im • w) with hf
  have hcont : Continuous f := by rw [hf]; fun_prop
  have h0 : Tendsto f (𝓝 0) (𝓝 (c.re • n, c.im • n)) := by
    have := hcont.tendsto 0
    rwa [show f 0 = (c.re • n, c.im • n) by simp [hf]] at this
  refine mem_closure_of_tendsto (h0.mono_left (nhdsWithin_le_nhds (s := {0}ᶜ))) ?_
  filter_upwards [self_mem_nhdsWithin] with r (hr : r ≠ 0)
  exact isDegeneratePlane_of_frame hn0 hn hnw hw hc
    (by rw [im_conj_mul_mul_mul_I]; exact mul_ne_zero hr (Complex.normSq_pos.2 hc).ne')

omit [FiniteDimensional ℝ V] in
/-- **A point of type IV is a limit of points of type III**: `n₁ + i n₂ = lim n₁ + i (n₂ + r w')`,
`r → 0⁺`, for `w' ⊥ n₁` with `B(n₂, w') > 0`. -/
theorem mem_closure_isDegeneratePlane_of_isotropicPlane (hB : ∀ x y, B x y = B y x) {a b w' : V}
    (h : IsIsotropicPlane B a b) (haw : B a w' = 0) (hbw : 0 < B b w') :
    (a, b) ∈ closure {p : V × V | IsDegeneratePlane B p.1 p.2} := by
  obtain ⟨hind, h1, h2, h3⟩ := h
  have hcont : Continuous fun r : ℝ => (a, b + r • w') := by fun_prop
  have h0 : Tendsto (fun r : ℝ => (a, b + r • w')) (𝓝 0) (𝓝 (a, b)) := by
    simpa using hcont.tendsto 0
  have hg : Continuous fun r : ℝ => 2 * B b w' + r * B w' w' := by fun_prop
  have hpos : ∀ᶠ r in 𝓝 (0 : ℝ), 0 < 2 * B b w' + r * B w' w' :=
    (hg.tendsto 0).eventually (lt_mem_nhds (by simp; positivity))
  refine mem_closure_of_tendsto (h0.mono_left (nhdsWithin_le_nhds (s := Ioi 0))) ?_
  filter_upwards [nhdsWithin_le_nhds hpos, self_mem_nhdsWithin] with r hr (hr0 : 0 < r)
  refine ⟨a, b + r • w', 1, Complex.I, hind.ne_zero 0, h1, ?_, ?_, one_ne_zero, by simp,
    by simp, by simp⟩
  · simp [h2, haw]
  · simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, h3,
      hB w' b]
    nlinarith

end Topology

namespace AbelianChart

variable {ρ : ℕ}

/-! ### The boundary in the chart -/

theorem charge_eq_pairCharge (p : ℂ × (Fin ρ → ℂ)) (v : ℂ × (Fin ρ → ℝ)) :
    charge p v = pairCharge (form ρ) (reVec p) (imVec p) v :=
  charge_eq_form p v

theorem isPosSemidefPair_of_mem_chartClosure {p : ℂ × (Fin ρ → ℂ)} (hp : p ∈ chartClosure ρ) :
    IsPosSemidefPair (form ρ) (reVec p) (imVec p) :=
  nonneg_of_mem_chartClosure hp

theorem reVec_ne_zero_or_imVec_ne_zero (p : ℂ × (Fin ρ → ℂ)) : reVec p ≠ 0 ∨ imVec p ≠ 0 := by
  by_contra h
  push Not at h
  have h1 := congrArg Prod.fst h.1
  have h2 := congrArg Prod.fst h.2
  simp only [reVec, imVec, Prod.fst_zero] at h1 h2
  have e1 : 1 + p.1 = 0 := by linear_combination (2 : ℂ) * h1
  have e2 : 1 - p.1 = 0 := by
    linear_combination (-2 * Complex.I) * h2 + (1 - p.1) * Complex.I_sq
  have : (2 : ℂ) = 0 := by linear_combination e1 + e2
  norm_num at this

/-- On the circle `‖z‖ = 1` of the chart closure there is no positive plane: there `u = z ū`, so
`(Ω, Ω) = z (Ω, Ω̄)`. -/
theorem not_isPosPlane_of_norm_eq_one {p : ℂ × (Fin ρ → ℂ)} (hp : p ∈ chartClosure ρ)
    (hz : ‖p.1‖ = 1) : ¬IsPosPlane (form ρ) (reVec p) (imVec p) := by
  intro hP
  have h := norm_periodC_lt form_comm hP
  rw [periodA_eq, periodC_eq, hz] at h
  have hu := eq_mul_conj_of_mem_chartClosure hp hz
  have hS : ∑ j, p.2 j ^ 2 = p.1 * ((∑ j, ‖p.2 j‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.ofReal_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [sq]
    nth_rewrite 1 [hu j]
    rw [mul_assoc, mul_comm (starRingEnd ℂ (p.2 j)), Complex.mul_conj,
      Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
  set A := ∑ j, ‖p.2 j‖ ^ 2
  rw [hS, show p.1 - p.1 * (A : ℂ) = p.1 * ((1 - A : ℝ) : ℂ) by push_cast; ring, norm_mul, hz,
    Complex.norm_real, Real.norm_eq_abs, one_mul] at h
  have : (1 + (1 : ℝ) ^ 2) / 2 = 1 := by norm_num
  linarith [le_abs_self (1 - A)]

/-- **A point of the chart closure is in the chart domain iff its frame spans a positive
plane.** -/
theorem mem_chartDomain_iff_isPosPlane {p : ℂ × (Fin ρ → ℂ)} (hp : p ∈ chartClosure ρ) :
    p ∈ chartDomain ρ ↔ IsPosPlane (form ρ) (reVec p) (imVec p) := by
  rw [mem_chartDomain_iff]
  exact ⟨And.right, fun h =>
    ⟨lt_of_le_of_ne hp.1 fun hz => not_isPosPlane_of_norm_eq_one hp hz h, h⟩⟩

/-- **The boundary strata.** The frame of a point of the chart closure outside the chart domain
is of type I, II, III or IV. -/
theorem boundary_cases {p : ℂ × (Fin ρ → ℂ)} (hp : p ∈ chartClosure ρ)
    (hp' : p ∉ chartDomain ρ) :
    IsPosLine (form ρ) (reVec p) (imVec p) ∨ IsNullLine (form ρ) (reVec p) (imVec p) ∨
      IsDegeneratePlane (form ρ) (reVec p) (imVec p) ∨
      IsIsotropicPlane (form ρ) (reVec p) (imVec p) :=
  (isPosSemidefPair_cases form_comm (isPosSemidefPair_of_mem_chartClosure hp)
    (reVec_ne_zero_or_imVec_ne_zero p)).resolve_left fun h =>
      hp' ((mem_chartDomain_iff_isPosPlane hp).2 h)

/-- Conversely a chart point whose frame is of type I–IV is not in the chart domain. -/
theorem not_mem_chartDomain_of_boundary {p : ℂ × (Fin ρ → ℂ)}
    (h : IsPosLine (form ρ) (reVec p) (imVec p) ∨ IsNullLine (form ρ) (reVec p) (imVec p) ∨
      IsDegeneratePlane (form ρ) (reVec p) (imVec p) ∨
      IsIsotropicPlane (form ρ) (reVec p) (imVec p)) : p ∉ chartDomain ρ := fun hp =>
  not_isPosPlane_of_boundary form_comm h ((mem_chartDomain_iff p).1 hp).2

/-- **The limit mass at a boundary point**: if the charge of `p` is `c (n + τ w)`, the mass of a
class `v` is `‖c‖ ‖(n, v) + τ (w, v)‖`. -/
theorem norm_charge_of_eq {p : ℂ × (Fin ρ → ℂ)} {n w : ℂ × (Fin ρ → ℝ)} {c τ : ℂ}
    (ha : reVec p = c.re • n + (c * τ).re • w) (hb : imVec p = c.im • n + (c * τ).im • w)
    (v : ℂ × (Fin ρ → ℝ)) :
    ‖charge p v‖ = ‖c‖ * ‖(form ρ n v : ℂ) + τ * form ρ w v‖ := by
  rw [charge_eq_pairCharge, norm_pairCharge_of_eq ha hb]

/-- In signature `(2, ρ)`, `ρ ≥ 1`, a positive vector is orthogonal to a nonzero null vector. -/
theorem exists_null_orthogonal_of_pos (hρ : 0 < ρ) (w : ℂ × (Fin ρ → ℝ))
    (hw : 0 < form ρ w w) : ∃ n, n ≠ 0 ∧ form ρ n n = 0 ∧ form ρ n w = 0 := by
  set j₀ : Fin ρ := ⟨0, hρ⟩
  have hY : w.2 j₀ * w.2 j₀ ≤ ∑ j, w.2 j * w.2 j :=
    Finset.single_le_sum (f := fun j => w.2 j * w.2 j) (fun j _ => mul_self_nonneg _)
      (Finset.mem_univ j₀)
  have hw' : ∑ j, w.2 j * w.2 j < w.1.re * w.1.re + w.1.im * w.1.im := by
    rw [form_apply] at hw; linarith
  set σ := Real.sqrt (w.1.re ^ 2 + w.1.im ^ 2 - w.2 j₀ ^ 2)
  have hσ : σ ^ 2 = w.1.re ^ 2 + w.1.im ^ 2 - w.2 j₀ ^ 2 := Real.sq_sqrt (by nlinarith)
  have hX : 0 < w.1.re ^ 2 + w.1.im ^ 2 := by
    nlinarith [Finset.sum_nonneg (fun j (_ : j ∈ Finset.univ) => mul_self_nonneg (w.2 j))]
  refine ⟨(⟨w.2 j₀ * w.1.re - σ * w.1.im, w.2 j₀ * w.1.im + σ * w.1.re⟩,
    Pi.single j₀ (w.1.re ^ 2 + w.1.im ^ 2)), fun h => ?_, ?_, ?_⟩
  · have := congrFun (congrArg Prod.snd h) j₀
    simp only [Pi.single_eq_same, Prod.snd_zero, Pi.zero_apply] at this
    linarith
  · rw [form_apply]
    simp only [Pi.single_apply, mul_ite, ite_mul, mul_zero, zero_mul, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte]
    linear_combination (w.1.re ^ 2 + w.1.im ^ 2) * hσ
  · rw [form_apply]
    simp only [Pi.single_apply, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ,
      ↓reduceIte]
    ring

/-- A nonzero null vector is orthogonal to a positive vector. -/
theorem exists_pos_orthogonal_of_null (n : ℂ × (Fin ρ → ℝ)) (hn0 : n ≠ 0)
    (hn : form ρ n n = 0) : ∃ w, form ρ n w = 0 ∧ 0 < form ρ w w := by
  have h1 : n.1 ≠ 0 := by
    intro h1
    apply hn0
    have hs : ∑ j, n.2 j * n.2 j = 0 := by
      rw [form_apply, h1] at hn; simpa using hn
    have := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => mul_self_nonneg (n.2 j))).1 hs
    exact Prod.ext h1 (funext fun j => mul_self_eq_zero.1 (this j (Finset.mem_univ j)))
  refine ⟨(Complex.I * n.1, 0), ?_, ?_⟩
  · simp [form_apply]; ring
  · have := Complex.normSq_pos.2 h1
    rw [Complex.normSq_apply] at this
    simp [form_apply]
    nlinarith

/-- **Type III is dense in the boundary**, at the level of frames: for `ρ ≥ 1`, the frame of
every boundary point of the chart closure is a limit of frames of type III. -/
theorem mem_closure_isDegeneratePlane (hρ : 0 < ρ) {p : ℂ × (Fin ρ → ℂ)}
    (hp : p ∈ chartClosure ρ) (hp' : p ∉ chartDomain ρ) :
    (reVec p, imVec p) ∈ closure {q | IsDegeneratePlane (form ρ) q.1 q.2} := by
  rcases boundary_cases hp hp' with h | h | h | h
  · obtain ⟨w, c, hw, hc, ha, hb⟩ := h
    obtain ⟨n, hn0, hn, hnw⟩ := exists_null_orthogonal_of_pos hρ w hw
    rw [ha, hb]
    exact mem_closure_isDegeneratePlane_of_posLine hn0 hn hnw hw hc
  · obtain ⟨n, c, hn0, hn, hc, ha, hb⟩ := h
    obtain ⟨w, hnw, hw⟩ := exists_pos_orthogonal_of_null n hn0 hn
    rw [ha, hb]
    exact mem_closure_isDegeneratePlane_of_nullLine hn0 hn hnw hw hc
  · exact subset_closure h
  · obtain ⟨y, h1, h2⟩ := exists_bilin_eq_zero_eq_one form_nondegenerate h.1
    exact mem_closure_isDegeneratePlane_of_isotropicPlane form_comm h h1 (by rw [h2]; exact one_pos)

end AbelianChart

end Mukai
