/-
Copyright (c) 2026 Chris Dare. All rights reserved.
Released under the MIT license.
-/
import K3Twists.Analysis.Convex.ConicGauge
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Normed.Module.Seminorm.Norm
import Mathlib.LinearAlgebra.BilinearForm.Properties
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# The gauge of the positive cone and the roots

Let `V` be a real vector space with a bilinear form `B`, write `v² = B v v`, and let
`C⁺ = {v : v² ≥ 0}`. Fix a symmetric set `Δ ⊆ V` (in the application, classes of square `-2`)
and a real-linear map `W : V → ℂ`. Put

`N_W(v) = inf { ∑ᵢ aᵢ |W(wᵢ)| : v = ∑ᵢ aᵢ wᵢ, aᵢ ≥ 0, wᵢ ∈ C⁺ ∪ Δ }`.

As soon as some vector has positive square every vector has such a decomposition, and `N_W` is
a seminorm on `V` (`gauge`). It satisfies `|W| ≤ N_W` everywhere, `N_W ≤ |W|` on `C⁺ ∪ Δ`, and it
is the largest seminorm with the second property (`le_gauge`).

**The formula.** Suppose that `Δ` is empty and that `W(v) = B(a, v) + i B(b, v)` for vectors
`a, b` with `a² = b² = c² > 0` and `B(a, b) = 0` (in terms of `Ω = a + ib`: `Ω² = 0` and
`(Ω, Ω̄) = 2c²`), and that the form is negative semidefinite on the orthogonal complement of
`a` and `b`, which holds for a form of signature `(2, ρ)`. Then (`gauge_sq_eq`)

`N_W(v)² = |W(v)|² + c² max(0, -v²)`.

The proof computes `N_W(v) = c max(|v_P|, |v_N|)` for the decomposition `v = v_P + v_N` along
the plane `P` of `a, b` and its orthogonal complement: a vector of negative square is the
midpoint of two null vectors with the same component `v_N`, and the linear form
`w ↦ B(v_N, w)` gives the lower bound by the Cauchy–Schwarz inequality on the negative
semidefinite part.

**Off the positive planes.** If the form is positive semidefinite on the span of the rows of `W`
but this span is not a positive definite plane, then `N_W = |W|`
(`gauge_eq_norm_of_not_isPositivePlane`): every vector differs from a vector of `C⁺` by a vector
of `C⁺` in the kernel of `W` (a multiple of a null vector of the span, or of a vector of positive
square in the kernel when the rows are proportional), up to an arbitrarily small perturbation.

## Main definitions

* `PositiveConeGauge.posCone B`: the cone `C⁺ = {v : B v v ≥ 0}`.
* `PositiveConeGauge.gauge B Δ hΔ he W`: the seminorm `N_W`.

## Main statements

* `PositiveConeGauge.norm_le_gauge`: `|W(v)| ≤ N_W(v)`.
* `PositiveConeGauge.gauge_le_norm`: `N_W(w) ≤ |W(w)|` for `w ∈ C⁺ ∪ Δ`.
* `PositiveConeGauge.le_gauge`: `N_W` is the largest seminorm bounded by `|W|` on `C⁺ ∪ Δ`.
* `PositiveConeGauge.gauge_sq_eq`: the formula for `N_W` when `Δ` is empty and the rows of `W`
  are orthogonal of the same length.
* `PositiveConeGauge.gauge_eq_norm_of_not_isPositivePlane`: `N_W = |W|` off the positive planes.
-/

open ConicGauge

noncomputable section

namespace PositiveConeGauge

variable {V : Type*} [AddCommGroup V] [Module ℝ V]
variable (B : LinearMap.BilinForm ℝ V)

/-- The cone `C⁺ = {v : v² ≥ 0}` of vectors of non-negative square. -/
def posCone : Set V := {v | 0 ≤ B v v}

theorem mem_posCone {v : V} : v ∈ posCone B ↔ 0 ≤ B v v := Iff.rfl

theorem neg_mem_posCone {v : V} (hv : v ∈ posCone B) : -v ∈ posCone B := by
  simpa [mem_posCone] using hv

/-- If some vector has positive square, every vector is the sum of two vectors of `C⁺`. -/
theorem exists_add_eq_of_pos {e : V} (he : 0 < B e e) (v : V) :
    ∃ w₁ ∈ posCone B, ∃ w₂ ∈ posCone B, w₁ + w₂ = v := by
  set K := |B v v| + |B v e| + |B e v| + 1 with hK
  set t := K / B e e + 1 with ht
  have hK1 : 1 ≤ K := by
    have := abs_nonneg (B v v); have := abs_nonneg (B v e); have := abs_nonneg (B e v); linarith
  have ht1 : 1 ≤ t := by have : 0 ≤ K / B e e := div_nonneg (by linarith) he.le; linarith
  have htK : K ≤ t * B e e := by
    rw [ht, add_mul, div_mul_cancel₀ _ he.ne']; linarith
  refine ⟨v + t • e, ?_, -(t • e), ?_, by abel⟩
  · rw [mem_posCone]
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
    have ht0 : 0 ≤ t := by linarith
    have h1 : t * B e e * t ≥ K * t := by nlinarith
    have h2 : -B v v ≤ |B v v| := neg_le_abs _
    have h5 : t * |B v v| ≥ |B v v| := by nlinarith [abs_nonneg (B v v)]
    have h6 : t * B v e ≥ -(t * |B v e|) := by nlinarith [neg_le_abs (B v e)]
    have h7 : t * B e v ≥ -(t * |B e v|) := by nlinarith [neg_le_abs (B e v)]
    have h8 : K * t = t * |B v v| + t * |B v e| + t * |B e v| + t := by rw [hK]; ring
    nlinarith
  · apply neg_mem_posCone
    rw [mem_posCone]
    simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]
    nlinarith

/-- The data of the gauge: the generating set `C⁺ ∪ Δ` with the weight `|W|`. -/
def data (Δ : Set V) (hΔ : ∀ δ ∈ Δ, -δ ∈ Δ) (he : ∃ e, 0 < B e e) (W : V →ₗ[ℝ] ℂ) :
    ConicGauge.Data V where
  S := posCone B ∪ Δ
  f w := ‖W w‖
  neg_mem w hw := hw.elim (fun h => Or.inl (neg_mem_posCone B h)) fun h => Or.inr (hΔ w h)
  weight_neg w _ := by simp
  weight_nonneg w _ := norm_nonneg _
  exists_decomp v := by
    obtain ⟨e, he⟩ := he
    obtain ⟨w₁, h₁, w₂, h₂, rfl⟩ := exists_add_eq_of_pos B he v
    exact ⟨[(1, w₁), (1, w₂)], by
      refine ⟨?_, by simp⟩
      intro p hp
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl
      · exact ⟨zero_le_one, Or.inl h₁⟩
      · exact ⟨zero_le_one, Or.inl h₂⟩⟩

/-- **The gauge** `N_W`: the infimum of `∑ aᵢ |W(wᵢ)|` over decompositions `v = ∑ aᵢ wᵢ` with
`aᵢ ≥ 0` and `wᵢ ∈ C⁺ ∪ Δ`. -/
def gauge (Δ : Set V) (hΔ : ∀ δ ∈ Δ, -δ ∈ Δ) (he : ∃ e, 0 < B e e) (W : V →ₗ[ℝ] ℂ) :
    Seminorm ℝ V :=
  (data B Δ hΔ he W).gauge

variable {B} {Δ : Set V} {hΔ : ∀ δ ∈ Δ, -δ ∈ Δ} {he : ∃ e, 0 < B e e} {W : V →ₗ[ℝ] ℂ}

/-- `N_W ≤ |W|` on `C⁺ ∪ Δ`. -/
theorem gauge_le_norm {w : V} (hw : w ∈ posCone B ∪ Δ) : gauge B Δ hΔ he W w ≤ ‖W w‖ :=
  (data B Δ hΔ he W).gauge_le_weight hw

/-- **Maximality.** Every seminorm bounded by `|W|` on `C⁺ ∪ Δ` is bounded by `N_W`. -/
theorem le_gauge (p : Seminorm ℝ V) (hp : ∀ w ∈ posCone B ∪ Δ, p w ≤ ‖W w‖) :
    p ≤ gauge B Δ hΔ he W :=
  (data B Δ hΔ he W).le_gauge p hp

/-- `N_W` is the greatest seminorm bounded by `|W|` on `C⁺ ∪ Δ`. -/
theorem isGreatest_gauge :
    IsGreatest {p : Seminorm ℝ V | ∀ w ∈ posCone B ∪ Δ, p w ≤ ‖W w‖} (gauge B Δ hΔ he W) :=
  (data B Δ hΔ he W).isGreatest_gauge

/-- `|W| ≤ N_W`. -/
theorem norm_le_gauge (v : V) : ‖W v‖ ≤ gauge B Δ hΔ he W v :=
  le_gauge ((normSeminorm ℝ ℂ).comp W) (fun _ _ => le_rfl) v

/-- `N_W = |W|` on `C⁺ ∪ Δ`. -/
theorem gauge_eq_norm {w : V} (hw : w ∈ posCone B ∪ Δ) : gauge B Δ hΔ he W w = ‖W w‖ :=
  le_antisymm (gauge_le_norm hw) (norm_le_gauge w)

/-! ## The formula when there are no roots -/

/-- The discriminant of a non-positive quadratic polynomial with non-positive leading
coefficient. -/
theorem sq_le_mul_of_forall_nonpos {A b C : ℝ} (hC : C ≤ 0)
    (h : ∀ t : ℝ, A + 2 * t * b + t ^ 2 * C ≤ 0) : b ^ 2 ≤ A * C := by
  rcases hC.lt_or_eq with hC | hC
  · have := h (-b / C)
    have e : A + 2 * (-b / C) * b + (-b / C) ^ 2 * C = A - b ^ 2 / C := by
      field_simp; ring
    rw [e, sub_nonpos, le_div_iff_of_neg hC] at this
    linarith
  · subst hC
    by_contra hlt
    rw [not_le] at hlt
    have hb : b ≠ 0 := by rintro rfl; simp at hlt
    have := h ((1 - A) / (2 * b))
    have e : A + 2 * ((1 - A) / (2 * b)) * b + ((1 - A) / (2 * b)) ^ 2 * 0 = 1 := by
      field_simp; ring
    linarith

/-- Two real numbers have a vector of any non-negative squared length orthogonal to them. -/
theorem exists_orthogonal (x y m : ℝ) (hm : 0 ≤ m) :
    ∃ α β : ℝ, x * α + y * β = 0 ∧ α ^ 2 + β ^ 2 = m := by
  by_cases h : x ^ 2 + y ^ 2 = 0
  · have hx : x = 0 := by nlinarith [sq_nonneg x, sq_nonneg y]
    have hy : y = 0 := by nlinarith [sq_nonneg x, sq_nonneg y]
    refine ⟨Real.sqrt m, 0, by simp [hx, hy], by simp [Real.sq_sqrt hm]⟩
  · have hpos : 0 < x ^ 2 + y ^ 2 := lt_of_le_of_ne (by positivity) (Ne.symm h)
    set k := Real.sqrt (m / (x ^ 2 + y ^ 2))
    have hk : k ^ 2 = m / (x ^ 2 + y ^ 2) := Real.sq_sqrt (div_nonneg hm hpos.le)
    refine ⟨-y * k, x * k, by ring, ?_⟩
    have : (-y * k) ^ 2 + (x * k) ^ 2 = (x ^ 2 + y ^ 2) * k ^ 2 := by ring
    rw [this, hk, mul_div_cancel₀ _ hpos.ne']

section Formula

variable (B) in
/-- The hypotheses of the formula: `W(v) = B(a, v) + i B(b, v)` with `a² = b² = c² > 0`,
`B(a, b) = 0`, a symmetric form, and a negative semidefinite form on the orthogonal complement
of `a` and `b`. -/
structure RowData (W : V →ₗ[ℝ] ℂ) where
  /-- The real row. -/
  a : V
  /-- The imaginary row. -/
  b : V
  /-- The common length of the rows. -/
  c : ℝ
  c_pos : 0 < c
  symm : ∀ x y, B x y = B y x
  a_sq : B a a = c ^ 2
  b_sq : B b b = c ^ 2
  a_b : B a b = 0
  W_apply : ∀ v, W v = ⟨B a v, B b v⟩
  nonpos_of_orthogonal : ∀ w, B a w = 0 → B b w = 0 → B w w ≤ 0

namespace RowData

variable (R : RowData B W)

theorem sq_norm_W (v : V) : ‖W v‖ ^ 2 = B R.a v ^ 2 + B R.b v ^ 2 := by
  rw [R.W_apply, Complex.sq_norm, Complex.normSq_mk]; ring

/-- The real row has positive square. -/
theorem exists_pos (R : RowData B W) : ∃ e, 0 < B e e :=
  ⟨R.a, by rw [R.a_sq]; exact pow_pos R.c_pos 2⟩

/-- The component of `v` orthogonal to the plane of the rows. -/
def projN (v : V) : V := v - (B R.a v / R.c ^ 2) • R.a - (B R.b v / R.c ^ 2) • R.b

theorem c_sq_ne : R.c ^ 2 ≠ 0 := (pow_pos R.c_pos 2).ne'

theorem a_projN (v : V) : B R.a (R.projN v) = 0 := by
  simp only [projN, map_sub, map_smul, smul_eq_mul, R.a_sq, R.a_b]
  field_simp [R.c_pos.ne']; ring

theorem b_projN (v : V) : B R.b (R.projN v) = 0 := by
  have hba : B R.b R.a = 0 := by rw [R.symm, R.a_b]
  simp only [projN, map_sub, map_smul, smul_eq_mul, R.b_sq, hba]
  field_simp [R.c_pos.ne']; ring

theorem projN_apply (v w : V) : B (R.projN v) w = B (R.projN v) (R.projN w) := by
  have ha : B (R.projN v) R.a = 0 := by rw [R.symm, R.a_projN]
  have hb : B (R.projN v) R.b = 0 := by rw [R.symm, R.b_projN]
  rw [show R.projN w = w - (B R.a w / R.c ^ 2) • R.a - (B R.b w / R.c ^ 2) • R.b from rfl]
  simp only [map_sub, map_smul, smul_eq_mul, ha, hb]; ring

theorem projN_self (v : V) :
    B (R.projN v) v = B v v - (B R.a v ^ 2 + B R.b v ^ 2) / R.c ^ 2 := by
  simp only [projN, map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul]
  field_simp [R.c_pos.ne']; ring

theorem projN_projN (v : V) :
    B (R.projN v) (R.projN v) = B v v - (B R.a v ^ 2 + B R.b v ^ 2) / R.c ^ 2 := by
  rw [← R.projN_apply, R.projN_self]

theorem projN_sq_nonpos (v : V) : B (R.projN v) (R.projN v) ≤ 0 :=
  R.nonpos_of_orthogonal _ (R.a_projN v) (R.b_projN v)

/-- **Cauchy–Schwarz** on the negative semidefinite part. -/
theorem sq_projN_le (v w : V) :
    B (R.projN v) w ^ 2 ≤ B (R.projN v) (R.projN v) * B (R.projN w) (R.projN w) := by
  rw [R.projN_apply]
  refine sq_le_mul_of_forall_nonpos (R.projN_sq_nonpos w) fun t => ?_
  have h := R.nonpos_of_orthogonal (R.projN v + t • R.projN w)
    (by simp [R.a_projN]) (by simp [R.b_projN])
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul] at h
  rw [R.symm (R.projN w) (R.projN v)] at h
  linarith

end RowData

/-- **The formula for the gauge.** If `Δ` is empty and `W(v) = B(a, v) + i B(b, v)` with
`a² = b² = c² > 0`, `B(a, b) = 0`, `B` symmetric and negative semidefinite on the orthogonal
complement of `a` and `b`, then `N_W(v)² = |W(v)|² + c² max(0, -v²)`. -/
theorem gauge_sq_eq (R : RowData B W) (hΔ : ∀ δ ∈ (∅ : Set V), -δ ∈ (∅ : Set V)) (v : V) :
    gauge B ∅ hΔ R.exists_pos W v ^ 2 = ‖W v‖ ^ 2 + R.c ^ 2 * max 0 (-B v v) := by
  set N := gauge B ∅ hΔ R.exists_pos W with hN
  have hc2 : 0 < R.c ^ 2 := pow_pos R.c_pos 2
  have hqdef : R.c ^ 2 * B (R.projN v) (R.projN v) =
      R.c ^ 2 * B v v - (B R.a v ^ 2 + B R.b v ^ 2) := by
    rw [R.projN_projN]; field_simp [R.c_pos.ne']
  have hW2 : ‖W v‖ ^ 2 = B R.a v ^ 2 + B R.b v ^ 2 := R.sq_norm_W v
  set x := B R.a v
  set y := B R.b v
  set q := B (R.projN v) (R.projN v) with hq
  -- The target value.
  set M := max (x ^ 2 + y ^ 2) (-(R.c ^ 2 * q)) with hM
  have hrhs : ‖W v‖ ^ 2 + R.c ^ 2 * max 0 (-B v v) = M := by
    rw [hW2, hM, mul_max_of_nonneg _ _ hc2.le, mul_zero, ← max_add_add_left, add_zero]
    congr 1; linarith
  rw [hrhs]
  have hN0 : 0 ≤ N v := apply_nonneg N v
  refine le_antisymm ?_ ?_
  · -- Upper bound.
    by_cases hv : 0 ≤ B v v
    · have h1 : N v ≤ ‖W v‖ := gauge_le_norm (Or.inl hv)
      have : N v ^ 2 ≤ ‖W v‖ ^ 2 := pow_le_pow_left₀ hN0 h1 2
      rw [hW2] at this; exact this.trans (le_max_left _ _)
    · rw [not_le] at hv
      -- `v` is the midpoint of two null vectors.
      set m := (-(R.c ^ 2 * q) - (x ^ 2 + y ^ 2)) / R.c ^ 4 with hm
      have hm0 : 0 ≤ m := by
        apply div_nonneg _ (by positivity)
        nlinarith
      obtain ⟨α, β, hαβ, hm'⟩ := exists_orthogonal x y m hm0
      set u := α • R.a + β • R.b with hu
      have hba : B R.b R.a = 0 := by rw [R.symm, R.a_b]
      have hq0 : q ≤ 0 := R.projN_sq_nonpos v
      have hm4 : R.c ^ 4 * m = -(R.c ^ 2 * q) - (x ^ 2 + y ^ 2) := by
        rw [hm, mul_div_cancel₀ _ (pow_pos R.c_pos 4).ne']
      have hWu : ∀ s : ℝ, s ^ 2 = 1 → ‖W (v + s • u)‖ ^ 2 = -(R.c ^ 2 * q) := by
        intro s hs
        rw [R.sq_norm_W]
        simp only [hu, map_add, map_smul, smul_eq_mul, R.a_sq, R.a_b, R.b_sq, hba]
        linear_combination (2 * s * R.c ^ 2) * hαβ + s ^ 2 * R.c ^ 4 * hm' +
          R.c ^ 4 * m * hs + hm4
      have hcone : ∀ s : ℝ, s ^ 2 = 1 → v + s • u ∈ posCone B ∪ ∅ := by
        intro s hs
        left
        rw [mem_posCone]
        have key : R.c ^ 2 * B (v + s • u) (v + s • u) = 0 := by
          simp only [hu, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
            smul_eq_mul, R.a_sq, R.b_sq, R.a_b, hba, R.symm v R.a, R.symm v R.b]
          linear_combination (-1 : ℝ) * hqdef + hm4 + 2 * s * R.c ^ 2 * hαβ +
            s ^ 2 * R.c ^ 4 * hm' + R.c ^ 4 * m * hs
        have := (mul_eq_zero.mp key).resolve_left hc2.ne'
        rw [this]
      have hl : IsDecomp (posCone B ∪ ∅) v [((1 : ℝ) / 2, v + (1 : ℝ) • u),
          ((1 : ℝ) / 2, v + (-1 : ℝ) • u)] := by
        refine ⟨?_, ?_⟩
        · intro p hp
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
          rcases hp with rfl | rfl
          · exact ⟨by norm_num, hcone 1 (by norm_num)⟩
          · exact ⟨by norm_num, hcone (-1) (by norm_num)⟩
        · simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
          module
      have hle := (data B ∅ hΔ R.exists_pos W).gauge_le_cost hl
      have hT : 0 ≤ -(R.c ^ 2 * q) := by nlinarith
      have hsq : ∀ s : ℝ, s ^ 2 = 1 → ‖W (v + s • u)‖ = Real.sqrt (-(R.c ^ 2 * q)) :=
        fun s hs => by rw [← hWu s hs, Real.sqrt_sq (norm_nonneg _)]
      have hNv : N v ≤ Real.sqrt (-(R.c ^ 2 * q)) := by
        have : cost (data B ∅ hΔ R.exists_pos W).f [((1 : ℝ) / 2, v + (1 : ℝ) • u),
            ((1 : ℝ) / 2, v + (-1 : ℝ) • u)] = Real.sqrt (-(R.c ^ 2 * q)) := by
          simp only [cost, data, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
          rw [hsq 1 (by norm_num), hsq (-1) (by norm_num)]; ring
        exact this ▸ hle
      have : N v ^ 2 ≤ -(R.c ^ 2 * q) := by
        calc N v ^ 2 ≤ Real.sqrt (-(R.c ^ 2 * q)) ^ 2 := pow_le_pow_left₀ hN0 hNv 2
          _ = _ := Real.sq_sqrt hT
      exact this.trans (le_max_right _ _)
  · -- Lower bound.
    refine max_le ?_ ?_
    · rw [← hW2]; exact pow_le_pow_left₀ (norm_nonneg _) (norm_le_gauge v) 2
    · have hq0 : q ≤ 0 := R.projN_sq_nonpos v
      rcases hq0.lt_or_eq with hq0 | hq0
      · -- The linear form `w ↦ B(v_N, w)`, rescaled.
        have hsq : 0 < Real.sqrt (-q) := Real.sqrt_pos.mpr (by linarith)
        set k := R.c / Real.sqrt (-q) with hk
        have hk0 : 0 ≤ k := div_nonneg R.c_pos.le hsq.le
        have hk2 : k ^ 2 = R.c ^ 2 / (-q) := by
          rw [hk, div_pow, Real.sq_sqrt (by linarith)]
        let p : Seminorm ℝ V := (normSeminorm ℝ ℝ).comp (k • B (R.projN v))
        have hp : ∀ w, p w = |k * B (R.projN v) w| := fun w => by
          simp [p, Real.norm_eq_abs]
        have hpW : ∀ w ∈ posCone B ∪ ∅, p w ≤ ‖W w‖ := by
          intro w hw
          have hw' : 0 ≤ B w w := by simpa [mem_posCone] using hw
          have hcs := R.sq_projN_le v w
          have hqw : R.c ^ 2 * B (R.projN w) (R.projN w) = R.c ^ 2 * B w w - ‖W w‖ ^ 2 := by
            rw [R.projN_projN, R.sq_norm_W]; field_simp [R.c_pos.ne']
          have hqw0 : B (R.projN w) (R.projN w) ≤ 0 := R.projN_sq_nonpos w
          -- `c² ξ(w)² ≤ (-q) |W w|²`.
          have h1 : R.c ^ 2 * B (R.projN v) w ^ 2 ≤ (-q) * ‖W w‖ ^ 2 := by
            have : R.c ^ 2 * B (R.projN v) w ^ 2 ≤ q * (R.c ^ 2 * B (R.projN w) (R.projN w)) := by
              nlinarith
            rw [hqw] at this
            have : q * (R.c ^ 2 * B w w) ≤ 0 :=
              mul_nonpos_of_nonpos_of_nonneg hq0.le (by positivity)
            nlinarith
          have h2 : (k * B (R.projN v) w) ^ 2 ≤ ‖W w‖ ^ 2 := by
            rw [mul_pow, hk2, div_mul_eq_mul_div, div_le_iff₀ (by linarith)]
            linarith
          rw [hp]
          have := norm_nonneg (W w)
          nlinarith [abs_nonneg (k * B (R.projN v) w), sq_abs (k * B (R.projN v) w)]
        have hpv : p v ≤ N v := le_gauge p hpW v
        rw [hp, R.projN_self] at hpv
        have hval : |k * (B v v - (x ^ 2 + y ^ 2) / R.c ^ 2)| ^ 2 = -(R.c ^ 2 * q) := by
          rw [sq_abs, mul_pow, hk2]
          have : B v v - (x ^ 2 + y ^ 2) / R.c ^ 2 = q := by rw [hq, R.projN_projN]
          rw [this]; field_simp
        rw [← hval]
        exact pow_le_pow_left₀ (abs_nonneg _) hpv 2
      · rw [hq0]; simp

end Formula

/-! ## The gauge off the positive planes -/

section Degenerate

variable {Δ : Set V} {hΔ : ∀ δ ∈ Δ, -δ ∈ Δ} {he : ∃ e, 0 < B e e} {W : V →ₗ[ℝ] ℂ}

/-- If `k` has non-negative square, `W k = 0` and `v + k` has non-negative square, then
`N_W(v) ≤ |W(v)|`. -/
theorem gauge_le_norm_of_add {v k : V} (hk : k ∈ posCone B) (hWk : W k = 0)
    (hvk : v + k ∈ posCone B) : gauge B Δ hΔ he W v ≤ ‖W v‖ := by
  have h := map_add_le_add (gauge B Δ hΔ he W) (v + k) (-k)
  rw [add_neg_cancel_right] at h
  have h1 := gauge_le_norm (hΔ := hΔ) (he := he) (W := W) (Or.inl hvk)
  have h2 := gauge_le_norm (hΔ := hΔ) (he := he) (W := W) (Or.inl (neg_mem_posCone B hk))
  rw [W.map_add, hWk, add_zero] at h1
  rw [W.map_neg, hWk, neg_zero, norm_zero] at h2
  linarith

omit [Module ℝ V] in
/-- A non-negative quadratic polynomial without constant term has no linear term. -/
theorem eq_zero_of_forall_nonneg {β γ : ℝ} (h : ∀ t : ℝ, 0 ≤ 2 * t * β + t ^ 2 * γ) : β = 0 := by
  by_contra hβ
  set δ := 1 / (|γ| + 1) with hδ
  have hδpos : 0 < δ := by positivity
  have hδγ : δ * γ < 1 := by
    rw [hδ, one_div, inv_mul_lt_iff₀ (by positivity)]
    linarith [le_abs_self γ]
  have := h (-β * δ)
  have hβ2 : 0 < β ^ 2 := by positivity
  nlinarith [mul_pos hβ2 hδpos]

/-- For `e` with `e² > 0` every vector becomes of non-negative square after adding a large
multiple of `e`. -/
theorem exists_add_smul_mem_posCone {e : V} (he : 0 < B e e) (v : V) :
    ∃ t : ℝ, v + t • e ∈ posCone B := by
  set K := |B v v| + |B v e| + |B e v| + 1 with hK
  set t := K / B e e + 1 with ht
  have hK1 : 1 ≤ K := by
    have := abs_nonneg (B v v); have := abs_nonneg (B v e); have := abs_nonneg (B e v); linarith
  have ht1 : 1 ≤ t := by have : 0 ≤ K / B e e := div_nonneg (by linarith) he.le; linarith
  have htK : K ≤ t * B e e := by
    rw [ht, add_mul, div_mul_cancel₀ _ he.ne']; linarith
  refine ⟨t, ?_⟩
  rw [mem_posCone]
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
  have ht0 : 0 ≤ t := by linarith
  have h1 : t * B e e * t ≥ K * t := by nlinarith
  have h5 : t * |B v v| ≥ |B v v| := by nlinarith [abs_nonneg (B v v)]
  have h6 : t * B v e ≥ -(t * |B v e|) := by nlinarith [neg_le_abs (B v e)]
  have h7 : t * B e v ≥ -(t * |B e v|) := by nlinarith [neg_le_abs (B e v)]
  have h2 : -B v v ≤ |B v v| := neg_le_abs _
  have h8 : K * t = t * |B v v| + t * |B v e| + t * |B e v| + t := by rw [hK]; ring
  nlinarith

/-- **The gauge off the positive planes.** Let `B` be symmetric and nondegenerate with a positive
definite plane, and `W(v) = B(a, v) + i B(b, v)`. If the form is positive semidefinite on the span
of `a` and `b` but this span is not a positive definite plane (some nonzero combination of `a`,
`b` has square zero), then `N_W = |W|`. -/
theorem gauge_eq_norm_of_not_isPositivePlane (hsymm : ∀ x y, B x y = B y x)
    (hnondeg : ∀ x, x ≠ 0 → ∃ y, B x y ≠ 0)
    (hplane : ∃ p q : V, ∀ s t : ℝ, (s, t) ≠ (0, 0) → 0 < B (s • p + t • q) (s • p + t • q))
    {a b : V} (hW : ∀ v, W v = ⟨B a v, B b v⟩)
    (hpsd : ∀ s t : ℝ, 0 ≤ B (s • a + t • b) (s • a + t • b))
    (hnot : ∃ s t : ℝ, (s, t) ≠ (0, 0) ∧ B (s • a + t • b) (s • a + t • b) = 0) (v : V) :
    gauge B Δ hΔ he W v = ‖W v‖ := by
  refine le_antisymm ?_ (norm_le_gauge v)
  obtain ⟨s, t, hst, hnull⟩ := hnot
  set e := s • a + t • b with he_def
  by_cases he0 : e = 0
  · -- The rows are proportional: a vector of positive square in their kernel.
    obtain ⟨r, hr⟩ : ∃ r : V, ∀ k, B r k = 0 → W k = 0 := by
      by_cases ht : t = 0
      · have hs : s ≠ 0 := by rintro rfl; exact hst (by simp [ht])
        have ha : a = 0 := by
          have : s • a = 0 := by simpa [he_def, ht] using he0
          exact (smul_eq_zero.mp this).resolve_left hs
        refine ⟨b, fun k hk => ?_⟩
        rw [hW, ha, hk]; simp; rfl
      · refine ⟨a, fun k hk => ?_⟩
        have h0 : B e k = 0 := by rw [he0]; simp
        simp only [he_def, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
          smul_eq_mul, hk, mul_zero, zero_add] at h0
        have hbk : B b k = 0 := (mul_eq_zero.mp h0).resolve_left ht
        rw [hW, hk, hbk]; rfl
    obtain ⟨p, q, hpq⟩ := hplane
    obtain ⟨k₀, hk₀r, hk₀⟩ : ∃ k₀ : V, B r k₀ = 0 ∧ 0 < B k₀ k₀ := by
      by_cases h : B r q = 0 ∧ B r p = 0
      · refine ⟨1 • p + 0 • q, by simp [h.2], hpq 1 0 (by simp)⟩
      · refine ⟨B r q • p + (-B r p) • q, ?_, hpq _ _ ?_⟩
        · simp only [map_add, map_smul, smul_eq_mul]; ring
        · intro h'
          simp only [Prod.mk.injEq, neg_eq_zero] at h'
          exact h ⟨h'.1, h'.2⟩
    obtain ⟨c, hc⟩ := exists_add_smul_mem_posCone hk₀ v
    refine gauge_le_norm_of_add (k := c • k₀) ?_ (hr _ (by simp [hk₀r])) hc
    rw [mem_posCone]; simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]
    rw [← mul_assoc]; exact mul_nonneg (mul_self_nonneg c) hk₀.le
  · -- A nonzero null vector `e` of the span, orthogonal to the span.
    have horth : ∀ x : V, (∃ s' t' : ℝ, x = s' • a + t' • b) → B e x = 0 := by
      rintro x ⟨s', t', hx⟩
      refine eq_zero_of_forall_nonneg (γ := B x x) fun l => ?_
      have hexp : B (e + l • x) (e + l • x) = 2 * l * B e x + l ^ 2 * B x x := by
        simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
          hnull]
        rw [hsymm x e]; ring
      have hmem : e + l • x = (s + l * s') • a + (t + l * t') • b := by
        rw [he_def, hx]; module
      have := hpsd (s + l * s') (t + l * t')
      rwa [← hmem, hexp] at this
    have hWe : W e = 0 := by
      rw [hW, hsymm a e, hsymm b e, horth a ⟨1, 0, by simp⟩, horth b ⟨0, 1, by simp⟩]; rfl
    have heC : e ∈ posCone B := by rw [mem_posCone, hnull]
    -- If `(v, e) ≠ 0`, subtract a multiple of `e`.
    have hmain : ∀ w : V, B w e ≠ 0 → gauge B Δ hΔ he W w ≤ ‖W w‖ := by
      intro w hw
      set c := -B w w / (2 * B w e)
      refine gauge_le_norm_of_add (k := c • e) ?_ (by rw [map_smul, hWe, smul_zero]) ?_
      · rw [mem_posCone]; simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, hnull]; simp
      · rw [mem_posCone]
        simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
          hnull]
        rw [hsymm e w]
        have : c * B w e = -B w w / 2 := by
          simp only [c]; field_simp
        nlinarith [this]
    by_cases hv : B v e = 0
    · -- Otherwise perturb `v` in a direction pairing with `e`.
      obtain ⟨y, hy⟩ := hnondeg e he0
      refine le_of_forall_pos_le_add fun ε hε => ?_
      set δ := ε / (‖W y‖ + gauge B Δ hΔ he W y + 1) with hδ
      have hden : 0 < ‖W y‖ + gauge B Δ hΔ he W y + 1 := by
        have := apply_nonneg (gauge B Δ hΔ he W) y; positivity
      have hδpos : 0 < δ := div_pos hε hden
      have hw : B (v + δ • y) e ≠ 0 := by
        simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, hv,
          zero_add]
        rw [hsymm y e]
        exact mul_ne_zero hδpos.ne' hy
      have h1 := hmain _ hw
      have h2 := map_add_le_add (gauge B Δ hΔ he W) (v + δ • y) (-(δ • y))
      rw [add_neg_cancel_right, map_neg_eq_map, map_smul_eq_mul, Real.norm_eq_abs,
        abs_of_pos hδpos] at h2
      have h3 : ‖W (v + δ • y)‖ ≤ ‖W v‖ + δ * ‖W y‖ := by
        rw [map_add, map_smul]
        refine (norm_add_le _ _).trans ?_
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos hδpos]
      have h4 : δ * (‖W y‖ + gauge B Δ hΔ he W y) ≤ ε := by
        rw [hδ, div_mul_eq_mul_div, div_le_iff₀ hden]
        have := apply_nonneg (gauge B Δ hΔ he W) y
        nlinarith
      nlinarith
    · exact hmain v hv

end Degenerate

end PositiveConeGauge
