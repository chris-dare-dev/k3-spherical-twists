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

## Main definitions

* `PositiveConeGauge.posCone B`: the cone `C⁺ = {v : B v v ≥ 0}`.
* `PositiveConeGauge.gauge B Δ hΔ he W`: the seminorm `N_W`.

## Main statements

* `PositiveConeGauge.norm_le_gauge`: `|W(v)| ≤ N_W(v)`.
* `PositiveConeGauge.gauge_le_norm`: `N_W(w) ≤ |W(w)|` for `w ∈ C⁺ ∪ Δ`.
* `PositiveConeGauge.le_gauge`: `N_W` is the largest seminorm bounded by `|W|` on `C⁺ ∪ Δ`.
* `PositiveConeGauge.gauge_sq_eq`: the formula for `N_W` when `Δ` is empty and the rows of `W`
  are orthogonal of the same length.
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

end PositiveConeGauge
