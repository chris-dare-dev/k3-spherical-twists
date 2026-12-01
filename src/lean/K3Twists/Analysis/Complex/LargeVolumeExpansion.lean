/-
Copyright (c) 2026 Chris Dare. All rights reserved.
Released under the MIT license.
-/
import Mathlib.Analysis.Asymptotics.Defs
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Order.Filter.AtTopBot.Basic

/-!
# The second-order expansion of a charge at large volume

Let `κ = 2/ω² > 0` and, along the large-volume ray, `t > 0` and `a = t²/κ = ½ω²t²`. A factor of
reduced class `(r, δ, ς)` has charge `a r - ς + itδ`. Its norm `M` has the expansion

* `M = a|r| + c₀ + O(1/a)`, `c₀ = κδ²/(2|r|) - sgn(r) ς = δ²/(ω²|r|) - sgn(r) ς`, for `r ≠ 0`:
  exactly, `M² - (a|r| + c₀)² = ς² - c₀²` (`Complex.normSq_charge_sub_sq`);
* `M = t|δ| + O(1/t)` for `r = 0 ≠ δ`, and `M = |ς|` for `r = δ = 0`.

All three are `|M - e(t)| ≤ K/t` for `t` large, with the expected value `e(t)`
(`Complex.largeVolumeExpected`) and an explicit constant `K` (`Complex.largeVolumeBound`):
`Complex.eventually_abs_norm_charge_sub_le`. Summed over a finite family of factors,

  `Σ_j ‖a r_j - ς_j + itδ_j‖ = R a + L t + C + O(1/t)`

with `R = Σ_j |r_j|`, `L = Σ_{r_j = 0} |δ_j|` and
`C = Σ_{r_j ≠ 0} (κδ_j²/(2|r_j|) - sgn(r_j) ς_j) + Σ_{r_j = δ_j = 0} |ς_j|`
(`Complex.eventually_abs_sum_sub_le`, `Complex.isBigO_sum_sub`).
-/

open Filter Asymptotics

namespace Complex

/-- The norm of the charge `a r - ς + itδ` at `a = t²/κ`. -/
noncomputable def largeVolumeNorm (κ t : ℝ) (f : ℝ × ℝ × ℝ) : ℝ :=
  ‖((t ^ 2 / κ * f.1 - f.2.2 : ℝ) : ℂ) + ((t * f.2.1 : ℝ) : ℂ) * I‖

/-- The constant term `c₀`: `κδ²/(2|r|) - sgn(r) ς` for `r ≠ 0`, `|ς|` for `r = δ = 0`, else `0`. -/
noncomputable def largeVolumeConst (κ : ℝ) (f : ℝ × ℝ × ℝ) : ℝ :=
  if f.1 ≠ 0 then κ * f.2.1 ^ 2 / (2 * |f.1|) - SignType.sign f.1 * f.2.2
  else if f.2.1 = 0 then |f.2.2| else 0

/-- The expected value `a|r| + t|δ|[r = 0] + c₀`. -/
noncomputable def largeVolumeExpected (κ t : ℝ) (f : ℝ × ℝ × ℝ) : ℝ :=
  t ^ 2 / κ * |f.1| + (if f.1 = 0 then t * |f.2.1| else 0) + largeVolumeConst κ f

/-- The constant `K` of the error `K/t`. -/
noncomputable def largeVolumeBound (κ : ℝ) (f : ℝ × ℝ × ℝ) : ℝ :=
  if f.1 ≠ 0 then |f.2.2 ^ 2 - largeVolumeConst κ f ^ 2|
  else if f.2.1 ≠ 0 then f.2.2 ^ 2 / |f.2.1| else 0

lemma largeVolumeNorm_sq (κ t : ℝ) (f : ℝ × ℝ × ℝ) :
    largeVolumeNorm κ t f ^ 2 = (t ^ 2 / κ * f.1 - f.2.2) ^ 2 + (t * f.2.1) ^ 2 := by
  rw [largeVolumeNorm, ← normSq_eq_norm_sq, normSq_add_mul_I]

lemma largeVolumeNorm_nonneg (κ t : ℝ) (f : ℝ × ℝ × ℝ) : 0 ≤ largeVolumeNorm κ t f :=
  norm_nonneg _

/-- If `M ≥ 0`, `E > 0` and `M² - E² = D`, then `|M - E| ≤ |D|/E`. -/
lemma abs_sub_le_of_sq_sub_sq {M E D : ℝ} (hM : 0 ≤ M) (hE : 0 < E) (h : M ^ 2 - E ^ 2 = D) :
    |M - E| ≤ |D| / E := by
  rw [le_div_iff₀ hE]
  have h1 : |M - E| * (M + E) = |D| := by
    rw [← h, show M ^ 2 - E ^ 2 = (M - E) * (M + E) by ring, abs_mul,
      abs_of_nonneg (by linarith : 0 ≤ M + E)]
  calc |M - E| * E ≤ |M - E| * (M + E) := by
        exact mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)
    _ = |D| := h1

/-- **The exact identity** for `r ≠ 0` and `κ > 0`: `M² - (a|r| + c₀)² = ς² - c₀²`. -/
theorem normSq_charge_sub_sq {κ : ℝ} (hκ : 0 < κ) (t : ℝ) {f : ℝ × ℝ × ℝ} (hr : f.1 ≠ 0) :
    largeVolumeNorm κ t f ^ 2 - (t ^ 2 / κ * |f.1| + largeVolumeConst κ f) ^ 2 =
      f.2.2 ^ 2 - largeVolumeConst κ f ^ 2 := by
  rw [largeVolumeNorm_sq]
  simp only [largeVolumeConst, ne_eq, hr, not_false_eq_true, ↓reduceIte]
  have hsign : (SignType.sign f.1 : ℝ) * |f.1| = f.1 := by
    rw [mul_comm]; exact abs_mul_sign f.1
  have habs : |f.1| ≠ 0 := abs_ne_zero.2 hr
  field_simp
  linear_combination (8 * t ^ 2 * κ * f.2.2 * |f.1| ^ 2) * hsign -
    (4 * t ^ 4 * |f.1| ^ 2) * sq_abs f.1

/-- **One factor.** For `κ > 0`, eventually in `t`,
`|‖a r - ς + itδ‖ - e(t)| ≤ K/t`. -/
theorem eventually_abs_norm_charge_sub_le {κ : ℝ} (hκ : 0 < κ) (f : ℝ × ℝ × ℝ) :
    ∀ᶠ t in atTop,
      |largeVolumeNorm κ t f - largeVolumeExpected κ t f| ≤ largeVolumeBound κ f / t := by
  by_cases hr : f.1 = 0
  · by_cases hδ : f.2.1 = 0
    · -- `r = δ = 0`: the norm is `|ς|`
      refine Eventually.of_forall fun t ↦ ?_
      have hN : largeVolumeNorm κ t f = |f.2.2| := by
        rw [largeVolumeNorm, hr, hδ]
        simp [Complex.norm_real, Real.norm_eq_abs]
      simp [largeVolumeExpected, largeVolumeConst, largeVolumeBound, hr, hδ, hN]
    · -- `r = 0 ≠ δ`: the norm is `t|δ| + O(1/t)`
      filter_upwards [eventually_gt_atTop 0] with t ht
      have hE : 0 < t * |f.2.1| := mul_pos ht (abs_pos.2 hδ)
      have hexp : largeVolumeExpected κ t f = t * |f.2.1| := by
        simp [largeVolumeExpected, largeVolumeConst, hr, hδ]
      have hsq : largeVolumeNorm κ t f ^ 2 - (t * |f.2.1|) ^ 2 = f.2.2 ^ 2 := by
        rw [largeVolumeNorm_sq, hr, mul_pow, mul_pow, sq_abs]
        ring
      have h := abs_sub_le_of_sq_sub_sq (largeVolumeNorm_nonneg κ t f) hE hsq
      rw [hexp]
      refine h.trans (le_of_eq ?_)
      simp only [largeVolumeBound, hr, ne_eq, not_true_eq_false, ↓reduceIte, hδ,
        not_false_eq_true, abs_pow, sq_abs]
      field_simp
  · -- `r ≠ 0`: the norm is `a|r| + c₀ + O(1/a)`
    set c := largeVolumeConst κ f
    filter_upwards [eventually_ge_atTop (max 1 (κ * (1 + |c|) / |f.1|))] with t ht
    have ht1 : 1 ≤ t := le_of_max_le_left ht
    have ht2 : κ * (1 + |c|) / |f.1| ≤ t := le_of_max_le_right ht
    have hr' : 0 < |f.1| := abs_pos.2 hr
    -- `a|r| + c₀ ≥ t`
    have hbig : t ≤ t ^ 2 / κ * |f.1| + c := by
      have h1 : κ * (1 + |c|) ≤ t * |f.1| := by rwa [div_le_iff₀ hr'] at ht2
      have h2 : t * (1 + |c|) ≤ t ^ 2 / κ * |f.1| := by
        rw [div_mul_eq_mul_div, le_div_iff₀ hκ]
        nlinarith
      have h3 : t + |c| ≤ t * (1 + |c|) := by nlinarith [abs_nonneg c]
      linarith [neg_abs_le c]
    have hpos : 0 < t ^ 2 / κ * |f.1| + c := by linarith
    have hexp : largeVolumeExpected κ t f = t ^ 2 / κ * |f.1| + c := by
      simp [largeVolumeExpected, hr, c]
    have h :=
      abs_sub_le_of_sq_sub_sq (largeVolumeNorm_nonneg κ t f) hpos (normSq_charge_sub_sq hκ t hr)
    rw [hexp]
    refine h.trans ?_
    simp only [largeVolumeBound, ne_eq, hr, not_false_eq_true, ↓reduceIte]
    exact div_le_div_of_nonneg_left (abs_nonneg _) (by linarith) hbig

/-- `|Σ_j M_j - Σ_j e_j(t)| ≤ (Σ_j K_j)/t` eventually, over a finite family of factors. -/
theorem eventually_abs_sum_sub_le {κ : ℝ} (hκ : 0 < κ) (V : Multiset (ℝ × ℝ × ℝ)) :
    ∀ᶠ t in atTop,
      |(V.map (largeVolumeNorm κ t)).sum - (V.map (largeVolumeExpected κ t)).sum| ≤
        (V.map (largeVolumeBound κ)).sum / t := by
  induction V using Multiset.induction_on with
  | empty => exact Eventually.of_forall fun t ↦ by simp
  | cons f V ih =>
    filter_upwards [ih, eventually_abs_norm_charge_sub_le hκ f] with t h1 h2
    simp only [Multiset.map_cons, Multiset.sum_cons, add_div]
    calc |largeVolumeNorm κ t f + (V.map (largeVolumeNorm κ t)).sum -
          (largeVolumeExpected κ t f + (V.map (largeVolumeExpected κ t)).sum)|
        = |(largeVolumeNorm κ t f - largeVolumeExpected κ t f) +
          ((V.map (largeVolumeNorm κ t)).sum - (V.map (largeVolumeExpected κ t)).sum)| := by
          ring_nf
      _ ≤ _ := (abs_add_le _ _).trans (add_le_add h2 h1)

/-- The expected values sum to `R a + L t + C`. -/
theorem sum_largeVolumeExpected (κ t : ℝ) (V : Multiset (ℝ × ℝ × ℝ)) :
    (V.map (largeVolumeExpected κ t)).sum =
      t ^ 2 / κ * (V.map fun f ↦ |f.1|).sum +
        t * (V.map fun f ↦ if f.1 = 0 then |f.2.1| else 0).sum +
          (V.map (largeVolumeConst κ)).sum := by
  induction V using Multiset.induction_on with
  | empty => simp
  | cons f V ih =>
    simp only [Multiset.map_cons, Multiset.sum_cons, ih, largeVolumeExpected]
    split_ifs <;> ring

/-- **The second-order expansion at large volume**, as a big-O statement: for a finite family of
reduced classes `(r_j, δ_j, ς_j)`, `Σ_j ‖a r_j - ς_j + itδ_j‖ - (R a + L t + C) = O(1/t)`. -/
theorem isBigO_sum_sub {κ : ℝ} (hκ : 0 < κ) (V : Multiset (ℝ × ℝ × ℝ)) :
    (fun t ↦ (V.map (largeVolumeNorm κ t)).sum -
        (t ^ 2 / κ * (V.map fun f ↦ |f.1|).sum +
          t * (V.map fun f ↦ if f.1 = 0 then |f.2.1| else 0).sum +
            (V.map (largeVolumeConst κ)).sum)) =O[atTop] fun t ↦ t⁻¹ := by
  refine IsBigO.of_bound (V.map (largeVolumeBound κ)).sum ?_
  filter_upwards [eventually_abs_sum_sub_le hκ V, eventually_gt_atTop 0] with t h ht
  rw [← sum_largeVolumeExpected, Real.norm_eq_abs, Real.norm_eq_abs, abs_inv, abs_of_pos ht]
  simpa [div_eq_mul_inv] using h

end Complex
