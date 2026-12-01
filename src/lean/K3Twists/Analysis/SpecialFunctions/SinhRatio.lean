/-
Copyright (c) 2026 Chris Dare. All rights reserved.
Released under the MIT license.
-/
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Quotients of hyperbolic sines along a lattice of the line

Let `θ > 1`, `n = θ + θ⁻¹`, `λ = θ²` and `h = log λ = 2 log θ`. On a K3 surface of Picard rank one
with `H² = 2d` and `n = d + 2`, the composite `Φ` of the twists by `𝒪` and `𝒪(H)` acts on the upper
half-plane as a translation of length `h` along a geodesic `γ`, the holes of the roots on `γ` are
at distances `k h/2`, `k ∈ ℤ`, and the entropy of `Φ` is `h`. In a coordinate where `γ` is the
imaginary axis and the holes are `iθᵏ`, a stability condition whose pair of points has `pq = -c²`
(the norm on `ℂ` arbitrary, the midpoint on `γ`) sees the hole `iθᵏ` with the logarithmic ratio

  `ρ_k = log (|λθᵏ - c²/(λθᵏ)| / |θᵏ - c²/θᵏ|) = log (|sinh (t_k + h)| / |sinh t_k|)`,

`t_k = k h/2 - log c` (`Real.axisRatio_eq`). This file proves the arithmetic behind the bound from
classes:

* `Real.sq_add_one_add_inv_sq`: `λ + 1 + λ⁻¹ = n² - 1`;
* `Real.sinh_three_halves_div`: `sinh (3h/2) / sinh (h/2) = n² - 1`;
* `Real.sinh_five_quarters_div`: `sinh (5h/4) / sinh (h/4) = n² + n - 1`;
* `Real.exists_log_le_axisRatio`, `Real.exists_log_le_neg_axisRatio`: if no `t_k` vanishes, some
  `ρ_k ≥ log (n² - 1)` and some `-ρ_k ≥ log (n² - 1)`;
* `Real.exists_two_mul_log_le_axisRatio_sub`: some `ρ_k - ρ_{k'} ≥ 2 log (n² + n - 1)`, so the two
  suprema `R₊ = sup ρ_k` and `R₋ = sup (-ρ_k)` have `R₊ + R₋ ≥ 2 log (n² + n - 1)`.

Since `n² - 1 = λ + 1 + λ⁻¹ > λ`, the first bound exceeds the entropy `h = log λ`.

The proofs use only the product-to-sum formula `2 sinh A sinh B = cosh (A + B) - cosh (A - B)` and
the monotonicity of `cosh` on `[0, ∞)`.
-/

open Real

namespace Real

/-- The product-to-sum formula `2 sinh A sinh B = cosh (A + B) - cosh (A - B)`. -/
lemma two_mul_sinh_mul_sinh (A B : ℝ) : 2 * sinh A * sinh B = cosh (A + B) - cosh (A - B) := by
  rw [cosh_add, cosh_sub]; ring

lemma exp_natCast_mul_log {θ : ℝ} (hθ : 0 < θ) (k : ℕ) : exp (k * log θ) = θ ^ k := by
  rw [exp_nat_mul, exp_log hθ]

lemma sinh_natCast_mul_log {θ : ℝ} (hθ : 0 < θ) (k : ℕ) :
    sinh (k * log θ) = (θ ^ k - (θ ^ k)⁻¹) / 2 := by
  rw [sinh_eq, exp_neg, exp_natCast_mul_log hθ]

/-- `λ + 1 + λ⁻¹ = n² - 1` for `λ = θ²`, `n = θ + θ⁻¹`. -/
theorem sq_add_one_add_inv_sq {θ : ℝ} (hθ : θ ≠ 0) :
    θ ^ 2 + 1 + (θ ^ 2)⁻¹ = (θ + θ⁻¹) ^ 2 - 1 := by
  field_simp
  ring

/-- `n² - 1 > λ` for `λ = θ²`, `n = θ + θ⁻¹`. -/
lemma sq_lt_add_inv_sq_sub_one {θ : ℝ} (hθ : θ ≠ 0) : θ ^ 2 < (θ + θ⁻¹) ^ 2 - 1 := by
  rw [← sq_add_one_add_inv_sq hθ]
  have : 0 < (θ ^ 2)⁻¹ := by positivity
  linarith

/-- **`sinh (3h/2) / sinh (h/2) = n² - 1`** for `h = 2 log θ`, `θ > 0`, `θ ≠ 1`. -/
theorem sinh_three_halves_div {θ : ℝ} (hθ : 0 < θ) (h1 : θ ≠ 1) :
    sinh (3 * (2 * log θ) / 2) / sinh (2 * log θ / 2) = (θ + θ⁻¹) ^ 2 - 1 := by
  have e3 : 3 * (2 * log θ) / 2 = ((3 : ℕ) : ℝ) * log θ := by push_cast; ring
  have e1 : 2 * log θ / 2 = log θ := by ring
  rw [e3, e1, sinh_natCast_mul_log hθ, sinh_eq, exp_neg, exp_log hθ]
  have hne : θ - θ⁻¹ ≠ 0 := by
    intro h
    have : θ ^ 2 = 1 := by field_simp at h; linarith
    rcases sq_eq_one_iff.1 this with h' | h' <;> [exact h1 h'; linarith]
  rw [div_eq_iff (by simpa using hne)]
  field_simp
  ring

/-- **`sinh (5h/4) / sinh (h/4) = n² + n - 1`** for `h = 2 log θ`, `θ > 0`, `θ ≠ 1`. -/
theorem sinh_five_quarters_div {θ : ℝ} (hθ : 0 < θ) (h1 : θ ≠ 1) :
    sinh (5 * (2 * log θ) / 4) / sinh (2 * log θ / 4) = (θ + θ⁻¹) ^ 2 + (θ + θ⁻¹) - 1 := by
  set u := exp (log θ / 2) with hu
  have hu0 : 0 < u := exp_pos _
  have hlog : log θ / 2 = log u := by rw [hu, log_exp]
  have hθu : θ = u ^ 2 := by
    rw [hu, ← exp_nat_mul]; push_cast; rw [mul_div_cancel₀ _ two_ne_zero, exp_log hθ]
  have e5 : 5 * (2 * log θ) / 4 = ((5 : ℕ) : ℝ) * log u := by rw [← hlog]; push_cast; ring
  have e1 : 2 * log θ / 4 = log u := by rw [← hlog]; ring
  rw [e5, e1, sinh_natCast_mul_log hu0, sinh_eq, exp_neg, exp_log hu0, hθu]
  have hu1 : u ^ 2 ≠ 1 := hθu ▸ h1
  have hne : u - u⁻¹ ≠ 0 := by
    intro h
    apply hu1
    field_simp at h
    linarith
  rw [div_eq_iff (by simpa using hne)]
  field_simp
  ring

/-! ### The ratios along the axis -/

/-- `F(t) = log (|sinh (t + h)| / |sinh t|)`, the logarithmic ratio seen by a hole at signed
distance `t` along the axis, for the translation length `h`. -/
noncomputable def sinhShiftLog (h t : ℝ) : ℝ := log (|sinh (t + h)| / |sinh t|)

/-- `-F(t) = F(-t - h)`. -/
lemma neg_sinhShiftLog (h t : ℝ) : -sinhShiftLog h t = sinhShiftLog h (-t - h) := by
  rw [sinhShiftLog, sinhShiftLog, show -t - h + h = -t by ring, show -t - h = -(t + h) by ring,
    sinh_neg, sinh_neg, abs_neg, abs_neg, ← log_inv, inv_div]

/-- **The ratio decreases on `(0, h/2]`**: `sinh (t + h)/sinh t ≥ sinh (3h/2)/sinh (h/2)` for
`0 < t ≤ h/2`. -/
lemma sinh_three_halves_div_le {h t : ℝ} (ht : 0 < t) (hth : t ≤ h / 2) :
    sinh (3 * h / 2) / sinh (h / 2) ≤ sinh (t + h) / sinh t := by
  have hh : 0 < h := by linarith
  have hs : 0 < sinh t := sinh_pos_iff.2 ht
  have hs2 : 0 < sinh (h / 2) := sinh_pos_iff.2 (by linarith)
  rw [div_le_div_iff₀ hs2 hs]
  have e1 := two_mul_sinh_mul_sinh (3 * h / 2) t
  have e2 := two_mul_sinh_mul_sinh (t + h) (h / 2)
  have hc : cosh (t + h - h / 2) ≤ cosh (3 * h / 2 - t) :=
    cosh_le_cosh.2 (by rw [abs_of_pos (by linarith), abs_of_pos (by linarith)]; linarith)
  rw [show 3 * h / 2 + t = t + h + h / 2 by ring] at e1
  rw [show t + h - h / 2 = t + h / 2 by ring] at hc
  rw [show t + h - h / 2 = t + h / 2 by ring] at e2
  nlinarith

/-- On `(0, h/2]`, `F(t) ≥ log (sinh (3h/2)/sinh (h/2))`. -/
lemma log_le_sinhShiftLog {h t : ℝ} (ht : 0 < t) (hth : t ≤ h / 2) :
    log (sinh (3 * h / 2) / sinh (h / 2)) ≤ sinhShiftLog h t := by
  have hh : 0 < h := by linarith
  have hs : 0 < sinh t := sinh_pos_iff.2 ht
  rw [sinhShiftLog, abs_of_pos hs, abs_of_pos (sinh_pos_iff.2 (by linarith))]
  exact log_le_log (div_pos (sinh_pos_iff.2 (by linarith)) (sinh_pos_iff.2 (by linarith)))
    (sinh_three_halves_div_le ht hth)

/-- A point of the lattice `t₀ + (h/2) ℤ` in `(0, h/2]`. -/
lemma exists_lattice_mem_Ioc {h : ℝ} (hh : 0 < h) (t₀ : ℝ) :
    ∃ k : ℤ, 0 < t₀ + k * (h / 2) ∧ t₀ + k * (h / 2) ≤ h / 2 := by
  have hh2 : 0 < h / 2 := by linarith
  refine ⟨⌊-t₀ / (h / 2)⌋ + 1, ?_, ?_⟩
  · have := Int.lt_floor_add_one (-t₀ / (h / 2))
    push_cast
    have : -t₀ < (⌊-t₀ / (h / 2)⌋ + 1) * (h / 2) := by rwa [← div_lt_iff₀ hh2]
    linarith
  · have := Int.floor_le (-t₀ / (h / 2))
    push_cast
    have : (⌊-t₀ / (h / 2)⌋ : ℝ) * (h / 2) ≤ -t₀ := by rwa [← le_div_iff₀ hh2]
    nlinarith

/-- **Some hole on the axis sees at least `log (sinh (3h/2)/sinh (h/2))`.** -/
theorem exists_log_le_sinhShiftLog {h : ℝ} (hh : 0 < h) (t₀ : ℝ) :
    ∃ k : ℤ, log (sinh (3 * h / 2) / sinh (h / 2)) ≤ sinhShiftLog h (t₀ + k * (h / 2)) := by
  obtain ⟨k, hk0, hk1⟩ := exists_lattice_mem_Ioc hh t₀
  exact ⟨k, log_le_sinhShiftLog hk0 hk1⟩

/-- **The same bound for `-F`.** -/
theorem exists_log_le_neg_sinhShiftLog {h : ℝ} (hh : 0 < h) (t₀ : ℝ) :
    ∃ k : ℤ, log (sinh (3 * h / 2) / sinh (h / 2)) ≤ -sinhShiftLog h (t₀ + k * (h / 2)) := by
  obtain ⟨k, hk⟩ := exists_log_le_sinhShiftLog hh (-t₀ - h)
  refine ⟨-k, ?_⟩
  rw [neg_sinhShiftLog]
  convert hk using 2
  push_cast
  ring

/-- `(C₅ - u)/(C₁ - u) ≥ (C₅ - 1)/(C₁ - 1)` for `1 ≤ u < C₁ < C₅`. -/
lemma div_le_div_of_one_le {C₁ C₅ u : ℝ} (hu : 1 ≤ u) (hu1 : u < C₁) (h15 : C₁ ≤ C₅) :
    (C₅ - 1) / (C₁ - 1) ≤ (C₅ - u) / (C₁ - u) := by
  have h1 : 0 < C₁ - 1 := by linarith
  have h2 : 0 < C₁ - u := by linarith
  rw [div_le_div_iff₀ h1 h2]
  nlinarith [mul_nonneg (sub_nonneg.2 hu) (sub_nonneg.2 h15)]

/-- **The sum of the two suprema.** If no point of the lattice `t₀ + (h/2) ℤ` is `0`, there are
`k`, `k'` with `F(t_k) - F(t_{k'}) ≥ 2 log (sinh (5h/4)/sinh (h/4))`. -/
theorem exists_two_mul_log_le_sinhShiftLog_sub {h : ℝ} (hh : 0 < h) {t₀ : ℝ}
    (hno : ∀ k : ℤ, t₀ + k * (h / 2) ≠ 0) :
    ∃ k k' : ℤ, 2 * log (sinh (5 * h / 4) / sinh (h / 4)) ≤
      sinhShiftLog h (t₀ + k * (h / 2)) - sinhShiftLog h (t₀ + k' * (h / 2)) := by
  obtain ⟨k, hk0, hk1⟩ := exists_lattice_mem_Ioc hh t₀
  set t := t₀ + k * (h / 2) with ht
  have hk1' : t < h / 2 := by
    refine lt_of_le_of_ne hk1 fun heq ↦ hno (k - 1) ?_
    push_cast
    linarith
  refine ⟨k, k - 3, ?_⟩
  have ht' : t₀ + ((k - 3 : ℤ) : ℝ) * (h / 2) = t - 3 * h / 2 := by push_cast; ring
  rw [ht']
  -- the four sines, all positive after taking absolute values
  have s1 : 0 < sinh (t + h) := sinh_pos_iff.2 (by linarith)
  have s2 : 0 < sinh t := sinh_pos_iff.2 hk0
  have s3 : 0 < sinh (3 * h / 2 - t) := sinh_pos_iff.2 (by linarith)
  have s4 : 0 < sinh (h / 2 - t) := sinh_pos_iff.2 (by linarith)
  have a3 : |sinh (t - 3 * h / 2)| = sinh (3 * h / 2 - t) := by
    rw [show t - 3 * h / 2 = -(3 * h / 2 - t) by ring, sinh_neg, abs_neg, abs_of_pos s3]
  have a4 : |sinh (t - 3 * h / 2 + h)| = sinh (h / 2 - t) := by
    rw [show t - 3 * h / 2 + h = -(h / 2 - t) by ring, sinh_neg, abs_neg, abs_of_pos s4]
  have hF : sinhShiftLog h t - sinhShiftLog h (t - 3 * h / 2) =
      log ((2 * sinh (t + h) * sinh (3 * h / 2 - t)) / (2 * sinh t * sinh (h / 2 - t))) := by
    rw [sinhShiftLog, sinhShiftLog, a3, a4, abs_of_pos s1, abs_of_pos s2,
      ← log_div (div_pos s1 s2).ne' (div_pos s4 s3).ne']
    congr 1
    field_simp
  rw [hF, two_mul_sinh_mul_sinh, two_mul_sinh_mul_sinh]
  have q5 : 0 < sinh (5 * h / 4) := sinh_pos_iff.2 (by linarith)
  have q1 : 0 < sinh (h / 4) := sinh_pos_iff.2 (by linarith)
  have hsq : 2 * log (sinh (5 * h / 4) / sinh (h / 4)) =
      log ((cosh (5 * h / 4 + 5 * h / 4) - cosh (5 * h / 4 - 5 * h / 4)) /
        (cosh (h / 4 + h / 4) - cosh (h / 4 - h / 4))) := by
    have hp := log_pow (sinh (5 * h / 4) / sinh (h / 4)) 2
    push_cast at hp
    rw [← two_mul_sinh_mul_sinh, ← two_mul_sinh_mul_sinh, ← hp]
    congr 1
    field_simp
  rw [hsq]
  simp only [sub_self, cosh_zero]
  have hu : 1 ≤ cosh (t + h - (3 * h / 2 - t)) := one_le_cosh _
  have hC1 : cosh (t + (h / 2 - t)) = cosh (h / 4 + h / 4) := by ring_nf
  have hC5 : cosh (t + h + (3 * h / 2 - t)) = cosh (5 * h / 4 + 5 * h / 4) := by ring_nf
  have hmid : cosh (t - (h / 2 - t)) = cosh (t + h - (3 * h / 2 - t)) := by ring_nf
  rw [hC1, hC5, hmid]
  have hlt : cosh (t + h - (3 * h / 2 - t)) < cosh (h / 4 + h / 4) := by
    refine cosh_lt_cosh.2 ?_
    rw [abs_of_pos (show 0 < h / 4 + h / 4 by linarith), abs_lt]
    constructor <;> linarith
  have hle : cosh (h / 4 + h / 4) ≤ cosh (5 * h / 4 + 5 * h / 4) :=
    cosh_le_cosh.2 (by rw [abs_of_pos (by linarith), abs_of_pos (by linarith)]; linarith)
  have hpos : 0 < (cosh (5 * h / 4 + 5 * h / 4) - 1) / (cosh (h / 4 + h / 4) - 1) :=
    div_pos (by linarith [one_le_cosh (h / 4 + h / 4)])
      (by linarith [hu.trans_lt hlt])
  exact log_le_log hpos (div_le_div_of_one_le hu hlt hle)

/-! ### The holes `iθᵏ` -/

/-- `x - c²/x = 2c sinh (log (x/c))` for `x, c > 0`. -/
lemma sub_sq_div_eq_sinh {x c : ℝ} (hx : 0 < x) (hc : 0 < c) :
    x - c ^ 2 / x = 2 * c * sinh (log (x / c)) := by
  rw [sinh_eq, exp_neg, exp_log (div_pos hx hc)]
  field_simp

/-- `ρ_k = log (|λθᵏ - c²/(λθᵏ)| / |θᵏ - c²/θᵏ|)`, `λ = θ²`: the logarithmic ratio at the hole
`iθᵏ` on the axis for a pair of points with `pq = -c²`. -/
noncomputable def axisRatio (θ c : ℝ) (k : ℤ) : ℝ :=
  log (|θ ^ 2 * θ ^ k - c ^ 2 / (θ ^ 2 * θ ^ k)| / |θ ^ k - c ^ 2 / θ ^ k|)

/-- `ρ_k = F(t_k)` with `h = 2 log θ` and `t_k = k log θ - log c = k h/2 - log c`. -/
theorem axisRatio_eq {θ c : ℝ} (hθ : 0 < θ) (hc : 0 < c) (k : ℤ) :
    axisRatio θ c k = sinhShiftLog (2 * log θ) (-log c + k * (2 * log θ / 2)) := by
  have hk : 0 < θ ^ k := zpow_pos hθ k
  rw [axisRatio, sub_sq_div_eq_sinh (by positivity) hc, sub_sq_div_eq_sinh hk hc]
  simp only [abs_mul]
  rw [mul_div_mul_left _ _ (by positivity), sinhShiftLog]
  congr 4
  · rw [log_div (by positivity) hc.ne', log_mul (by positivity) hk.ne', log_pow, log_zpow]
    push_cast
    ring
  · rw [log_div hk.ne' hc.ne', log_zpow]
    ring

/-- **Some hole on the axis sees at least `log (n² - 1)`**, for a pair with `pq = -c²`:
`R₊ ≥ log (n² - 1) > log λ`. -/
theorem exists_log_le_axisRatio {θ c : ℝ} (hθ : 1 < θ) (hc : 0 < c) :
    ∃ k : ℤ, log ((θ + θ⁻¹) ^ 2 - 1) ≤ axisRatio θ c k := by
  have hθ0 : 0 < θ := by linarith
  have hh : 0 < 2 * log θ := by have := log_pos hθ; linarith
  obtain ⟨k, hk⟩ := exists_log_le_sinhShiftLog hh (-log c)
  refine ⟨k, ?_⟩
  rwa [axisRatio_eq hθ0 hc, ← sinh_three_halves_div hθ0 hθ.ne']

/-- **Some hole on the axis sees at most `-log (n² - 1)`**: `R₋ ≥ log (n² - 1)`. -/
theorem exists_log_le_neg_axisRatio {θ c : ℝ} (hθ : 1 < θ) (hc : 0 < c) :
    ∃ k : ℤ, log ((θ + θ⁻¹) ^ 2 - 1) ≤ -axisRatio θ c k := by
  have hθ0 : 0 < θ := by linarith
  have hh : 0 < 2 * log θ := by have := log_pos hθ; linarith
  obtain ⟨k, hk⟩ := exists_log_le_neg_sinhShiftLog hh (-log c)
  refine ⟨k, ?_⟩
  rwa [axisRatio_eq hθ0 hc, ← sinh_three_halves_div hθ0 hθ.ne']

/-- **`R₊ + R₋ ≥ 2 log (n² + n - 1)`** for a pair with `pq = -c²` whose midpoint is not a hole
(`θᵏ ≠ c` for all `k`). -/
theorem exists_two_mul_log_le_axisRatio_sub {θ c : ℝ} (hθ : 1 < θ) (hc : 0 < c)
    (hno : ∀ k : ℤ, θ ^ k ≠ c) :
    ∃ k k' : ℤ, 2 * log ((θ + θ⁻¹) ^ 2 + (θ + θ⁻¹) - 1) ≤ axisRatio θ c k - axisRatio θ c k' := by
  have hθ0 : 0 < θ := by linarith
  have hh : 0 < 2 * log θ := by have := log_pos hθ; linarith
  have hno' : ∀ k : ℤ, -log c + k * (2 * log θ / 2) ≠ 0 := by
    intro k hk
    apply hno k
    have : log (θ ^ k) = log c := by rw [log_zpow]; linarith
    exact log_injOn_pos (zpow_pos hθ0 k) hc this
  obtain ⟨k, k', hk⟩ := exists_two_mul_log_le_sinhShiftLog_sub hh hno'
  refine ⟨k, k', ?_⟩
  rwa [axisRatio_eq hθ0 hc, axisRatio_eq hθ0 hc, ← sinh_five_quarters_div hθ0 hθ.ne']

end Real
