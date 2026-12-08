/-
Copyright (c) 2026 Chris Dare. All rights reserved.
Released under the MIT license.
-/
import K3Twists.Analysis.Matrix.SLTwoRate
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Positive solutions of the recursion `x_{n+2} = g x_{n+1} - x_n`

For `θ > 1` every real solution of `x_{n+2} = (θ + θ⁻¹) x_{n+1} - x_n` is `P θⁿ + Q θ⁻ⁿ`. If the
solution stays at least one, then `P > 0`: the solution tends to infinity and the ratio of
consecutive terms tends to `θ⁻¹`. With `g = θ + θ⁻¹ > 2`, `θ = sl2Rate g`.

## Main results

* `Quiver.Kronecker.rec_eq_closedForm`: the closed form of a solution.
* `Quiver.Kronecker.tendsto_atTop_of_rec`: a solution which stays at least one tends to infinity.
* `Quiver.Kronecker.tendsto_div_succ_of_rec`: its ratios `x_n / x_{n+1}` tend to `θ⁻¹`.
* `Quiver.Kronecker.tendsto_div_succ_of_rec_sl2Rate`: the same for `g > 2` and `θ = sl2Rate g`.
-/

namespace Quiver.Kronecker

open Filter Topology

variable {θ : ℝ} {x : ℕ → ℝ}

/-- The coefficient of `θⁿ` in a solution. -/
noncomputable def recP (θ : ℝ) (x : ℕ → ℝ) : ℝ := (x 1 - x 0 * θ⁻¹) / (θ - θ⁻¹)

/-- The coefficient of `θ⁻ⁿ` in a solution. -/
noncomputable def recQ (θ : ℝ) (x : ℕ → ℝ) : ℝ := (x 0 * θ - x 1) / (θ - θ⁻¹)

/-- **The closed form.** A solution of `x_{n+2} = (θ + θ⁻¹) x_{n+1} - x_n` with `θ > 1` is
`P θⁿ + Q θ⁻ⁿ`. -/
theorem rec_eq_closedForm (hθ : 1 < θ) (hrec : ∀ n, x (n + 2) = (θ + θ⁻¹) * x (n + 1) - x n)
    (n : ℕ) : x n = recP θ x * θ ^ n + recQ θ x * θ⁻¹ ^ n := by
  have h0 : θ ≠ 0 := by positivity
  have hne : θ - θ⁻¹ ≠ 0 := by
    have : θ⁻¹ < 1 := inv_lt_one_of_one_lt₀ hθ
    linarith
  have key : ∀ n, x n = recP θ x * θ ^ n + recQ θ x * θ⁻¹ ^ n ∧
      x (n + 1) = recP θ x * θ ^ (n + 1) + recQ θ x * θ⁻¹ ^ (n + 1) := by
    intro n
    induction n with
    | zero =>
      simp only [recP, recQ, pow_zero, pow_one, mul_one, zero_add]
      constructor
      · rw [← add_div, eq_div_iff hne]; ring
      · rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, eq_div_iff hne]; ring
    | succ n ih =>
      refine ⟨ih.2, ?_⟩
      have hθu : θ * θ⁻¹ = 1 := mul_inv_cancel₀ h0
      rw [hrec n, ih.1, ih.2]
      linear_combination (recP θ x * θ ^ n + recQ θ x * θ⁻¹ ^ n) * hθu
  exact (key n).1

lemma tendsto_inv_pow (hθ : 1 < θ) : Tendsto (fun n : ℕ => θ⁻¹ ^ n) atTop (𝓝 0) :=
  tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (inv_lt_one_of_one_lt₀ hθ)

/-- A solution which stays at least one has a positive leading coefficient. -/
theorem recP_pos (hθ : 1 < θ) (hrec : ∀ n, x (n + 2) = (θ + θ⁻¹) * x (n + 1) - x n)
    (hx : ∀ n, 1 ≤ x n) : 0 < recP θ x := by
  by_contra hP
  push Not at hP
  have ht : Tendsto (fun n : ℕ => recQ θ x * θ⁻¹ ^ n) atTop (𝓝 0) := by
    simpa using (tendsto_inv_pow hθ).const_mul (recQ θ x)
  obtain ⟨n, hn⟩ := (ht.eventually (gt_mem_nhds (show (0 : ℝ) < 1 by norm_num))).exists
  have h1 := hx n
  rw [rec_eq_closedForm hθ hrec n] at h1
  have : recP θ x * θ ^ n ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hP (by positivity)
  linarith

/-- **A solution which stays at least one tends to infinity.** -/
theorem tendsto_atTop_of_rec (hθ : 1 < θ) (hrec : ∀ n, x (n + 2) = (θ + θ⁻¹) * x (n + 1) - x n)
    (hx : ∀ n, 1 ≤ x n) : Tendsto x atTop atTop := by
  have hP := recP_pos hθ hrec hx
  have h1 : Tendsto (fun n : ℕ => recP θ x * θ ^ n) atTop atTop :=
    (tendsto_pow_atTop_atTop_of_one_lt hθ).const_mul_atTop hP
  have h2 : Tendsto (fun n : ℕ => recQ θ x * θ⁻¹ ^ n) atTop (𝓝 0) := by
    simpa using (tendsto_inv_pow hθ).const_mul (recQ θ x)
  have := h1.atTop_add h2
  refine this.congr fun n => ?_
  rw [rec_eq_closedForm hθ hrec n]

/-- **The ratio of consecutive terms tends to `θ⁻¹`.** -/
theorem tendsto_div_succ_of_rec (hθ : 1 < θ)
    (hrec : ∀ n, x (n + 2) = (θ + θ⁻¹) * x (n + 1) - x n) (hx : ∀ n, 1 ≤ x n) :
    Tendsto (fun n => x n / x (n + 1)) atTop (𝓝 θ⁻¹) := by
  have hP := recP_pos hθ hrec hx
  have h0 : θ ≠ 0 := by positivity
  set P := recP θ x
  set Q := recQ θ x
  have hu := tendsto_inv_pow hθ
  have hpow : ∀ n : ℕ, θ ^ n * θ⁻¹ ^ n = 1 := fun n => by
    rw [← mul_pow, mul_inv_cancel₀ h0, one_pow]
  have e1 : ∀ n, θ⁻¹ ^ n * x n = P + Q * (θ⁻¹ ^ n * θ⁻¹ ^ n) := fun n => by
    rw [rec_eq_closedForm hθ hrec n]
    linear_combination P * hpow n
  have e2 : ∀ n, θ⁻¹ ^ n * x (n + 1) = P * θ + Q * (θ⁻¹ ^ n * θ⁻¹ ^ (n + 1)) := fun n => by
    rw [rec_eq_closedForm hθ hrec (n + 1)]
    linear_combination P * θ * hpow n
  have hnum : Tendsto (fun n : ℕ => P + Q * (θ⁻¹ ^ n * θ⁻¹ ^ n)) atTop (𝓝 P) := by
    simpa using ((hu.mul hu).const_mul Q).const_add P
  have hden : Tendsto (fun n : ℕ => P * θ + Q * (θ⁻¹ ^ n * θ⁻¹ ^ (n + 1))) atTop
      (𝓝 (P * θ)) := by
    have : Tendsto (fun n : ℕ => θ⁻¹ ^ n * θ⁻¹ ^ (n + 1)) atTop (𝓝 0) := by
      simpa using hu.mul (hu.comp (tendsto_add_atTop_nat 1))
    simpa using (this.const_mul Q).const_add (P * θ)
  have hlim := hnum.div hden (by positivity)
  rw [show P / (P * θ) = θ⁻¹ by field_simp] at hlim
  refine hlim.congr fun n => ?_
  have hpn : θ⁻¹ ^ n ≠ 0 := by positivity
  simp only [Pi.div_apply]
  rw [← e1, ← e2, mul_div_mul_left _ _ hpn]

/-- The ratios tend to `(sl2Rate g)⁻¹` for a solution of `x_{n+2} = g x_{n+1} - x_n`, `g > 2`. -/
theorem tendsto_div_succ_of_rec_sl2Rate {g : ℝ} (hg : 2 < g)
    (hrec : ∀ n, x (n + 2) = g * x (n + 1) - x n) (hx : ∀ n, 1 ≤ x n) :
    Tendsto (fun n => x n / x (n + 1)) atTop (𝓝 (Matrix.sl2Rate g)⁻¹) := by
  have hθ := Matrix.one_lt_sl2Rate hg
  refine tendsto_div_succ_of_rec hθ (fun n => ?_) hx
  rw [Matrix.sl2Rate_add_inv hg.le, hrec n]

/-- A solution of `x_{n+2} = g x_{n+1} - x_n`, `g > 2`, which stays at least one tends to
infinity. -/
theorem tendsto_atTop_of_rec_sl2Rate {g : ℝ} (hg : 2 < g)
    (hrec : ∀ n, x (n + 2) = g * x (n + 1) - x n) (hx : ∀ n, 1 ≤ x n) :
    Tendsto x atTop atTop := by
  have hθ := Matrix.one_lt_sl2Rate hg
  refine tendsto_atTop_of_rec hθ (fun n => ?_) hx
  rw [Matrix.sl2Rate_add_inv hg.le, hrec n]

end Quiver.Kronecker
