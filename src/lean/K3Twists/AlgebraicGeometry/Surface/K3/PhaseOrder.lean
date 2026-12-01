/-
Copyright (c) 2026 Chris Dare. All rights reserved.
Released under the MIT license.
-/
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.LinearCombination

/-!
# The order of phases above a height

At `σ_{bH, tH}` with `H² = 2d` and `a = dt²`, the phase of an object `B` of the heart increases with
`ξ(B) = (ς_b(B) - ar_B)/δ_b(B)`. For a `μ_H`-stable locally free sheaf `G` of slope `μ` and
`ε = ε_G ≤ 1`,

  `ξ(G) = (dz² + ε - a)/(2dz)` for `z = μ - b > 0`,  `ξ(G[1]) = (a - dx² - ε)/(2dx)` for
  `x = b - μ > 0`,

and for a semistable pure one-dimensional sheaf `T` of slope `ν`, `ξ(T) = ν - b`. The order of the
HN factors of an object above a height comes down to the inequalities between these numbers proved
here.

* Two bundles `G, G'` of slopes `μ > μ' = μ - Δ` (`HeightArithmetic.xi_sub_xi_of_lt` and
  `HeightArithmetic.xi_shift_sub_xi_shift_of_lt`): if
  `a > 1 + (dΔ² + |ε - ε'|)²/(4dΔ²)`, then `ξ(G) > ξ(G')` for every `b < μ'` and
  `ξ(G[1]) > ξ(G'[1])` for every `b > μ`. The two differences are
  `Δ/2 + ((a - ε)Δ ∓ (ε' - ε)z)/(2dzz')` (`HeightArithmetic.xi_sub_xi`,
  `HeightArithmetic.xi_shift_sub_xi_shift`), positive exactly when the quadratics
  `dΔz² ∓ (dΔ² + ε' - ε)z + (a - ε)Δ` are, and both have discriminant
  `(dΔ² + ε' - ε)² - 4dΔ²(a - ε) < 0` (`HeightArithmetic.disc_neg`,
  `HeightArithmetic.quadratic_pos`).
* A bundle and a sheaf on a curve (`HeightArithmetic.xi_lt_of_bundle_shift` and
  `HeightArithmetic.xi_lt_of_bundle`): if `a > ε + d max(ν - μ, 0)²`, then `ξ(G[1]) > ξ(T)` for
  every `b > μ`; if `a > ε + d max(μ - ν, 0)²`, then `ξ(T) > ξ(G)` for every `b < μ`. Both hold once
  `a > 1 + d(ν - μ)²` (`HeightArithmetic.xi_order_of_lt`).
-/

namespace HeightArithmetic

/-- **A quadratic with negative discriminant is positive.** If `A > 0` and `K² < 4AC`, then
`Az² - Kz + C > 0` for every real `z`. -/
theorem quadratic_pos {A K C : ℝ} (hA : 0 < A) (hdisc : K ^ 2 < 4 * A * C) (z : ℝ) :
    0 < A * z ^ 2 - K * z + C := by
  have h : 4 * A * (A * z ^ 2 - K * z + C) = (2 * A * z - K) ^ 2 + (4 * A * C - K ^ 2) := by ring
  have : 0 < 4 * A * (A * z ^ 2 - K * z + C) := by rw [h]; nlinarith [sq_nonneg (2 * A * z - K)]
  exact pos_of_mul_pos_right this (by positivity)

/-- The difference of the phases of two bundles below both slopes: with `z = μ - b`,
`z' = z - Δ`, `ξ(G) = z/2 - (a - ε)/(2dz)`,
`ξ(G) - ξ(G') = Δ/2 + ((a - ε)Δ - (ε' - ε)z)/(2dzz')`. -/
theorem xi_sub_xi {a d Δ ε ε' z : ℝ} (hd : d ≠ 0) (hz : z ≠ 0) (hz' : z - Δ ≠ 0) :
    (d * z ^ 2 + ε - a) / (2 * d * z) - (d * (z - Δ) ^ 2 + ε' - a) / (2 * d * (z - Δ)) =
      Δ / 2 + ((a - ε) * Δ - (ε' - ε) * z) / (2 * d * z * (z - Δ)) := by
  field_simp
  ring

/-- The difference of the phases of two shifted bundles above both slopes: with `x = b - μ`,
`x' = x + Δ`, `ξ(G[1]) - ξ(G'[1]) = Δ/2 + ((a - ε)Δ + (ε' - ε)x)/(2dxx')`. -/
theorem xi_shift_sub_xi_shift {a d Δ ε ε' x : ℝ} (hd : d ≠ 0) (hx : x ≠ 0) (hx' : x + Δ ≠ 0) :
    (a - d * x ^ 2 - ε) / (2 * d * x) - (a - d * (x + Δ) ^ 2 - ε') / (2 * d * (x + Δ)) =
      Δ / 2 + ((a - ε) * Δ + (ε' - ε) * x) / (2 * d * x * (x + Δ)) := by
  field_simp
  ring

/-- The discriminant `(dΔ² + ε' - ε)² - 4dΔ²(a - ε)` is negative above the height
`1 + (dΔ² + |ε - ε'|)²/(4dΔ²)`, for `ε ≤ 1`. -/
theorem disc_neg {a d Δ ε ε' : ℝ} (hd : 0 < d) (hΔ : 0 < Δ) (hε : ε ≤ 1)
    (ha : 1 + (d * Δ ^ 2 + |ε - ε'|) ^ 2 / (4 * d * Δ ^ 2) < a) :
    (d * Δ ^ 2 + ε' - ε) ^ 2 < 4 * (d * Δ) * ((a - ε) * Δ) := by
  have h4 : 0 < 4 * d * Δ ^ 2 := by positivity
  have hK : (d * Δ ^ 2 + ε' - ε) ^ 2 ≤ (d * Δ ^ 2 + |ε - ε'|) ^ 2 := by
    refine sq_le_sq' ?_ ?_
    · have := neg_abs_le (ε - ε')
      have := le_abs_self (ε - ε')
      have : 0 ≤ d * Δ ^ 2 := by positivity
      linarith
    · have := neg_abs_le (ε - ε')
      have := le_abs_self (ε - ε')
      linarith
  have hlt : (d * Δ ^ 2 + |ε - ε'|) ^ 2 < (a - 1) * (4 * d * Δ ^ 2) :=
    (div_lt_iff₀ h4).1 (by linarith)
  have hmono : (a - 1) * (4 * d * Δ ^ 2) ≤ (a - ε) * (4 * d * Δ ^ 2) :=
    mul_le_mul_of_nonneg_right (by linarith) h4.le
  nlinarith

/-- **Two bundles below both slopes** (`b < μ' = μ - Δ`): above the height
`1 + (dΔ² + |ε - ε'|)²/(4dΔ²)`, `ξ(G) > ξ(G')`. -/
theorem xi_sub_xi_of_lt {a d Δ ε ε' z : ℝ} (hd : 0 < d) (hΔ : 0 < Δ) (hε : ε ≤ 1)
    (ha : 1 + (d * Δ ^ 2 + |ε - ε'|) ^ 2 / (4 * d * Δ ^ 2) < a) (hz : Δ < z) :
    (d * (z - Δ) ^ 2 + ε' - a) / (2 * d * (z - Δ)) < (d * z ^ 2 + ε - a) / (2 * d * z) := by
  have hz0 : 0 < z := hΔ.trans hz
  have hz' : 0 < z - Δ := by linarith
  rw [← sub_pos, xi_sub_xi hd.ne' hz0.ne' hz'.ne']
  have hq := quadratic_pos (mul_pos hd hΔ) (disc_neg hd hΔ hε ha) z
  have hden : 0 < 2 * d * z * (z - Δ) := by positivity
  have : Δ / 2 + ((a - ε) * Δ - (ε' - ε) * z) / (2 * d * z * (z - Δ)) =
      (d * Δ * z ^ 2 - (d * Δ ^ 2 + ε' - ε) * z + (a - ε) * Δ) / (2 * d * z * (z - Δ)) := by
    field_simp
    ring
  rw [this]
  positivity

/-- **Two shifted bundles above both slopes** (`b > μ`): above the height
`1 + (dΔ² + |ε - ε'|)²/(4dΔ²)`, `ξ(G[1]) > ξ(G'[1])`. -/
theorem xi_shift_sub_xi_shift_of_lt {a d Δ ε ε' x : ℝ} (hd : 0 < d) (hΔ : 0 < Δ) (hε : ε ≤ 1)
    (ha : 1 + (d * Δ ^ 2 + |ε - ε'|) ^ 2 / (4 * d * Δ ^ 2) < a) (hx : 0 < x) :
    (a - d * (x + Δ) ^ 2 - ε') / (2 * d * (x + Δ)) < (a - d * x ^ 2 - ε) / (2 * d * x) := by
  have hx' : 0 < x + Δ := by linarith
  rw [← sub_pos, xi_shift_sub_xi_shift hd.ne' hx.ne' hx'.ne']
  have hq := quadratic_pos (mul_pos hd hΔ) (disc_neg hd hΔ hε ha) (-x)
  have hden : 0 < 2 * d * x * (x + Δ) := by positivity
  have : Δ / 2 + ((a - ε) * Δ + (ε' - ε) * x) / (2 * d * x * (x + Δ)) =
      (d * Δ * (-x) ^ 2 - (d * Δ ^ 2 + ε' - ε) * (-x) + (a - ε) * Δ) / (2 * d * x * (x + Δ)) := by
    field_simp
    ring
  rw [this]
  positivity

/-- **A shifted bundle before a sheaf on a curve.** At `b = μ + x`, `x > 0`: if
`a > ε + d max(ν - μ, 0)²`, then `ξ(G[1]) = (a - dx² - ε)/(2dx) > ν - b = ξ(T)`. -/
theorem xi_lt_of_bundle_shift {a d ε μ ν x : ℝ} (hd : 0 < d) (hx : 0 < x)
    (ha : ε + d * max (ν - μ) 0 ^ 2 < a) :
    ν - (μ + x) < (a - d * x ^ 2 - ε) / (2 * d * x) := by
  rw [lt_div_iff₀ (show (0 : ℝ) < 2 * d * x by positivity)]
  rcases le_total (ν - μ) 0 with h | h
  · rw [max_eq_right h] at ha
    nlinarith [mul_nonneg (mul_nonneg hd.le hx.le) (neg_nonneg.2 h), sq_nonneg x]
  · rw [max_eq_left h] at ha
    nlinarith [mul_nonneg hd.le (sq_nonneg (x - (ν - μ)))]

/-- **A sheaf on a curve before a bundle.** At `b = μ - x`, `x > 0`: if
`a > ε + d max(μ - ν, 0)²`, then `ξ(T) = ν - b > (dx² + ε - a)/(2dx) = ξ(G)`. -/
theorem xi_lt_of_bundle {a d ε μ ν x : ℝ} (hd : 0 < d) (hx : 0 < x)
    (ha : ε + d * max (μ - ν) 0 ^ 2 < a) :
    (d * x ^ 2 + ε - a) / (2 * d * x) < ν - (μ - x) := by
  rw [div_lt_iff₀ (show (0 : ℝ) < 2 * d * x by positivity)]
  rcases le_total (μ - ν) 0 with h | h
  · rw [max_eq_right h] at ha
    nlinarith [mul_nonneg (mul_nonneg hd.le hx.le) (neg_nonneg.2 h), sq_nonneg x]
  · rw [max_eq_left h] at ha
    nlinarith [mul_nonneg hd.le (sq_nonneg (x - (μ - ν)))]

/-- **Both orders above one height.** For `ε ≤ 1` and `a > 1 + d(ν - μ)²`, both inequalities hold:
`ξ(G[1]) > ξ(T)` at every `b = μ + x` and `ξ(T) > ξ(G)` at every `b = μ - x`, `x > 0`. -/
theorem xi_order_of_lt {a d ε μ ν : ℝ} (hd : 0 < d) (hε : ε ≤ 1) (ha : 1 + d * (ν - μ) ^ 2 < a) :
    (∀ x, 0 < x → ν - (μ + x) < (a - d * x ^ 2 - ε) / (2 * d * x)) ∧
      ∀ x, 0 < x → (d * x ^ 2 + ε - a) / (2 * d * x) < ν - (μ - x) := by
  have h1 : max (ν - μ) 0 ^ 2 ≤ (ν - μ) ^ 2 := by
    rcases le_total (ν - μ) 0 with h | h
    · rw [max_eq_right h]; nlinarith [sq_nonneg (ν - μ)]
    · rw [max_eq_left h]
  have h2 : max (μ - ν) 0 ^ 2 ≤ (ν - μ) ^ 2 := by
    rcases le_total (μ - ν) 0 with h | h
    · rw [max_eq_right h]; nlinarith [sq_nonneg (ν - μ)]
    · rw [max_eq_left h]; exact le_of_eq (by ring)
  refine ⟨fun x hx ↦ xi_lt_of_bundle_shift hd hx ?_, fun x hx ↦ xi_lt_of_bundle hd hx ?_⟩
  · nlinarith [mul_le_mul_of_nonneg_left h1 hd.le]
  · nlinarith [mul_le_mul_of_nonneg_left h2 hd.le]

end HeightArithmetic
