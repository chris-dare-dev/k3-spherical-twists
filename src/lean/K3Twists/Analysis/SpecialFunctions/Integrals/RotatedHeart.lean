/-
Copyright (c) 2026 Chris Dare. All rights reserved.
Released under the MIT license.
-/
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Two integrals over the rotated hearts

For a slicing and the hearts `𝒫((θ, θ + 1])`, `θ ∈ [0, 1]`, an object semistable of phase
`φ ∈ [0, 1]` lies in degree `0` of the heart at `θ` when `θ < φ` and in degree `-1` when `θ ≥ φ`
(up to the endpoint). Its contribution to `Im(e^{-iπθ} Σ_i W(H^i_θ E))` therefore carries the sign
`(-1)^{⌊θ - φ⌋ + 1}`, which is `+1` on `[0, φ)` and `-1` on `[φ, 1)`, and averaging over `θ`
recovers `e^{-iπφ}` up to the factor `i`:

* `integral_rotatedHeart`: `(π/2)(∫₀^φ e^{-iπθ} dθ - ∫_φ^1 e^{-iπθ} dθ) = i e^{-iπφ}`;
* `integral_sin_rotatedHeart`: `(π/2) ∫₀^φ sin(π(φ - θ)) dθ = (1 - cos πφ)/2`.

The first identity, applied to every HN factor, turns the real part of the twisted charge sum
`Re Σ e^{-iπφ_j} W(B_j)` of an object into `(π/2) ∫₀^1 Im(e^{-iπθ} Σ_i W(H^i_θ E)) dθ`. That
categorical statement, with the cohomology objects of the hearts `𝒫((θ, θ + 1])` as functions of
`θ`, is `Slicing.re_sum_eq_integral_heartCohomology`.
-/

open Complex Real intervalIntegral

/-- **The rotated-heart average.** For every `φ`,
`(π/2)(∫₀^φ e^{-iπθ} dθ - ∫_φ^1 e^{-iπθ} dθ) = i e^{-iπφ}`. -/
theorem integral_rotatedHeart (φ : ℝ) :
    (π / 2 : ℂ) * ((∫ θ in (0 : ℝ)..φ, Complex.exp (-(π * I) * θ)) -
        ∫ θ in φ..1, Complex.exp (-(π * I) * θ)) =
      I * Complex.exp (-(π * I) * φ) := by
  have hc : -((π : ℂ) * I) ≠ 0 := by
    simp [Real.pi_ne_zero, I_ne_zero]
  have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  rw [integral_exp_mul_complex hc, integral_exp_mul_complex hc]
  have h1 : Complex.exp (-(π * I) * ((1 : ℝ) : ℂ)) = -1 := by
    rw [ofReal_one, mul_one, Complex.exp_neg, exp_pi_mul_I]; norm_num
  rw [h1, ofReal_zero, mul_zero, Complex.exp_zero]
  field_simp
  ring_nf
  rw [I_sq]
  ring

/-- **The sine integral over the rotated hearts**:
`(π/2) ∫₀^φ sin(π(φ - θ)) dθ = (1 - cos πφ)/2`. -/
theorem integral_sin_rotatedHeart (φ : ℝ) :
    π / 2 * ∫ θ in (0 : ℝ)..φ, Real.sin (π * (φ - θ)) = (1 - Real.cos (π * φ)) / 2 := by
  have h : ∫ θ in (0 : ℝ)..φ, Real.sin (π * (φ - θ)) =
      ∫ u in (0 : ℝ)..φ, Real.sin (π * u) := by
    rw [intervalIntegral.integral_comp_sub_left (fun u => Real.sin (π * u)) φ, sub_self,
      sub_zero]
  rw [h, intervalIntegral.integral_comp_mul_left (fun u => Real.sin u) Real.pi_ne_zero,
    integral_sin, mul_zero, Real.cos_zero, smul_eq_mul]
  field_simp
