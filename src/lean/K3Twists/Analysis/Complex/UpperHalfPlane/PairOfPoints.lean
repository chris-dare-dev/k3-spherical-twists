/-
Copyright (c) 2026 Chris Dare. All rights reserved.
Released under the MIT license.
-/
import Mathlib.Analysis.Complex.UpperHalfPlane.Metric
import Mathlib.Analysis.SpecialFunctions.Arcosh
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# The pair of points of a charge

On a K3 surface of Picard rank one with `H² = 2d`, the isotropic classes `ξ_x = (1, x, dx²)`,
`x ∈ ℝ`, have the charge `Z_z(ξ_x) = -d(x - z)²` at the point `z` of the upper half-plane. A
stability condition with this point and the real-linear map `M w = αw + βw̄`, `|β| < |α|`, on `ℂ`
gives them the charges `M(-d(x - z)²)`. This file proves that this quadratic polynomial in `x` has
two roots in the upper half-plane, symmetric about `z`:

* `UpperHalfPlane.exists_sq_eq_of_norm_lt`: there is `μ` with `μ² = -β/α` and `|μ| < 1`;
* `UpperHalfPlane.charge_eq_mul_sub_mul_sub`: with `p = (z - μz̄)/(1 - μ)` and
  `q = (z + μz̄)/(1 + μ)` (`UpperHalfPlane.pairPointC`, `UpperHalfPlane.pairPoint`),
  `M(-d(x - z)²) = -d(α + β)(x - p)(x - q)` for real `x`, and `α(x - z)² + β(x - z̄)² = 0`
  exactly for `x = p` and `x = q` (`UpperHalfPlane.quadratic_eq_zero_iff`), so the pair is unique
  up to order;
* `UpperHalfPlane.cosh_dist_pairPoint`, `UpperHalfPlane.dist_pairPoint`: `p` lies at the distance
  `log ((1 + |μ|)/(1 - |μ|))` from `z`, with `cosh d(z, p) = (1 + |μ|²)/(1 - |μ|²)`, the ratio of
  the singular values `|α| ± |β|` of `M`; so does `q`, which is `p` for `-μ`;
* `UpperHalfPlane.dist_pairPoint_neg`: `d(p, q) = 2 log ((1 + |μ|)/(1 - |μ|))`, so `z` is the
  midpoint of `p` and `q`.

`p` and `q` are the preimages of `±μ` under the map `x ↦ (x - z)/(x - z̄)` from the upper
half-plane onto the unit disc; the proofs compute with them directly.
-/

open Complex ComplexConjugate Real

namespace UpperHalfPlane

/-- The point `(z - μz̄)/(1 - μ)`: the preimage of `μ` under `x ↦ (x - z)/(x - z̄)`. -/
noncomputable def pairPointC (z μ : ℂ) : ℂ := (z - μ * conj z) / (1 - μ)

lemma one_sub_ne_zero_of_norm_lt {μ : ℂ} (hμ : ‖μ‖ < 1) : (1 : ℂ) - μ ≠ 0 := by
  intro h
  have : μ = 1 := by linear_combination -h
  rw [this, norm_one] at hμ
  exact lt_irrefl _ hμ

lemma normSq_lt_one {μ : ℂ} (hμ : ‖μ‖ < 1) : normSq μ < 1 := by
  rw [← Complex.sq_norm]
  nlinarith [norm_nonneg μ]

lemma pairPointC_sub {z μ : ℂ} (hμ : ‖μ‖ < 1) :
    pairPointC z μ - z = μ * (z - conj z) / (1 - μ) := by
  have := one_sub_ne_zero_of_norm_lt hμ
  rw [pairPointC]; field_simp; ring

lemma im_pairPointC {z μ : ℂ} (hμ : ‖μ‖ < 1) :
    (pairPointC z μ).im = z.im * (1 - normSq μ) / normSq (1 - μ) := by
  have h1 : normSq (1 - μ) ≠ 0 := (Complex.normSq_pos.2 (one_sub_ne_zero_of_norm_lt hμ)).ne'
  rw [pairPointC, div_im]
  simp only [sub_im, mul_im, conj_re, conj_im, one_im, sub_re, one_re, mul_re] at *
  rw [normSq_apply, normSq_apply] at *
  simp only [sub_re, one_re, sub_im, one_im] at *
  field_simp
  ring

lemma im_pairPointC_pos {z μ : ℂ} (hz : 0 < z.im) (hμ : ‖μ‖ < 1) : 0 < (pairPointC z μ).im := by
  rw [im_pairPointC hμ]
  have := normSq_lt_one hμ
  have h1 : 0 < normSq (1 - μ) := Complex.normSq_pos.2 (one_sub_ne_zero_of_norm_lt hμ)
  have : 0 < 1 - normSq μ := by linarith
  positivity

/-- The point `p = (z - μz̄)/(1 - μ)` of the upper half-plane, for `|μ| < 1`. -/
noncomputable def pairPoint (z : ℍ) (μ : ℂ) (hμ : ‖μ‖ < 1) : ℍ :=
  ⟨pairPointC z μ, im_pairPointC_pos z.im_pos hμ⟩

@[simp] lemma coe_pairPoint (z : ℍ) (μ : ℂ) (hμ : ‖μ‖ < 1) :
    (pairPoint z μ hμ : ℂ) = pairPointC z μ := rfl

@[simp] lemma im_pairPoint (z : ℍ) (μ : ℂ) (hμ : ‖μ‖ < 1) :
    (pairPoint z μ hμ).im = (pairPointC z μ).im := rfl

lemma normSq_sub_conj (z : ℂ) : normSq (z - conj z) = 4 * z.im ^ 2 := by
  rw [normSq_apply]; simp; ring

lemma norm_neg_lt {μ : ℂ} (hμ : ‖μ‖ < 1) : ‖-μ‖ < 1 := by rwa [norm_neg]

lemma normSq_coe_sub_pairPoint (z : ℂ) {μ : ℂ} (hμ : ‖μ‖ < 1) :
    normSq (z - pairPointC z μ) = normSq μ * (4 * z.im ^ 2) / normSq (1 - μ) := by
  rw [← normSq_neg, neg_sub, pairPointC_sub hμ, normSq_div, normSq_mul, normSq_sub_conj]

theorem cosh_dist_pairPoint (z : ℍ) {μ : ℂ} (hμ : ‖μ‖ < 1) :
    Real.cosh (dist z (pairPoint z μ hμ)) = (1 + ‖μ‖ ^ 2) / (1 - ‖μ‖ ^ 2) := by
  have hm := normSq_lt_one hμ
  have hN : 0 < normSq (1 - μ) := Complex.normSq_pos.2 (one_sub_ne_zero_of_norm_lt hμ)
  have hy := z.im_pos
  rw [cosh_dist, Complex.dist_eq, Complex.sq_norm, coe_pairPoint, normSq_coe_sub_pairPoint _ hμ,
    im_pairPoint, im_pairPointC hμ, Complex.sq_norm, coe_im]
  have h1 : (1 : ℝ) - normSq μ ≠ 0 := by linarith
  field_simp
  ring

/-- `log ((1 + r)/(1 - r))` has hyperbolic cosine `(1 + r²)/(1 - r²)` for `0 ≤ r < 1`. -/
lemma cosh_log_div {r : ℝ} (hr : r < 1) (hr0 : 0 ≤ r) :
    Real.cosh (Real.log ((1 + r) / (1 - r))) = (1 + r ^ 2) / (1 - r ^ 2) := by
  have h1 : 0 < 1 - r := by linarith
  have h2 : 0 < 1 + r := by linarith
  rw [Real.cosh_eq, Real.exp_neg, Real.exp_log (by positivity),
    show (1 : ℝ) - r ^ 2 = (1 - r) * (1 + r) by ring]
  field_simp
  ring

lemma log_div_nonneg {r : ℝ} (hr : r < 1) (hr0 : 0 ≤ r) : 0 ≤ Real.log ((1 + r) / (1 - r)) :=
  Real.log_nonneg (by rw [le_div_iff₀ (by linarith)]; linarith)

/-- **`p` lies at the distance `log ((1 + |μ|)/(1 - |μ|))` from `z`.** -/
theorem dist_pairPoint (z : ℍ) {μ : ℂ} (hμ : ‖μ‖ < 1) :
    dist z (pairPoint z μ hμ) = Real.log ((1 + ‖μ‖) / (1 - ‖μ‖)) := by
  refine Real.cosh_injOn dist_nonneg (log_div_nonneg hμ (norm_nonneg μ)) ?_
  rw [cosh_dist_pairPoint, cosh_log_div hμ (norm_nonneg μ)]

lemma pairPointC_sub_pairPointC_neg {z μ : ℂ} (hμ : ‖μ‖ < 1) :
    pairPointC z μ - pairPointC z (-μ) = 2 * μ * (z - conj z) / ((1 - μ) * (1 + μ)) := by
  have h1 := one_sub_ne_zero_of_norm_lt hμ
  have h2 : (1 : ℂ) + μ ≠ 0 := by
    have := one_sub_ne_zero_of_norm_lt (norm_neg_lt hμ); simpa [sub_eq_add_neg] using this
  rw [pairPointC, pairPointC]
  rw [show (1 : ℂ) - -μ = 1 + μ by ring]
  field_simp
  ring

/-- **`d(p, q) = 2 log ((1 + |μ|)/(1 - |μ|))`**: `z` is the midpoint of `p` and `q`. -/
theorem dist_pairPoint_neg (z : ℍ) {μ : ℂ} (hμ : ‖μ‖ < 1) :
    dist (pairPoint z μ hμ) (pairPoint z (-μ) (norm_neg_lt hμ)) =
      2 * Real.log ((1 + ‖μ‖) / (1 - ‖μ‖)) := by
  have hm := normSq_lt_one hμ
  have hN1 : 0 < normSq (1 - μ) := Complex.normSq_pos.2 (one_sub_ne_zero_of_norm_lt hμ)
  have hN2 : 0 < normSq (1 - -μ) :=
    Complex.normSq_pos.2 (one_sub_ne_zero_of_norm_lt (norm_neg_lt hμ))
  have hy := z.im_pos
  have hr0 := log_div_nonneg hμ (norm_nonneg μ)
  refine Real.cosh_injOn dist_nonneg (mul_nonneg zero_le_two hr0) ?_
  rw [cosh_dist, Complex.dist_eq, Complex.sq_norm, coe_pairPoint, coe_pairPoint,
    pairPointC_sub_pairPointC_neg hμ, normSq_div, normSq_mul, normSq_mul, normSq_mul,
    normSq_sub_conj, im_pairPoint, im_pairPoint, im_pairPointC hμ, im_pairPointC (norm_neg_lt hμ),
    normSq_neg, Real.cosh_two_mul, Real.sinh_sq, cosh_log_div hμ (norm_nonneg μ), coe_im,
    Complex.sq_norm]
  have hn2 : normSq (2 : ℂ) = 4 := by rw [normSq_apply]; norm_num
  rw [hn2]
  have hN2' : 0 < normSq (1 + μ) := by simpa [sub_eq_add_neg] using hN2
  rw [show (1 : ℂ) - -μ = 1 + μ by ring]
  have h1 : (1 : ℝ) - normSq μ ≠ 0 := by linarith
  field_simp
  ring

/-- **The factorization**: for `β = -μ²α`,
`α(x - z)² + β(x - z̄)² = (α + β)(x - p)(x - q)` with `p = (z - μz̄)/(1 - μ)`,
`q = (z + μz̄)/(1 + μ)`. -/
theorem quadratic_eq_mul_sub_mul_sub (z : ℂ) {α β μ : ℂ} (hμ : ‖μ‖ < 1) (hβ : β = -μ ^ 2 * α)
    (x : ℂ) :
    α * (x - z) ^ 2 + β * (x - conj z) ^ 2 =
      (α + β) * (x - pairPointC z μ) * (x - pairPointC z (-μ)) := by
  have h1 := one_sub_ne_zero_of_norm_lt hμ
  have h2 : (1 : ℂ) + μ ≠ 0 := by
    have := one_sub_ne_zero_of_norm_lt (norm_neg_lt hμ); simpa [sub_eq_add_neg] using this
  subst hβ
  rw [pairPointC, pairPointC, show (1 : ℂ) - -μ = 1 + μ by ring]
  field_simp
  ring

/-- **There is `μ` with `μ² = -β/α` and `|μ| < 1`** when `|β| < |α|`. -/
theorem exists_sq_eq_of_norm_lt {α β : ℂ} (h : ‖β‖ < ‖α‖) :
    ∃ μ : ℂ, β = -μ ^ 2 * α ∧ ‖μ‖ < 1 := by
  have hα : α ≠ 0 := by
    intro h0; rw [h0, norm_zero] at h; exact absurd h (not_lt.2 (norm_nonneg _))
  obtain ⟨μ, hμ⟩ := IsAlgClosed.exists_pow_nat_eq (-β / α) two_pos
  refine ⟨μ, by rw [hμ]; field_simp, ?_⟩
  have hn : ‖μ‖ ^ 2 = ‖β‖ / ‖α‖ := by rw [← norm_pow, hμ, norm_div, norm_neg]
  have hlt : ‖μ‖ ^ 2 < 1 := by
    rw [hn, div_lt_one (norm_pos_iff.2 hα)]; exact h
  nlinarith [norm_nonneg μ]

/-- **The roots of `α(x - z)² + β(x - z̄)²`** are exactly `p` and `q`, for `β = -μ²α`,
`|μ| < 1` and `α ≠ 0`. -/
theorem quadratic_eq_zero_iff (z : ℂ) {α β μ : ℂ} (hα : α ≠ 0) (hμ : ‖μ‖ < 1)
    (hβ : β = -μ ^ 2 * α) (x : ℂ) :
    α * (x - z) ^ 2 + β * (x - conj z) ^ 2 = 0 ↔ x = pairPointC z μ ∨ x = pairPointC z (-μ) := by
  have hαβ : α + β ≠ 0 := by
    rw [hβ, show α + -μ ^ 2 * α = α * (1 - μ) * (1 + μ) by ring]
    have h2 : (1 : ℂ) + μ ≠ 0 := by
      have := one_sub_ne_zero_of_norm_lt (norm_neg_lt hμ); simpa [sub_eq_add_neg] using this
    exact mul_ne_zero (mul_ne_zero hα (one_sub_ne_zero_of_norm_lt hμ)) h2
  rw [quadratic_eq_mul_sub_mul_sub z hμ hβ, mul_assoc, mul_eq_zero, mul_eq_zero, sub_eq_zero,
    sub_eq_zero]
  simp [hαβ]

/-- **The charges of the isotropic classes**: for `M w = αw + βw̄` with `β = -μ²α`, `|μ| < 1`,
the charge `M(-d(x - z)²)` of `ξ_x` is `-d(α + β)(x - p)(x - q)` for real `x`. -/
theorem charge_eq_mul_sub_mul_sub (z : ℂ) {α β μ : ℂ} (hμ : ‖μ‖ < 1) (hβ : β = -μ ^ 2 * α)
    (d x : ℝ) :
    α * (-(d : ℂ) * ((x : ℂ) - z) ^ 2) + β * conj (-(d : ℂ) * ((x : ℂ) - z) ^ 2) =
      -(d : ℂ) * (α + β) * ((x : ℂ) - pairPointC z μ) * ((x : ℂ) - pairPointC z (-μ)) := by
  have h := quadratic_eq_mul_sub_mul_sub z hμ hβ (x : ℂ)
  simp only [map_mul, map_neg, map_pow, map_sub, conj_ofReal]
  linear_combination (-(d : ℂ)) * h

end UpperHalfPlane
