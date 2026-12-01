/-
Copyright (c) 2026 Chris Dare. All rights reserved.
Released under the MIT license.
-/
import K3Twists.AlgebraicGeometry.Surface.K3.PicardRankOne.CuspParameters

/-!
# A shift that grows with the volume

Let `X` be a K3 surface of Picard rank at least two, `H` ample with `H² = 2d`, and `ω' = xH + N₀`
an ample class not proportional to `H`, with `x > 0`, `N₀ ∈ H^⊥` nonzero, `n₂ = |N₀|² = -N₀²` and
`w₂ = ω'² = 2dx² - n₂ > 0`. For `τ'` in the upper half-plane and `k > 0` large, take
`β_k = kω'` (so `b = kx`, the shift is `γ_k = kN₀` and `q = k²n₂/2`) and

  `a_k = w₂k(k + Re(1/τ'))/2`,   `τ = iw_k`,   `w_k = w₂|Im(1/τ')|/(4a_k x)`.

The parameters of `PicardRankOne/CuspParameters.lean` at `(a_k, b, τ)` are then

  `P^γ = P + q = kw₂/(2τ')`,   `Q = 2dkx + iw₂|Im(1/τ')|/(2x)`

(`GrowingShift.cuspP_add_q_eq`, `GrowingShift.cuspQ_eq`), and the charge of a line bundle `𝒪(D)`,
`D = cH + D^⊥` with `ω'·D = 2dxc + N₀·D^⊥`, is
`k(w₂/(2τ') + ω'·D) + icw₂|Im(1/τ')|/(2x) - s` (`GrowingShift.charge_eq`). Divided by `k` its
absolute value tends to `|w₂/(2τ') + ω'·D|` (`GrowingShift.tendsto_norm_charge_div`), a positive
multiple of the value at `𝒪(D)` of the point `τ'` of the disc of `ω'`. Here the shift is of the
order of the volume: `|γ_k|²/a_k → 2n₂/w₂ ≠ 0` (`GrowingShift.tendsto_sq_shift_div`), outside the
hypothesis `|γ|⁴/t² → 0` of the shifted cusp law.

A point of the disc of `H` takes one value on `𝒪`, `𝒪(D)` and `𝒪(2D)` for `D` of degree zero,
while the limit takes the values `κ`, `κ|1 + yτ'|` and `κ|1 + 2yτ'|`. They differ because
`|1 + zτ'| = 1` for at most one real `z ≠ 0` (`GrowingShift.subsingleton_norm_one_add_mul_eq_one`,
`GrowingShift.not_norm_one_add_mul_eq_one_and`): the limit points lie off the disc of `H`.
-/

open Filter Topology Complex

namespace AlgebraicGeometry.K3.GrowingShift

open PicardRankOne

variable (d x n₂ k : ℝ) (τ' : ℂ)

/-- `w₂ = ω'² = 2dx² - n₂`. -/
def w₂ : ℝ := 2 * d * x ^ 2 - n₂

/-- `a_k = w₂k(k + Re(1/τ'))/2`. -/
noncomputable def a : ℝ := w₂ d x n₂ * k * (k + τ'⁻¹.re) / 2

/-- `w_k = w₂|Im(1/τ')|/(4a_k x)`. -/
noncomputable def w : ℝ := w₂ d x n₂ * |τ'⁻¹.im| / (4 * a d x n₂ k τ' * x)

/-- `Im(1/τ') < 0` for `τ'` in the upper half-plane. -/
lemma im_inv_neg {τ' : ℂ} (hτ : 0 < τ'.im) : τ'⁻¹.im < 0 := by
  rw [inv_im]
  have : 0 < normSq τ' := normSq_pos.2 fun h ↦ by simp [h] at hτ
  exact div_neg_of_neg_of_pos (neg_neg_of_pos hτ) this

/-- **The shifted parameter.** `P + q = kw₂/(2τ')` at `(a_k, kx, iw_k)`, with `q = k²n₂/2`. -/
theorem cuspP_add_q_eq {x : ℝ} (hx : x ≠ 0) (ha : a d x n₂ k τ' ≠ 0) (hτ : 0 < τ'.im) :
    cuspP d (a d x n₂ k τ') (k * x) (I * w d x n₂ k τ') + ((k ^ 2 * n₂ / 2 : ℝ) : ℂ) =
      k * w₂ d x n₂ / (2 * τ') := by
  have hτ0 : τ' ≠ 0 := fun h ↦ by simp [h] at hτ
  have hrhs : (k * w₂ d x n₂ / (2 * τ') : ℂ) = ((k * w₂ d x n₂ / 2 : ℝ) : ℂ) * τ'⁻¹ := by
    push_cast
    field_simp
  rw [hrhs]
  have him := abs_of_neg (im_inv_neg hτ)
  apply Complex.ext
  · simp only [cuspP, ← ofReal_pow, add_re, sub_re, mul_re, ofReal_re, ofReal_im, one_re, I_re,
      I_im, sub_im, mul_im, one_im, re_ofNat, im_ofNat]
    simp only [a, w₂]
    ring
  · simp only [cuspP, ← ofReal_pow, add_im, sub_im, mul_im, mul_re, ofReal_re, ofReal_im, one_re,
      one_im, I_re, I_im, sub_re, re_ofNat, im_ofNat]
    simp only [w, him]
    field_simp
    ring

/-- **The degree parameter.** `Q = 2dkx + iw₂|Im(1/τ')|/(2x)` at `(a_k, kx, iw_k)`. -/
theorem cuspQ_eq {x : ℝ} (hx : x ≠ 0) (ha : a d x n₂ k τ' ≠ 0) :
    cuspQ d (a d x n₂ k τ') (k * x) (I * w d x n₂ k τ') =
      2 * d * k * x + I * ((w₂ d x n₂ * |τ'⁻¹.im| / (2 * x) : ℝ) : ℂ) := by
  have ha' : (a d x n₂ k τ' : ℂ) ≠ 0 := by exact_mod_cast ha
  have hx' : (x : ℂ) ≠ 0 := by exact_mod_cast hx
  simp only [cuspQ, w]
  push_cast
  field_simp
  ring

/-- **The charge of a line bundle.** For a class with `c`, `s`, and `ν = N₀·D^⊥`, so that
`ω'·D = 2dxc + ν`: `P^γ + cQ - s + kν = k(w₂/(2τ') + ω'·D) + icw₂|Im(1/τ')|/(2x) - s`. -/
theorem charge_eq {x : ℝ} (hx : x ≠ 0) (ha : a d x n₂ k τ' ≠ 0) (hτ : 0 < τ'.im) (c s ν : ℝ) :
    (cuspP d (a d x n₂ k τ') (k * x) (I * w d x n₂ k τ') + ((k ^ 2 * n₂ / 2 : ℝ) : ℂ)) +
        c * cuspQ d (a d x n₂ k τ') (k * x) (I * w d x n₂ k τ') - s + k * ν =
      k * (w₂ d x n₂ / (2 * τ') + (2 * d * x * c + ν : ℝ)) +
        I * c * ((w₂ d x n₂ * |τ'⁻¹.im| / (2 * x) : ℝ) : ℂ) - s := by
  rw [cuspP_add_q_eq d n₂ k τ' hx ha hτ, cuspQ_eq d n₂ k τ' hx ha]
  push_cast
  ring

/-- `a_k ≠ 0` for large `k`, when `w₂ > 0`. -/
lemma eventually_a_pos (hw : 0 < w₂ d x n₂) : ∀ᶠ k in atTop, 0 < a d x n₂ k τ' := by
  filter_upwards [eventually_gt_atTop (|τ'⁻¹.re|)] with k hk
  have h1 : 0 < k := (abs_nonneg _).trans_lt hk
  have h2 : 0 < k + τ'⁻¹.re := by linarith [neg_abs_le τ'⁻¹.re]
  unfold a
  positivity

/-- **The line bundles see the disc of `ω'`.** For `x ≠ 0`, `w₂ > 0` and `τ'` in the upper
half-plane, `‖charge(𝒪(D))‖/k → ‖w₂/(2τ') + ω'·D‖` as `k → ∞`. -/
theorem tendsto_norm_charge_div {x : ℝ} (hx : x ≠ 0) (hw : 0 < w₂ d x n₂) (hτ : 0 < τ'.im)
    (c s ν : ℝ) :
    Tendsto (fun k ↦ ‖(cuspP d (a d x n₂ k τ') (k * x) (I * w d x n₂ k τ') +
        ((k ^ 2 * n₂ / 2 : ℝ) : ℂ)) + c * cuspQ d (a d x n₂ k τ') (k * x) (I * w d x n₂ k τ') -
          s + k * ν‖ / k) atTop
      (𝓝 ‖w₂ d x n₂ / (2 * τ') + (2 * d * x * c + ν : ℝ)‖) := by
  set L : ℂ := w₂ d x n₂ / (2 * τ') + (2 * d * x * c + ν : ℝ)
  set R : ℂ := I * c * ((w₂ d x n₂ * |τ'⁻¹.im| / (2 * x) : ℝ) : ℂ) - s
  have hlim : Tendsto (fun k : ℝ ↦ ‖L + ((k : ℂ))⁻¹ * R‖) atTop (𝓝 ‖L‖) := by
    have h0 : Tendsto (fun k : ℝ ↦ ((k : ℂ))⁻¹) atTop (𝓝 0) := by
      have := (continuous_ofReal.tendsto 0).comp tendsto_inv_atTop_zero
      rw [ofReal_zero] at this
      exact this.congr fun k ↦ by simp
    have := ((h0.mul_const R).const_add L).norm
    rwa [zero_mul, add_zero] at this
  refine hlim.congr' ?_
  filter_upwards [eventually_a_pos d x n₂ τ' hw, eventually_gt_atTop 0] with k ha hk
  rw [charge_eq d n₂ k τ' hx ha.ne' hτ]
  have hk' : (k : ℂ) ≠ 0 := by exact_mod_cast hk.ne'
  have e : (k : ℂ) * (w₂ d x n₂ / (2 * τ') + ((2 * d * x * c + ν : ℝ) : ℂ)) +
      I * c * ((w₂ d x n₂ * |τ'⁻¹.im| / (2 * x) : ℝ) : ℂ) - s = (k : ℂ) * (L + (k : ℂ)⁻¹ * R) := by
    simp only [L, R]
    field_simp
    ring
  rw [e, norm_mul, Complex.norm_real, Real.norm_of_nonneg hk.le, mul_div_cancel_left₀ _ hk.ne']

/-- **The shift is of the order of the volume.** `|γ_k|²/a_k = k²n₂/a_k → 2n₂/w₂`. -/
theorem tendsto_sq_shift_div (hw : 0 < w₂ d x n₂) :
    Tendsto (fun k ↦ k ^ 2 * n₂ / a d x n₂ k τ') atTop (𝓝 (2 * n₂ / w₂ d x n₂)) := by
  have h : Tendsto (fun k : ℝ ↦ 2 * n₂ / (w₂ d x n₂ * (1 + τ'⁻¹.re * k⁻¹))) atTop
      (𝓝 (2 * n₂ / (w₂ d x n₂ * (1 + τ'⁻¹.re * 0)))) := by
    refine Tendsto.div tendsto_const_nhds ?_ (by simp [hw.ne'])
    exact (tendsto_inv_atTop_zero.const_mul _ |>.const_add 1).const_mul _
  simp only [mul_zero, add_zero, mul_one] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with k hk
  simp only [a]
  field_simp

/-- **At most one real `z ≠ 0` with `|1 + zτ'| = 1`.** `|1 + zτ'|² = 1 + 2z Re τ' + z²|τ'|²`, so
`|1 + zτ'| = 1` with `z ≠ 0` forces `z = -2 Re τ'/|τ'|²`. -/
theorem subsingleton_norm_one_add_mul_eq_one {τ' : ℂ} (hτ : τ' ≠ 0) :
    {z : ℝ | z ≠ 0 ∧ ‖1 + (z : ℂ) * τ'‖ = 1}.Subsingleton := by
  have key : ∀ z : ℝ, z ≠ 0 → ‖1 + (z : ℂ) * τ'‖ = 1 → z * normSq τ' = -2 * τ'.re := by
    intro z hz h
    have h2 : normSq (1 + (z : ℂ) * τ') = 1 := by rw [normSq_eq_norm_sq, h, one_pow]
    rw [normSq_apply] at h2
    simp only [add_re, one_re, mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero, add_im, one_im,
      mul_im, zero_add] at h2
    have : z * (z * normSq τ' + 2 * τ'.re) = 0 := by rw [normSq_apply]; linear_combination h2
    have := (mul_eq_zero.1 this).resolve_left hz
    linarith
  rintro z₁ ⟨h₁, n₁⟩ z₂ ⟨h₂, n₂⟩
  have e₁ := key z₁ h₁ n₁
  have e₂ := key z₂ h₂ n₂
  have hn : normSq τ' ≠ 0 := normSq_eq_zero.not.2 hτ
  exact mul_right_cancel₀ hn (e₁.trans e₂.symm)

/-- **The limit is off the disc of `H`.** For `τ' ≠ 0` and real `y ≠ 0`, `|1 + yτ'|` and
`|1 + 2yτ'|` are not both `1`. -/
theorem not_norm_one_add_mul_eq_one_and {τ' : ℂ} (hτ : τ' ≠ 0) {y : ℝ} (hy : y ≠ 0) :
    ¬(‖1 + (y : ℂ) * τ'‖ = 1 ∧ ‖1 + ((2 * y : ℝ) : ℂ) * τ'‖ = 1) := by
  rintro ⟨h1, h2⟩
  have := subsingleton_norm_one_add_mul_eq_one hτ ⟨hy, h1⟩ ⟨mul_ne_zero two_ne_zero hy, h2⟩
  have : y = 0 := by linarith
  exact hy this

end AlgebraicGeometry.K3.GrowingShift
