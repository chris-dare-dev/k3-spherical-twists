/-
Copyright (c) 2026 Chris Dare. All rights reserved.
Released under the MIT license.
-/
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.LinearCombination

/-!
# The stable-class inequality and the shift of the B-field on the conformal orbit

On the orbit `σ^β_{t,τ}` of the large-volume ray of a K3 surface, a class with reduced class
`(r, δ, ς)` has charge `Z = a(r + κδτ) - ς`, with `a = ½t²ω²` and `κ = 2/ω²`; write
`τ = u + iw`.

* `Complex.abs_le_mul_norm_charge`, **the stable-class inequality**: if `r` is an integer,
  `rς ≤ 1 + ¼κδ²` (the support inequality of a stable object,
  `Mukai.mul_reducedVarsigma_le`), `w > 0` and `a ≥ max(25/8, 1/(16κw²))`, then
  `|ς| ≤ 4(1 + |u|/w) |Z|`. The constant must grow with `|u|/w`.
* `Complex.shiftMap`: the real-linear map `g̃` of `ℂ` with `g̃(1) = p` and `g̃(τ) = q`
  (`Complex.shiftMap_add_mul`), for `w ≠ 0`.
* `Complex.shiftedCharge_eq`, **the shift along `ω`**: with
  `p = 1 - 2ητ - η²/(aκ)` and `q = τ + η/(aκ)`, the charge at `β + ηω` is
  `g̃(Z^β) - (1 - p)ς_β`, where the reduced class at `β + ηω` is `(r, δ - 2ηr/κ, ς - ηδ + η²r/κ)`
  (`Mukai.reducedDelta_add_smul`, `Mukai.reducedVarsigma_add_smul`).
* `Complex.shiftMatrix_det`: in the basis `1, τ` the determinant of `g̃` is `1 + η²/(aκ) > 0`.
* `Complex.norm_shiftMap_sub_le`: `|g̃(z) - z| ≤ γ|z|` with
  `γ = (1 + |u|/w)(2|η||τ| + η²/(aκ)) + |η|/(aκw)`.
-/

namespace Complex

/-- **The stable-class inequality.** For an integer `r`, real `δ`, `ς` with `rς ≤ 1 + ¼κδ²`,
`κ > 0`, `τ = u + iw` with `w > 0`, and `a ≥ 25/8`, `a ≥ 1/(16κw²)`:
`|ς| ≤ 4(1 + |u|/w) |a(r + κδτ) - ς|`. -/
theorem abs_le_mul_norm_charge {κ a δ ς : ℝ} {r : ℤ} {τ : ℂ} (hκ : 0 < κ) (hw : 0 < τ.im)
    (hsupp : r * ς ≤ 1 + κ * δ ^ 2 / 4) (ha1 : 25 / 8 ≤ a) (ha2 : 1 / (16 * κ * τ.im ^ 2) ≤ a) :
    |ς| ≤ 4 * (1 + |τ.re| / τ.im) * ‖(a : ℂ) * (r + κ * δ * τ) - ς‖ := by
  set u := τ.re
  set w := τ.im
  set N := ‖(a : ℂ) * (r + κ * δ * τ) - ς‖
  have ha : 0 < a := by linarith
  have hre : |a * r + a * κ * δ * u - ς| ≤ N := by
    have := abs_re_le_norm ((a : ℂ) * (r + κ * δ * τ) - ς)
    convert this using 2
    simp [u]
    ring
  have him : |a * κ * δ * w| ≤ N := by
    have := abs_im_le_norm ((a : ℂ) * (r + κ * δ * τ) - ς)
    convert this using 2
    simp [w]
    ring
  have hN : 0 ≤ N := norm_nonneg _
  by_contra hcon
  rw [not_le] at hcon
  have huw : 0 ≤ |u| / w := div_nonneg (abs_nonneg u) hw.le
  -- `N(1 + |u|/w) < |ς|/4`, in particular `N < |ς|/4`
  have h4 : N * (1 + |u| / w) < |ς| / 4 := by linarith
  have hN4 : N < |ς| / 4 := by nlinarith
  have hς : 0 < |ς| := by linarith
  -- `aκ|δ|w ≤ N` and `aκ|δ||u| ≤ N|u|/w`
  have hA : a * κ * |δ| * w ≤ N := by
    rw [abs_mul, abs_mul, abs_mul, abs_of_pos ha, abs_of_pos hκ, abs_of_pos hw] at him
    exact him
  have hB : a * κ * |δ| * |u| ≤ N * (|u| / w) := by
    rw [mul_div_assoc', le_div_iff₀ hw]
    nlinarith [abs_nonneg u]
  -- `|ar - ς| < |ς|/4`
  have hC : |a * r - ς| < |ς| / 4 := by
    have : |a * r - ς| ≤ |a * r + a * κ * δ * u - ς| + |a * κ * δ * u| := by
      have := abs_sub (a * r + a * κ * δ * u - ς) (a * κ * δ * u)
      convert this using 2
      ring
    have h' : |a * κ * δ * u| = a * κ * |δ| * |u| := by
      rw [abs_mul, abs_mul, abs_mul, abs_of_pos ha, abs_of_pos hκ]
    nlinarith
  -- `a r ς ≥ 3ς²/4`
  have hD : 3 * ς ^ 2 / 4 ≤ a * r * ς := by
    have h1 : -((a * r - ς) * ς) ≤ |a * r - ς| * |ς| := by
      rw [← abs_mul]; exact neg_le_abs _
    have h2 : |a * r - ς| * |ς| ≤ |ς| / 4 * |ς| :=
      mul_le_mul_of_nonneg_right hC.le (abs_nonneg _)
    have h3 : |ς| * |ς| = ς ^ 2 := by rw [← abs_mul, abs_mul_self, sq]
    nlinarith
  -- `aκδ² < ς²`
  have hE : a * κ * δ ^ 2 < ς ^ 2 := by
    have h1 : (a * κ * |δ| * w) ^ 2 < (|ς| / 4) ^ 2 := by
      have : 0 ≤ a * κ * |δ| * w := by positivity
      exact pow_lt_pow_left₀ (hA.trans_lt hN4) this two_ne_zero
    have h2 : 1 ≤ 16 * a * κ * w ^ 2 := by
      rw [div_le_iff₀ (by positivity)] at ha2
      nlinarith
    have h3 : a * κ * δ ^ 2 ≤ a * κ * δ ^ 2 * (16 * a * κ * w ^ 2) :=
      le_mul_of_one_le_right (by positivity) h2
    have h4 : (a * κ * |δ| * w) ^ 2 * 16 = a * κ * δ ^ 2 * (16 * a * κ * w ^ 2) := by
      rw [mul_pow, mul_pow, mul_pow, sq_abs]; ring
    have h5 : (|ς| / 4) ^ 2 * 16 = ς ^ 2 := by rw [div_pow, sq_abs]; ring
    nlinarith
  -- `ς² < 2a`
  have hF : ς ^ 2 < 2 * a := by
    have : a * (r * ς) ≤ a * (1 + κ * δ ^ 2 / 4) := mul_le_mul_of_nonneg_left hsupp ha.le
    nlinarith
  -- `r ≠ 0`, so `a ≤ |ar| < 5|ς|/4`
  have hr : r ≠ 0 := by
    rintro rfl
    simp at hC
    linarith
  have hr1 : (1 : ℝ) ≤ |(r : ℝ)| := by exact_mod_cast Int.one_le_abs hr
  have hG : a < 5 * |ς| / 4 := by
    have : |a * r| ≤ |a * r - ς| + |ς| := by
      have := abs_add_le (a * r - ς) ς
      rwa [sub_add_cancel] at this
    rw [abs_mul, abs_of_pos ha] at this
    nlinarith
  have hH : a ^ 2 < 25 * ς ^ 2 / 16 := by
    have : a ^ 2 < (5 * |ς| / 4) ^ 2 := pow_lt_pow_left₀ hG ha.le two_ne_zero
    rw [div_pow, mul_pow, sq_abs] at this
    linarith
  nlinarith

/-! ### The shift of the B-field along `ω` -/

/-- The real-linear map `g̃` of `ℂ` with `g̃(1) = p`, `g̃(τ) = q`: `x + yτ ↦ xp + yq` for real
`x`, `y`, where `y = Im z / Im τ` and `x = Re z - y Re τ`. -/
noncomputable def shiftMap (p q τ z : ℂ) : ℂ :=
  ((z.re - z.im / τ.im * τ.re : ℝ) : ℂ) * p + ((z.im / τ.im : ℝ) : ℂ) * q

/-- `g̃(x + yτ) = xp + yq` for real `x`, `y`, if `Im τ ≠ 0`. -/
theorem shiftMap_add_mul (p q : ℂ) {τ : ℂ} (hw : τ.im ≠ 0) (x y : ℝ) :
    shiftMap p q τ (x + y * τ) = x * p + y * q := by
  have hre : (x + y * τ : ℂ).re = x + y * τ.re := by simp
  have him : (x + y * τ : ℂ).im = y * τ.im := by simp
  rw [shiftMap, hre, him, mul_div_cancel_right₀ _ hw, add_sub_cancel_right]

/-- **The charge after a shift along `ω`.** With `p = 1 - 2ητ - η²/(aκ)` and
`q = τ + η/(aκ)`, `a(r + κδ'τ) - ς' = g̃(a(r + κδτ) - ς) - (1 - p)ς` for the shifted reduced class
`δ' = δ - 2ηr/κ`, `ς' = ς - ηδ + η²r/κ`. -/
theorem shiftedCharge_eq {a κ : ℝ} (ha : a ≠ 0) (hκ : κ ≠ 0) {τ : ℂ} (hw : τ.im ≠ 0)
    (η r δ ς : ℝ) :
    let p : ℂ := 1 - 2 * η * τ - ((η ^ 2 / (a * κ) : ℝ) : ℂ)
    let q : ℂ := τ + ((η / (a * κ) : ℝ) : ℂ)
    (a : ℂ) * (r + κ * ((δ - 2 * η * r / κ : ℝ) : ℂ) * τ) - ((ς - η * δ + η ^ 2 * r / κ : ℝ) : ℂ) =
      shiftMap p q τ ((a : ℂ) * (r + κ * δ * τ) - ς) - (1 - p) * ς := by
  intro p q
  have h : (a : ℂ) * (r + κ * δ * τ) - ς = ((a * r - ς : ℝ) : ℂ) + ((a * κ * δ : ℝ) : ℂ) * τ := by
    push_cast; ring
  rw [h, shiftMap_add_mul p q hw]
  simp only [p, q]
  have ha' : (a : ℂ) ≠ 0 := by exact_mod_cast ha
  have hκ' : (κ : ℂ) ≠ 0 := by exact_mod_cast hκ
  push_cast
  field_simp
  ring

/-- **The determinant of `g̃`.** In the basis `1, τ`, `p = (1 - η²/(aκ)) - 2ητ` and
`q = η/(aκ) + τ`, and the determinant is `1 + η²/(aκ)`. -/
theorem shiftMatrix_det (η a κ : ℝ) :
    (1 - η ^ 2 / (a * κ)) * 1 - η / (a * κ) * (-2 * η) = 1 + η ^ 2 / (a * κ) := by
  ring

/-- **The distortion of `g̃`.** For `τ = u + iw` with `w > 0`:
`|g̃(z) - z| ≤ ((1 + |u|/w)|p - 1| + |q - τ|/w) |z|`. -/
theorem norm_shiftMap_sub_le_of (p q : ℂ) {τ : ℂ} (hw : 0 < τ.im) (z : ℂ) :
    ‖shiftMap p q τ z - z‖ ≤ ((1 + |τ.re| / τ.im) * ‖p - 1‖ + ‖q - τ‖ / τ.im) * ‖z‖ := by
  set y := z.im / τ.im
  set x := z.re - y * τ.re
  have hz : z = x + y * τ := by
    apply Complex.ext <;> simp [x, y, hw.ne']
  have hy : |y| ≤ ‖z‖ / τ.im := by
    rw [abs_div, abs_of_pos hw]
    exact div_le_div_of_nonneg_right (abs_im_le_norm z) hw.le
  have hx : |x| ≤ (1 + |τ.re| / τ.im) * ‖z‖ := by
    have h1 : |x| ≤ |z.re| + |y| * |τ.re| := by
      have := abs_sub (z.re) (y * τ.re)
      rwa [abs_mul] at this
    have h2 : |y| * |τ.re| ≤ ‖z‖ / τ.im * |τ.re| := mul_le_mul_of_nonneg_right hy (abs_nonneg _)
    have h3 := abs_re_le_norm z
    have h4 : ‖z‖ / τ.im * |τ.re| = |τ.re| / τ.im * ‖z‖ := by ring
    nlinarith
  have hdiff : shiftMap p q τ z - z = x * (p - 1) + y * (q - τ) := by
    conv_lhs => rw [hz, shiftMap_add_mul p q hw.ne']
    ring
  rw [hdiff]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, norm_mul, norm_real, norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
  have e1 : |x| * ‖p - 1‖ ≤ (1 + |τ.re| / τ.im) * ‖z‖ * ‖p - 1‖ :=
    mul_le_mul_of_nonneg_right hx (norm_nonneg _)
  have e2 : |y| * ‖q - τ‖ ≤ ‖z‖ / τ.im * ‖q - τ‖ := mul_le_mul_of_nonneg_right hy (norm_nonneg _)
  have e3 : ‖z‖ / τ.im * ‖q - τ‖ = ‖q - τ‖ / τ.im * ‖z‖ := by ring
  nlinarith

/-- **The distortion bound of the shift.** For `p = 1 - 2ητ - η²/(aκ)`, `q = τ + η/(aκ)`,
`aκ > 0` and `w > 0`: `|g̃(z) - z| ≤ γ|z|` with
`γ = (1 + |u|/w)(2|η||τ| + η²/(aκ)) + |η|/(aκw)`. -/
theorem norm_shiftMap_sub_le {a κ : ℝ} (haκ : 0 < a * κ) {τ : ℂ} (hw : 0 < τ.im) (η : ℝ)
    (z : ℂ) :
    ‖shiftMap (1 - 2 * η * τ - ((η ^ 2 / (a * κ) : ℝ) : ℂ)) (τ + ((η / (a * κ) : ℝ) : ℂ)) τ z - z‖ ≤
      ((1 + |τ.re| / τ.im) * (2 * |η| * ‖τ‖ + η ^ 2 / (a * κ)) + |η| / (a * κ * τ.im)) * ‖z‖ := by
  refine (norm_shiftMap_sub_le_of _ _ hw z).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
  have hp : ‖1 - 2 * η * τ - ((η ^ 2 / (a * κ) : ℝ) : ℂ) - 1‖ ≤
      2 * |η| * ‖τ‖ + η ^ 2 / (a * κ) := by
    have e : 1 - 2 * η * τ - ((η ^ 2 / (a * κ) : ℝ) : ℂ) - 1 =
        -(2 * η * τ + ((η ^ 2 / (a * κ) : ℝ) : ℂ)) := by ring
    rw [e, norm_neg]
    refine (norm_add_le _ _).trans (le_of_eq ?_)
    have hnn : 0 ≤ η ^ 2 / (a * κ) := by positivity
    simp only [norm_mul, norm_real, Real.norm_eq_abs, Complex.norm_ofNat, abs_of_nonneg hnn]
  have hq : ‖τ + ((η / (a * κ) : ℝ) : ℂ) - τ‖ / τ.im = |η| / (a * κ * τ.im) := by
    rw [add_sub_cancel_left, norm_real, Real.norm_eq_abs, abs_div, abs_of_pos haκ, div_div]
  rw [hq]
  have h1 : 0 ≤ 1 + |τ.re| / τ.im := by positivity
  nlinarith

end Complex
