/-
Copyright (c) 2026 Chris Dare. All rights reserved.
Released under the MIT license.
-/
import K3Twists.AlgebraicGeometry.Surface.K3.PicardRankOne.CentralCharge
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Complex.UpperHalfPlane.Metric

/-!
# The half-turn about a hole is an isometry

For a spherical class `δ = (r, c, s)` of positive rank on a K3 surface with `Pic X = ℤH`,
`H² = 2d`, the twist `T_δ` acts on the upper half-plane by `f(z) = m - k/(z - m)` with `m = c/r`
and `k = 1/(dr²)` (`halfTurn`, `charge_halfTurn`). It fixes the hole `h = m + i√k`
(`halfTurn_hole`) and is an involution (`halfTurn_halfTurn`). This file adds:

* `halfTurnUHP`: the map as a self-map of `ℍ`, for any real `m` and `k > 0`;
* `dist_halfTurnUHP`: it preserves the hyperbolic distance;
* `hasDerivAt_halfTurn`, `halfTurn_fixed`, `hasDerivAt_halfTurn_fixed`: its fixed point in `ℍ` is
  `m + i√k`, where its derivative is `-1`: it is the rotation by `π` about that point.
-/

noncomputable section

namespace AlgebraicGeometry.K3.PicardRankOne

open Complex UpperHalfPlane

lemma sub_ofReal_ne_zero (z : ℍ) (m : ℝ) : (z : ℂ) - m ≠ 0 := by
  intro h
  have := congrArg Complex.im h
  simp only [sub_im, ofReal_im, sub_zero, zero_im, coe_im] at this
  exact z.im_pos.ne' this

/-- The half-turn `z ↦ m - k/(z - m)` as a self-map of the upper half-plane, `k > 0`. -/
def halfTurnUHP (m : ℝ) {k : ℝ} (hk : 0 < k) (z : ℍ) : ℍ :=
  ⟨(m : ℂ) - k / ((z : ℂ) - m), im_halfTurn_pos hk z.im_pos⟩

@[simp] lemma coe_halfTurnUHP (m : ℝ) {k : ℝ} (hk : 0 < k) (z : ℍ) :
    (halfTurnUHP m hk z : ℂ) = (m : ℂ) - k / ((z : ℂ) - m) := rfl

/-- **The half-turn is an isometry** of the hyperbolic plane. -/
theorem dist_halfTurnUHP (m : ℝ) {k : ℝ} (hk : 0 < k) (z w : ℍ) :
    dist (halfTurnUHP m hk z) (halfTurnUHP m hk w) = dist z w := by
  have ha := sub_ofReal_ne_zero z m
  have hb := sub_ofReal_ne_zero w m
  have hkey : Real.cosh (dist (halfTurnUHP m hk z) (halfTurnUHP m hk w)) =
      Real.cosh (dist z w) := by
    rw [cosh_dist, cosh_dist]
    congr 1
    have him : ∀ u : ℍ, (halfTurnUHP m hk u).im = k * u.im / ‖(u : ℂ) - m‖ ^ 2 := by
      intro u
      rw [← coe_im, coe_halfTurnUHP, im_halfTurn, normSq_eq_norm_sq, coe_im]
    have e : (halfTurnUHP m hk z : ℂ) - halfTurnUHP m hk w =
        (k : ℂ) * ((z : ℂ) - w) / (((z : ℂ) - m) * ((w : ℂ) - m)) := by
      rw [coe_halfTurnUHP, coe_halfTurnUHP]
      field_simp
      ring
    rw [him, him, Complex.dist_eq, Complex.dist_eq, e, norm_div, norm_mul, norm_mul, norm_real,
      Real.norm_of_nonneg hk.le]
    have hna : 0 < ‖(z : ℂ) - m‖ := norm_pos_iff.2 ha
    have hnb : 0 < ‖(w : ℂ) - m‖ := norm_pos_iff.2 hb
    have hz := z.im_pos
    have hw := w.im_pos
    field_simp
  have h1 := (Real.cosh_le_cosh.1 hkey.le)
  have h2 := (Real.cosh_le_cosh.1 hkey.ge)
  rw [abs_of_nonneg dist_nonneg, abs_of_nonneg dist_nonneg] at h1 h2
  exact le_antisymm h1 h2

/-- The derivative of `z ↦ m - k/(z - m)` is `k/(z - m)²`. -/
theorem hasDerivAt_halfTurn (m k : ℝ) {z : ℂ} (hz : z - m ≠ 0) :
    HasDerivAt (fun z : ℂ => (m : ℂ) - k / (z - m)) (k / (z - m) ^ 2) z := by
  have h := ((((hasDerivAt_id z).sub_const (m : ℂ)).inv hz).const_mul (k : ℂ)).const_sub (m : ℂ)
  convert h using 1
  · funext x
    simp [div_eq_mul_inv]
  · simp only [id]
    field_simp

/-- The fixed point `m + i√k` of the half-turn. -/
theorem halfTurn_fixed (m : ℝ) {k : ℝ} (hk : 0 < k) :
    (m : ℂ) - k / (((m : ℂ) + √k * Complex.I) - m) = (m : ℂ) + √k * Complex.I := by
  have hs : (√k : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.2 hk).ne'
  have hsq : (√k : ℂ) ^ 2 = k := by exact_mod_cast Real.sq_sqrt hk.le
  rw [add_sub_cancel_left]
  field_simp
  linear_combination (-(Complex.I ^ 2)) * hsq + (-(k : ℂ)) * I_sq

/-- **The half-turn is the rotation by `π` about its fixed point**: its derivative at
`m + i√k` is `-1`. -/
theorem hasDerivAt_halfTurn_fixed (m : ℝ) {k : ℝ} (hk : 0 < k) :
    HasDerivAt (fun z : ℂ => (m : ℂ) - k / (z - m)) (-1) ((m : ℂ) + √k * Complex.I) := by
  have hs : (√k : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.2 hk).ne'
  have hsq : (√k : ℂ) ^ 2 = k := by exact_mod_cast Real.sq_sqrt hk.le
  have hne : ((m : ℂ) + √k * Complex.I) - m ≠ 0 := by
    rw [add_sub_cancel_left]
    exact mul_ne_zero hs Complex.I_ne_zero
  convert hasDerivAt_halfTurn m k hne using 1
  rw [add_sub_cancel_left, mul_pow, hsq, I_sq]
  have hk' : (k : ℂ) ≠ 0 := by exact_mod_cast hk.ne'
  field_simp

end AlgebraicGeometry.K3.PicardRankOne
