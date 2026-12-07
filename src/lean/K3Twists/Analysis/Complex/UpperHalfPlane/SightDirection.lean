/-
Copyright (c) 2026 Chris Dare. All rights reserved.
Released under the MIT license.
-/
import K3Twists.Analysis.Complex.UpperHalfPlane.ProjectiveModel

/-!
# The direction of a geodesic of the upper half-plane

Mathlib has the hyperbolic metric of the upper half-plane `ℍ` but no geodesics. This file defines
the unit tangent at `z` of the geodesic from `z` towards a point `w` of the half-plane or of its
real boundary, through the Cayley map `ζ ↦ (ζ - z)/(ζ - z̄)`, the Möbius map from `ℍ` onto the
unit disc which sends `z` to `0`. It carries the geodesics through `z` to the diameters of the
disc, and its derivative at `z` is `1/(2i Im z)`, so the geodesic from `z` towards `w` leaves `z`
in the direction

  `θ_z(w) = i · c / |c|`,  `c = (w - z)/(w - z̄)`.

* `cayley`, `sightDirection`: the Cayley coordinate and the direction;
* `norm_sightDirection`: `θ_z(w)` is a unit complex number for `w ≠ z`;
* `neg_sub_mul_sub_conj_eq`: `-(z - w)(z - w̄) = |(z - w)(z - w̄)| · i θ_z(w)`; this is the shape
  of the central charge of a class at the point `z` (a root with its hole at `w`, an isotropic
  class with its cusp at a real `w`), so the argument of such a charge is `θ_z(w) + π/2`;
* `sightDirection_eq_of_dist_add_dist_eq`: the direction depends only on the geodesic: a point
  `u ≠ z` on the geodesic segment from `z` to `w` has `θ_z(u) = θ_z(w)`;
* `sightDirection_of_re_eq`: straight up, `θ_z(w) = i` for `w` above `z` on its vertical line,
  which is also the direction towards the cusp `∞`.

The proof of the constancy along a geodesic uses the projective model of
`K3Twists.Analysis.Complex.UpperHalfPlane.ProjectiveModel`: on its straight segments
`(z - u)(z - ū)` is a positive multiple of `(z - w)(z - w̄)`.
-/

noncomputable section

open Complex
open scoped ComplexConjugate

namespace UpperHalfPlane

/-- The Cayley coordinate `(w - z)/(w - z̄)` of `w` seen from `z`: `w ↦ cayley z w` maps the
half-plane onto the unit disc and sends `z` to `0`. -/
def cayley (z : ℍ) (w : ℂ) : ℂ := (w - z) / (w - conj (z : ℂ))

/-- The direction at `z` of the geodesic from `z` towards a point `w` of the half-plane or of its
real boundary: `θ_z(w) = i · c/|c|` with `c = cayley z w`. It is `0`, a junk value, at `w = z`. -/
def sightDirection (z : ℍ) (w : ℂ) : ℂ := Complex.I * (cayley z w / (‖cayley z w‖ : ℂ))

lemma sub_conj_ne_zero (z : ℍ) {w : ℂ} (hw : 0 ≤ w.im) : w - conj (z : ℂ) ≠ 0 := by
  intro h
  have h' := congrArg Complex.im h
  simp only [sub_im, conj_im, coe_im, zero_im, sub_neg_eq_add] at h'
  linarith [z.im_pos]

lemma cayley_ne_zero (z : ℍ) {w : ℂ} (hw : 0 ≤ w.im) (hwz : w ≠ z) : cayley z w ≠ 0 :=
  div_ne_zero (sub_ne_zero.2 hwz) (sub_conj_ne_zero z hw)

/-- `θ_z(w)` is a unit complex number. -/
theorem norm_sightDirection (z : ℍ) {w : ℂ} (hw : 0 ≤ w.im) (hwz : w ≠ z) :
    ‖sightDirection z w‖ = 1 := by
  have h := cayley_ne_zero z hw hwz
  rw [sightDirection, norm_mul, norm_I, one_mul, norm_div, norm_real, norm_norm,
    div_self (norm_ne_zero_iff.2 h)]

/-- `(z - w)(z - w̄) = |w - z̄|² · cayley z w`. -/
lemma sub_mul_sub_conj_eq (z : ℍ) {w : ℂ} (hw : w - conj (z : ℂ) ≠ 0) :
    ((z : ℂ) - w) * ((z : ℂ) - conj w) = ((‖w - conj (z : ℂ)‖ ^ 2 : ℝ) : ℂ) * cayley z w := by
  rw [cayley, ofReal_pow, ← mul_conj', mul_comm (w - conj (z : ℂ)), mul_assoc,
    mul_div_cancel₀ _ hw, map_sub, conj_conj]
  ring

/-- A positive real multiple has the same unit direction. -/
lemma div_norm_eq_of_eq_ofReal_mul {X Y : ℂ} {c : ℝ} (hc : 0 < c) (h : X = c * Y) :
    X / (‖X‖ : ℂ) = Y / (‖Y‖ : ℂ) := by
  rcases eq_or_ne Y 0 with rfl | hY
  · simp [h]
  have hY' : (‖Y‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.2 hY
  have hc' : (c : ℂ) ≠ 0 := by exact_mod_cast hc.ne'
  rw [h, norm_mul, norm_real, Real.norm_of_nonneg hc.le]
  push_cast
  field_simp

/-- `X = |X| · X/|X|`. -/
lemma eq_norm_mul_div_norm (X : ℂ) : X = (‖X‖ : ℂ) * (X / (‖X‖ : ℂ)) := by
  rcases eq_or_ne X 0 with rfl | hX
  · simp
  have : (‖X‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.2 hX
  field_simp

/-- **The charge-shaped product points along the geodesic.** For `w ≠ z` in the closed upper
half-plane, `-(z - w)(z - w̄) = |(z - w)(z - w̄)| · i θ_z(w)`. -/
theorem neg_sub_mul_sub_conj_eq (z : ℍ) {w : ℂ} (hw : 0 ≤ w.im) :
    -(((z : ℂ) - w) * ((z : ℂ) - conj w)) =
      (‖((z : ℂ) - w) * ((z : ℂ) - conj w)‖ : ℂ) * (Complex.I * sightDirection z w) := by
  have hu := sub_conj_ne_zero z hw
  have hpos : 0 < ‖w - conj (z : ℂ)‖ ^ 2 := by
    have := norm_pos_iff.2 hu
    positivity
  have h := div_norm_eq_of_eq_ofReal_mul hpos (sub_mul_sub_conj_eq z hu)
  rw [sightDirection, ← h]
  set X := ((z : ℂ) - w) * ((z : ℂ) - conj w)
  conv_lhs => rw [eq_norm_mul_div_norm X]
  linear_combination (-((‖X‖ : ℂ) * (X / (‖X‖ : ℂ)))) * I_sq

/-- `(z - v)(z - v̄) = z² - 2 Re(v) z + |v|²`. -/
lemma sub_mul_sub_conj_expand (z v : ℂ) :
    (z - v) * (z - conj v) = z ^ 2 - 2 * (v.re : ℂ) * z + ((v.re ^ 2 + v.im ^ 2 : ℝ) : ℂ) := by
  apply Complex.ext <;> simp [sq] <;> ring

/-- On a straight segment of the projective model, `(z - u)(z - ū)` is proportional to
`(z - w)(z - w̄)`: if the image of `u` is `a p_z + b p_w` with `a + b = 1`, the factor is `b`. -/
lemma sub_mul_sub_conj_of_projectiveModel_eq (z u w : ℍ) {a b : ℝ} (hab : a + b = 1)
    (h : projectiveModel u = a • projectiveModel z + b • projectiveModel w) :
    ((z : ℂ) - u) * ((z : ℂ) - conj (u : ℂ)) =
      (b : ℂ) * (((z : ℂ) - w) * ((z : ℂ) - conj (w : ℂ))) := by
  have h1 := congrArg Prod.fst h
  have h2 := congrArg Prod.snd h
  simp only [projectiveModel, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul] at h1 h2
  have hz := sub_mul_sub_conj_expand (z : ℂ) (z : ℂ)
  rw [sub_self, zero_mul] at hz
  rw [sub_mul_sub_conj_expand, sub_mul_sub_conj_expand]
  simp only [coe_re, coe_im] at hz ⊢
  rw [h2, h1]
  obtain rfl : a = 1 - b := by linarith
  push_cast at hz ⊢
  linear_combination ((b : ℂ) - 1) * hz

/-- **The direction depends only on the geodesic.** If `u ≠ z` lies on the geodesic segment from
`z` to `w`, that is `d(z, u) + d(u, w) = d(z, w)`, then `θ_z(u) = θ_z(w)`. -/
theorem sightDirection_eq_of_dist_add_dist_eq {z u w : ℍ} (h : dist z u + dist u w = dist z w)
    (hu : u ≠ z) : sightDirection z u = sightDirection z w := by
  obtain ⟨a, b, -, hb, hab, he⟩ := dist_add_dist_eq_iff.1 h
  have key := sub_mul_sub_conj_of_projectiveModel_eq z u w hab he.symm
  have hb0 : 0 < b := by
    rcases hb.lt_or_eq with hb | rfl
    · exact hb
    exfalso
    apply hu
    apply projectiveModel_injective
    rw [← he, show a = 1 by linarith]
    simp
  have hu' := sub_conj_ne_zero z (by rw [coe_im]; exact u.im_pos.le)
  have hw' := sub_conj_ne_zero z (by rw [coe_im]; exact w.im_pos.le)
  rw [sub_mul_sub_conj_eq z hu', sub_mul_sub_conj_eq z hw'] at key
  have hnu : 0 < ‖(u : ℂ) - conj (z : ℂ)‖ ^ 2 := by
    have := norm_pos_iff.2 hu'
    positivity
  have hnw : 0 < ‖(w : ℂ) - conj (z : ℂ)‖ ^ 2 := by
    have := norm_pos_iff.2 hw'
    positivity
  have hc : cayley z u =
      ((b * ‖(w : ℂ) - conj (z : ℂ)‖ ^ 2 / ‖(u : ℂ) - conj (z : ℂ)‖ ^ 2 : ℝ) : ℂ) *
        cayley z w := by
    have hnu' : ((‖(u : ℂ) - conj (z : ℂ)‖ ^ 2 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hnu.ne'
    push_cast at hnu' key ⊢
    have hn0 : (‖(u : ℂ) - conj (z : ℂ)‖ : ℂ) ≠ 0 := by
      exact_mod_cast (norm_pos_iff.2 hu').ne'
    apply mul_left_cancel₀ hnu'
    rw [key]
    field_simp
  rw [sightDirection, sightDirection, div_norm_eq_of_eq_ofReal_mul (by positivity) hc]

/-- **Straight up.** For `w` above `z` on its vertical line, `θ_z(w) = i`; this is also the
direction at `z` of the geodesic towards the cusp `∞`. -/
theorem sightDirection_of_re_eq (z : ℍ) {w : ℂ} (hre : w.re = z.re) (him : z.im < w.im) :
    sightDirection z w = Complex.I := by
  have hpos : 0 < (w.im - z.im) / (w.im + z.im) := by
    have := z.im_pos
    apply div_pos <;> linarith
  have hc : cayley z w = (((w.im - z.im) / (w.im + z.im) : ℝ) : ℂ) * 1 := by
    have h1 : w - (z : ℂ) = ((w.im - z.im : ℝ) : ℂ) * Complex.I := by
      apply Complex.ext <;> simp [hre]
    have h2 : w - conj (z : ℂ) = ((w.im + z.im : ℝ) : ℂ) * Complex.I := by
      apply Complex.ext <;> simp [hre]
    have hsum : ((w.im + z.im : ℝ) : ℂ) ≠ 0 := by
      have := z.im_pos
      exact_mod_cast (by linarith : w.im + z.im ≠ 0)
    rw [cayley, h1, h2, mul_div_mul_right _ _ I_ne_zero]
    push_cast
    ring
  rw [sightDirection, div_norm_eq_of_eq_ofReal_mul hpos hc]
  simp

end UpperHalfPlane
