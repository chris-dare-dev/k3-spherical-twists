/-
Copyright (c) 2026 Chris Dare. All rights reserved.
Released under the MIT license.
-/
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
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
* `dist_add_dist_sightPath`, `hasDerivAt_sightPath_sightDirection`: the chart segment towards a
  finite target is a hyperbolic geodesic whose initial derivative is a positive multiple of
  `sightDirection`, also when the target is on the real boundary;
* `sightDirection_of_re_eq`: straight up, `θ_z(w) = i` for `w` above `z` on its vertical line,
  which is also the direction towards the cusp `∞` (`exists_verticalGeodesic_tangent`).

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

/-! ### A parametrization and its initial tangent -/

/-- The square of the imaginary part along the straight segment in the projective model.
The last term is the difference between the chord of a parabola and the parabola itself. -/
private def sightHeightSq (z : ℍ) (w : ℂ) (t : ℝ) : ℝ :=
  (1 - t) * z.im ^ 2 + t * w.im ^ 2 + t * (1 - t) * (w.re - z.re) ^ 2

/-- The geodesic from `z` towards a finite target `w`, parametrized affinely in the projective
model. At a real boundary target only parameters strictly below one lie in the half-plane. -/
def sightPath (z : ℍ) (w : ℂ) (t : ℝ) : ℂ :=
  (↑(z.re + t * (w.re - z.re)) : ℂ) + ↑(Real.sqrt (sightHeightSq z w t)) * Complex.I

@[simp] theorem sightPath_zero (z : ℍ) (w : ℂ) : sightPath z w 0 = z := by
  apply Complex.ext <;> simp [sightPath, sightHeightSq, Real.sqrt_sq z.im_pos.le]

@[simp] theorem sightPath_one (z : ℍ) {w : ℂ} (hw : 0 ≤ w.im) : sightPath z w 1 = w := by
  apply Complex.ext <;> simp [sightPath, sightHeightSq, Real.sqrt_sq hw]

/-- The path is continuous up to the target, including a finite cusp. -/
theorem continuous_sightPath (z : ℍ) (w : ℂ) : Continuous (sightPath z w) := by
  unfold sightPath sightHeightSq
  fun_prop

private theorem sightHeightSq_nonneg (z : ℍ) (w : ℂ) {t : ℝ} (ht : t ∈ Set.Icc 0 1) :
    0 ≤ sightHeightSq z w t := by
  obtain ⟨ht₀, ht₁⟩ := ht
  have h₁ := sub_nonneg.2 ht₁
  unfold sightHeightSq
  positivity

/-- Before its endpoint, the chart segment lies in the open upper half-plane. -/
theorem sightPath_im_pos (z : ℍ) (w : ℂ) {t : ℝ} (ht : t ∈ Set.Ico 0 1) :
    0 < (sightPath z w t).im := by
  obtain ⟨ht₀, ht₁⟩ := ht
  have h₁ := sub_pos.2 ht₁
  have hz := z.im_pos
  simp [sightPath]
  unfold sightHeightSq
  positivity

/-- A vertical geodesic descending to a target remains strictly above it before the endpoint. -/
theorem lt_sightPath_im_of_vertical {z w : ℍ} (hre : w.re = z.re) (him : w.im < z.im)
    {t : ℝ} (ht : t ∈ Set.Ico 0 1) : w.im < (sightPath z w t).im := by
  have hprod := mul_pos (sub_pos.mpr ht.2)
    (sub_pos.mpr (sq_lt_sq' (by linarith [w.im_pos, z.im_pos]) him))
  simp [sightPath]
  apply Real.lt_sqrt_of_sq_lt
  simp [sightHeightSq, hre]
  linarith

private theorem projectiveModel_sightPath {z u : ℍ} {w : ℂ} {t : ℝ}
    (ht : t ∈ Set.Icc 0 1) (hu : (u : ℂ) = sightPath z w t) :
    projectiveModel u = (1 - t) • projectiveModel z + t • (w.re, w.re ^ 2 + w.im ^ 2) := by
  have hre := congrArg Complex.re hu
  have him := congrArg Complex.im hu
  simp [sightPath] at hre him
  ext
  · simp [projectiveModel, hre]
    ring
  · simp [projectiveModel, hre, him, Real.sq_sqrt (sightHeightSq_nonneg z w ht)]
    unfold sightHeightSq
    ring

/-- The open-ended sight path to an interior point parametrizes the full metric segment
with its target removed. -/
theorem mem_image_sightPath_iff {z w u : ℍ} (hzw : z ≠ w) :
    (u : ℂ) ∈ sightPath z w '' Set.Ico 0 1 ↔
      u ≠ w ∧ dist z u + dist u w = dist z w := by
  constructor
  · rintro ⟨t, ht, he⟩
    have hm : projectiveModel u = AffineMap.lineMap (projectiveModel z) (projectiveModel w) t := by
      rw [AffineMap.lineMap_apply_module]
      exact projectiveModel_sightPath ⟨ht.1, ht.2.le⟩ he.symm
    refine ⟨fun hu => ?_, dist_add_dist_eq_iff.mpr ?_⟩
    · rw [hu] at hm
      exact (AffineMap.lineMap_eq_right_iff.mp hm.symm).elim
        (fun h => hzw (projectiveModel_injective h)) ht.2.ne
    · refine ⟨1 - t, t, sub_nonneg.mpr ht.2.le, ht.1, by ring, ?_⟩
      simpa only [AffineMap.lineMap_apply_module] using hm.symm
  · rintro ⟨hne, hd⟩
    obtain ⟨a, b, ha, hb, hab, hmem⟩ := dist_add_dist_eq_iff.mp hd
    have hb' : b < 1 := by
      refine lt_of_le_of_ne (by linarith) ?_
      rintro rfl
      rw [show a = 0 by linarith, zero_smul, one_smul, zero_add] at hmem
      exact hne (projectiveModel_injective hmem.symm)
    let v : ℍ := ⟨sightPath z w b, sightPath_im_pos z w ⟨hb, hb'⟩⟩
    have hv : projectiveModel v = projectiveModel u := by
      rw [projectiveModel_sightPath (u := v) (w := w) ⟨hb, hb'.le⟩ rfl, ← hmem,
        show 1 - b = a by linarith]
      rfl
    exact ⟨b, ⟨hb, hb'⟩, congrArg UpperHalfPlane.coe (projectiveModel_injective hv)⟩

/-- Any two successive points on the path are in metric order from the base point, including
paths aimed at a boundary cusp. For an interior target one can take `t = 1` and `v = w`. -/
theorem dist_add_dist_sightPath {z u v : ℍ} {w : ℂ} {s t : ℝ}
    (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ 1)
    (hu : (u : ℂ) = sightPath z w s) (hv : (v : ℂ) = sightPath z w t) :
    dist z u + dist u v = dist z v := by
  have ht₀ := hs.trans hst
  rcases ht₀.eq_or_lt with heq | htpos
  · have hs₀ : s = 0 := by linarith
    have hu₀ : u = z := by simpa [hs₀] using hu
    simp [hu₀]
  apply dist_add_dist_eq_iff.2
  refine ⟨1 - s / t, s / t, sub_nonneg.2 ((div_le_one htpos).2 hst),
    div_nonneg hs ht₀, by ring, ?_⟩
  rw [projectiveModel_sightPath ⟨ht₀, ht⟩ hv, projectiveModel_sightPath ⟨hs, hst.trans ht⟩ hu]
  ext <;> simp <;> field_simp <;> ring

/-- The initial derivative of the chart segment as a complex vector. -/
theorem hasDerivAt_sightPath (z : ℍ) (w : ℂ) :
    HasDerivAt (sightPath z w)
      (Complex.I * (((z : ℂ) - w) * ((z : ℂ) - conj w)) / ↑(2 * z.im)) 0 := by
  let a := w.re - z.re
  have hd := hasDerivAt_id (𝕜 := ℝ) 0
  have hx : HasDerivAt (fun t : ℝ => z.re + t * a) a 0 := by
    simpa using (hd.mul_const a).const_add z.re
  have hh : HasDerivAt (sightHeightSq z w) (-z.im ^ 2 + w.im ^ 2 + a ^ 2) 0 := by
    unfold sightHeightSq
    simpa [a] using!
      (((hd.const_sub 1).mul_const (z.im ^ 2)).add (hd.mul_const (w.im ^ 2))).add
        ((hd.mul (hd.const_sub 1)).mul_const (a ^ 2))
  have hy := hh.sqrt (by simp [sightHeightSq, z.im_ne_zero])
  have h : HasDerivAt (sightPath z w) _ 0 := hx.ofReal_comp.add (hy.ofReal_comp.mul_const Complex.I)
  convert h using 1
  unfold a
  simp only [sightHeightSq, sub_zero, one_mul, zero_mul, add_zero, Real.sqrt_sq z.im_pos.le]
  push_cast
  have him : (z.im : ℂ) ≠ 0 := by exact_mod_cast z.im_ne_zero
  field_simp
  apply Complex.ext <;> simp [sq] <;> ring

/-- For every distinct target in the closed half-plane, the initial velocity is a positive
multiple of its unit sight direction. -/
theorem hasDerivAt_sightPath_sightDirection (z : ℍ) {w : ℂ} (hw : 0 ≤ w.im) (hne : w ≠ z) :
    ∃ speed : ℝ, 0 < speed ∧ HasDerivAt (sightPath z w) (↑speed * sightDirection z w) 0 := by
  let A := ((z : ℂ) - w) * ((z : ℂ) - conj w)
  have hA : A ≠ 0 := by
    apply mul_ne_zero (sub_ne_zero.2 hne.symm)
    intro heq
    have h := congrArg Complex.im (sub_eq_zero.1 heq)
    simp only [coe_im, conj_im] at h
    linarith [z.im_pos]
  refine ⟨‖A‖ / (2 * z.im), div_pos (norm_pos_iff.2 hA) (by linarith [z.im_pos]), ?_⟩
  have heq : -A = (‖A‖ : ℂ) * (Complex.I * sightDirection z w) := neg_sub_mul_sub_conj_eq z hw
  convert hasDerivAt_sightPath z w using 1
  change ↑(‖A‖ / (2 * z.im)) * sightDirection z w = Complex.I * A / ↑(2 * z.im)
  rw [ofReal_div, div_mul_eq_mul_div]
  congr 1
  linear_combination Complex.I * heq + (‖A‖ : ℂ) * sightDirection z w * I_sq

/-- At the infinite cusp the unit sight direction is `i`: the isometric vertical geodesic
through `z` tends to unbounded height and has velocity `Im(z) i` there. -/
theorem exists_verticalGeodesic_tangent (z : ℍ) :
    ∃ γ : ℝ → ℍ, Isometry γ ∧ γ (Real.log z.im) = z ∧
      Filter.Tendsto (fun t => (γ t).im) Filter.atTop Filter.atTop ∧
      HasDerivAt (fun t => (γ t : ℂ)) (↑z.im * Complex.I) (Real.log z.im) := by
  refine ⟨fun t => ⟨⟨z.re, Real.exp t⟩, Real.exp_pos t⟩, isometry_vertical_line z.re,
    ext_re_im rfl (Real.exp_log z.im_pos), Real.tendsto_exp_atTop, ?_⟩
  simpa only [coe_mk, mk_eq_add_mul_I, Real.exp_log z.im_pos] using
    (((Real.hasDerivAt_exp (Real.log z.im)).ofReal_comp.mul_const Complex.I).const_add (z.re : ℂ))

end UpperHalfPlane
