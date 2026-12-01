/-
Copyright (c) 2026 Chris Dare. All rights reserved.
Released under the MIT license.
-/
import K3Twists.Analysis.Complex.UpperHalfPlane.ProjectiveModel
import K3Twists.Analysis.Matrix.SLTwoRate
import K3Twists.LinearAlgebra.Lattice.Mukai.ProjectiveModel

/-!
# The distance between two holes is the Mukai pairing

Let `X` be a K3 surface with `Pic X = ℤH`, `H² = 2d > 0`. A root `δ = (r, c, s)` of positive rank
has its puncture at `(c/r, s/(dr))` in the projective model, at height `1/(dr²)` above the
parabola (`height_toModel_of_isRoot`). As a point of the upper half-plane this is the *hole*
`z = c/r + i/(r√d)` of `δ` (`hole`). The hyperbolic distance between two holes is read off the
Mukai pairing:

  `cosh d(hole δ, hole δ') = -⟨δ, δ'⟩/2` (`cosh_dist_hole`).

For integral roots, distinct holes are therefore at distance at least `arcosh(3/2)`, since two
distinct roots of positive rank pair to at most `-3` (`MukaiVector.pairing_le_neg_three`):
`three_halves_le_cosh_dist_hole`, `arcosh_three_halves_le_dist_hole`. The rate of the product of
the two reflections, the larger root of `x² - (g² - 2)x + 1` for `g = -⟨δ, δ'⟩`, is `e^{2c}` with
`c` the distance (`sl2Rate_eq_exp_two_mul_dist_hole`).
-/

open Real UpperHalfPlane

namespace MukaiVector

section Real

variable {d : ℝ}

/-- The puncture of a vector of positive rank lies above the parabola when the vector has
negative square, in particular for a root. -/
lemma toModel_mem_of_isRoot (hd : 0 < d) {v : MukaiVector ℝ} (hv : IsRoot d v) (hr : v.r ≠ 0) :
    (toModel d v).1 ^ 2 < (toModel d v).2 := by
  have h := height_toModel_of_isRoot hd.ne' hv hr
  have hpos : 0 < 1 / (d * v.r ^ 2) := by positivity
  rw [height] at h
  linarith

open Classical in
/-- The hole of a root `δ` of nonzero rank: the point `c/r + i/(|r|√d)` of the upper half-plane
over its puncture `(c/r, s/(dr))`. Outside roots it is `i`, a junk value. -/
noncomputable def hole (d : ℝ) (v : MukaiVector ℝ) : ℍ :=
  if h : (toModel d v).1 ^ 2 < (toModel d v).2 then ofProjectiveModel (toModel d v) h else I

lemma projectiveModel_hole (hd : 0 < d) {v : MukaiVector ℝ} (hv : IsRoot d v) (hr : v.r ≠ 0) :
    projectiveModel (hole d v) = toModel d v := by
  rw [hole, dite_eq_left_of_eq_true (eq_true (toModel_mem_of_isRoot hd hv hr)),
    projectiveModel_ofProjectiveModel]

/-- `B(p, p) = 2 height(p)` for the form `B` of the projective model. -/
lemma modelForm_self (p : ℝ × ℝ) : modelForm p p = 2 * height p := by
  simp only [modelForm, height]; ring

/-- **The distance between two holes.** For roots `v`, `w` of positive rank,
`cosh d(hole v, hole w) = -⟨v, w⟩/2`. -/
theorem cosh_dist_hole (hd : 0 < d) {v w : MukaiVector ℝ} (hv : IsRoot d v) (hw : IsRoot d w)
    (hvr : 0 < v.r) (hwr : 0 < w.r) :
    cosh (dist (hole d v) (hole d w)) = -pairing d v w / 2 := by
  rw [cosh_dist_eq_modelForm, projectiveModel_hole hd hv hvr.ne',
    projectiveModel_hole hd hw hwr.ne',
    modelForm_self, modelForm_self, height_toModel_of_isRoot hd.ne' hv hvr.ne',
    height_toModel_of_isRoot hd.ne' hw hwr.ne']
  have hsq : 2 * (1 / (d * v.r ^ 2)) * (2 * (1 / (d * w.r ^ 2))) = (2 / (d * v.r * w.r)) ^ 2 := by
    field_simp
  rw [hsq, sqrt_sq (by positivity)]
  simp only [modelForm, toModel_fst, toModel_snd, pairing]
  field_simp
  ring

end Real

/-! ### Integral roots -/

variable {d : ℤ}

/-- `cosh d(hole δ, hole δ') = -⟨δ, δ'⟩/2` for integral roots of positive rank. -/
theorem cosh_dist_hole_toReal (hd : 0 < d) {δ δ' : MukaiVector ℤ} (hδ : IsRoot d δ)
    (hδ' : IsRoot d δ') (hr : 0 < δ.r) (hr' : 0 < δ'.r) :
    cosh (dist (hole d δ.toReal) (hole d δ'.toReal)) = -((pairing d δ δ' : ℤ) : ℝ) / 2 := by
  rw [cosh_dist_hole (by exact_mod_cast hd) (isRoot_toReal.mpr hδ) (isRoot_toReal.mpr hδ')
    (by simpa using hr) (by simpa using hr'), pairing_toReal]

/-- **Distinct holes are far apart:** `cosh d ≥ 3/2` for distinct integral roots of positive
rank. -/
theorem three_halves_le_cosh_dist_hole (hd : 0 < d) {δ δ' : MukaiVector ℤ} (hδ : IsRoot d δ)
    (hδ' : IsRoot d δ') (hr : 0 < δ.r) (hr' : 0 < δ'.r) (hne : δ ≠ δ') :
    3 / 2 ≤ cosh (dist (hole d δ.toReal) (hole d δ'.toReal)) := by
  rw [cosh_dist_hole_toReal hd hδ hδ' hr hr']
  have h : ((pairing d δ δ' : ℤ) : ℝ) ≤ -3 := by
    exact_mod_cast pairing_le_neg_three hd hδ hδ' hr hr' hne
  linarith

/-- Distinct holes of integral roots of positive rank are at distance at least `arcosh(3/2)`. -/
theorem arcosh_three_halves_le_dist_hole (hd : 0 < d) {δ δ' : MukaiVector ℤ} (hδ : IsRoot d δ)
    (hδ' : IsRoot d δ') (hr : 0 < δ.r) (hr' : 0 < δ'.r) (hne : δ ≠ δ') :
    arcosh (3 / 2) ≤ dist (hole d δ.toReal) (hole d δ'.toReal) := by
  have h := three_halves_le_cosh_dist_hole hd hδ hδ' hr hr' hne
  have h1 := one_le_cosh (dist (hole d δ.toReal) (hole d δ'.toReal))
  rw [← arcosh_cosh dist_nonneg]
  exact (arcosh_le_arcosh (by norm_num) (by linarith)).mpr h

/-- **The rate of `T_{δ'} T_δ` is `e^{2c}`.** For integral roots of positive rank with
`g = -⟨δ, δ'⟩`, the larger root of `x² - (g² - 2)x + 1` is `exp(2 d(hole δ, hole δ'))`: the
product of the two reflections translates along the geodesic through the two holes by twice their
distance. -/
theorem sl2Rate_eq_exp_two_mul_dist_hole (hd : 0 < d) {δ δ' : MukaiVector ℤ} (hδ : IsRoot d δ)
    (hδ' : IsRoot d δ') (hr : 0 < δ.r) (hr' : 0 < δ'.r) :
    Matrix.sl2Rate ((-((pairing d δ δ' : ℤ) : ℝ)) ^ 2 - 2) =
      exp (2 * dist (hole d δ.toReal) (hole d δ'.toReal)) := by
  set D := dist (hole d δ.toReal) (hole d δ'.toReal)
  have hc := cosh_dist_hole_toReal hd hδ hδ' hr hr'
  have hg : -((pairing d δ δ' : ℤ) : ℝ) = 2 * cosh D := by rw [hc]; ring
  refine Matrix.sl2Rate_eq_of_add_inv (one_le_exp (by positivity)) ?_
  rw [hg, ← exp_neg, cosh_eq]
  have e1 : exp (2 * D) = exp D ^ 2 := by rw [← exp_nat_mul]; norm_num
  have e2 : exp (-(2 * D)) = exp (-D) ^ 2 := by rw [← exp_nat_mul]; congr 1; push_cast; ring
  have hE : exp D * exp (-D) = 1 := by rw [← exp_add]; simp
  rw [e1, e2]
  linear_combination (-2 : ℝ) * hE

/-- The same rate in terms of `g` alone: `sl2Rate(g² - 2) = exp(2 arcosh(g/2))`. -/
theorem sl2Rate_eq_exp_two_mul_arcosh (hd : 0 < d) {δ δ' : MukaiVector ℤ} (hδ : IsRoot d δ)
    (hδ' : IsRoot d δ') (hr : 0 < δ.r) (hr' : 0 < δ'.r) :
    Matrix.sl2Rate ((-((pairing d δ δ' : ℤ) : ℝ)) ^ 2 - 2) =
      exp (2 * arcosh (-((pairing d δ δ' : ℤ) : ℝ) / 2)) := by
  rw [sl2Rate_eq_exp_two_mul_dist_hole hd hδ hδ' hr hr', ← cosh_dist_hole_toReal hd hδ hδ' hr hr',
    arcosh_cosh dist_nonneg]

end MukaiVector
