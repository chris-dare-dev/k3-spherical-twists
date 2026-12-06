/-
Copyright (c) 2026 Chris Dare. All rights reserved.
Released under the MIT license.
-/
import K3Twists.AlgebraicGeometry.LocalProjectivePlane.Lattice
import Mathlib.Analysis.Convex.Extreme
import Mathlib.Order.Filter.AtTopBot.Archimedean

/-!
# Fibres of the central charge on the local projective plane: the lattice side

Two consequences of a lower bound for a norm on `Λ_ℝ = ℝ³` by a linear form, which on the local
projective plane is the rank gap at a geometric stability condition `σ_{a,b}`:
`-Re Z_{a,b} + ε r ≤ ν` for some `ε > 0`.

* `point_mem_extremePoints`: the class `e = (0, 0, 1)` of a point is an extreme point of the face
  `{ν ≤ 1, Z_{a,b} = -1}` of the unit ball of `ν`, as soon as `ν(e) = 1`.
* `eventually_norm_lt`: over one central charge `Z_{a,b}`, a norm bounded below by the rank-gap
  form of `Z_{a - 3b, b}` at the classes `(3, 1, c)` is eventually larger, at `(0, 1, c)`, than a
  norm equal to `|Z_{a,b}(0, 1, c)|` there.
* `twistedPoint_mass`: the count `(2n - 1) b + (1 + b) = 1 + 2nb` of the masses of the twisted
  skyscraper sheaves.

## Tags

local projective plane, stable norm, extreme point
-/

noncomputable section

open Filter Topology

namespace LocalProjectivePlane

/-- The real points `(r, d, c)` of the lattice. -/
abbrev RealClass := ℝ × ℝ × ℝ

/-- The central charge `Z_{a,b}(r, d, c) = -c + a d + b r` on `Λ_ℝ`. -/
def chargeR (a b : ℂ) (v : RealClass) : ℂ := -(v.2.2 : ℂ) + a * v.2.1 + b * v.1

/-- The class `e = (0, 0, 1)` of a point. -/
def pointR : RealClass := (0, 0, 1)

/-- **The point class is extreme on its face.** Let `ν : Λ_ℝ → ℝ` satisfy
`-Re Z_{a,b} + ε r ≤ ν` for some `ε > 0`, with `Im a ≠ 0` and `ν(e) = 1`. Then `e` is an extreme
point of the face `F = {v : ν(v) ≤ 1, Z_{a,b}(v) = -1}` of the unit ball of `ν`. On `F` the form
gives `1 + ε r ≤ 1`, so `r ≤ 0`; a convex combination equal to `e` has rank zero in both points,
then degree zero since their charges are real, then `c = 1`. -/
theorem point_mem_extremePoints {a b : ℂ} (ha : a.im ≠ 0) {ε : ℝ} (hε : 0 < ε)
    (ν : RealClass → ℝ) (hν : ∀ v, -(chargeR a b v).re + ε * v.1 ≤ ν v) (he : ν pointR = 1) :
    pointR ∈ Set.extremePoints ℝ {v | ν v ≤ 1 ∧ chargeR a b v = -1} := by
  have hrk : ∀ v : RealClass, ν v ≤ 1 → chargeR a b v = -1 → v.1 ≤ 0 := by
    intro v h1 h2
    have := hν v
    rw [h2] at this
    simp at this
    nlinarith
  have hpt : ∀ v : RealClass, chargeR a b v = -1 → v.1 = 0 → v = pointR := by
    intro v h2 hr
    obtain ⟨r, d, c⟩ := v
    simp only at hr
    subst hr
    have him := congrArg Complex.im h2
    have hre := congrArg Complex.re h2
    simp [chargeR] at him hre
    have hd : d = 0 := by
      rcases him with h | h
      · exact absurd h ha
      · exact h
    subst hd
    simp at hre
    simp [pointR]; linarith
  rw [mem_extremePoints]
  refine ⟨⟨he.le, by simp [chargeR, pointR]⟩, ?_⟩
  rintro x ⟨hx1, hx2⟩ y ⟨hy1, hy2⟩ ⟨s, t, hs, ht, hst, hxy⟩
  have rx := hrk x hx1 hx2
  have ry := hrk y hy1 hy2
  have h0 : s * x.1 + t * y.1 = 0 := by
    have := congrArg Prod.fst hxy
    simpa [pointR] using this
  have hx0 : x.1 = 0 := by nlinarith [mul_nonpos_of_nonneg_of_nonpos hs.le rx,
    mul_nonpos_of_nonneg_of_nonpos ht.le ry]
  have hy0 : y.1 = 0 := by nlinarith [mul_nonpos_of_nonneg_of_nonpos hs.le rx,
    mul_nonpos_of_nonneg_of_nonpos ht.le ry]
  exact ⟨hpt x hx2 hx0, hpt y hy2 hy0⟩

/-- The rank-gap form `-Re Z_{a - 3b, b} + ε r` at the class `(3, 1, c)` is `c - Re a + 3ε`. -/
lemma rankGap_form_value (a b : ℂ) (ε c : ℝ) :
    -(chargeR (a - 3 * b) b (3, 1, c)).re + ε * 3 = c - a.re + 3 * ε := by
  simp [chargeR]; ring

/-- `Z_{a,b}(0, 1, c) = a - c`. -/
lemma chargeR_degree_one (a b : ℂ) (c : ℝ) : chargeR a b (0, 1, c) = a - c := by
  simp [chargeR]; ring

/-- **Two norms over one charge.** Let `ν_η` and `ν_τ` be functions of `c`, with `ν_η(c)` at least
the rank-gap form `-Re Z_{a-3b,b} + ε r` of the class `(3, 1, c)` (the class carried to `(0, 1, c)`
by the twist) and `ν_τ(c) = |Z_{a,b}(0, 1, c)|`. Then `ν_η(c) > ν_τ(c)` for all large `c`. -/
theorem eventually_norm_lt (a b : ℂ) {ε : ℝ} (hε : 0 < ε) (νη ντ : ℝ → ℝ)
    (hη : ∀ c, -(chargeR (a - 3 * b) b (3, 1, c)).re + ε * 3 ≤ νη c)
    (hτ : ∀ c, ντ c = ‖chargeR a b (0, 1, c)‖) :
    ∀ᶠ c : ℝ in atTop, ντ c < νη c := by
  filter_upwards [eventually_abs_sub_lt a (by positivity : 0 < 3 * ε)] with c hc
  rw [hτ, chargeR_degree_one]
  have := hη c
  rw [rankGap_form_value] at this
  linarith

/-- The same along the half-integers `c = n + 1/2`, `n → ∞`, which are the third co-ordinates of
the classes `(0, 1, c)` of the lattice. -/
theorem eventually_norm_lt_halfInt (a b : ℂ) {ε : ℝ} (hε : 0 < ε) (νη ντ : ℝ → ℝ)
    (hη : ∀ c, -(chargeR (a - 3 * b) b (3, 1, c)).re + ε * 3 ≤ νη c)
    (hτ : ∀ c, ντ c = ‖chargeR a b (0, 1, c)‖) :
    ∀ᶠ n : ℤ in atTop, ντ (n + 1 / 2) < νη (n + 1 / 2) := by
  have ht : Tendsto (fun n : ℤ => (n : ℝ) + 1 / 2) atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_intCast_atTop_atTop
  exact ht.eventually (eventually_norm_lt a b hε νη ντ hη hτ)

/-- The masses of the twisted skyscraper sheaves: for `n ≥ 1`, the `2n - 1` cohomology objects
`G_0[1]`, of charge `-b`, and the extension of `k(z)` by `G_0[1]`, of charge `-1 - b`, have total
mass `1 + 2nb` when `b ≥ 0` (for `n = 0` the formula reads `-b + (1 + b) = 1`). -/
lemma twistedPoint_mass (n : ℕ) {b : ℝ} (hb : 0 ≤ b) :
    (2 * n - 1 : ℝ) * ‖(-b : ℂ)‖ + ‖(-1 - b : ℂ)‖ = 1 + 2 * n * b := by
  have h1 : ‖(-b : ℂ)‖ = b := by rw [norm_neg, Complex.norm_real, Real.norm_of_nonneg hb]
  have h2 : ‖(-1 - b : ℂ)‖ = 1 + b := by
    rw [show (-1 - b : ℂ) = ((-(1 + b) : ℝ) : ℂ) by push_cast; ring, Complex.norm_real,
      Real.norm_eq_abs, abs_neg, abs_of_nonneg (by linarith)]
  rw [h1, h2]; ring

end LocalProjectivePlane
