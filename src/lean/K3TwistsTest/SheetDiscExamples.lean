/-
Copyright (c) 2026 Chris Dare. All rights reserved.
Released under the MIT license.
-/
import K3Twists.AlgebraicGeometry.Surface.K3.PicardRankOne.BundleTile
import K3Twists.AlgebraicGeometry.Surface.K3.PicardRankOne.CentralCharge

/-!
# A wall across two geometric sheets of the double plane

On a double plane (`d = 1`) the spherical bundle `E` of class `(10, -7, 5)` has a wall through
the hole `m = (-1 + i)/2` of the bundle `M` of class `(2, -1, 1)`. The numbers behind it, each a
certified computation:

* `-v(E)` is the reflection of `v(C) = (2, 1, 1)` in `v(M)`;
* the holes are `e = (-7 + i)/10` and `m`, both on the semicircle `|z|² = 1/2`, which meets the
  imaginary axis at `i/√2`;
* the roots `(r, c, s)` with `1 ≤ r ≤ 10` and `-7/10 < c/r < 0` are `(2, -1, 1)`, `(5, -3, 2)`,
  `(5, -2, 1)` and `(10, -3, 1)`, and the holes of the last three lie strictly inside the
  semicircle;
* for `z = u + ia` the geodesic from `e` to `z` has real centre
  `b = (|z|² - 1/2)/(2(u + 7/10))`, and over `u = -1/2` its squared height is `1/4 + 2b/5`;
* a modular matrix with rows `(a, b), (c, e)` sends `i` to the hole of the root
  `(c² + e², ac + be, a² + b²)`.

That `E` is stable on the side `|z|² > 1/2` in both sheets is the visibility theorem applied to
these numbers, and is not asserted here; nor are the uniformizing co-ordinates of the sheets.

Built by `lake test`.
-/

open Complex

namespace AlgebraicGeometry.K3.PicardRankOne.SheetDiscExamples

/-- `-v(E) = ρ_{v(M)}(v(C))`: the reflection of `(2, 1, 1)` in `(2, -1, 1)` is `-(10, -7, 5)`. -/
theorem reflect_M_C : BundleTile.reflectTriple 1 (2, -1, 1) (2, 1, 1) = (-10, 7, -5) := by
  decide

/-- `(10, -7, 5)` is a root: `2c² - 2rs = -2`. -/
theorem E_root : 2 * (-7 : ℤ) ^ 2 - 2 * 10 * 5 = -2 := by norm_num

/-- `e = (-7 + i)/10` is the hole of `E`. -/
theorem charge_E_hole : charge 1 ((-7 + I) / 10) ⟨10, -7, 5⟩ = 0 := by
  simp only [charge]; linear_combination (-1 / 10 : ℂ) * I_sq

/-- `m = (-1 + i)/2` is the hole of `M`. -/
theorem charge_M_hole : charge 1 ((-1 + I) / 2) ⟨2, -1, 1⟩ = 0 := by
  simp only [charge]; linear_combination (-1 / 2 : ℂ) * I_sq

/-- Both holes lie on `|z|² = 1/2`. -/
theorem normSq_holes : normSq ((-7 + I) / 10) = 1 / 2 ∧ normSq ((-1 + I) / 2) = 1 / 2 := by
  constructor <;> (rw [normSq_apply]; simp; norm_num)

/-- The semicircle `|z|² = 1/2` meets the imaginary axis at `i/√2`. -/
theorem normSq_zStar : normSq (I / Real.sqrt 2) = 1 / 2 := by
  rw [normSq_div, normSq_I, normSq_ofReal, Real.mul_self_sqrt (by norm_num)]

/-- **The candidate roots.** For `1 ≤ r ≤ 10` and `0 < c' < 7r/10`, the condition `r ∣ c'² + 1`
leaves `(r, c') = (2, 1), (5, 2), (5, 3), (10, 3)`, that is the roots `(r, -c', (c'² + 1)/r)`:
`M`, `(5, -2, 1)`, `(5, -3, 2)` and `(10, -3, 1)`. -/
theorem candidate_roots :
    ((Finset.Icc 1 10 ×ˢ Finset.Icc 1 7).filter fun p : ℕ × ℕ ↦
        10 * p.2 < 7 * p.1 ∧ p.1 ∣ p.2 ^ 2 + 1) = {(2, 1), (5, 2), (5, 3), (10, 3)} := by
  decide

/-- The holes `(c + i)/r` of `(5, -3, 2)`, `(5, -2, 1)` and `(10, -3, 1)` are holes of these
roots and lie strictly inside the semicircle `|z|² = 1/2`. -/
theorem other_holes_inside :
    charge 1 ((-3 + I) / 5) ⟨5, -3, 2⟩ = 0 ∧ charge 1 ((-2 + I) / 5) ⟨5, -2, 1⟩ = 0 ∧
      charge 1 ((-3 + I) / 10) ⟨10, -3, 1⟩ = 0 ∧
      normSq ((-3 + I) / 5) < 1 / 2 ∧ normSq ((-2 + I) / 5) < 1 / 2 ∧
      normSq ((-3 + I) / 10) < 1 / 2 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [charge]; linear_combination (-1 / 5 : ℂ) * I_sq
  · simp only [charge]; linear_combination (-1 / 5 : ℂ) * I_sq
  · simp only [charge]; linear_combination (-1 / 10 : ℂ) * I_sq
  all_goals (rw [normSq_apply]; simp; norm_num)

/-- **The centre of the geodesic from `e`.** For `z = u + ia` with `u ≠ -7/10`, the point
`b = (u² + a² - 1/2)/(2(u + 7/10))` of the real axis is equidistant from `z` and from
`e = (-7 + i)/10`. -/
theorem centre_equidistant (u a : ℝ) (hu : u + 7 / 10 ≠ 0) :
    let b := (u ^ 2 + a ^ 2 - 1 / 2) / (2 * (u + 7 / 10))
    (u - b) ^ 2 + a ^ 2 = (-7 / 10 - b) ^ 2 + (1 / 10) ^ 2 := by
  intro b
  have hb : b * (2 * (u + 7 / 10)) = u ^ 2 + a ^ 2 - 1 / 2 := div_mul_cancel₀ _ (by
    intro h; apply hu; linarith)
  nlinarith [hb]

/-- **The height over `u = -1/2`.** On the circle of centre `b` through `e`, the point over
`u = -1/2` has squared height `1/4 + 2b/5`. -/
theorem height_sq_at_m (b : ℝ) :
    (-7 / 10 - b) ^ 2 + (1 / 10) ^ 2 - (-1 / 2 - b) ^ 2 = 1 / 4 + 2 * b / 5 := by
  ring

/-- **Holes as the modular orbit of `i`.** If `ae - bc = 1`, the matrix with rows `(a, b)`,
`(c, e)` sends `i` to `((ac + be) + i)/(c² + e²)`, the hole of `(c² + e², ac + be, a² + b²)`,
which is a root. -/
theorem modular_image_hole (a b c e : ℝ) (h : a * e - b * c = 1) :
    (c ^ 2 + e ^ 2) * (a ^ 2 + b ^ 2) - (a * c + b * e) ^ 2 = 1 ∧
      ((a : ℂ) * I + b) / ((c : ℂ) * I + e) =
        ((a * c + b * e : ℝ) + I) / ((c ^ 2 + e ^ 2 : ℝ) : ℂ) := by
  have hne : (c ^ 2 + e ^ 2 : ℝ) ≠ 0 := by
    intro h0
    have hc : c = 0 := by nlinarith [sq_nonneg c, sq_nonneg e]
    have he : e = 0 := by nlinarith [sq_nonneg c, sq_nonneg e]
    rw [hc, he] at h
    simp at h
  refine ⟨by linear_combination (a * e - b * c + 1) * h, ?_⟩
  have hne' : (c : ℂ) * I + e ≠ 0 := by
    intro h0
    have h1 := congrArg Complex.re h0
    have h2 := congrArg Complex.im h0
    simp at h1 h2
    exact hne (by rw [h1, h2]; ring)
  have hC : ((c ^ 2 + e ^ 2 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hne
  have hR : ((a * e - b * c : ℝ) : ℂ) = 1 := by exact_mod_cast h
  rw [div_eq_div_iff hne' hC]
  push_cast at hR ⊢
  linear_combination ((I : ℂ) * e - c) * hR - (c : ℂ) * I_sq

end AlgebraicGeometry.K3.PicardRankOne.SheetDiscExamples
