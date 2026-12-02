/-
Copyright (c) 2026 Chris Dare. All rights reserved.
Released under the MIT license.
-/
import K3Twists.AlgebraicGeometry.Surface.K3.PicardRankOne.VisibilityCore
import K3Twists.LinearAlgebra.Lattice.Arrangement.A2Sum.Visibility
import K3TwistsTest.VisibilityModel

/-!
# The field list of `VisibilityCore` can be met

The core of the model of `VisibilityHypotheses` in `K3TwistsTest/VisibilityModel.lean`, through
`VisibilityHypotheses.toVisibilityCore`: the shifts of one point at `d = 1`, with no spherical
objects, no stability conditions and no marked holes. As for that model, the fields about
stability conditions hold vacuously, so the model only shows that the list of fields is not
contradictory in itself.

The lattice layer is checked on `A₂ ⊕ ⟨-4⟩`: the hole `λ₁ + e` of the hexagon is visible from
`e`, and `7λ₁ + 5e` is hidden behind it.

Built by `lake test`.
-/

namespace CategoryTheory.Triangulated.VisibilityCoreModel

open AlgebraicGeometry.K3.PicardRankOne

/-- The model. -/
noncomputable def model : VisibilityCore VisibilityModel.Obj Empty Empty (MukaiVector ℝ) :=
  VisibilityModel.model.toVisibilityCore

/-- The model has the Mukai form of `d = 1`. -/
example : model.B = MukaiVector.mukaiForm (1 : ℝ) := by
  simp [model, VisibilityHypotheses.toVisibilityCore, VisibilityModel.model]

/-- The hole `λ₁ + e` of the hexagon is visible from `e`. -/
example : Mukai.SegmentClear (Mukai.A2Sum.roots 4) Mukai.A2Sum.axis
    (Mukai.A2Sum.castHom ![1, 0, 1]) :=
  Mukai.A2Sum.segmentClear_of_primitive isCoprime_one_left one_pos
    (by rw [Mukai.A2Sum.isRoot_four_iff]; norm_num)

/-- The hole `7λ₁ + 5e` is hidden. -/
example : ¬Mukai.SegmentClear (Mukai.A2Sum.roots 4) Mukai.A2Sum.axis
    (Mukai.A2Sum.castHom ![7, 0, 5]) :=
  Mukai.A2Sum.not_segmentClear_seven_zero_five

end CategoryTheory.Triangulated.VisibilityCoreModel
