/-
Copyright (c) 2026 Chris Dare. All rights reserved.
Released under the MIT license.
-/
import K3Twists.AlgebraicGeometry.Surface.K3.PicardRankOne.BundleTile

/-!
# Examples of the certified bundle tiles

Reading statements off the certificates of `check_bundleTile` in a few degrees.

Built by `lake test`.
-/

namespace AlgebraicGeometry.K3.PicardRankOne.BundleTileExamples

/-- The last side root of the tile for `d = 31` is a root of positive rank. -/
example : MukaiVector.IsRoot 31 ((bundleTile 31).root 17) :=
  ((bundleTile 31).isRoot_root (check_bundleTile 31 (by simp [finiteDegrees])) (by decide)).1

/-- For `d = 7` every window of six half-turns is `z ↦ z - 3`. -/
example (j : ℤ) :
    ((List.range (bundleTile 7).n).map fun i : ℕ => (bundleTile 7).halfTurnSeq (j + i)).prod =
      translationPGL (-3) := by
  have := BundleTileData.window_prod (check_bundleTile 7 (by simp [finiteDegrees])) j
  simpa [bundleTile] using this

/-- For `d = 71` the cusp element shifts point sheaves by `n - 2 = 12`. -/
example : 6 * (((bundleTile 71).n : ℤ) - 2) = (bundleTile 71).ω * ((bundleTile 71).d + 1) :=
  BundleTileData.six_mul_n_sub_two (check_bundleTile 71 (by simp [finiteDegrees]))

/-- The second tile for `d = 3`, with the bundle of class `(2, 3, 14)` on its third side, folds
its second side: the half-turn of `𝒪(H)` exchanges `0` and `4/3`. -/
example : halfTurnGL ℚ 3 ((bundleTileThree 1).root 1) • (bundleTileThree 1).vertex 1 =
    (bundleTileThree 1).vertex 2 :=
  BundleTileData.halfTurnGL_smul_vertex (check_bundleTileThree 1) (by decide)

end AlgebraicGeometry.K3.PicardRankOne.BundleTileExamples
