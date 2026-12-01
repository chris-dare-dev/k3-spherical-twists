/-
Copyright (c) 2026 Chris Dare. All rights reserved.
Released under the MIT license.
-/
import K3Twists.AlgebraicGeometry.Surface.K3.PicardRankOne.Tile
import K3Twists.GroupTheory.GroupAction.FreeTwistGroup

/-!
# Examples of the normal form for twist words and of the tiles

Checks that must keep compiling: conjugacy of words in the generators of a double plane decided
on cyclic words, the length of `c^n t₀`, the ends and holes of the tiles, the cusp element on the
projective line and on classes.
-/

open FreeGroup AlgebraicGeometry.K3.PicardRankOne MukaiVector

/-- `T_{𝒪(3H)} = T₂⁻¹T₁⁻¹T₀T₁T₂` and `T₀` have the same cyclic word `t₀`. -/
example : reduceCyclically ((of 2)⁻¹ * (of 1)⁻¹ * of (0 : Fin 3) * of 1 * of 2).toWord ~r
    reduceCyclically (of (0 : Fin 3)).toWord :=
  isRotated_reduceCyclically_conj ((of 2)⁻¹ * (of 1)⁻¹) (of 0)

/-- The twists `T₀` and `T₁` are not conjugate: their cyclic words `t₀` and `t₁` are not
rotations of each other. -/
example : ¬IsConj (of (0 : Fin 3)) (of 1) := by
  rw [isConj_iff_isRotated_reduceCyclically, toWord_of, toWord_of, reduceCyclically.singleton,
    reduceCyclically.singleton, List.isRotated_singleton_iff]
  decide

/-- The cusp element `c = t₀t₁t₂` is conjugate to its rotation `t₁t₂t₀`. -/
example : IsConj (cuspWord 3) (of 1 * of 2 * of 0) :=
  isConj_mk_of_isRotated (L' := [(1, true), (2, true), (0, true)]) ⟨1, by decide⟩

/-- `c²⁵t₀` is reduced of length `76` (`d = 1`), and `c²⁵t₀` of length `101` for `d = 2`. -/
example : (cuspWord 3 ^ 25 * of 0).toWord.length = 76 := length_toWord_cuspWord_pow_mul 2 25

example : (cuspWord 4 ^ 25 * of 0).toWord.length = 101 := length_toWord_cuspWord_pow_mul 3 25

/-- `s₁` sends `0` to `2` on a double plane. -/
example : tileOneHalfTurn 1 • ((0 : ℚ) : OnePoint ℚ) = ((2 : ℚ) : OnePoint ℚ) :=
  tileOne_ends.2.2.1

/-- The hole `1 + i` of `𝒪(H)` on a double plane is fixed by its half-turn. -/
example : halfTurn 1 (lineBundle 1 1) (1 + Complex.I) = 1 + Complex.I := by
  simpa using tileOne_halfTurn_hole 1

/-- The cusp element of a double plane sends the cusp `5` to `2`. -/
example : tileOneGamma (cuspWord 3) • ((5 : ℚ) : OnePoint ℚ) = ((2 : ℚ) : OnePoint ℚ) := by
  rw [tileOneGamma_cusp_smul, translation_smul_coe]
  norm_num

/-- On classes the cusp element of a double plane sends `v(𝒪_x) = (0, 0, 1)` to `-(0, 0, 1)`:
a point sheaf shifted by one. -/
example : BilinearForm.reflect (mukaiForm (1 : ℤ)) (lineBundle 1 0)
    (BilinearForm.reflect (mukaiForm (1 : ℤ)) (lineBundle 1 1)
      (BilinearForm.reflect (mukaiForm (1 : ℤ)) (lineBundle 1 2) point)) = -point := by
  rw [reflect_tileOne_prod]
  ext <;> simp [point]

/-- On a quartic it sends `(0, 0, 1)` to itself: a point sheaf shifted by two. -/
example : BilinearForm.reflect (mukaiForm (2 : ℤ)) (lineBundle 2 0)
    (BilinearForm.reflect (mukaiForm (2 : ℤ)) (lineBundle 2 1)
      (BilinearForm.reflect (mukaiForm (2 : ℤ)) (lineBundle 2 2)
        (BilinearForm.reflect (mukaiForm (2 : ℤ)) (lineBundle 2 3) point))) = point := by
  rw [reflect_tileTwo_prod]
  ext <;> simp [point]
