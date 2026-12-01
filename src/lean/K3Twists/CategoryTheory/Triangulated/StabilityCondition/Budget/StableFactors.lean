/-
Copyright (c) 2026 Chris Dare. All rights reserved.
Released under the MIT license.
-/
import K3Twists.CategoryTheory.Triangulated.StabilityCondition.Budget
import K3Twists.CategoryTheory.Triangulated.StabilityCondition.Weak.Foundation.Slicing.ShortStep

/-!
# Only rigid layers for a rigid object

Let `b` be a Mukai budget, `e(E) = dim Ext¹(E, E)` on a 2-Calabi–Yau category, and `s` a slicing.
`MukaiBudget.rigid_factors` already gives that a rigid object (`e(E) = 0`) has only rigid HN
factors. The stable factors of a semistable object are one step further: they are the factors of
a Jordan–Hölder tower, a Postnikov tower of the object all of whose factors are stable of one
phase. Bayer–Bridgeland prove that the stable factors of a rigid semistable object are rigid
(arXiv:1310.8266, Lemma 2.6 (a)); here that lemma is the field of
`MukaiBudget.StableFactorHypotheses`.

Then `MukaiBudget.StableFactorHypotheses.e_stableFactor_eq_zero`: **every stable factor of every
HN factor of a rigid object is rigid**, at every slicing, with no Picard rank, wall or path. On
a 2-Calabi–Yau category a stable object `S` has `e(S) = 2 + v(S)²`, so a rigid stable object is
spherical and an isotropic one (`v(S)² = 0`) has `e(S) = 2`;
`MukaiBudget.StableFactorHypotheses.e_stableFactor_ne_two` says that a spherical object has no
isotropic stable factor. This is the statement, for every Picard rank, that the field
`spherical_of_mem_factors` of `AlgebraicGeometry.K3.PicardRankOne.VisibilityHypotheses` makes in
Picard rank one.

## Real objects

`MukaiBudget` has no instance from real objects (the missing input is the 2-Calabi–Yau category of
a K3 surface), and neither has `MukaiBudget.StableFactorHypotheses`. The zero budget satisfies it
(`K3TwistsTest/BudgetModel.lean`).

## Tags

Mukai budget, rigid object, stable factor, Jordan–Hölder, spherical object
-/

universe v u

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated

namespace CategoryTheory.Triangulated

variable {C : Type u} [Category.{v} C] [HasZeroObject C] [HasShift C ℤ]
  [Preadditive C] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]

namespace MukaiBudget

/-- **The rigid-factor lemma** for a budget `b` at a slicing `s`: in every Jordan–Hölder tower of a
rigid semistable object, a Postnikov tower whose factors are all stable of the phase of the
object, every factor is rigid. -/
structure StableFactorHypotheses (b : MukaiBudget C) (s : Slicing C) : Prop where
  /-- **The stable factors of a rigid semistable object are rigid** (Bayer–Bridgeland,
  arXiv:1310.8266, Lemma 2.6 (a), stated for every complex algebraic K3 surface and every
  stability condition on its derived category). -/
  e_factor_eq_zero : ∀ (φ : ℝ) (E : C) (T : PostnikovTower C E), s.P φ E →
    (∀ j, s.IsStable φ (T.factor j)) → b.e E = 0 → ∀ j, b.e (T.factor j) = 0

namespace StableFactorHypotheses

variable {b : MukaiBudget C} {s : Slicing C} (h : b.StableFactorHypotheses s)
include h

/-- **Only rigid stable factors.** Let `E` be rigid. For every HN filtration of `E` and every
Jordan–Hölder tower of an HN factor, every stable factor is rigid. -/
theorem e_stableFactor_eq_zero {E : C} (hE : b.e E = 0) (F : HNFiltration C s.P E) (i : Fin F.n)
    (T : PostnikovTower C (F.factor i)) (hT : ∀ j, s.IsStable (F.φ i) (T.factor j)) (j : Fin T.n) :
    b.e (T.factor j) = 0 :=
  h.e_factor_eq_zero (F.φ i) _ T (F.semistable i) hT (b.rigid_factors s.hom_vanishing hE F i) j

/-- **No isotropic stable factor.** A rigid object has no stable factor with `e = 2`; on a
2-Calabi–Yau category, where a stable object has `e = 2 + v²`, a spherical object has no
isotropic stable factor. -/
theorem e_stableFactor_ne_two {E : C} (hE : b.e E = 0) (F : HNFiltration C s.P E) (i : Fin F.n)
    (T : PostnikovTower C (F.factor i)) (hT : ∀ j, s.IsStable (F.φ i) (T.factor j)) (j : Fin T.n) :
    b.e (T.factor j) ≠ 2 := by
  rw [h.e_stableFactor_eq_zero hE F i T hT j]
  decide

end StableFactorHypotheses

end MukaiBudget

end CategoryTheory.Triangulated
