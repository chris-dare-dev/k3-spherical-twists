/-
Copyright (c) 2026 Chris Dare. All rights reserved.
Released under the MIT license.
-/
import K3Twists.CategoryTheory.Triangulated.StabilityCondition.SplitTower

/-!
# A rigid object has only spherical factors at every slicing

For a Mukai budget `b` and an object `E` with `b.e E = 0`, every HN factor of `E` at every
slicing has `e = 0` (`MukaiBudget.rigid_factors`, from the budget inequality), and with the slice
fields every HN factor at every slicing has only spherical stable constituents
(`SliceFields.spherical_factors`): **the HN filtrations of a spherical seed are spherical at every
slicing.** This is the case `e = 0` of the tower statements, whose seed `P` has `e(P) = 2`; no
wall, path, word or lattice is used. On a `2`-Calabi–Yau category, the images of a spherical
object under any word in autoequivalences are again rigid, so their HN factors are spherical at
every stability condition.

## Tags

Mukai budget, rigid object, spherical object, Harder–Narasimhan filtration
-/

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated

universe w u

namespace CategoryTheory.Triangulated

variable {C : Type u} [Category.{w} C] [HasZeroObject C] [HasShift C ℤ]
  [Preadditive C] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]

/-- **The HN factors of a rigid object are spherical at every slicing**: with the slice fields,
an object with `e = 0` has, at every slicing, only HN factors whose stable constituents are
spherical. -/
theorem SliceFields.spherical_factors {b : MukaiBudget C}
    {carrier spherical : Slicing C → ObjectProperty C} (hS : SliceFields b carrier spherical)
    (s : Slicing C) {E : C} (hE : b.e E = 0) (F : HNFiltration C s.P E) (i : Fin F.n) :
    spherical s (F.factor i) :=
  hS.rigid_spherical s (F.φ i) (F.factor i) (F.semistable i)
    (b.rigid_factors s.hom_vanishing hE F i)

/-- **The images of a rigid object under exact autoequivalences that preserve `e` have spherical
HN factors at every slicing.** -/
theorem SliceFields.spherical_factors_of_e_eq {b : MukaiBudget C}
    {carrier spherical : Slicing C → ObjectProperty C} (hS : SliceFields b carrier spherical)
    (s : Slicing C) {E W : C} (hE : b.e E = 0) (hW : b.e W = b.e E) (F : HNFiltration C s.P W)
    (i : Fin F.n) : spherical s (F.factor i) :=
  hS.spherical_factors s (hW.trans hE) F i

end CategoryTheory.Triangulated
