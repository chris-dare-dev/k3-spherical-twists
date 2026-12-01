/-
Copyright (c) 2026 Chris Dare. All rights reserved.
Released under the MIT license.
-/
import K3Twists.CategoryTheory.Triangulated.StabilityCondition.Budget.StableFactors

/-!
# The rigid-factor lemma: a consistency model

`MukaiBudget.StableFactorHypotheses` holds for the zero budget at every slicing of every
pretriangulated category, so its conclusions are not vacuous. Its instance from real objects
needs the 2-Calabi–Yau category of a K3 surface, which Mathlib does not have.

Built by `lake test`.
-/

namespace CategoryTheory.Triangulated.StableFactorModel

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated

variable {C : Type*} [Category C] [HasZeroObject C] [HasShift C ℤ]
  [Preadditive C] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]

/-- The zero budget. -/
def zeroBudget : MukaiBudget C where
  e := fun _ ↦ 0
  e_iso := fun _ ↦ rfl
  mukai := fun _ _ _ ↦ le_refl _

/-- The zero budget satisfies the rigid-factor lemma at every slicing. -/
theorem stableFactorHypotheses_zeroBudget (s : Slicing C) :
    (zeroBudget (C := C)).StableFactorHypotheses s :=
  ⟨fun _ _ _ _ _ _ _ ↦ rfl⟩

/-- Its conclusion at the zero budget: no stable factor of an HN factor has `e = 2`. -/
example (s : Slicing C) {E : C} (F : HNFiltration C s.P E) (i : Fin F.n)
    (T : PostnikovTower C (F.factor i)) (hT : ∀ j, s.IsStable (F.φ i) (T.factor j))
    (j : Fin T.n) : (zeroBudget (C := C)).e (T.factor j) ≠ 2 :=
  (stableFactorHypotheses_zeroBudget s).e_stableFactor_ne_two rfl F i T hT j

end CategoryTheory.Triangulated.StableFactorModel
