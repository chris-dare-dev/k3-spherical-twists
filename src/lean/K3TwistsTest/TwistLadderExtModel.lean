/-
Copyright (c) 2026 Chris Dare. All rights reserved.
Released under the MIT license.
-/
import K3Twists.CategoryTheory.Triangulated.StabilityCondition.Mass.TwistLadderExt
import K3TwistsTest.TwistLadderModel

/-!
# Twist ladders with their Ext degrees: a consistency model

Mathlib has no twist functors, so no ladder here comes from a real twist. The empty twist ladder
on `𝟙 E` of `TwistLadderModel` carries Ext degrees for the zero object `A = 0`, which has no
morphisms to any shift of `E`: no ladder, and `dim Hom(0, E⟦p⟧) = 0` in every degree. So
`TwistLadderExtHypotheses` is consistent, and its count of ladders gives `0 = 0`.

Built by `lake test`.
-/

noncomputable section

namespace CategoryTheory.Triangulated.TwistLadderExtModel

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated Module
open scoped ZeroObject

variable {C : Type*} [Category C] [HasZeroObject C] [HasShift C ℤ]
  [Preadditive C] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]
  {Λ : Type*} [AddCommGroup Λ] {v : K₀ C →+ Λ} (K : Type*) [Field K] [Linear K C]

omit [HasShift C ℤ] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] in
/-- `dim Hom(0, X) = 0`. -/
theorem finrank_hom_zero (X : C) : finrank K ((0 : C) ⟶ X) = 0 := by
  have : Subsingleton ((0 : C) ⟶ X) := ⟨fun a b ↦ (isZero_zero C).eq_of_src a b⟩
  exact Module.finrank_zero_of_subsingleton

/-- The empty twist ladder on `𝟙 E`, with Ext degrees for `A = 0`. -/
def emptyExt (σ : PreStabilityCondition.WithClassMap C v) (E : C) (α : ℝ) :
    PreStabilityCondition.WithClassMap.TwistLadderExtHypotheses σ K (0 : C) α (𝟙 E) where
  toTwistLadderHypotheses := TwistLadderModel.emptyLadder σ E
  deg := Fin.elim0
  ψ_eq := fun c ↦ c.elim0
  card_eq := fun p ↦ by
    rw [finrank_hom_zero]
    rfl

/-- The number of ladders is the total Ext dimension: `0 = 0` here. -/
example (σ : PreStabilityCondition.WithClassMap C v) (E : C) (α : ℝ) :
    (emptyExt K σ E α).N = 0 := by
  rw [(emptyExt K σ E α).card_eq_sum_finrank]
  simp [finrank_hom_zero]

end CategoryTheory.Triangulated.TwistLadderExtModel
