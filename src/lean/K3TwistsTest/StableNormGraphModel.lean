/-
Copyright (c) 2026 Chris Dare. All rights reserved.
Released under the MIT license.
-/
import K3TwistsTest.StabilitySpaceModel
import K3Twists.CategoryTheory.Triangulated.StabilityCondition.StableNormGraph

/-!
# The stable-norm graph interface can hold

A theorem proved from hypotheses that cannot hold together says nothing. This file builds
`StableNormGraphHypotheses` over the one-point space of `StabilitySpaceModel.onePoint`, with
`M` and `Y` one point each, `c ≡ 1` and no kernel, and applies the compactification theorem to
it: the superlevel sets are compact because `M` is finite, and the map is injective because `M`
is a point.

This is a relative check, like the model it builds on: the prestability condition is a variable.

Built by `lake test`.
-/

noncomputable section

namespace CategoryTheory.Triangulated.StableNormGraphModel

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated Set Topology

variable {C : Type*} [Category C] [HasZeroObject C] [HasShift C ℤ]
  [Preadditive C] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]
  {Λ : Type*} [AddCommGroup Λ] {v : K₀ C →+ Λ}

/-- **The one-point graph.** Over the one-point space, every field of the interface holds. -/
def onePoint (σ : PreStabilityCondition.WithClassMap C v) (hZ : Function.Injective σ.Z)
    (hσ : σ.MassSubadditive) (G : C) {Mark : Type*} [Countable Mark] (marked : Mark → C) :
    StableNormGraphHypotheses (StabilitySpaceModel.onePoint σ hZ hσ) G marked Unit Unit where
  quot _ := ()
  quot_surjective _ := ⟨(), rfl⟩
  continuous_quot := continuous_const
  quot_smul _ _ := rfl
  quot_evenShift _ _ _ := rfl
  Ψ _ := ()
  continuous_Ψ := continuous_const
  mass_eq_of_Ψ_eq _ _ _ _ := rfl
  c _ := 1
  continuous_c := continuous_const
  c_pos _ := one_pos
  HasKernel _ := False
  c_le_zero_iff _ := by norm_num
  isCompact_closure := (Set.toFinite _).isCompact
  metrizableSpace_closure _ := inferInstance
  act _ := Homeomorph.refl Unit
  Ψ_smul _ _ := rfl

/-- In the model the compactification theorem applies: `Ψ` is an embedding whose image is the
locus of the graph without kernel. -/
example (σ : PreStabilityCondition.WithClassMap C v) (hZ : Function.Injective σ.Z)
    (hσ : σ.MassSubadditive) (G : C) {Mark : Type*} [Countable Mark] (marked : Mark → C) :
    IsEmbedding (onePoint σ hZ hσ G marked).Ψ ∧
      range (onePoint σ hZ hσ G marked).Ψ =
        closure (range (onePoint σ hZ hσ G marked).Ψ) ∩
          {y | ¬(onePoint σ hZ hσ G marked).HasKernel y} := by
  have hinj : Function.Injective (onePoint σ hZ hσ G marked).Ψ := fun _ _ _ => rfl
  have hK : ∀ ε > 0, IsCompact ((onePoint σ hZ hσ G marked).superlevel ε) :=
    fun _ _ => (Set.toFinite _).isCompact
  exact ⟨StableNormGraphHypotheses.isEmbedding_Ψ _ hinj hK,
    StableNormGraphHypotheses.range_Ψ_eq _ hinj hK⟩

end CategoryTheory.Triangulated.StableNormGraphModel
