/-
Copyright (c) 2026 Chris Dare. All rights reserved.
Released under the MIT license.
-/
import K3Twists.AlgebraicGeometry.Moduli.Semistable.Interface
import Mathlib.Topology.Closure

/-!
# Limits of families on a dense set of stability conditions

On a set `S` of stability conditions at every point of which semistability is open in families
(condition (O)), the points at which families over punctured curves have semistable limits
(condition (C)) form a closed subset of `S`
(`SemistableModuliInterface.isClosed_setOf_conditionC_of`), given that the existence of limits
passes to a stability condition from nearby ones. This file draws the consequence: if (C) holds
on a dense subset of `S`, it holds on all of `S`, and then every stack `𝔐_σ(v, φ)` with `σ ∈ S`
has a proper good moduli space, given the existence theorem.

## Main results

* `SemistableModuliInterface.forall_conditionC_of_dense`: (C) on a dense subset of `S` gives (C)
  on `S`.
* `SemistableModuliInterface.exists_proper_goodModuliSpace_of_dense`: then every stack of
  semistable objects at a point of `S` has a proper good moduli space.

## Tags

moduli stack, good moduli space, limits of families, closed set
-/

noncomputable section

universe u v w

namespace SemistableModuliInterface

variable {Stab : Type u} {Λ : Type v} (I : SemistableModuliInterface.{u, v, w} Stab Λ)
  [PseudoMetricSpace Stab]

/-- **Limits on a dense set give limits everywhere.** If limits pass to a stability condition from
nearby ones, (O) holds on `S`, and (C) holds on a dense subset of `S`, then (C) holds on `S`. -/
theorem forall_conditionC_of_dense (hL : I.LimitsNearbyStatement) {S : Set Stab}
    (hO : ∀ σ ∈ S, ∀ u φ, I.ConditionO σ u φ) {S₀ : Set S} (hd : Dense S₀)
    (hC : ∀ σ ∈ S₀, ∀ u ψ, I.ConditionC σ.1 u ψ) :
    ∀ σ ∈ S, ∀ u ψ, I.ConditionC σ u ψ := by
  intro σ hσ
  have hcl := I.isClosed_setOf_conditionC_of hL hO
  have hsub : S₀ ⊆ {σ : S | ∀ u ψ, I.ConditionC σ.1 u ψ} := hC
  have : (⟨σ, hσ⟩ : S) ∈ closure S₀ := hd.closure_eq ▸ Set.mem_univ _
  exact closure_minimal hsub hcl this

/-- **Proper good moduli spaces on a dense set.** If limits pass to a stability condition from
nearby ones, the existence theorem holds, (O) holds on `S`, and (C) holds on a dense subset of
`S`, then for every `σ ∈ S`, class `v` and phase `φ` the stack `𝔐_σ(v, φ)` has a proper good
moduli space. -/
theorem exists_proper_goodModuliSpace_of_dense (hL : I.LimitsNearbyStatement)
    (hE : I.ExistenceStatement) {S : Set Stab} (hO : ∀ σ ∈ S, ∀ u φ, I.ConditionO σ u φ)
    {S₀ : Set S} (hd : Dense S₀) (hC : ∀ σ ∈ S₀, ∀ u ψ, I.ConditionC σ.1 u ψ) :
    ∀ σ ∈ S, ∀ v φ, ∃ M, I.IsGoodModuliSpace (I.moduli σ v φ) M ∧ I.IsProper M := by
  intro σ hσ v φ
  have hC' := I.forall_conditionC_of_dense hL hO hd hC σ hσ
  exact (hE σ φ (fun u => hO σ hσ u φ) (fun u => hC' u φ) v).2.2.2

end SemistableModuliInterface
