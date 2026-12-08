/-
Copyright (c) 2026 Chris Dare. All rights reserved.
Released under the MIT license.
-/
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Projection

/-!
# Bases adapted to a subspace

`Submodule.exists_basis_card_filter_notMem_le`: a finite-dimensional vector space `W` with a
subspace `N` has a basis, indexed by `Fin (dim W)`, of which at most `dim (W ⧸ N)` vectors lie
outside `N`: a basis of `N` together with a basis of a complement.
-/

open Classical in
/-- **A basis adapted to a subspace.** A finite-dimensional space `W` with a subspace `N` has a
basis of which at most `dim (W ⧸ N)` vectors lie outside `N`. -/
theorem Submodule.exists_basis_card_filter_notMem_le {k W : Type*} [Field k]
    [AddCommGroup W] [Module k W] [FiniteDimensional k W] (N : Submodule k W) :
    ∃ b : Module.Basis (Fin (Module.finrank k W)) k W,
      (Finset.univ.filter fun i ↦ b i ∉ N).card ≤ Module.finrank k (W ⧸ N) := by
  classical
  obtain ⟨Q, hQ⟩ := N.exists_isCompl
  let b₀ := ((Module.finBasis k N).prod (Module.finBasis k Q)).map (N.prodEquivOfIsCompl Q hQ)
  let e := b₀.indexEquiv (Module.finBasis k W)
  refine ⟨b₀.reindex e, ?_⟩
  have hsub : (Finset.univ.filter fun i ↦ b₀.reindex e i ∉ N) ⊆
      Finset.univ.map (Function.Embedding.inr.trans e.toEmbedding) := by
    intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Module.Basis.reindex_apply] at hi
    simp only [Finset.mem_map, Finset.mem_univ, true_and]
    rcases h : e.symm i with a | q
    · exact absurd (by simp [b₀]) (h ▸ hi)
    · exact ⟨q, by simp [← h]⟩
  refine (Finset.card_le_card hsub).trans ?_
  rw [Finset.card_map, Finset.card_univ, Fintype.card_fin,
    (N.quotientEquivOfIsCompl Q hQ).finrank_eq]

