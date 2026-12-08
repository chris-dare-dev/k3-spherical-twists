/-
Copyright (c) 2026 Chris Dare. All rights reserved.
Released under the MIT license.
-/
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
import Mathlib.Topology.Baire.CompleteMetrizable
import Mathlib.Topology.Baire.Lemmas

/-!
# A positive vector orthogonal to no root

Let `B` be a bilinear form on a finite-dimensional real normed space `V`, `W` a subspace
containing a vector of positive `B`-square, and `d i` countably many vectors (the roots of `w^⊥`,
for a vector `w` of positive square) none of which is `B`-orthogonal to all of `W`. Then some
`u ∈ W` has `B(u, u) > 0` and `B(u, d i) ≠ 0` for every `i`
(`Mukai.exists_mem_pos_forall_ne_zero`): the vectors of `W` orthogonal to `d i` form a proper
subspace, hence a closed set with empty interior, and by Baire's theorem the complement of their
countable union meets the nonempty open set of vectors of positive square.

This is the lattice step of the non-emptiness of the set of stability conditions whose period
plane contains `w`: with `u` as above, the plane spanned by `w` and `u` is positive and is
orthogonal to no root of `w^⊥`; that a stability condition lies over it is the surjectivity of
the period map onto the positive periods (Bridgeland, arXiv:math/0307164, Theorem 1.1), which is
not formalized here.
-/

open Set Topology

namespace Mukai

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

/-- **A positive vector orthogonal to no root.** If a subspace `W` contains a vector of positive
`B`-square, and each of countably many vectors `d i` pairs nontrivially with some vector of `W`,
then some `u ∈ W` has `B(u, u) > 0` and `B(u, d i) ≠ 0` for every `i`. -/
theorem exists_mem_pos_forall_ne_zero (B : LinearMap.BilinForm ℝ V) {ι : Type*} [Countable ι]
    (W : Submodule ℝ V) (d : ι → V) (hd : ∀ i, ∃ x ∈ W, B x (d i) ≠ 0)
    (hpos : ∃ x ∈ W, 0 < B x x) : ∃ u ∈ W, 0 < B u u ∧ ∀ i, B u (d i) ≠ 0 := by
  -- joint continuity of `B` on `W`
  let BW : LinearMap.BilinForm ℝ W := (B.compl₁₂ W.subtype W.subtype)
  have hcont : Continuous fun p : W × W => BW p.1 p.2 := by
    let B' : W →ₗ[ℝ] W →L[ℝ] ℝ := LinearMap.toContinuousLinearMap.toLinearMap ∘ₗ BW
    exact ((LinearMap.continuous_of_finiteDimensional B').comp continuous_fst).clm_apply
      continuous_snd
  -- the functionals `x ↦ B(x, d i)` on `W`
  let ℓ : ι → W →ₗ[ℝ] ℝ := fun i => (B.flip (d i)).domRestrict W
  have hℓ : ∀ i, Continuous (ℓ i) := fun i => LinearMap.continuous_of_finiteDimensional _
  have hdense : ∀ i, Dense {x : W | ℓ i x ≠ 0} := fun i => by
    have e : {x : W | ℓ i x ≠ 0} = ((LinearMap.ker (ℓ i) : Set W))ᶜ := by ext; simp
    rw [e, ← interior_eq_empty_iff_dense_compl]
    by_contra hne
    have htop := Submodule.eq_top_of_nonempty_interior' (LinearMap.ker (ℓ i))
      (Set.nonempty_iff_ne_empty.2 hne)
    obtain ⟨x, hxW, hx⟩ := hd i
    exact hx (LinearMap.mem_ker.1 (htop ▸ Submodule.mem_top : (⟨x, hxW⟩ : W) ∈ _))
  have hInter : Dense (⋂ i, {x : W | ℓ i x ≠ 0}) :=
    dense_iInter_of_isOpen (fun i => isOpen_ne_fun (hℓ i) continuous_const) hdense
  have hU : IsOpen {x : W | 0 < BW x x} :=
    isOpen_lt continuous_const (hcont.comp (continuous_id.prodMk continuous_id))
  obtain ⟨x₀, hx₀W, hx₀⟩ := hpos
  obtain ⟨u, huU, hu⟩ := hInter.inter_open_nonempty _ hU ⟨⟨x₀, hx₀W⟩, hx₀⟩
  exact ⟨u, u.2, huU, fun i => mem_iInter.1 hu i⟩

end Mukai
