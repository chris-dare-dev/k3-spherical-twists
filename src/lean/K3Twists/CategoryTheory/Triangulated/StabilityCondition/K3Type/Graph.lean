/-
Copyright (c) 2026 Chris Dare. All rights reserved.
Released under the MIT license.
-/
import K3Twists.CategoryTheory.Triangulated.StabilityCondition.K3Type.Continuity
import K3Twists.Topology.Compactification.GraphClosure
import Mathlib.Topology.UniformSpace.UniformConvergenceTopology

/-!
# The stable-norm graph of a component of K3 type

On a component of K3 type the stable norm at `x` is the gauge `N_{W_x}` of the normalized charge
(`stableNorm_eq_gauge`), and `W ↦ N_W` is continuous, uniformly on compact sets, wherever the form
is positive semidefinite on the span of the rows of `W` (`tendstoUniformlyOn_gauge`). So the
seminorm co-ordinate of the stable-norm graph is a continuous function of the period
co-ordinate, and the graph is the graph of that function over the period graph.

The seminorm co-ordinate lives in the space `V →ᵤ[{K | IsCompact K}] ℝ` of functions with the
topology of uniform convergence on compact sets. The charge co-ordinate is taken in
`V →L[ℝ] ℂ`; `N_W` depends on `W` only through `|W|`, so it is the same on a lift of a charge
taken up to rotation. The period map `Ψ = (p, W)` has values in `P × (V →L[ℝ] ℂ)`, with `P`
the space of the mass co-ordinates.

## Main definitions

* `K3Type.IsK3Form.gaugeFun`: `W ↦ N_W` with values in functions on `V`.

## Main results

* `K3Type.IsK3Form.continuousAt_gaugeFun`: continuity at every positive semidefinite `W`.
* `K3Type.IsK3Form.closure_range_graph_eq`, `K3Type.IsK3Form.graphHomeomorph`: the stable-norm
  graph is the graph of `(p, W) ↦ N_W` over the period graph, and the projection is a
  homeomorphism.
* `K3Type.IsK3Form.isNorm_iff_of_mem_closure`: at a point of the stable-norm graph the seminorm is
  a norm exactly when the charge lies in the period domain.
* `K3Type.IsK3Form.isEmbedding_graph`, `K3Type.IsK3Form.range_graph_eq`: if `Ψ` is an embedding,
  `(Ψ, ν)` is an embedding onto the inverse image of the image of `Ψ`.
-/

noncomputable section

open Filter Topology Set PositiveConeGauge UniformConvergence

namespace K3Type

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
variable {B : LinearMap.BilinForm ℝ V} {Δ : Set V} (F : IsK3Form B Δ)

namespace IsK3Form

/-- The gauge `N_W` as a point of the space of functions on `V` with the topology of uniform
convergence on compact sets. -/
def gaugeFun (W : V →L[ℝ] ℂ) : V →ᵤ[{K : Set V | IsCompact K}] ℝ :=
  UniformOnFun.ofFun _ fun v => gauge B Δ F.neg_mem F.exists_pos (W : V →ₗ[ℝ] ℂ) v

omit [NormedSpace ℝ V] [FiniteDimensional ℝ V] in
/-- The topology of uniform convergence on compact sets is Hausdorff. -/
theorem t2Space_uniformOnFun : T2Space (V →ᵤ[{K : Set V | IsCompact K}] ℝ) :=
  UniformOnFun.t2Space_of_covering <| eq_univ_of_forall fun v =>
    mem_sUnion.2 ⟨{v}, isCompact_singleton, rfl⟩

/-- **Continuity of `W ↦ N_W`** at every `W` whose rows span a subspace on which the form is
positive semidefinite. -/
theorem continuousAt_gaugeFun {W : V →L[ℝ] ℂ}
    (hW : IsPositiveSemidefinite B (W : V →ₗ[ℝ] ℂ)) : ContinuousAt F.gaugeFun W := by
  rw [ContinuousAt, UniformOnFun.tendsto_iff_tendstoUniformlyOn]
  intro K hK
  exact K3Type.tendstoUniformlyOn_gauge F tendsto_id hW hK

variable {M P : Type*} [TopologicalSpace P] {Ψ : M → P × (V →L[ℝ] ℂ)}
  {ν : M → V →ᵤ[{K : Set V | IsCompact K}] ℝ}

/-- On a set of positive semidefinite charges, `(p, W) ↦ N_W` is continuous. -/
theorem continuousOn_gaugeFun_snd {S : Set (P × (V →L[ℝ] ℂ))}
    (hS : ∀ γ ∈ S, IsPositiveSemidefinite B (γ.2 : V →ₗ[ℝ] ℂ)) :
    ContinuousOn (fun γ : P × (V →L[ℝ] ℂ) => F.gaugeFun γ.2) S := fun γ hγ =>
  ((F.continuousAt_gaugeFun (hS γ hγ)).comp continuous_snd.continuousAt).continuousWithinAt

variable (hν : ∀ x, ν x = F.gaugeFun (Ψ x).2)
  (hpsd : ∀ γ ∈ closure (range Ψ), IsPositiveSemidefinite B (γ.2 : V →ₗ[ℝ] ℂ))
include hν hpsd

/-- **The stable-norm graph is a graph.** If the seminorm co-ordinate is `ν_x = N_{W_x}` and the
charges of the period graph are positive semidefinite, the closure of the image of `(Ψ, ν)` is the
graph of `(p, W) ↦ N_W` over the period graph. -/
theorem closure_range_graph_eq :
    closure (range fun x => (Ψ x, ν x)) =
      (fun γ => (γ, F.gaugeFun γ.2)) '' closure (range Ψ) :=
  haveI := t2Space_uniformOnFun (V := V)
  Topology.closure_range_graph_eq (F.continuousOn_gaugeFun_snd hpsd) hν

/-- **The projection of the stable-norm graph onto the period graph is a homeomorphism**, with
inverse `(p, W) ↦ (p, W, N_W)`. -/
def graphHomeomorph : closure (range fun x => (Ψ x, ν x)) ≃ₜ closure (range Ψ) :=
  haveI := t2Space_uniformOnFun (V := V)
  Topology.graphHomeomorph (F.continuousOn_gaugeFun_snd hpsd) hν

/-- **The norm criterion on the stable-norm graph.** At a point `(p, W, N)` of the closure, `N` is
a norm exactly when `W` lies in the period domain: its rows span a positive definite plane and it
vanishes on no element of `Δ`. -/
theorem isNorm_iff_of_mem_closure {y : (P × (V →L[ℝ] ℂ)) × (V →ᵤ[{K : Set V | IsCompact K}] ℝ)}
    (hy : y ∈ closure (range fun x => (Ψ x, ν x))) :
    (∀ v, UniformOnFun.toFun _ y.2 v = 0 → v = 0) ↔
      IsPositivePlane B (y.1.2 : V →ₗ[ℝ] ℂ) ∧ ∀ δ ∈ Δ, y.1.2 δ ≠ 0 := by
  rw [F.closure_range_graph_eq hν hpsd] at hy
  obtain ⟨γ, hγ, rfl⟩ := hy
  exact K3Type.gauge_eq_zero_imp_iff F (hpsd γ hγ)

/-- **Lifting embeddings.** If `Ψ` is an embedding, so is `(Ψ, ν)`. -/
theorem isEmbedding_graph [TopologicalSpace M] (hΨ : IsEmbedding Ψ) :
    IsEmbedding fun x => (Ψ x, ν x) :=
  Topology.isEmbedding_graph (F.continuousOn_gaugeFun_snd hpsd) hν hΨ

/-- The image of `(Ψ, ν)` is the part of the stable-norm graph lying over the image of `Ψ`. -/
theorem range_graph_eq :
    (range fun x => (Ψ x, ν x)) =
      closure (range fun x => (Ψ x, ν x)) ∩ Prod.fst ⁻¹' range Ψ :=
  haveI := t2Space_uniformOnFun (V := V)
  Topology.range_graph_eq (F.continuousOn_gaugeFun_snd hpsd) hν

end IsK3Form

end K3Type
