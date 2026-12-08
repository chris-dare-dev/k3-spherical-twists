/-
Copyright (c) 2026 Chris Dare. All rights reserved.
Released under the MIT license.
-/
import Mathlib.Topology.ContinuousOn
import Mathlib.Topology.Homeomorph.Defs
import Mathlib.Topology.Separation.Hausdorff

/-!
# The closure of a graph over a dense set

Let `Ψ : M → X` be a map, `Γ` the closure of its image, and `ν : M → N` a second co-ordinate with
values in a Hausdorff space. If `ν = n ∘ Ψ` for a map `n` continuous on `Γ`, then the closure of
the image of `(Ψ, ν)` is the graph of `n` over `Γ`, and the projection to the first co-ordinate
is a homeomorphism of it onto `Γ`, with inverse `γ ↦ (γ, n γ)`. If moreover `Ψ` is an embedding,
so is `(Ψ, ν)`, and its image is the part of the closure lying over the image of `Ψ`.

This is the step from the period graph to the stable-norm graph when the seminorm co-ordinate
is a continuous function of the period co-ordinate.

## Main results

* `Topology.mem_closure_range_graph_iff`, `Topology.closure_range_graph_eq`: the closure of the
  image of `(Ψ, ν)` is the graph of `n` over the closure of the image of `Ψ`.
* `Topology.graphHomeomorph`: the projection from it onto the closure of the image of `Ψ`.
* `Topology.isEmbedding_graph`, `Topology.range_graph_eq`: when `Ψ` is an embedding, `(Ψ, ν)` is
  an embedding onto the inverse image of the image of `Ψ`.
-/

open Set Topology

namespace Topology

variable {M X N : Type*} [TopologicalSpace X] [TopologicalSpace N]
  [T2Space N] {Ψ : M → X} {ν : M → N} {n : X → N}

/-- A point lies in the closure of the image of `(Ψ, ν)` exactly when its first co-ordinate lies
in the closure of the image of `Ψ` and its second is `n` of the first. -/
theorem mem_closure_range_graph_iff (hn : ContinuousOn n (closure (range Ψ)))
    (hν : ∀ x, ν x = n (Ψ x)) (p : X × N) :
    p ∈ closure (range fun x => (Ψ x, ν x)) ↔ p.1 ∈ closure (range Ψ) ∧ p.2 = n p.1 := by
  have hrange : (range fun x => (Ψ x, ν x)) = (fun γ => (γ, n γ)) '' range Ψ := by
    rw [← range_comp]
    exact congrArg range (funext fun x => by simp [hν])
  constructor
  · intro hp
    have hcl : IsClosed
        (Prod.fst ⁻¹' closure (range Ψ) ∩ (fun q : X × N => (q.2, n q.1)) ⁻¹' diagonal N) :=
      ContinuousOn.preimage_isClosed_of_isClosed
        (continuousOn_snd.prodMk (hn.comp continuousOn_fst fun _ hq => hq))
        (isClosed_closure.preimage continuous_fst) isClosed_diagonal
    have hp' := closure_minimal (s := range fun x => (Ψ x, ν x)) ?_ hcl hp
    · exact ⟨hp'.1, hp'.2⟩
    rintro _ ⟨x, rfl⟩
    exact ⟨subset_closure (mem_range_self x), hν x⟩
  · rintro ⟨h₁, h₂⟩
    have h := ContinuousOn.image_closure (f := fun γ => (γ, n γ)) (s := range Ψ)
      (continuousOn_id.prodMk hn)
    rw [hrange]
    exact h ⟨p.1, h₁, Prod.ext rfl h₂.symm⟩

/-- **The closure of a graph over a dense set.** The closure of the image of `(Ψ, ν)` is the graph
of `n` over the closure of the image of `Ψ`. -/
theorem closure_range_graph_eq (hn : ContinuousOn n (closure (range Ψ)))
    (hν : ∀ x, ν x = n (Ψ x)) :
    closure (range fun x => (Ψ x, ν x)) = (fun γ => (γ, n γ)) '' closure (range Ψ) := by
  ext p
  rw [mem_closure_range_graph_iff hn hν]
  constructor
  · rintro ⟨h₁, h₂⟩
    exact ⟨p.1, h₁, Prod.ext rfl h₂.symm⟩
  · rintro ⟨γ, hγ, rfl⟩
    exact ⟨hγ, rfl⟩

/-- **The projection is a homeomorphism**, with inverse `γ ↦ (γ, n γ)`. -/
noncomputable def graphHomeomorph (hn : ContinuousOn n (closure (range Ψ)))
    (hν : ∀ x, ν x = n (Ψ x)) :
    closure (range fun x => (Ψ x, ν x)) ≃ₜ closure (range Ψ) where
  toFun p := ⟨p.1.1, ((mem_closure_range_graph_iff hn hν p.1).1 p.2).1⟩
  invFun γ := ⟨(γ.1, n γ.1), (mem_closure_range_graph_iff hn hν _).2 ⟨γ.2, rfl⟩⟩
  left_inv p := by
    obtain ⟨⟨γ, z⟩, hp⟩ := p
    have h := ((mem_closure_range_graph_iff hn hν _).1 hp).2
    simp only at h
    subst h
    rfl
  right_inv _ := rfl
  continuous_toFun := (continuous_fst.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := (continuous_subtype_val.prodMk
    (hn.comp_continuous continuous_subtype_val fun γ => γ.2)).subtype_mk _

@[simp]
theorem graphHomeomorph_apply (hn : ContinuousOn n (closure (range Ψ))) (hν : ∀ x, ν x = n (Ψ x))
    (p : closure (range fun x => (Ψ x, ν x))) : (graphHomeomorph hn hν p : X) = p.1.1 :=
  rfl

@[simp]
theorem graphHomeomorph_symm_apply (hn : ContinuousOn n (closure (range Ψ)))
    (hν : ∀ x, ν x = n (Ψ x)) (γ : closure (range Ψ)) :
    ((graphHomeomorph hn hν).symm γ : X × N) = (γ.1, n γ.1) :=
  rfl

omit [T2Space N] in
/-- If `Ψ` is an embedding, so is `(Ψ, ν)`. -/
theorem isEmbedding_graph [TopologicalSpace M] (hn : ContinuousOn n (closure (range Ψ)))
    (hν : ∀ x, ν x = n (Ψ x))
    (hΨ : IsEmbedding Ψ) : IsEmbedding fun x => (Ψ x, ν x) := by
  have hν' : Continuous ν := by
    rw [funext hν]
    exact hn.comp_continuous hΨ.continuous fun x => subset_closure (mem_range_self x)
  exact IsEmbedding.of_comp (hΨ.continuous.prodMk hν') continuous_fst hΨ

/-- The image of `(Ψ, ν)` is the part of the closure lying over the image of `Ψ`. -/
theorem range_graph_eq (hn : ContinuousOn n (closure (range Ψ))) (hν : ∀ x, ν x = n (Ψ x)) :
    (range fun x => (Ψ x, ν x)) =
      closure (range fun x => (Ψ x, ν x)) ∩ Prod.fst ⁻¹' range Ψ := by
  ext ⟨γ, z⟩
  constructor
  · rintro ⟨x, hx⟩
    exact ⟨hx ▸ subset_closure (mem_range_self x), ⟨x, congrArg Prod.fst hx⟩⟩
  · rintro ⟨hp, x, hx⟩
    have h := ((mem_closure_range_graph_iff hn hν _).1 hp).2
    simp only at hx h
    exact ⟨x, Prod.ext hx (by simp only; rw [hν, hx, h])⟩

end Topology
