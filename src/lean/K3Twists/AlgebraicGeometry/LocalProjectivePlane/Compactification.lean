/-
Copyright (c) 2026 Chris Dare. All rights reserved.
Released under the MIT license.
-/
import K3Twists.AlgebraicGeometry.LocalProjectivePlane.Hypotheses
import K3Twists.CategoryTheory.Triangulated.StabilityCondition.StableNormGraph

/-!
# The compactification of the stability manifold of the local projective plane

Let `M = Stab†(D₀)/ℂ` for the local projective plane (`LocalPlaneHypotheses`), let
`G = G₋₁ ⊕ G₀ ⊕ G₁` be the generator, and mark the `Γ₁(3)`-translates of one skyscraper sheaf
`k(z₀)` and of the three summands `G_j`, together with the three simple objects of every quivery
heart (`LocalPlaneHypotheses.marked`). Let `Ψ = (p, W, ν)` be the normalized masses of the
marked objects, the central charge up to rotation and the stable norm
(`PlaneStableNormGraph`, a `StableNormGraphHypotheses` for this marking whose stability
conditions and autoequivalences are those of `LocalPlaneHypotheses`).

* `LocalPlaneHypotheses.countable_markIndex`: the marked objects are countably many: `Γ₁(3)` is
  countable, since `A : Γ₁(3) → SL₂(ℤ)` is injective, and there are countably many quivery
  hearts.
* `StableNormGraphHypotheses.compactification`: for any countable marking, as soon as `Ψ` is
  injective and the superlevel sets `K_ε = {x | ε ≤ c(Ψ x)}` are compact, `Ψ` is a
  homeomorphism of `M` onto the open dense locus of the closure `Γ^ν` of its image where `ν` is a
  norm, `Γ^ν` is a metrizable compactification of `M`, its boundary is the locus where `ν` has a
  nonzero kernel, and the action of the autoequivalences extends to `Γ^ν`.
* `PlaneStableNormGraph.compactification`: **the compactification theorem for the local
  projective plane**, from the injectivity of `Ψ` and the compactness of the sets `K_ε`.

The injectivity of `Ψ` (separation by the marked skyscraper sheaf on the translates of the
geometric chamber and by the simple objects of the quivery hearts elsewhere) and the compactness
of `K_ε` (properness, from the bound on the chambers) are the two hypotheses of the theorem:
this library does not construct the stable norm, so neither can be proved here yet.

## Tags

local projective plane, compactification, stable norm, quivery heart
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated Set Topology
open CategoryTheory.Triangulated
open scoped MatrixGroups

namespace CategoryTheory.Triangulated.StableNormGraphHypotheses

variable {C : Type*} [Category C] [HasZeroObject C] [HasShift C ℤ]
  [Preadditive C] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]
  {Λ : Type*} [AddCommGroup Λ] {v : K₀ C →+ Λ}
  {Stab : Type*} [PseudoMetricSpace Stab] {Γ : Type*} [Group Γ] [MulAction Γ Stab]
  {I : StabilitySpaceHypotheses C v Stab Γ} {G : C} {Mark : Type*} {marked : Mark → C}
  {M Y : Type*} [TopologicalSpace M] [MulAction Γ M] [TopologicalSpace Y] [T2Space Y]

/-- **The compactification theorem for a countable marking.** If the marked objects are
countably many, `Ψ` is injective and the superlevel sets `K_ε` are compact, then:

1. `Ψ` is a homeomorphism of `M` onto its image;
2. the image is the locus of the closure `Γ^ν` where `ν` is a norm (has no kernel);
3. `Ψ` is an open embedding of `M` into `Γ^ν` with dense image;
4. the boundary `Γ^ν \ Ψ(M)` is the locus where `ν` has a nonzero kernel;
5. `Γ^ν` is compact and metrizable;
6. `Ψ` is equivariant, and the action of the autoequivalences preserves `Γ^ν`. -/
theorem compactification (F : StableNormGraphHypotheses I G marked M Y) [Countable Mark]
    (hinj : Function.Injective F.Ψ) (hK : ∀ ε > 0, IsCompact (F.superlevel ε)) :
    IsEmbedding F.Ψ ∧
      range F.Ψ = closure (range F.Ψ) ∩ {y | ¬F.HasKernel y} ∧
      (IsOpenEmbedding (closureCorestrict F.Ψ) ∧ DenseRange (closureCorestrict F.Ψ)) ∧
      closure (range F.Ψ) \ range F.Ψ = closure (range F.Ψ) ∩ {y | F.HasKernel y} ∧
      (IsCompact (closure (range F.Ψ)) ∧
        TopologicalSpace.MetrizableSpace (closure (range F.Ψ))) ∧
      ∀ g : Γ, (∀ x, F.Ψ (g • x) = F.act g (F.Ψ x)) ∧
        MapsTo (F.act g) (closure (range F.Ψ)) (closure (range F.Ψ)) := by
  obtain ⟨h₁, h₂, -⟩ := F.isOpenEmbedding_closureCorestrict hinj hK
  exact ⟨F.isEmbedding_Ψ hinj hK, F.range_Ψ_eq hinj hK, ⟨h₁, h₂⟩, F.boundary_eq hinj hK,
    ⟨F.isCompact_graph, F.metrizableSpace_closure ‹_›⟩,
    fun g => ⟨F.Ψ_smul g, F.mapsTo_act_closure g⟩⟩

end CategoryTheory.Triangulated.StableNormGraphHypotheses

namespace LocalProjectivePlane

variable {C : Type*} [Category C] [HasZeroObject C] [HasShift C ℤ]
  [Preadditive C] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]
  {v : K₀ C →+ PlaneClass} {Γ : Type*} [Group Γ] {Aut : Type*}

namespace LocalPlaneHypotheses

section Marked

variable {Stab : Type*} [TopologicalSpace Stab] [MulAction Γ Stab]
  (H : LocalPlaneHypotheses C v Stab Γ Aut)

/-- The index set of the marked objects: `(Φ, none)` for `Φ k(z₀)`, `(Φ, some j)` for
`Φ G_{j-1}`, and `(S, j)` for the simple object `S_j` of a quivery heart `S`. -/
abbrev MarkIndex : Type _ := (Γ × Option (Fin 3)) ⊕ (H.quivery × Fin 3)

/-- **The marked objects**: the `Γ₁(3)`-translates of the skyscraper sheaf `k(z₀)` and of the
summands `G₋₁, G₀, G₁` of the generator, and the simple objects of the quivery hearts. -/
def marked (z₀ : H.Pt) : H.MarkIndex → C
  | Sum.inl (g, none) => (H.tri g).e.functor.obj (H.skyscraper z₀)
  | Sum.inl (g, some j) => (H.tri g).e.functor.obj (H.G ((j : ℤ) - 1))
  | Sum.inr (S, j) => S.1 j

include H in
/-- `Γ₁(3)` is countable: it embeds in `SL₂(ℤ)` by its action on `(r, d)`. -/
theorem countable_group : Countable Γ := by
  have : Countable (Matrix (Fin 2) (Fin 2) ℤ) := inferInstanceAs (Countable (Fin 2 → Fin 2 → ℤ))
  have : Countable SL(2, ℤ) := Subtype.countable
  exact H.A_injective.countable

/-- **The marked objects are countably many.** -/
theorem countable_markIndex : Countable H.MarkIndex := by
  have := H.countable_group
  have := H.quivery_countable.to_subtype
  infer_instance

end Marked

end LocalPlaneHypotheses

variable {Stab : Type*} [PseudoMetricSpace Stab] [MulAction Γ Stab]

/-- **The stable-norm graph of the local projective plane.** A `StableNormGraphHypotheses` for
the generator `G₋₁ ⊕ G₀ ⊕ G₁` and the marking `LocalPlaneHypotheses.marked`, over a space of
stability conditions whose prestability conditions and autoequivalences are those of the local
projective plane. -/
structure PlaneStableNormGraph (H : LocalPlaneHypotheses C v Stab Γ Aut)
    (I : StabilitySpaceHypotheses C v Stab Γ) (z₀ : H.Pt) (M Y : Type*) [TopologicalSpace M]
    [MulAction Γ M] [TopologicalSpace Y] [T2Space Y] extends
    StableNormGraphHypotheses I (H.G (-1) ⊞ H.G 0 ⊞ H.G 1) (H.marked z₀) M Y where
  /-- The prestability conditions are those of the local projective plane. -/
  cond_eq : ∀ σ : Stab, I.cond σ = H.cond σ
  /-- The autoequivalences are those of `Γ₁(3)`. -/
  tri_eq : ∀ g : Γ, I.tri g = H.tri g

namespace PlaneStableNormGraph

variable {H : LocalPlaneHypotheses C v Stab Γ Aut} {I : StabilitySpaceHypotheses C v Stab Γ}
  {z₀ : H.Pt} {M Y : Type*} [TopologicalSpace M] [MulAction Γ M] [TopologicalSpace Y]
  [T2Space Y] (F : PlaneStableNormGraph H I z₀ M Y)

/-- **The compactification theorem for the local projective plane.** If `Ψ = (p, W, ν)` is
injective on `M = Stab†(D₀)/ℂ` and the superlevel sets `K_ε` are compact, then `Ψ` is a
homeomorphism of `M` onto the open dense locus of `Γ^ν` where `ν` is a norm; `Γ^ν` is a compact
metrizable space, its boundary is the locus where `ν` has a nonzero kernel, and the action of
`Γ₁(3)` extends to `Γ^ν`. -/
theorem compactification (hinj : Function.Injective F.Ψ)
    (hK : ∀ ε > 0, IsCompact (F.superlevel ε)) :
    IsEmbedding F.Ψ ∧
      range F.Ψ = closure (range F.Ψ) ∩ {y | ¬F.HasKernel y} ∧
      (IsOpenEmbedding (closureCorestrict F.Ψ) ∧ DenseRange (closureCorestrict F.Ψ)) ∧
      closure (range F.Ψ) \ range F.Ψ = closure (range F.Ψ) ∩ {y | F.HasKernel y} ∧
      (IsCompact (closure (range F.Ψ)) ∧
        TopologicalSpace.MetrizableSpace (closure (range F.Ψ))) ∧
      ∀ g : Γ, (∀ x, F.Ψ (g • x) = F.act g (F.Ψ x)) ∧
        MapsTo (F.act g) (closure (range F.Ψ)) (closure (range F.Ψ)) :=
  have := H.countable_markIndex
  F.toStableNormGraphHypotheses.compactification hinj hK

end PlaneStableNormGraph

end LocalProjectivePlane
