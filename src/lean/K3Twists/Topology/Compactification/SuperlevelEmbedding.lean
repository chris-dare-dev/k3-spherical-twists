/-
Copyright (c) 2026 Chris Dare. All rights reserved.
Released under the MIT license.
-/
import Mathlib.Topology.Separation.Hausdorff
import Mathlib.Topology.Maps.Basic
import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Embeddings with compact superlevel sets

Let `Ψ : M → Y` be a continuous injective map to a Hausdorff space and `c : Y → ℝ` a continuous
function which is positive on the image of `Ψ`. Suppose that for every `ε > 0` the set
`K_ε = {x | ε ≤ c (Ψ x)}` is compact. Then `Ψ` is a homeomorphism of `M` onto the part of the
closure of its image where `c > 0`, and this part is open and dense in the closure.

This is the topological core of a compactification by normalized co-ordinates: `M` is a space
of stability conditions modulo `ℂ`, `Ψ` records normalized masses, the central charge and a
seminorm, and `c` is the least value of the seminorm on a unit sphere, which is positive exactly
where the seminorm is a norm. Nothing here depends on that reading.

## Main results

* `Topology.isClosedMap_codRestrict_of_isCompact_superlevel`: `Ψ` is a closed map into the
  open set `{c > 0}`.
* `Topology.isEmbedding_of_isCompact_superlevel`: `Ψ` is an embedding.
* `Topology.range_eq_closure_inter_of_isCompact_superlevel`: the image is
  `closure (range Ψ) ∩ {c > 0}`.
* `Topology.closure_diff_range_of_isCompact_superlevel`: the boundary is
  `closure (range Ψ) ∩ {c ≤ 0}`.
* `Topology.isOpenEmbedding_closureCorestrict_of_isCompact_superlevel`: `Ψ` is an open
  embedding into the closure of its image, with dense range there.

## Tags

compactification, superlevel set, closed embedding
-/

open Set Topology

namespace Topology

variable {M Y : Type*} [TopologicalSpace M] [TopologicalSpace Y] [T2Space Y]
  {Ψ : M → Y} {c : Y → ℝ}

/-- `Ψ` with values in the open set `{c > 0}`. -/
def posCorestrict (Ψ : M → Y) (c : Y → ℝ) (hpos : ∀ x, 0 < c (Ψ x)) :
    M → {y : Y // 0 < c y} :=
  fun x => ⟨Ψ x, hpos x⟩

/-- **The closed-map step.** If the superlevel sets `{x | ε ≤ c (Ψ x)}`, `ε > 0`, are compact,
then `Ψ` is a closed map into `{c > 0}`: near a point `y` with `c y > 0` the image of a closed set
agrees with the image of its intersection with a compact superlevel set. -/
theorem isClosedMap_codRestrict_of_isCompact_superlevel (hΨ : Continuous Ψ) (hc : Continuous c)
    (hpos : ∀ x, 0 < c (Ψ x)) (hK : ∀ ε > 0, IsCompact {x | ε ≤ c (Ψ x)}) :
    IsClosedMap (posCorestrict Ψ c hpos) := by
  intro F hF
  refine isClosed_of_closure_subset fun y hy => ?_
  rw [closure_subtype] at hy
  have himg : Subtype.val '' (posCorestrict Ψ c hpos '' F) = Ψ '' F := by
    ext z; simp [posCorestrict]
  rw [himg] at hy
  set ε := c y / 2 with hε
  have hε0 : 0 < ε := half_pos y.2
  have hKF : IsCompact (F ∩ {x | ε ≤ c (Ψ x)}) := (hK ε hε0).inter_left hF
  have hclosed : IsClosed (Ψ '' (F ∩ {x | ε ≤ c (Ψ x)})) :=
    (hKF.image hΨ).isClosed
  have hopen : IsOpen {z : Y | ε < c z} := isOpen_lt continuous_const hc
  have hyε : (y : Y) ∈ {z : Y | ε < c z} := by
    change ε < c y; rw [hε]; linarith [y.2]
  have hsub : {z : Y | ε < c z} ∩ Ψ '' F ⊆ Ψ '' (F ∩ {x | ε ≤ c (Ψ x)}) := by
    rintro _ ⟨hz, x, hx, rfl⟩
    exact ⟨x, ⟨hx, (le_of_lt hz : ε ≤ c (Ψ x))⟩, rfl⟩
  have hmem : (y : Y) ∈ Ψ '' (F ∩ {x | ε ≤ c (Ψ x)}) :=
    hclosed.closure_subset_iff.mpr hsub (hopen.inter_closure ⟨hyε, hy⟩)
  obtain ⟨x, ⟨hxF, -⟩, hxy⟩ := hmem
  exact ⟨x, hxF, Subtype.ext hxy⟩

/-- `Ψ` is a closed embedding into the open set `{c > 0}`. -/
theorem isClosedEmbedding_codRestrict_of_isCompact_superlevel (hΨ : Continuous Ψ)
    (hinj : Function.Injective Ψ) (hc : Continuous c) (hpos : ∀ x, 0 < c (Ψ x))
    (hK : ∀ ε > 0, IsCompact {x | ε ≤ c (Ψ x)}) :
    IsClosedEmbedding (posCorestrict Ψ c hpos) :=
  .of_continuous_injective_isClosedMap (hΨ.subtype_mk _)
    (fun _ _ h => hinj (congrArg Subtype.val h))
    (isClosedMap_codRestrict_of_isCompact_superlevel hΨ hc hpos hK)

/-- **`Ψ` is an embedding**: a homeomorphism onto its image. -/
theorem isEmbedding_of_isCompact_superlevel (hΨ : Continuous Ψ) (hinj : Function.Injective Ψ)
    (hc : Continuous c) (hpos : ∀ x, 0 < c (Ψ x)) (hK : ∀ ε > 0, IsCompact {x | ε ≤ c (Ψ x)}) :
    IsEmbedding Ψ :=
  IsEmbedding.subtypeVal.comp
    (isClosedEmbedding_codRestrict_of_isCompact_superlevel hΨ hinj hc hpos hK).isEmbedding

/-- **The image is the locus `c > 0` of its closure.** -/
theorem range_eq_closure_inter_of_isCompact_superlevel (hΨ : Continuous Ψ)
    (hinj : Function.Injective Ψ) (hc : Continuous c) (hpos : ∀ x, 0 < c (Ψ x))
    (hK : ∀ ε > 0, IsCompact {x | ε ≤ c (Ψ x)}) :
    range Ψ = closure (range Ψ) ∩ {y | 0 < c y} := by
  refine Subset.antisymm (fun y hy => ⟨subset_closure hy, ?_⟩) ?_
  · obtain ⟨x, rfl⟩ := hy; exact hpos x
  rintro y ⟨hy, hcy⟩
  have hE := isClosedEmbedding_codRestrict_of_isCompact_superlevel hΨ hinj hc hpos hK
  have hrange : Subtype.val '' range (posCorestrict Ψ c hpos) = range Ψ := by
    ext z; simp [posCorestrict]
  have : (⟨y, hcy⟩ : {y : Y // 0 < c y}) ∈ closure (range (posCorestrict Ψ c hpos)) := by
    rw [closure_subtype, hrange]; exact hy
  rw [hE.isClosed_range.closure_eq] at this
  obtain ⟨x, hx⟩ := this
  exact ⟨x, congrArg Subtype.val hx⟩

/-- **The boundary**: the points of the closure of the image which are not in the image are
those with `c ≤ 0`. -/
theorem closure_diff_range_of_isCompact_superlevel (hΨ : Continuous Ψ)
    (hinj : Function.Injective Ψ) (hc : Continuous c) (hpos : ∀ x, 0 < c (Ψ x))
    (hK : ∀ ε > 0, IsCompact {x | ε ≤ c (Ψ x)}) :
    closure (range Ψ) \ range Ψ = closure (range Ψ) ∩ {y | c y ≤ 0} := by
  have hR := Set.ext_iff.mp (range_eq_closure_inter_of_isCompact_superlevel hΨ hinj hc hpos hK)
  ext y
  constructor
  · rintro ⟨hy, hyR⟩
    exact ⟨hy, (not_lt.mp fun h => hyR ((hR y).mpr ⟨hy, h⟩) : c y ≤ 0)⟩
  · rintro ⟨hy, hcy⟩
    refine ⟨hy, fun hyR => ?_⟩
    have h2 : 0 < c y := ((hR y).mp hyR).2
    have h3 : c y ≤ 0 := hcy
    linarith

/-- `Ψ` with values in the closure of its image. -/
def closureCorestrict (Ψ : M → Y) : M → closure (range Ψ) :=
  fun x => ⟨Ψ x, subset_closure (mem_range_self x)⟩

/-- **The compactification statement.** `Ψ` is an open embedding into the closure of its image,
with dense range, and its image there is the locus `c > 0`. -/
theorem isOpenEmbedding_closureCorestrict_of_isCompact_superlevel (hΨ : Continuous Ψ)
    (hinj : Function.Injective Ψ) (hc : Continuous c) (hpos : ∀ x, 0 < c (Ψ x))
    (hK : ∀ ε > 0, IsCompact {x | ε ≤ c (Ψ x)}) :
    IsOpenEmbedding (closureCorestrict Ψ) ∧ DenseRange (closureCorestrict Ψ) ∧
      range (closureCorestrict Ψ) = {y : closure (range Ψ) | 0 < c y} := by
  have hR := Set.ext_iff.mp (range_eq_closure_inter_of_isCompact_superlevel hΨ hinj hc hpos hK)
  have hrange : range (closureCorestrict Ψ) = {y : closure (range Ψ) | 0 < c y} := by
    ext ⟨y, hy⟩
    simp only [mem_range, closureCorestrict, Subtype.mk.injEq, mem_ofPred_eq]
    exact ⟨fun ⟨x, hx⟩ => hx ▸ hpos x, fun h => (hR y).mpr ⟨hy, h⟩⟩
  have hemb : IsEmbedding (closureCorestrict Ψ) :=
    (isEmbedding_of_isCompact_superlevel hΨ hinj hc hpos hK).codRestrict _ _
  refine ⟨⟨hemb, ?_⟩, ?_, hrange⟩
  · rw [hrange]; exact isOpen_lt continuous_const (hc.comp continuous_subtype_val)
  · rw [DenseRange, dense_iff_closure_eq]
    ext ⟨y, hy⟩
    simp only [mem_univ, iff_true]
    rw [closure_subtype]
    have : Subtype.val '' range (closureCorestrict Ψ) = range Ψ := by
      ext z; simp [closureCorestrict]
    rw [this]; exact hy

end Topology
