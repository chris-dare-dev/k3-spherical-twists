/-
Copyright (c) 2026 Chris Dare. All rights reserved.
Released under the MIT license.
-/
import K3Twists.AlgebraicGeometry.Surface.K3.PicardRankOne.Puncture
import K3Twists.AlgebraicGeometry.Surface.K3.PicardRankOne.SlitDomain

/-!
# Sheets over the slit domain

Lifting the inclusion of a simply connected open subspace from each point in one
fibre gives a product decomposition of its full inverse image. In particular every
cover of the punctured upper half-plane splits over the geometric slit domain.
-/

open Set Topology UpperHalfPlane

namespace IsCoveringMap

variable {A E X : Type*} [TopologicalSpace A] [TopologicalSpace E] [TopologicalSpace X]
  [SimplyConnectedSpace A] [LocallyPathConnectedSpace A] {p : E → X}

/-- Trivialization over a simply connected open subspace. The sheet indexed by a
point of the reference fibre passes through that point. -/
theorem exists_sheetProduct_of_openEmbedding (hp : IsCoveringMap p) (i : C(A, X))
    (hi : IsOpenEmbedding i) {V : Set X} (hV : range i = V) (a : A) :
    ∃ H : A × (p ⁻¹' {i a}) ≃ₜ (p ⁻¹' V),
      (∀ x b, p (H (x, b)).val = i x) ∧ (∀ b, (H (a, b)).val = b.val) := by
  let : DiscreteTopology (p ⁻¹' {i a}) := (hp (i a)).1
  have lifts (b : p ⁻¹' {i a}) := (hp.existsUnique_continuousMap_lifts i a b.val b.property).exists
  choose s hs using lifts
  have proj (b : p ⁻¹' {i a}) (x : A) : p (s b x) = i x := congrFun (hs b).2 x
  let f (q : A × (p ⁻¹' {i a})) : p ⁻¹' V := ⟨s q.2 q.1, by
    change p (s q.2 q.1) ∈ V
    rw [proj, ← hV]
    exact mem_range_self q.1⟩
  have hc : Continuous f := continuous_prod_of_discrete_right.mpr fun b ↦
    (s b).continuous.subtype_mk _
  have hopen (b : p ⁻¹' {i a}) : IsOpenMap (fun x ↦ f (x, b)) := by
    apply IsOpenMap.codRestrict
    exact (hp.isLocalHomeomorph.isOpenEmbedding_of_comp ((hs b).2 ▸ hi) (s b).continuous).isOpenMap
  have hfopen : IsOpenMap f := by
    intro U hU
    have heq : f '' U = ⋃ b, (fun x ↦ f (x, b)) '' ((fun x ↦ (x, b)) ⁻¹' U) := by
      ext e
      constructor
      · rintro ⟨⟨x, b⟩, hx, rfl⟩
        exact mem_iUnion.mpr ⟨b, x, hx, rfl⟩
      · rintro h
        obtain ⟨b, x, hx, rfl⟩ := mem_iUnion.mp h
        exact ⟨(x, b), hx, rfl⟩
    rw [heq]
    exact isOpen_iUnion fun b ↦ hopen b _ (hU.preimage (continuous_id.prodMk continuous_const))
  have hinj : Function.Injective f := by
    rintro ⟨x, b⟩ ⟨y, c⟩ he
    have he' : s b x = s c y := congrArg Subtype.val he
    have hxy := hi.injective ((proj b x).symm.trans ((congrArg p he').trans (proj c y)))
    subst y
    have hsc := hp.eq_of_comp_eq (s b).continuous (s c).continuous
      ((hs b).2.trans (hs c).2.symm) x he'
    exact Prod.ext rfl (Subtype.ext ((hs b).1.symm.trans ((congrFun hsc a).trans (hs c).1)))
  have hsurj : Function.Surjective f := by
    intro e
    have : p e.val ∈ range i := hV.symm ▸ e.property
    obtain ⟨x, hx⟩ := this
    obtain ⟨t, ht, _⟩ := hp.existsUnique_continuousMap_lifts i x e.val hx.symm
    let b : p ⁻¹' {i a} := ⟨t a, congrFun ht.2 a⟩
    have hst := hp.eq_of_comp_eq (s b).continuous t.continuous ((hs b).2.trans ht.2.symm) a (hs b).1
    exact ⟨(x, b), Subtype.ext ((congrFun hst x).trans ht.1)⟩
  exact ⟨(Equiv.ofBijective f ⟨hinj, hsurj⟩).toHomeomorphOfContinuousOpen hc hfopen,
    fun x b ↦ proj b x, fun b ↦ (hs b).1⟩

end IsCoveringMap

namespace AlgebraicGeometry.K3.PicardRankOne

/-- The slit domain is contained in the punctured upper half-plane. -/
theorem slitDomain_subset_holeComplement (d : ℤ) : slitDomain d ⊆ holeComplement d := by
  intro z hz δ hδ hr he
  exact mem_slitDomain_iff.mp hz δ ⟨hδ, hr, congrArg UpperHalfPlane.re he,
    (congrArg UpperHalfPlane.im he).le⟩

/-- The inclusion of the base of the geometric sheet in the punctured upper half-plane. -/
def slitInclusion (d : ℤ) : C(slitDomain d, holeComplement d) :=
  ⟨Set.inclusion (slitDomain_subset_holeComplement d), continuous_inclusion _⟩

/-- Every sheet above the slit
domain is indexed by its point over any chosen base point. -/
theorem exists_slitCover_sheetProduct {d : ℤ} (hd : 0 < d) {E : Type*} [TopologicalSpace E]
    {p : E → holeComplement d} (hp : IsCoveringMap p) (a : slitDomain d) :
    ∃ H : (slitDomain d) × (p ⁻¹' {slitInclusion d a}) ≃ₜ (p ⁻¹' (Subtype.val ⁻¹' slitDomain d)),
      (∀ x b, p (H (x, b)).val = slitInclusion d x) ∧ (∀ b, (H (a, b)).val = b.val) := by
  let := contractibleSpace_slitDomain hd
  let := (isOpen_slitDomain hd).locallyPathConnectedSpace
  apply hp.exists_sheetProduct_of_openEmbedding (slitInclusion d) _ _ a
  · refine ⟨.inclusion (slitDomain_subset_holeComplement d), ?_⟩
    change IsOpen (range (Set.inclusion (slitDomain_subset_holeComplement d)))
    rw [range_inclusion]
    exact (isOpen_slitDomain hd).preimage (show Continuous ((↑) : holeComplement d → ℍ) from
      continuous_subtype_val)
  · exact range_inclusion (slitDomain_subset_holeComplement d)

end AlgebraicGeometry.K3.PicardRankOne
