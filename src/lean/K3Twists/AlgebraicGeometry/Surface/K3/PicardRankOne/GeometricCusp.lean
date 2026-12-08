/-
Copyright (c) 2026 Chris Dare. All rights reserved.
Released under the MIT license.
-/
import K3Twists.AlgebraicGeometry.Surface.K3.PicardRankOne.VisibleSegment
import K3Twists.AlgebraicGeometry.Surface.K3.PicardRankOne.SlitCover

/-!
# The cusp visible from a slit sheet

A vertical ray from a slit sheet stays on the sheet and eventually enters the high
horoball. The discrete sheet coordinate is constant on every component above that
horoball, so distinct sheets see distinct cusps.
-/

open Set Filter Topology UpperHalfPlane

namespace AlgebraicGeometry.K3.PicardRankOne

variable {d : ℤ} {E : Type*} [TopologicalSpace E] {p : E → holeComplement d}

theorem infinityRegion_subset_slitDomain (hd : 0 < d) :
    infinityRegion d ⊆ Subtype.val ⁻¹' slitDomain d := by
  intro z hz
  exact mem_slitDomain_iff.mpr fun δ hcut ↦
    Set.disjoint_left.mp (rootCut_disjoint_horoball hd δ) hcut hz

theorem infinityRay_mem_slitDomain {z : ℍ} (hz : z ∈ slitDomain d) (t : ℝ) :
    infinityRay z t ∈ slitDomain d := by
  apply mem_slitDomain_iff.mpr
  rintro δ ⟨hδ, hr, hre, him⟩
  change z.im + max t 0 ≤ _ at him
  exact mem_slitDomain_iff.mp hz δ
    ⟨hδ, hr, hre, (le_add_of_nonneg_right (le_max_right t 0)).trans him⟩

/-- In any sheet trivialization of the slit domain, the cusps over infinity correspond
bijectively to sheets. Each one's visibility locus is the whole corresponding sheet. -/
theorem exists_equiv_sheet_visibleCusp (hd : 0 < d) (hp : IsCoveringMap p) (a : slitDomain d)
    (H : (slitDomain d) × (p ⁻¹' {slitInclusion d a}) ≃ₜ (p ⁻¹' (Subtype.val ⁻¹' slitDomain d)))
    (hproj : ∀ x b, p (H (x, b)).val = slitInclusion d x) :
    ∃ m : (p ⁻¹' {slitInclusion d a}) ≃ CuspAtInfinity p, ∀ b e,
      VisibleCuspAtInfinity e (m b) ↔ e ∈ range (fun x ↦ (H (x, b)).val) := by
  let F := p ⁻¹' {slitInclusion d a}
  let := (hp (slitInclusion d a)).1
  let sectionAt (b : F) : C(slitDomain d, E) := ⟨fun x ↦ (H (x, b)).val,
    continuous_subtype_val.comp (H.continuous.comp (continuous_id.prodMk continuous_const))⟩
  let high : C(infinityRegion d, slitDomain d) :=
    ⟨fun z ↦ ⟨z.val.val, infinityRegion_subset_slitDomain hd z.property⟩,
      (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _⟩
  have hOver (b : F) (z : infinityRegion d) : p ((sectionAt b).comp high z) = z.val :=
    hproj _ _
  choose cusp hc _ using fun b : F ↦ existsUnique_cusp_contains_section hd _ (hOver b)
  have sees (b : F) (z : slitDomain d) : VisibleCuspAtInfinity (sectionAt b z) (cusp b) := by
    let γ : C(ℝ, slitDomain d) :=
      ⟨fun t ↦ ⟨infinityRay z.val t, infinityRay_mem_slitDomain z.property t⟩,
        (infinityRay z.val).continuous.subtype_mk _⟩
    unfold VisibleCuspAtInfinity
    change VisibleAlong (infinityRay (p (H (z, b)).val).val) (sectionAt b z) _
    rw [hproj]
    change VisibleAlong (infinityRay z.val) (sectionAt b z) _
    refine ⟨(infinityRay_in_complement_iff z.val).mpr z.property, (sectionAt b).comp γ, ?_, ?_, ?_⟩
    · exact congrArg (sectionAt b) (Subtype.ext (infinityRay_zero _))
    · exact funext fun t ↦ hproj (γ t) b
    · filter_upwards [eventually_infinityRay_high z.val (1 / Real.sqrt (d : ℝ))] with t ht
      exact hc b ⟨slitInclusion d (γ t), ht⟩
  let label : (p ⁻¹' infinityRegion d) → F := fun e ↦
    (H.symm ⟨e.val, infinityRegion_subset_slitDomain hd e.property⟩).2
  have hlabel : Continuous label :=
    continuous_snd.comp (H.symm.continuous.comp (continuous_subtype_val.subtype_mk _))
  let index := hlabel.connectedComponentsLift
  have idx (b : F) : index (cusp b) = b := by
    obtain ⟨z, hz⟩ := (isPathConnected_infinityRegion hd).nonempty
    obtain ⟨h, heq⟩ := hc b ⟨z, hz⟩
    rw [← heq]
    change (H.symm (H (high ⟨z, hz⟩, b))).2 = b
    rw [H.symm_apply_apply]
  have inj : Function.Injective cusp := fun b c he ↦
    (idx b).symm.trans ((congrArg index he).trans (idx c))
  have surj : Function.Surjective cusp := by
    intro c
    obtain ⟨z, hz⟩ := (isPathConnected_infinityRegion hd).nonempty
    obtain ⟨e, he, h, hmk⟩ := CoveringComponent.exists_contains_over hp
      (isPathConnected_infinityRegion hd) c ⟨z, hz⟩
    let ee : p ⁻¹' (Subtype.val ⁻¹' slitDomain d) := ⟨e, infinityRegion_subset_slitDomain hd h⟩
    obtain ⟨⟨x, b⟩, hxb⟩ := H.surjective ee
    have hxe : sectionAt b x = e := congrArg Subtype.val hxb
    have hx : x = high ⟨z, hz⟩ :=
      Subtype.ext (congrArg ((↑) : holeComplement d → ℍ)
        ((hproj x b).symm.trans ((congrArg p hxe).trans he)))
    obtain ⟨_, hmk'⟩ := hc b ⟨z, hz⟩
    have heq : ((sectionAt b).comp high) ⟨z, hz⟩ = e :=
      (congrArg (sectionAt b) hx).symm.trans hxe
    exact ⟨b, hmk'.symm.trans ((congrArg ConnectedComponents.mk (Subtype.ext heq)).trans hmk)⟩
  refine ⟨Equiv.ofBijective cusp ⟨inj, surj⟩, fun b e ↦ ⟨?_, ?_⟩⟩
  · intro hcusp
    have hz := (infinityRay_in_complement_iff (p e).val).mp hcusp.1
    let ee : p ⁻¹' (Subtype.val ⁻¹' slitDomain d) := ⟨e, hz⟩
    obtain ⟨⟨x, c⟩, hxc⟩ := H.surjective ee
    have he : sectionAt c x = e := congrArg Subtype.val hxc
    have hvis : VisibleCuspAtInfinity e (cusp c) := he ▸ sees c x
    have hun := (existsUnique_visibleCuspAtInfinity_iff hp e).mpr hz
    exact ⟨x, inj (hun.unique hvis hcusp) ▸ he⟩
  · rintro ⟨x, rfl⟩
    exact sees b x

/-- A chosen sheet section selects exactly one cusp whose visibility locus is its image. -/
theorem existsUnique_cusp_visible_iff_mem_sheet (hd : 0 < d) (hp : IsCoveringMap p)
    (s : C(slitDomain d, E)) (hs : ∀ x, p (s x) = slitInclusion d x) :
    ∃! c : CuspAtInfinity p, ∀ e, VisibleCuspAtInfinity e c ↔ e ∈ range s := by
  let := contractibleSpace_slitDomain hd
  obtain ⟨a⟩ := (inferInstance : Nonempty (slitDomain d))
  obtain ⟨H, hproj, ha⟩ := exists_slitCover_sheetProduct hd hp a
  obtain ⟨m, hm⟩ := exists_equiv_sheet_visibleCusp hd hp a H hproj
  let b : p ⁻¹' {slitInclusion d a} := ⟨s a, hs a⟩
  have heq : (fun x ↦ (H (x, b)).val) = s := hp.eq_of_comp_eq
    (continuous_subtype_val.comp (H.continuous.comp (continuous_id.prodMk continuous_const)))
    s.continuous (funext fun x ↦ (hproj x b).trans (hs x).symm) a (ha b)
  have hsees (e : E) : VisibleCuspAtInfinity e (m b) ↔ e ∈ range s := heq ▸ hm b e
  refine ⟨m b, hsees, fun c hc ↦ ?_⟩
  have hz : (p (s a)).val ∈ slitDomain d := hs a ▸ a.property
  exact ((existsUnique_visibleCuspAtInfinity_iff hp (s a)).mpr hz).unique
    ((hc _).mpr (mem_range_self a)) ((hsees _).mpr (mem_range_self a))

end AlgebraicGeometry.K3.PicardRankOne
