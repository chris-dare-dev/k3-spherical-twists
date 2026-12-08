/-
Copyright (c) 2026 Chris Dare. All rights reserved.
Released under the MIT license.
-/
import K3Twists.AlgebraicGeometry.Surface.K3.PicardRankOne.Puncture
import K3Twists.AlgebraicGeometry.Surface.K3.PicardRankOne.SlitDomain

/-!
# Visibility in a cover of the rank-one period plane

A clear segment in the projective chart sees exactly one marked puncture in any covering
of the complement of the root holes. An upward ray sees a marked cusp precisely when it
starts outside the cuts.
-/

noncomputable section

open Set UpperHalfPlane MukaiVector

namespace AlgebraicGeometry.K3.PicardRankOne

variable {d : ℤ} {E : Type*} [TopologicalSpace E]

private theorem chart_hole (hd : 0 < d) {δ : MukaiVector ℤ} (hδ : IsRoot d δ) (hr : 0 < δ.r) :
    projectiveModel (hole d δ.toReal) = puncture d δ :=
  projectiveModel_hole (by exact_mod_cast hd) (isRoot_toReal.2 hδ) (by simpa using hr.ne')

/-- A root obstructs the sight ray exactly when its chart point obstructs the segment. -/
theorem sightRay_in_complement_iff_segmentClear (hd : 0 < d) (z : holeComplement d)
    {δ : MukaiVector ℤ} (hδ : IsRoot d δ) (hr : 0 < δ.r) :
    (∀ t, sightRay z.val (hole d δ.toReal) t ∈ holeComplement d) ↔
      SegmentClear d (projectiveModel z.val) δ := by
  have hz := z.property δ hδ hr
  have hmem (u : ℍ) :
      (∃ t, sightRay z.val (hole d δ.toReal) t = u) ↔
        u ≠ hole d δ.toReal ∧ dist z.val u + dist u (hole d δ.toReal) =
          dist z.val (hole d δ.toReal) := by
    rw [← mem_image_sightPath_iff hz, ← range_coe_sightRay]
    exact exists_congr fun _ => UpperHalfPlane.coe_injective.eq_iff.symm
  constructor
  · intro h ε hε hεr hseg
    by_contra hne
    have hholes : hole d ε.toReal ≠ hole d δ.toReal := fun he =>
      hne (eq_of_re_hole_eq hd hε hδ hεr hr (congrArg UpperHalfPlane.re he))
    rw [← chart_hole hd hε hεr, ← chart_hole hd hδ hr, ← dist_add_dist_eq_iff] at hseg
    obtain ⟨t, ht⟩ := (hmem _).mpr ⟨hholes, hseg⟩
    exact h t ε hε hεr ht
  · intro h t ε hε hεr ht
    obtain ⟨hne, hdist⟩ := (hmem _).mp ⟨t, ht⟩
    rw [dist_add_dist_eq_iff, chart_hole hd hε hεr, chart_hole hd hδ hr] at hdist
    exact hne (congrArg (fun v : MukaiVector ℤ => hole d v.toReal) (h ε hε hεr hdist))

/-- In an actual cover the numerical segment test is equivalent to seeing a unique puncture
over the target hole. -/
theorem existsUnique_visiblePuncture_iff_segmentClear {p : E → holeComplement d}
    (hp : IsCoveringMap p) (hd : 0 < d) (e : E) {δ : MukaiVector ℤ} (hδ : IsRoot d δ)
    (hr : 0 < δ.r) {r : ℝ} (hpos : 0 < r) :
    (∃! c : Puncture p (hole d δ.toReal) r, VisiblePuncture e c) ↔
      SegmentClear d (projectiveModel (p e).val) δ := by
  rw [← sightRay_in_complement_iff_segmentClear hd (p e) hδ hr]
  exact ⟨fun ⟨_, hc, _⟩ => hc.1,
    existsUnique_visiblePuncture hp e (hole_notMem_holeComplement hδ hr) hpos⟩

/-- The upward ray from a point misses every hole exactly off the vertical cuts. -/
theorem infinityRay_in_complement_iff (z : ℍ) :
    (∀ t, infinityRay z t ∈ holeComplement d) ↔ z ∈ slitDomain d := by
  rw [mem_slitDomain_iff]
  constructor
  · intro hall δ hc
    obtain ⟨hδ, hr, hre, him⟩ := hc
    apply hall ((hole d δ.toReal).im - z.im) δ hδ hr
    apply UpperHalfPlane.ext_re_im
    · exact hre
    change z.im + max ((hole d δ.toReal).im - z.im) 0 = _
    rw [max_eq_left (sub_nonneg.mpr him)]
    ring
  · intro hz t δ hδ hr he
    apply hz δ
    have him := congrArg UpperHalfPlane.im he
    change z.im + max t 0 = _ at him
    have hre := congrArg UpperHalfPlane.re he
    exact ⟨hδ, hr, hre, by linarith [le_max_right t 0]⟩

/-- A point lies over the slit domain exactly when it sees a unique cusp over infinity. -/
theorem existsUnique_visibleCuspAtInfinity_iff {p : E → holeComplement d}
    (hp : IsCoveringMap p) (e : E) :
    (∃! c : CuspAtInfinity p, VisibleCuspAtInfinity e c) ↔ (p e).val ∈ slitDomain d := by
  rw [← infinityRay_in_complement_iff]
  exact ⟨fun ⟨_, hc, _⟩ => hc.1, existsUnique_visibleCuspAtInfinity hp e⟩

end AlgebraicGeometry.K3.PicardRankOne
