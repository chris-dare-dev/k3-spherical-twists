/-
Copyright (c) 2026 Chris Dare. All rights reserved.
Released under the MIT license.
-/
import K3Twists.AlgebraicGeometry.Surface.K3.PicardRankOne.GeometricSheet
import K3Twists.AlgebraicGeometry.Surface.K3.PicardRankOne.SlitDomain
import Mathlib.Data.Finset.Sort

/-!
# The cuts crossed by a geodesic on the geometric sheet

The open segment to a hole meets finitely many root cuts, in the order of their real
coordinates along the geodesic. The sign of every crossing is positive when the real
coordinate increases. A segment from the slit domain misses the target cut even in the
vertical case.
-/

noncomputable section

open Set UpperHalfPlane MukaiVector

namespace AlgebraicGeometry.K3.PicardRankOne

/-- The positive-rank integral roots indexing the cuts and the free deck basis. -/
abbrev PositiveRankRoot (d : ℤ) := {δ : MukaiVector ℤ // IsRoot d δ ∧ 0 < δ.r}

/-- The labels of those cuts that meet the metric geodesic with both endpoints removed. -/
def openSegmentCuts (d : ℤ) (z w : ℍ) : Set (PositiveRankRoot d) :=
  {δ | ∃ u ∈ rootCut d δ.val, u ≠ z ∧ u ≠ w ∧ dist z u + dist u w = dist z w}

/-- Only finitely many cuts meet the open segment. -/
theorem finite_openSegmentCuts {d : ℤ} (hd : 0 < d) (z w : ℍ) :
    (openSegmentCuts d z w).Finite := by
  refine ((finite_cuts_meeting_geodesic hd z w).preimage
    (f := Subtype.val) Subtype.val_injective.injOn).subset ?_
  rintro δ ⟨u, hc, _, _, hu⟩
  exact ⟨u, hc, hu⟩

private theorem ne_hole_of_slitDomain {d : ℤ} (z : slitDomain d) (δ : PositiveRankRoot d) :
    z.val ≠ hole d δ.val.toReal := by
  intro h
  exact mem_slitDomain_iff.mp z.property δ.val ⟨δ.property.1, δ.property.2,
    congrArg UpperHalfPlane.re h, (congrArg UpperHalfPlane.im h).le⟩

/-- The cut at the target hole does not meet the open segment from the slit domain. -/
theorem target_notMem_openSegmentCuts {d : ℤ} (z : slitDomain d) (δ : PositiveRankRoot d) :
    δ ∉ openSegmentCuts d z (hole d δ.val.toReal) := by
  rintro ⟨u, hc, _, hne, hdist⟩
  obtain ⟨t, ht, hu⟩ := (mem_image_sightPath_iff (ne_hole_of_slitDomain z δ)).mpr ⟨hne, hdist⟩
  exact sightPath_notMem_target_cut_of_start (mem_slitDomain_iff.mp z.property δ.val) ht hu.symm hc

/-- The real coordinate of a cut, oriented from the starting point towards the target. -/
def crossingAbscissa {d : ℤ} (z w : ℍ) (δ : PositiveRankRoot d) : ℝ :=
  if z.re ≤ w.re then (hole d δ.val.toReal).re else -(hole d δ.val.toReal).re

@[instance_reducible]
private def crossingOrder {d : ℤ} (hd : 0 < d) (z w : ℍ) : LinearOrder (PositiveRankRoot d) :=
  LinearOrder.lift' (crossingAbscissa z w) (by
    intro δ ε he
    apply Subtype.ext
    apply eq_of_re_hole_eq hd δ.property.1 ε.property.1 δ.property.2 ε.property.2
    unfold crossingAbscissa at he
    split at he <;> simpa using he)

/-- The distinct cuts of the open segment, in the order in which the segment meets them. -/
def geodesicCutLabels {d : ℤ} (hd : 0 < d) (z w : ℍ) : List (PositiveRankRoot d) :=
  letI := crossingOrder hd z w
  (finite_openSegmentCuts hd z w).toFinset.sort

theorem mem_geodesicCutLabels {d : ℤ} (hd : 0 < d) (z w : ℍ) (δ : PositiveRankRoot d) :
    δ ∈ geodesicCutLabels hd z w ↔ δ ∈ openSegmentCuts d z w := by
  letI := crossingOrder hd z w
  simp [geodesicCutLabels]

theorem nodup_geodesicCutLabels {d : ℤ} (hd : 0 < d) (z w : ℍ) :
    (geodesicCutLabels hd z w).Nodup := by
  letI := crossingOrder hd z w
  exact Finset.sort_nodup _ _

theorem pairwise_geodesicCutLabels {d : ℤ} (hd : 0 < d) (z w : ℍ) :
    (geodesicCutLabels hd z w).Pairwise (fun δ ε ↦ crossingAbscissa z w δ ≤
      crossingAbscissa z w ε) := by
  letI := crossingOrder hd z w
  exact Finset.pairwise_sort _ (fun δ ε : PositiveRankRoot d ↦ δ ≤ ε)

/-- Ordering two crossed cuts by their oriented real coordinates is equivalent to
ordering their crossing times on the geodesic. -/
theorem crossingAbscissa_le_iff_time_le {d : ℤ} {z w u v : ℍ} {δ ε : PositiveRankRoot d}
    (hne : w.re ≠ z.re) {s t : ℝ} (hu : (u : ℂ) = sightPath z w s)
    (hv : (v : ℂ) = sightPath z w t) (hc : u ∈ rootCut d δ.val) (hc' : v ∈ rootCut d ε.val) :
    crossingAbscissa z w δ ≤ crossingAbscissa z w ε ↔ s ≤ t := by
  have hs := congrArg Complex.re hu
  have ht := congrArg Complex.re hv
  simp [sightPath] at hs ht
  unfold crossingAbscissa
  rw [← hc.2.2.1, ← hc'.2.2.1, hs, ht]
  rcases lt_or_gt_of_ne hne with h | h
  · simp only [h.not_ge, ↓reduceIte, neg_le_neg_iff, add_le_add_iff_left]
    exact mul_le_mul_right_of_neg (sub_neg.mpr h)
  · simp [h.le, mul_le_mul_iff_left₀ (sub_pos.mpr h)]

/-- A cut on the open segment to a hole from the slit domain has a unique crossing time. -/
theorem existsUnique_cut_time {d : ℤ} (hd : 0 < d) (z : slitDomain d) (δ ε : PositiveRankRoot d)
    (hc : ε ∈ openSegmentCuts d z (hole d δ.val.toReal)) :
    ∃! t : ℝ, t ∈ Ioo 0 1 ∧ ∃ u ∈ rootCut d ε.val,
      (u : ℂ) = sightPath z.val (hole d δ.val.toReal) t := by
  obtain ⟨u, hu, huz, hneq, hdist⟩ := hc
  obtain ⟨t, ht, he⟩ := (mem_image_sightPath_iff (ne_hole_of_slitDomain z δ)).mpr ⟨hneq, hdist⟩
  have ht0 : t ≠ 0 := by
    rintro rfl
    exact huz (UpperHalfPlane.coe_injective (by simpa using he.symm))
  have hne : (hole d δ.val.toReal).re ≠ z.val.re := by
    intro h
    have hre := congrArg Complex.re he
    simp [sightPath, h] at hre
    have heq : ε = δ := Subtype.ext (eq_of_re_hole_eq hd ε.property.1 δ.property.1
      ε.property.2 δ.property.2 (hu.2.2.1.symm.trans (hre.symm.trans h.symm)))
    subst ε
    exact sightPath_notMem_target_cut_of_start (mem_slitDomain_iff.mp z.property δ.val)
      ht he.symm hu
  exact ⟨t, ⟨⟨lt_of_le_of_ne ht.1 ht0.symm, ht.2⟩, u, hu, he.symm⟩,
    fun _ ⟨_, v, hv, hv'⟩ ↦ sightPath_cut_time_unique hne hv' he.symm hv hu⟩

/-- Attach the cut transition sign to each label. A left-to-right crossing is positive. -/
def geodesicCutCrossings {d : ℤ} (hd : 0 < d) (z w : ℍ) :
    List (PositiveRankRoot d × Bool) :=
  (geodesicCutLabels hd z w).map fun δ ↦ (δ, decide (z.re < w.re))

@[simp]
theorem map_fst_geodesicCutCrossings {d : ℤ} (hd : 0 < d) (z w : ℍ) :
    (geodesicCutCrossings hd z w).map Prod.fst = geodesicCutLabels hd z w := by
  simp [geodesicCutCrossings, List.map_map, Function.comp_def]

/-- The word is empty precisely when every point of the open segment is in the slit domain. -/
theorem geodesicCutCrossings_eq_nil_iff {d : ℤ} (hd : 0 < d) (z w : ℍ) :
    geodesicCutCrossings hd z w = [] ↔
      ∀ u : ℍ, u ≠ z → u ≠ w → dist z u + dist u w = dist z w → u ∈ slitDomain d := by
  rw [geodesicCutCrossings, List.map_eq_nil_iff]
  constructor
  · intro h u huz huw hdist
    apply mem_slitDomain_iff.mpr
    intro ε hc
    let δ : PositiveRankRoot d := ⟨ε, hc.1, hc.2.1⟩
    have hh := (mem_geodesicCutLabels hd z w δ).mpr ⟨u, hc, huz, huw, hdist⟩
    simp [h] at hh
  · intro h
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro δ hh
    obtain ⟨u, hc, huz, huw, hdist⟩ := (mem_geodesicCutLabels hd z w δ).mp hh
    exact mem_slitDomain_iff.mp (h u huz huw hdist) δ.val hc

namespace VisibilityHypotheses

variable {Obj Stab Mark Γ : Type*} [AddAction ℤ Obj] [TopologicalSpace Stab] [Group Γ]
  [MulAction Γ Obj] [MulAction Γ Stab] (V : VisibilityHypotheses Obj Stab Mark Γ)

/-- On the geometric sheet the bundle of a positive-rank root is stable exactly when
the segment has no intervening hole and every point of its interior misses the cuts.
The one-step transition and the marking of the lifted endpoint are the sheet-gluing inputs. -/
theorem stable_bundle_iff_geodesic_misses_cuts {G Sheet : Type*} [Group G] [MulAction G Sheet]
    [MulAction G Mark] (e : FreeGroup (PositiveRankRoot V.d) ≃* G) (P : Mark) (U : Sheet)
    (across : Sheet → PositiveRankRoot V.d × Bool → Sheet) (endMark : Sheet → Mark)
    (hacross : ∀ (g : G) c, across (g • U) c =
      (g * TileGallery.letter (fun j ↦ e (FreeGroup.of j)) c) • U)
    (hend : ∀ g : G, endMark (g • U) = g • P)
    (hroot : ∀ g : G, V.root (g • P) = V.root P)
    (hstab : MulAction.stabilizer G P ≤
      Subgroup.zpowers (e (FreeGroup.of ⟨V.root P, V.isRoot_root P, V.root_r_pos P⟩)))
    {σ : Stab} (hσ : V.OnGeometricSheet σ) (z : slitDomain V.d)
    (hbase : V.base σ = projectiveModel z.val)
    (hlift : SegmentClear V.d (projectiveModel z.val) (V.root P) →
      V.Sees σ (endMark ((geodesicCutCrossings V.d_pos z (hole V.d (V.root P).toReal)).foldl
        across U))) :
    V.Stable σ (V.sphere P) ↔ SegmentClear V.d (projectiveModel z.val) (V.root P) ∧
      ∀ u : ℍ, u ≠ z.val → u ≠ hole V.d (V.root P).toReal →
        dist z.val u + dist u (hole V.d (V.root P).toReal) =
          dist z.val (hole V.d (V.root P).toReal) →
          u ∈ slitDomain V.d := by
  let δ : PositiveRankRoot V.d := ⟨V.root P, V.isRoot_root P, V.root_r_pos P⟩
  let w := hole V.d (V.root P).toReal
  let L := geodesicCutCrossings V.d_pos z.val w
  have hd : (L.map Prod.fst).Nodup := by
    rw [map_fst_geodesicCutCrossings]; exact nodup_geodesicCutLabels ..
  have ht : δ ∉ L.map Prod.fst := by
    rw [map_fst_geodesicCutCrossings, mem_geodesicCutLabels]
    exact target_notMem_openSegmentCuts z δ
  rw [V.stable_bundle_iff_clear_and_no_crossings e δ P U across endMark hacross hend hroot
    hstab hσ L hd ht (fun _ h ↦ hlift (hbase ▸ h)), hbase, geodesicCutCrossings_eq_nil_iff]

end VisibilityHypotheses

end AlgebraicGeometry.K3.PicardRankOne
