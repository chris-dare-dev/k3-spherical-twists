/-
Copyright (c) 2026 Chris Dare. All rights reserved.
Released under the MIT license.
-/
import K3Twists.AlgebraicGeometry.Surface.K3.PicardRankOne.SphericalMarking
import K3Twists.GroupTheory.GroupAction.TileGallery

/-!
# Visibility of a spherical bundle on the geometric sheet

Suppose a sight segment crosses cuts with pairwise distinct labels, all different from
its target hole. A nonempty crossing word in the free meridian basis cannot be a power of
the target meridian. Hence the word moves the target puncture. The rule for passing to the
next sheet at each cut then gives the stability criterion for the bundle of that puncture.
-/

namespace TileGallery

private theorem map_cuttingWord_eq_one {G H ι : Type*} [Group G] [Group H] (f : G →* H)
    (t : ι → G) (L : List (ι × Bool)) (h : ∀ i ∈ L.map Prod.fst, f (t i) = 1) :
    f (cuttingWord t L) = 1 := by
  induction L with
  | nil => simp
  | cons c L ih =>
    rw [cuttingWord_cons, map_mul, ih (fun i hi ↦ h i (List.mem_cons_of_mem _ hi)), mul_one]
    cases c with
    | mk i dir =>
      have hi := h i (List.mem_cons_self ..)
      cases dir <;> simp [letter, hi]

/-- A nonempty word crossing each cut at most once, and avoiding the target cut,
is not a power of the target meridian. The projection to the first crossed generator
kills every other letter and retains that first letter with its sign. -/
theorem cuttingWord_notMem_zpowers {G ι : Type*} [Group G] (e : FreeGroup ι ≃* G)
    (i : ι) {L : List (ι × Bool)} (hne : L ≠ []) (hd : (L.map Prod.fst).Nodup)
    (ht : i ∉ L.map Prod.fst) :
    cuttingWord (fun j ↦ e (FreeGroup.of j)) L ∉ Subgroup.zpowers (e (FreeGroup.of i)) := by
  classical
  cases L with
  | nil => exact (hne rfl).elim
  | cons c L =>
    let j := c.1
    let t := fun a ↦ e (FreeGroup.of a)
    let π : G →* FreeGroup ι :=
      (FreeGroup.lift (fun a ↦ if a = j then FreeGroup.of j else 1)).comp e.symm.toMonoidHom
    have hπ (a : ι) : π (t a) = if a = j then FreeGroup.of j else 1 := by
      simp [π, t]
    have htail := (List.nodup_cons.mp hd).1
    have hrest : π (cuttingWord t L) = 1 := map_cuttingWord_eq_one π t L fun a ha ↦ by
      have hne : a ≠ j := fun h ↦ htail (show j ∈ _ from h ▸ ha)
      simp [hπ, hne]
    have hneij : i ≠ j := fun h ↦ ht (h ▸ List.mem_cons_self ..)
    rintro ⟨k, hk⟩
    have heq : (1 : FreeGroup ι) = π (letter t c) := by
      change t i ^ k = cuttingWord t (c :: L) at hk
      have hi : π (t i) = 1 := by simp [hπ, hneij]
      simpa only [map_zpow, hi, one_zpow, cuttingWord_cons, map_mul, hrest, mul_one] using
        congrArg π hk
    have hfirst : π (t c.1) = FreeGroup.of j := by simp [hπ, j]
    cases hdir : c.2 <;> simp [letter, hdir, hfirst, FreeGroup.one_ne_of] at heq

/-- If the deck group is free on the meridians, any deck transformation fixing a puncture
is a power of its meridian. Indeed it centralizes the meridian because transporting a
based meridian conjugates it. -/
theorem stabilizer_le_zpowers_of_meridian {G ι Mark : Type*} [Group G] [MulAction G Mark]
    (e : FreeGroup ι ≃* G) (i : ι) (P : Mark) (meridian : Mark → G)
    (hbase : meridian P = e (FreeGroup.of i))
    (hconj : ∀ g : G, meridian (g • P) = g * meridian P * g⁻¹) :
    MulAction.stabilizer G P ≤ Subgroup.zpowers (e (FreeGroup.of i)) := by
  intro g hg
  change g • P = P at hg
  have hc := hconj g
  rw [hg, hbase, eq_mul_inv_iff_mul_eq] at hc
  obtain ⟨n, hn⟩ := (FreeGroup.commute_conj_basis_iff e 1 i).mp
    (by simpa [Commute, SemiconjBy] using hc)
  exact ⟨n, by simpa using hn.symm⟩

/-- A crossing word of distinct other cuts moves the target puncture. The input on the
stabilizer says that every deck transformation fixing the puncture is a power of its
meridian. -/
theorem cuttingWord_smul_eq_iff_nil {G ι Mark : Type*} [Group G] [MulAction G Mark]
    (e : FreeGroup ι ≃* G) (i : ι) (P : Mark)
    (hstab : MulAction.stabilizer G P ≤ Subgroup.zpowers (e (FreeGroup.of i)))
    (L : List (ι × Bool)) (hd : (L.map Prod.fst).Nodup) (ht : i ∉ L.map Prod.fst) :
    cuttingWord (fun j ↦ e (FreeGroup.of j)) L • P = P ↔ L = [] := by
  constructor
  · intro h
    by_contra hne
    exact cuttingWord_notMem_zpowers e i hne hd ht (hstab h)
  · rintro rfl
    simp

end TileGallery

namespace AlgebraicGeometry.K3.PicardRankOne.VisibilityHypotheses

variable {Obj Stab Mark Γ : Type*} [AddAction ℤ Obj] [TopologicalSpace Stab] [Group Γ]
  [MulAction Γ Obj] [MulAction Γ Stab] (I : VisibilityHypotheses Obj Stab Mark Γ)

/-- On the geometric sheet, a bundle is stable precisely when the sight segment contains
no other hole and its list of cut crossings is empty. The one-step transition `hacross`
reads each crossing in the deck basis. For a clear segment, `hlift` says that its lift
ends at the target puncture of the final sheet. -/
theorem stable_bundle_iff_clear_and_no_crossings {G ι Sheet : Type*}
    [Group G] [MulAction G Sheet] [MulAction G Mark]
    (e : FreeGroup ι ≃* G) (i : ι) (P : Mark) (U : Sheet)
    (across : Sheet → ι × Bool → Sheet) (endMark : Sheet → Mark)
    (hacross : ∀ (g : G) c, across (g • U) c =
      (g * TileGallery.letter (fun j ↦ e (FreeGroup.of j)) c) • U)
    (hend : ∀ g : G, endMark (g • U) = g • P)
    (hroot : ∀ g : G, I.root (g • P) = I.root P)
    (hstab : MulAction.stabilizer G P ≤ Subgroup.zpowers (e (FreeGroup.of i)))
    {σ : Stab} (hσ : I.OnGeometricSheet σ) (L : List (ι × Bool))
    (hd : (L.map Prod.fst).Nodup) (ht : i ∉ L.map Prod.fst)
    (hlift : I.OnGeometricSheet σ → SegmentClear I.d (I.base σ) (I.root P) →
      I.Sees σ (endMark (L.foldl across U))) :
    I.Stable σ (I.sphere P) ↔ SegmentClear I.d (I.base σ) (I.root P) ∧ L = [] := by
  let w := TileGallery.cuttingWord (fun j ↦ e (FreeGroup.of j)) L
  have hvis (h : SegmentClear I.d (I.base σ) (I.root P)) : I.Sees σ (w • P) := by
    have := hlift hσ h
    rwa [TileGallery.foldl_across_eq _ across U hacross, hend] at this
  have hstable : I.Stable σ (I.sphere P) ↔ I.Sees σ P := by
    simpa only [zero_vadd] using (I.stable_vadd_sphere_iff (σ := σ) (ℓ := P) 0)
  rw [hstable]
  constructor
  · intro hs
    have h := I.segmentClear_of_sees σ P hs
    exact ⟨h, (TileGallery.cuttingWord_smul_eq_iff_nil e i P hstab L hd ht).mp
      (I.eq_of_sees_of_root_eq (hvis h) hs (hroot w))⟩
  · rintro ⟨h, rfl⟩
    simpa [w] using hvis h

end AlgebraicGeometry.K3.PicardRankOne.VisibilityHypotheses
