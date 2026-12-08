/-
Copyright (c) 2026 Chris Dare. All rights reserved.
Released under the MIT license.
-/
import K3Twists.AlgebraicGeometry.Surface.K3.PicardRankOne.RootCuts
import Mathlib.Topology.Homotopy.Contractible

/-!
# The slit domain in the upper half-plane

The complement of vertical cuts with uniformly bounded heights contracts in two stages.
First translate every point vertically by a height above the cuts. In that upper
half-plane contract along straight lines to a point on the imaginary axis.
-/

open UpperHalfPlane Set

namespace UpperHalfPlane

variable {S : Set ℍ}

/-- An upward-closed subset of the upper half-plane which contains a full horizontal
half-plane is contractible. No local finiteness of its complementary cuts is needed. -/
theorem contractibleSpace_of_vertical_rays {H : ℝ} (hH : 0 < H)
    (hup : ∀ z ∈ S, ∀ w : ℍ, w.re = z.re → z.im ≤ w.im → w ∈ S)
    (hhigh : ∀ w : ℍ, H ≤ w.im → w ∈ S) : ContractibleSpace S := by
  let lift (t : unitInterval) (z : S) : ℍ :=
    ⟨⟨z.val.re, z.val.im + t.val * H⟩, add_pos_of_pos_of_nonneg z.val.im_pos
      (mul_nonneg t.property.1 hH.le)⟩
  have hlift (t : unitInterval) (z : S) : lift t z ∈ S :=
    hup z.val z.property (lift t z) rfl (le_add_of_nonneg_right (mul_nonneg t.property.1 hH.le))
  let shrink (t : unitInterval) (z : S) : ℍ :=
    ⟨⟨(1 - t.val) * z.val.re, H + (1 - t.val) * z.val.im⟩, add_pos_of_pos_of_nonneg hH
      (mul_nonneg (sub_nonneg.mpr t.property.2) z.val.im_pos.le)⟩
  have hshrink (t : unitInterval) (z : S) : shrink t z ∈ S :=
    hhigh _ (le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr t.property.2) z.val.im_pos.le))
  have contLift : Continuous (fun p : unitInterval × S ↦ lift p.1 p.2) := by
    apply isEmbedding_coe.continuous_iff.mpr
    change Continuous (fun p : unitInterval × S ↦
      Complex.mk p.2.val.re (p.2.val.im + p.1.val * H))
    simp_rw [Complex.mk_eq_add_mul_I]
    fun_prop
  have contShrink : Continuous (fun p : unitInterval × S ↦ shrink p.1 p.2) := by
    apply isEmbedding_coe.continuous_iff.mpr
    change Continuous (fun p : unitInterval × S ↦
      Complex.mk ((1 - p.1.val) * p.2.val.re) (H + (1 - p.1.val) * p.2.val.im))
    simp_rw [Complex.mk_eq_add_mul_I]
    fun_prop
  let topMap : C(S, S) := ⟨fun z ↦ ⟨lift 1 z, hlift 1 z⟩,
    (contLift.comp (continuous_const.prodMk continuous_id)).subtype_mk _⟩
  let pt : ℍ := ⟨⟨0, H⟩, hH⟩
  let p : S := ⟨pt, hhigh pt le_rfl⟩
  let h₁ : (ContinuousMap.id S).Homotopy topMap := {
    toFun := fun q ↦ ⟨lift q.1 q.2, hlift q.1 q.2⟩
    continuous_toFun := contLift.subtype_mk _
    map_zero_left z := by apply Subtype.ext; apply ext_re_im <;> simp [lift]
    map_one_left _ := rfl }
  let h₂ : topMap.Homotopy (ContinuousMap.const S p) := {
    toFun := fun q ↦ ⟨shrink q.1 q.2, hshrink q.1 q.2⟩
    continuous_toFun := contShrink.subtype_mk _
    map_zero_left z := by
      apply Subtype.ext
      apply ext_re_im <;> simp [shrink, topMap, lift, add_comm]
    map_one_left z := by apply Subtype.ext; apply ext_re_im <;> simp [shrink, p, pt] }
  exact (contractible_iff_id_nullhomotopic S).mpr ⟨p, ⟨h₁.trans h₂⟩⟩

end UpperHalfPlane

namespace AlgebraicGeometry.K3.PicardRankOne

/-- The geometric sheet in the base, obtained by removing every closed root cut. -/
def slitDomain (d : ℤ) : Set ℍ := (⋃ δ, rootCut d δ)ᶜ

theorem mem_slitDomain_iff {d : ℤ} {z : ℍ} :
    z ∈ slitDomain d ↔ ∀ δ, z ∉ rootCut d δ := by
  simp [slitDomain]

/-- Local finiteness of the root cuts makes their complement open. -/
theorem isOpen_slitDomain {d : ℤ} (hd : 0 < d) : IsOpen (slitDomain d) :=
  ((locallyFinite_rootCut hd).isClosed_iUnion (isClosed_rootCut d)).isOpen_compl

/-- The geometric sheet in the base is contractible. -/
theorem contractibleSpace_slitDomain {d : ℤ} (hd : 0 < d) :
    ContractibleSpace (slitDomain d) := by
  apply contractibleSpace_of_vertical_rays (H := 1 / Real.sqrt (d : ℝ) + 1) (by positivity)
  · intro z hz w hre him
    apply mem_slitDomain_iff.mpr
    rintro δ ⟨hδ, hr, hwre, hwim⟩
    exact mem_slitDomain_iff.mp hz δ ⟨hδ, hr, hre.symm.trans hwre, him.trans hwim⟩
  · intro w hw
    apply mem_slitDomain_iff.mpr
    intro δ
    exact fun hcut ↦ Set.disjoint_left.mp (rootCut_disjoint_horoball hd δ) hcut
      (by change 1 / Real.sqrt (d : ℝ) < w.im; linarith)

end AlgebraicGeometry.K3.PicardRankOne
