/-
Copyright (c) 2026 Chris Dare. All rights reserved.
Released under the MIT license.
-/
import K3Twists.AlgebraicGeometry.Surface.K3.PicardRankOne.Sight
import Mathlib.Topology.Compactness.LocallyFinite

/-!
# The vertical cuts below rank-one root holes

The cuts form a locally finite family. Consequently a compact segment meets finitely many
cuts, a small disc around a hole misses every other cut, and all cuts miss a common horoball.
-/

noncomputable section

open Set Filter Topology Metric Complex UpperHalfPlane MukaiVector

namespace AlgebraicGeometry.K3.PicardRankOne

/-- The closed downward vertical slit from the hole of a positive-rank integral root.
Other integral vectors index the empty set. -/
def rootCut (d : ℤ) (δ : MukaiVector ℤ) : Set ℍ :=
  {z | IsRoot d δ ∧ 0 < δ.r ∧ z.re = (hole d δ.toReal).re ∧ z.im ≤ (hole d δ.toReal).im}

/-- Each cut is closed in the upper half-plane. -/
theorem isClosed_rootCut (d : ℤ) (δ : MukaiVector ℤ) : IsClosed (rootCut d δ) := by
  by_cases h : IsRoot d δ ∧ 0 < δ.r
  · have he : rootCut d δ = {z : ℍ | z.re = (hole d δ.toReal).re} ∩
        {z : ℍ | z.im ≤ (hole d δ.toReal).im} := by ext z; simp [rootCut, h.1, h.2]
    rw [he]
    exact (isClosed_eq UpperHalfPlane.continuous_re continuous_const).inter
      (isClosed_le UpperHalfPlane.continuous_im continuous_const)
  · have he : rootCut d δ = ∅ := eq_empty_iff_forall_notMem.mpr
      (fun _ hx => h ⟨hx.1, hx.2.1⟩)
    rw [he]
    exact isClosed_empty

/-- Only finitely many cuts meet a neighborhood of each point. -/
theorem locallyFinite_rootCut {d : ℤ} (hd : 0 < d) : LocallyFinite (rootCut d) := by
  intro z
  let H := 1 / √(d : ℝ)
  let R := 2 + Real.log H - Real.log z.im
  refine ⟨ball z 1, ball_mem_nhds z zero_lt_one,
    (finite_setOf_norm_charge_le hd z (2 * z.im * √(d : ℝ) * Real.sinh R)).subset ?_⟩
  rintro δ ⟨w, ⟨hδ, hr, hre, him⟩, hw⟩
  have hwz : dist z w < 1 := by simpa [dist_comm] using hw
  have hhigh := Real.log_le_log (hole d δ.toReal).im_pos (im_hole_le hd hδ hr)
  have hlow := Real.log_le_log w.im_pos him
  have hwlog : Real.log z.im - Real.log w.im ≤ dist z w :=
    (le_abs_self _).trans (dist_log_im_le z w)
  have htri := dist_triangle z w (hole d δ.toReal)
  rw [UpperHalfPlane.dist_of_re_eq hre, Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hlow)] at htri
  have hR : dist z (hole d δ.toReal) ≤ R := by dsimp [R, H]; linarith
  refine ⟨hδ, hr, ?_⟩
  rw [← Complex.ofReal_intCast, norm_charge_eq_sinh (by exact_mod_cast hd) (isRoot_toReal.2 hδ)
    (by simpa using hr)]
  exact mul_le_mul_of_nonneg_left (Real.sinh_le_sinh.mpr hR) (by positivity)

/-- A compact set meets finitely many integral root cuts. -/
theorem finite_cuts_meeting_compact {d : ℤ} (hd : 0 < d) {K : Set ℍ} (hK : IsCompact K) :
    {δ | (rootCut d δ ∩ K).Nonempty}.Finite :=
  (locallyFinite_rootCut hd).finite_nonempty_inter_compact hK

/-- Finitely many cuts meet the closed geodesic from an interior point to another. -/
theorem finite_cuts_meeting_geodesic {d : ℤ} (hd : 0 < d) (z w : ℍ) :
    {δ | ∃ u ∈ rootCut d δ, dist z u + dist u w = dist z w}.Finite := by
  apply (finite_cuts_meeting_compact hd (isCompact_closedBall z (dist z w))).subset
  rintro δ ⟨u, hu, hdist⟩
  exact ⟨u, hu, by rw [mem_closedBall, dist_comm]; linarith [dist_nonneg (x := u) (y := w)]⟩

/-- A sufficiently small disc about a root hole misses every cut other than its own. -/
theorem exists_ball_disjoint_other_cuts {d : ℤ} (hd : 0 < d) {δ : MukaiVector ℤ}
    (hδ : IsRoot d δ) (hr : 0 < δ.r) :
    ∃ r > 0, ∀ ε ≠ δ, Disjoint (ball (hole d δ.toReal) r) (rootCut d ε) := by
  obtain ⟨r, hradius, hball⟩ := Metric.mem_nhds_iff.mp
    ((locallyFinite_rootCut hd).iInter_compl_mem_nhds (isClosed_rootCut d) (hole d δ.toReal))
  refine ⟨r, hradius, fun ε hne => Set.disjoint_left.mpr fun z hz => ?_⟩
  apply mem_iInter₂.mp (hball hz) ε
  rintro ⟨hε, hεr, hre, -⟩
  exact hne (eq_of_re_hole_eq hd hδ hε hr hεr hre).symm

/-- The common high horoball is disjoint from every cut. -/
theorem rootCut_disjoint_horoball {d : ℤ} (hd : 0 < d) (δ : MukaiVector ℤ) :
    Disjoint (rootCut d δ) {z : ℍ | 1 / √(d : ℝ) < z.im} := by
  apply Set.disjoint_left.mpr
  rintro z ⟨hδ, hr, _, him⟩ hz
  exact (not_lt_of_ge (him.trans (im_hole_le hd hδ hr))) hz

/-- On a nonvertical sight path each vertical cut can be met at most once. -/
theorem sightPath_cut_time_unique {d : ℤ} {δ : MukaiVector ℤ} {z u v : ℍ} {w : ℂ}
    (hne : w.re ≠ z.re) {s t : ℝ} (hu : (u : ℂ) = sightPath z w s)
    (hv : (v : ℂ) = sightPath z w t) (hc : u ∈ rootCut d δ) (hc' : v ∈ rootCut d δ) :
    s = t := by
  have hs := congrArg Complex.re hu
  have ht := congrArg Complex.re hv
  simp [sightPath] at hs ht
  exact mul_right_cancel₀ (sub_ne_zero.mpr hne)
    (by linarith [hc.2.2.1.trans hc'.2.2.1.symm] : s * (w.re - z.re) = t * (w.re - z.re))

/-- The sight path to its own hole does not meet the target cut before its endpoint when
the path is nonvertical. -/
theorem sightPath_notMem_target_cut {d : ℤ} {δ : MukaiVector ℤ} {z u : ℍ} {t : ℝ}
    (hne : (hole d δ.toReal).re ≠ z.re) (ht : t < 1)
    (hu : (u : ℂ) = sightPath z (hole d δ.toReal) t) : u ∉ rootCut d δ := by
  intro hc
  have he := congrArg Complex.re hu
  simp [sightPath] at he
  apply (mul_ne_zero (sub_ne_zero.mpr ht.ne) (sub_ne_zero.mpr hne))
  rw [sub_mul, one_mul]
  linarith [hc.2.2.1]

/-- From off the cut, the open geodesic to a hole misses its own cut, including when
the segment is vertical. -/
theorem sightPath_notMem_target_cut_of_start {d : ℤ} {δ : MukaiVector ℤ} {z u : ℍ}
    (hz : z ∉ rootCut d δ) {t : ℝ} (ht : t ∈ Ico 0 1)
    (hu : (u : ℂ) = sightPath z (hole d δ.toReal) t) : u ∉ rootCut d δ := by
  by_cases hre : (hole d δ.toReal).re = z.re
  · rintro ⟨hδ, hr, _, him⟩
    have hgt : (hole d δ.toReal).im < z.im :=
      lt_of_not_ge (fun h => hz ⟨hδ, hr, hre.symm, h⟩)
    have h := lt_sightPath_im_of_vertical hre hgt ht
    rw [← hu, coe_im] at h
    exact h.not_ge him
  · exact sightPath_notMem_target_cut hre ht.2 hu

end AlgebraicGeometry.K3.PicardRankOne
