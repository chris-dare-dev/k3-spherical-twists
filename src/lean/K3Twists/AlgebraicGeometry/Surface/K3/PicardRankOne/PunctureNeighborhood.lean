/-
Copyright (c) 2026 Chris Dare. All rights reserved.
Released under the MIT license.
-/
import K3Twists.AlgebraicGeometry.Surface.K3.PicardRankOne.Puncture
import Mathlib.Analysis.Normed.Module.Ball.Homeomorph
import Mathlib.Analysis.Normed.Module.Connected

/-!
# Neighbourhoods of a marked root hole

After deleting its downward cut, a hyperbolic ball about a hole is star-shaped in
Euclidean coordinates about its Euclidean centre. Hence a section on this slit disc
specifies a unique puncture. The full punctured ball is path connected, so a group
acting transitively on point fibres permutes its punctures transitively.
-/

noncomputable section

open Set Metric UpperHalfPlane

namespace UpperHalfPlane

/-- Removing the downward slit from the centre of a hyperbolic disc leaves a
path-connected disc. Its Euclidean centre lies strictly above its hyperbolic centre. -/
theorem isPathConnected_slitBall (h : ℍ) {r : ℝ} (hr : 0 < r) :
    IsPathConnected (ball h r \ {z : ℍ | z.re = h.re ∧ z.im ≤ h.im}) := by
  let o : ℂ := h.center r
  let R := h.im * Real.sinh r
  let S := {z : ℂ | ¬ (z.re = h.re ∧ z.im ≤ h.im)}
  have hR : 0 < R := mul_pos h.im_pos (Real.sinh_pos_iff.2 hr)
  have hre : o.re = h.re := center_re _ _
  have him : h.im < o.im := by
    change h.im < (h.center r).im
    rw [center_im]
    nlinarith [Real.one_lt_cosh.2 hr.ne', h.im_pos]
  have hS : StarConvex ℝ o S := by
    intro z hz a b ha hb hab
    by_cases hb₀ : b = 0
    · have ha₁ : a = 1 := by linarith
      simpa [ha₁, hb₀, S] using (show o ∈ S from fun hc => him.not_ge hc.2)
    · rintro ⟨he, hl⟩
      simp only [Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, sub_zero, hre] at he
      have he' : z.re = h.re := by
        have heq : b * (z.re - h.re) = 0 := by nlinarith [congrArg (· * h.re) hab]
        exact sub_eq_zero.mp (mul_eq_zero.mp heq |>.resolve_left hb₀)
      have hzi : h.im < z.im := lt_of_not_ge (fun hle => hz ⟨he', hle⟩)
      simp only [Complex.add_im, Complex.real_smul, Complex.mul_im, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, add_zero] at hl
      nlinarith [mul_nonneg ha (sub_nonneg.2 him.le), mul_pos (lt_of_le_of_ne hb (Ne.symm hb₀))
        (sub_pos.2 hzi), congrArg (· * h.im) hab]
  have hconn : IsPathConnected (ball o R ∩ S) :=
    (((convex_ball o R).starConvex (mem_ball_self hR)).inter hS).isPathConnected
      ⟨mem_ball_self hR, fun hc => him.not_ge hc.2⟩
  apply isEmbedding_coe.isInducing.isPathConnected_iff.2
  convert hconn using 1
  ext z
  constructor
  · rintro ⟨w, ⟨hw, hcut⟩, rfl⟩
    exact ⟨dist_lt_iff_dist_coe_center_lt.1 hw, hcut⟩
  · rintro ⟨hball, hcut⟩
    obtain ⟨w, hw, rfl⟩ := (image_coe_ball h r).symm ▸ hball
    exact ⟨w, ⟨hw, hcut⟩, rfl⟩

/-- A hyperbolic disc with its centre removed is path connected. -/
theorem isPathConnected_puncturedBall (h : ℍ) {r : ℝ} (hr : 0 < r) :
    IsPathConnected (ball h r \ {h}) := by
  apply isEmbedding_coe.isInducing.isPathConnected_iff.2
  rw [image_sdiff coe_injective, image_coe_ball, image_singleton]
  let o : ℂ := h.center r
  let R := h.im * Real.sinh r
  have hR : 0 < R := mul_pos h.im_pos (Real.sinh_pos_iff.2 hr)
  let f := OpenPartialHomeomorph.univBall (E := ℂ) o R
  have htarget : f.target = ball o R := OpenPartialHomeomorph.univBall_target o hR
  have hz : (h : ℂ) ∈ f.target := by
    rw [htarget]
    exact dist_lt_iff_dist_coe_center_lt.1 ((dist_self h).trans_lt hr)
  have hpc := isPathConnected_compl_singleton_of_one_lt_rank
    (Complex.rank_real_complex ▸ Nat.one_lt_ofNat) (f.symm (h : ℂ))
  convert hpc.image (OpenPartialHomeomorph.continuous_univBall o R) using 1
  ext z
  constructor
  · rintro ⟨hball, hne⟩
    have hz' : z ∈ f.target := htarget.symm ▸ hball
    refine ⟨f.symm z, fun heq => hne ?_, f.right_inv hz'⟩
    exact (f.right_inv hz').symm.trans ((congrArg f heq).trans (f.right_inv hz))
  · rintro ⟨w, hw, rfl⟩
    have hw' : w ∈ f.source := by simp [f]
    refine ⟨htarget ▸ f.map_source hw', fun heq => hw ?_⟩
    exact (f.left_inv hw').symm.trans (congrArg f.symm heq)

end UpperHalfPlane

namespace AlgebraicGeometry.K3.PicardRankOne

open MukaiVector

variable {d : ℤ} {δ : MukaiVector ℤ} {r : ℝ} {E : Type*} [TopologicalSpace E]

/-- The part of the puncture neighbourhood left after removing its own root cut. -/
def slitPunctureRegion (d : ℤ) (δ : MukaiVector ℤ) (r : ℝ) : Set (holeComplement d) :=
  Subtype.val ⁻¹' (ball (hole d δ.toReal) r \ rootCut d δ)

private theorem puncturedBall_subset_holeComplement
    (hisol : ∀ ε ≠ δ, Disjoint (ball (hole d δ.toReal) r) (rootCut d ε)) :
    ball (hole d δ.toReal) r \ {hole d δ.toReal} ⊆ holeComplement d := by
  rintro z ⟨hz, hne⟩ ε hε hrε rfl
  by_cases he : ε = δ
  · exact hne (he ▸ rfl)
  · exact disjoint_left.1 (hisol ε he) hz ⟨hε, hrε, rfl, le_rfl⟩

theorem isPathConnected_punctureRegion (hr : 0 < r)
    (hisol : ∀ ε ≠ δ, Disjoint (ball (hole d δ.toReal) r) (rootCut d ε)) :
    IsPathConnected (punctureRegion (d := d) (hole d δ.toReal) r) :=
  (isPathConnected_puncturedBall _ hr).preimage_coe (puncturedBall_subset_holeComplement hisol)

theorem slitPunctureRegion_subset (hδ : IsRoot d δ) (hrank : 0 < δ.r) :
    slitPunctureRegion d δ r ⊆ punctureRegion (hole d δ.toReal) r := by
  rintro z ⟨hz, hn⟩
  exact ⟨hz, fun he => hn ⟨hδ, hrank, congrArg UpperHalfPlane.re he,
    (congrArg UpperHalfPlane.im he).le⟩⟩

theorem isPathConnected_slitPunctureRegion (hδ : IsRoot d δ) (hrank : 0 < δ.r)
    (hr : 0 < r) (hisol : ∀ ε ≠ δ, Disjoint (ball (hole d δ.toReal) r) (rootCut d ε)) :
    IsPathConnected (slitPunctureRegion d δ r) := by
  have he : rootCut d δ = {z : ℍ | z.re = (hole d δ.toReal).re ∧
      z.im ≤ (hole d δ.toReal).im} := by ext z; simp [rootCut, hδ, hrank]
  apply IsPathConnected.preimage_coe
  · rw [he]
    exact isPathConnected_slitBall _ hr
  · rintro z ⟨hz, hn⟩
    apply puncturedBall_subset_holeComplement hisol
    exact ⟨hz, fun heq => hn ⟨hδ, hrank, congrArg UpperHalfPlane.re heq,
      (congrArg UpperHalfPlane.im heq).le⟩⟩

/-- A lift of the small slit disc into the chosen sheet selects its distinguished puncture. -/
theorem existsUnique_puncture_contains_slitSection {p : E → holeComplement d}
    (hδ : IsRoot d δ) (hrank : 0 < δ.r) (hr : 0 < r)
    (hisol : ∀ ε ≠ δ, Disjoint (ball (hole d δ.toReal) r) (rootCut d ε))
    (s : C(slitPunctureRegion d δ r, E)) (hs : ∀ x, p (s x) = x.1) :
    ∃! c : Puncture p (hole d δ.toReal) r, ∀ x, c.Contains (s x) :=
  CoveringComponent.existsUnique_contains_section
    (isPathConnected_slitPunctureRegion hδ hrank hr hisol).isConnected
    (slitPunctureRegion_subset hδ hrank) s hs

/-- A fibre-transitive deck group acts transitively on all punctures above the same hole. -/
theorem exists_deckPerm_eq_puncture {G : Type*} [Group G] [MulAction G E]
    [ContinuousConstSMul G E] {p : E → holeComplement d} (hp : IsCoveringMap p)
    (hdeck : ∀ (g : G) e, p (g • e) = p e)
    (htrans : ∀ x y, p x = p y → ∃ g : G, g • x = y) (hr : 0 < r)
    (hisol : ∀ ε ≠ δ, Disjoint (ball (hole d δ.toReal) r) (rootCut d ε))
    (c b : Puncture p (hole d δ.toReal) r) : ∃ g : G, CoveringComponent.deckPerm hdeck _ g c = b :=
  CoveringComponent.exists_deckPerm_eq hdeck htrans hp (isPathConnected_punctureRegion hr hisol) c b

end AlgebraicGeometry.K3.PicardRankOne
