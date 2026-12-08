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

/-- The inclusion of any two isolated punctured discs about the same root hole gives a
bijection on all their marks. Radial compression into the smaller disc lifts on every
sheet and stays inside the smaller disc at every time for points starting there. -/
theorem bijective_enlarge_puncture {p : E → holeComplement d} (hp : IsCoveringMap p)
    {s : ℝ} (hr : 0 < r) (hrs : r ≤ s)
    (hisol : ∀ ε ≠ δ, Disjoint (ball (hole d δ.toReal) s) (rootCut d ε)) :
    Function.Bijective (CoveringComponent.enlarge (p := p)
      (punctureRegion_mono (h := hole d δ.toReal) hrs)) := by
  let h := hole d δ.toReal
  let V := punctureRegion (d := d) h s
  let z (x : V) : ℂ := x.val.val
  have cz : Continuous z := UpperHalfPlane.continuous_coe.comp
    (continuous_subtype_val.comp continuous_subtype_val)
  let m := h.im * Real.sinh r - dist (h : ℂ) (h.center r)
  have hm : 0 < m := sub_pos.2 (dist_lt_iff_dist_coe_center_lt.1 ((dist_self h).trans_lt hr))
  let k (x : V) := m / (m + dist (z x) h)
  have denom (x : V) : 0 < m + dist (z x) h := add_pos_of_pos_of_nonneg hm dist_nonneg
  have hk (x : V) : 0 < k x := div_pos hm (denom _)
  have hk₁ (x : V) : k x ≤ 1 := (div_le_one (denom _)).2 (le_add_of_nonneg_right dist_nonneg)
  have ck : Continuous k := continuous_const.div
    (continuous_const.add (cz.dist continuous_const)) (fun x => (denom x).ne')
  let a (t : unitInterval) (x : V) := 1 - t.val * (1 - k x)
  have ha (t : unitInterval) (x : V) : 0 < a t x := by
    dsimp [a]
    nlinarith [mul_nonneg (sub_nonneg.2 t.property.2) (sub_nonneg.2 (hk₁ x)), hk x]
  have ha₁ (t : unitInterval) (x : V) : a t x ≤ 1 :=
    sub_le_self _ (mul_nonneg t.property.1 (sub_nonneg.2 (hk₁ x)))
  let w (t : unitInterval) (x : V) := (h : ℂ) + a t x • (z x - h)
  have cw : Continuous (fun tx : unitInterval × V => w tx.1 tx.2) := by
    dsimp only [w, a]
    fun_prop
  have inBall {R : ℝ} (hR : 0 < R) (t : unitInterval) (x : V) (hx : x.val.val ∈ ball h R) :
      dist (w t x) (h.center R) < h.im * Real.sinh R := by
    have hh : (h : ℂ) ∈ ball ((h.center R) : ℂ) (h.im * Real.sinh R) :=
      dist_lt_iff_dist_coe_center_lt.1 ((dist_self h).trans_lt hR)
    have hpoint : z x ∈ ball ((h.center R) : ℂ) (h.im * Real.sinh R) :=
      dist_lt_iff_dist_coe_center_lt.1 hx
    have hv := (convex_ball ((h.center R) : ℂ) (h.im * Real.sinh R)) hh hpoint
      (sub_nonneg.2 (ha₁ t x)) (ha t x).le (sub_add_cancel _ _)
    rw [show w t x = (1 - a t x) • (h : ℂ) + a t x • z x by
      simp only [w, sub_smul, one_smul, smul_sub]; abel]
    exact hv
  have hne (t : unitInterval) (x : V) : w t x ≠ h := by
    intro he
    have hsmul : a t x • (z x - h) = 0 := add_eq_left.mp he
    have hzeq := sub_eq_zero.mp ((smul_eq_zero.mp hsmul).resolve_left (ha t x).ne')
    exact x.property.2 (UpperHalfPlane.coe_injective hzeq)
  let u (t : unitInterval) (x : V) : ℍ := ⟨w t x,
    im_pos_of_dist_center_le (inBall (hr.trans_le hrs) t x x.property.1).le⟩
  have hu (t : unitInterval) (x : V) : u t x ∈ ball h s \ {h} :=
    ⟨dist_lt_iff_dist_coe_center_lt.2 (inBall (hr.trans_le hrs) t x x.property.1),
      fun heq => hne t x (congrArg UpperHalfPlane.coe heq)⟩
  let H : C(unitInterval × V, V) :=
    ⟨fun tx => ⟨⟨u tx.1 tx.2, puncturedBall_subset_holeComplement hisol (hu _ _)⟩, hu _ _⟩,
      ((isEmbedding_coe.continuous_iff.2 cw).subtype_mk _).subtype_mk _⟩
  apply CoveringComponent.bijective_enlarge_of_homotopy hp _ H
  · intro x
    apply Subtype.ext
    apply Subtype.ext
    apply UpperHalfPlane.ext
    simp [H, u, w, a, z]
  · intro x
    refine ⟨dist_lt_iff_dist_coe_center_lt.2 ?_, (hu 1 x).2⟩
    have hshort : k x * dist (z x) h < m := by
      rw [show k x * dist (z x) h = (m * dist (z x) h) / (m + dist (z x) h) by
        dsimp [k]; ring]
      apply (div_lt_iff₀ (denom x)).2
      nlinarith [sq_pos_of_pos hm]
    have hlen : dist (w 1 x) (h : ℂ) = k x * dist (z x) h := by
      simp [w, a, dist_eq_norm, abs_of_pos (hk x)]
    have htri := dist_triangle (w 1 x) (h : ℂ) (h.center r)
    rw [hlen] at htri
    dsimp only [m] at hshort
    exact lt_of_le_of_lt htri (by linarith)
  · intro t x hx
    exact ⟨dist_lt_iff_dist_coe_center_lt.2 (inBall hr t x hx.1), (hu t x).2⟩

/-- A fibre-transitive deck group acts transitively on all punctures above the same hole. -/
theorem exists_deckPerm_eq_puncture {G : Type*} [Group G] [MulAction G E]
    [ContinuousConstSMul G E] {p : E → holeComplement d} (hp : IsCoveringMap p)
    (hdeck : ∀ (g : G) e, p (g • e) = p e)
    (htrans : ∀ x y, p x = p y → ∃ g : G, g • x = y) (hr : 0 < r)
    (hisol : ∀ ε ≠ δ, Disjoint (ball (hole d δ.toReal) r) (rootCut d ε))
    (c b : Puncture p (hole d δ.toReal) r) : ∃ g : G, CoveringComponent.deckPerm hdeck _ g c = b :=
  CoveringComponent.exists_deckPerm_eq hdeck htrans hp (isPathConnected_punctureRegion hr hisol) c b

end AlgebraicGeometry.K3.PicardRankOne
