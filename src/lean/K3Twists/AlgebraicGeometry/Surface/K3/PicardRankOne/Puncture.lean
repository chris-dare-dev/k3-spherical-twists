/-
Copyright (c) 2026 Chris Dare. All rights reserved.
Released under the MIT license.
-/
import K3Twists.AlgebraicGeometry.Surface.K3.PicardRankOne.RootCuts
import Mathlib.Analysis.Complex.Convex
import K3Twists.Topology.Covering.LiftedEnd

/-!
# Punctures and cusps in the rank-one cover

Over the complement of the integral root holes, a puncture is a connected component
above a punctured hyperbolic ball. A cusp over infinity is a connected component above
the high horoball. Visibility requires the hyperbolic sight line to avoid every hole
and its lift from the given point to enter the specified component.
-/

noncomputable section

open Filter Set Topology UpperHalfPlane

namespace AlgebraicGeometry.K3.PicardRankOne

open MukaiVector

/-- The upper half-plane with all positive-rank integral root holes removed. -/
def holeComplement (d : ℤ) : Set ℍ :=
  {z | ∀ δ : MukaiVector ℤ, IsRoot d δ → 0 < δ.r → z ≠ hole d δ.toReal}

/-- The punctured hyperbolic ball in the base of the cover. -/
def punctureRegion {d : ℤ} (h : ℍ) (r : ℝ) : Set (holeComplement d) :=
  Subtype.val ⁻¹' (Metric.ball h r \ {h})

/-- The high horoball in the base of the cover. -/
def infinityRegion (d : ℤ) : Set (holeComplement d) :=
  {z | 1 / √(d : ℝ) < z.val.im}

theorem mem_holeComplement_of_high {d : ℤ} (hd : 0 < d) {z : ℍ}
    (hz : 1 / √(d : ℝ) < z.im) : z ∈ holeComplement d := by
  intro δ hδ hr heq
  exact (not_lt_of_ge (im_hole_le hd hδ hr)) (heq ▸ hz)

variable {d : ℤ} {E : Type*} [TopologicalSpace E]

/-- A marked puncture over a hole, as represented by a disc of radius `r`. -/
abbrev Puncture (p : E → holeComplement d) (h : ℍ) (r : ℝ) :=
  CoveringComponent p (punctureRegion h r)

/-- A marked cusp over infinity. -/
abbrev CuspAtInfinity (p : E → holeComplement d) :=
  CoveringComponent p (infinityRegion d)

/-- The Euclidean disc tangent to the real axis at `ξ` with diameter `W`, viewed
as a horoball in the complement of the holes. -/
def finiteCuspRegion (d : ℤ) (ξ W : ℝ) : Set (holeComplement d) :=
  {z | Complex.normSq ((z.val : ℂ) - ξ) < W * z.val.im}

/-- The marked cusps over a finite endpoint represented by the given horoball. -/
abbrev CuspAtFinite (p : E → holeComplement d) (ξ W : ℝ) :=
  CoveringComponent p (finiteCuspRegion d ξ W)

/-- A lift of a base homeomorphism carrying the high horoball to a finite horoball
carries its marked cusps bijectively to the marks over the new ideal endpoint. -/
def transportCusp {E' : Type*} [TopologicalSpace E'] {p : E → holeComplement d}
    {p' : E' → holeComplement d} (f : E ≃ₜ E') (g : holeComplement d ≃ₜ holeComplement d)
    (hfg : ∀ e, p' (f e) = g (p e)) {ξ W : ℝ}
    (hg : g '' infinityRegion d = finiteCuspRegion d ξ W) :
    CuspAtInfinity p ≃ CuspAtFinite p' ξ W :=
  CoveringComponent.equiv f (fun e => by
    rw [hfg, ← hg]
    constructor
    · exact fun he => ⟨p e, he, rfl⟩
    · rintro ⟨x, hx, hxe⟩
      exact g.injective hxe ▸ hx)

private def sightTime (t : ℝ) : ℝ := 1 - Real.exp (-max t 0)

private theorem sightTime_mem (t : ℝ) : sightTime t ∈ Ico 0 1 :=
  ⟨sub_nonneg.2 (Real.exp_le_one_iff.2 (neg_nonpos.2 (le_max_right t 0))),
    sub_lt_self 1 (Real.exp_pos _)⟩

private theorem tendsto_sightTime : Tendsto sightTime atTop (𝓝 1) := by
  have h : Tendsto (fun t : ℝ => max t 0) atTop atTop :=
    tendsto_atTop_mono (fun t => le_max_left t 0) tendsto_id
  unfold sightTime
  simpa [Function.comp_def] using
    (Real.tendsto_exp_neg_atTop_nhds_zero.comp h).const_sub 1

/-- The geodesic towards a finite endpoint, run with initial point at zero and
parameter increasing to the endpoint at positive infinity. -/
def sightRay (z : ℍ) (w : ℂ) : C(ℝ, ℍ) where
  toFun t := ⟨sightPath z w (sightTime t), sightPath_im_pos z w (sightTime_mem t)⟩
  continuous_toFun := isEmbedding_coe.continuous_iff.2
    ((continuous_sightPath z w).comp (show Continuous sightTime by unfold sightTime; fun_prop))

@[simp] theorem sightRay_zero (z : ℍ) (w : ℂ) : sightRay z w 0 = z :=
  UpperHalfPlane.ext (by simp [sightRay, sightTime])

/-- The ray runs through every parameter of the sight segment before the endpoint. -/
theorem range_coe_sightRay (z : ℍ) (w : ℂ) :
    Set.range (fun t => (sightRay z w t : ℂ)) = sightPath z w '' Set.Ico 0 1 := by
  ext v
  constructor
  · rintro ⟨t, rfl⟩
    exact ⟨sightTime t, sightTime_mem t, rfl⟩
  · rintro ⟨b, ⟨hb, hb'⟩, rfl⟩
    have hpos : 0 < 1 - b := sub_pos.2 hb'
    have hlog : Real.log (1 - b) ≤ 0 := Real.log_nonpos hpos.le (sub_le_self _ hb)
    refine ⟨-Real.log (1 - b), congrArg (sightPath z w) ?_⟩
    simp [sightTime, max_eq_left (neg_nonneg.2 hlog), Real.exp_log hpos]

/-- The parametrized ray runs along the hyperbolic segment to an interior target. -/
theorem dist_sightRay_add_dist (z h : ℍ) (t : ℝ) :
    dist z (sightRay z h t) + dist (sightRay z h t) h = dist z h :=
  dist_add_dist_sightPath (sightTime_mem t).1 (sightTime_mem t).2.le le_rfl rfl
    (sightPath_one z h.im_pos.le).symm

/-- The interior points of the segment converge to its target in the hyperbolic metric. -/
theorem tendsto_sightRay (z h : ℍ) : Tendsto (sightRay z h) atTop (𝓝 h) := by
  apply isEmbedding_coe.tendsto_nhds_iff.2
  change Tendsto (sightPath z h ∘ sightTime) atTop (𝓝 (h : ℂ))
  simpa only [sightPath_one z h.im_pos.le] using
    ((continuous_sightPath z h).tendsto 1).comp tendsto_sightTime

/-- The complex limit of the sight ray, also for an endpoint on the real axis. -/
theorem tendsto_coe_sightRay (z : ℍ) {w : ℂ} (hw : 0 ≤ w.im) :
    Tendsto (fun t => (sightRay z w t : ℂ)) atTop (𝓝 w) := by
  change Tendsto (sightPath z w ∘ sightTime) atTop (𝓝 w)
  simpa only [sightPath_one z hw] using
    ((continuous_sightPath z w).tendsto 1).comp tendsto_sightTime

/-- Successive points of a sight ray are metrically ordered even when the endpoint is ideal. -/
theorem dist_sightRay_add_dist_sightRay (z : ℍ) (w : ℂ) {s t : ℝ} (hst : s ≤ t) :
    dist z (sightRay z w s) + dist (sightRay z w s) (sightRay z w t) = dist z (sightRay z w t) :=
  dist_add_dist_sightPath (sightTime_mem s).1 (sub_le_sub_left
    (Real.exp_le_exp.2 (neg_le_neg (max_le_max_right 0 hst))) 1) (sightTime_mem t).2.le rfl rfl

/-- The geodesic to a finite ideal endpoint eventually enters every horoball based there. -/
theorem eventually_sightRay_finiteHoroball (z : ℍ) (ξ : ℝ) {W : ℝ} (hW : 0 < W) :
    ∀ᶠ t in atTop, Complex.normSq ((sightRay z ξ t : ℂ) - ξ) < W * (sightRay z ξ t).im := by
  let D := Complex.normSq ((z : ℂ) - ξ)
  have him : Tendsto (fun t => (sightRay z ξ t).im) atTop (𝓝 0) :=
    Complex.continuous_im.continuousAt.tendsto.comp
      (tendsto_coe_sightRay z (w := (ξ : ℂ)) (by simp))
  have hsmall : ∀ᶠ t in atTop, D * (sightRay z ξ t).im < W * z.im ^ 2 :=
    ((show Tendsto (fun t => D * (sightRay z ξ t).im) atTop (𝓝 0) by
      simpa using him.const_mul D)).eventually_lt_const (mul_pos hW (sq_pos_of_pos z.im_pos))
  filter_upwards [hsmall] with t ht
  let b := sightTime t
  let v := sightRay z ξ t
  have hb : 0 ≤ b := (sightTime_mem t).1
  have hb' : 0 < 1 - b := sub_pos.2 (sightTime_mem t).2
  have hs : 0 ≤ (1 - b) * z.im ^ 2 + b * 0 ^ 2 + b * (1 - b) * (ξ - z.re) ^ 2 := by positivity
  have hv : v.im ^ 2 = (1 - b) * z.im ^ 2 + b * (1 - b) * (ξ - z.re) ^ 2 := by
    have himv : v.im = Real.sqrt ((1 - b) * z.im ^ 2 + b * 0 ^ 2 +
        b * (1 - b) * (ξ - z.re) ^ 2) := by
      simp [v, sightRay, sightPath]
      change √((1 - b) * z.im ^ 2 + b * (ξ : ℂ).im ^ 2 +
        b * (1 - b) * ((ξ : ℂ).re - z.re) ^ 2) = _
      simp
    simpa [himv] using Real.sq_sqrt hs
  have hre : v.re = z.re + b * (ξ - z.re) := by simp [v, b, sightRay, sightPath]
  have hN : Complex.normSq ((v : ℂ) - ξ) = (1 - b) * D := by
    simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.ofReal_re,
      Complex.ofReal_im, UpperHalfPlane.coe_re, UpperHalfPlane.coe_im, sub_zero, hre, D]
    nlinarith only [hv]
  have hbound : (1 - b) * z.im ^ 2 ≤ v.im ^ 2 := by
    rw [hv]
    exact le_add_of_nonneg_right (mul_nonneg (mul_nonneg hb hb'.le) (sq_nonneg _))
  have hmul := mul_le_mul_of_nonneg_left hbound (Complex.normSq_nonneg ((z : ℂ) - ξ))
  have hlt := mul_lt_mul_of_pos_right ht v.im_pos
  change Complex.normSq ((v : ℂ) - ξ) < W * v.im
  rw [hN]
  apply (mul_lt_mul_iff_left₀ (sq_pos_of_pos z.im_pos)).1
  change D * v.im < W * z.im ^ 2 at ht
  change D * ((1 - b) * z.im ^ 2) ≤ D * v.im ^ 2 at hmul
  nlinarith only [hmul, (show D * v.im * v.im < W * z.im ^ 2 * v.im from hlt)]

/-- The vertical hyperbolic ray pointing towards infinity. -/
def infinityRay (z : ℍ) : C(ℝ, ℍ) where
  toFun t := ⟨⟨z.re, z.im + max t 0⟩, add_pos_of_pos_of_nonneg z.im_pos (le_max_right t 0)⟩
  continuous_toFun := isEmbedding_coe.continuous_iff.2
    (show Continuous (fun t : ℝ => Complex.mk z.re (z.im + max t 0)) by
      simp_rw [Complex.mk_eq_add_mul_I]
      fun_prop)

@[simp] theorem infinityRay_zero (z : ℍ) : infinityRay z 0 = z :=
  UpperHalfPlane.ext (Complex.ext (by rfl) (by simp [infinityRay]))

theorem eventually_infinityRay_high (z : ℍ) (a : ℝ) :
    ∀ᶠ t : ℝ in atTop, a < (infinityRay z t).im := by
  filter_upwards [eventually_gt_atTop (a - z.im)] with t ht
  change a < z.im + max t 0
  linarith [le_max_left t 0]

/-- A hole-free path regarded as a path in the base of the covering. -/
def pathInComplement (γ : C(ℝ, ℍ)) (hγ : ∀ t, γ t ∈ holeComplement d) :
    C(ℝ, holeComplement d) :=
  ⟨fun t => ⟨γ t, hγ t⟩, γ.continuous.subtype_mk _⟩

/-- The base path misses all holes and its lift from `e` eventually lies in the mark `c`. -/
def VisibleAlong {p : E → holeComplement d} {U : Set (holeComplement d)}
    (γ : C(ℝ, ℍ)) (e : E) (c : CoveringComponent p U) : Prop :=
  ∃ hγ : ∀ t, γ t ∈ holeComplement d, CoveringComponent.Enters (pathInComplement γ hγ) e c

/-- Visibility of a marked puncture along the geodesic segment to its hole. -/
def VisiblePuncture {p : E → holeComplement d} {h : ℍ} {r : ℝ} (e : E) (c : Puncture p h r) :
    Prop := VisibleAlong (sightRay (p e).val h) e c

/-- Visibility of a marked cusp over infinity along the upward vertical geodesic. -/
def VisibleCuspAtInfinity {p : E → holeComplement d} (e : E) (c : CuspAtInfinity p) :
    Prop := VisibleAlong (infinityRay (p e).val) e c

/-- Visibility of a marked cusp over a finite ideal endpoint. -/
def VisibleCuspAtFinite {p : E → holeComplement d} {ξ W : ℝ} (e : E) (c : CuspAtFinite p ξ W) :
    Prop := VisibleAlong (sightRay (p e).val ξ) e c

/-- An unobstructed geodesic to a finite ideal endpoint sees a unique mark above its horoball. -/
theorem existsUnique_visibleCuspAtFinite {p : E → holeComplement d} (hp : IsCoveringMap p)
    (e : E) {ξ W : ℝ} (hW : 0 < W) (hγ : ∀ t, sightRay (p e).val ξ t ∈ holeComplement d) :
    ∃! c : CuspAtFinite p ξ W, VisibleCuspAtFinite e c := by
  let γ := pathInComplement (sightRay (p e).val ξ) hγ
  obtain ⟨c, hc, huniq⟩ := CoveringComponent.existsUnique_enters (U := finiteCuspRegion d ξ W)
    hp γ e (Subtype.ext (sightRay_zero _ _).symm) (eventually_sightRay_finiteHoroball _ _ hW)
  exact ⟨c, ⟨hγ, hc⟩, fun c' ⟨_, hc'⟩ => huniq c' hc'⟩

private theorem eventually_punctureRegion (z : ℍ) {h : ℍ} (hmiss : h ∉ holeComplement d)
    {r : ℝ} (hr : 0 < r) (hγ : ∀ t, sightRay z h t ∈ holeComplement d) :
    ∀ᶠ t in atTop, (pathInComplement (sightRay z h) hγ) t ∈ punctureRegion h r := by
  filter_upwards [(tendsto_sightRay z h).eventually (Metric.ball_mem_nhds h hr)] with t ht
  exact ⟨ht, fun heq => hmiss ((Set.mem_singleton_iff.1 heq) ▸ hγ t)⟩

/-- An unobstructed geodesic to a hole sees exactly one mark at every positive radius. -/
theorem existsUnique_visiblePuncture {p : E → holeComplement d} (hp : IsCoveringMap p) (e : E)
    {h : ℍ} (hmiss : h ∉ holeComplement d) {r : ℝ} (hr : 0 < r)
    (hγ : ∀ t, sightRay (p e).val h t ∈ holeComplement d) :
    ∃! c : Puncture p h r, VisiblePuncture e c := by
  let γ := pathInComplement (sightRay (p e).val h) hγ
  obtain ⟨c, hc, huniq⟩ := CoveringComponent.existsUnique_enters hp γ e
    (Subtype.ext (sightRay_zero _ _).symm) (eventually_punctureRegion _ hmiss hr hγ)
  exact ⟨c, ⟨hγ, hc⟩, fun c' ⟨_, hc'⟩ => huniq c' hc'⟩

theorem punctureRegion_mono {h : ℍ} {r s : ℝ} (hrs : r ≤ s) :
    punctureRegion (d := d) h r ⊆ punctureRegion h s :=
  preimage_mono (sdiff_subset_sdiff_left (Metric.ball_subset_ball hrs))

/-- Shrinking the disc selects exactly one visible mark over the original visible one. -/
theorem existsUnique_visiblePuncture_of_shrink {p : E → holeComplement d} (hp : IsCoveringMap p)
    (e : E) {h : ℍ} (hmiss : h ∉ holeComplement d) {r s : ℝ} (hr : 0 < r) (hrs : r ≤ s)
    {c : Puncture p h s} (hc : VisiblePuncture e c) :
    ∃! b : Puncture p h r, VisiblePuncture e b ∧
      CoveringComponent.enlarge (punctureRegion_mono hrs) b = c := by
  obtain ⟨hγ, hc⟩ := hc
  let γ := pathInComplement (sightRay (p e).val h) hγ
  obtain ⟨b, ⟨hb, hbc⟩, huniq⟩ := CoveringComponent.existsUnique_enters_of_shrink hp γ e
    (Subtype.ext (sightRay_zero _ _).symm) (punctureRegion_mono hrs)
    (eventually_punctureRegion _ hmiss hr hγ) hc
  exact ⟨b, ⟨⟨hγ, hb⟩, hbc⟩, fun b' ⟨⟨_, hb'⟩, hbc'⟩ => huniq b' ⟨hb', hbc'⟩⟩

/-- A positive integral root hole is missing from the base. -/
theorem hole_notMem_holeComplement {δ : MukaiVector ℤ} (hδ : IsRoot d δ) (hr : 0 < δ.r) :
    hole d δ.toReal ∉ holeComplement d := fun h => h δ hδ hr rfl

/-- An unobstructed vertical ray sees exactly one marked cusp above infinity. -/
theorem existsUnique_visibleCuspAtInfinity {p : E → holeComplement d} (hp : IsCoveringMap p)
    (e : E) (hγ : ∀ t, infinityRay (p e).val t ∈ holeComplement d) :
    ∃! c : CuspAtInfinity p, VisibleCuspAtInfinity e c := by
  let γ := pathInComplement (infinityRay (p e).val) hγ
  obtain ⟨c, hc, huniq⟩ := CoveringComponent.existsUnique_enters (U := infinityRegion d) hp γ e
    (Subtype.ext (infinityRay_zero _).symm) (eventually_infinityRay_high _ _)
  exact ⟨c, ⟨hγ, hc⟩, fun c' ⟨_, hc'⟩ => huniq c' hc'⟩

/-- From inside the high horoball the vertical ray automatically misses all the holes. -/
theorem existsUnique_visibleCuspAtInfinity_of_high {p : E → holeComplement d}
    (hp : IsCoveringMap p) (hd : 0 < d) (e : E) (he : p e ∈ infinityRegion d) :
    ∃! c : CuspAtInfinity p, VisibleCuspAtInfinity e c := by
  apply existsUnique_visibleCuspAtInfinity hp
  intro t
  exact mem_holeComplement_of_high hd (he.trans_le (le_add_of_nonneg_right (le_max_right t 0)))

/-- The high horoball remains path connected after restricting the base to the complement
of the root holes. -/
theorem isPathConnected_infinityRegion (hd : 0 < d) : IsPathConnected (infinityRegion d) := by
  let H := 1 / √(d : ℝ)
  have hH : 0 ≤ H := by positivity
  have h : IsPathConnected {z : ℍ | H < z.im} := by
    apply isEmbedding_coe.isInducing.isPathConnected_iff.2
    have himage : ((↑) : ℍ → ℂ) '' {z : ℍ | H < z.im} = {z : ℂ | H < z.im} := by
      ext z
      constructor
      · rintro ⟨w, hw, rfl⟩
        exact hw
      · intro hz
        exact ⟨⟨z, lt_of_le_of_lt hH hz⟩, hz, rfl⟩
    rw [himage]
    exact (convex_halfSpace_im_gt H).isPathConnected
      ⟨⟨0, H + 1⟩, by change H < H + 1; linarith⟩
  exact h.preimage_coe (fun _ hz => mem_holeComplement_of_high hd hz)

/-- A geometric section of the high horoball singles out its distinguished cusp. -/
theorem existsUnique_cusp_contains_section {p : E → holeComplement d} (hd : 0 < d)
    (s : C(infinityRegion d, E)) (hs : ∀ x, p (s x) = x.1) :
    ∃! c : CuspAtInfinity p, ∀ x, c.Contains (s x) :=
  CoveringComponent.existsUnique_contains_section (isPathConnected_infinityRegion hd).isConnected
    Subset.rfl s hs

section DeckAction

variable {G : Type*} [Group G] [MulAction G E] [ContinuousConstSMul G E]
  {p : E → holeComplement d} (hdeck : ∀ (g : G) e, p (g • e) = p e)

/-- Deck transformations preserve visibility along a specified sight line. -/
theorem visibleAlong_deckPerm_iff {U : Set (holeComplement d)} (g : G)
    (γ : C(ℝ, ℍ)) (e : E) (c : CoveringComponent p U) :
    VisibleAlong γ (g • e) (CoveringComponent.deckPerm hdeck U g c) ↔ VisibleAlong γ e c := by
  exact exists_congr fun _ => CoveringComponent.enters_deckPerm_iff hdeck g _ e c

/-- Deck transformations permute the visible punctures at a fixed root hole. -/
theorem visiblePuncture_deckPerm_iff {h : ℍ} {r : ℝ} (g : G) (e : E) (c : Puncture p h r) :
    VisiblePuncture (g • e) (CoveringComponent.deckPerm hdeck _ g c) ↔ VisiblePuncture e c := by
  unfold VisiblePuncture
  rw [hdeck]
  exact visibleAlong_deckPerm_iff hdeck g _ e c

/-- Deck transformations permute the visible cusps above infinity. -/
theorem visibleCuspAtInfinity_deckPerm_iff (g : G) (e : E) (c : CuspAtInfinity p) :
    VisibleCuspAtInfinity (g • e) (CoveringComponent.deckPerm hdeck _ g c) ↔
      VisibleCuspAtInfinity e c := by
  unfold VisibleCuspAtInfinity
  rw [hdeck]
  exact visibleAlong_deckPerm_iff hdeck g _ e c

/-- Deck transformations permute the visible cusps at a finite boundary point. -/
theorem visibleCuspAtFinite_deckPerm_iff {ξ W : ℝ} (g : G) (e : E) (c : CuspAtFinite p ξ W) :
    VisibleCuspAtFinite (g • e) (CoveringComponent.deckPerm hdeck _ g c) ↔
      VisibleCuspAtFinite e c := by
  unfold VisibleCuspAtFinite
  rw [hdeck]
  exact visibleAlong_deckPerm_iff hdeck g _ e c

end DeckAction

end AlgebraicGeometry.K3.PicardRankOne
