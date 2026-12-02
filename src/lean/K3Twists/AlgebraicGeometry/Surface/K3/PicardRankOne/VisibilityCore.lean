/-
Copyright (c) 2026 Chris Dare. All rights reserved.
Released under the MIT license.
-/
import K3Twists.AlgebraicGeometry.Surface.K3.PicardRankOne.SignatureTwoOne
import K3Twists.CategoryTheory.Triangulated.StabilityCondition.Visibility

/-!
# The rank-one inputs as an instance of visibility without points

`VisibilityHypotheses` collects the inputs of the lemma "visibility on the cover" for a K3 surface
of Picard rank one. Its fields split into a core, which is
`CategoryTheory.Triangulated.VisibilityCore` (classes, charges, stable and semistable objects,
factors, the rigid-factor lemma, `pairing_nonneg`, openness and closedness, roots of marked
holes, sight, path lifting, spheres and their stability near the hole), and a rank-one K3
extension (`sphere_injective`, `exists_stable`, the action of autoequivalences, the skyscraper
sheaf and the geometric chamber). This file gives the map from the first to the second:
`VisibilityHypotheses.toVisibilityCore`.

The real classes are `MukaiVector ℝ` with the Mukai form `mukaiForm d` of signature `(2, 1)`
(`signatureTwoOneModel_mukaiForm`); the period point of `σ` is the kernel vector
`κ = (1, b, dt)` of `(b, t) = base σ`; the half of the period points is that of `κ₀ = (1, 0, d)`,
and a root lies in it exactly when its rank is positive (`pairing_halfVector_neg_iff`). The
straight segment from `(b, t)` to a puncture in the parabola chart is the segment of
`Mukai.SegmentClear` (`segmentClear_iff_mukai`), by `puncture_mem_segment_iff`.

## Main declarations

* `modelChargeLinear`: the geometric charge `Z_p` as a real-linear map;
* `realRoots d`: the real images of the integral roots;
* `segmentClear_iff_mukai`: the two notions of a clear segment agree;
* `VisibilityHypotheses.toVisibilityCore`: the core of the rank-one inputs, so that
  `VisibilityCore.stable_sphere_of_sees`, `VisibilityCore.segmentClear_of_stable` and
  `VisibilityCore.exists_sees_of_stable` apply to a K3 surface of Picard rank one.
-/

noncomputable section

namespace AlgebraicGeometry.K3.PicardRankOne

open MukaiVector Complex CategoryTheory.Triangulated

/-- The geometric charge `Z_p` on real classes as a real-linear map. -/
def modelChargeLinear (d : ℝ) (p : ℝ × ℝ) : MukaiVector ℝ →ₗ[ℝ] ℂ where
  toFun := modelCharge d p
  map_add' := modelCharge_add d p
  map_smul' a v := by rw [modelCharge_smul, RingHom.id_apply, Complex.real_smul]

/-- The real images of the integral roots. -/
def realRoots (d : ℤ) : Set (MukaiVector ℝ) := toReal '' {δ | IsRoot d δ}

/-- The kernel vector `κ₀ = (1, 0, d)` of the point `(0, 1)`, naming the half of the period
points. -/
def halfVector (d : ℝ) : MukaiVector ℝ := kernelVector d (0, 1)

lemma mukaiForm_toReal (d : ℤ) (v w : MukaiVector ℤ) :
    mukaiForm (d : ℝ) v.toReal w.toReal = pairing d v w := by
  rw [mukaiForm_apply, pairing_toReal]

lemma pairing_halfVector_kernelVector (d : ℝ) (p : ℝ × ℝ) :
    pairing d (halfVector d) (kernelVector d p) = -(d * (p.2 + 1)) := by
  simp only [pairing, halfVector, kernelVector]
  ring

lemma pairing_halfVector_point (d : ℝ) : pairing d (halfVector d) point = -1 := by
  simp [pairing, halfVector, kernelVector, point]

variable {d : ℤ}

lemma mukaiForm_self_of_mem_realRoots {v : MukaiVector ℝ} (hv : v ∈ realRoots d) :
    mukaiForm (d : ℝ) v v = -2 := by
  obtain ⟨δ, hδ, rfl⟩ := hv
  rw [mukaiForm_toReal, show pairing d δ δ = -2 from hδ]
  norm_num

/-- **The half of a root is its sign of rank**: a root `δ` has `⟨κ₀, δ⟩ < 0` exactly when
`r(δ) > 0`. The point class `(0, 0, 1)` is isotropic, lies in the closed half of `κ₀`, and pairs
with `δ` to `-r(δ)`. -/
theorem pairing_halfVector_neg_iff (hd : 0 < d) {δ : MukaiVector ℤ} (hδ : IsRoot d δ) :
    mukaiForm (d : ℝ) (halfVector d) δ.toReal < 0 ↔ 0 < δ.r := by
  have hM := signatureTwoOneModel_mukaiForm hd
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have hκ : mukaiForm (d : ℝ) (halfVector d) (halfVector d) < 0 := by
    simp only [mukaiForm_apply, pairing, halfVector, kernelVector]
    nlinarith
  have hδδ : mukaiForm (d : ℝ) δ.toReal δ.toReal = -2 :=
    mukaiForm_self_of_mem_realRoots ⟨δ, hδ, rfl⟩
  have hpt : mukaiForm (d : ℝ) point point ≤ 0 := by simp [pairing, point]
  have hκpt : mukaiForm (d : ℝ) (halfVector d) point < 0 := by
    rw [mukaiForm_apply, pairing_halfVector_point]; norm_num
  have hδpt : ∀ v : MukaiVector ℝ, mukaiForm (d : ℝ) v point = -v.r := by
    intro v; simp [pairing, point]
  have : FiniteDimensional ℝ (MukaiVector ℝ) := inferInstance
  constructor
  · intro h
    have := (Mukai.apply_nonpos_of_same_half _ hM.symm hM.finrank_eq hM.sigPos_eq hκ
      (by rw [hδδ]; norm_num) hpt h hκpt).2 (by rw [hδδ]; norm_num)
    rw [hδpt] at this
    simp only [toReal_r] at this
    exact_mod_cast neg_neg_iff_pos.mp this
  · intro hr
    have hne := Mukai.apply_root_ne_zero _ hM.symm hM.finrank_eq hM.sigPos_eq hκ hδδ
    by_contra hge
    push Not at hge
    have hpos : mukaiForm (d : ℝ) (halfVector d) (-δ.toReal) < 0 := by
      rw [map_neg, neg_lt_zero]; exact lt_of_le_of_ne hge (Ne.symm hne)
    have := (Mukai.apply_nonpos_of_same_half _ hM.symm hM.finrank_eq hM.sigPos_eq hκ
      (by simp only [map_neg, LinearMap.neg_apply, neg_neg, hδδ]; norm_num) hpt hpos hκpt).2
      (by simp only [map_neg, LinearMap.neg_apply, neg_neg, hδδ]; norm_num)
    rw [hδpt] at this
    simp only [neg_r, toReal_r, neg_neg] at this
    have : (δ.r : ℝ) < 0 := this
    have : δ.r < 0 := by exact_mod_cast this
    omega

/-- A root on the segment from `κ_p` to a root of positive rank has positive rank. -/
lemma r_pos_of_onSegment {p : ℝ × ℝ} {δ δ' : MukaiVector ℤ} (hr : 0 < δ.r) (hδ' : IsRoot d δ')
    (h : Mukai.OnSegment (kernelVector (d : ℝ) p) δ.toReal δ'.toReal) : 0 < δ'.r := by
  obtain ⟨l, m, hl, hm, heq⟩ := h
  have hr' : (δ'.r : ℝ) = l + m * δ.r := by
    have := congrArg MukaiVector.r heq
    simpa [kernelVector] using this
  by_contra hle
  push Not at hle
  have hle' : (δ'.r : ℝ) ≤ 0 := by exact_mod_cast hle
  have hr0 : (0 : ℝ) < δ.r := by exact_mod_cast hr
  have hl0 : l = 0 := by nlinarith
  have hm0 : m = 0 := by nlinarith
  subst hl0 hm0
  have hz : δ'.toReal = 0 := by simpa using heq
  have := mukaiForm_self_of_mem_realRoots (d := d) ⟨δ', hδ', rfl⟩
  rw [hz] at this
  simp at this

/-- **The two notions of a clear segment agree.** For a root `δ` of positive rank, the segment
from `p` to its puncture is clear in the parabola chart exactly when the segment from `κ_p` to
`δ` is clear among the real roots. -/
theorem segmentClear_iff_mukai (hd : 0 < d) (p : ℝ × ℝ) {δ : MukaiVector ℤ} (hr : 0 < δ.r) :
    SegmentClear d p δ ↔
      Mukai.SegmentClear (realRoots d) (kernelVector (d : ℝ) p) δ.toReal := by
  constructor
  · rintro h v ⟨δ', hδ', rfl⟩ hon
    have hr' := r_pos_of_onSegment hr hδ' hon
    rw [h δ' hδ' hr' ((puncture_mem_segment_iff hd hr hr' p).mpr hon)]
  · intro h δ' hδ' hr' hmem
    exact toReal_injective (h _ ⟨δ', hδ', rfl⟩ ((puncture_mem_segment_iff hd hr hr' p).mp hmem))

namespace VisibilityHypotheses

variable {Obj Stab Mark Γ : Type*} [AddAction ℤ Obj] [TopologicalSpace Stab] [Group Γ]
  [MulAction Γ Obj] [MulAction Γ Stab] (I : VisibilityHypotheses Obj Stab Mark Γ)

lemma charge_eq_modelChargeLinear (σ : Stab) (v : MukaiVector ℤ) :
    I.charge σ v = ((I.normalization σ).toLinearMap ∘ₗ modelChargeLinear I.d (I.base σ))
      v.toReal := by
  rw [I.charge_eq]
  rfl

lemma r_pos_of_mem_realRoots {v : MukaiVector ℝ} (hv : v ∈ realRoots I.d)
    (hh : mukaiForm (I.d : ℝ) (halfVector I.d) v < 0) : ∃ δ, IsRoot I.d δ ∧ 0 < δ.r ∧
      δ.toReal = v := by
  obtain ⟨δ, hδ, rfl⟩ := hv
  exact ⟨δ, hδ, (pairing_halfVector_neg_iff I.d_pos hδ).mp hh, rfl⟩

/-- **The core of the rank-one inputs**: visibility without points for a K3 surface of Picard
rank one, with real classes in `MukaiVector ℝ`. -/
def toVisibilityCore : VisibilityCore Obj Stab Mark (MukaiVector ℝ) where
  B := mukaiForm (I.d : ℝ)
  symm := (signatureTwoOneModel_mukaiForm I.d_pos).symm
  finrank_eq := (signatureTwoOneModel_mukaiForm I.d_pos).finrank_eq
  sigPos_eq := (signatureTwoOneModel_mukaiForm I.d_pos).sigPos_eq
  roots := realRoots I.d
  apply_self_of_mem_roots _ hv := mukaiForm_self_of_mem_realRoots hv
  neg_mem_roots := by
    rintro _ ⟨δ, hδ, rfl⟩
    exact ⟨-δ, I.isRoot_neg hδ, by ext <;> simp⟩
  half := halfVector I.d
  apply_half_self := by
    have hd' : (0 : ℝ) < I.d := by exact_mod_cast I.d_pos
    simp only [mukaiForm_apply, pairing, halfVector, kernelVector]
    nlinarith
  cl E := (I.cl E).toReal
  cl_vadd_one E := by rw [I.cl_vadd_one]; ext <;> simp
  Spherical := I.Spherical
  spherical_vadd := I.spherical_vadd
  cl_mem_roots E hE := ⟨I.cl E, I.isRoot_cl E hE, rfl⟩
  base σ := kernelVector (I.d : ℝ) (I.base σ)
  apply_base_self σ := by
    have hd' : (0 : ℝ) < I.d := by exact_mod_cast I.d_pos
    have hp := I.base_mem σ
    simp only [mukaiForm_apply, pairing, kernelVector]
    nlinarith [sq_nonneg (I.base σ).1]
  apply_half_base σ := by
    have hd' : (0 : ℝ) < I.d := by exact_mod_cast I.d_pos
    have hp := I.base_mem σ
    rw [mukaiForm_apply, pairing_halfVector_kernelVector]
    nlinarith [sq_nonneg (I.base σ).1]
  charge σ := (I.normalization σ).toLinearMap ∘ₗ modelChargeLinear I.d (I.base σ)
  charge_eq_zero_iff σ v := by
    have hd' : (I.d : ℝ) ≠ 0 := by exact_mod_cast I.d_pos.ne'
    simp only [LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply,
      LinearEquiv.map_eq_zero_iff]
    change modelCharge _ _ v = 0 ↔ _
    rw [modelCharge_eq_zero_iff hd' (I.base_mem σ)]
    constructor
    · intro h; exact ⟨v.r, h⟩
    · rintro ⟨t, rfl⟩
      ext <;> simp [kernelVector]
  charge_ne_zero σ := by
    rintro _ ⟨δ, hδ, rfl⟩
    rw [← charge_eq_modelChargeLinear]
    exact I.charge_ne_zero σ δ hδ
  finite_obstacles σ := by
    rintro _ ⟨δ, hδ, rfl⟩ hh
    have hr := (pairing_halfVector_neg_iff I.d_pos hδ).mp hh
    have hpos : 0 < height (I.base σ) := by rw [height]; linarith [I.base_mem σ]
    refine ((finite_obstacles I.d_pos hpos hδ hr.ne').image toReal).subset ?_
    rintro _ ⟨⟨δ', hδ', rfl⟩, hon, -⟩
    have hr' := r_pos_of_onSegment hr hδ' hon
    exact ⟨δ', ⟨hδ', hr', (puncture_mem_segment_iff I.d_pos hr hr' _).mpr hon⟩, rfl⟩
  Semistable := I.Semistable
  Stable := I.Stable
  semistable_of_stable := I.semistable_of_stable
  stable_vadd := I.stable_vadd
  phase := I.phase
  phase_vadd := I.phase_vadd
  charge_cl σ E hE := by
    obtain ⟨m, hm, h⟩ := I.charge_cl σ E hE
    exact ⟨m, hm, by rw [← charge_eq_modelChargeLinear]; exact h⟩
  factors := I.factors
  factors_stable := I.factors_stable
  factors_sum σ E hE := by
    rw [← I.factors_sum σ E hE, toReal_listSum, List.map_map]
    rfl
  stable_of_length_factors := I.stable_of_length_factors
  spherical_of_mem_factors := I.spherical_of_mem_factors
  pairing_nonneg σ E F hE hF hph hne := by
    rw [mukaiForm_toReal]
    exact_mod_cast I.pairing_nonneg σ E F hE hF hph hne
  isOpen_stable := I.isOpen_stable
  isClosed_semistable := I.isClosed_semistable
  root ℓ := (I.root ℓ).toReal
  root_mem ℓ := ⟨I.root ℓ, I.isRoot_root ℓ, rfl⟩
  apply_half_root ℓ := (pairing_halfVector_neg_iff I.d_pos (I.isRoot_root ℓ)).mpr (I.root_r_pos ℓ)
  Sees := I.Sees
  segmentClear_of_sees σ ℓ h :=
    (segmentClear_iff_mukai I.d_pos _ (I.root_r_pos ℓ)).mp (I.segmentClear_of_sees σ ℓ h)
  exists_sees σ := by
    rintro _ ⟨δ, hδ, rfl⟩ hh hclear
    have hr := (pairing_halfVector_neg_iff I.d_pos hδ).mp hh
    obtain ⟨ℓ, hℓ, hs⟩ := I.exists_sees σ δ hδ hr ((segmentClear_iff_mukai I.d_pos _ hr).mpr hclear)
    exact ⟨ℓ, by rw [hℓ], hs⟩
  isPreconnected_sees := I.isPreconnected_sees
  sphere := I.sphere
  spherical_sphere := I.spherical_sphere
  cl_sphere ℓ := by simp only [I.cl_sphere]
  exists_stable_sphere := I.exists_stable_sphere

end VisibilityHypotheses

end AlgebraicGeometry.K3.PicardRankOne
