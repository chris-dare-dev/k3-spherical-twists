/-
Copyright (c) 2026 Chris Dare. All rights reserved.
Released under the MIT license.
-/
import K3Twists.AlgebraicGeometry.Surface.K3.PicardRankOne.Sight
import K3Twists.AlgebraicGeometry.Surface.K3.PicardRankOne.VisibilityOnCover

/-!
# Visibility on the cover: holes on the sight line and one stable sphere

Consequences of `VisibilityHypotheses`, stated on the upper half-plane rather than on the chart:

* `exists_hole_of_semistable_of_not_stable`: if a spherical object whose class `δ` has positive
  rank is semistable but not stable at `σ` over `z`, some hole other than that of `δ` lies on the
  open geodesic segment from `z` to the hole of `δ`;
* `not_stable_of_not_segmentClear`: if the segment from `z` to the hole of `δ` contains another
  hole, no spherical object of class `±δ` is stable at `σ`;
* `exists_stable_of_segmentClear`, `exists_vadd_two_mul_eq_of_stable`: if it contains no other
  hole, some spherical object of class `δ` is stable at `σ`, its sphere is the one whose marked
  puncture `σ` sees, and two stable spherical objects of class `δ` differ by an even shift.

The last two items are for spherical objects; that a stable object whose class is a root is
spherical follows from Schur's lemma and Riemann–Roch in
`K3Twists.AlgebraicGeometry.Surface.K3.PicardRankOne.StableRootVisibility`.
-/

noncomputable section

namespace AlgebraicGeometry.K3.PicardRankOne

open MukaiVector UpperHalfPlane

namespace VisibilityHypotheses

variable {Obj Stab Mark Γ : Type*} [AddAction ℤ Obj] [TopologicalSpace Stab] [Group Γ]
  [MulAction Γ Obj] [MulAction Γ Stab] (I : VisibilityHypotheses Obj Stab Mark Γ)

/-- The point of the upper half-plane over `σ`. -/
def basePointUHP (σ : Stab) : ℍ := ofProjectiveModel (I.base σ) (I.base_mem σ)

lemma projectiveModel_basePointUHP (σ : Stab) : projectiveModel (I.basePointUHP σ) = I.base σ :=
  projectiveModel_ofProjectiveModel _ _

lemma projectiveModel_hole_eq_puncture {δ : MukaiVector ℤ} (hδ : IsRoot I.d δ) (hr : 0 < δ.r) :
    projectiveModel (hole I.d δ.toReal) = puncture I.d δ :=
  projectiveModel_hole (by exact_mod_cast I.d_pos) (isRoot_toReal.2 hδ) (by simpa using hr.ne')

/-- In the chart: a root of positive rank other than `δ` with its puncture on the segment from
`base σ` to that of `δ` has its hole on the open geodesic segment from the point over `σ` to the
hole of `δ`. -/
theorem hole_mem_geodesic_of_mem_segment {σ : Stab} {δ δ' : MukaiVector ℤ} (hδ : IsRoot I.d δ)
    (hr : 0 < δ.r) (hδ' : IsRoot I.d δ') (hr' : 0 < δ'.r) (hne : δ' ≠ δ)
    (hmem : puncture I.d δ' ∈ segment ℝ (I.base σ) (puncture I.d δ)) :
    hole I.d δ'.toReal ≠ I.basePointUHP σ ∧ hole I.d δ'.toReal ≠ hole I.d δ.toReal ∧
      dist (I.basePointUHP σ) (hole I.d δ'.toReal) + dist (hole I.d δ'.toReal) (hole I.d δ.toReal) =
        dist (I.basePointUHP σ) (hole I.d δ.toReal) := by
  refine ⟨?_, ?_, ?_⟩
  · intro h
    have := congrArg projectiveModel h
    rw [projectiveModel_hole_eq_puncture I hδ' hr', projectiveModel_basePointUHP] at this
    exact I.base_ne_puncture σ hδ' hr'.ne' this.symm
  · intro h
    have := congrArg projectiveModel h
    rw [projectiveModel_hole_eq_puncture I hδ' hr',
      projectiveModel_hole_eq_puncture I hδ hr] at this
    exact hne (eq_of_toModel_eq I.d_pos hδ' hδ hr' hr this)
  · rw [dist_add_dist_eq_iff, projectiveModel_basePointUHP,
      projectiveModel_hole_eq_puncture I hδ' hr',
      projectiveModel_hole_eq_puncture I hδ hr]
    exact hmem

/-- **A hole on the sight line.** If a spherical object `E` whose class (made positive) is `δ` is
semistable but not stable at `σ`, some root `δ' ≠ δ` of positive rank has its hole on the open
geodesic segment from the point over `σ` to the hole of `δ`. -/
theorem exists_hole_of_semistable_of_not_stable {σ : Stab} {E : Obj} (hE : I.Spherical E)
    (hss : I.Semistable σ E) (hns : ¬I.Stable σ E) :
    ∃ δ' : MukaiVector ℤ, IsRoot I.d δ' ∧ 0 < δ'.r ∧ δ' ≠ I.posClass E ∧
      hole I.d δ'.toReal ≠ I.basePointUHP σ ∧ hole I.d δ'.toReal ≠ hole I.d (I.posClass E).toReal ∧
      dist (I.basePointUHP σ) (hole I.d δ'.toReal) +
          dist (hole I.d δ'.toReal) (hole I.d (I.posClass E).toReal) =
        dist (I.basePointUHP σ) (hole I.d (I.posClass E).toReal) := by
  have hclear : ¬SegmentClear I.d (I.base σ) (I.posClass E) :=
    fun h => hns (I.stable_of_semistable_of_segmentClear hE hss h)
  unfold SegmentClear at hclear
  push Not at hclear
  obtain ⟨δ', hδ', hr', hmem, hne⟩ := hclear
  exact ⟨δ', hδ', hr', hne, I.hole_mem_geodesic_of_mem_segment (I.isRoot_posClass hE)
    (I.posClass_r_pos hE) hδ' hr' hne hmem⟩

/-- **Not visible, not stable.** If the segment from `base σ` to the puncture of a root `δ` of
positive rank is not clear, no spherical object whose class is `±δ` is stable at `σ`. -/
theorem not_stable_of_not_segmentClear {σ : Stab} {E : Obj} {δ : MukaiVector ℤ} (hE : I.Spherical E)
    (hcl : I.posClass E = δ) (hclear : ¬SegmentClear I.d (I.base σ) δ) : ¬I.Stable σ E := by
  intro hst
  exact hclear (hcl ▸ I.segmentClear_of_stable hE hst)

/-- **Visible, one stable sphere: existence.** If the segment from `base σ` to the puncture of a
root `δ` of positive rank is clear, `σ` sees a marked puncture over `δ` and its sphere, of class
`δ`, is stable at `σ`. -/
theorem exists_stable_of_segmentClear {σ : Stab} {δ : MukaiVector ℤ} (hδ : IsRoot I.d δ)
    (hr : 0 < δ.r) (hclear : SegmentClear I.d (I.base σ) δ) :
    ∃ ℓ : Mark, I.root ℓ = δ ∧ I.Sees σ ℓ ∧ I.Spherical (I.sphere ℓ) ∧
      I.cl (I.sphere ℓ) = δ ∧ I.Stable σ (I.sphere ℓ) := by
  obtain ⟨ℓ, hℓ, hsees⟩ := I.exists_sees σ δ hδ hr hclear
  exact ⟨ℓ, hℓ, hsees, I.spherical_sphere ℓ, (I.cl_sphere ℓ).trans hℓ,
    I.stable_sphere_of_sees hsees⟩

/-- **Visible, one stable sphere: uniqueness.** Two stable spherical objects of the same class
differ by an even shift; only the second needs to be known spherical. -/
theorem exists_vadd_two_mul_eq_of_stable {σ : Stab} {E F : Obj}
    (hF : I.Spherical F) (hstE : I.Stable σ E) (hstF : I.Stable σ F) (hcl : I.cl E = I.cl F) :
    ∃ k : ℤ, F = (2 * k) +ᵥ E := by
  obtain ⟨j, hj, hev⟩ := I.exists_phase_sub (I.semistable_of_stable σ E hstE)
    (I.semistable_of_stable σ F hstF) (c := 1) (by rw [hcl]; simp)
  obtain ⟨k, hk⟩ := hev.1 one_pos
  refine ⟨k, ?_⟩
  have hshift : I.Stable σ ((2 * k) +ᵥ E) := I.stable_vadd σ _ E hstE
  refine (I.eq_of_stable_of_cl_eq hF hstF hshift ?_ ?_)
  · rw [show (2 * k : ℤ) = 2 * k from rfl, I.cl_vadd_two_mul, hcl]
  · rw [I.phase_vadd]
    push_cast
    rw [hk] at hj
    push_cast at hj
    linarith

end VisibilityHypotheses

end AlgebraicGeometry.K3.PicardRankOne
