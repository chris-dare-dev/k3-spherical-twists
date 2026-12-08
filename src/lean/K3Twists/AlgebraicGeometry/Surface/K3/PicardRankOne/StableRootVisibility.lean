/-
Copyright (c) 2026 Chris Dare. All rights reserved.
Released under the MIT license.
-/
import K3Twists.AlgebraicGeometry.Surface.K3.PicardRankOne.VisibilityCorollaries
import K3Twists.AlgebraicGeometry.Surface.K3.PicardRankOne.VisibleSegment
import K3Twists.CategoryTheory.Triangulated.StabilityCondition.Rigid.StableSpherical

/-!
# Stable objects of a root class on the rank-one cover

A clear segment singles out a marked sphere. If the prescribed class has negative rank, its
representative is the shift by one of that sphere. The stable objects of the prescribed class
are exactly the even shifts of the representative.

For the converse, represent the isomorphism classes in a Hom-finite category with Serre functor
the shift by two. Schur's lemma and Riemann–Roch make every stable object of root class spherical.
The visibility theorem then excludes every stable object of the prescribed class when a hole
intervenes. The representatives need only realize stability at the one point in question.
-/

noncomputable section

namespace AlgebraicGeometry.K3.PicardRankOne.VisibilityHypotheses

open MukaiVector

variable {Obj Stab Mark Γ : Type*} [AddAction ℤ Obj] [TopologicalSpace Stab] [Group Γ]
  [MulAction Γ Obj] [MulAction Γ Stab] (I : VisibilityHypotheses Obj Stab Mark Γ)

/-- A segment in the chart is clear precisely when its open hyperbolic geodesic segment
contains no hole. The two inequalities exclude both endpoints. -/
theorem segmentClear_iff_no_hole_on_open_geodesic (σ : Stab) {δ : MukaiVector ℤ}
    (hδ : IsRoot I.d δ) (hr : 0 < δ.r) :
    SegmentClear I.d (I.base σ) δ ↔
      ¬∃ δ' : MukaiVector ℤ, IsRoot I.d δ' ∧ 0 < δ'.r ∧
        hole I.d δ'.toReal ≠ I.basePointUHP σ ∧ hole I.d δ'.toReal ≠ hole I.d δ.toReal ∧
        dist (I.basePointUHP σ) (hole I.d δ'.toReal) +
            dist (hole I.d δ'.toReal) (hole I.d δ.toReal) =
          dist (I.basePointUHP σ) (hole I.d δ.toReal) := by
  constructor
  · rintro hclear ⟨δ', hδ', hr', -, hne, hdist⟩
    rw [UpperHalfPlane.dist_add_dist_eq_iff, projectiveModel_basePointUHP,
      projectiveModel_hole_eq_puncture I hδ' hr', projectiveModel_hole_eq_puncture I hδ hr] at hdist
    exact hne (congrArg (fun v : MukaiVector ℤ => hole I.d v.toReal) (hclear δ' hδ' hr' hdist))
  · intro hnone δ' hδ' hr' hmem
    by_contra hne
    exact hnone ⟨δ', hδ', hr', I.hole_mem_geodesic_of_mem_segment hδ hr hδ' hr' hne hmem⟩

/-- Exactly one marked puncture above a root is visible from the given point when the
segment is clear. -/
theorem existsUnique_visible_mark_iff_segmentClear (σ : Stab) {δ : MukaiVector ℤ}
    (hδ : IsRoot I.d δ) (hr : 0 < δ.r) :
    (∃! ℓ : Mark, I.root ℓ = δ ∧ I.Sees σ ℓ) ↔ SegmentClear I.d (I.base σ) δ := by
  constructor
  · rintro ⟨ℓ, ⟨rfl, hsee⟩, -⟩
    exact I.segmentClear_of_sees σ ℓ hsee
  · intro hclear
    obtain ⟨ℓ, hℓ, hsee⟩ := I.exists_sees σ δ hδ hr hclear
    refine ⟨ℓ, ⟨hℓ, hsee⟩, ?_⟩
    rintro ℓ' ⟨hℓ', hsee'⟩
    obtain ⟨j, hj⟩ := I.exists_vadd_two_mul_eq_of_stable (I.spherical_sphere ℓ)
      (I.stable_sphere_of_sees hsee') (I.stable_sphere_of_sees hsee)
      (by rw [I.cl_sphere, I.cl_sphere, hℓ', hℓ])
    exact I.sphere_injective _ _ _ hj.symm

/-- At a clear segment to a root of either sign, the stable objects of that class are exactly
the even shifts of the visible sphere, shifted by one first if the class has negative rank. -/
theorem stable_objects_of_clear_root {σ : Stab} {δ : MukaiVector ℤ} (hδ : IsRoot I.d δ)
    (hclear : SegmentClear I.d (I.base σ) (if 0 < δ.r then δ else -δ)) :
    ∃ ℓ : Mark, I.root ℓ = (if 0 < δ.r then δ else -δ) ∧ I.Sees σ ℓ ∧
      ∀ F : Obj, I.cl F = δ ∧ I.Stable σ F ↔
        ∃ k : ℤ, F = (2 * k) +ᵥ ((if 0 < δ.r then 0 else 1 : ℤ) +ᵥ I.sphere ℓ) := by
  have hr0 := I.r_ne_zero_of_isRoot hδ
  set δpos := if 0 < δ.r then δ else -δ
  have hroot : IsRoot I.d δpos := by
    by_cases hr : 0 < δ.r <;> simp [δpos, hr, hδ, I.isRoot_neg hδ]
  have hpos : 0 < δpos.r := by
    by_cases hr : 0 < δ.r
    · simp [δpos, hr]
    · simpa [δpos, hr] using (show δ.r < 0 by omega)
  obtain ⟨ℓ, hℓ, hsee, hsph, hcl, hst⟩ := I.exists_stable_of_segmentClear hroot hpos hclear
  refine ⟨ℓ, hℓ, hsee, fun F => ?_⟩
  set n : ℤ := if 0 < δ.r then 0 else 1
  let S := n +ᵥ I.sphere ℓ
  have hS : I.Spherical S := I.spherical_vadd n _ hsph
  have hσS : I.Stable σ S := I.stable_vadd σ n _ hst
  have hδS : I.cl S = δ := by
    by_cases hr : 0 < δ.r
    · simpa [S, n, δpos, hr] using hcl
    · simp [S, n, hr, I.cl_vadd_one, hcl, δpos]
  constructor
  · rintro ⟨hF, hσF⟩
    obtain ⟨j, hj⟩ := I.exists_vadd_two_mul_eq_of_stable hS hσF hσS (hF.trans hδS.symm)
    refine ⟨-j, ?_⟩
    change F = (2 * -j) +ᵥ S
    rw [hj, ← add_vadd, show (2 : ℤ) * -j + 2 * j = 0 by ring, zero_vadd]
  · rintro ⟨j, rfl⟩
    exact ⟨(I.cl_vadd_two_mul j S).trans hδS, I.stable_vadd σ _ _ hσS⟩

open CategoryTheory CategoryTheory.Limits CategoryTheory.Triangulated

universe u v w

section Realization

variable
    {C : Type u} [Category.{v} C] [HasZeroObject C] [HasShift C ℤ] [Preadditive C]
    [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] [IsTriangulated C]
    {k : Type w} [Field k] [IsAlgClosed k] [Linear k C] [∀ n : ℤ, (shiftFunctor C n).Linear k]
    [SerreFunctor.HomFinite k C] {D : SerreFunctor.SerreFunctorData k C}
    (eD : D.S ≅ shiftFunctor C (2 : ℤ)) {Λ : Type*} [AddCommGroup Λ] {vcl : K₀ C →+ Λ}
    (τ : PreStabilityCondition.WithClassMap C vcl) {σ : Stab} (repr : Obj → C)
    (hstable : ∀ E, I.Stable σ E → τ.slicing.IsStable (I.phase σ E) (repr E))
    (hχ : ∀ E, euler k (repr E) (repr E) = -pairing I.d (I.cl E) (I.cl E))
    (hspherical : ∀ E, SerreFunctor.IsSphericalObject D 2 (repr E) → I.Spherical E)

include eD τ repr hstable hχ hspherical

/-- Existence of a stable object of a root class, of either sign, is equivalent to a clear
segment to its hole. The categorical hypotheses identify representatives of the object classes
with their slicing, Euler self-pairings and spherical predicate. -/
theorem exists_stable_root_iff_segmentClear
    {δ : MukaiVector ℤ} (hδ : IsRoot I.d δ) :
    (∃ E, I.cl E = δ ∧ I.Stable σ E) ↔
      SegmentClear I.d (I.base σ) (if 0 < δ.r then δ else -δ) := by
  constructor
  · rintro ⟨E, hcl, hE⟩
    have heuler : euler k (repr E) (repr E) = 2 := by
      rw [hχ, hcl, show pairing I.d δ δ = -2 from hδ]
      norm_num
    have hsph := τ.isSphericalObject_of_isStable_of_euler_self_eq_two
      (hstable E hE) (eD.app _) heuler
    simpa [posClass, hcl] using I.segmentClear_of_stable (hspherical E hsph) hE
  · intro hclear
    obtain ⟨ℓ, -, -, h⟩ := I.stable_objects_of_clear_root hδ hclear
    let E := (if 0 < δ.r then 0 else 1 : ℤ) +ᵥ I.sphere ℓ
    exact ⟨E, (h E).2 ⟨0, by rw [mul_zero, zero_vadd]⟩⟩

/-- Over the same period, existence of a stable representative is equivalent to seeing one
puncture in a covering of the actual punctured plane. This comparison uses the numerical
segment in both spaces. -/
theorem exists_stable_root_iff_visiblePuncture {E : Type*} [TopologicalSpace E]
    {p : E → holeComplement I.d} (hp : IsCoveringMap p) (e : E)
    (hbase : UpperHalfPlane.projectiveModel (p e).val = I.base σ)
    {δ : MukaiVector ℤ} (hδ : IsRoot I.d δ) (hr : 0 < δ.r) {r : ℝ} (hradius : 0 < r) :
    (∃ F, I.cl F = δ ∧ I.Stable σ F) ↔
      ∃! c : Puncture p (hole I.d δ.toReal) r, VisiblePuncture e c := by
  rw [existsUnique_visiblePuncture_iff_segmentClear hp I.d_pos e hδ hr hradius, hbase]
  simpa [hr] using
    I.exists_stable_root_iff_segmentClear eD τ repr hstable hχ hspherical hδ

end Realization

end AlgebraicGeometry.K3.PicardRankOne.VisibilityHypotheses
