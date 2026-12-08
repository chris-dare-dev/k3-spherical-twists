/-
Copyright (c) 2026 Chris Dare. All rights reserved.
Released under the MIT license.
-/
import K3Twists.AlgebraicGeometry.Surface.K3.PicardRankOne.VisibilityOnCover
import K3Twists.CategoryTheory.Triangulated.Isotypic

/-!
# Persistence of a filtration on the cover, and its chamber

Let `X` be a K3 surface with `Pic X = ℤH`. Suppose that at a point of the cover the
Harder–Narasimhan filtration of an object `E` has factors `C₁ ^ {⊕ n₁}, …, C_h ^ {⊕ n_h}`, each
`C_i` stable and either spherical or the image `G 𝒪_x` of a skyscraper sheaf under an
autoequivalence. By visibility on the cover, `C_i` is stable at `σ` exactly when the end of
`C_i` (its marked puncture, or the cusp of `G 𝒪_x` together with the geometric sheet) is visible
from `σ`. Hence:

* **persistence**: wherever every end stays visible and the phases of the `C_i` stay strictly
  decreasing, the triangles of the filtration are the Harder–Narasimhan filtration of `E`;
* **the chamber**: the set of points where the filtration consists of the same triangles with the
  same stable factors is exactly the set where every end is visible and the phases strictly
  decrease.

The categorical statements are
`CategoryTheory.Triangulated.PostnikovTower.exists_hnFiltration_of_stable` and
`CategoryTheory.Triangulated.PostnikovTower.setOf_hnFiltration_eq`; this file supplies the
visibility test from `AlgebraicGeometry.K3.PicardRankOne.VisibilityHypotheses`.

## Main definitions

* `AlgebraicGeometry.K3.PicardRankOne.VisibilityHypotheses.EndVisible`: the end of an object is
  visible from `σ` (the marked puncture of a spherical object, or the cusp of a point image).

## Main results

* `AlgebraicGeometry.K3.PicardRankOne.VisibilityHypotheses.stable_iff_endVisible`: a spherical
  object or a point image is stable at `σ` exactly when its end is visible from `σ`.
* `AlgebraicGeometry.K3.PicardRankOne.VisibilityHypotheses.exists_hnFiltration_of_endVisible`:
  persistence of the filtration.
* `AlgebraicGeometry.K3.PicardRankOne.VisibilityHypotheses.setOf_hnFiltration_eq_endVisible`: the
  chamber of the filtration.

## Hypotheses

`VisibilityHypotheses` works with objects up to isomorphism and has no triangles. The link with
the triangulated category `C` is a map `obj : C → Obj` and a family of slicings `s σ`, with the
hypothesis that an object stable at `σ` in the sense of `VisibilityHypotheses` is semistable at
`s σ` of its phase `I.phase σ`: this is what "stable of phase `φ`" means.

## Tags

Harder–Narasimhan filtration, visibility, K3 surface, Picard rank one, chamber
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Triangulated

namespace AlgebraicGeometry.K3.PicardRankOne

namespace VisibilityHypotheses

variable {Obj Stab Mark Γ : Type*} [AddAction ℤ Obj] [TopologicalSpace Stab] [Group Γ]
  [MulAction Γ Obj] [MulAction Γ Stab] (I : VisibilityHypotheses Obj Stab Mark Γ)

/-- **The end of an object is visible from `σ`.** For a spherical object: `σ` sees its marked
puncture. For a point image `G 𝒪_x`: `G⁻¹σ` lies on the geometric sheet and the sight line from
the point of `σ` to the cusp of `v(G 𝒪_x)` meets no puncture. -/
def EndVisible (σ : Stab) (E : Obj) : Prop :=
  (∃ hE : I.Spherical E, I.Sees σ (I.marking hE)) ∨
    ∃ G : Γ, E = G • I.point ∧ I.OnGeometricSheet (G⁻¹ • σ) ∧
      CuspRayClear I.d (I.base σ) (I.cl (G • I.point))

/-- **Visibility of ends.** A spherical object or a point image is stable at `σ` exactly when
its end is visible from `σ`. -/
theorem stable_iff_endVisible {σ : Stab} {E : Obj}
    (hE : I.Spherical E ∨ ∃ G : Γ, E = G • I.point) :
    I.Stable σ E ↔ I.EndVisible σ E := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · rcases hE with hE | ⟨G, rfl⟩
    · exact Or.inl ⟨hE, (I.stable_iff_sees_marking hE).1 h⟩
    · exact Or.inr ⟨G, rfl, (I.stable_smul_point_iff_cuspRayClear G σ).1 h⟩
  · rcases h with ⟨hE, h⟩ | ⟨G, rfl, h⟩
    · exact (I.stable_iff_sees_marking hE).2 h
    · exact (I.stable_smul_point_iff_cuspRayClear G σ).2 h

variable {C : Type*} [Category C] [HasZeroObject C] [HasShift C ℤ] [Preadditive C]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] [IsTriangulated C]
  (s : Stab → Slicing C) (obj : C → Obj)

/-- **Persistence of a filtration on the cover.** Let the `j`-th factor of a Postnikov tower `T`
of `E` be filtered by copies of `G j`, each `G j` spherical or a point image. At every `σ` from
which the end of every `G j` is visible and at which the phases of the `G j` strictly decrease,
the triangles of `T` are a Harder–Narasimhan filtration of `E`. -/
theorem exists_hnFiltration_of_endVisible
    (hst : ∀ σ A, I.Stable σ (obj A) → (s σ).P (I.phase σ (obj A)) A)
    {E : C} (T : PostnikovTower C E) (G : Fin T.n → C)
    (hkind : ∀ j, I.Spherical (obj (G j)) ∨ ∃ g : Γ, obj (G j) = g • I.point)
    (hT : ∀ j, (PostnikovTower.isoTo (G j)).extensionClosure (T.factor j)) {σ : Stab}
    (hvis : ∀ j, I.EndVisible σ (obj (G j)))
    (hanti : StrictAnti fun j ↦ I.phase σ (obj (G j))) :
    ∃ F : HNFiltration C (s σ).P E, F.toPostnikovTower = T :=
  T.exists_hnFiltration_of_stable s (fun σ A ↦ I.Stable σ (obj A)) (fun σ A ↦ I.phase σ (obj A))
    hst G hT (fun j ↦ (I.stable_iff_endVisible (hkind j)).2 (hvis j)) hanti

/-- **The chamber of a filtration on the cover.** Let the `j`-th factor of a Postnikov tower `T`
of `E` be nonzero and filtered by copies of `G j`, each `G j` spherical or a point image. The
points `σ` at which every `G j` is stable and the triangles of `T` are a Harder–Narasimhan
filtration of `E` are exactly the points from which the end of every `G j` is visible and at
which the phases of the `G j` strictly decrease. -/
theorem setOf_hnFiltration_eq_endVisible
    (hst : ∀ σ A, I.Stable σ (obj A) → (s σ).P (I.phase σ (obj A)) A)
    {E : C} (T : PostnikovTower C E) (G : Fin T.n → C)
    (hkind : ∀ j, I.Spherical (obj (G j)) ∨ ∃ g : Γ, obj (G j) = g • I.point)
    (hT : ∀ j, (PostnikovTower.isoTo (G j)).extensionClosure (T.factor j))
    (hnz : ∀ j, ¬IsZero (T.factor j)) :
    {σ | (∀ j, I.Stable σ (obj (G j))) ∧ ∃ F : HNFiltration C (s σ).P E, F.toPostnikovTower = T} =
      {σ | (∀ j, I.EndVisible σ (obj (G j))) ∧ StrictAnti fun j ↦ I.phase σ (obj (G j))} := by
  rw [T.setOf_hnFiltration_eq s (fun σ A ↦ I.Stable σ (obj A)) (fun σ A ↦ I.phase σ (obj A))
    hst G hT hnz]
  ext σ
  simp only [Set.mem_ofPred_eq]
  exact and_congr_left fun _ ↦ forall_congr' fun j ↦ I.stable_iff_endVisible (hkind j)

end VisibilityHypotheses

end AlgebraicGeometry.K3.PicardRankOne
