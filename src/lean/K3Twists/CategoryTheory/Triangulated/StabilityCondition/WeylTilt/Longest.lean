/-
Copyright (c) 2026 Chris Dare. All rights reserved.
Released under the MIT license.
-/
import K3Twists.CategoryTheory.ObjectProperty.CoreflectionShift
import K3Twists.CategoryTheory.Triangulated.StabilityCondition.WeylTilt.Slicing
import K3Twists.CategoryTheory.Triangulated.TStructure.Bounded
import K3Twists.CategoryTheory.Triangulated.TStructure.Transport

/-!
# Torsion pairs of the gallery, and the radical across the longest element

Let `H : WeylGalleryHypotheses C M Λ` be the Weyl-gallery hypotheses on a heart `A`, with
spherical objects `S_i`, and `𝒞 = Filt(S_i)` (`WeylGalleryHypotheses.filtrationObj`). For a
root-positive word `ω`, the gallery theorem (`WeylGalleryHypotheses.heartOf_eq_lowerTilt`) says
that `F_ω A` is the lower tilt of `A` at the torsion class `T_ω = A ∩ F_ω A[1]`. This file shows
that `T_ω` is the torsion class of a torsion pair of `A`, and that across the longest element `w₀`
of a finite Weyl group it is `𝒞`, which `F_{w₀}` carries to `𝒞[-1]`. So the radical of every
object of `F_{w₀} A` for `𝒞[-1]` exists, with no chain condition.

## Main results

* **The torsion pair of a root-positive word**
  (`WeylGalleryHypotheses.exists_distTriang_torsionOf`): if `t` is bounded, every `X ∈ A` sits
  in a distinguished triangle `X₁ → X → X₃ → X₁⟦1⟧` with `X₁ ∈ T_ω` and `X₃ ∈ A ∩ T_ω^⊥`, and
  `X₁ → X` is a coreflection of `X` into `T_ω`
  (`WeylGalleryHypotheses.exists_isCoreflection_torsionOf`).
  The triangle is the truncation for the t-structure with heart `F_ω A[1]`
  (`WeylGalleryHypotheses.tiltTStructure`, the image of `t` under `F_ω`, reindexed), whose heart
  lies in `D_t^{[-1, 0]}` because `F_ω A ⊆ D_t^{[0, 1]}` (`WeylGalleryHypotheses.heartOf_le`).
* **`T_ω ⊆ 𝒞`** for every root-positive `ω` (`WeylGalleryHypotheses.torsionOf_le_filtrationObj`):
  by `T_{ω i} = Filt(T_ω ∪ {F_ω S_i})` and the Serre field, since `F_ω S_i` lies in `A` and in
  the hull.
* **Across `w₀`**, under the inputs of `WeylGalleryHypotheses.longest_obj_iso_shift`
  (`F_{w₀} S_i ≅ S_{π i}[-1]`):
  * `π` is a bijection (`WeylGalleryHypotheses.bijective_of_longest`);
  * `T_{w₀} = 𝒞` (`WeylGalleryHypotheses.torsionOf_longest_eq`), so `F_{w₀} A` is the lower tilt
    of `A` at `𝒞`;
  * `F_{w₀}(𝒞) = 𝒞[-1]` (`WeylGalleryHypotheses.image_longest_filtrationObj`).
* **The radical across `w₀` for every object**
  (`WeylGalleryHypotheses.exists_isCoreflection_shift_longest`): if `t` is bounded, every `K` in
  `F_{w₀} A` has a coreflection into `𝒞[-1]`. It is the image under `F_{w₀}` of the torsion part
  of `F_{w₀}⁻¹ K` for the torsion pair of `w₀`, by
  `ObjectProperty.isCoreflection_shift_of_equivalence`. In the form of
  `ObjectProperty.isCoreflection_shift_iff_homEquiv`
  (`WeylGalleryHypotheses.exists_isCoreflection_longest`), the radical is `U[-1] → K` for an
  object `U` of `𝒞` with `η : U → K⟦1⟧` a coreflection into `𝒞`, so
  `Hom(G, U) ≅ Hom(G, K⟦1⟧) = Ext¹(G, K)` for every `G ∈ 𝒞`, naturally in `G` and as right
  `End(G)`-modules (`ObjectProperty.IsCoreflection.homLinearEquiv`). This removes the chain
  condition of `ObjectProperty.exists_isCoreflection_shift_of_isNoetherianObject` across `w₀`.

## Hypotheses

Beyond the fields of `WeylGalleryHypotheses` and the inputs of
`WeylGalleryHypotheses.longest_obj_iso_shift`, the torsion pair needs `t` to be bounded: every
object lies in some `D_t^{≤ n}` and some `D_t^{≥ m}` (Mathlib's `TStructure.bounded`). It turns
the inclusion of hearts `F_ω A ⊆ D_t^{[0, 1]}` into the inclusion of aisles that
`TStructure.exists_distTriang_heart_of_le` asks for
(`TStructure.exists_distTriang_heart_of_heart_le`).
The standard t-structure of `D^b(X)` is bounded, and so is the t-structure of a slicing:
`WeylGalleryHypotheses.bounded_of_t_eq` gives it for `WeylGalleryHypotheses.ofWithClassMap`,
whose t-structure is `Slicing.toTStructure'` at `0` (`Slicing.toTStructure_bounded'`). The word
`ω₀` is asked to be root-positive, which the reduced words of `w₀` are
(`CoxeterMatrix.isRootPositive_longestWordA'` for type `A`).

## Scope

The induction along root-positive words, and so the torsion class `T_{w₀}` and the radical here,
is the sheet of positive lifts: each step is the positive twist along the new simple object
(`WeylGalleryHypotheses.twist_F_obj`). Lifts along other path classes, which compose positive
and negative twists, are not formalized.

## Tags

Weyl gallery, longest element, torsion pair, t-structure, tilt, radical, coreflection, Ext
-/

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated CoxeterSystem
open CategoryTheory.Triangulated.WeakStabilityCondition.StabilityCondition.GroupAction

universe v u

namespace CategoryTheory.Triangulated

variable {C : Type u} [Category.{v} C] [HasZeroObject C] [HasShift C ℤ] [Preadditive C]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]

namespace WeylGallery

/-- A torsion class contains the filtrations by any class of its objects. -/
theorem IsTorsionClass.filtration_le {A T P : ObjectProperty C} (hT : IsTorsionClass A T)
    (hP : P ≤ T) : filtration P ≤ T := by
  rintro X ⟨n, hX⟩
  induction n generalizing X with
  | zero => exact hX.elim (hP X) (hT.prop_of_isZero X)
  | succ n ih =>
    rw [ObjectProperty.extensionProductIter_succ] at hX
    obtain ⟨Y, Z, f, g, h, hTr, hY, hZ⟩ := hX
    exact hT.ext f g h hTr (hY.elim (hP Y) (hT.prop_of_isZero Y)) (ih _ hZ)

end WeylGallery

open WeylGallery BilinearForm

namespace WeylGalleryHypotheses

variable {B : Type*} {M : CoxeterMatrix B} {Λ : Type*} [AddCommGroup Λ]
  (H : WeylGalleryHypotheses C M Λ)

/-- `𝒞 = Filt(S_i)`: the objects with a finite filtration whose factors are isomorphic to the
spherical objects `S_i` or zero. -/
def filtrationObj : ObjectProperty C :=
  filtration (ObjectProperty.ofObj H.conf.obj).isoClosure

instance : H.filtrationObj.IsClosedUnderIsomorphisms := by
  unfold filtrationObj; infer_instance

/-- The t-structure of a slicing is bounded: if the t-structure of `H` is `Slicing.toTStructure'`,
as for `ofWithClassMap` at `0`, it is bounded. -/
theorem bounded_of_t_eq [IsTriangulated C] (s : Slicing C) (a : ℝ)
    (h : H.t = s.toTStructure' C a) (X : C) : H.t.bounded X := by
  rw [h]
  exact s.toTStructure_bounded' C a X

/-! ### The torsion pair of a root-positive word -/

/-- `T_∅ = 0`: the empty word gives the zero torsion class. -/
theorem torsionOf_nil : H.torsionOf [] = IsZero := by
  have h0 := inf_shift_lowerTilt H.t (isTorsionClass_isZero H.t)
  rw [lowerTilt_isZero] at h0
  rw [torsionOf, heartOf_nil, h0]

/-- For a root-positive word, `F_ω A` lies in `t`-degrees `[0, 1]`: it is the lower tilt
`⟨T_ω^⊥ ∩ A, T_ω[-1]⟩`, an extension of an object of `A[-1]` by an object of `A`. -/
theorem heartOf_le {ω : List B} (hω : IsRootPositive H.form H.root ω) :
    H.heartOf ω ≤ H.t.le 1 ⊓ H.t.ge 0 := by
  rw [H.heartOf_eq_lowerTilt hω]
  rintro X ⟨F, Z, f, g, h, hT, ⟨hF, -⟩, hZ⟩
  have hZ' : H.t.heart (Z⟦(1 : ℤ)⟧) := (H.isTorsionClass_torsionOf hω).le _ hZ
  have : H.t.IsLE F 0 := ⟨hF.1⟩
  have : H.t.IsGE F 0 := ⟨hF.2⟩
  have : H.t.IsLE (Z⟦(1 : ℤ)⟧) 0 := ⟨hZ'.1⟩
  have : H.t.IsGE (Z⟦(1 : ℤ)⟧) 0 := ⟨hZ'.2⟩
  have hZ₁ : H.t.IsLE Z 1 := H.t.isLE_of_shift Z 1 1 0
  have hZ₂ : H.t.IsGE Z 1 := H.t.isGE_of_shift Z 1 1 0
  exact ⟨(H.t.isLE₂ _ hT 1 (H.t.isLE_of_le F 0 1) hZ₁).le,
    (H.t.isGE₂ _ hT 0 ‹_› (H.t.isGE_of_ge Z 0 1)).ge⟩

/-- **The t-structure with heart `F_ω A[1]`**: the image of `t` under `F_ω`
(`TStructure.image`), reindexed by `-1` (`TStructure.reindex`). -/
def tiltTStructure (ω : List B) : TStructure C :=
  (H.t.image (H.F ω).e).reindex (-1)

theorem heart_tiltTStructure (ω : List B) :
    (H.tiltTStructure ω).heart = (H.heartOf ω).shift (-1 : ℤ) := by
  rw [tiltTStructure, TStructure.heart_reindex, TStructure.heart_image]
  rfl

/-- `T_ω = A ∩ F_ω A[1]` is the intersection of the two hearts. -/
theorem torsionOf_eq_inf_heart (ω : List B) :
    H.torsionOf ω = H.t.heart ⊓ (H.tiltTStructure ω).heart := by
  rw [heart_tiltTStructure]
  rfl

theorem bounded_tiltTStructure (hb : ∀ X, H.t.bounded X) (ω : List B) (X : C) :
    (H.tiltTStructure ω).bounded X :=
  TStructure.bounded_reindex _ (TStructure.bounded_image _ _ hb) (-1) X

/-- For a root-positive word, the heart `F_ω A[1]` lies in `t`-degrees `[-1, 0]`. -/
theorem heart_tiltTStructure_le {ω : List B} (hω : IsRootPositive H.form H.root ω) :
    (H.tiltTStructure ω).heart ≤ H.t.le 0 ⊓ H.t.ge (-1) := by
  rw [heart_tiltTStructure]
  intro X hX
  obtain ⟨h₁, h₂⟩ := H.heartOf_le hω _ hX
  have : H.t.IsLE (X⟦(-1 : ℤ)⟧) 1 := ⟨h₁⟩
  have : H.t.IsGE (X⟦(-1 : ℤ)⟧) 0 := ⟨h₂⟩
  exact ⟨(H.t.isLE_of_shift X 0 (-1) 1).le, (H.t.isGE_of_shift X (-1) (-1) 0).ge⟩

/-- **The torsion pair of a root-positive word.** If `t` is bounded, every object `X` of `A`
sits in a distinguished triangle `X₁ → X → X₃ → X₁⟦1⟧` with `X₁` in `T_ω` and `X₃` in
`A ∩ T_ω^⊥`: its truncation for the t-structure with heart `F_ω A[1]`. -/
theorem exists_distTriang_torsionOf [IsTriangulated C] (hb : ∀ X, H.t.bounded X) {ω : List B}
    (hω : IsRootPositive H.form H.root ω) {X : C} (hX : H.t.heart X) :
    ∃ (X₁ X₃ : C) (f : X₁ ⟶ X) (g : X ⟶ X₃) (h : X₃ ⟶ X₁⟦(1 : ℤ)⟧),
      Triangle.mk f g h ∈ distTriang C ∧ H.torsionOf ω X₁ ∧
        (H.t.heart ⊓ (H.torsionOf ω).rightOrthogonal) X₃ := by
  obtain ⟨X₁, X₃, f, g, h, hT, hX₁, hX₁', hX₃, hX₃'⟩ :=
    TStructure.exists_distTriang_heart_of_heart_le (H.bounded_tiltTStructure hb ω)
      (H.heart_tiltTStructure_le hω) hX
  refine ⟨X₁, X₃, f, g, h, hT, ?_, ⟨hX₃, fun Y φ hY => ?_⟩⟩
  · rw [torsionOf_eq_inf_heart]
    exact ⟨hX₁, hX₁'⟩
  · rw [torsionOf_eq_inf_heart] at hY
    have : (H.tiltTStructure ω).IsLE Y 0 := ⟨hY.2.1⟩
    have : (H.tiltTStructure ω).IsGE X₃ 1 := ⟨hX₃'⟩
    exact (H.tiltTStructure ω).zero φ 0 1

/-- **Torsion parts for a root-positive word.** If `t` is bounded, every object `X` of `A` has a
coreflection into `T_ω`: the first map of the triangle of `exists_distTriang_torsionOf`. -/
theorem exists_isCoreflection_torsionOf [IsTriangulated C] (hb : ∀ X, H.t.bounded X)
    {ω : List B} (hω : IsRootPositive H.form H.root ω) {X : C} (hX : H.t.heart X) :
    ∃ (D : C) (ε : D ⟶ X), (H.torsionOf ω).IsCoreflection ε := by
  obtain ⟨X₁, X₃, f, g, h, hT, h₁, h₃⟩ := H.exists_distTriang_torsionOf hb hω hX
  exact ⟨X₁, f, TStructure.isCoreflection_of_distTriang H.t
    (fun Y hY => ((H.isTorsionClass_torsionOf hω).le Y hY).1) hT h₁ h₃.2 h₃.1.2⟩

/-- **`T_ω ⊆ 𝒞`.** For a root-positive word, every object of `T_ω` has a filtration by the
`S_i`: `T_{ω i} = Filt(T_ω ∪ {F_ω S_i})`, and `F_ω S_i` lies in `A` and in the hull. -/
theorem torsionOf_le_filtrationObj [IsTriangulated C] {ω : List B}
    (hω : IsRootPositive H.form H.root ω) : H.torsionOf ω ≤ H.filtrationObj := by
  induction ω using List.reverseRecOn with
  | nil =>
    rw [torsionOf_nil]
    exact fun X hX => filtration_of_isZero _ hX
  | append_singleton ω i ih =>
    have hω' := ((isRootPositive_append_singleton _ _).1 hω).1
    rw [H.torsionOf_append_singleton hω]
    refine filtration_le_filtration fun X hX => hX.elim (ih hω' X) fun ⟨e⟩ => ?_
    have hmem : H.t.heart ((H.F ω).e.functor.obj (H.conf.obj i)) := (H.F_obj_mem hω).2.2.1
    exact ObjectProperty.prop_of_iso _ e.symm
      (H.heart_inf_hull_le _ ⟨hmem, H.hull_F ω (H.hull_obj i)⟩)

/-! ### Across the longest element -/

section Longest

variable [Fintype B] [DecidableEq B] {H} (hα : LinearIndependent ℤ H.root) {ω₀ : List B}
  {π : B → B} {u : B → List B} (hpos : ∀ i, IsRootPositive H.form H.root (u i ++ [i]))
  (hart : ∀ i, CoxeterMatrix.ArtinGroup.ofSignedWord M ((u i ++ [i]).map fun k => (k, true)) =
    CoxeterMatrix.ArtinGroup.ofSignedWord M (ω₀.map fun k => (k, true)))
  (hu : ∀ i, reflectWord H.form H.root (u i) (H.root i) = H.root (π i))
include hα hpos hart hu

/-- Under the inputs of `longest_obj_iso_shift`, `π` is injective: `F_{w₀} S_i ≅ S_{π i}[-1]`,
and the classes of the `S_i` are distinct. -/
theorem injective_of_longest : Function.Injective π := by
  intro i j hij
  obtain ⟨ei⟩ := H.longest_obj_iso_shift hα ω₀ π u hpos hart hu i
  obtain ⟨ej⟩ := H.longest_obj_iso_shift hα ω₀ π u hpos hart hu j
  rw [hij] at ei
  exact hα.injective (H.cl_iso ((H.F ω₀).e.functor.preimageIso (ei ≪≫ ej.symm)))

/-- Under the inputs of `longest_obj_iso_shift`, `π` is a bijection. -/
theorem bijective_of_longest : Function.Bijective π :=
  ⟨injective_of_longest hα hpos hart hu,
    Finite.injective_iff_surjective.1 (injective_of_longest hα hpos hart hu)⟩

/-- `S_j[-1]` lies in `F_{w₀} A`: it is `F_{w₀} S_i` for `π i = j`. -/
theorem heartOf_longest_obj_shift (j : B) : H.heartOf ω₀ ((H.conf.obj j)⟦(-1 : ℤ)⟧) := by
  obtain ⟨i, rfl⟩ := (bijective_of_longest hα hpos hart hu).2 j
  obtain ⟨e⟩ := H.longest_obj_iso_shift hα ω₀ π u hpos hart hu i
  exact (H.heartOf ω₀).prop_of_iso e ((image_obj_iff _ _ _).2 (H.isSimpleIn_obj i).1)

/-- **`T_{w₀} = 𝒞`.** If `ω₀` is root-positive, the torsion class `A ∩ F_{w₀} A[1]` is
`Filt(S_i)`: it lies in `Filt(S_i)` (`torsionOf_le_filtrationObj`), and it contains every
`S_j`, since `S_j[-1] ≅ F_{w₀} S_i ∈ F_{w₀} A`. So `F_{w₀} A` is the lower tilt of `A` at
`𝒞`. -/
theorem torsionOf_longest_eq [IsTriangulated C] (hω₀ : IsRootPositive H.form H.root ω₀) :
    H.torsionOf ω₀ = H.filtrationObj := by
  have hT := H.isTorsionClass_torsionOf hω₀
  have := hT.isClosedUnderIsomorphisms
  refine le_antisymm (H.torsionOf_le_filtrationObj hω₀) (hT.filtration_le ?_)
  rintro X ⟨_, ⟨j⟩, ⟨e⟩⟩
  exact (H.torsionOf ω₀).prop_of_iso e.symm
    ⟨(H.isSimpleIn_obj j).1, heartOf_longest_obj_shift hα hpos hart hu j⟩

/-- **`F_{w₀}` carries `𝒞` to `𝒞[-1]`.** The image of `Filt(S_i)` under `F_{w₀}` is the class of
objects `X` with `X⟦1⟧ ∈ Filt(S_i)`: `F_{w₀}` is exact, `F_{w₀} S_i ≅ S_{π i}[-1]`, and `π` is a
bijection. -/
theorem image_longest_filtrationObj :
    image (H.F ω₀) H.filtrationObj = H.filtrationObj.shift (1 : ℤ) := by
  have hπ := (bijective_of_longest hα hpos hart hu).2
  have hfwd : ∀ Y, image (H.F ω₀) (ObjectProperty.ofObj H.conf.obj).isoClosure Y →
      (ObjectProperty.ofObj H.conf.obj).isoClosure (Y⟦(1 : ℤ)⟧) := by
    rintro Y ⟨_, ⟨i⟩, ⟨e⟩⟩
    obtain ⟨e'⟩ := H.longest_obj_iso_shift hα ω₀ π u hpos hart hu i
    exact ⟨_, ⟨π i⟩, ⟨(shiftFunctor C (1 : ℤ)).mapIso (((H.F ω₀).e.counitIso.app Y).symm ≪≫
      (H.F ω₀).e.functor.mapIso e ≪≫ e') ≪≫
      (shiftFunctorCompIsoId C (-1 : ℤ) 1 (by norm_num)).app _⟩⟩
  have hbwd : ∀ Y, (ObjectProperty.ofObj H.conf.obj).isoClosure Y →
      image (H.F ω₀) (ObjectProperty.ofObj H.conf.obj).isoClosure (Y⟦(-1 : ℤ)⟧) := by
    rintro Y ⟨_, ⟨j⟩, ⟨e⟩⟩
    obtain ⟨i, rfl⟩ := hπ j
    obtain ⟨e'⟩ := H.longest_obj_iso_shift hα ω₀ π u hpos hart hu i
    show (ObjectProperty.ofObj H.conf.obj).isoClosure ((H.F ω₀).e.inverse.obj (Y⟦(-1 : ℤ)⟧))
    exact ⟨_, ⟨i⟩, ⟨(H.F ω₀).e.inverse.mapIso ((shiftFunctor C (-1 : ℤ)).mapIso e ≪≫ e'.symm) ≪≫
      ((H.F ω₀).e.unitIso.app _).symm⟩⟩
  ext X
  change image (H.F ω₀) H.filtrationObj X ↔ H.filtrationObj (X⟦(1 : ℤ)⟧)
  rw [filtrationObj, image_filtration]
  exact ⟨fun hX => filtration_shift 1 hfwd hX, fun hX => ObjectProperty.prop_of_iso _
    ((shiftFunctorCompIsoId C (1 : ℤ) (-1) (by norm_num)).app X) (filtration_shift (-1) hbwd hX)⟩

/-- **The radical across `w₀` for every object.** Let `t` be bounded and `ω₀` root-positive,
with the inputs of `longest_obj_iso_shift`. Every object `K` of `F_{w₀} A` has a coreflection
into `𝒞[-1]`, the objects `X` with `X⟦1⟧ ∈ Filt(S_i)`: the image under `F_{w₀}` of the torsion
part of `F_{w₀}⁻¹ K ∈ A` for `T_{w₀} = 𝒞`
(`ObjectProperty.isCoreflection_shift_of_equivalence`). -/
theorem exists_isCoreflection_shift_longest [IsTriangulated C] (hb : ∀ X, H.t.bounded X)
    (hω₀ : IsRootPositive H.form H.root ω₀) {K : C} (hK : H.heartOf ω₀ K) :
    ∃ (D : C) (ε : D ⟶ K), (H.filtrationObj.shift (1 : ℤ)).IsCoreflection ε := by
  obtain ⟨D, ε', h⟩ := H.exists_isCoreflection_torsionOf hb hω₀ (X := (H.F ω₀).e.inverse.obj K) hK
  rw [torsionOf_longest_eq hα hpos hart hu hω₀] at h
  have hΦ : ∀ X, H.filtrationObj (X⟦(1 : ℤ)⟧) ↔ H.filtrationObj ((H.F ω₀).e.inverse.obj X) :=
    fun X => (iff_of_eq (congrFun (image_longest_filtrationObj hα hpos hart hu) X)).symm
  exact ⟨_, _, ObjectProperty.isCoreflection_shift_of_equivalence _ (H.F ω₀).e hΦ h⟩

/-- **The radical across `w₀` represents `Ext¹`.** Under the hypotheses of
`exists_isCoreflection_shift_longest`, and for an adjunction `adj : ⟦-1⟧ ⊣ ⟦1⟧`, every object
`K` of `F_{w₀} A` has an object `U` of `𝒞` and `η : U ⟶ K⟦1⟧` such that `η` is a coreflection of
`K⟦1⟧` into `𝒞` and its adjoint `U⟦-1⟧ ⟶ K` is a coreflection of `K` into `𝒞[-1]`: the radical
of `K` is `U[-1]`, and `ObjectProperty.IsCoreflection.homLinearEquiv` gives
`Hom(G, U) ≅ Ext¹(G, K)` for every `G ∈ 𝒞`. -/
theorem exists_isCoreflection_longest [IsTriangulated C]
    (adj : shiftFunctor C (-1 : ℤ) ⊣ shiftFunctor C (1 : ℤ)) (hb : ∀ X, H.t.bounded X)
    (hω₀ : IsRootPositive H.form H.root ω₀) {K : C} (hK : H.heartOf ω₀ K) :
    ∃ (U : C) (η : U ⟶ K⟦(1 : ℤ)⟧), H.filtrationObj.IsCoreflection η ∧
      (H.filtrationObj.shift (1 : ℤ)).IsCoreflection ((adj.homEquiv U K).symm η) := by
  obtain ⟨D, ε, h⟩ := exists_isCoreflection_shift_longest hα hpos hart hu hb hω₀ hK
  have h' := (ObjectProperty.isCoreflection_shift_iff _ (1 : ℤ) ε).1 h
  exact ⟨_, _, h', (ObjectProperty.isCoreflection_shift_homEquiv_symm_iff _ adj _).2 h'⟩

end Longest

end WeylGalleryHypotheses

end CategoryTheory.Triangulated
