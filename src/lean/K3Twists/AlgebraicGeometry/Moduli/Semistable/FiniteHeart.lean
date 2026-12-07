/-
Copyright (c) 2026 Chris Dare. All rights reserved.
Released under the MIT license.
-/
import K3Twists.CategoryTheory.Triangulated.StabilityCondition.Moduli.King
import K3Twists.LinearAlgebra.Matrix.RationalKernel
import Mathlib.CategoryTheory.IsomorphismClasses
import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor
import Mathlib.Data.Pi.Interval

/-!
# Projective moduli of semistable objects in a heart of finite length

Let `σ` be a stability condition whose heart `𝒜 = P((t, t+1])` is equivalent, by `Ξ`, to the
category of nilpotent modules over a quiver with relations `B`, with dimension vectors computing
the classes. For a class `w = Σ dᵢ [Sᵢ]` of phase `φ`, the semistable objects of class `w` and
phase `φ` correspond to the `λ`-semistable modules of dimension vector `d`, `λ(d') =
Im(e^{-iπφ} Z(d'))` (`PreStabilityCondition.WithClassMap.semistable_iff_isKingSemistable`). King's
geometric invariant theory then gives the quotient stack `[N(B, d)^{ss} / GL(d)]` a good moduli
space which is a projective scheme.

Lean has neither quotient stacks, nor geometric invariant theory, nor good moduli spaces. This file
states the theorem over an interface, `KingModuliInterface`, whose fields are the results of the
literature for an integral form `θ`, each with its source:

* the stack `[N(B, d)^{θ-ss} / GL(d)]` has King's quotient as a good moduli space (Alper,
  arXiv:0804.2242, Theorem 13.6 (i), Remark 13.7 and Proposition 4.7 (i));
* this quotient is projective (King, 1994, Section 2: projective over the affine quotient, and here
  a closed subscheme of the fibre over the origin);
* its complex points, and the closed points of the stack, are the isomorphism classes of the
  `θ`-polystable modules of dimension vector `d` (King, Proposition 3.2; Le Bruyn–Procesi, 1990,
  for the nilpotent modules).

The rest of the argument is proved here:

* `exists_int_sign_eq`: the real form `λ` may be replaced by an integral form `θ` with the same
  signs on the dimension vectors `d' ≤ d`; then `θ` and `λ` have the same semistable and the same
  stable modules of dimension vector at most `d`;
* `PreStabilityCondition.WithClassMap.isStable_iff_kingStable`, `isPolystable_functor_obj_iff`
  and `isoClassesEquiv`: `Ξ` matches the isomorphism classes of the polystable objects of class
  `w` and phase `φ`, finite direct sums of stable ones, with those of the `θ`-polystable modules
  of dimension vector `d`.

## Main definitions

* `CategoryTheory.IsPolystable`: a finite biproduct of objects with a property.
* `CategoryTheory.IsoClasses`: the isomorphism classes of the objects with a property.
* `KingModuliInterface`: the interface.

## Main results

* `PreStabilityCondition.WithClassMap.exists_kingModuli`: **the moduli space.** There is an
  integral form `θ` whose semistable modules of dimension vector `d` are the `λ`-semistable ones,
  such that the quotient stack has a projective good moduli space whose points, and whose stack's
  closed points, are the isomorphism classes of the polystable objects of class `w` and phase `φ`.

## What is not here

The interface has no instance: Lean lacks the representation spaces, their quotients and good
moduli spaces. The points are stated as isomorphism classes of polystable objects; that these are
the S-equivalence classes (each S-equivalence class has one polystable member up to isomorphism)
is Jordan–Hölder theory in the abelian category `P(φ)`, which is not proved here. Openness of the
semistable locus is part of King's construction and is not stated.

## Tags

King stability, geometric invariant theory, good moduli space, polystable, heart, quiver
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated

universe w w₁ w₂ v₁ v₂ u₁ u₂ v u u'

namespace CategoryTheory

/-! ### Polystable objects and isomorphism classes -/

section Polystable

variable {𝒞 : Type u₁} [Category.{v₁} 𝒞]

/-- `X` is **polystable** for a property `P`: a finite biproduct of objects with `P`. -/
def IsPolystable [HasZeroMorphisms 𝒞] [HasFiniteBiproducts 𝒞] (P : ObjectProperty 𝒞) (X : 𝒞) :
    Prop :=
  ∃ (n : ℕ) (Y : Fin n → 𝒞), (∀ j, P (Y j)) ∧ Nonempty (X ≅ ⨁ Y)

/-- The isomorphism classes of the objects with a property. -/
abbrev IsoClasses (P : ObjectProperty 𝒞) : Type u₁ :=
  _root_.Quotient (isIsomorphicSetoid P.FullSubcategory)

/-- The summands of a polystable object have every property shared by the subobjects. -/
theorem IsPolystable.inf [Preadditive 𝒞] [HasFiniteBiproducts 𝒞] {P R : ObjectProperty 𝒞}
    {X : 𝒞} (h : IsPolystable P X) (hR : ∀ ⦃Y : 𝒞⦄ (i : Y ⟶ X), Mono i → R Y) :
    IsPolystable (P ⊓ R) X := by
  obtain ⟨n, Y, hY, ⟨e⟩⟩ := h
  exact ⟨n, Y, fun j => ⟨hY j, hR (biproduct.ι Y j ≫ e.inv) inferInstance⟩, ⟨e⟩⟩

theorem IsPolystable.mono [HasZeroMorphisms 𝒞] [HasFiniteBiproducts 𝒞] {P R : ObjectProperty 𝒞}
    (hPR : P ≤ R) {X : 𝒞} (h : IsPolystable P X) : IsPolystable R X := by
  obtain ⟨n, Y, hY, he⟩ := h
  exact ⟨n, Y, fun j => hPR _ (hY j), he⟩

variable {𝒟 : Type u₂} [Category.{v₂} 𝒟]

/-- **Polystability through an additive equivalence.** -/
theorem isPolystable_functor_obj_iff [Preadditive 𝒞] [Preadditive 𝒟] [HasFiniteBiproducts 𝒞]
    [HasFiniteBiproducts 𝒟] (Ξ : 𝒞 ≌ 𝒟) [Ξ.functor.Additive] {P : ObjectProperty 𝒞}
    {Q : ObjectProperty 𝒟} [Q.IsClosedUnderIsomorphisms]
    (hPQ : ∀ Y, P Y ↔ Q (Ξ.functor.obj Y)) (X : 𝒞) :
    IsPolystable P X ↔ IsPolystable Q (Ξ.functor.obj X) := by
  constructor
  · rintro ⟨n, Y, hY, ⟨e⟩⟩
    exact ⟨n, fun j => Ξ.functor.obj (Y j), fun j => (hPQ _).1 (hY j),
      ⟨Ξ.functor.mapIso e ≪≫ Ξ.functor.mapBiproduct Y⟩⟩
  · rintro ⟨n, Y, hY, ⟨e⟩⟩
    refine ⟨n, fun j => Ξ.inverse.obj (Y j), fun j => (hPQ _).2
      (Q.prop_of_iso (Ξ.counitIso.app (Y j)).symm (hY j)), ⟨?_⟩⟩
    exact Ξ.unitIso.app X ≪≫ Ξ.inverse.mapIso e ≪≫ Ξ.inverse.mapBiproduct Y

/-- **Isomorphism classes through an equivalence**: `Ξ` matches the isomorphism classes of the
objects with `P` with those of the objects with `Q`, when `P X ↔ Q (Ξ X)`. -/
def isoClassesEquiv (Ξ : 𝒞 ≌ 𝒟) {P : ObjectProperty 𝒞} {Q : ObjectProperty 𝒟}
    [Q.IsClosedUnderIsomorphisms] (hPQ : ∀ X, P X ↔ Q (Ξ.functor.obj X)) :
    IsoClasses P ≃ IsoClasses Q where
  toFun := _root_.Quotient.map (fun X => ⟨Ξ.functor.obj X.obj, (hPQ _).1 X.property⟩)
    fun _ _ ⟨e⟩ => ⟨Q.fullyFaithfulι.preimageIso (Ξ.functor.mapIso (P.ι.mapIso e))⟩
  invFun := _root_.Quotient.map
    (fun Y => ⟨Ξ.inverse.obj Y.obj,
      (hPQ _).2 (Q.prop_of_iso (Ξ.counitIso.app Y.obj).symm Y.property)⟩)
    fun _ _ ⟨e⟩ => ⟨P.fullyFaithfulι.preimageIso (Ξ.inverse.mapIso (Q.ι.mapIso e))⟩
  left_inv := _root_.Quotient.ind fun X =>
    _root_.Quotient.sound ⟨P.fullyFaithfulι.preimageIso (Ξ.unitIso.app X.obj).symm⟩
  right_inv := _root_.Quotient.ind fun Y =>
    _root_.Quotient.sound ⟨Q.fullyFaithfulι.preimageIso (Ξ.counitIso.app Y.obj)⟩

end Polystable

/-! ### King stability: signs, isomorphisms, equivalences -/

section King

variable {M : Type w₂} [Category.{w₁} M]

/-- King stability only sees the signs of the form on the subobjects. -/
theorem IsKingStable.of_sign_eq {f g : M → ℝ} {X : M}
    (h : ∀ ⦃F : M⦄ (i : F ⟶ X), Mono i → SignType.sign (f F) = SignType.sign (g F))
    (hX : IsKingStable f X) : IsKingStable g X := by
  refine ⟨hX.1, fun F i hi hF hiso => ?_⟩
  have := hX.2 i hi hF hiso
  rw [← sign_eq_neg_one_iff, ← h i hi, sign_eq_neg_one_iff]
  exact this

/-- King semistability only sees the signs of the form on the subobjects. -/
theorem IsKingSemistable.of_sign_eq {f g : M → ℝ} {X : M}
    (h : ∀ ⦃F : M⦄ (i : F ⟶ X), Mono i → SignType.sign (f F) = SignType.sign (g F))
    (hX : IsKingSemistable f X) : IsKingSemistable g X := fun F i hi => by
  have := hX i hi
  rw [← sign_nonpos_iff, ← h i hi, sign_nonpos_iff]
  exact this

/-- King stability is invariant under isomorphism, for a form invariant under isomorphism. -/
theorem IsKingStable.of_iso {f : M → ℝ} {X X' : M} (e : X ≅ X') (hX : IsKingStable f X) :
    IsKingStable f X' := by
  refine ⟨fun h => hX.1 (h.of_iso e), fun F i hi hF hiso => hX.2 (i ≫ e.inv) inferInstance hF
    fun h => hiso ?_⟩
  have : IsIso (i ≫ e.inv ≫ e.hom) := by rw [← Category.assoc]; infer_instance
  simpa using this

variable [HasZeroMorphisms M] {A : Type u₁} [Category.{v₁} A] [HasZeroMorphisms A]

/-- **King stability through an equivalence**: for a form `f` on `A` invariant under isomorphism,
`Ξ X` is King-stable for `f ∘ Ξ⁻¹` exactly when `X` is nonzero and `f < 0` on its proper nonzero
subobjects. -/
theorem isKingStable_functor_obj_iff (Ξ : A ≌ M) (f : A → ℝ)
    (hf : ∀ ⦃X Y : A⦄, (X ≅ Y) → f X = f Y) (X : A) :
    IsKingStable (fun Z => f (Ξ.inverse.obj Z)) (Ξ.functor.obj X) ↔
      ¬IsZero X ∧ ∀ ⦃F : A⦄ (i : F ⟶ X), Mono i → ¬IsZero F → ¬IsIso i → f F < 0 := by
  have hzero : ∀ Y : A, IsZero (Ξ.functor.obj Y) → IsZero Y :=
    fun Y hY => (Ξ.inverse.map_isZero hY).of_iso (Ξ.unitIso.app Y)
  constructor
  · rintro ⟨hX, h⟩
    refine ⟨fun h0 => hX (Ξ.functor.map_isZero h0), fun F i _ hF hi => ?_⟩
    have := h (Ξ.functor.map i) inferInstance (fun h0 => hF (hzero F h0))
      (fun h0 => hi (isIso_of_reflects_iso i Ξ.functor))
    simp only at this
    rwa [← hf (show F ≅ Ξ.inverse.obj (Ξ.functor.obj F) from Ξ.unitIso.app F)] at this
  · rintro ⟨hX, h⟩
    refine ⟨fun h0 => hX (hzero X h0), fun F' j _ hF' hj => ?_⟩
    refine h (Ξ.inverse.map j ≫ Ξ.unitIso.inv.app X) inferInstance (fun hz => hF' ?_)
      fun hi => hj ?_
    · exact (Ξ.functor.map_isZero hz).of_iso (Ξ.counitIso.app F').symm
    · have : IsIso (Ξ.inverse.map j) := IsIso.of_isIso_comp_right _ (Ξ.unitIso.inv.app X)
      exact isIso_of_reflects_iso j Ξ.inverse

end King

end CategoryTheory

/-! ### The interface -/

open CategoryTheory

/-- The form `Σᵢ dim(X)ᵢ θᵢ` of a weight `θ` on the objects of a category with a dimension
vector. -/
def kingForm {M : Type w₂} {ι : Type*} [Fintype ι] (dim : M → ι → ℕ) (θ : ι → ℝ) (X : M) : ℝ :=
  ∑ i, (dim X i : ℝ) * θ i

/-- The `θ`-stable objects: `θ` vanishes on the dimension vector and the object is King-stable. -/
def kingStable {M : Type w₂} [Category.{w₁} M] {ι : Type*} [Fintype ι] (dim : M → ι → ℕ)
    (θ : ι → ℝ) : ObjectProperty M :=
  fun X => kingForm dim θ X = 0 ∧ IsKingStable (kingForm dim θ) X

/-- The `θ`-polystable objects of dimension vector `d`. -/
def kingPolystable {M : Type w₂} [Category.{w₁} M] [HasZeroMorphisms M] [HasFiniteBiproducts M]
    {ι : Type*} [Fintype ι] (dim : M → ι → ℕ) (θ : ι → ℝ) (d : ι → ℕ) : ObjectProperty M :=
  fun X => dim X = d ∧ IsPolystable (kingStable dim θ) X

/-- **An interface for King's moduli spaces of modules.** `M` stands for the category of
nilpotent modules over a quiver with relations `B` on the vertex set `ι`, and `dim` for the
dimension vector. For a dimension vector `d` and an integral weight `θ` with `θ(d) = 0`, `stack d θ`
stands for `[N(B, d)^{θ-ss} / GL(d)]` and `space d θ` for King's quotient `M_θ(B, d) ×_{M₀} {0}`.
The fields are the results of King and Alper, with their sources. -/
structure KingModuliInterface (M : Type w₂) [Category.{w₁} M] [Preadditive M]
    [HasFiniteBiproducts M] (ι : Type) [Fintype ι] (dim : M → ι → ℕ) where
  /-- Algebraic stacks over `ℂ` (`derived-alg-geo-lean`, milestone STK3). -/
  Stack : Type w
  /-- Schemes, or algebraic spaces, over `ℂ`. -/
  Space : Type w
  /-- The quotient stack `[N(B, d)^{θ-ss} / GL(d)]`. -/
  stack : (ι → ℕ) → (ι → ℤ) → Stack
  /-- King's quotient of the nilpotent semistable representations. -/
  space : (ι → ℕ) → (ι → ℤ) → Space
  /-- `M` is a good moduli space of `𝔛` (Alper, arXiv:0804.2242, Definition 4.1; milestone GM1). -/
  IsGoodModuliSpace : Stack → Space → Prop
  /-- A projective scheme over `ℂ`. -/
  IsProjective : Space → Prop
  /-- The complex points of a space. -/
  Point : Space → Type w
  /-- The closed points of a stack. -/
  ClosedPoint : Stack → Type w
  /-- **The good moduli space** (Alper, arXiv:0804.2242, Theorem 13.6 (i) and Remark 13.7, with
  base change to the fibre over the origin, Proposition 4.7 (i)). -/
  isGoodModuliSpace : ∀ d θ, ∑ i, (d i : ℤ) * θ i = 0 →
    IsGoodModuliSpace (stack d θ) (space d θ)
  /-- **Projectivity** (King, *Moduli of representations of finite dimensional algebras*, 1994,
  Section 2: the quotient is projective over the affine quotient `M₀(Q, d)`, and the fibre over
  the origin is a closed subscheme of a fibre). -/
  isProjective : ∀ d θ, IsProjective (space d θ)
  /-- **The points** (King, Proposition 3.2; Le Bruyn–Procesi, 1990, for the fibre over the
  origin): the complex points of the quotient are the isomorphism classes of `θ`-polystable
  modules of dimension vector `d`, when `θ(d) = 0`. -/
  pointEquiv : ∀ d θ, ∑ i, (d i : ℤ) * θ i = 0 →
    Point (space d θ) ≃ IsoClasses (kingPolystable dim (fun i => (θ i : ℝ)) d)
  /-- **The closed points of the stack** (King, Proposition 3.2 (i)): the closed orbits in the
  semistable locus are those of the polystable modules. -/
  closedPointEquiv : ∀ d θ, ∑ i, (d i : ℤ) * θ i = 0 →
    ClosedPoint (stack d θ) ≃ IsoClasses (kingPolystable dim (fun i => (θ i : ℝ)) d)

/-! ### The moduli space of a heart of finite length -/

namespace CategoryTheory.Triangulated.PreStabilityCondition.WithClassMap

variable {C : Type u} [Category.{v} C] [HasZeroObject C] [HasShift C ℤ] [Preadditive C]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] [IsTriangulated C]
  {Λ : Type u'} [AddCommGroup Λ] {v : K₀ C →+ Λ} (σ : WithClassMap C v) {t φ : ℝ}
  {M : Type w₂} [Category.{w₁} M] [Preadditive M] [HasFiniteBiproducts M] {ι : Type}
  [Fintype ι] [DecidableEq ι] {dim : M → ι → ℕ}

attribute [local instance] Abelian.hasFiniteBiproducts

/-- The polystable objects of class `w` and phase `φ` of the heart `P((t, t+1])`: finite direct
sums of stable objects of phase `φ`. -/
def polystableOfClass (t φ : ℝ) (w : Λ) : ObjectProperty (σ.slicing.HeartCat C t) :=
  fun X => classOf C v X.obj = w ∧ IsPolystable (fun Y => σ.slicing.IsStable φ Y.obj) X

/-- The real form `λ(eᵢ) = Im(e^{-iπφ} Z(sᵢ))` on dimension vectors. -/
def kingWeight (φ : ℝ) (s : ι → Λ) (i : ι) : ℝ :=
  (Complex.exp (-(((Real.pi * φ : ℝ) : ℂ) * Complex.I)) * σ.Z (s i)).im

omit [IsTriangulated C] [DecidableEq ι] in
theorem sum_mul_kingWeight (φ : ℝ) (s : ι → Λ) (n : ι → ℕ) :
    ∑ i, (n i : ℝ) * σ.kingWeight φ s i =
      (Complex.exp (-(((Real.pi * φ : ℝ) : ℂ) * Complex.I)) *
        σ.Z (∑ i, (n i : ℤ) • s i)).im := by
  simp only [kingWeight, map_sum, map_zsmul, Finset.mul_sum, Complex.im_sum, zsmul_eq_mul,
    Int.cast_natCast]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mul_left_comm]
  simp [Complex.mul_im]

omit [IsTriangulated C] [Preadditive M] [HasFiniteBiproducts M] [DecidableEq ι] in
theorem imPhase_inverse_obj (Ξ : σ.slicing.HeartCat C t ≌ M) (s : ι → Λ)
    (hcl : ∀ Y : M, classOf C v (Ξ.inverse.obj Y).obj = ∑ i, (dim Y i : ℤ) • s i) (Y : M) :
    σ.imPhase φ (Ξ.inverse.obj Y).obj = kingForm dim (σ.kingWeight φ s) Y := by
  rw [kingForm, sum_mul_kingWeight, imPhase, charge_def, hcl]

omit [IsTriangulated C] [DecidableEq ι] [HasFiniteBiproducts M] [Preadditive M]
  [Fintype ι] in
private lemma dim_eq_of_iso (dim_mono : ∀ ⦃Y X : M⦄ (i : Y ⟶ X), Mono i → dim Y ≤ dim X)
    {X Y : M} (e : X ≅ Y) : dim X = dim Y :=
  le_antisymm (dim_mono e.hom inferInstance) (dim_mono e.inv inferInstance)

omit [HasFiniteBiproducts M] [DecidableEq ι] in
/-- **Stable objects of bounded dimension vector.** If `θ` has the signs of `λ` on the dimension
vectors at most `d`, an object `Y` of the heart with `dim(Ξ Y) ≤ d` is stable of phase `φ` exactly
when `Ξ Y` is `θ`-stable. -/
theorem isStable_iff_kingStable (htφ : t < φ) (hφ : φ ≤ t + 1) (Ξ : σ.slicing.HeartCat C t ≌ M)
    (dim_mono : ∀ ⦃Y X : M⦄ (i : Y ⟶ X), Mono i → dim Y ≤ dim X) (s : ι → Λ)
    (hcl : ∀ Y : M, classOf C v (Ξ.inverse.obj Y).obj = ∑ i, (dim Y i : ℤ) • s i) {d : ι → ℕ}
    {θ : ι → ℝ} (hθ : ∀ X : M, dim X ≤ d →
      SignType.sign (kingForm dim θ X) = SignType.sign (kingForm dim (σ.kingWeight φ s) X))
    (Y : σ.slicing.HeartCat C t) (hY : dim (Ξ.functor.obj Y) ≤ d) :
    σ.slicing.IsStable φ Y.obj ↔ kingStable dim θ (Ξ.functor.obj Y) := by
  set f : σ.slicing.HeartCat C t → ℝ := fun Z => σ.imPhase φ Z.obj
  have hf : ∀ ⦃X Y : σ.slicing.HeartCat C t⦄, (X ≅ Y) → f X = f Y := fun X Y e =>
    σ.imPhase_iso φ ((σ.slicing.heartProp C t).ι.mapIso e)
  have hF : ∀ Z : M, f (Ξ.inverse.obj Z) = kingForm dim (σ.kingWeight φ s) Z :=
    σ.imPhase_inverse_obj Ξ s hcl
  have hfY : f Y = kingForm dim (σ.kingWeight φ s) (Ξ.functor.obj Y) := by
    rw [← hF]; exact hf (Ξ.unitIso.app Y)
  -- the forms `θ` and `λ` have the same signs on the subobjects of `Ξ Y`
  have hsub : ∀ ⦃Z : M⦄ (i : Z ⟶ Ξ.functor.obj Y), Mono i →
      SignType.sign (kingForm dim θ Z) = SignType.sign (f (Ξ.inverse.obj Z)) := fun Z i hi => by
    rw [hF]; exact hθ Z ((dim_mono i hi).trans hY)
  have hsub' : ∀ ⦃Z : M⦄ (i : Z ⟶ Ξ.functor.obj Y), Mono i →
      SignType.sign (f (Ξ.inverse.obj Z)) = SignType.sign (kingForm dim θ Z) :=
    fun Z i hi => (hsub i hi).symm
  have hzero : kingForm dim θ (Ξ.functor.obj Y) = 0 ↔ σ.imPhase φ Y.obj = 0 := by
    have h := hθ _ hY
    rw [← hfY] at h
    rw [← sign_eq_zero_iff, h, sign_eq_zero_iff]
  have hobj : ∀ Z : σ.slicing.HeartCat C t, IsZero Z ↔ IsZero Z.obj := fun Z =>
    ⟨fun h => (σ.slicing.heartProp C t).ι.map_isZero h,
      fun h => Slicing.HeartCat.isZero_of_obj_isZero C h⟩
  have htrans := isKingStable_functor_obj_iff Ξ f hf Y
  constructor
  · intro hst
    have h0 : σ.imPhase φ Y.obj = 0 := by
      obtain ⟨m, -, -, he⟩ := σ.exists_imPhase_of_semistable φ hst.1
      simp [he]
    obtain ⟨hY0, h⟩ := (σ.isStable_iff_forall_mono htφ hφ Y h0).1 hst
    refine ⟨hzero.2 h0, IsKingStable.of_sign_eq hsub' (htrans.2 ⟨fun hz => hY0 ((hobj Y).1 hz),
      fun F i hi hF hiso => h i hi (fun hz => hF ((hobj F).2 hz)) hiso⟩)⟩
  · rintro ⟨h0, hK⟩
    have h0' := hzero.1 h0
    obtain ⟨hY0, h⟩ := htrans.1 (IsKingStable.of_sign_eq hsub hK)
    exact (σ.isStable_iff_forall_mono htφ hφ Y h0').2 ⟨fun hz => hY0 ((hobj Y).2 hz),
      fun F i hi hF hiso => h i hi (fun hz => hF ((hobj F).1 hz)) hiso⟩

/-- **The moduli space of the semistable objects of class `w` and phase `φ` in a heart of finite
length**, over `KingModuliInterface`. Let `Ξ` be an additive equivalence of the heart
`P((t, t+1])` with the category `M` of the interface, with `[Ξ⁻¹ X] = Σᵢ dim(X)ᵢ sᵢ` for classes
`sᵢ` linearly independent over `ℤ`, and let `w = Σᵢ dᵢ sᵢ` with `Z(w) = r e^{iπφ}` for a real
`r`, and `φ ∈ (t, t+1]`. Then there is an integral weight `θ` with `θ(d) = 0` such that

* the `θ`-semistable modules of dimension vector `d` are the `λ`-semistable ones,
  `λ(d') = Im(e^{-iπφ} Z(d'))`;
* the quotient stack has a good moduli space which is projective;
* its points, and the closed points of the stack, correspond to the isomorphism classes of the
  polystable objects of class `w` and phase `φ`. -/
theorem exists_kingModuli (I : KingModuliInterface.{w} M ι dim) (htφ : t < φ) (hφ : φ ≤ t + 1)
    (Ξ : σ.slicing.HeartCat C t ≌ M) [Ξ.functor.Additive]
    (dim_mono : ∀ ⦃Y X : M⦄ (i : Y ⟶ X), Mono i → dim Y ≤ dim X) (s : ι → Λ)
    (hs : LinearIndependent ℤ s)
    (hcl : ∀ Y : M, classOf C v (Ξ.inverse.obj Y).obj = ∑ i, (dim Y i : ℤ) • s i)
    (d : ι → ℕ) {r : ℝ}
    (hZ : σ.Z (∑ i, (d i : ℤ) • s i) = r * Complex.exp (((Real.pi * φ : ℝ) : ℂ) * Complex.I)) :
    ∃ θ : ι → ℤ, ∑ i, (d i : ℤ) * θ i = 0 ∧
      (∀ X : M, dim X = d → (IsKingSemistable (kingForm dim fun i => (θ i : ℝ)) X ↔
        IsKingSemistable (kingForm dim (σ.kingWeight φ s)) X)) ∧
      I.IsGoodModuliSpace (I.stack d θ) (I.space d θ) ∧ I.IsProjective (I.space d θ) ∧
      Nonempty (I.Point (I.space d θ) ≃
        IsoClasses (σ.polystableOfClass t φ (∑ i, (d i : ℤ) • s i))) ∧
      Nonempty (I.ClosedPoint (I.stack d θ) ≃
        IsoClasses (σ.polystableOfClass t φ (∑ i, (d i : ℤ) • s i))) := by
  set lam := σ.kingWeight φ s
  -- an integral weight with the signs of `λ` on the dimension vectors at most `d`
  obtain ⟨θ, hθ⟩ := exists_int_sign_eq ((Finset.Iic d).image fun d' i => (d' i : ℤ)) lam
  set θR : ι → ℝ := fun i => (θ i : ℝ)
  have hsign : ∀ X : M, dim X ≤ d →
      SignType.sign (kingForm dim θR X) = SignType.sign (kingForm dim lam X) := fun X hX => by
    have := hθ (fun i => (dim X i : ℤ)) (Finset.mem_image.2 ⟨dim X, Finset.mem_Iic.2 hX, rfl⟩)
    simpa [kingForm, θR, mul_comm] using this
  have hlamd : ∑ i, (d i : ℝ) * lam i = 0 := by
    rw [sum_mul_kingWeight, hZ, mul_left_comm, ← Complex.exp_add, neg_add_cancel,
      Complex.exp_zero, mul_one, Complex.ofReal_im]
  have hθd : ∑ i, (d i : ℤ) * θ i = 0 := by
    have := hθ (fun i => (d i : ℤ)) (Finset.mem_image.2 ⟨d, Finset.mem_Iic.2 le_rfl, rfl⟩)
    simp only [Int.cast_natCast] at this
    rw [hlamd, sign_zero, sign_eq_zero_iff] at this
    exact_mod_cast this
  -- the polystable objects correspond
  have hdimiso : ∀ {X Y : M}, (X ≅ Y) → dim X = dim Y := fun e => dim_eq_of_iso dim_mono e
  have hclosed : (kingPolystable dim θR d).IsClosedUnderIsomorphisms :=
    ⟨fun e ⟨h1, n, Y, hY, ⟨e'⟩⟩ => ⟨(hdimiso e).symm.trans h1, n, Y, hY, ⟨e.symm ≪≫ e'⟩⟩⟩
  have hclass : ∀ X : σ.slicing.HeartCat C t,
      classOf C v X.obj = ∑ i, (d i : ℤ) • s i ↔ dim (Ξ.functor.obj X) = d := fun X => by
    have hX : classOf C v X.obj = ∑ i, (dim (Ξ.functor.obj X) i : ℤ) • s i := by
      rw [← hcl]
      exact classOf_iso C v (show X.obj ≅ (Ξ.inverse.obj (Ξ.functor.obj X)).obj from
        (σ.slicing.heartProp C t).ι.mapIso (Ξ.unitIso.app X))
    rw [hX]
    constructor
    · intro h
      have h0 := Fintype.linearIndependent_iff.1 hs
        (fun i => (dim (Ξ.functor.obj X) i : ℤ) - d i)
        (by simp only [sub_smul, Finset.sum_sub_distrib, h, sub_self])
      funext i
      have := h0 i
      omega
    · intro h; rw [h]
  have hpoly : ∀ X : σ.slicing.HeartCat C t, dim (Ξ.functor.obj X) = d →
      (IsPolystable (fun Y => σ.slicing.IsStable φ Y.obj) X ↔
        IsPolystable (kingStable dim θR) (Ξ.functor.obj X)) := fun X hX => by
    let P' : ObjectProperty (σ.slicing.HeartCat C t) :=
      (fun Y => σ.slicing.IsStable φ Y.obj) ⊓ fun Y => dim (Ξ.functor.obj Y) ≤ d
    let Q' : ObjectProperty M := kingStable dim θR ⊓ fun Y => dim Y ≤ d
    have hQ' : Q'.IsClosedUnderIsomorphisms := ⟨fun {X Y} e h => by
      obtain ⟨⟨h0, hK⟩, hd⟩ := h
      have hdim := hdimiso e
      have hk : kingForm dim θR Y = kingForm dim θR X := by simp only [kingForm, hdim]
      exact ⟨⟨hk.trans h0, IsKingStable.of_iso e hK⟩, show dim Y ≤ d from hdim ▸ hd⟩⟩
    have hPQ : ∀ Y, P' Y ↔ Q' (Ξ.functor.obj Y) := fun Y => by
      constructor
      · rintro ⟨h, hd⟩
        exact ⟨(σ.isStable_iff_kingStable htφ hφ Ξ dim_mono s hcl
          (fun X hX => hsign X hX) Y hd).1 h, hd⟩
      · rintro ⟨h, hd⟩
        exact ⟨(σ.isStable_iff_kingStable htφ hφ Ξ dim_mono s hcl
          (fun X hX => hsign X hX) Y hd).2 h, hd⟩
    have := isPolystable_functor_obj_iff Ξ hPQ X
    constructor
    · intro h
      exact (this.1 (h.inf fun Y i hi => (dim_mono (Ξ.functor.map i) inferInstance).trans
        hX.le)).mono inf_le_left
    · intro h
      exact (this.2 (h.inf fun Y i hi => (dim_mono i hi).trans hX.le)).mono inf_le_left
  have hPQ : ∀ X, σ.polystableOfClass t φ (∑ i, (d i : ℤ) • s i) X ↔
      kingPolystable dim θR d (Ξ.functor.obj X) := fun X => by
    constructor
    · rintro ⟨hc, hp⟩
      have hd := (hclass X).1 hc
      exact ⟨hd, (hpoly X hd).1 hp⟩
    · rintro ⟨hd, hp⟩
      exact ⟨(hclass X).2 hd, (hpoly X hd).2 hp⟩
  refine ⟨θ, hθd, fun X hX => ⟨IsKingSemistable.of_sign_eq fun F i hi => ?_,
    IsKingSemistable.of_sign_eq fun F i hi => ?_⟩, I.isGoodModuliSpace d θ hθd,
    I.isProjective d θ, ⟨(isoClassesEquiv Ξ hPQ).trans (I.pointEquiv d θ hθd).symm |>.symm⟩,
    ⟨(isoClassesEquiv Ξ hPQ).trans (I.closedPointEquiv d θ hθd).symm |>.symm⟩⟩
  · exact hsign F ((dim_mono i hi).trans hX.le)
  · exact (hsign F ((dim_mono i hi).trans hX.le)).symm

end CategoryTheory.Triangulated.PreStabilityCondition.WithClassMap
