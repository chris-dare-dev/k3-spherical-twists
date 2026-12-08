/-
Copyright (c) 2026 Chris Dare. All rights reserved.
Released under the MIT license.
-/
import Mathlib.Algebra.Homology.ShortComplex.ShortExact
import Mathlib.CategoryTheory.ObjectProperty.FiniteProducts
import Mathlib.CategoryTheory.Triangulated.Subcategory
import Mathlib.CategoryTheory.Triangulated.TStructure.AbelianSubcategory

/-!
# Abelian subcategories of a triangulated category whose short exact sequences are triangles

Let `C` be a triangulated category and `P` a property of objects of `C` which is closed under
isomorphisms and extensions, contains zero, has no negative morphisms (`Hom(X, Y[n]) = 0` for
`n < 0`) and in which every morphism is admissible in the sense of Beilinson–Bernstein–Deligne
(the cone of `f : X → Y` is an extension of an object `Q` of `P` by `K[1]`, `K` in `P`). Then the
full subcategory of `P` is abelian (Beilinson–Bernstein–Deligne, *Faisceaux pervers*, 1.2, through
Mathlib's `Triangulated.AbelianSubcategory.abelian`), and its short exact sequences are exactly
the distinguished triangles of `C` with vertices in `P`.

This is the abstract step of the statement that the objects of one phase over a field form an
abelian category of finite length in which the short exact sequences are the triangles; the
geometric input is the admissibility of every morphism.

## Main definitions and results

* `ObjectProperty.IsAbelianSubcategory`: the hypotheses above.
* `ObjectProperty.IsAbelianSubcategory.abelian`: the abelian structure on `P.FullSubcategory`.
* `ObjectProperty.IsAbelianSubcategory.shortExact_of_distTriang` and
  `ObjectProperty.IsAbelianSubcategory.exists_distTriang_of_shortExact`: short exact sequences are
  the distinguished triangles.

## Tags

triangulated category, abelian subcategory, admissible morphism, heart
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
  CategoryTheory.Triangulated

universe v u

namespace CategoryTheory.ObjectProperty

variable {C : Type u} [Category.{v} C] [HasZeroObject C] [HasShift C ℤ] [Preadditive C]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]

/-- **An abelian subcategory of a triangulated category** in the sense of
Beilinson–Bernstein–Deligne, *Faisceaux pervers*, 1.2: a property of objects closed under
isomorphisms and extensions, containing zero, without negative morphisms, and in which every
morphism is admissible. -/
class IsAbelianSubcategory (P : ObjectProperty C) : Prop extends P.IsClosedUnderIsomorphisms,
    P.ContainsZero, P.IsTriangulatedClosed₂ where
  /-- There are no negative morphisms between objects of `P`. -/
  hom_shift_eq_zero : ∀ ⦃X Y : P.FullSubcategory⦄ ⦃n : ℤ⦄ (f : P.ι.obj X ⟶ (P.ι.obj Y)⟦n⟧),
    n < 0 → f = 0
  /-- Every morphism of `P` is admissible. -/
  admissible : AbelianSubcategory.admissibleMorphism P.ι = ⊤

namespace IsAbelianSubcategory

variable (P : ObjectProperty C) [P.IsAbelianSubcategory]

instance : P.IsClosedUnderBinaryProducts where
  limitsOfShape_le := by
    rintro X ⟨p⟩
    let X₁ := p.diag.obj ⟨WalkingPair.left⟩
    let X₂ := p.diag.obj ⟨WalkingPair.right⟩
    have h₁ : P X₁ := p.prop_diag_obj _
    have h₂ : P X₂ := p.prop_diag_obj _
    have hT := binaryProductTriangle_distinguished X₁ X₂
    have hprod : P (X₁ ⨯ X₂) := P.ext_of_isTriangulatedClosed₂ _ hT h₁ h₂
    refine P.prop_of_iso ?_ hprod
    exact (HasLimit.isoOfNatIso (diagramIsoPair p.diag)).symm ≪≫
      IsLimit.conePointUniqueUpToIso (limit.isLimit _) p.isLimit

instance : P.IsClosedUnderFiniteProducts := IsClosedUnderFiniteProducts.mk'

instance : HasFiniteProducts P.FullSubcategory := inferInstance

/-- **The full subcategory is abelian.** -/
@[instance_reducible]
def abelian [IsTriangulated C] : Abelian P.FullSubcategory :=
  AbelianSubcategory.abelian P.ι (IsAbelianSubcategory.hom_shift_eq_zero (P := P))
    (IsAbelianSubcategory.admissible (P := P))

variable {P}

/-- **Distinguished triangles with vertices in `P` are short exact.** -/
theorem shortExact_of_distTriang [IsTriangulated C] {X₁ X₂ X₃ : P.FullSubcategory}
    {f : X₁ ⟶ X₂} {g : X₂ ⟶ X₃} {δ : P.ι.obj X₃ ⟶ (P.ι.obj X₁)⟦(1 : ℤ)⟧}
    (hT : Triangle.mk (P.ι.map f) (P.ι.map g) δ ∈ distTriang C) :
    letI := abelian P
    (ShortComplex.mk f g (P.ι.map_injective (by
      simpa using comp_distTriang_mor_zero₁₂ _ hT))).ShortExact := by
  let := abelian P
  have hKer := AbelianSubcategory.isLimitKernelForkOfDistTriang
    (IsAbelianSubcategory.hom_shift_eq_zero (P := P)) f g δ hT
  have hCok := AbelianSubcategory.isColimitCokernelCoforkOfDistTriang
    (IsAbelianSubcategory.hom_shift_eq_zero (P := P)) f g δ hT
  exact ShortComplex.ShortExact.mk' (ShortComplex.exact_of_f_is_kernel _ hKer)
    (Fork.IsLimit.mono hKer) (Cofork.IsColimit.epi hCok)

/-- **Short exact sequences are distinguished triangles.** -/
theorem exists_distTriang_of_shortExact [IsTriangulated C]
    {S : ShortComplex P.FullSubcategory} (hS : letI := abelian P; S.ShortExact) :
    ∃ δ : P.ι.obj S.X₃ ⟶ (P.ι.obj S.X₁)⟦(1 : ℤ)⟧,
      Triangle.mk (P.ι.map S.f) (P.ι.map S.g) δ ∈ distTriang C := by
  let := abelian P
  have := hS.epi_g
  obtain ⟨K, i, δ, hT⟩ := AbelianSubcategory.exists_distinguished_triangle_of_epi
    (IsAbelianSubcategory.hom_shift_eq_zero (P := P)) (IsAbelianSubcategory.admissible (P := P))
    S.g
  have hK := AbelianSubcategory.isLimitKernelForkOfDistTriang
    (IsAbelianSubcategory.hom_shift_eq_zero (P := P)) i S.g δ hT
  let e : S.X₁ ≅ K := IsLimit.conePointUniqueUpToIso hS.fIsKernel hK
  have he : e.hom ≫ i = S.f := IsLimit.conePointUniqueUpToIso_hom_comp hS.fIsKernel hK
    WalkingParallelPair.zero
  refine ⟨δ ≫ (P.ι.map e.inv)⟦(1 : ℤ)⟧', isomorphic_distinguished _ hT _ ?_⟩
  refine Triangle.isoMk _ _ (P.ι.mapIso e) (Iso.refl _) (Iso.refl _) ?_ (by simp) ?_
  · dsimp
    rw [← he]
    simp
  · simp [← Functor.map_comp]

/-- **Image factorization through triangles.** A morphism `g : X → Y` of `P` factors as
`X --q--> I --j--> Y` where `K --ι--> X --q--> I` and `I --j--> Y --π--> L` are distinguished
triangles with vertices in `P` (`q` is the epimorphism onto the image, `j` the monomorphism). -/
theorem exists_image_factorization [IsTriangulated C] {X Y : C} (hX : P X) (hY : P Y)
    (g : X ⟶ Y) :
    ∃ (I K L : C) (q : X ⟶ I) (j : I ⟶ Y) (ι : K ⟶ X) (π : Y ⟶ L) (δ₁ : I ⟶ K⟦(1 : ℤ)⟧)
      (δ₂ : L ⟶ I⟦(1 : ℤ)⟧), P I ∧ P K ∧ P L ∧ q ≫ j = g ∧
        Triangle.mk ι q δ₁ ∈ distTriang C ∧ Triangle.mk j π δ₂ ∈ distTriang C := by
  let _ := abelian P
  let X' : P.FullSubcategory := ⟨X, hX⟩
  let Y' : P.FullSubcategory := ⟨Y, hY⟩
  let g' : X' ⟶ Y' := ObjectProperty.homMk g
  let S₁ := ShortComplex.mk (kernel.ι g') (Abelian.factorThruImage g')
    (by simp [← cancel_mono (Abelian.image.ι g')])
  let S₂ := ShortComplex.mk (kernel.ι g') g' (by simp)
  let φ : S₁ ⟶ S₂ := { τ₁ := 𝟙 _, τ₂ := 𝟙 _, τ₃ := Abelian.image.ι g' }
  have hS₁ : S₁.ShortExact := by
    refine ShortComplex.ShortExact.mk' ?_ (by dsimp [S₁]; infer_instance)
      (by dsimp [S₁]; infer_instance)
    exact (ShortComplex.exact_iff_of_epi_of_isIso_of_mono φ).2
      (ShortComplex.exact_of_f_is_kernel _ (kernelIsKernel g'))
  let S₃ := ShortComplex.mk (Abelian.image.ι g') (cokernel.π g') (by simp)
  have hS₃ : S₃.ShortExact :=
    ShortComplex.ShortExact.mk' (ShortComplex.exact_of_f_is_kernel _ (kernelIsKernel _))
      (by dsimp [S₃]; infer_instance) (by dsimp [S₃]; infer_instance)
  obtain ⟨δ₁, h₁⟩ := exists_distTriang_of_shortExact hS₁
  obtain ⟨δ₂, h₂⟩ := exists_distTriang_of_shortExact hS₃
  refine ⟨_, _, _, _, _, _, _, δ₁, δ₂, (Abelian.image g').property, (kernel g').property,
    (cokernel g').property, ?_, h₁, h₂⟩
  change (Abelian.factorThruImage g' ≫ Abelian.image.ι g').hom = g
  rw [Abelian.image.fac]
  rfl

end IsAbelianSubcategory

end CategoryTheory.ObjectProperty
