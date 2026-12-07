/-
Copyright (c) 2026 Chris Dare. All rights reserved.
Released under the MIT license.
-/
import K3Twists.CategoryTheory.Triangulated.DiscreteValuation.Filtered

/-!
# Extending a filtration of the generic fibre to the family

Let `E` be a family over a discrete valuation ring `R` and `F_K → E_K → Q_K` a distinguished
triangle over the fraction field whose ends have models `F⁰`, `Q⁰` among the families. Then there
is a distinguished triangle `F → E → Q` of families whose generic fibre is isomorphic to the given
triangle by an isomorphism which is the identity on `E_K`.

The proof follows the paper: the class of the triangle, times a power of `ϖ`, is the generic
fibre of a class `Q⁰ → F⁰[1]` (base change for `Hom¹`), whose triangle `F⁰ → E' → Q⁰` has middle
term `E'` with `E'_K ≅ E_K`; a chain of elementary modifications joins `E'` to `E`; each step
modifies the triangle (`exists_modification_triangle`); and over `K` the composite isomorphism
is a power of `ϖ` on the middle term, which is divided out.

The models of `F_K` and `Q_K` are what existence of limits supplies after an extension of `R`;
this file works over a fixed `R`.

## Main results

* `DVRFibreHypotheses.ModificationChain.exists_triangle`: a triangle with middle term the start
  of a chain of elementary modifications is carried along the chain.
* `DVRFibreHypotheses.exists_saturation`: **the filtration extends to the family.**

## Tags

discrete valuation ring, elementary modification, saturation, Langton
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated

universe v₁ v₂ v₃ u₁ u₂ u₃

namespace CategoryTheory.Triangulated

theorem isIso_iterComp {C : Type u₁} [Category.{v₁} C] {X : C} (f : X ⟶ X) [IsIso f] (n : ℕ) :
    IsIso (iterComp f n) := by
  induction n with
  | zero => rw [iterComp_zero]; infer_instance
  | succ n ih => rw [iterComp_succ]; infer_instance

variable {D : Type u₁} [Category.{v₁} D] [HasZeroObject D] [HasShift D ℤ] [Preadditive D]
  [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D] [IsTriangulated D]
  {Dκ : Type u₂} [Category.{v₂} Dκ] [HasZeroObject Dκ] [HasShift Dκ ℤ] [Preadditive Dκ]
  [∀ n : ℤ, (shiftFunctor Dκ n).Additive] [Pretriangulated Dκ] [IsTriangulated Dκ]
  {DK : Type u₃} [Category.{v₃} DK] [HasZeroObject DK] [HasShift DK ℤ] [Preadditive DK]
  [∀ n : ℤ, (shiftFunctor DK n).Additive] [Pretriangulated DK]

namespace DVRFibreHypotheses

variable (H : DVRFibreHypotheses D Dκ DK)

omit [IsTriangulated D] [IsTriangulated Dκ] in
theorem isIso_iterComp_ϖK (X : DK) (n : ℕ) : IsIso (iterComp (H.ϖK.app X) n) :=
  have := H.isIso_ϖK_app X
  isIso_iterComp _ n

/-- **Multiplication by `ϖ^k`** as an automorphism of a triangle over `K`. -/
def scalarTriangleIso (k : ℕ) (T : Triangle DK) : T ≅ T :=
  have := H.isIso_iterComp_ϖK T.obj₁ k
  have := H.isIso_iterComp_ϖK T.obj₂ k
  have := H.isIso_iterComp_ϖK T.obj₃ k
  Triangle.isoMk _ _ (asIso (iterComp (H.ϖK.app T.obj₁) k))
    (asIso (iterComp (H.ϖK.app T.obj₂) k)) (asIso (iterComp (H.ϖK.app T.obj₃) k))
    (iterComp_app_comp H.ϖK T.mor₁ k).symm (iterComp_app_comp H.ϖK T.mor₂ k).symm (by
      dsimp
      rw [Functor.map_iterComp, H.shift_map_ϖK, iterComp_app_comp])

omit [IsTriangulated D] [IsTriangulated Dκ] in
@[simp]
theorem scalarTriangleIso_hom_hom₂ (k : ℕ) (T : Triangle DK) :
    (H.scalarTriangleIso k T).hom.hom₂ = iterComp (H.ϖK.app T.obj₂) k := rfl

omit [IsTriangulated D] [IsTriangulated Dκ] in
@[simp]
theorem scalarTriangleIso_inv_hom₂ (k : ℕ) (T : Triangle DK) :
    (H.scalarTriangleIso k T).inv.hom₂ =
      (have := H.isIso_iterComp_ϖK T.obj₂ k; inv (iterComp (H.ϖK.app T.obj₂) k)) := rfl

omit [IsTriangulated D] [IsTriangulated Dκ] in
theorem gen_map_iterComp_ϖ (X : D) (n : ℕ) :
    H.gen.map (iterComp (H.ϖ.app X) n) = iterComp (H.ϖK.app (H.gen.obj X)) n := by
  rw [Functor.map_iterComp, H.gen_map_ϖ]

variable {H}

/-- **Carrying a triangle along a chain of elementary modifications.** If `X → F₀ → Y` is a
distinguished triangle of families and a chain of elementary modifications starts at `(F₀, f₀)`,
then there are a distinguished triangle `X' → F₁ → Y'` of families, with `f₁ : F₁ → E₂` the
isomorphism at the end of the chain, and a morphism of triangles to `X → F₀ → Y` which is an
isomorphism over `K` and satisfies `φ₂ ≫ f₀ = f₁ ≫ ϖ^N`. -/
theorem ModificationChain.exists_triangle {E₂ : D} :
    ∀ {F₀ : D} {f₀ : F₀ ⟶ E₂} (_ : H.ModificationChain F₀ f₀) {X Y : D} {x : X ⟶ F₀}
      {y : F₀ ⟶ Y} {z : Y ⟶ X⟦(1 : ℤ)⟧}, Triangle.mk x y z ∈ distTriang D → H.PR X →
      H.PR F₀ → H.PR Y →
      ∃ (F₁ X' Y' : D) (f₁ : F₁ ⟶ E₂) (x' : X' ⟶ F₁) (y' : F₁ ⟶ Y') (z' : Y' ⟶ X'⟦(1 : ℤ)⟧)
        (φ : Triangle.mk x' y' z' ⟶ Triangle.mk x y z) (N : ℕ), IsIso f₁ ∧
        Triangle.mk x' y' z' ∈ distTriang D ∧ H.PR X' ∧ H.PR Y' ∧
        IsIso (H.gen.map φ.hom₁) ∧ IsIso (H.gen.map φ.hom₂) ∧ IsIso (H.gen.map φ.hom₃) ∧
        φ.hom₂ ≫ f₀ = f₁ ≫ iterComp (H.ϖ.app E₂) N
  | _, _, .done f hf, X, Y, x, y, z, hT, hX, _, hY =>
    ⟨_, X, Y, f, x, y, z, 𝟙 _, 0, hf, hT, hX, hY, by rw [id_hom₁, Functor.map_id]; infer_instance,
      by rw [id_hom₂, Functor.map_id]; infer_instance,
      by rw [id_hom₃, Functor.map_id]; infer_instance, by simp⟩
  | _, _, .cons S rest, X, Y, x, y, z, hT, hX, hF, hY => by
    obtain ⟨X₁, Y₁, a', b', c', sF, sQ, hT₁, hX₁, hY₁, h₁, h₂, h₃, gF, gQ⟩ :=
      H.exists_modification_triangle hT hX hF hY S.isShortExact_q S.distTriang_s
    obtain ⟨F₁, X', Y', f₁, x', y', z', φ, N, hf₁, hT', hX', hY', g₁, g₂, g₃, hrel⟩ :=
      rest.exists_triangle hT₁ hX₁ S.mem hY₁
    let ψ : Triangle.mk a' b' c' ⟶ Triangle.mk x y z :=
      { hom₁ := sF, hom₂ := S.s, hom₃ := sQ, comm₁ := h₁, comm₂ := h₂, comm₃ := h₃ }
    have gs := (H.elementaryModification_mem S.isShortExact_q S.distTriang_s).2.1
    refine ⟨F₁, X', Y', f₁, x', y', z', φ ≫ ψ, N + 1, hf₁, hT', hX', hY', ?_, ?_, ?_, ?_⟩
    · rw [comp_hom₁, Functor.map_comp]
      have : IsIso (H.gen.map ψ.hom₁) := gF
      infer_instance
    · rw [comp_hom₂, Functor.map_comp]
      have : IsIso (H.gen.map ψ.hom₂) := gs
      infer_instance
    · rw [comp_hom₃, Functor.map_comp]
      have : IsIso (H.gen.map ψ.hom₃) := gQ
      infer_instance
    · rw [comp_hom₂, Category.assoc]
      change φ.hom₂ ≫ S.s ≫ _ = _
      rw [S.s_comp_f, ← Category.assoc, hrel, Category.assoc, ← iterComp_succ']

variable (H)

/-- **The filtration of the generic fibre extends to the family.** Let `E` be a family and
`F_K → E_K → Q_K → F_K[1]` a distinguished triangle over `K` whose ends are isomorphic to the
generic fibres of families `F⁰` and `Q⁰`. Then there is a distinguished triangle `F → E → Q` of
families whose generic fibre is isomorphic to the given triangle by an isomorphism which is the
identity on `E_K`. -/
theorem exists_saturation {E : D} (hE : H.PR E) {FK QK : DK} {u : FK ⟶ H.gen.obj E}
    {v : H.gen.obj E ⟶ QK} {w : QK ⟶ FK⟦(1 : ℤ)⟧} (hT : Triangle.mk u v w ∈ distTriang DK)
    {F₀ Q₀ : D} (hF₀ : H.PR F₀) (hQ₀ : H.PR Q₀) (α : H.gen.obj F₀ ≅ FK)
    (β : H.gen.obj Q₀ ≅ QK) :
    ∃ (F Q : D) (a : F ⟶ E) (b : E ⟶ Q) (c : Q ⟶ F⟦(1 : ℤ)⟧)
      (e : H.gen.mapTriangle.obj (Triangle.mk a b c) ≅ Triangle.mk u v w),
      Triangle.mk a b c ∈ distTriang D ∧ H.PR F ∧ H.PR Q ∧ e.hom.hom₂ = 𝟙 _ := by
  -- the class of the triangle, up to a power of `ϖ`, over `R`
  obtain ⟨ℓ, e, he⟩ := H.exists_gen_map_shift_eq hQ₀ hF₀ (β.hom ≫ w ≫ α.inv⟦(1 : ℤ)⟧')
  obtain ⟨E', i, p, hE'⟩ := distinguished_cocone_triangle₂ e
  have hE'R : H.PR E' := (H.PR_iff E').2 (H.Pκ.ext_of_isTriangulatedClosed₂ _
    (H.iPull.map_distinguished _ hE') ((H.PR_iff F₀).1 hF₀) ((H.PR_iff Q₀).1 hQ₀))
  -- the comparison over `K`
  have := H.isIso_iterComp_ϖK (H.gen.obj Q₀) ℓ
  have hT₁ := H.gen.map_distinguished _ hE'
  obtain ⟨m, hm₁, hm₂⟩ := complete_distinguished_triangle_morphism₂ _ (Triangle.mk u v w) hT₁ hT
    α.hom (iterComp (H.ϖK.app (H.gen.obj Q₀)) ℓ ≫ β.hom) (by
      dsimp
      rw [he]
      simp [← Functor.map_comp])
  let φ₀ : H.gen.mapTriangle.obj (Triangle.mk i p e) ⟶ Triangle.mk u v w :=
    { hom₁ := α.hom, hom₂ := m, hom₃ := iterComp (H.ϖK.app (H.gen.obj Q₀)) ℓ ≫ β.hom,
      comm₁ := hm₁, comm₂ := hm₂, comm₃ := by
        dsimp
        rw [he]
        simp [← Functor.map_comp] }
  have hm : IsIso m := isIso₂_of_isIso₁₃ φ₀ hT₁ hT (by dsimp [φ₀]; infer_instance)
    (by dsimp [φ₀]; infer_instance)
  -- the chain from `E'` to `E`
  obtain ⟨a, f, hf, ⟨C⟩⟩ := H.exists_modificationChain hE'R hE (asIso m)
  obtain ⟨F₁, X', Y', f₁, x', y', z', φ, N, hf₁, hT', hX', hY', g₁, g₂, g₃, hrel⟩ :=
    C.exists_triangle hE' hF₀ hE'R hQ₀
  -- the triangle with middle term `E`
  let eD : Triangle.mk x' y' z' ≅ Triangle.mk (x' ≫ f₁) (inv f₁ ≫ y') z' :=
    Triangle.isoMk _ _ (Iso.refl _) (asIso f₁) (Iso.refl _) (by simp) (by simp) (by simp)
  have hnew : Triangle.mk (x' ≫ f₁) (inv f₁ ≫ y') z' ∈ distTriang D :=
    isomorphic_distinguished _ hT' _ eD.symm
  have : IsIso (H.gen.mapTriangle.map φ) := by
    apply Triangle.isIso_of_isIsos <;> assumption
  have : IsIso φ₀ := by
    apply Triangle.isIso_of_isIsos <;> dsimp [φ₀] <;> infer_instance
  let Φ := H.gen.mapTriangle.mapIso eD.symm ≪≫ asIso (H.gen.mapTriangle.map φ) ≪≫ asIso φ₀ ≪≫
    H.scalarTriangleIso a _ ≪≫ (H.scalarTriangleIso N _).symm
  refine ⟨X', Y', x' ≫ f₁, inv f₁ ≫ y', z', Φ, hnew, hX', hY', ?_⟩
  -- the middle component is the identity
  have := H.isIso_iterComp_ϖK (H.gen.obj E) N
  have hkey : H.gen.map φ.hom₂ ≫ m ≫ iterComp (H.ϖK.app (H.gen.obj E)) a =
      H.gen.map f₁ ≫ iterComp (H.ϖK.app (H.gen.obj E)) N := by
    have hm' : iterComp (H.ϖK.app (H.gen.obj E')) a ≫ m =
        m ≫ iterComp (H.ϖK.app (H.gen.obj E)) a := iterComp_app_comp H.ϖK m a
    rw [← hm']
    change H.gen.map φ.hom₂ ≫ iterComp _ a ≫ (asIso m).hom = _
    rw [← hf, ← Functor.map_comp, hrel, Functor.map_comp, gen_map_iterComp_ϖ]
  simp only [Φ, Iso.trans_hom, comp_hom₂, Iso.symm_hom, asIso_hom,
    scalarTriangleIso_hom_hom₂, scalarTriangleIso_inv_hom₂]
  dsimp [φ₀]
  rw [reassoc_of% hkey, IsIso.hom_inv_id, Category.comp_id, ← Functor.map_comp]
  dsimp [eD]
  simp

end DVRFibreHypotheses

end CategoryTheory.Triangulated
