/-
Copyright (c) 2026 Chris Dare. All rights reserved.
Released under the MIT license.
-/
import Mathlib.CategoryTheory.Triangulated.Functor

/-!
# Extending a triangle of families across a point

Let `C` be an affine curve with a function `x` whose only zero is a simple zero at a point `0`, and
let `G₁`, `G₂` be families of complexes over `C`. A triangle `G₁ → P° → G₂` of families over
`C ∖ {0}` extends to a triangle `G₁ → P → G₂` over `C`: the class `e° : G₂ → G₁[1]` of the
triangle over `C ∖ {0}`, multiplied by a power `x^k`, is the restriction of a class `e` over `C`,
because morphisms over `C ∖ {0}` are the localization at `x` of morphisms over `C` (flat base
change), and `x^k` is an automorphism of `G₁` away from `0`.

This file proves the statement for a triangulated functor `j : D ⥤ D'`, the restriction to
`C ∖ {0}`, under the hypothesis that every morphism `j G₂ → (j G₁)[1]` becomes the image of a
morphism `G₂ → G₁[1]` after composing with an automorphism of `j G₁`; the localization of `Hom`
at `x` supplies this with the automorphism `x^k`.

## Main results

* `Functor.exists_distTriang_of_lift`: every distinguished triangle `j G₁ → P' → j G₂ → (j G₁)[1]`
  is isomorphic to the image under `j` of a distinguished triangle `G₁ → P → G₂ → G₁[1]`.

## Tags

triangulated functor, distinguished triangle, family of complexes, localization
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated

universe v₁ v₂ u₁ u₂

namespace CategoryTheory.Functor

variable {D : Type u₁} [Category.{v₁} D] [HasZeroObject D] [HasShift D ℤ] [Preadditive D]
  [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D]
  {D' : Type u₂} [Category.{v₂} D'] [HasZeroObject D'] [HasShift D' ℤ] [Preadditive D']
  [∀ n : ℤ, (shiftFunctor D' n).Additive] [Pretriangulated D']
  (j : D ⥤ D') [j.CommShift ℤ] [j.IsTriangulated]

/-- **Extending a triangle along a triangulated functor.** Let `j : D ⥤ D'` be triangulated, and
`G₁ G₂ : D` such that every morphism `f : j G₂ → (j G₁)[1]` satisfies
`j(e) = f ≫ a[1]` (up to the commutation of `j` with the shift) for some `e : G₂ → G₁[1]` and
some automorphism `a` of `j G₁`. Then every distinguished triangle `T'` of `D'` with ends
isomorphic to `j G₁` and `j G₂` is isomorphic to the image under `j` of a distinguished triangle
`G₁ → P → G₂ → G₁[1]` of `D`. -/
theorem exists_distTriang_of_lift {G₁ G₂ : D}
    (hlift : ∀ f : j.obj G₂ ⟶ (j.obj G₁)⟦(1 : ℤ)⟧, ∃ (e : G₂ ⟶ G₁⟦(1 : ℤ)⟧)
      (a : j.obj G₁ ≅ j.obj G₁), j.map e ≫ (j.commShiftIso (1 : ℤ)).hom.app G₁ = f ≫ a.hom⟦1⟧')
    (T' : Triangle D') (hT' : T' ∈ distTriang D') (e₁ : T'.obj₁ ≅ j.obj G₁)
    (e₃ : T'.obj₃ ≅ j.obj G₂) :
    ∃ (P : D) (u : G₁ ⟶ P) (p : P ⟶ G₂) (e : G₂ ⟶ G₁⟦(1 : ℤ)⟧),
      Triangle.mk u p e ∈ distTriang D ∧ Nonempty (T' ≅ j.mapTriangle.obj (Triangle.mk u p e)) := by
  obtain ⟨e, a, he⟩ := hlift (e₃.inv ≫ T'.mor₃ ≫ e₁.hom⟦(1 : ℤ)⟧')
  obtain ⟨P, u, p, hT⟩ := distinguished_cocone_triangle₂ e
  refine ⟨P, u, p, e, hT, ⟨isoTriangleOfIso₁₃ _ _ hT' (j.map_distinguished _ hT) (e₁ ≪≫ a) e₃
    ?_⟩⟩
  dsimp
  rw [he]
  simp [Functor.map_comp]

end CategoryTheory.Functor
