/-
Copyright (c) 2026 Chris Dare. All rights reserved.
Released under the MIT license.
-/
import K3Twists.CategoryTheory.Triangulated.Families.ExtendTriangle
import Mathlib.CategoryTheory.Linear.LinearFunctor

/-!
# Extending a triangle of families across a point, when morphisms localize

Let `C` be an affine curve with coordinate ring `A` and `x ∈ A` a function whose only zero is a
simple zero at a point `0`. Restriction from `C` to `C ∖ {0}` is a triangulated functor
`j : D ⥤ D'` between `A`-linear triangulated categories, under which morphisms localize at `x`
(flat base change): every morphism `j G₂ → (j G₁)[1]` becomes, after multiplication by a power of
`x`, the image of a morphism `G₂ → G₁[1]`; and `x` acts invertibly on objects over `C ∖ {0}`.
Then every triangle `j G₁ → P° → j G₂` over `C ∖ {0}` is the restriction of a triangle
`G₁ → P → G₂` over `C`.

## Main results

* `Functor.exists_distTriang_of_localization`: the extension, deduced from
  `Functor.exists_distTriang_of_lift`.

## Tags

triangulated functor, localization, family of complexes, flat base change
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated

universe w v₁ v₂ u₁ u₂

namespace CategoryTheory.Functor

variable {D : Type u₁} [Category.{v₁} D] [HasZeroObject D] [HasShift D ℤ] [Preadditive D]
  [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D]
  {D' : Type u₂} [Category.{v₂} D'] [HasZeroObject D'] [HasShift D' ℤ] [Preadditive D']
  [∀ n : ℤ, (shiftFunctor D' n).Additive] [Pretriangulated D']
  (j : D ⥤ D') [j.CommShift ℤ] [j.IsTriangulated]
  {A : Type w} [CommRing A] [CategoryTheory.Linear A D'] [∀ n : ℤ, (shiftFunctor D' n).Linear A]

omit [HasZeroObject D'] [HasShift D' ℤ] [∀ n : ℤ, (shiftFunctor D' n).Additive] [Pretriangulated D']
  [∀ n : ℤ, (shiftFunctor D' n).Linear A] in
/-- If multiplication by `x` is invertible on an object, so is multiplication by `x ^ k`. -/
theorem isIso_pow_smul_id {X : D'} (x : A) (hx : IsIso (x • 𝟙 X)) (k : ℕ) :
    IsIso ((x ^ k) • 𝟙 X) := by
  induction k with
  | zero => simpa using (inferInstance : IsIso (𝟙 X))
  | succ k ih =>
    have : (x ^ (k + 1)) • 𝟙 X = (x • 𝟙 X) ≫ ((x ^ k) • 𝟙 X) := by
      rw [CategoryTheory.Linear.smul_comp, Category.id_comp, smul_smul, pow_succ']
    rw [this]
    infer_instance

/-- **Extending a triangle across a point.** Let `j : D ⥤ D'` be a triangulated functor to an
`A`-linear triangulated category and `x ∈ A`. Suppose that every morphism
`f : j G₂ → (j G₁)[1]` satisfies `x^k f = j(e)` (up to the commutation of `j` with the shift) for
some `k` and some `e : G₂ → G₁[1]` (morphisms localize at `x`), and that `x` acts invertibly on
`j G₁`. Then every distinguished triangle of `D'` with ends isomorphic to `j G₁` and `j G₂` is
isomorphic to the image under `j` of a distinguished triangle `G₁ → P → G₂ → G₁[1]` of `D`. -/
theorem exists_distTriang_of_localization {G₁ G₂ : D} (x : A)
    (hloc : ∀ f : j.obj G₂ ⟶ (j.obj G₁)⟦(1 : ℤ)⟧, ∃ (k : ℕ) (e : G₂ ⟶ G₁⟦(1 : ℤ)⟧),
      j.map e ≫ (j.commShiftIso (1 : ℤ)).hom.app G₁ = (x ^ k) • f)
    (hx : IsIso (x • 𝟙 (j.obj G₁))) (T' : Triangle D') (hT' : T' ∈ distTriang D')
    (e₁ : T'.obj₁ ≅ j.obj G₁) (e₃ : T'.obj₃ ≅ j.obj G₂) :
    ∃ (P : D) (u : G₁ ⟶ P) (p : P ⟶ G₂) (e : G₂ ⟶ G₁⟦(1 : ℤ)⟧),
      Triangle.mk u p e ∈ distTriang D ∧ Nonempty (T' ≅ j.mapTriangle.obj (Triangle.mk u p e)) := by
  refine j.exists_distTriang_of_lift (fun f => ?_) T' hT' e₁ e₃
  obtain ⟨k, e, he⟩ := hloc f
  have := isIso_pow_smul_id x hx k
  refine ⟨e, asIso ((x ^ k) • 𝟙 (j.obj G₁)), ?_⟩
  rw [he, asIso_hom, Functor.map_smul, Functor.map_id, CategoryTheory.Linear.comp_smul,
    Category.comp_id]

end CategoryTheory.Functor
