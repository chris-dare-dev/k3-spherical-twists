/-
Copyright (c) 2026 Chris Dare. All rights reserved.
Released under the MIT license.
-/
import K3Twists.CategoryTheory.Triangulated.SerreFunctor.TwoCalabiYau

/-!
# Mukai's lemma from Serre duality

Let `A → M → B → A⟦1⟧` be a distinguished triangle in a Hom-finite `k`-linear pretriangulated
category with `Hom(A, B) = 0`. Mukai's lemma says

  `dim Hom(A, A⟦1⟧) + dim Hom(B, B⟦1⟧) ≤ dim Hom(M, M⟦1⟧)`

when the category has a Serre functor `S` with `S A ≅ A⟦2⟧`.

## The proof

Consider the linear map `π : Hom(M, M⟦1⟧) → Hom(A, M⟦1⟧) × Hom(M, B⟦1⟧)`, `f ↦ (f ∘ i, p ∘ f)`,
and the map `L : Hom(A, A⟦1⟧) × Hom(B, B⟦1⟧) → Hom(A, M⟦1⟧) × Hom(M, B⟦1⟧)`,
`(a, b) ↦ (i ∘ a, b ∘ p)`.

* `L` is injective: its two components are, by the long exact Hom sequences of the triangle,
  injective as soon as `Hom(A, B) = 0` (`comp_mor₁_shift_injective`, `mor₂_comp_injective`).
* The range of `L` lies in the range of `π`: given `(a, b)`, a morphism `f` of triangles from the
  triangle to its shift, with `a` and `b` on the outer vertices, exists as soon as the square
  `B → A⟦1⟧ → A⟦2⟧` commutes, and that square lies in `Hom(B, A⟦2⟧)`, which Serre duality makes
  dual to `Hom(A, B) = 0` (`hom_shift_two_eq_zero`).

So `e(A) + e(B) = dim range L ≤ dim range π ≤ e(M)`. Only the pointwise isomorphism `S A ≅ A⟦2⟧`
at the first vertex is used, not a natural isomorphism `S ≅ ⟦2⟧`, and no linearity of the shift
functor.

The core statement, `selfExtDim_add_le_of_hom_eq_zero`, needs no Serre functor at all: it asks
for `Hom(A, B) = 0` and `Hom(B, A⟦1⟧⟦1⟧) = 0`. The example in the implementation notes of
`StabilityCondition/Budget.lean` shows that the second vanishing cannot be dropped.

## Main results

* `CategoryTheory.Triangulated.selfExtDim_add_le_of_hom_eq_zero`: the inequality from the two
  vanishings.
* `CategoryTheory.SerreFunctor.SerreFunctorData.hom_shift_two_eq_zero`: Serre duality turns
  `Hom(A, B) = 0` into `Hom(B, A⟦1⟧⟦1⟧) = 0`.
* `CategoryTheory.SerreFunctor.SerreFunctorData.selfExtDim_add_le`: **Mukai's lemma**.
* `CategoryTheory.Triangulated.mukaiBudgetOfSerre`: the Mukai budget `e = dim Ext¹` of a category
  with a Serre functor isomorphic to `⟦2⟧`, with no assumed field.
* `CategoryTheory.Triangulated.TwoCYHypotheses.mukai_of_serre`: the field `mukai` of
  `TwoCYHypotheses` follows from its fields `homFinite` and `serre`;
  `TwoCYHypotheses.ofSerre` builds the structure without it.

## References

* S. Mukai, *On the moduli space of bundles on K3 surfaces I*, in *Vector bundles on algebraic
  varieties*, Tata Inst. Fund. Res. Stud. Math. 11 (1987).
* A. Bayer, T. Bridgeland, *Derived automorphism groups of K3 surfaces of Picard rank 1*,
  arXiv:1310.8266, Lemma 2.5.

## Tags

Mukai's lemma, Serre duality, self-extensions, Calabi–Yau category
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated

universe w v u

namespace CategoryTheory.Triangulated

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [HasZeroObject C] [HasShift C ℤ]
  [Preadditive C] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] [Linear k C]

section Core

variable (T : Triangle C) (hT : T ∈ distTriang C)
include hT

/-- If `Hom(A, B) = 0`, composing with `i⟦1⟧ : A⟦1⟧ → M⟦1⟧` is injective on `Hom(X, A⟦1⟧)` for
`X = A`: the long exact sequence `Hom(A, B) → Hom(A, A⟦1⟧) → Hom(A, M⟦1⟧)`. -/
theorem comp_mor₁_shift_injective (h₁₃ : ∀ f : T.obj₁ ⟶ T.obj₃, f = 0) :
    Function.Injective (Linear.rightComp k T.obj₁ (T.mor₁⟦(1 : ℤ)⟧')) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro a ha
  obtain ⟨g, rfl⟩ := Triangle.coyoneda_exact₁ T hT a ha
  rw [h₁₃ g, zero_comp]

/-- If `Hom(A, B) = 0`, precomposing with `p : M → B` is injective on `Hom(B, B⟦1⟧)`: the long
exact sequence `Hom(A⟦1⟧, B⟦1⟧) → Hom(B, B⟦1⟧) → Hom(M, B⟦1⟧)`, whose first term is
`Hom(A, B) = 0` because the shift is an equivalence. -/
theorem mor₂_comp_injective (h₁₃ : ∀ f : T.obj₁ ⟶ T.obj₃, f = 0) :
    Function.Injective (Linear.leftComp k (T.obj₃⟦(1 : ℤ)⟧) T.mor₂) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro b hb
  obtain ⟨g, rfl⟩ := Triangle.yoneda_exact₃ T hT b hb
  obtain ⟨h, rfl⟩ := (shiftFunctor C (1 : ℤ)).map_surjective g
  rw [h₁₃ h, Functor.map_zero, comp_zero]

/-- **Mukai's inequality from two vanishings.** For a distinguished triangle `A → M → B → A⟦1⟧`
with `Hom(A, B) = 0` and `Hom(B, A⟦1⟧⟦1⟧) = 0`, `e(A) + e(B) ≤ e(M)` for `e = dim Ext¹(−, −)`. -/
theorem selfExtDim_add_le_of_hom_eq_zero [SerreFunctor.HomFinite k C]
    (h₁₃ : ∀ f : T.obj₁ ⟶ T.obj₃, f = 0)
    (h₃₁ : ∀ g : T.obj₃ ⟶ (T.obj₁⟦(1 : ℤ)⟧)⟦(1 : ℤ)⟧, g = 0) :
    selfExtDim k T.obj₁ + selfExtDim k T.obj₃ ≤ selfExtDim k T.obj₂ := by
  let L := LinearMap.prodMap (Linear.rightComp k T.obj₁ (T.mor₁⟦(1 : ℤ)⟧'))
    (Linear.leftComp k (T.obj₃⟦(1 : ℤ)⟧) T.mor₂)
  let π := LinearMap.prod (Linear.leftComp k (T.obj₂⟦(1 : ℤ)⟧) T.mor₁)
    (Linear.rightComp k T.obj₂ (T.mor₂⟦(1 : ℤ)⟧'))
  have hL : Function.Injective L := by
    intro x y hxy
    simp only [L, LinearMap.prodMap_apply, Prod.mk.injEq] at hxy
    exact Prod.ext (comp_mor₁_shift_injective T hT h₁₃ hxy.1)
      (mor₂_comp_injective T hT h₁₃ hxy.2)
  have hrange : LinearMap.range L ≤ LinearMap.range π := by
    rintro _ ⟨⟨a, b⟩, rfl⟩
    have hT' : (Triangle.shiftFunctor C 1).obj T ∈ distTriang C :=
      Triangle.shift_distinguished T hT 1
    obtain ⟨f, hf₁, hf₂⟩ := complete_distinguished_triangle_morphism₂ T
      ((Triangle.shiftFunctor C 1).obj T) hT hT' (-a) (-b)
      (h₃₁ _ |>.trans (h₃₁ _).symm)
    have e₁ : ((Triangle.shiftFunctor C 1).obj T).mor₁ = -(T.mor₁⟦(1 : ℤ)⟧') := by
      simp [Triangle.shiftFunctor]
    have e₂ : ((Triangle.shiftFunctor C 1).obj T).mor₂ = -(T.mor₂⟦(1 : ℤ)⟧') := by
      simp [Triangle.shiftFunctor]
    rw [e₁] at hf₁
    rw [e₂] at hf₂
    have hf₁' : T.mor₁ ≫ f = a ≫ T.mor₁⟦(1 : ℤ)⟧' := hf₁.trans (Preadditive.neg_comp_neg _ _)
    have hf₂' : T.mor₂ ≫ b = f ≫ T.mor₂⟦(1 : ℤ)⟧' :=
      neg_inj.mp ((Preadditive.comp_neg _ _).symm.trans (hf₂.trans (Preadditive.comp_neg _ _)))
    refine ⟨(show T.obj₂ ⟶ T.obj₂⟦(1 : ℤ)⟧ from f), ?_⟩
    change (T.mor₁ ≫ f, f ≫ T.mor₂⟦(1 : ℤ)⟧') = (a ≫ T.mor₁⟦(1 : ℤ)⟧', T.mor₂ ≫ b)
    exact Prod.ext hf₁' hf₂'.symm
  calc selfExtDim k T.obj₁ + selfExtDim k T.obj₃
      = Module.finrank k ((T.obj₁ ⟶ T.obj₁⟦(1 : ℤ)⟧) × (T.obj₃ ⟶ T.obj₃⟦(1 : ℤ)⟧)) :=
        (Module.finrank_prod).symm
    _ = Module.finrank k (LinearMap.range L) := (LinearMap.finrank_range_of_inj hL).symm
    _ ≤ Module.finrank k (LinearMap.range π) := Submodule.finrank_mono hrange
    _ ≤ selfExtDim k T.obj₂ := LinearMap.finrank_range_le π

end Core

end CategoryTheory.Triangulated

namespace CategoryTheory.SerreFunctor.SerreFunctorData

open CategoryTheory.Triangulated

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [HasZeroObject C] [HasShift C ℤ]
  [Preadditive C] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] [Linear k C]
  (D : SerreFunctorData k C)

omit [HasZeroObject C] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] in
/-- **Serre duality in degree two**: if `S A ≅ A⟦2⟧` and `Hom(A, B) = 0`, then
`Hom(B, A⟦1⟧⟦1⟧) = 0`, since `Hom(B, S A)` is the dual of `Hom(A, B)`. -/
theorem hom_shift_two_eq_zero {A B : C} (eA : D.S.obj A ≅ A⟦(2 : ℤ)⟧)
    (hAB : ∀ f : A ⟶ B, f = 0) (g : B ⟶ (A⟦(1 : ℤ)⟧)⟦(1 : ℤ)⟧) : g = 0 := by
  have h : g ≫ (shiftFunctorAdd' C 1 1 2 (by norm_num)).inv.app A ≫ eA.inv = 0 :=
    D.pairing_separating_right A B _ fun f => by rw [hAB f, map_zero, LinearMap.zero_apply]
  simpa using h

/-- **Mukai's lemma.** In a Hom-finite `k`-linear pretriangulated category with a Serre functor
`S`, let `A → M → B → A⟦1⟧` be a distinguished triangle with `Hom(A, B) = 0` and `S A ≅ A⟦2⟧`.
Then `dim Ext¹(A, A) + dim Ext¹(B, B) ≤ dim Ext¹(M, M)`. -/
theorem selfExtDim_add_le [HomFinite k C] (T : Triangle C) (hT : T ∈ distTriang C)
    (eA : D.S.obj T.obj₁ ≅ T.obj₁⟦(2 : ℤ)⟧) (h₁₃ : ∀ f : T.obj₁ ⟶ T.obj₃, f = 0) :
    selfExtDim k T.obj₁ + selfExtDim k T.obj₃ ≤ selfExtDim k T.obj₂ :=
  selfExtDim_add_le_of_hom_eq_zero T hT h₁₃ (D.hom_shift_two_eq_zero eA h₁₃)

end CategoryTheory.SerreFunctor.SerreFunctorData

namespace CategoryTheory.Triangulated

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [HasZeroObject C] [HasShift C ℤ]
  [Preadditive C] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] [Linear k C]

/-- **Mukai's lemma for a `2`-Calabi–Yau category**: Serre functor naturally isomorphic to `⟦2⟧`. -/
theorem selfExtDim_add_le_of_serre [SerreFunctor.HomFinite k C]
    (D : SerreFunctor.SerreFunctorData k C) (e : D.S ≅ shiftFunctor C (2 : ℤ))
    (T : Triangle C) (hT : T ∈ distTriang C) (h₁₃ : ∀ f : T.obj₁ ⟶ T.obj₃, f = 0) :
    selfExtDim k T.obj₁ + selfExtDim k T.obj₃ ≤ selfExtDim k T.obj₂ :=
  D.selfExtDim_add_le T hT (e.app T.obj₁) h₁₃

/-- **The Mukai budget of a category with Serre functor `⟦2⟧`**: `e = dim Ext¹`, with Mukai's
lemma proved rather than assumed. -/
def mukaiBudgetOfSerre (k : Type w) [Field k] [Linear k C] [SerreFunctor.HomFinite k C]
    (D : SerreFunctor.SerreFunctorData k C) (e : D.S ≅ shiftFunctor C (2 : ℤ)) : MukaiBudget C :=
  MukaiBudget.ofSelfExtDim k fun T hT h₁₃ => selfExtDim_add_le_of_serre D e T hT h₁₃

@[simp]
theorem mukaiBudgetOfSerre_e (k : Type w) [Field k] [Linear k C] [SerreFunctor.HomFinite k C]
    (D : SerreFunctor.SerreFunctorData k C) (e : D.S ≅ shiftFunctor C (2 : ℤ)) (X : C) :
    (mukaiBudgetOfSerre k D e).e X = selfExtDim k X :=
  rfl

/-- **The field `mukai` of `TwoCYHypotheses` is a theorem**: it follows from Hom-finiteness and
a Serre functor isomorphic to `⟦2⟧`, the fields `homFinite` and `serre`. -/
theorem TwoCYHypotheses.mukai_of_serre (hfin : SerreFunctor.HomFinite k C)
    (hserre : ∃ D : SerreFunctor.SerreFunctorData k C, Nonempty (D.S ≅ shiftFunctor C (2 : ℤ)))
    (T : Triangle C) (hT : T ∈ distTriang C) (h₁₃ : ∀ f : T.obj₁ ⟶ T.obj₃, f = 0) :
    selfExtDim k T.obj₁ + selfExtDim k T.obj₃ ≤ selfExtDim k T.obj₂ := by
  obtain ⟨D, ⟨e⟩⟩ := hserre
  exact selfExtDim_add_le_of_serre D e T hT h₁₃

/-- **`TwoCYHypotheses` without Mukai's lemma**: Hom-finiteness, a Serre functor isomorphic to
`⟦2⟧`, evenness and Riemann–Roch for simple objects give all the fields, `mukai` included. -/
theorem TwoCYHypotheses.ofSerre {Λ : Type*} [AddCommGroup Λ] {q : LinearMap.BilinForm ℤ Λ}
    {v : K₀ C →+ Λ} (hfin : SerreFunctor.HomFinite k C)
    (hserre : ∃ D : SerreFunctor.SerreFunctorData k C, Nonempty (D.S ≅ shiftFunctor C (2 : ℤ)))
    (heven : ∀ X : C, Even (selfExtDim k X))
    (hrr : ∀ X : C, Module.finrank k (X ⟶ X) = 1 →
      (∀ n : ℤ, n < 0 → ∀ f : X ⟶ X⟦n⟧, f = 0) →
      (selfExtDim k X : ℤ) = 2 + q (classOf C v X) (classOf C v X)) :
    TwoCYHypotheses k C q v :=
  ⟨hfin, hserre, TwoCYHypotheses.mukai_of_serre hfin hserre, heven, hrr⟩

end CategoryTheory.Triangulated
