/-
Copyright (c) 2026 Chris Dare. All rights reserved.
Released under the MIT license.
-/
import K3Twists.CategoryTheory.Triangulated.SerreFunctor.MukaiLemma
import K3Twists.CategoryTheory.Triangulated.StabilityCondition.Tower

/-!
# The budget of self-extensions in a category with Serre functor `⟦2⟧`

Let `C` be a Hom-finite `k`-linear pretriangulated category with a Serre functor naturally
isomorphic to `⟦2⟧`. Mukai's lemma is then a theorem (`SerreFunctor/MukaiLemma.lean`), so the
budget theorems of `MukaiBudget` hold for `e = dim Ext¹ = selfExtDim k` with no assumed field.
This file states them in that form.

* `selfExtDim_hn_sum_le`: for every HN filtration of a phase predicate with Hom vanishing from
  higher to lower phase, `∑ e(A_i) ≤ e(E)`.
* `exists_selfExtDim_eq_sum_add_two_mul`: when every `e` is even (true in a `2`-Calabi–Yau category
  whose Euler form is even, a hypothesis of the setting), the difference is even:
  `e(E) = ∑ e(A_i) + 2d`.
* `selfExtDim_factor_eq_zero_of_rigid`: the semistable factors of a rigid object are rigid.
* `atMostOnce_selfExtDim_of_eq_two`: with evenness, an object with `e(E) = 2` has at most one
  semistable factor with `e = 2`, and all others are rigid.
* `card_nonrigid_factors_le`: with evenness, at most `e(E)/2` semistable factors are not rigid.

## Tags

Mukai's lemma, Serre functor, Harder–Narasimhan filtration, rigid object, semirigid object
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated

universe w v u

namespace CategoryTheory.Triangulated

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [HasZeroObject C] [HasShift C ℤ]
  [Preadditive C] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] [Linear k C]
  [SerreFunctor.HomFinite k C] (D : SerreFunctor.SerreFunctorData k C)
  (e : D.S ≅ shiftFunctor C (2 : ℤ)) {P : ℝ → ObjectProperty C}
  (hvan : ∀ φ₁ φ₂ A B, φ₂ < φ₁ → P φ₁ A → P φ₂ B → ∀ f : A ⟶ B, f = 0)

include e hvan

/-- **The budget of self-extensions along an HN filtration**: `∑ dim Ext¹(A_i, A_i) ≤
dim Ext¹(E, E)`. -/
theorem selfExtDim_hn_sum_le {E : C} (F : HNFiltration C P E) :
    ∑ i, selfExtDim k (F.factor i) ≤ selfExtDim k E :=
  (mukaiBudgetOfSerre k D e).hn_sum_le hvan F

/-- **The difference is even**: if every `dim Ext¹` is even, `dim Ext¹(E, E) = ∑ dim Ext¹(A_i, A_i)
+ 2d` for a natural number `d`. -/
theorem exists_selfExtDim_eq_sum_add_two_mul (heven : ∀ X : C, Even (selfExtDim k X)) {E : C}
    (F : HNFiltration C P E) :
    ∃ d : ℕ, selfExtDim k E = ∑ i, selfExtDim k (F.factor i) + 2 * d := by
  have hle := selfExtDim_hn_sum_le D e hvan F
  obtain ⟨a, ha⟩ := heven E
  obtain ⟨b, hb⟩ : Even (∑ i, selfExtDim k (F.factor i)) :=
    Finset.even_sum _ fun i _ => heven _
  exact ⟨a - b, by lia⟩

/-- **The semistable factors of a rigid object are rigid.** -/
theorem selfExtDim_factor_eq_zero_of_rigid {E : C} (hE : selfExtDim k E = 0)
    (F : HNFiltration C P E) (i : Fin F.n) : selfExtDim k (F.factor i) = 0 :=
  (mukaiBudgetOfSerre k D e).rigid_factors hvan hE F i

/-- **A semirigid object has at most one semirigid semistable factor, the others rigid**, when
every `dim Ext¹` is even. -/
theorem atMostOnce_selfExtDim_of_eq_two (heven : ∀ X : C, Even (selfExtDim k X)) {E : C}
    (hE : selfExtDim k E = 2) (F : HNFiltration C P E) :
    F.AtMostOnce (fun X => selfExtDim k X = 2) (fun X => selfExtDim k X = 0) :=
  (mukaiBudgetOfSerre k D e).atMostOnce_e_of_even hvan heven hE F

/-- **At most `e(E)/2` semistable factors are not rigid**, when every `dim Ext¹` is even. -/
theorem card_nonrigid_factors_le (heven : ∀ X : C, Even (selfExtDim k X)) {E : C}
    (F : HNFiltration C P E) :
    (Finset.univ.filter fun i => selfExtDim k (F.factor i) ≠ 0).card ≤ selfExtDim k E / 2 :=
  (mukaiBudgetOfSerre k D e).card_nonrigid_le_of_even hvan heven F

end CategoryTheory.Triangulated
