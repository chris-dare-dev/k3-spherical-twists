/-
Copyright (c) 2026 Chris Dare. All rights reserved.
Released under the MIT license.
-/
import K3Twists.CategoryTheory.Triangulated.StabilityCondition.Persistence

/-!
# Objects filtered by a rigid object are finite sums of it

Let `S` be an object of a pretriangulated category with `Hom(S, S⟦1⟧) = 0`, for example a
spherical object of a 2-Calabi–Yau category, for which `Ext¹(S, S) = 0`. Every extension of
`S ^ {⊕ b}` by `S ^ {⊕ a}` then splits, so every object filtered by copies of `S` is isomorphic
to a finite sum `S ^ {⊕ n}`. In a semistable object whose stable factors are all copies of one
spherical object this gives `M ≅ S ^ {⊕ n}`.

## Main definitions

* `CategoryTheory.Triangulated.isotypicSum S n`: the sum `S ^ {⊕ n}`, built as
  `((0 ⊞ S) ⊞ S) ⊞ ⋯`.

## Main results

* `CategoryTheory.Triangulated.isotypicSumAddIso`: `S ^ {⊕ a} ⊞ S ^ {⊕ b} ≅ S ^ {⊕ (a + b)}`.
* `CategoryTheory.Triangulated.hom_isotypicSum_eq_zero`: if every morphism `S ⟶ T` vanishes, so
  does every morphism `S ^ {⊕ b} ⟶ T ^ {⊕ a}`.
* `CategoryTheory.Triangulated.exists_iso_isotypicSum`: **objects filtered by a rigid object.** If
  `Hom(S, S⟦1⟧) = 0`, every object filtered by copies of `S` is isomorphic to some `S ^ {⊕ n}`.

## Tags

rigid object, spherical object, extension, biproduct, semistable object
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open scoped ZeroObject

universe u v

namespace CategoryTheory.Triangulated

variable {C : Type u} [Category.{v} C] [HasZeroObject C] [HasShift C ℤ]
  [Preadditive C] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]

/-- The sum `S ^ {⊕ n}` of `n` copies of `S`, built as `((0 ⊞ S) ⊞ S) ⊞ ⋯`. -/
def isotypicSum (S : C) : ℕ → C
  | 0 => 0
  | n + 1 => isotypicSum S n ⊞ S

@[simp]
lemma isotypicSum_zero (S : C) : isotypicSum S 0 = 0 := rfl

lemma isZero_isotypicSum_zero (S : C) : IsZero (isotypicSum S 0) := isZero_zero C

@[simp]
lemma isotypicSum_succ (S : C) (n : ℕ) : isotypicSum S (n + 1) = (isotypicSum S n ⊞ S) := rfl

/-- `S ^ {⊕ a} ⊞ S ^ {⊕ b} ≅ S ^ {⊕ (a + b)}`. -/
def isotypicSumAddIso (S : C) (a : ℕ) : ∀ b : ℕ,
    isotypicSum S a ⊞ isotypicSum S b ≅ isotypicSum S (a + b)
  | 0 => (isoBiprodZero (isZero_isotypicSum_zero S)).symm
  | b + 1 => (biprod.associator _ _ _).symm ≪≫ biprod.mapIso (isotypicSumAddIso S a b) (.refl S)

/-- The shift of `S ^ {⊕ n}` is `(S⟦1⟧) ^ {⊕ n}`. -/
def isotypicSumShiftIso (S : C) : ∀ n : ℕ,
    (isotypicSum S n)⟦(1 : ℤ)⟧ ≅ isotypicSum (S⟦(1 : ℤ)⟧) n
  | 0 => (Functor.map_isZero _ (isZero_isotypicSum_zero S)).iso
      (isZero_isotypicSum_zero _)
  | n + 1 =>
    haveI := preservesBinaryBiproduct_of_preservesBinaryProduct (F := shiftFunctor C (1 : ℤ))
      (X := isotypicSum S n) (Y := S)
    (shiftFunctor C (1 : ℤ)).mapBiprod _ _ ≪≫
      biprod.mapIso (isotypicSumShiftIso S n) (.refl _)

/-- If every morphism `S ⟶ T` vanishes, so does every morphism `S ⟶ T ^ {⊕ a}`. -/
theorem hom_isotypicSum_eq_zero_right {S T : C} (h : ∀ f : S ⟶ T, f = 0) :
    ∀ (a : ℕ) (f : S ⟶ isotypicSum T a), f = 0
  | 0, _ => (isZero_isotypicSum_zero T).eq_of_tgt _ _
  | a + 1, f => by
    change S ⟶ isotypicSum T a ⊞ T at f
    change f = (0 : S ⟶ isotypicSum T a ⊞ T)
    refine biprod.hom_ext _ _ ?_ ?_
    · rw [hom_isotypicSum_eq_zero_right h a (f ≫ biprod.fst), zero_comp]
    · rw [h (f ≫ biprod.snd), zero_comp]

/-- If every morphism `S ⟶ T` vanishes, so does every morphism `S ^ {⊕ b} ⟶ T ^ {⊕ a}`. -/
theorem hom_isotypicSum_eq_zero {S T : C} (h : ∀ f : S ⟶ T, f = 0) (a : ℕ) :
    ∀ (b : ℕ) (f : isotypicSum S b ⟶ isotypicSum T a), f = 0
  | 0, _ => (isZero_isotypicSum_zero S).eq_of_src _ _
  | b + 1, f => by
    change isotypicSum S b ⊞ S ⟶ isotypicSum T a at f
    change f = (0 : isotypicSum S b ⊞ S ⟶ isotypicSum T a)
    refine biprod.hom_ext' _ _ ?_ ?_
    · rw [hom_isotypicSum_eq_zero h a b (biprod.inl ≫ f), comp_zero]
    · rw [hom_isotypicSum_eq_zero_right h a (biprod.inr ≫ f), comp_zero]

open PostnikovTower in
/-- **Objects filtered by a rigid object are finite sums of it.** If every morphism
`S ⟶ S⟦1⟧` vanishes, every object filtered by copies of `S` is isomorphic to `S ^ {⊕ n}` for
some `n`: each extension of `S ^ {⊕ b}` by `S ^ {⊕ a}` splits, its connecting morphism lying in
`Hom(S ^ {⊕ b}, (S⟦1⟧) ^ {⊕ a}) = 0`. -/
theorem exists_iso_isotypicSum {S : C} (h : ∀ f : S ⟶ S⟦(1 : ℤ)⟧, f = 0) {B : C}
    (hB : (isoTo S).extensionClosure B) : ∃ n, Nonempty (B ≅ isotypicSum S n) := by
  induction hB with
  | of_prop hX => exact ⟨1, ⟨hX.some ≪≫ isoZeroBiprod (isZero_isotypicSum_zero S)⟩⟩
  | of_isZero hX => exact ⟨0, ⟨hX.iso (isZero_isotypicSum_zero S)⟩⟩
  | ext T hT _ _ ih₁ ih₃ =>
    obtain ⟨a, ⟨e₁⟩⟩ := ih₁
    obtain ⟨b, ⟨e₃⟩⟩ := ih₃
    have hzero : T.mor₃ = 0 := by
      have h0 := hom_isotypicSum_eq_zero h a b
        (e₃.inv ≫ T.mor₃ ≫ (shiftFunctor C (1 : ℤ)).map e₁.hom ≫
          (isotypicSumShiftIso S a).hom)
      have : T.mor₃ = e₃.hom ≫ (e₃.inv ≫ T.mor₃ ≫ (shiftFunctor C (1 : ℤ)).map e₁.hom ≫
          (isotypicSumShiftIso S a).hom) ≫ (isotypicSumShiftIso S a).inv ≫
            (shiftFunctor C (1 : ℤ)).map e₁.inv := by
        simp [← Functor.map_comp]
      rw [this, h0, zero_comp, comp_zero]
    obtain ⟨e, -⟩ := exists_iso_binaryBiproduct_of_distTriang T hT hzero
    exact ⟨a + b, ⟨e ≪≫ biprod.mapIso e₁ e₃ ≪≫ isotypicSumAddIso S a b⟩⟩

end CategoryTheory.Triangulated
