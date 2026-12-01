/-
Copyright (c) 2026 Chris Dare. All rights reserved.
Released under the MIT license.
-/
import K3Twists.CategoryTheory.Triangulated.SerreFunctor.StableExt

/-!
# The integral phase gap

Let `C` be a `k`-linear Hom-finite triangulated category with a Serre functor, `σ` a
prestability condition, and `S₁`, `S₂` `σ`-stable of phases `φ₁`, `φ₂` with `φ₁ - φ₂ = m ∈ ℤ`,
not isomorphic up to the shift `S₁ ≇ S₂⟦m⟧`, with `S S₁ ≅ S₁⟦2⟧`. Then
`Hom(S₁, S₂⟦j⟧) = 0` for `j ≠ m + 1` (`finrank_hom_shift_eq_zero_of_isStable`), so the Euler form
has the single term of degree `m + 1`:

* `SerreFunctor.SerreFunctorData.euler_eq_negOnePow_mul_finrank_of_isStable`:
  `χ(S₁, S₂) = (-1)^{m+1} dim Hom(S₁, S₂⟦m + 1⟧)`;
* `SerreFunctor.SerreFunctorData.finrank_hom_shift_eq_natAbs_euler_of_isStable`:
  `dim Hom(S₁, S₂⟦m + 1⟧) = |χ(S₁, S₂)|`.

With `χ = -⟨v, v'⟩` in a 2-Calabi–Yau category this reads `dim Ext^{m+1}(S₁, S₂) = |⟨v(S₁), v(S₂)⟩|`.
The case `m = 0` is `finrank_ext_one_eq_neg_euler`.

## Tags

Serre functor, stability condition, phase, Euler form, Calabi–Yau
-/

noncomputable section

universe w v u

open CategoryTheory Limits Module Pretriangulated

namespace CategoryTheory.SerreFunctor.SerreFunctorData

open Triangulated

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [HasZeroObject C] [HasShift C ℤ]
  [Preadditive C] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] [Linear k C]
  [∀ n : ℤ, (shiftFunctor C n).Linear k] [HomFinite k C] (D : SerreFunctorData k C)
  [IsTriangulated C] {Λ : Type*} [AddCommGroup Λ] {v : K₀ C →+ Λ}
  (σ : PreStabilityCondition.WithClassMap C v) {S₁ S₂ : C} {φ₁ φ₂ : ℝ} {m : ℤ}
  (h₁ : σ.slicing.IsStable φ₁ S₁) (h₂ : σ.slicing.IsStable φ₂ S₂) (hm : φ₁ - φ₂ = m)
  (hiso : IsEmpty (S₁ ≅ S₂⟦m⟧)) (e : D.S.obj S₁ ≅ S₁⟦(2 : ℤ)⟧)

include h₁ h₂ hm hiso e

/-- **The Euler form of two stable objects with integral phase difference** has one term:
`χ(S₁, S₂) = (-1)^{m+1} dim Hom(S₁, S₂⟦m + 1⟧)`. -/
theorem euler_eq_negOnePow_mul_finrank_of_isStable :
    Triangulated.euler k S₁ S₂ = ((m + 1).negOnePow : ℤ) * finrank k (S₁ ⟶ S₂⟦m + 1⟧) := by
  rw [Triangulated.euler, finsum_eq_single _ (m + 1) fun i hi ↦ by
    rw [D.finrank_hom_shift_eq_zero_of_isStable σ h₁ h₂ hm hiso e i hi]; simp]

/-- **The integral phase gap**: two stable objects with integral phase difference `m`, not
isomorphic up to that shift, with `S S₁ ≅ S₁⟦2⟧`, have `dim Hom(S₁, S₂⟦m + 1⟧) = |χ(S₁, S₂)|`, and
`Hom(S₁, S₂⟦j⟧) = 0` for `j ≠ m + 1` (`finrank_hom_shift_eq_zero_of_isStable`). -/
theorem finrank_hom_shift_eq_natAbs_euler_of_isStable :
    finrank k (S₁ ⟶ S₂⟦m + 1⟧) = (Triangulated.euler k S₁ S₂).natAbs := by
  rw [D.euler_eq_negOnePow_mul_finrank_of_isStable σ h₁ h₂ hm hiso e, Int.natAbs_mul,
    Int.natAbs_of_isUnit (Units.isUnit _), one_mul, Int.natAbs_natCast]

end CategoryTheory.SerreFunctor.SerreFunctorData
