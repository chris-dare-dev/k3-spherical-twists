/-
Copyright (c) 2026 Chris Dare. All rights reserved.
Released under the MIT license.
-/
import K3Twists.CategoryTheory.MassProfile.Basic

/-!
# Profiles fixed by a twist

Let `T` be a bijection of the objects (a spherical twist acting on isomorphism classes), `A` an
object (its centre) and `h` a functional on objects (the total dimension `h_A(E)` of
`Ext^*(A, E)`). The twist triangle `E → T E → (cone)` with cone a sum of `h(E)` shifts of `A`
gives, for every subadditive and shift-invariant functional `μ`, the bounds
`μ(T E) ≤ μ(E) + h(E) μ(A)` and `μ(T⁻¹ E) ≤ μ(E) + h(E) μ(A)`. A profile with both bounds that
vanishes on the centre is fixed by the twist (`Profile.apply_equiv_eq_of_apply_eq_zero`,
`Profile.comp_equiv_eq_of_apply_eq_zero`): in a limit of normalized masses along which the
centre becomes massless, the limit profile is invariant under the twist.
-/

open scoped NNReal

namespace Profile

variable {Obj : Type*}

/-- **A profile vanishing on the centre is fixed by the twist.** If
`μ(T E) ≤ μ(E) + h(E) μ(A)` and `μ(T⁻¹ E) ≤ μ(E) + h(E) μ(A)` for every `E`, and `μ(A) = 0`,
then `μ(T E) = μ(E)`. -/
theorem apply_equiv_eq_of_apply_eq_zero (μ : Profile Obj) (T : Obj ≃ Obj) (h : Obj → ℝ≥0)
    (A : Obj) (hT : ∀ E, μ (T E) ≤ μ E + h E * μ A)
    (hT' : ∀ E, μ (T.symm E) ≤ μ E + h E * μ A) (hA : μ A = 0) (E : Obj) :
    μ (T E) = μ E := by
  refine le_antisymm ?_ ?_
  · simpa [hA] using hT E
  · simpa [hA] using hT' (T E)

/-- **A profile vanishing on the centre is fixed by the twist**, as an equality of functions. -/
theorem comp_equiv_eq_of_apply_eq_zero (μ : Profile Obj) (T : Obj ≃ Obj) (h : Obj → ℝ≥0)
    (A : Obj) (hT : ∀ E, μ (T E) ≤ μ E + h E * μ A)
    (hT' : ∀ E, μ (T.symm E) ≤ μ E + h E * μ A) (hA : μ A = 0) : ⇑μ ∘ T = ⇑μ :=
  funext (apply_equiv_eq_of_apply_eq_zero μ T h A hT hT' hA)

end Profile
