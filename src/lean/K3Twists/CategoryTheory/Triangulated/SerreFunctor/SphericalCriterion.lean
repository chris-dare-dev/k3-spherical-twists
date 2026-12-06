/-
Copyright (c) 2026 Chris Dare. All rights reserved.
Released under the MIT license.
-/
import K3Twists.CategoryTheory.Triangulated.SerreFunctor.CompositionTrace
import DerivedAlgGeo.CategoryTheory.Triangulated.SerreFunctor.Objects
/-!
# A simple rigid object of a 2-Calabi–Yau category is spherical

Let `C` be a Hom-finite `k`-linear category with shifts and a Serre functor `S`, and let `E` be an
object with `S E ≅ E⟦2⟧`. If `End(E) = k`, `E` has no negative self-extensions and
`Ext¹(E, E) = 0`, then `E` is `2`-spherical (`SerreFunctor.SerreFunctorData.isSphericalObject_two`):
Serre duality `dim Hom(E, E⟦i⟧) = dim Hom(E, E⟦2 - i⟧)` kills the degrees above two and gives
`Hom(E, E⟦2⟧) ≅ End(E)^∨ = k`. In a `2`-Calabi–Yau category this holds for every object, so a
stable object with `Ext¹(E, E) = 0` is spherical: the statement that a field of a K3 typing
asks for "on a K3 surface" holds in every `2`-Calabi–Yau category.

## Tags

Serre functor, Calabi–Yau, spherical object, rigid object
-/

open CategoryTheory Limits Module

universe w v u

namespace CategoryTheory.SerreFunctor.SerreFunctorData

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [HasShift C ℤ] [∀ n : ℤ, (shiftFunctor C n).Additive] [∀ n : ℤ, (shiftFunctor C n).Linear k]
  [HomFinite k C] {D : SerreFunctorData k C}

/-- **A simple rigid object with `S E ≅ E⟦2⟧` is `2`-spherical.** -/
theorem isSphericalObject_two {E : C} (eE : D.S.obj E ≅ E⟦(2 : ℤ)⟧)
    (hend : Nonempty ((E ⟶ E) ≃ₗ[k] k)) (hneg : ∀ i : ℤ, i < 0 → ∀ f : E ⟶ E⟦i⟧, f = 0)
    (hext : ∀ f : E ⟶ E⟦(1 : ℤ)⟧, f = 0) : IsSphericalObject D 2 E := by
  have hzero : ∀ i : ℤ, finrank k (E ⟶ E⟦i⟧) = 0 → ∀ f : E ⟶ E⟦i⟧, f = 0 := fun i h f =>
    (Module.finrank_zero_iff.1 h).elim f 0
  have hfin0 : ∀ i : ℤ, i < 0 → finrank k (E ⟶ E⟦i⟧) = 0 := fun i hi =>
    Module.finrank_zero_iff.2 ⟨fun f g => (hneg i hi f).trans (hneg i hi g).symm⟩
  have hend1 : finrank k (E ⟶ E) = 1 := by
    obtain ⟨e⟩ := hend
    rw [e.finrank_eq, Module.finrank_self]
  have htop : finrank k (E ⟶ E⟦(2 : ℤ)⟧) = 1 := by
    rw [D.finrank_hom_shift_eq eE E 2, show (2 : ℤ) - 2 = 0 by norm_num,
      (Linear.homCongr k (Iso.refl E) ((shiftFunctorZero C ℤ).app E)).finrank_eq]
    exact hend1
  refine ⟨fun i hi0 hi2 f => ?_, hend, ?_, ⟨by exact_mod_cast eE⟩⟩
  · rcases lt_trichotomy i 0 with hlt | rfl | hgt
    · exact hneg i hlt f
    · exact absurd rfl hi0
    · rcases eq_or_ne i 1 with rfl | hi1
      · exact hext f
      · refine hzero i ?_ f
        rw [D.finrank_hom_shift_eq eE E i]
        exact hfin0 _ (by push_cast at hi2; omega)
  · have h : finrank k (E ⟶ E⟦((2 : ℕ) : ℤ)⟧) = finrank k k := by
      rw [Module.finrank_self]
      exact_mod_cast htop
    exact ⟨LinearEquiv.ofFinrankEq _ _ h⟩

end CategoryTheory.SerreFunctor.SerreFunctorData
