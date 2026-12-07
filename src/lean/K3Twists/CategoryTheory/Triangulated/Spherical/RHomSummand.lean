/-
Copyright (c) 2026 Chris Dare. All rights reserved.
Released under the MIT license.
-/
import K3Twists.CategoryTheory.Triangulated.StabilityCondition.Weak.Foundation.Slicing.DivisibilityObstruction

/-!
# Summands detected by a functor which is fully faithful against them

Let `Ψ : D ⥤ M` be a functor between preadditive categories, `K` an object of `D` and `E`
another, such that `Ψ` induces bijections

  `Hom(K, E) ≅ Hom(ΨK, ΨE)`, `Hom(E, K) ≅ Hom(ΨE, ΨK)`, `Hom(K, K) ≅ Hom(ΨK, ΨK)`.

This is the situation of `Ψ = RHom(S, -)` from a triangulated category with a dg enhancement to
the derived category of dg modules over the endomorphism algebra of a spherical object `S`, for
`K` in the thick subcategory of `S` (Keller, *On differential graded categories*, ICM 2006,
Theorem 3.8, with dévissage from `K = S`). Then **a summand `ΨK` of `ΨE` lifts**: if
`ΨE ≅ ΨK ⊞ M'`, then `K` is a retract of `E` (`Functor.isRetract_of_iso_biprod`), and in a
pretriangulated category `E ≅ K ⊞ E'` (`Functor.exists_iso_biprod_of_iso_biprod`).

The bijections are hypotheses; neither Mathlib nor this library has the derived category of dg
modules over a dg algebra.
-/

open CategoryTheory CategoryTheory.Limits

namespace CategoryTheory.Functor

variable {D : Type*} [Category D] {M : Type*} [Category M] [Preadditive M]
  (Ψ : D ⥤ M)

/-- **A summand of `ΨE` of the form `ΨK` lifts to a retract.** If `Ψ` maps `Hom(K, E)` and
`Hom(E, K)` onto `Hom(ΨK, ΨE)` and `Hom(ΨE, ΨK)`, and is injective on `Hom(K, K)`, then an
isomorphism `ΨE ≅ ΨK ⊞ M'` gives maps `ι : K → E`, `π : E → K` with `ι ≫ π = 𝟙 K`. -/
theorem isRetract_of_iso_biprod {K E : D} {M' : M} [HasBinaryBiproduct (Ψ.obj K) M']
    (hKE : Function.Surjective (Ψ.map : (K ⟶ E) → (Ψ.obj K ⟶ Ψ.obj E)))
    (hEK : Function.Surjective (Ψ.map : (E ⟶ K) → (Ψ.obj E ⟶ Ψ.obj K)))
    (hKK : Function.Injective (Ψ.map : (K ⟶ K) → (Ψ.obj K ⟶ Ψ.obj K)))
    (e : Ψ.obj E ≅ Ψ.obj K ⊞ M') :
    ∃ (ι : K ⟶ E) (π : E ⟶ K), ι ≫ π = 𝟙 K := by
  obtain ⟨ι, hι⟩ := hKE (biprod.inl ≫ e.inv)
  obtain ⟨π, hπ⟩ := hEK (e.hom ≫ biprod.fst)
  refine ⟨ι, π, hKK ?_⟩
  rw [Ψ.map_comp, hι, hπ, Ψ.map_id]
  simp

/-- **The summand in a pretriangulated category**: under the same hypotheses,
`E ≅ K ⊞ E'` for some `E'`. -/
theorem exists_iso_biprod_of_iso_biprod [Preadditive D] [HasZeroObject D] [HasShift D ℤ]
    [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D]
    {K E : D} {M' : M} [HasBinaryBiproduct (Ψ.obj K) M']
    (hKE : Function.Surjective (Ψ.map : (K ⟶ E) → (Ψ.obj K ⟶ Ψ.obj E)))
    (hEK : Function.Surjective (Ψ.map : (E ⟶ K) → (Ψ.obj E ⟶ Ψ.obj K)))
    (hKK : Function.Injective (Ψ.map : (K ⟶ K) → (Ψ.obj K ⟶ Ψ.obj K)))
    (e : Ψ.obj E ≅ Ψ.obj K ⊞ M') : ∃ E' : D, Nonempty (E ≅ K ⊞ E') := by
  obtain ⟨ι, π, h⟩ := Ψ.isRetract_of_iso_biprod hKE hEK hKK e
  obtain ⟨E', e', -⟩ := Pretriangulated.exists_iso_biprod_of_retraction h
  exact ⟨E', ⟨e'⟩⟩

end CategoryTheory.Functor
