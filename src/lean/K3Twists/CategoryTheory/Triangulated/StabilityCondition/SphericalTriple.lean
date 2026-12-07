/-
Copyright (c) 2026 Chris Dare. All rights reserved.
Released under the MIT license.
-/
import K3Twists.CategoryTheory.Triangulated.StabilityCondition.WallEuler
import K3Twists.LinearAlgebra.Lattice.PlainCharge

/-!
# Three stable spherical objects of one phase

Let `σ = (Z, P)` be a prestability condition with class map `v : K₀ C → Λ` on a `k`-linear
triangulated category with a Serre functor, and let the Euler form descend to a bilinear form
`q` on `Λ` with Mukai's sign, `χ(E, F) = -q(v E, v F)`.

* `linearIndependent_classOf_of_isStable`: **three pairwise non-isomorphic `2`-spherical objects
  which are stable of one phase have linearly independent classes in `Λ`.** By Serre duality
  and Schur's lemma their classes have square `-2` and pairwise nonnegative pairings
  (`gram_of_isStable`), and their charges lie on one open ray; the lattice statement is
  `LinearMap.BilinForm.linearIndependent_of_charge`.
* `exists_iso_of_isPlain`: **at a plain stability condition at most two spherical objects are
  stable of any given phase**, up to isomorphism: among any three, two are isomorphic.

The classes are independent over `ℤ`; when `Λ` is free of finite rank this is independence in
`Λ ⊗ ℝ`.

## Tags

spherical object, stability condition, plain stability condition, linear independence
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits

universe w v u u'

namespace CategoryTheory.Triangulated.PreStabilityCondition.WithClassMap

variable {C : Type u} [Category.{v} C] [HasZeroObject C] [HasShift C ℤ]
  [Preadditive C] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] [IsTriangulated C]
  {k : Type w} [Field k] [Linear k C] [∀ n : ℤ, (shiftFunctor C n).Linear k]
  [SerreFunctor.HomFinite k C] (D : SerreFunctor.SerreFunctorData k C)
  {Λ : Type u'} [AddCommGroup Λ] {v : K₀ C →+ Λ} (σ : WithClassMap C v)
  (q : LinearMap.BilinForm ℤ Λ)

/-- **Three stable spherical objects of one phase have linearly independent classes.** -/
theorem linearIndependent_classOf_of_isStable
    (hχ : ∀ E F : C, euler k E F = -q (classOf C v E) (classOf C v F)) {φ : ℝ} {S : Fin 3 → C}
    (hsph : ∀ i, SerreFunctor.IsSphericalObject D 2 (S i))
    (hst : ∀ i, σ.slicing.IsStable φ (S i)) (hne : ∀ i j, i ≠ j → IsEmpty (S i ≅ S j)) :
    LinearIndependent ℤ (fun i ↦ classOf C v (S i)) := by
  refine LinearMap.BilinForm.linearIndependent_of_charge q
    (fun i ↦ by rw [← neg_neg (q _ _), ← hχ, (hsph i).euler_self])
    (fun i j hij ↦ by
      rw [(σ.gram_of_isStable D q hχ (hsph i) (hst i) (hst j) (hne i j hij)).2]
      exact Nat.cast_nonneg _)
    σ.Z (Complex.exp_ne_zero ((Real.pi * φ : ℝ) * Complex.I)) fun i ↦
      σ.compat φ (S i) (hst i).1 (hst i).2.1

/-- **At a plain stability condition a phase has at most two stable spherical objects**, up to
isomorphism: among three `2`-spherical objects stable of one phase, two are isomorphic. -/
theorem exists_iso_of_isPlain (hplain : σ.Z.IsPlain)
    (hχ : ∀ E F : C, euler k E F = -q (classOf C v E) (classOf C v F)) {φ : ℝ} {S : Fin 3 → C}
    (hsph : ∀ i, SerreFunctor.IsSphericalObject D 2 (S i))
    (hst : ∀ i, σ.slicing.IsStable φ (S i)) :
    ∃ i j, i ≠ j ∧ Nonempty (S i ≅ S j) := by
  by_contra h
  push Not at h
  have hne : ∀ i j, i ≠ j → IsEmpty (S i ≅ S j) := fun i j hij ↦ h i j hij
  refine hplain (fun i ↦ classOf C v (S i)) (Complex.exp ((Real.pi * φ : ℝ) * Complex.I))
    (fun i ↦ ?_) (σ.linearIndependent_classOf_of_isStable D q hχ hsph hst hne)
  obtain ⟨m, -, hm⟩ := σ.compat φ (S i) (hst i).1 (hst i).2.1
  exact ⟨m, hm⟩

end CategoryTheory.Triangulated.PreStabilityCondition.WithClassMap
