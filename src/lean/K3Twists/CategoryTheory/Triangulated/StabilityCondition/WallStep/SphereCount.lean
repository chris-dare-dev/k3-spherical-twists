/-
Copyright (c) 2026 Chris Dare. All rights reserved.
Released under the MIT license.
-/
import K3Twists.CategoryTheory.Triangulated.StabilityCondition.WallStep
import K3Twists.LinearAlgebra.Lattice.PlainCharge

/-!
# At most two sphere types in a phase of a plain wall

Let `W : WallStep b q v carrier t₁ t₂` be a named wall with class map `v : K₀ C → Λ`, a bilinear
form `q` on `Λ` and the wall's charge `Z : Λ →+ ℂ`. At a phase `φ` assume that the stable spheres
have classes of square `-2` (the diagonal of `W.gram φ`) and that non-isomorphic ones pair
nonnegatively (its off-diagonal entries). Then:

* `WallStep.linearIndependent_sphereClass`: the classes of **three distinct sphere types of one
  phase are linearly independent**, because their charges lie on the ray of phase `φ`
  (`LinearMap.BilinForm.linearIndependent_of_charge`);
* `WallStep.card_sphereType_le_two`: if the charge is **plain** (`AddMonoidHom.IsPlain`: no three
  linearly independent classes have charges on one real line), **the phase has at most two
  sphere types**, and finitely many (`WallStep.finite_sphereType`).

Both hypotheses on the Gram matrix are published facts for a `2`-Calabi–Yau category with a
class map of Mukai's sign, `χ = -q ∘ v`: Riemann–Roch gives `v(S)² = -2` for a spherical `S`, and
for non-isomorphic stable `S`, `T` of one phase `Hom(S, T) = 0 = Hom(T, S)`, so by Serre duality
`q(v(S), v(T)) = -χ(S, T) = dim Ext¹(S, T) ≥ 0`. They are stated here as hypotheses on the
Gram matrix, since the library's `WallStep` does not carry the Euler form. The Picard-rank-one
instance, where every charge of a stability condition is plain, is
`AlgebraicGeometry.K3.PicardRankOne.RankOneWall.card_le_two`.

## References

Bayer–Bridgeland, arXiv:1310.8266, Lemma 3.3 (three stable rigid or semirigid objects of one
phase in Picard rank one); Bayer–Macrì, arXiv:1301.6968, Proposition 6.3 (a hyperbolic lattice
of rank two).

## Tags

wall, spherical object, Gram matrix, plain stability condition, phase
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits

universe w u u'

namespace CategoryTheory.Triangulated.WallStep

variable {C : Type u} [Category.{w} C] [HasZeroObject C] [HasShift C ℤ]
  [Preadditive C] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]
  {Λ : Type u'} [AddCommGroup Λ]
  {b : MukaiBudget C} {q : LinearMap.BilinForm ℤ Λ} {v : K₀ C →+ Λ}
  {carrier : Slicing C → ObjectProperty C} {t₁ t₂ : Slicing C}
  (W : WallStep b q v carrier t₁ t₂)

/-- The charge of a sphere type of phase `φ` is a positive multiple of `exp(iπφ)`. -/
theorem exists_charge_sphereClass {φ : ℝ} (i : W.SphereType φ) :
    ∃ m : ℝ, 0 < m ∧
      W.wall.Z (W.sphereClass φ i) = m * Complex.exp ((Real.pi * φ : ℝ) * Complex.I) := by
  obtain ⟨S, hS, rfl⟩ := SphereType.exists_eq_mk W i
  obtain ⟨m, hm, heq⟩ :=
    W.wall.compat φ S (W.semistable_of_stable φ S hS.1) (W.nonzero_of_stable φ S hS.1)
  exact ⟨m, hm, by rw [sphereClass_mk]; exact heq⟩

/-- **Three distinct sphere types of one phase have linearly independent classes**, if the
sphere classes have square `-2` and distinct types pair nonnegatively. -/
theorem linearIndependent_sphereClass {φ : ℝ} (hroot : ∀ i, W.gram φ i i = -2)
    (hnonneg : ∀ i j, i ≠ j → 0 ≤ W.gram φ i j) {ι : Fin 3 → W.SphereType φ}
    (hι : Function.Injective ι) : LinearIndependent ℤ (W.sphereClass φ ∘ ι) :=
  LinearMap.BilinForm.linearIndependent_of_charge q (fun k => hroot (ι k))
    (fun k l hkl => hnonneg (ι k) (ι l) (hι.ne hkl)) W.wall.Z (Complex.exp_ne_zero _)
    fun k => W.exists_charge_sphereClass (ι k)

/-- At a plain charge no three distinct sphere types share a phase. -/
theorem not_injective_fin_three (hplain : W.wall.Z.IsPlain) {φ : ℝ}
    (hroot : ∀ i, W.gram φ i i = -2) (hnonneg : ∀ i j, i ≠ j → 0 ≤ W.gram φ i j)
    (ι : Fin 3 → W.SphereType φ) : ¬Function.Injective ι := fun hι =>
  hplain (W.sphereClass φ ∘ ι) (Complex.exp ((Real.pi * φ : ℝ) * Complex.I))
    (fun k => by
      obtain ⟨m, -, hm⟩ := W.exists_charge_sphereClass (ι k)
      exact ⟨m, hm⟩)
    (W.linearIndependent_sphereClass hroot hnonneg hι)

/-- A type into which `Fin 3` does not inject is finite with at most two elements. -/
theorem finite_and_card_le_two_of_not_injective {α : Type*}
    (h : ∀ ι : Fin 3 → α, ¬Function.Injective ι) : Finite α ∧ Nat.card α ≤ 2 := by
  have hfin : Finite α := by
    by_contra hinf
    rw [not_finite_iff_infinite] at hinf
    exact h (Infinite.natEmbedding α ∘ Fin.val)
      ((Infinite.natEmbedding α).injective.comp Fin.val_injective)
  refine ⟨hfin, ?_⟩
  by_contra hcard
  have := Fintype.ofFinite α
  rw [Nat.card_eq_fintype_card] at hcard
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le (α := Fin 3) (β := α)
    (by rw [Fintype.card_fin]; omega)
  exact h e e.injective

/-- **A phase of a plain wall has finitely many sphere types.** -/
theorem finite_sphereType (hplain : W.wall.Z.IsPlain) {φ : ℝ}
    (hroot : ∀ i, W.gram φ i i = -2) (hnonneg : ∀ i j, i ≠ j → 0 ≤ W.gram φ i j) :
    Finite (W.SphereType φ) :=
  (finite_and_card_le_two_of_not_injective (W.not_injective_fin_three hplain hroot hnonneg)).1

/-- **A phase of a plain wall has at most two sphere types**, if the sphere classes have square
`-2` and distinct sphere types pair nonnegatively. -/
theorem card_sphereType_le_two (hplain : W.wall.Z.IsPlain) {φ : ℝ}
    (hroot : ∀ i, W.gram φ i i = -2) (hnonneg : ∀ i j, i ≠ j → 0 ≤ W.gram φ i j) :
    Nat.card (W.SphereType φ) ≤ 2 :=
  (finite_and_card_le_two_of_not_injective (W.not_injective_fin_three hplain hroot hnonneg)).2

end CategoryTheory.Triangulated.WallStep
