/-
Copyright (c) 2026 Chris Dare. All rights reserved.
Released under the MIT license.
-/
import K3Twists.AlgebraicGeometry.LocalProjectivePlane.Hypotheses
import K3Twists.CategoryTheory.Triangulated.StabilityCondition.Symmetry.Autoequivalence.Slicing.Stable

/-!
# Quivery hearts determine their stability conditions

Let `τ` be a point of the component `Stab†(D₀)` at which the three simple objects `S₀, S₁, S₂` of
a quivery heart are stable, with phases `φ_j` such that `|φ_j - φ_{j+1}| < 1` for `j` modulo
three. This file proves that the three objects *determine* `τ`: every point `η` with the central
charge of `τ` at which the `S_j` are stable is an even shift of `τ`
(`QuiveryHypotheses.quivery_determines`).

The phases of `S_j` at `η` are `φ_j + 2k_j` for integers `k_j`, since the central charges agree
(`PreStabilityCondition.WithClassMap.exists_eq_add_two_mul_of_Z_eq`). A nonzero morphism
`S_{j+1} → S_j[1]` (`LocalPlaneHypotheses.quivery_ext_ne_zero`) gives
`φ_{j+1} + 2k_{j+1} ≤ φ_j + 2k_j + 1`, and since `|φ_j - φ_{j+1}| < 1` this gives
`k_{j+1} ≤ k_j`; around the cycle the three integers are equal (`eq_of_cyclic_le`). After an even
shift the objects `S_j` have the phases `φ_j` at `η`, and the heart of `η` contains the quivery
heart and so equals it; a stability condition is determined by its central charge and its heart.
That last step is the field `QuiveryHypotheses.slicing_eq_of_quivery`.

## Sources

Bridgeland, *Stability conditions on triangulated categories*, arXiv:math/0212237,
Proposition 5.3 (a stability condition is its central charge and its heart), and two hearts of
bounded t-structures one of which contains the other are equal; a quivery heart is of finite
length with the three simple objects (Bayer and Macrì, arXiv:0912.0043, §6, Definition 6.1).

## Real objects

No field has an instance from geometry, for the reason recorded for `LocalPlaneHypotheses`: Mathlib
has no derived category of the local projective plane with its stability conditions.

## Tags

local projective plane, quivery heart, stability condition
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open CategoryTheory.Triangulated

namespace LocalProjectivePlane

/-- **Integers on a cycle.** If `|φ_j - φ_{j+1}| < 1` and
`φ_{j+1} + 2k_{j+1} ≤ φ_j + 2k_j + 1` for `j` modulo three, the three integers `k_j` are equal. -/
theorem eq_of_cyclic_le {φ : Fin 3 → ℝ} {k : Fin 3 → ℤ} (hφ : ∀ j, |φ j - φ (j + 1)| < 1)
    (h : ∀ j, φ (j + 1) + 2 * k (j + 1) ≤ φ j + 2 * k j + 1) (j : Fin 3) : k j = k 0 := by
  have step : ∀ j, k (j + 1) ≤ k j := fun j => by
    have h1 := h j
    have h2 := (abs_lt.mp (hφ j)).2
    have h3 : ((k (j + 1) - k j : ℤ) : ℝ) < 1 := by push_cast; linarith
    have : k (j + 1) - k j < 1 := by exact_mod_cast h3
    omega
  have s0 := step 0
  have s1 := step 1
  have s2 := step 2
  simp only [Fin.isValue, zero_add, show (1 : Fin 3) + 1 = 2 from rfl,
    show (2 : Fin 3) + 1 = 0 from rfl] at s0 s1 s2
  fin_cases j <;> simp <;> omega

variable {C : Type*} [Category C] [HasZeroObject C] [HasShift C ℤ]
  [Preadditive C] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]
  {v : K₀ C →+ PlaneClass} {Stab : Type*} [TopologicalSpace Stab] {Γ : Type*} [Group Γ]
  [MulAction Γ Stab] {Aut : Type*}

namespace LocalPlaneHypotheses

variable (H : LocalPlaneHypotheses C v Stab Γ Aut)

/-- `η` is an **even shift** of `τ`: the same central charge, and `P_η(ψ + 2n) = P_τ(ψ)` for some
integer `n` and all `ψ`. -/
def IsEvenShiftOf (η τ : Stab) : Prop :=
  (H.cond η).Z = (H.cond τ).Z ∧
    ∃ n : ℤ, ∀ ψ : ℝ, (H.cond η).slicing.P (ψ + 2 * n) = (H.cond τ).slicing.P ψ

/-- A family of objects **determines** `τ`: every `η` with the central charge of `τ` at which all
the objects are stable is an even shift of `τ`. -/
def Determines {ι : Type*} (S : ι → C) (τ : Stab) : Prop :=
  ∀ η : Stab, (H.cond η).Z = (H.cond τ).Z → (∀ j, ∃ ψ, (H.cond η).slicing.IsStable ψ (S j)) →
    H.IsEvenShiftOf η τ

end LocalPlaneHypotheses

/-- **A stability condition is its central charge and its heart**, for the quivery hearts: if the
simple objects `S_j` of a quivery heart are stable at `τ` with phases `φ_j` less than one apart
cyclically, and at `η`, with the central charge of `τ`, with the phases `φ_j + 2n`, then `η` is
the even shift `[2n]` of `τ` (Bridgeland, arXiv:math/0212237, Proposition 5.3; the heart of `η`
in the shifted window contains the quivery heart, so equals it). -/
structure QuiveryHypotheses (H : LocalPlaneHypotheses C v Stab Γ Aut) where
  /-- Bridgeland, arXiv:math/0212237, Proposition 5.3, for a quivery heart. -/
  slicing_eq_of_quivery : ∀ S ∈ H.quivery, ∀ (τ η : Stab) (φ : Fin 3 → ℝ) (n : ℤ),
    (H.cond η).Z = (H.cond τ).Z → (∀ j, (H.cond τ).slicing.IsStable (φ j) (S j)) →
      (∀ j, |φ j - φ (j + 1)| < 1) → (∀ j, (H.cond η).slicing.IsStable (φ j + 2 * n) (S j)) →
        ∀ ψ : ℝ, (H.cond η).slicing.P (ψ + 2 * n) = (H.cond τ).slicing.P ψ

namespace QuiveryHypotheses

variable {H : LocalPlaneHypotheses C v Stab Γ Aut} (Q : QuiveryHypotheses H)
include Q

/-- **The simple objects of a quivery heart determine the stability condition.** If the simple
objects `S_j` of a quivery heart are stable at `τ` with phases `φ_j` such that
`|φ_j - φ_{j+1}| < 1` for `j` modulo three, then every point with the central charge of `τ` at
which the `S_j` are stable is an even shift of `τ`. -/
theorem quivery_determines {S : Fin 3 → C} (hS : S ∈ H.quivery) {τ : Stab} {φ : Fin 3 → ℝ}
    (hτ : ∀ j, (H.cond τ).slicing.IsStable (φ j) (S j)) (hφ : ∀ j, |φ j - φ (j + 1)| < 1) :
    H.Determines S τ := by
  intro η hZ hη
  choose ψ hψ using hη
  have hk : ∀ j, ∃ k : ℤ, ψ j = φ j + 2 * k := fun j =>
    PreStabilityCondition.WithClassMap.exists_eq_add_two_mul_of_Z_eq hZ.symm (hτ j).1 (hψ j).1
      (hτ j).2.1
  choose k hk using hk
  have hle : ∀ j, φ (j + 1) + 2 * k (j + 1) ≤ φ j + 2 * k j + 1 := fun j => by
    obtain ⟨f, hf⟩ := H.quivery_ext_ne_zero S hS j
    have hsh := ((hψ j).shift 1).1
    push_cast at hsh
    by_contra hlt
    apply hf
    rw [← hk (j + 1)] at hlt
    rw [← hk j] at hlt
    exact (H.cond η).slicing.hom_vanishing _ _ _ _ (by linarith) (hψ (j + 1)).1 hsh f
  have hall := eq_of_cyclic_le hφ hle
  refine ⟨hZ, k 0, Q.slicing_eq_of_quivery S hS τ η φ (k 0) hZ hτ hφ fun j => ?_⟩
  rw [← hall j, ← hk j]
  exact hψ j

end QuiveryHypotheses

end LocalProjectivePlane
