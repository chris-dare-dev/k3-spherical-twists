/-
Copyright (c) 2026 Chris Dare. All rights reserved.
Released under the MIT license.
-/
import K3Twists.CategoryTheory.MassProfile.OrdinaryInverse
import K3Twists.CategoryTheory.MassProfile.SquareTests

/-!
# Convergence tested on the squares of twists

Let `M`, `p_x` and the spherical objects `𝒮` be as in `OrdinaryMassMapData`, and fix `S ∈ 𝒮`.
If `p_{x_n} → p_q` pointwise, then `x_n → q` iff there is `κ > 0` with
`p_{x_n}(T_C² S) ≥ κ p_q(T_C² S)` for every spherical `C` and every `n`
(`OrdinaryMassMapData.tendsto_iff_exists_le_squares`). The test on all spherical objects is
the last of the eight tests of `OrdinaryMassMapData.tfae_of_tendsto`; the squares suffice by
`SquareTests.forall_le_ratio_iff`, whose hypotheses are the signed twist estimate at every point
and the choice of an auxiliary object `L` for each `A ∈ 𝒮`.
-/

open Filter Topology Set
open scoped NNReal

namespace OrdinaryMassMapData

variable {X Obj Λ P : Type*} [TopologicalSpace X] [TopologicalSpace P] [T2Space P]
  (D : OrdinaryMassMapData X Obj Λ P)

/-- **Squares of twists test convergence.** Assume the signed twist estimate
`|p_y(T_B^k U) - |k| p_y(B) h̄_B(U)| ≤ p_y(U)` at every point, masses positive on `𝒮`, and for each
`A ∈ 𝒮` an `L ∈ 𝒮` with `h̄_A(L) ≥ 1` such that each `T_A^{2j} L` (`j ≥ 1`) is spherical with
`h̄(T_A^{2j} L, S) ≥ 1`. If `p_{x_n} → p_q`, then `x_n → q` iff for some `κ > 0`,
`κ p_q(T_C² S) ≤ p_{x_n}(T_C² S)` for all spherical `C` and all `n`. -/
theorem tendsto_iff_exists_le_squares (tw : Obj → ℤ → Obj → Obj) (hbar : Obj → Obj → ℕ)
    (hest : ∀ y, ∀ B ∈ D.𝒮, ∀ U ∈ D.𝒮, ∀ k : ℤ,
      |(D.p y (tw B k U) : ℝ) - |(k : ℝ)| * D.p y B * hbar B U| ≤ D.p y U)
    (hpos : ∀ y, ∀ A ∈ D.𝒮, 0 < D.p y A) {S : Obj} (hS : S ∈ D.𝒮)
    (htw : ∀ C ∈ D.𝒮, tw C 2 S ∈ D.𝒮)
    (hL : ∀ A ∈ D.𝒮, ∃ L ∈ D.𝒮, 1 ≤ hbar A L ∧ ∀ j : ℕ, 1 ≤ j →
      tw A (2 * j) L ∈ D.𝒮 ∧ 1 ≤ hbar (tw A (2 * j) L) S)
    {x : ℕ → X} {q : X} (hx : Tendsto (D.p ∘ x) atTop (𝓝 (D.p q))) :
    Tendsto x atTop (𝓝 q) ↔ ∃ κ : ℝ, 0 < κ ∧ ∀ n, ∀ C ∈ D.𝒮,
      κ * D.p q (tw C 2 S) ≤ D.p (x n) (tw C 2 S) := by
  refine ((tfae_of_tendsto (D := D) hx).out 1 8).trans ?_
  -- the test on all of `𝒮` against the test on the squares, at each `n`
  have key : ∀ (κ : ℝ) (n : ℕ), (∀ A ∈ D.𝒮, κ ≤ D.p (x n) A / D.p q A) ↔
      ∀ C ∈ D.𝒮, κ ≤ D.p (x n) (tw C 2 S) / D.p q (tw C 2 S) := by
    intro κ n
    refine SquareTests.forall_le_ratio_iff D.𝒮 tw hbar (fun U => D.p (x n) U)
      (fun U => D.p q U) (fun U => (D.p (x n) U).2) (fun U => (D.p q U).2) ?_
      (fun A hA => by exact_mod_cast hpos q A hA) hS htw hL κ
    rintro r (rfl | rfl)
    · exact hest (x n)
    · exact hest q
  have hdiv : ∀ (κ : ℝ) (y : X) (A : Obj), A ∈ D.𝒮 →
      (κ ≤ D.p y A / D.p q A ↔ κ * D.p q A ≤ D.p y A) := fun κ y A hA =>
    le_div_iff₀ (by exact_mod_cast hpos q A hA)
  constructor
  · rintro ⟨κ, hκ, h⟩
    refine ⟨κ, by exact_mod_cast hκ, fun n C hC => ?_⟩
    have hall : ∀ A ∈ D.𝒮, (κ : ℝ) ≤ D.p (x n) A / D.p q A := fun A hA =>
      (hdiv _ _ A hA).2 (by exact_mod_cast h n A hA)
    exact (hdiv _ _ _ (htw C hC)).1 ((key κ n).1 hall C hC)
  · rintro ⟨κ, hκ, h⟩
    refine ⟨⟨κ, hκ.le⟩, by exact_mod_cast hκ, fun n A hA => ?_⟩
    have hsq : ∀ C ∈ D.𝒮, κ ≤ D.p (x n) (tw C 2 S) / D.p q (tw C 2 S) := fun C hC =>
      (hdiv _ _ _ (htw C hC)).2 (h n C hC)
    have := (hdiv _ _ A hA).1 ((key κ n).2 hsq A hA)
    exact_mod_cast this

end OrdinaryMassMapData
