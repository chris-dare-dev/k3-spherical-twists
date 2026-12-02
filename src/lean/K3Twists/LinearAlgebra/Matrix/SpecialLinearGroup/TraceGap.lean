/-
Copyright (c) 2026 Chris Dare. All rights reserved.
Released under the MIT license.
-/
import K3Twists.Analysis.Matrix.SLTwoRate
import K3Twists.LinearAlgebra.Matrix.SpecialLinearGroup.DeckRepresentation
import Mathlib.Data.ZMod.Basic

/-!
# The trace gap of the deck matrices

A matrix `A = !![a, b; c, d]` of `SL(2, ℤ)` with `b ≡ 0 (mod 3)` has `ad ≡ 1 (mod 3)`, hence
`a ≡ d ≡ ±1` and `3 ∤ tr A`. So a hyperbolic such matrix has `|tr A| ≥ 4`, and its rate is at
least `sl2Rate 4 = 2 + √3`.

The matrices with `a ≡ d ≡ 1`, `b ≡ 0 (mod N)` form a subgroup `upperGammaOne N`: modulo `N` it is
the group of lower unitriangular matrices. For `N = 3` it contains the cusp matrices `u` of `⊗L`
and `N₀` of `T_𝒪`, hence `N(Θ) = u N₀` and every deck matrix, and all its traces are `≡ 2 (mod 3)`.
It does not contain `-1`. (Inside `SL(2, ℤ)` the image of the group `⟨Θ, L ∣ Θ³⟩` cannot contain
`-1`, which has order two; so the subgroup with `a ≡ d ≡ 1` is the right statement of the image,
and it maps isomorphically onto the image of `Γ⁰(3)` in `PSL(2, ℤ)`. That the image is all of
`upperGammaOne 3` is `CyclicFreeProduct.range_deckHom`.)

## Main results

* `DoublePlaneDeck.not_three_dvd_trace`, `DoublePlaneDeck.four_le_abs_trace`: the trace gap.
* `DoublePlaneDeck.upperGammaOne`, `DoublePlaneDeck.trace_mod_three_of_mem`,
  `DoublePlaneDeck.deckRep_mem`, `DoublePlaneDeck.cuspU_mem`, `DoublePlaneDeck.theta_mem`.
* `Matrix.sl2Rate_four`, `Matrix.sl2Rate_monotoneOn`, `DoublePlaneDeck.sl2Rate_abs_trace_ge`.
-/

open Matrix
open scoped MatrixGroups

namespace Matrix

/-- `sl2Rate 4 = 2 + √3`. -/
theorem sl2Rate_four : sl2Rate 4 = 2 + √3 := by
  have h : √((4 : ℝ) ^ 2 - 4) = 2 * √3 := by
    rw [show (4 : ℝ) ^ 2 - 4 = 2 ^ 2 * 3 by norm_num, Real.sqrt_mul (by norm_num),
      Real.sqrt_sq (by norm_num)]
  rw [sl2Rate, h]; ring

/-- `sl2Rate` is monotone on `[2, ∞)`. -/
theorem sl2Rate_monotoneOn : MonotoneOn sl2Rate (Set.Ici 2) := by
  intro s hs t _ hst
  simp only [Set.mem_Ici] at hs
  have : √(s ^ 2 - 4) ≤ √(t ^ 2 - 4) := Real.sqrt_le_sqrt (by nlinarith)
  unfold sl2Rate; linarith

end Matrix

namespace DoublePlaneDeck

/-- `3 ∤ tr A` for `A ∈ SL(2, ℤ)` with `A₀₁ ≡ 0 (mod 3)`. -/
theorem not_three_dvd_trace (A : SL(2, ℤ)) (h : (3 : ℤ) ∣ A 0 1) :
    ¬ (3 : ℤ) ∣ (A : Matrix (Fin 2) (Fin 2) ℤ).trace := by
  rw [trace_fin_two]
  intro ht
  have hdet := A.det_coe
  rw [det_fin_two] at hdet
  have h3 : ((A 0 1 : ℤ) : ZMod 3) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).2 h
  have ht3 : ((A 0 0 + A 1 1 : ℤ) : ZMod 3) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).2 ht
  have hd3 := congrArg (Int.cast : ℤ → ZMod 3) hdet
  push_cast at h3 ht3 hd3
  rw [h3, zero_mul, sub_zero] at hd3
  have hd : ((A 1 1 : ℤ) : ZMod 3) = -(A 0 0 : ℤ) := by
    rw [← sub_eq_zero, sub_neg_eq_add, add_comm]; exact ht3
  rw [hd] at hd3
  generalize ((A 0 0 : ℤ) : ZMod 3) = x at hd3
  revert x; decide

/-- **The trace gap.** A hyperbolic matrix of `SL(2, ℤ)` with `A₀₁ ≡ 0 (mod 3)` has
`|tr A| ≥ 4`. -/
theorem four_le_abs_trace (A : SL(2, ℤ)) (h : (3 : ℤ) ∣ A 0 1)
    (h2 : 2 < |(A : Matrix (Fin 2) (Fin 2) ℤ).trace|) :
    4 ≤ |(A : Matrix (Fin 2) (Fin 2) ℤ).trace| := by
  have h3 := not_three_dvd_trace A h
  rcases abs_cases (A : Matrix (Fin 2) (Fin 2) ℤ).trace with ⟨he, -⟩ | ⟨he, -⟩ <;>
    rw [he] at h2 ⊢ <;> omega

/-- The rate of such a matrix is at least `2 + √3`. -/
theorem sl2Rate_abs_trace_ge (A : SL(2, ℤ)) (h : (3 : ℤ) ∣ A 0 1)
    (h2 : 2 < |(A : Matrix (Fin 2) (Fin 2) ℤ).trace|) :
    2 + √3 ≤ sl2Rate |((A : Matrix (Fin 2) (Fin 2) ℤ).trace : ℝ)| := by
  rw [← sl2Rate_four]
  have h4 : (4 : ℝ) ≤ |((A : Matrix (Fin 2) (Fin 2) ℤ).trace : ℝ)| := by
    rw [← Int.cast_abs]; exact_mod_cast four_le_abs_trace A h h2
  exact sl2Rate_monotoneOn (by norm_num) (by simp only [Set.mem_Ici]; linarith) h4

/-- The matrices of `SL(2, ℤ)` with `a ≡ d ≡ 1` and `b ≡ 0 (mod N)`. -/
def upperGammaOne (N : ℕ) : Subgroup SL(2, ℤ) where
  carrier := {A | (((A : Matrix (Fin 2) (Fin 2) ℤ) 0 0 : ℤ) : ZMod N) = 1 ∧
    (((A : Matrix (Fin 2) (Fin 2) ℤ) 1 1 : ℤ) : ZMod N) = 1 ∧
    (((A : Matrix (Fin 2) (Fin 2) ℤ) 0 1 : ℤ) : ZMod N) = 0}
  mul_mem' := by
    rintro A B ⟨ha, hd, hb⟩ ⟨ha', hd', hb'⟩
    refine ⟨?_, ?_, ?_⟩ <;>
      simp [SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two, ha, hd, hb, ha', hd',
        hb']
  one_mem' := by simp
  inv_mem' := by
    rintro A ⟨ha, hd, hb⟩
    refine ⟨?_, ?_, ?_⟩ <;> simp [SpecialLinearGroup.coe_inv, adjugate_fin_two, ha, hd, hb]

lemma mem_upperGammaOne {N : ℕ} {A : SL(2, ℤ)} :
    A ∈ upperGammaOne N ↔ (((A : Matrix (Fin 2) (Fin 2) ℤ) 0 0 : ℤ) : ZMod N) = 1 ∧
      (((A : Matrix (Fin 2) (Fin 2) ℤ) 1 1 : ℤ) : ZMod N) = 1 ∧
      (((A : Matrix (Fin 2) (Fin 2) ℤ) 0 1 : ℤ) : ZMod N) = 0 := Iff.rfl

/-- Every element of `upperGammaOne 3` has trace `≡ 2 (mod 3)`. -/
theorem trace_mod_three_of_mem {A : SL(2, ℤ)} (hA : A ∈ upperGammaOne 3) :
    (((A : Matrix (Fin 2) (Fin 2) ℤ).trace : ℤ) : ZMod 3) = 2 := by
  obtain ⟨ha, hd, -⟩ := hA
  rw [trace_fin_two]; push_cast; rw [ha, hd]; rfl

theorem neg_one_not_mem_upperGammaOne_three : (-1 : SL(2, ℤ)) ∉ upperGammaOne 3 := by
  rintro ⟨ha, -, -⟩
  simp at ha
  revert ha; decide

theorem cuspU_mem : cuspU ∈ upperGammaOne 3 := by
  simp [mem_upperGammaOne, coe_cuspU]

theorem deckGen_mem (i : ℤ) : deckGen i ∈ upperGammaOne 3 := by
  refine ⟨?_, ?_, ?_⟩ <;> simp only [coe_deckGen, deckMatrix, of_apply, cons_val', cons_val_zero,
    cons_val_one, cons_val_fin_one, empty_val'] <;> push_cast <;>
    simp [show (3 : ZMod 3) = 0 from rfl]

theorem theta_mem : theta ∈ upperGammaOne 3 :=
  mul_mem cuspU_mem (deckGen_mem 0)

theorem deckRep_mem (g : FreeGroup (Fin 3)) : deckRep g ∈ upperGammaOne 3 := by
  induction g using FreeGroup.induction_on with
  | one => simp
  | of i => rw [deckRep_of]; exact deckGen_mem _
  | inv_of i h => rw [map_inv]; exact inv_mem h
  | mul x y hx hy => rw [map_mul]; exact mul_mem hx hy

end DoublePlaneDeck
