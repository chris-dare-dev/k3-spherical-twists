/-
Copyright (c) 2026 Chris Dare. All rights reserved.
Released under the MIT license.
-/
import K3Twists.LinearAlgebra.Matrix.ClosedTower

/-!
# A consistency model of the closed towers

The counts `c_n = r M^n` satisfy the tower bound with equality, and the deck bound because the
certificate makes `r M^n = 3 ε^n ℓ N^n D` with a nonnegative left side. So the fields of
`Matrix.ClosedTowerHypotheses` hold together for the two words `T₂T₁T₀` and `T₂T₁T₀⁻¹`, with the
matrices of the notes.

Built by `lake test`.
-/

open Matrix Matrix.DoublePlaneTower

namespace K3TwistsTest.ClosedTowerModel

lemma vecMul_pow_nonneg {M : Matrix (Fin 4) (Fin 4) ℤ} (hM : ∀ i j, 0 ≤ M i j) (n : ℕ) (j : Fin 4) :
    0 ≤ (testRow ᵥ* M ^ n) j := by
  induction n generalizing j with
  | zero =>
    simp only [pow_zero, vecMul_one]
    fin_cases j <;> decide
  | succ n ih =>
    rw [pow_succ, ← vecMul_vecMul]
    exact Finset.sum_nonneg (s := Finset.univ) fun i _ => mul_nonneg (ih i) (hM i j)

/-- The model of `T₂T₁T₀`: `c_n = r M^n`. -/
def modelOne : ClosedTowerHypotheses towerOne deckOne intertwinerOne ellZero testRow where
  count n := testRow ᵥ* towerOne ^ n
  count_zero := by simp
  tower_nonneg i j := by fin_cases i <;> fin_cases j <;> decide
  tower n j := by rw [pow_succ, ← vecMul_vecMul]; rfl
  deck n j := by
    rcases n with _ | n
    · fin_cases j <;> decide
    · have h := congrFun (vecMul_pow_eq_of_certificate certificate_one.1 certificate_one.2 n) j
      have h0 := vecMul_pow_nonneg (M := towerOne)
        (fun i j => by fin_cases i <;> fin_cases j <;> decide) (n + 1) j
      simp only [Pi.smul_apply, smul_eq_mul] at h
      rw [h] at h0 ⊢
      rw [← abs_of_nonneg h0, abs_mul, abs_mul, abs_pow]
      simp

/-- The model of `T₂T₁T₀⁻¹`. -/
def modelTwo : ClosedTowerHypotheses towerTwo deckTwo intertwinerTwo ellZero testRow where
  count n := testRow ᵥ* towerTwo ^ n
  count_zero := by simp
  tower_nonneg i j := by fin_cases i <;> fin_cases j <;> decide
  tower n j := by rw [pow_succ, ← vecMul_vecMul]; rfl
  deck n j := by
    rcases n with _ | n
    · fin_cases j <;> decide
    · have h := congrFun (vecMul_pow_eq_of_certificate certificate_two.1 certificate_two.2 n) j
      have h0 := vecMul_pow_nonneg (M := towerTwo)
        (fun i j => by fin_cases i <;> fin_cases j <;> decide) (n + 1) j
      simp only [Pi.smul_apply, smul_eq_mul] at h
      rw [h] at h0 ⊢
      rw [← abs_of_nonneg h0, abs_mul, abs_mul, abs_pow]
      simp

/-- In the model, `h(𝒪, W² 𝒪(2H)) = 69000` for `W = T₂T₁T₀`. -/
example : modelOne.count 2 2 = 69000 := by
  rw [(count_eq_one modelOne 1 2).1]
  exact closedValueOne_values.2.2.1

end K3TwistsTest.ClosedTowerModel
