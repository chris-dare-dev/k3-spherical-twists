/-
Copyright (c) 2026 Chris Dare. All rights reserved.
Released under the MIT license.
-/
import Mathlib.LinearAlgebra.Matrix.Cartan.Basic

/-!
# The weights `λ - w₀λ` of the exceptional types

Let `C` be the Cartan matrix of a simply laced Dynkin diagram, `w₀` the longest element of its
Weyl group and `ι` the opposition involution, `w₀ α_i = -α_{ι i}`. For a dominant weight `λ` with
`⟨λ, α_i^∨⟩ = f_i`, the coordinates of `λ - w₀λ` in the simple roots are `(1 + ι) C⁻¹ f`. This
file certifies, for `E₆`, `E₇` and `E₈`, that the matrix `P = (1 + ι) C⁻¹` has nonnegative
integer entries, by exhibiting `P` with `C P = 1 + J`, `J` the permutation matrix of `ι`
(`E_six_mul_oppositionMatrix`, `E_seven_mul_oppositionMatrix`, `E_eight_mul_oppositionMatrix`).
Since `C` is invertible over `ℚ`, `P` is the only such matrix, so `(1 + ι) C⁻¹ f` is a vector of
nonnegative integers for every `f ∈ ℕ^I` (`oppositionMatrix_mulVec_nonneg`).

For `E₇` and `E₈` the involution is trivial and `P = 2 C⁻¹`; for `E₆` (Bourbaki's labels, as in
Mathlib's `E 6`) it exchanges `α₁ ↔ α₆` and `α₃ ↔ α₅`. For `D₄` with `f` the indicator of a
leaf the vector is `(2, 2, 1, 1)`, leaf first and centre second (`D_four_mulVec_leaf`).

The longest element itself and the identification of `(1 + ι) C⁻¹ f` with `λ - w₀λ` are the
standard theory of root systems and are not formalized here. The types `A_n` and `D_n` for
general `n` are in `Cartan/OppositionAD.lean`.
-/

namespace CartanMatrix

open Matrix

/-- `(1 + ι) C⁻¹` for `E₆`. -/
def oppositionMatrixE₆ : Matrix (Fin 6) (Fin 6) ℤ :=
  !![2, 2, 3, 4, 3, 2;
     2, 4, 4, 6, 4, 2;
     3, 4, 6, 8, 6, 3;
     4, 6, 8, 12, 8, 4;
     3, 4, 6, 8, 6, 3;
     2, 2, 3, 4, 3, 2]

/-- The permutation matrix of the opposition involution of `E₆`: `1 ↔ 6`, `3 ↔ 5`. -/
def oppositionE₆ : Matrix (Fin 6) (Fin 6) ℤ :=
  !![0, 0, 0, 0, 0, 1;
     0, 1, 0, 0, 0, 0;
     0, 0, 0, 0, 1, 0;
     0, 0, 0, 1, 0, 0;
     0, 0, 1, 0, 0, 0;
     1, 0, 0, 0, 0, 0]

/-- `2 C⁻¹` for `E₇`. -/
def oppositionMatrixE₇ : Matrix (Fin 7) (Fin 7) ℤ :=
  !![4, 4, 6, 8, 6, 4, 2;
     4, 7, 8, 12, 9, 6, 3;
     6, 8, 12, 16, 12, 8, 4;
     8, 12, 16, 24, 18, 12, 6;
     6, 9, 12, 18, 15, 10, 5;
     4, 6, 8, 12, 10, 8, 4;
     2, 3, 4, 6, 5, 4, 3]

/-- `2 C⁻¹` for `E₈`. -/
def oppositionMatrixE₈ : Matrix (Fin 8) (Fin 8) ℤ :=
  !![8, 10, 14, 20, 16, 12, 8, 4;
     10, 16, 20, 30, 24, 18, 12, 6;
     14, 20, 28, 40, 32, 24, 16, 8;
     20, 30, 40, 60, 48, 36, 24, 12;
     16, 24, 32, 48, 40, 30, 20, 10;
     12, 18, 24, 36, 30, 24, 16, 8;
     8, 12, 16, 24, 20, 16, 12, 6;
     4, 6, 8, 12, 10, 8, 6, 4]

/-- `C P = 1 + J` for `E₆`. -/
theorem E_six_mul_oppositionMatrix : E 6 * oppositionMatrixE₆ = 1 + oppositionE₆ := by
  rw [E_six_eq]; decide

/-- `C P = 2` for `E₇`. -/
theorem E_seven_mul_oppositionMatrix : E 7 * oppositionMatrixE₇ = 2 := by
  rw [E_seven_eq]; decide

/-- `C P = 2` for `E₈`. -/
theorem E_eight_mul_oppositionMatrix : E 8 * oppositionMatrixE₈ = 2 := by
  rw [E_eight_eq]; decide

theorem oppositionMatrixE₆_nonneg (i j : Fin 6) : 0 ≤ oppositionMatrixE₆ i j := by
  fin_cases i <;> fin_cases j <;> simp [oppositionMatrixE₆]

theorem oppositionMatrixE₇_nonneg (i j : Fin 7) : 0 ≤ oppositionMatrixE₇ i j := by
  fin_cases i <;> fin_cases j <;> simp [oppositionMatrixE₇]

theorem oppositionMatrixE₈_nonneg (i j : Fin 8) : 0 ≤ oppositionMatrixE₈ i j := by
  fin_cases i <;> fin_cases j <;> simp [oppositionMatrixE₈]

/-- **Nonnegative integer coordinates.** A matrix with nonnegative entries sends nonnegative
vectors to nonnegative vectors; applied to the matrices `(1 + ι) C⁻¹` above. -/
theorem oppositionMatrix_mulVec_nonneg {n : ℕ} {P : Matrix (Fin n) (Fin n) ℤ}
    (hP : ∀ i j, 0 ≤ P i j) {f : Fin n → ℤ} (hf : ∀ i, 0 ≤ f i) (i : Fin n) :
    0 ≤ (P *ᵥ f) i :=
  show 0 ≤ ∑ j, P i j * f j from Finset.sum_nonneg fun j _ => mul_nonneg (hP i j) (hf j)

/-- **`D₄` and a leaf.** `C (2, 2, 1, 1) = 2 e_leaf`, so for the indicator of a leaf
`(1 + ι) C⁻¹ f = 2 C⁻¹ f = (2, 2, 1, 1)`, the opposition involution of `D₄` being trivial. -/
theorem D_four_mulVec_leaf : D 4 *ᵥ ![2, 2, 1, 1] = ![2, 0, 0, 0] := by
  rw [D_four]; decide

end CartanMatrix
