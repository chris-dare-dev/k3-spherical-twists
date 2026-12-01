/-
Copyright (c) 2026 Chris Dare. All rights reserved.
Released under the MIT license.
-/
import Mathlib.Data.Matrix.Mul
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Closed towers: a tower bound against a signed bound through a rectangular intertwiner

Let `W` be an autoequivalence and `P_1, …, P_r` objects such that each `W(P_j)` has a tower
whose factors are shifts of the `P_i`, with `M_{ij}` factors `P_i`. For a test object `S`,
`h(S, -)` is subadditive on triangles and does not see shifts, so the counts
`c_n(j) = h(S, W^n P_j)` satisfy the **tower bound** `c_{n+1}(j) ≤ Σ_i M_{ij} c_n(i)`, hence
`c_n(j) ≤ (r M^n)_j` with `r = c_0`. On a double plane the covering involution gives the
**deck bound** from below: `c_n(j) ≥ 3 |ℓ(N^n v_j)|`, with `v_j` the vector of `P_j` and `N` the
two-by-two matrix of `W`. If a rectangular matrix `D` (with columns `v_j`) intertwines the two,
`D M = ε N D` with `ε = ±1`, and `r M = 3 ℓ D M`, then both bounds are **equalities** for `n ≥ 1`:

  `c_n(j) = (r M^n)_j = 3 |ℓ(N^n v_j)|`  (`ClosedTowerHypotheses.count_eq`).

## The two words

For `W = T₂T₁T₀` and `W = T₂T₁T₀⁻¹` on a double plane, with the objects `𝒪, 𝒪(H), 𝒪(2H)` and
`E = T₂(𝒪)` in this order, the towers are the four-by-four matrices `towerOne`, `towerTwo`, the
two-by-two matrices `deckOne = !![19, -72; 33, -125]`, `deckTwo = !![19, 42; 33, 73]`, and
`D` has columns `∓(1, 0), (1, 1), (1, 2), (7, 12)` (`intertwinerOne`, `intertwinerTwo`), `ℓ(r, c) = c`
and `r = (2, 3, 6, 36)`. The certificates are checked by `decide` (`certificate_one`,
`certificate_two`), and the closed values are `b_n = h(𝒪, W^n 𝒪(2H))`:
`6, 651, 69000, 7313349` and `6, 537, 49398, 4544079`, with `b_{n+2} = 106 b_{n+1} - b_n`,
respectively `b_{n+2} = 92 b_{n+1} - b_n` (`closedValue_one_succ_succ`,
`closedValue_two_succ_succ`).

## Status of the fields

`ClosedTowerHypotheses` holds the counts with the two bounds as fields. The tower bound for the
two words rests on eight towers computed by hand in the notes (read by an AI reader, no human
review); the deck bound rests on the action of the covering involution on `Ext` (an unreviewed
part, re-derived by two AI readers). Neither has a published proof, so both are fields. The
library has no derived category of a double plane, so there is no instance from real objects;
`K3TwistsTest/ClosedTowerModel.lean` is the consistency model.
-/

open Matrix

namespace Matrix

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **Closed tower hypotheses.** Counts `c_n(j) = h(S, W^n P_j)` with `c_0 = r`, the tower bound
for a nonnegative matrix `M`, and the deck bound `3 |(ℓ N^n D)_j| ≤ c_n(j)`. -/
structure ClosedTowerHypotheses (M : Matrix ι ι ℤ) (N : Matrix (Fin 2) (Fin 2) ℤ)
    (D : Matrix (Fin 2) ι ℤ) (ℓ : Fin 2 → ℤ) (r : ι → ℤ) where
  /-- `c_n(j) = h(S, W^n P_j)`. -/
  count : ℕ → ι → ℤ
  /-- `c_0 = r`. -/
  count_zero : count 0 = r
  /-- The tower matrix counts factors. -/
  tower_nonneg : ∀ i j, 0 ≤ M i j
  /-- **The tower bound**: `W(P_j)` is built from `M_{ij}` shifts of the `P_i`, and `h(S, -)` is
  subadditive on triangles. -/
  tower : ∀ n j, count (n + 1) j ≤ ∑ i, count n i * M i j
  /-- **The deck bound**: `h(S, W^n P_j) ≥ 3 |ℓ(N^n v_j)|`, `v_j` the `j`-th column of `D`. From
  the action of the covering involution on `Ext`: no published proof and no human review. -/
  deck : ∀ n j, 3 * |(ℓ ᵥ* (N ^ n * D)) j| ≤ count n j

namespace ClosedTowerHypotheses

variable {M : Matrix ι ι ℤ} {N : Matrix (Fin 2) (Fin 2) ℤ} {D : Matrix (Fin 2) ι ℤ}
  {ℓ : Fin 2 → ℤ} {r : ι → ℤ} (C : ClosedTowerHypotheses M N D ℓ r)

/-- The tower bound iterated: `c_n ≤ r M^n`. -/
theorem count_le (n : ℕ) (j : ι) : C.count n j ≤ (r ᵥ* M ^ n) j := by
  induction n generalizing j with
  | zero => simp [C.count_zero]
  | succ n ih =>
    refine (C.tower n j).trans ?_
    rw [pow_succ, ← vecMul_vecMul]
    exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (ih i) (C.tower_nonneg i j)

end ClosedTowerHypotheses

/-- The intertwining relation iterated: `D M^n = ε^n N^n D`. -/
theorem mul_pow_eq_of_intertwine {M : Matrix ι ι ℤ} {N : Matrix (Fin 2) (Fin 2) ℤ}
    {D : Matrix (Fin 2) ι ℤ} {ε : ℤ} (hDM : D * M = ε • (N * D)) (n : ℕ) :
    D * M ^ n = ε ^ n • (N ^ n * D) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, ← Matrix.mul_assoc, ih, Matrix.smul_mul, Matrix.mul_assoc, hDM,
      Matrix.mul_smul, smul_smul, ← Matrix.mul_assoc, ← pow_succ, ← pow_succ]

/-- The upper bound through the intertwiner: `r M^n = 3 ε^n ℓ N^n D` for `n ≥ 1`. -/
theorem vecMul_pow_eq_of_certificate {M : Matrix ι ι ℤ} {N : Matrix (Fin 2) (Fin 2) ℤ}
    {D : Matrix (Fin 2) ι ℤ} {ℓ : Fin 2 → ℤ} {r : ι → ℤ} {ε : ℤ}
    (hDM : D * M = ε • (N * D)) (hr : r ᵥ* M = (3 : ℤ) • ((ℓ ᵥ* D) ᵥ* M)) (n : ℕ) :
    r ᵥ* M ^ (n + 1) = (3 * ε ^ (n + 1)) • (ℓ ᵥ* (N ^ (n + 1) * D)) := by
  rw [pow_succ', ← vecMul_vecMul, hr, smul_vecMul, vecMul_vecMul, vecMul_vecMul, ← pow_succ',
    mul_pow_eq_of_intertwine hDM, vecMul_smul, smul_smul]

namespace ClosedTowerHypotheses

variable {M : Matrix ι ι ℤ} {N : Matrix (Fin 2) (Fin 2) ℤ} {D : Matrix (Fin 2) ι ℤ}
  {ℓ : Fin 2 → ℤ} {r : ι → ℤ} (C : ClosedTowerHypotheses M N D ℓ r)

/-- **Closed towers.** If `D M = ε N D` with `ε = ±1` and `r M = 3 ℓ D M`, then for `n ≥ 1` the
tower bound and the deck bound are both equalities:
`c_n(j) = (r M^n)_j = 3 |ℓ(N^n v_j)|`. -/
theorem count_eq {ε : ℤ} (hε : ε = 1 ∨ ε = -1) (hDM : D * M = ε • (N * D))
    (hr : r ᵥ* M = (3 : ℤ) • ((ℓ ᵥ* D) ᵥ* M)) (n : ℕ) (j : ι) :
    C.count (n + 1) j = (r ᵥ* M ^ (n + 1)) j ∧
      C.count (n + 1) j = 3 * |(ℓ ᵥ* (N ^ (n + 1) * D)) j| := by
  have hup := C.count_le (n + 1) j
  have hdown := C.deck (n + 1) j
  have heq := congrFun (vecMul_pow_eq_of_certificate hDM hr n) j
  simp only [Pi.smul_apply, smul_eq_mul] at heq
  have habs : 3 * ε ^ (n + 1) * (ℓ ᵥ* (N ^ (n + 1) * D)) j ≤
      3 * |(ℓ ᵥ* (N ^ (n + 1) * D)) j| := by
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ((le_abs_self _).trans (le_of_eq ?_)) (by norm_num)
    rw [abs_mul, abs_pow]
    rcases hε with rfl | rfl <;> simp
  constructor <;> linarith

end ClosedTowerHypotheses

/-! ### The two words of a double plane -/

namespace DoublePlaneTower

/-- The towers of `T₂T₁T₀` on `𝒪, 𝒪(H), 𝒪(2H), E = T₂(𝒪)`: column `j` counts the factors of
`W(P_j)`. -/
def towerOne : Matrix (Fin 4) (Fin 4) ℤ :=
  !![0, 0, 0, 0; 3, 8, 21, 123; 9, 24, 62, 363; 1, 3, 6, 35]

/-- The towers of `T₂T₁T₀⁻¹`. -/
def towerTwo : Matrix (Fin 4) (Fin 4) ℤ :=
  !![0, 0, 0, 0; 3, 10, 15, 93; 9, 30, 46, 285; 1, 3, 6, 37]

/-- The deck matrix of `T₂T₁T₀`. -/
def deckOne : Matrix (Fin 2) (Fin 2) ℤ := !![19, -72; 33, -125]

/-- The deck matrix of `T₂T₁T₀⁻¹`. -/
def deckTwo : Matrix (Fin 2) (Fin 2) ℤ := !![19, 42; 33, 73]

/-- The vectors `-(1, 0), (1, 1), (1, 2), (7, 12)` as columns. -/
def intertwinerOne : Matrix (Fin 2) (Fin 4) ℤ := !![-1, 1, 1, 7; 0, 1, 2, 12]

/-- The vectors `(1, 0), (1, 1), (1, 2), (7, 12)` as columns. -/
def intertwinerTwo : Matrix (Fin 2) (Fin 4) ℤ := !![1, 1, 1, 7; 0, 1, 2, 12]

/-- `ℓ₀(r, c) = c`. -/
def ellZero : Fin 2 → ℤ := ![0, 1]

/-- `h(𝒪, -)` on `𝒪, 𝒪(H), 𝒪(2H), E`. -/
def testRow : Fin 4 → ℤ := ![2, 3, 6, 36]

theorem certificate_one :
    intertwinerOne * towerOne = (-1 : ℤ) • (deckOne * intertwinerOne) ∧
      testRow ᵥ* towerOne = (3 : ℤ) • ((ellZero ᵥ* intertwinerOne) ᵥ* towerOne) := by
  constructor <;> decide

theorem certificate_two :
    intertwinerTwo * towerTwo = (1 : ℤ) • (deckTwo * intertwinerTwo) ∧
      testRow ᵥ* towerTwo = (3 : ℤ) • ((ellZero ᵥ* intertwinerTwo) ᵥ* towerTwo) := by
  constructor <;> decide

/-- The closed values `b_n = (r M^n)_{𝒪(2H)}` of `T₂T₁T₀`. -/
def closedValueOne (n : ℕ) : ℤ := (testRow ᵥ* towerOne ^ n) 2

/-- The closed values `b_n = (r M^n)_{𝒪(2H)}` of `T₂T₁T₀⁻¹`. -/
def closedValueTwo (n : ℕ) : ℤ := (testRow ᵥ* towerTwo ^ n) 2

theorem closedValueOne_values :
    closedValueOne 0 = 6 ∧ closedValueOne 1 = 651 ∧ closedValueOne 2 = 69000 ∧
      closedValueOne 3 = 7313349 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> decide

theorem closedValueTwo_values :
    closedValueTwo 0 = 6 ∧ closedValueTwo 1 = 537 ∧ closedValueTwo 2 = 49398 ∧
      closedValueTwo 3 = 4544079 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> decide

lemma deckOne_sq : deckOne ^ 2 = (-106 : ℤ) • deckOne - 1 := by decide

lemma deckTwo_sq : deckTwo ^ 2 = (92 : ℤ) • deckTwo - 1 := by decide

/-- The closed values through the deck matrix: `b_n = 3 ε^n ℓ₀(N^n v_{𝒪(2H)})`, for every `n`. -/
lemma closedValueOne_eq (n : ℕ) :
    closedValueOne n = 3 * (-1) ^ n * (ellZero ᵥ* (deckOne ^ n * intertwinerOne)) 2 := by
  rcases n with _ | n
  · decide
  · have := congrFun (vecMul_pow_eq_of_certificate certificate_one.1 certificate_one.2 n) 2
    simpa [closedValueOne] using this

lemma closedValueTwo_eq (n : ℕ) :
    closedValueTwo n = 3 * (ellZero ᵥ* (deckTwo ^ n * intertwinerTwo)) 2 := by
  rcases n with _ | n
  · decide
  · have := congrFun (vecMul_pow_eq_of_certificate certificate_two.1 certificate_two.2 n) 2
    simpa [closedValueTwo] using this

/-- **The recurrence of `T₂T₁T₀`**: `b_{n+2} = 106 b_{n+1} - b_n`, from Cayley–Hamilton for the
deck matrix (trace `-106`, determinant `1`). -/
theorem closedValueOne_succ_succ (n : ℕ) :
    closedValueOne (n + 2) = 106 * closedValueOne (n + 1) - closedValueOne n := by
  simp only [closedValueOne_eq]
  have h : deckOne ^ (n + 2) = (-106 : ℤ) • deckOne ^ (n + 1) - deckOne ^ n := by
    rw [pow_add, deckOne_sq, Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_one, ← pow_succ]
  rw [h, Matrix.sub_mul, Matrix.smul_mul, vecMul_sub, vecMul_smul]
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, pow_succ]
  ring

/-- **The recurrence of `T₂T₁T₀⁻¹`**: `b_{n+2} = 92 b_{n+1} - b_n`. -/
theorem closedValueTwo_succ_succ (n : ℕ) :
    closedValueTwo (n + 2) = 92 * closedValueTwo (n + 1) - closedValueTwo n := by
  simp only [closedValueTwo_eq]
  have h : deckTwo ^ (n + 2) = (92 : ℤ) • deckTwo ^ (n + 1) - deckTwo ^ n := by
    rw [pow_add, deckTwo_sq, Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_one, ← pow_succ]
  rw [h, Matrix.sub_mul, Matrix.smul_mul, vecMul_sub, vecMul_smul]
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  ring

/-- **The closed tower of `T₂T₁T₀`.** Under the tower and deck bounds,
`h(𝒪, W^n P_j) = (r M^n)_j = 3 |ℓ₀(N^n v_j)|` for `n ≥ 1`; in particular
`b_n = h(𝒪, W^n 𝒪(2H)) = closedValueOne n`. -/
theorem count_eq_one (C : ClosedTowerHypotheses towerOne deckOne intertwinerOne ellZero testRow)
    (n : ℕ) (j : Fin 4) :
    C.count (n + 1) j = (testRow ᵥ* towerOne ^ (n + 1)) j ∧
      C.count (n + 1) j = 3 * |(ellZero ᵥ* (deckOne ^ (n + 1) * intertwinerOne)) j| :=
  C.count_eq (Or.inr rfl) certificate_one.1 certificate_one.2 n j

/-- **The closed tower of `T₂T₁T₀⁻¹`.** -/
theorem count_eq_two (C : ClosedTowerHypotheses towerTwo deckTwo intertwinerTwo ellZero testRow)
    (n : ℕ) (j : Fin 4) :
    C.count (n + 1) j = (testRow ᵥ* towerTwo ^ (n + 1)) j ∧
      C.count (n + 1) j = 3 * |(ellZero ᵥ* (deckTwo ^ (n + 1) * intertwinerTwo)) j| :=
  C.count_eq (Or.inl rfl) certificate_two.1 (by simpa using certificate_two.2) n j

end DoublePlaneTower

end Matrix
