/-
Copyright (c) 2026 Chris Dare. All rights reserved.
Released under the MIT license.
-/
import Mathlib.Data.Nat.Prime.Int
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Order.Monotone.Basic

/-!
# Lattice tests for the filling scope and the off-disc example

Checks on the Néron–Severi lattices used as examples at the large-volume cusp.

* **`⟨2⟩ ⊕ ⟨-6⟩` has no vector of square `-2` and none of square `0`** other than `0`: with
  `D = aC + bD₀`, `D² = 2(a² - 3b²)`, and `a² - 3b² = -1` has no solution modulo `3`, while
  `a² = 3b²` only for `a = b = 0`. So the lattice has no `(-2)`-curve classes and no isotropic
  classes.
* **The Pell family** `(1, 1), (5, 3), (19, 11), …`, `(a, b) ↦ (2a + 3b, a + 2b)`, has
  `a² - 3b² = -2`, so `D² = -4` and the Riemann–Roch number `χ(𝒪(D)) = D²/2 + 2` is `0`; it is
  infinite, `a` being strictly increasing.
* **In `U(2)` every square is divisible by `4`**: `(x, y)² = 4xy`.

Built by `lake test`.
-/

namespace K3TwistsTest.CuspLatticeTests

/-- `a² - 3b² ≠ -1`: squares modulo `3` are `0` and `1`. -/
theorem sq_sub_three_mul_sq_ne_neg_one (a b : ℤ) : a ^ 2 - 3 * b ^ 2 ≠ -1 := by
  intro h
  have h' := congrArg (Int.cast : ℤ → ZMod 3) h
  push_cast at h'
  rw [show (3 : ZMod 3) = 0 from rfl, zero_mul, sub_zero] at h'
  revert h'
  generalize (a : ZMod 3) = x
  revert x
  decide

/-- `a² = 3b²` only for `a = b = 0`, by descent. -/
theorem eq_zero_of_sq_eq_three_mul_sq : ∀ (n : ℕ) (a b : ℤ), a.natAbs ≤ n →
    a ^ 2 = 3 * b ^ 2 → a = 0 ∧ b = 0 := by
  intro n
  induction n with
  | zero =>
    intro a b ha h
    have ha0 : a = 0 := Int.natAbs_eq_zero.1 (Nat.le_zero.1 ha)
    subst ha0
    exact ⟨rfl, by nlinarith [sq_nonneg b]⟩
  | succ n ih =>
    intro a b ha h
    obtain ⟨k, rfl⟩ : (3 : ℤ) ∣ a :=
      Int.prime_three.dvd_of_dvd_pow (n := 2) ⟨b ^ 2, h⟩
    have hb : b ^ 2 = 3 * k ^ 2 := by linarith
    obtain ⟨m, rfl⟩ : (3 : ℤ) ∣ b :=
      Int.prime_three.dvd_of_dvd_pow (n := 2) ⟨k ^ 2, hb⟩
    have hk : k ^ 2 = 3 * m ^ 2 := by linarith
    by_cases hk0 : k = 0
    · subst hk0
      have : m = 0 := by nlinarith [sq_nonneg m]
      simp [this]
    · have hlt : k.natAbs ≤ n := by
        have h1 : (3 * k).natAbs = 3 * k.natAbs := by rw [Int.natAbs_mul]; rfl
        have h2 : 0 < k.natAbs := Int.natAbs_pos.2 hk0
        omega
      obtain ⟨rfl, rfl⟩ := ih k m hlt hk
      simp

/-- The square `D² = 2(a² - 3b²)` on `⟨2⟩ ⊕ ⟨-6⟩` is never `-2`, and is `0` only at `0`. -/
theorem sq_ne_neg_two_and_isotropic (a b : ℤ) :
    2 * (a ^ 2 - 3 * b ^ 2) ≠ -2 ∧ (2 * (a ^ 2 - 3 * b ^ 2) = 0 → a = 0 ∧ b = 0) :=
  ⟨fun h ↦ sq_sub_three_mul_sq_ne_neg_one a b (by linarith),
    fun h ↦ eq_zero_of_sq_eq_three_mul_sq _ a b le_rfl (by linarith)⟩

/-- The Pell family `(1, 1), (5, 3), (19, 11), …`. -/
def pell : ℕ → ℤ × ℤ
  | 0 => (1, 1)
  | n + 1 => (2 * (pell n).1 + 3 * (pell n).2, (pell n).1 + 2 * (pell n).2)

example : pell 1 = (5, 3) ∧ pell 2 = (19, 11) := by decide

/-- `a² - 3b² = -2` along the family. -/
theorem pell_norm (n : ℕ) : (pell n).1 ^ 2 - 3 * (pell n).2 ^ 2 = -2 := by
  induction n with
  | zero => decide
  | succ n ih => simp only [pell]; linear_combination ih

/-- `D² = -4` and `χ(𝒪(D)) = D²/2 + 2 = 0` along the family. -/
theorem pell_sq_and_chi (n : ℕ) :
    2 * ((pell n).1 ^ 2 - 3 * (pell n).2 ^ 2) = -4 ∧
      2 * ((pell n).1 ^ 2 - 3 * (pell n).2 ^ 2) / 2 + 2 = 0 := by
  rw [pell_norm]
  decide

lemma pell_pos (n : ℕ) : 0 < (pell n).1 ∧ 0 < (pell n).2 := by
  induction n with
  | zero => decide
  | succ n ih => simp only [pell]; constructor <;> linarith [ih.1, ih.2]

/-- The family is infinite: its first coordinate is strictly increasing. -/
theorem pell_strictMono : StrictMono fun n ↦ (pell n).1 :=
  strictMono_nat_of_lt_succ fun n ↦ by
    simp only [pell]
    linarith [(pell_pos n).1, (pell_pos n).2]

theorem pell_injective : Function.Injective pell := fun _ _ h ↦
  pell_strictMono.injective (congrArg Prod.fst h)

/-- In `U(2)`, with `(x, y)² = 2 · 2xy`, every square is divisible by `4`. -/
theorem four_dvd_sq_U2 (x y : ℤ) : (4 : ℤ) ∣ 2 * (2 * x * y) := ⟨x * y, by ring⟩

end K3TwistsTest.CuspLatticeTests
