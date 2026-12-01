/-
Copyright (c) 2026 Chris Dare. All rights reserved.
Released under the MIT license.
-/
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Order.Interval.Set.Infinite
import Mathlib.Data.Int.Interval
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.Linarith

/-!
# The two-row telescoping lemma

Let `d : ℕ → ℤ → ℝ` be a sequence of rows, each of finite support, and let `ℓ`, `h` be integers
such that passing from row `n` to row `n + 1`

* shifts the low part by two: `d_{n+1, j} = d_{n, j+2}` for `j < ℓ`, and
* keeps the high part: `d_{n+1, j} = d_{n, j}` for `j > h - 2n`.

Once `h - 2n < r ≤ ℓ`, the totals grow by the two entries at `r` and `r + 1`:

  `Σ_j d_{n+1, j} - Σ_j d_{n, j} = d_{n, r} + d_{n, r+1}`        (`TwoRow.finsum_succ`),

and for `r ≤ ℓ - 2` these two entries do not depend on `n` (`TwoRow.apply_succ_of_lt`). So the
total is eventually affine in `n`, with slope `κ = d_r + d_{r+1}` (`TwoRow.finsum_add`). For
nonnegative rows, `κ = 0` forces every entry below `r + 2` in the overlap to vanish
(`TwoRow.apply_eq_zero_of_slope_eq_zero`). The usual choice is `r = ℓ - 5`.

This is the combinatorial core of the slopes of the winding counts of dg modules over a vanishing
module: rows are the dimensions of the graded pieces, and `κ` is the slope.
-/

open Set

namespace TwoRow

/-- `Σ_{[a, c)} = Σ_{[a, b)} + Σ_{[b, c)}` on `ℤ`. -/
lemma sum_Ico_split (f : ℤ → ℝ) {a b c : ℤ} (hab : a ≤ b) (hbc : b ≤ c) :
    ∑ j ∈ Finset.Ico a c, f j = ∑ j ∈ Finset.Ico a b, f j + ∑ j ∈ Finset.Ico b c, f j := by
  rw [← Finset.Ico_union_Ico_eq_Ico hab hbc,
    Finset.sum_union (Finset.Ico_disjoint_Ico_consecutive a b c)]

/-- **One row to the next.** If `g j = f (j + 2)` for `j < r` and `g j = f j` for `j ≥ r`, and `f`
has finite support, then `Σ g = Σ f + f r + f (r + 1)`. -/
theorem finsum_eq_of_shift {f g : ℤ → ℝ} (hf : (Function.support f).Finite) (r : ℤ)
    (hlow : ∀ j < r, g j = f (j + 2)) (hhigh : ∀ j, r ≤ j → g j = f j) :
    ∑ᶠ j, g j = ∑ᶠ j, f j + f r + f (r + 1) := by
  obtain ⟨M, hM⟩ := hf.bddBelow
  obtain ⟨N, hN⟩ := hf.bddAbove
  set A := min (M - 2) r
  set B := max (N + 1) (r + 2)
  have hA : A ≤ r := min_le_right _ _
  have hB : r + 2 ≤ B := le_max_right _ _
  have hfA : ∀ j, f j ≠ 0 → A + 2 ≤ j ∧ j < B := fun j hj ↦
    ⟨by have := hM hj; have := min_le_left (M - 2) r; omega,
      by have := hN hj; have := le_max_left (N + 1) (r + 2); omega⟩
  have hsf : Function.support f ⊆ ↑(Finset.Ico A B) := fun j hj ↦ by
    have := hfA j hj
    simp only [Finset.coe_Ico, mem_Ico]
    omega
  have hsg : Function.support g ⊆ ↑(Finset.Ico A B) := fun j hj ↦ by
    simp only [Finset.coe_Ico, mem_Ico]
    rcases lt_or_ge j r with h | h
    · rw [Function.mem_support, hlow j h] at hj
      have := hfA _ hj
      omega
    · rw [Function.mem_support, hhigh j h] at hj
      have := hfA _ hj
      omega
  rw [finsum_eq_sum_of_support_subset g hsg, finsum_eq_sum_of_support_subset f hsf,
    sum_Ico_split g hA (by omega : r ≤ B)]
  rw [Finset.sum_congr rfl (fun j hj ↦ hlow j (Finset.mem_Ico.1 hj).2),
    Finset.sum_congr rfl (fun j hj ↦ hhigh j (Finset.mem_Ico.1 hj).1), Finset.sum_Ico_add']
  have hzero : ∑ j ∈ Finset.Ico A (A + 2), f j = 0 :=
    Finset.sum_eq_zero fun j hj ↦ by
      by_contra h
      have := hfA j h
      have := Finset.mem_Ico.1 hj
      omega
  have hpair : ∑ j ∈ Finset.Ico r (r + 2), f j = f r + f (r + 1) := by
    rw [show Finset.Ico r (r + 2) = {r, r + 1} by ext j; simp; omega,
      Finset.sum_pair (by omega)]
  have h1 := sum_Ico_split f (by omega : A ≤ A + 2) (by omega : A + 2 ≤ r + 2)
  have h2 := sum_Ico_split f hA (by omega : r ≤ r + 2)
  have h3 := sum_Ico_split f hA (by omega : r ≤ B)
  linarith

variable {d : ℕ → ℤ → ℝ} {ℓ h : ℤ}

/-- **The two-row telescoping lemma.** If `d_{n+1, j} = d_{n, j+2}` for `j < ℓ` and
`d_{n+1, j} = d_{n, j}` for `j > h - 2n`, then for `h - 2n < r ≤ ℓ`,
`Σ_j d_{n+1, j} = Σ_j d_{n, j} + d_{n, r} + d_{n, r+1}`. -/
theorem finsum_succ (hfin : ∀ n, (Function.support (d n)).Finite)
    (hlow : ∀ n, ∀ j < ℓ, d (n + 1) j = d n (j + 2))
    (hhigh : ∀ n : ℕ, ∀ j, h - 2 * n < j → d (n + 1) j = d n j) {n : ℕ} {r : ℤ}
    (hr : h - 2 * n < r) (hrℓ : r ≤ ℓ) :
    ∑ᶠ j, d (n + 1) j = ∑ᶠ j, d n j + d n r + d n (r + 1) :=
  finsum_eq_of_shift (hfin n) r (fun j hj ↦ hlow n j (by omega))
    (fun j hj ↦ hhigh n j (by omega))

/-- The entries at `r` and `r + 1` do not change once `h - 2n < r`. -/
theorem apply_succ_of_lt (hhigh : ∀ n : ℕ, ∀ j, h - 2 * n < j → d (n + 1) j = d n j)
    {n : ℕ} {r : ℤ} (hr : h - 2 * n < r) :
    d (n + 1) r = d n r ∧ d (n + 1) (r + 1) = d n (r + 1) :=
  ⟨hhigh n r hr, hhigh n (r + 1) (by omega)⟩

/-- Once `h - 2n₀ < r`, the entries at `r` and `r + 1` of every row `n ≥ n₀` are those of `n₀`. -/
theorem apply_of_le (hhigh : ∀ n : ℕ, ∀ j, h - 2 * n < j → d (n + 1) j = d n j)
    {n₀ : ℕ} {r : ℤ} (hr : h - 2 * n₀ < r) (k : ℕ) :
    d (n₀ + k) r = d n₀ r ∧ d (n₀ + k) (r + 1) = d n₀ (r + 1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    obtain ⟨h1, h2⟩ := apply_succ_of_lt hhigh (n := n₀ + k) (r := r) (by push_cast; omega)
    rw [← add_assoc, h1, h2]
    exact ih

/-- **The total is eventually affine** in `n`, with slope `κ = d_{n₀, r} + d_{n₀, r+1}`: for
`h - 2n₀ < r ≤ ℓ`, `Σ_j d_{n₀+k, j} = Σ_j d_{n₀, j} + k κ`. -/
theorem finsum_add (hfin : ∀ n, (Function.support (d n)).Finite)
    (hlow : ∀ n, ∀ j < ℓ, d (n + 1) j = d n (j + 2))
    (hhigh : ∀ n : ℕ, ∀ j, h - 2 * n < j → d (n + 1) j = d n j) {n₀ : ℕ} {r : ℤ}
    (hr : h - 2 * n₀ < r) (hrℓ : r ≤ ℓ) (k : ℕ) :
    ∑ᶠ j, d (n₀ + k) j = ∑ᶠ j, d n₀ j + k * (d n₀ r + d n₀ (r + 1)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [← add_assoc, finsum_succ hfin hlow hhigh (by push_cast; omega) hrℓ, ih,
      (apply_of_le hhigh hr k).1, (apply_of_le hhigh hr k).2]
    push_cast
    ring

/-- In the overlap `h - 2n < j < ℓ` an entry equals the one two places up. -/
theorem apply_add_two (hlow : ∀ n, ∀ j < ℓ, d (n + 1) j = d n (j + 2))
    (hhigh : ∀ n : ℕ, ∀ j, h - 2 * n < j → d (n + 1) j = d n j) {n : ℕ} {j : ℤ}
    (hj : h - 2 * n < j) (hjℓ : j < ℓ) : d n j = d n (j + 2) := by
  rw [← hlow n j hjℓ, hhigh n j hj]

/-- **Slope zero.** For nonnegative rows with `h - 2n₀ < r ≤ ℓ - 2` and
`d_{n₀, r} + d_{n₀, r+1} = 0`, every entry `d_{n, j}` with `n ≥ n₀` and `h - 2n < j ≤ r + 1`
vanishes. -/
theorem apply_eq_zero_of_slope_eq_zero (hnn : ∀ n j, 0 ≤ d n j)
    (hlow : ∀ n, ∀ j < ℓ, d (n + 1) j = d n (j + 2))
    (hhigh : ∀ n : ℕ, ∀ j, h - 2 * n < j → d (n + 1) j = d n j) {n₀ : ℕ} {r : ℤ}
    (hr : h - 2 * n₀ < r) (hrℓ : r + 2 ≤ ℓ) (hκ : d n₀ r + d n₀ (r + 1) = 0) (k : ℕ) {j : ℤ}
    (hj : h - 2 * (n₀ + k : ℕ) < j) (hjr : j ≤ r + 1) : d (n₀ + k) j = 0 := by
  have h0 : d n₀ r = 0 ∧ d n₀ (r + 1) = 0 := by
    have := hnn n₀ r
    have := hnn n₀ (r + 1)
    constructor <;> linarith
  obtain ⟨e1, e2⟩ := apply_of_le hhigh hr k
  -- descend from `r` and `r + 1` in steps of two
  suffices H : ∀ m : ℕ, ∀ j, h - 2 * (n₀ + k : ℕ) < j → r - 2 * m ≤ j → j ≤ r + 1 →
      d (n₀ + k) j = 0 by
    exact H (Int.toNat (r - j)) j hj (by omega) hjr
  intro m
  induction m with
  | zero =>
    intro j _ hj1 hj2
    rcases (show j = r ∨ j = r + 1 by omega) with rfl | rfl
    · rw [e1, h0.1]
    · rw [e2, h0.2]
  | succ m ih =>
    intro j hj hj1 hj2
    by_cases hjm : r - 2 * m ≤ j
    · exact ih j hj hjm hj2
    · rw [apply_add_two hlow hhigh hj (by omega)]
      exact ih (j + 2) (by omega) (by omega) (by omega)

end TwoRow
