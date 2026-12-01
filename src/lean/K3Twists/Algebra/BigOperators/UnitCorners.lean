/-
Copyright (c) 2026 Chris Dare. All rights reserved.
Released under the MIT license.
-/
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Multiset
import Mathlib.Data.Multiset.Filter
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Convex sequences with unit corners

Let `a : ℤ → ℤ` be a sequence whose increments are `a (m + 1) - a m = g - 2 e m` for a
non-increasing `e : ℤ → ℕ` that is `g` far to the left and `0` far to the right. Then `a` is
convex, and it is the sum of `g` unit corners:

  `a m = c + ∑_{j ∈ J} |m - j|`,  `#J = g`,  `e m = #{j ∈ J : m < j}`.

This is the shape of the count `h(E, T_S^m F)` of a pair of objects against the powers of a
spherical twist (the tower of a twist); the corners `j ∈ J` are the *twisting numbers*. The
statements here are about integer sequences only.

## Main results

* `Multiset.sum_abs_sub_succ`: the increment of `m ↦ ∑_{j ∈ J} |m - j|` is
  `#J - 2 #{j ∈ J : m < j}`;
* `UnitCorners.exists_multiset_of_antitone`: a non-increasing `e : ℤ → ℕ`, constant to the left
  of `m₀` and zero from `m₀ + n` on, counts the points of a multiset to its right;
* `UnitCorners.exists_eq_add_sum_abs`: **the formula** `a m = c + ∑_{j ∈ J} |m - j|`;
* `UnitCorners.convex`: `a (m - 1) + a (m + 1) ≥ 2 a m`;
* `UnitCorners.const_nonneg`: `c ≥ 0` as soon as `∑_{q = m₁}^{m₁ + n - 1} e q ≤ a m₁` for an
  interval `[m₁, m₁ + n]` that contains `J`.
-/

namespace Multiset

/-- The increment of a sum of unit corners: `∑ |m + 1 - j| = ∑ |m - j| + #J - 2 #{j : m < j}`. -/
theorem sum_abs_sub_succ (J : Multiset ℤ) (m : ℤ) :
    (J.map fun j => |m + 1 - j|).sum =
      (J.map fun j => |m - j|).sum + J.card - 2 * (J.filter (m < ·)).card := by
  induction J using Multiset.induction_on with
  | empty => simp
  | cons j J ih =>
    simp only [map_cons, sum_cons, card_cons, Nat.cast_add, Nat.cast_one]
    rw [ih]
    by_cases hj : m < j
    · rw [filter_cons_of_pos _ hj, card_cons]
      rw [abs_of_nonpos (by omega : m + 1 - j ≤ 0), abs_of_neg (by omega : m - j < 0)]
      push_cast
      ring
    · rw [filter_cons_of_neg _ hj]
      rw [abs_of_nonneg (by omega : 0 ≤ m + 1 - j), abs_of_nonneg (by omega : 0 ≤ m - j)]
      ring

end Multiset

namespace UnitCorners

lemma card_filter_replicate (n : ℕ) (j m : ℤ) :
    ((Multiset.replicate n j).filter (m < ·)).card = if m < j then n else 0 := by
  by_cases h : m < j
  · rw [Multiset.filter_eq_self.2 fun x hx => by rwa [Multiset.eq_of_mem_replicate hx]]
    simp [h]
  · rw [Multiset.filter_eq_nil.2 fun x hx => by rwa [Multiset.eq_of_mem_replicate hx]]
    simp [h]

/-- A non-increasing `e : ℤ → ℕ`, constant up to `m₀` and zero from `m₀ + n` on, is the count
`e m = #{j ∈ J : m < j}` of a multiset `J ⊂ (m₀, m₀ + n]` with `e m₀` points. -/
theorem exists_multiset_of_antitone (m₀ : ℤ) (n : ℕ) :
    ∀ e : ℤ → ℕ, Antitone e → (∀ m ≤ m₀, e m = e m₀) → (∀ m, m₀ + n ≤ m → e m = 0) →
      ∃ J : Multiset ℤ, J.card = e m₀ ∧ (∀ j ∈ J, m₀ < j ∧ j ≤ m₀ + n) ∧
        ∀ m, (J.filter (m < ·)).card = e m := by
  induction n with
  | zero =>
    intro e _ hlo hhi
    have h0 : e m₀ = 0 := hhi m₀ (by simp)
    refine ⟨0, by simp [h0], by simp, fun m => ?_⟩
    rcases le_total m m₀ with hm | hm
    · simp [hlo m hm, h0]
    · simp [hhi m (by simpa using hm)]
  | succ n ih =>
    intro e he hlo hhi
    set t : ℤ := m₀ + n with ht
    let e' : ℤ → ℕ := fun m => if m < t then e m - e t else 0
    have he' : Antitone e' := by
      intro m m' hmm'
      simp only [e']
      split_ifs with h1 h2 h2
      · have := he hmm'
        omega
      · omega
      · omega
      · omega
    have hlo' : ∀ m ≤ m₀, e' m = e' m₀ := by
      intro m hm
      have h1 := hlo m hm
      simp only [e']
      by_cases hmt : m < t <;> by_cases hm0 : m₀ < t
      · simp [hmt, hm0, h1]
      · have := hlo t (by omega)
        simp only [hmt, hm0, ite_true, ite_false]
        omega
      · omega
      · simp [hmt, hm0]
    have hhi' : ∀ m, m₀ + n ≤ m → e' m = 0 := by
      intro m hm
      simp only [e']
      simp [show ¬ m < t by omega]
    obtain ⟨J', hcard, hmem, hfilt⟩ := ih e' he' hlo' hhi'
    refine ⟨J' + Multiset.replicate (e t) (t + 1), ?_, ?_, ?_⟩
    · rw [Multiset.card_add, Multiset.card_replicate, hcard]
      simp only [e']
      split_ifs with h1
      · have := he (show m₀ ≤ t by omega)
        omega
      · have h3 : t = m₀ := by omega
        rw [h3]
        simp
    · intro j hj
      rcases Multiset.mem_add.1 hj with hj | hj
      · have := hmem j hj
        push_cast
        omega
      · rw [Multiset.eq_of_mem_replicate hj]
        push_cast
        omega
    · intro m
      rw [Multiset.filter_add, Multiset.card_add, hfilt m, card_filter_replicate]
      simp only [e']
      by_cases h1 : m < t
      · simp only [h1, ite_true, show m < t + 1 by omega]
        have := he h1.le
        omega
      · by_cases h2 : m < t + 1
        · have : m = t := by omega
          subst this
          simp
        · simp only [h1, h2, ite_false, zero_add]
          exact (hhi m (by push_cast; omega)).symm

/-- A sequence whose increments are `g - 2 e m`, for `e` non-increasing, `g` far to the left and
`0` far to the right, is a constant plus `g` unit corners. -/
theorem exists_eq_add_sum_abs (a : ℤ → ℤ) (g : ℕ) (e : ℤ → ℕ) (he : Antitone e)
    (hlo : ∃ m₀, ∀ m ≤ m₀, e m = g) (hhi : ∃ m₁, ∀ m, m₁ ≤ m → e m = 0)
    (hstep : ∀ m, a (m + 1) - a m = g - 2 * e m) :
    ∃ J : Multiset ℤ, J.card = g ∧ (∀ m, (J.filter (m < ·)).card = e m) ∧
      ∃ c : ℤ, ∀ m, a m = c + (J.map fun j => |m - j|).sum := by
  obtain ⟨m₀, hm₀⟩ := hlo
  obtain ⟨m₁, hm₁⟩ := hhi
  obtain ⟨J, hcard, -, hfilt⟩ := exists_multiset_of_antitone m₀ (m₁ - m₀).toNat e he
    (fun m hm => by rw [hm₀ m hm, hm₀ m₀ le_rfl])
    (fun m hm => hm₁ m (by omega))
  rw [hm₀ m₀ le_rfl] at hcard
  refine ⟨J, hcard, hfilt, a 0 - (J.map fun j => |0 - j|).sum, ?_⟩
  let d : ℤ → ℤ := fun m => a m - (J.map fun j => |m - j|).sum
  have hd : ∀ m, d (m + 1) = d m := by
    intro m
    simp only [d]
    rw [Multiset.sum_abs_sub_succ, hcard, hfilt m]
    linarith [hstep m]
  have hconst : ∀ m, d m = d 0 := by
    intro m
    induction m using Int.induction_on with
    | zero => rfl
    | succ k ih => rw [hd, ih]
    | pred k ih => rw [← ih, ← hd (-(k : ℤ) - 1)]; ring_nf
  intro m
  have := hconst m
  simp only [d] at this
  linarith

/-- **Convexity.** If the increments are `g - 2 e m` with `e` non-increasing, then
`a (m - 1) + a (m + 1) ≥ 2 a m`. -/
theorem convex (a : ℤ → ℤ) (g : ℕ) (e : ℤ → ℕ) (he : Antitone e)
    (hstep : ∀ m, a (m + 1) - a m = g - 2 * e m) (m : ℤ) :
    2 * a m ≤ a (m - 1) + a (m + 1) := by
  have h1 := hstep m
  have h2 := hstep (m - 1)
  rw [sub_add_cancel] at h2
  have h3 : e m ≤ e (m - 1) := he (by omega)
  have h3' : (e m : ℤ) ≤ e (m - 1) := by exact_mod_cast h3
  linarith

/-- The constant of the formula: if `J ⊂ [m₁, m₁ + n]`, then
`c = a m₁ - ∑_{q = m₁}^{m₁ + n - 1} e q`. -/
theorem const_eq (a : ℤ → ℤ) (g : ℕ) (e : ℤ → ℕ) (J : Multiset ℤ) (c : ℤ)
    (hcard : J.card = g) (hfilt : ∀ m, (J.filter (m < ·)).card = e m)
    (ha : ∀ m, a m = c + (J.map fun j => |m - j|).sum) (m₁ : ℤ) (n : ℕ)
    (hJ : ∀ j ∈ J, m₁ ≤ j ∧ j ≤ m₁ + n) :
    c = a m₁ - ∑ q ∈ Finset.range n, (e (m₁ + q) : ℤ) := by
  have hstep : ∀ m, a (m + 1) - a m = g - 2 * e m := by
    intro m
    rw [ha, ha, Multiset.sum_abs_sub_succ, hcard, hfilt]
    ring
  -- telescoping from `m₁` to `m₁ + n`
  have htel : ∀ k : ℕ, a (m₁ + k) - a m₁ = k * g - 2 * ∑ q ∈ Finset.range k, (e (m₁ + q) : ℤ) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ]
      have := hstep (m₁ + k)
      push_cast at this ⊢
      rw [show m₁ + ((k : ℤ) + 1) = m₁ + k + 1 by ring]
      linarith
  -- at the two ends the absolute values open with one sign
  have hleft : a m₁ = c + (J.map fun j => j - m₁).sum := by
    rw [ha]
    congr 1
    refine congrArg Multiset.sum (Multiset.map_congr rfl fun j hj => ?_)
    rw [abs_of_nonpos (by linarith [(hJ j hj).1])]
    ring
  have hright : a (m₁ + n) = c + (J.map fun j => m₁ + n - j).sum := by
    rw [ha]
    congr 1
    refine congrArg Multiset.sum (Multiset.map_congr rfl fun j hj => ?_)
    rw [abs_of_nonneg (by linarith [(hJ j hj).2])]
  have hsum : (J.map fun j => j - m₁).sum + (J.map fun j => m₁ + n - j).sum = J.card * n := by
    rw [← Multiset.sum_map_add]
    simp only [show ∀ j : ℤ, j - m₁ + (m₁ + n - j) = n by intro j; ring]
    simp [mul_comm]
  have := htel n
  rw [hcard] at hsum
  linarith

/-- **The constant is non-negative** when the classes that end inside `[m₁, m₁ + n]` number at
most `a m₁`, for an interval that contains every corner. -/
theorem const_nonneg (a : ℤ → ℤ) (g : ℕ) (e : ℤ → ℕ) (J : Multiset ℤ) (c : ℤ)
    (hcard : J.card = g) (hfilt : ∀ m, (J.filter (m < ·)).card = e m)
    (ha : ∀ m, a m = c + (J.map fun j => |m - j|).sum) (m₁ : ℤ) (n : ℕ)
    (hJ : ∀ j ∈ J, m₁ ≤ j ∧ j ≤ m₁ + n)
    (hend : ∑ q ∈ Finset.range n, (e (m₁ + q) : ℤ) ≤ a m₁) : 0 ≤ c := by
  rw [const_eq a g e J c hcard hfilt ha m₁ n hJ]
  linarith

end UnitCorners
