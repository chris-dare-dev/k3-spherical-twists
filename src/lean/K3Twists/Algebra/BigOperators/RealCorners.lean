/-
Copyright (c) 2026 Chris Dare. All rights reserved.
Released under the MIT license.
-/
import Mathlib.Algebra.Order.Group.Unbundled.Int
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Sums of real corners

A function `k ↦ b + a ∑_{i<h} |k - ξ_i|` on the integers, with real *corners* `ξ_i`, has slopes
`f(k + 1) - f(k) = a (t_k - h)` with `t_k ∈ [0, 2h]` nondecreasing, `0` far to the left and `2h`
far to the right, and between two consecutive values `t_k ≤ t_{k+1}` there is an even integer:
each corner contributes to `t_k` the amount `clamp(2(k + 1 - ξ_i), 0, 2)`, which takes a value
strictly between `0` and `2` at most once. This file proves the converse
(`RealCorners.exists_eq_add_sum_abs`): a function `f : ℤ → ℝ` whose slopes have this form is
`b + a ∑_{i<h} |k - ξ_i|` for some real `ξ_i` and `b`. It is the real counterpart of
`UnitCorners.exists_eq_add_sum_abs`, where the corners are integers.

The proof cuts `[0, 2h]` into the bands `[2i, 2i + 2]`; the part `ψ_i(k) = clamp(t_k - 2i, 0, 2)`
of `t_k` in band `i` passes from `0` to `2` with at most one value in between, and is
`clamp(2(k + 1 - ξ_i), 0, 2)` for one `ξ_i` (`RealCorners.exists_corner`).
-/

namespace RealCorners

/-- `clamp(x, 0, 2)`. -/
def clamp2 (x : ℝ) : ℝ := max 0 (min x 2)

lemma clamp2_of_nonpos {x : ℝ} (h : x ≤ 0) : clamp2 x = 0 := by
  unfold clamp2; rw [min_eq_left (by linarith)]; exact max_eq_left h

lemma clamp2_of_two_le {x : ℝ} (h : 2 ≤ x) : clamp2 x = 2 := by
  unfold clamp2; rw [min_eq_right h]; norm_num

lemma clamp2_of_mem {x : ℝ} (h0 : 0 ≤ x) (h2 : x ≤ 2) : clamp2 x = x := by
  unfold clamp2; rw [min_eq_left h2]; exact max_eq_right h0

lemma clamp2_nonneg (x : ℝ) : 0 ≤ clamp2 x := le_max_left _ _

lemma clamp2_le (x : ℝ) : clamp2 x ≤ 2 := max_le (by norm_num) (min_le_right _ _)

lemma clamp2_mono : Monotone clamp2 := fun _ _ h => max_le_max le_rfl (min_le_min h le_rfl)

/-- `|x + 1| - |x| = clamp(2x + 2, 0, 2) - 1`. -/
lemma abs_add_one_sub_abs (x : ℝ) : |x + 1| - |x| = clamp2 (2 * (x + 1)) - 1 := by
  rcases le_total 0 x with h | h
  · rw [abs_of_nonneg h, abs_of_nonneg (by linarith), clamp2_of_two_le (by linarith)]; ring
  rcases le_total (x + 1) 0 with h' | h'
  · rw [abs_of_nonpos h, abs_of_nonpos h', clamp2_of_nonpos (by linarith)]; ring
  · rw [abs_of_nonpos h, abs_of_nonneg h', clamp2_of_mem (by linarith) (by linarith)]; ring

lemma sum_clamp2_of_nonpos (h : ℕ) {x : ℝ} (hx : x ≤ 0) :
    ∑ i ∈ Finset.range h, clamp2 (x - 2 * i) = 0 :=
  Finset.sum_eq_zero fun i _ => clamp2_of_nonpos (by have : (0 : ℝ) ≤ i := i.cast_nonneg; linarith)

/-- **Cutting `[0, 2h]` into bands**: `t = ∑_{i<h} clamp(t - 2i, 0, 2)` for `t ∈ [0, 2h]`. -/
lemma sum_clamp2 (h : ℕ) {t : ℝ} (h0 : 0 ≤ t) (h2 : t ≤ 2 * h) :
    ∑ i ∈ Finset.range h, clamp2 (t - 2 * i) = t := by
  induction h generalizing t with
  | zero => simp at h2 ⊢; linarith
  | succ h ih =>
    rw [Finset.sum_range_succ']
    have hs : ∀ i : ℕ, t - 2 * ((i + 1 : ℕ) : ℝ) = (t - 2) - 2 * i := fun i => by push_cast; ring
    simp only [hs, Nat.cast_zero, mul_zero, sub_zero]
    rcases le_total t 2 with ht | ht
    · rw [sum_clamp2_of_nonpos h (by linarith), clamp2_of_mem h0 ht, zero_add]
    · rw [ih (by linarith) (by push_cast at h2; linarith), clamp2_of_two_le ht]; ring

/-- **One corner.** A nondecreasing `ψ : ℤ → [0, 2]`, equal to `0` far to the left and to `2`
far to the right, with `ψ_k = 0` or `ψ_{k+1} = 2` for every `k`, is
`k ↦ clamp(2(k + 1 - ξ), 0, 2)` for some real `ξ`. -/
theorem exists_corner (ψ : ℤ → ℝ) (hmono : Monotone ψ) (hle : ∀ k, ψ k ≤ 2)
    (hlo : ∃ K, ∀ k ≤ K, ψ k = 0) (hhi : ∃ K, ∀ k, K ≤ k → ψ k = 2)
    (hcons : ∀ k, ψ k = 0 ∨ ψ (k + 1) = 2) :
    ∃ ξ : ℝ, ∀ k : ℤ, ψ k = clamp2 (2 * ((k : ℝ) + 1 - ξ)) := by
  obtain ⟨K₀, hK₀⟩ := hlo
  obtain ⟨K₁, hK₁⟩ := hhi
  -- the last `k` with `ψ k < 2`
  obtain ⟨k₀, hk₀, hmax⟩ := Int.exists_greatest_of_bdd (P := fun k => ψ k < 2)
    ⟨K₁, fun k hk => by by_contra h; exact absurd (hK₁ k (by omega)) (ne_of_lt hk)⟩
    ⟨K₀, by rw [hK₀ K₀ le_rfl]; norm_num⟩
  have hge : ∀ k, k₀ < k → ψ k = 2 := fun k hk =>
    le_antisymm (hle k) (not_lt.1 fun h => absurd (hmax k h) (by omega))
  have h0 : 0 ≤ ψ k₀ := by
    rw [← hK₀ (min K₀ k₀) (min_le_left _ _)]; exact hmono (min_le_right _ _)
  refine ⟨k₀ + 1 - ψ k₀ / 2, fun k => ?_⟩
  rcases lt_trichotomy k k₀ with hk | rfl | hk
  · have hk' : (k : ℝ) + 1 ≤ k₀ := by exact_mod_cast hk
    rw [clamp2_of_nonpos (by linarith)]
    rcases hcons k with h | h
    · exact h
    · exact absurd (h ▸ hmono (show k + 1 ≤ k₀ by omega)) (not_le.2 hk₀)
  · rw [clamp2_of_mem (by linarith) (by linarith)]; ring
  · have hk' : (k₀ : ℝ) + 1 ≤ k := by exact_mod_cast hk
    rw [hge k hk, clamp2_of_two_le (by linarith)]

/-- **Sums of real corners.** Let `f : ℤ → ℝ` have slopes `f(k + 1) - f(k) = a (t_k - h)`, where
`t` is nondecreasing, `0` far to the left, `2h` far to the right, and for every `k` some even
integer lies in `[t_k, t_{k+1}]`. Then `f(k) = b + a ∑_{i<h} |k - ξ_i|` for some reals `ξ_i`
and `b`. -/
theorem exists_eq_add_sum_abs (f : ℤ → ℝ) (a : ℝ) (h : ℕ) (t : ℤ → ℝ)
    (hinc : ∀ k, f (k + 1) - f k = a * (t k - h)) (hmono : Monotone t)
    (hlo : ∃ K, ∀ k ≤ K, t k = 0) (hhi : ∃ K, ∀ k, K ≤ k → t k = 2 * h)
    (hgrid : ∀ k, ∃ j : ℤ, t k ≤ 2 * j ∧ (2 * j : ℝ) ≤ t (k + 1)) :
    ∃ (ξ : ℕ → ℝ) (b : ℝ), ∀ k : ℤ, f k = b + a * ∑ i ∈ Finset.range h, |(k : ℝ) - ξ i| := by
  obtain ⟨K₀, hK₀⟩ := hlo
  obtain ⟨K₁, hK₁⟩ := hhi
  have ht0 : ∀ k, 0 ≤ t k := fun k => by
    rw [← hK₀ (min K₀ k) (min_le_left _ _)]; exact hmono (min_le_right _ _)
  have ht2 : ∀ k, t k ≤ 2 * h := fun k => by
    rw [← hK₁ (max K₁ k) (le_max_left _ _)]; exact hmono (le_max_right _ _)
  -- the corner of each band
  have hband : ∀ i : ℕ, i < h → ∃ ξ : ℝ, ∀ k : ℤ,
      clamp2 (t k - 2 * i) = clamp2 (2 * ((k : ℝ) + 1 - ξ)) := by
    intro i hi
    refine exists_corner (fun k => clamp2 (t k - 2 * i)) (fun a b hab => clamp2_mono
      (by linarith [hmono hab])) (fun k => clamp2_le _) ⟨K₀, fun k hk => clamp2_of_nonpos ?_⟩
      ⟨K₁, fun k hk => clamp2_of_two_le ?_⟩ fun k => ?_
    · rw [hK₀ k hk]; have : (0 : ℝ) ≤ i := i.cast_nonneg; linarith
    · rw [hK₁ k hk]; have : (i : ℝ) + 1 ≤ h := (by exact_mod_cast hi)
      linarith
    · obtain ⟨j, hj1, hj2⟩ := hgrid k
      rcases le_or_gt j i with hji | hji
      · left; apply clamp2_of_nonpos
        have : (j : ℝ) ≤ i := by exact_mod_cast hji
        linarith
      · right; apply clamp2_of_two_le
        have : (i : ℝ) + 1 ≤ j := by exact_mod_cast hji
        linarith
  choose! ξ hξ using hband
  -- the slopes of the sum of corners
  set g : ℤ → ℝ := fun k => a * ∑ i ∈ Finset.range h, |(k : ℝ) - ξ i|
  have hg : ∀ k, g (k + 1) - g k = a * (t k - h) := by
    intro k
    simp only [g]
    rw [← mul_sub, ← Finset.sum_sub_distrib]
    congr 1
    have : ∀ i ∈ Finset.range h, |((k + 1 : ℤ) : ℝ) - ξ i| - |(k : ℝ) - ξ i| =
        clamp2 (t k - 2 * i) - 1 := by
      intro i hi
      rw [hξ i (Finset.mem_range.1 hi) k]
      have := abs_add_one_sub_abs ((k : ℝ) - ξ i)
      push_cast
      rw [show (k : ℝ) + 1 - ξ i = (k : ℝ) - ξ i + 1 by ring, this]
    rw [Finset.sum_congr rfl this, Finset.sum_sub_distrib, sum_clamp2 h (ht0 k) (ht2 k)]
    simp
  refine ⟨ξ, f 0 - g 0, fun k => ?_⟩
  have key : ∀ k, f k - g k = f 0 - g 0 := by
    intro k
    induction k using Int.induction_on with
    | zero => rfl
    | succ n ih => have := hinc n; have := hg n; linarith
    | pred n ih =>
      have := hinc (-(n : ℤ) - 1); have := hg (-(n : ℤ) - 1)
      simp only [sub_add_cancel] at *
      linarith
  have := key k
  simp only [g] at this ⊢
  linarith

end RealCorners
