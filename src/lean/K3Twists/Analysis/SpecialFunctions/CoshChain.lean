/-
Copyright (c) 2026 Chris Dare. All rights reserved.
Released under the MIT license.
-/
import K3Twists.Combinatorics.Quiver.Kronecker.RealRoots
import Mathlib.Analysis.SpecialFunctions.Arcosh
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.NumberTheory.Real.GoldenRatio

/-!
# Chain inequalities for hyperbolic cosines

The arithmetic under a Hempel-type inequality for spherical objects. Along a broken geodesic of
the hyperbolic plane with segments of lengths `c₀, c₁, …` the total length after `j` segments is
`d_j = c₀ + ⋯ + c_{j-1}` (`chainLength`), and `2 cosh d_j` is the value that the dimension
`x_j = h(A₀, A_j)` of the total `Hom` from the first object to the `j`-th one is compared with.
Nothing here is geometric: every statement is an inequality between real numbers.

## The chain inequality

At an inner point `j ≥ 1` the step is *integral* if `c_j = c_{j-1}` and
`x_{j+1} ≥ 2 cosh(c_j) x_j - x_{j-1}`, and *fractional* if
`x_{j+1} ≥ 2 cosh(c_j) x_j - 2 cosh(d_j - c_j)` (`ChainStep`). From `x₀ = 2`, `x₁ = 2 cosh c₀` the
excess `e_j = x_j - 2 cosh d_j` (`chainExcess`) satisfies

  `e_j ≥ 0` and `e_j ≥ exp(-c_{j-1}) e_{j-1}`

for `1 ≤ j ≤ k` (`chainExcess_invariant`). The second inequality is what absorbs the full
cancellation at an integral step: a one-term induction `x_{j+1} ≥ λ x_j` would lose there. With
the values at the first inner point (`x₂ = n (2 cosh c₀)²` at an integral turn, `x₂ ≥ 2 cosh(c₁) x₁`
at a fractional one) the excess `e₂` is at least `2`, and the inequality `x_j > 2 cosh d_j` is
strict for `j ≥ 2` (`two_cosh_chainLength_lt`).

## The chain bound with a constant, and the sharp constant

* `pow_le_of_chainBound` — if `y₁ = 1 ≤ y₂` and every later step has `y_{j+1} ≥ μ y_j` or
  `y_{j+1} ≥ y_j - y_{j-1}/g_j²` with `g_j ≥ 3`, then `y_k ≥ μ^{k-1}` for
  `μ ∈ (1/3, (3 + √5)/6]`; the integral step uses `9μ² - 9μ + 1 ≤ 0`.
  `pow_mul_prod_le_of_chainBound` is the same statement for `x_j = y_j ∏_{i<j} g_i`.
* `mul_sum_le_log_of_chainBound` — a chain bound `x ≥ κ^{-k} ∏ 2 cosh c_i` with `1 ≤ κ < 3` and
  every `2 cosh c_i ≥ 3` gives `log x ≥ (1 - log κ / log 3) Σ c_i`.
* `prod_two_cosh_le` — `2 cosh Σ c_i ≥ (1 + e^{-2c})^{-k} ∏ 2 cosh c_i` when every `c_i ≥ c`.
* At `c₀ = arcosh(3/2)`, the distance between neighbouring holes in degree two:
  `exp c₀ = φ²` (`exp_arcosh_three_halves`), `2 cosh(j c₀)` is the Lucas number
  `L_{2j} = 2F_{2j+1} - F_{2j}` (`two_cosh_mul_arcosh_three_halves`),
  `sinh(j c₀) / sinh c₀ = F_{2j}` (`sinh_mul_arcosh_three_halves_div`), which is the Kronecker
  chain number `u₃(j)` (`Quiver.Kronecker.u_three_eq_fib`), and `3/φ² = 1 + φ^{-4} = 1 + e^{-2c₀}`
  (`three_div_goldenRatio_sq`): the constant `κ` that the straight chain forces.
-/

open Finset

namespace Real

/-! ### The chain inequality -/

/-- The length `d_j = c₀ + ⋯ + c_{j-1}` of the first `j` segments of a chain. -/
noncomputable def chainLength (c : ℕ → ℝ) (j : ℕ) : ℝ :=
  ∑ i ∈ range j, c i

@[simp] lemma chainLength_zero (c : ℕ → ℝ) : chainLength c 0 = 0 := by
  simp [chainLength]

lemma chainLength_succ (c : ℕ → ℝ) (j : ℕ) : chainLength c (j + 1) = chainLength c j + c j := by
  simp [chainLength, sum_range_succ]

/-- The excess `e_j = x_j - 2 cosh d_j` of a chain of dimensions over the hyperbolic cosine. -/
noncomputable def chainExcess (c x : ℕ → ℝ) (j : ℕ) : ℝ :=
  x j - 2 * cosh (chainLength c j)

/-- The step at an inner point `j` of a chain, of one of two kinds:

* *integral*: `c_j = c_{j-1}` and `x_{j+1} ≥ 2 cosh(c_j) x_j - x_{j-1}`;
* *fractional*: `x_{j+1} ≥ 2 cosh(c_j) x_j - 2 cosh(d_j - c_j)`. -/
def ChainStep (c x : ℕ → ℝ) (j : ℕ) : Prop :=
  (c j = c (j - 1) ∧ 2 * cosh (c j) * x j - x (j - 1) ≤ x (j + 1)) ∨
    2 * cosh (c j) * x j - 2 * cosh (chainLength c j - c j) ≤ x (j + 1)

/-- `2 cosh(a + b) = 2 cosh b · 2 cosh a - 2 cosh(a - b)`, the three-term recursion of
`2 cosh`. -/
lemma two_cosh_add_eq (a b : ℝ) :
    2 * cosh (a + b) = 2 * cosh b * (2 * cosh a) - 2 * cosh (a - b) := by
  rw [cosh_add, cosh_sub]; ring

lemma exp_le_two_cosh (a : ℝ) : exp a ≤ 2 * cosh a := by
  rw [cosh_eq]; linarith [exp_pos (-a)]

lemma exp_neg_le_one_le_two_cosh {a : ℝ} (ha : 0 ≤ a) : exp (-a) ≤ 2 * cosh a := by
  have h1 : exp (-a) ≤ 1 := exp_le_one_iff.mpr (by linarith)
  linarith [one_le_cosh a]

/-- **The invariant of the chain inequality.** If `x₀ = 2`, `x₁ = 2 cosh c₀`, the segment lengths
are nonnegative and every inner point `1 ≤ j < k` is an integral or a fractional step, then for
`1 ≤ j ≤ k` the excess satisfies `e_j ≥ 0` and `e_j ≥ exp(-c_{j-1}) e_{j-1}`. -/
theorem chainExcess_invariant {c x : ℕ → ℝ} {k : ℕ} (hc : ∀ i, 0 ≤ c i) (hx0 : x 0 = 2)
    (hx1 : x 1 = 2 * cosh (c 0)) (hstep : ∀ j, 1 ≤ j → j < k → ChainStep c x j) :
    ∀ j, 1 ≤ j → j ≤ k →
      0 ≤ chainExcess c x j ∧ exp (-c (j - 1)) * chainExcess c x (j - 1) ≤ chainExcess c x j := by
  intro j hj
  induction j, hj using Nat.le_induction with
  | base =>
    intro _
    have h0 : chainExcess c x 0 = 0 := by simp [chainExcess, hx0]
    have h1 : chainExcess c x 1 = 0 := by
      simp [chainExcess, hx1, chainLength]
    simp [h0, h1]
  | succ j hj ih =>
    intro hjk
    obtain ⟨he, hrec⟩ := ih (by omega)
    have hd : chainLength c (j + 1) = chainLength c j + c j := chainLength_succ c j
    have hcos := two_cosh_add_eq (chainLength c j) (c j)
    simp only [Nat.add_sub_cancel]
    rcases hstep j hj (by omega) with ⟨hcj, hx⟩ | hx
    · -- integral: `e_{j+1} ≥ g e_j - e_{j-1}` with `g = e^c + e^{-c}`
      obtain ⟨m, rfl⟩ : ∃ m, j = m + 1 := ⟨j - 1, by omega⟩
      simp only [Nat.add_sub_cancel] at hcj hx hrec
      have hdm : chainLength c (m + 1) - c (m + 1) = chainLength c m := by
        rw [chainLength_succ, hcj]; ring
      have hstep' : chainExcess c x (m + 1 + 1) ≥
          2 * cosh (c (m + 1)) * chainExcess c x (m + 1) - chainExcess c x m := by
        simp only [chainExcess]
        rw [hd, hcos, hdm]
        linarith
      have hg : 2 * cosh (c (m + 1)) = exp (c (m + 1)) + exp (-c (m + 1)) := by
        rw [cosh_eq]; ring
      rw [hg, hcj] at hstep'
      rw [hcj]
      have hE : exp (c m) * exp (-c m) = 1 := by rw [← exp_add]; simp
      have hpos : 0 ≤ exp (c m) := (exp_pos _).le
      have key : exp (-c m) * chainExcess c x (m + 1) ≤ chainExcess c x (m + 1 + 1) := by
        have h1 : 0 ≤ exp (c m) * (chainExcess c x (m + 1) - exp (-c m) * chainExcess c x m) :=
          mul_nonneg hpos (by linarith)
        have h2 : exp (c m) * (chainExcess c x (m + 1) - exp (-c m) * chainExcess c x m) =
            exp (c m) * chainExcess c x (m + 1) - chainExcess c x m := by
          rw [mul_sub, ← mul_assoc, hE, one_mul]
        linarith
      exact ⟨le_trans (mul_nonneg (exp_pos _).le he) key, key⟩
    · -- fractional: `e_{j+1} ≥ g e_j ≥ e^{-c} e_j`
      have hstep' : 2 * cosh (c j) * chainExcess c x j ≤ chainExcess c x (j + 1) := by
        simp only [chainExcess]
        rw [hd, hcos]
        linarith
      have hle : exp (-c j) * chainExcess c x j ≤ 2 * cosh (c j) * chainExcess c x j :=
        mul_le_mul_of_nonneg_right (exp_neg_le_one_le_two_cosh (hc j)) he
      exact ⟨le_trans (mul_nonneg (exp_pos _).le he) (le_trans hle hstep'),
        le_trans hle hstep'⟩

/-- **The chain inequality.** Under the hypotheses of `chainExcess_invariant`,
`x_j ≥ 2 cosh d_j` for every `j ≤ k`. -/
theorem two_cosh_chainLength_le {c x : ℕ → ℝ} {k : ℕ} (hc : ∀ i, 0 ≤ c i) (hx0 : x 0 = 2)
    (hx1 : x 1 = 2 * cosh (c 0)) (hstep : ∀ j, 1 ≤ j → j < k → ChainStep c x j) {j : ℕ}
    (hjk : j ≤ k) : 2 * cosh (chainLength c j) ≤ x j := by
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · simp [hx0]
  · have := (chainExcess_invariant hc hx0 hx1 hstep j hj hjk).1
    simp only [chainExcess] at this
    linarith

/-- At an integral first inner point, where `c₁ = c₀` and `x₂ = n (2 cosh c₀)²` with `n ≥ 1`, the
excess is `e₂ = (n - 1)(2 cosh c₀)² + 2 ≥ 2`. -/
lemma two_le_chainExcess_two_of_integral {c x : ℕ → ℝ} (hc : c 1 = c 0) {n : ℕ} (hn : 1 ≤ n)
    (hx2 : x 2 = n * (2 * cosh (c 0)) ^ 2) : 2 ≤ chainExcess c x 2 := by
  have hd : chainLength c 2 = 2 * c 0 := by
    simp [chainLength, sum_range_succ, hc]; ring
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  simp only [chainExcess, hd, hx2, cosh_two_mul]
  nlinarith [cosh_sq (c 0), sq_nonneg (2 * cosh (c 0))]

/-- At a fractional first inner point, where `x₂ ≥ 2 cosh(c₁) x₁`, the excess is
`e₂ ≥ 2 cosh(c₀ - c₁) ≥ 2`. -/
lemma two_le_chainExcess_two_of_fractional {c x : ℕ → ℝ} (hx1 : x 1 = 2 * cosh (c 0))
    (hx2 : 2 * cosh (c 1) * x 1 ≤ x 2) : 2 ≤ chainExcess c x 2 := by
  have hd : chainLength c 2 = c 0 + c 1 := by
    simp [chainLength, sum_range_succ]
  have hcos := two_cosh_add_eq (c 0) (c 1)
  simp only [chainExcess, hd]
  rw [hx1] at hx2
  nlinarith [one_le_cosh (c 0 - c 1)]

/-- **Strictness.** If moreover `e₂ ≥ 2`, which holds at either kind of first inner point
(`two_le_chainExcess_two_of_integral`, `two_le_chainExcess_two_of_fractional`), then
`x_j > 2 cosh d_j` for `2 ≤ j ≤ k`. -/
theorem two_cosh_chainLength_lt {c x : ℕ → ℝ} {k : ℕ} (hc : ∀ i, 0 ≤ c i) (hx0 : x 0 = 2)
    (hx1 : x 1 = 2 * cosh (c 0)) (hstep : ∀ j, 1 ≤ j → j < k → ChainStep c x j)
    (h2 : 2 ≤ chainExcess c x 2) {j : ℕ} (hj : 2 ≤ j) (hjk : j ≤ k) :
    2 * cosh (chainLength c j) < x j := by
  have key : 0 < chainExcess c x j := by
    induction j, hj using Nat.le_induction with
    | base => linarith
    | succ j hj ih =>
      have := (chainExcess_invariant hc hx0 hx1 hstep (j + 1) (by omega) hjk).2
      simp only [Nat.add_sub_cancel] at this
      exact lt_of_lt_of_le (mul_pos (exp_pos _) (ih (by omega))) this
  simp only [chainExcess] at key
  linarith

/-! ### The chain bound with a constant -/

/-- `9μ² - 9μ + 1 ≤ 0` on `[(3 - √5)/6, (3 + √5)/6]`, in particular on `(1/3, (3 + √5)/6]`. -/
lemma nine_mul_sq_sub_le_zero {μ : ℝ} (hμ : 1 / 3 < μ) (hμ' : μ ≤ (3 + √5) / 6) :
    9 * μ ^ 2 - 9 * μ + 1 ≤ 0 := by
  have h5 : √5 ^ 2 = 5 := sq_sqrt (by norm_num)
  have hs : √5 < 3 := by
    rw [show (3 : ℝ) = √9 by rw [show (9 : ℝ) = 3 ^ 2 by norm_num, sqrt_sq (by norm_num)]]
    exact sqrt_lt_sqrt (by norm_num) (by norm_num)
  have h1 : 0 ≤ (3 + √5) / 6 - μ := by linarith
  have h2 : 0 ≤ μ - (3 - √5) / 6 := by
    have : 0 ≤ √5 := sqrt_nonneg 5
    nlinarith
  nlinarith [mul_nonneg h1 h2]

/-- **The chain bound `y_k ≥ μ^{k-1}`.** Let `μ ∈ (1/3, (3 + √5)/6]`, `g_j ≥ 3`, `y₁ = 1 ≤ y₂`, and
at
every `j ≥ 2` either `y_{j+1} ≥ μ y_j` (a fractional step under `(N_μ)`) or
`y_{j+1} ≥ y_j - y_{j-1}/g_j²` (an integral step). Then `y_{j+1} ≥ μ y_j > 0` for every `j ≥ 1`. -/
theorem mul_le_of_chainBound {g y : ℕ → ℝ} {μ : ℝ} (hμ : 1 / 3 < μ) (hμ' : μ ≤ (3 + √5) / 6)
    (hg : ∀ j, 3 ≤ g j) (hy1 : y 1 = 1) (hy2 : y 1 ≤ y 2)
    (hstep : ∀ j, 2 ≤ j → μ * y j ≤ y (j + 1) ∨ y j - y (j - 1) / g j ^ 2 ≤ y (j + 1)) :
    ∀ j, 1 ≤ j → 0 < y j ∧ μ * y j ≤ y (j + 1) := by
  have hq := nine_mul_sq_sub_le_zero hμ hμ'
  have hμ1 : μ ≤ 1 := by nlinarith
  have hμ0 : 0 < μ := by linarith
  intro j hj
  induction j, hj using Nat.le_induction with
  | base => exact ⟨by rw [hy1]; norm_num, by rw [hy1] at hy2 ⊢; nlinarith⟩
  | succ j hj ih =>
    obtain ⟨hpos, hrec⟩ := ih
    have hpos' : 0 < y (j + 1) := lt_of_lt_of_le (mul_pos hμ0 hpos) hrec
    refine ⟨hpos', ?_⟩
    rcases hstep (j + 1) (by omega) with h | h
    · exact h
    · simp only [Nat.add_sub_cancel] at h
      have hg9 : 9 ≤ g (j + 1) ^ 2 := by nlinarith [hg (j + 1)]
      have hgpos : 0 < g (j + 1) ^ 2 := by linarith
      -- `y_j / g² ≤ y_j / 9 ≤ y_{j+1} / (9 μ)`
      have h1 : y j / g (j + 1) ^ 2 ≤ y j / 9 :=
        div_le_div_of_nonneg_left hpos.le (by norm_num) hg9
      have h2 : y j ≤ y (j + 1) / μ := by rw [le_div_iff₀ hμ0]; linarith
      have h3 : μ * y (j + 1) ≤ y (j + 1) - y (j + 1) / μ / 9 := by
        rw [div_div, le_sub_iff_add_le, ← le_sub_iff_add_le', div_le_iff₀ (by positivity)]
        nlinarith
      linarith

/-- The chain bound in power form: `y_k ≥ μ^{k-1}` for `k ≥ 1`. -/
theorem pow_le_of_chainBound {g y : ℕ → ℝ} {μ : ℝ} (hμ : 1 / 3 < μ) (hμ' : μ ≤ (3 + √5) / 6)
    (hg : ∀ j, 3 ≤ g j) (hy1 : y 1 = 1) (hy2 : y 1 ≤ y 2)
    (hstep : ∀ j, 2 ≤ j → μ * y j ≤ y (j + 1) ∨ y j - y (j - 1) / g j ^ 2 ≤ y (j + 1))
    {k : ℕ} (hk : 1 ≤ k) : μ ^ (k - 1) ≤ y k := by
  have h := mul_le_of_chainBound hμ hμ' hg hy1 hy2 hstep
  have hμ0 : 0 ≤ μ := by linarith
  induction k, hk using Nat.le_induction with
  | base => simp [hy1]
  | succ k hk ih =>
    obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
    simp only [Nat.add_sub_cancel] at ih ⊢
    rw [pow_succ']
    exact le_trans (mul_le_mul_of_nonneg_left ih hμ0) (h (m + 1) (by omega)).2

/-- **`(N_μ)` gives the chain bound** `x_k ≥ μ^{k-1} ∏_{i<k} g_i`, for dimensions `x_j` along a
chain with `g_j ≥ 3`: `x₁ = g₀`, `x₂ ≥ g₁ x₁`, and at every `j ≥ 2` either `x_{j+1} ≥ μ g_j x_j` or
(`g_j = g_{j-1}` and `x_{j+1} ≥ g_j x_j - x_{j-1}`). -/
theorem pow_mul_prod_le_of_chainBound {g x : ℕ → ℝ} {μ : ℝ} (hμ : 1 / 3 < μ)
    (hμ' : μ ≤ (3 + √5) / 6) (hg : ∀ j, 3 ≤ g j) (hx1 : x 1 = g 0) (hx2 : g 1 * x 1 ≤ x 2)
    (hstep : ∀ j, 2 ≤ j →
      μ * g j * x j ≤ x (j + 1) ∨ (g j = g (j - 1) ∧ g j * x j - x (j - 1) ≤ x (j + 1)))
    {k : ℕ} (hk : 1 ≤ k) : μ ^ (k - 1) * ∏ i ∈ range k, g i ≤ x k := by
  set P : ℕ → ℝ := fun j => ∏ i ∈ range j, g i with hP
  have hPpos : ∀ j, 0 < P j := fun j => prod_pos fun i _ => by linarith [hg i]
  have hPsucc : ∀ j, P (j + 1) = P j * g j := fun j => prod_range_succ g j
  have hgpos : ∀ j, 0 < g j := fun j => by linarith [hg j]
  have key := pow_le_of_chainBound (y := fun j => x j / P j) hμ hμ' hg ?_ ?_ ?_ hk
  · rwa [le_div_iff₀ (hPpos k)] at key
  · simp [P, hx1, (hgpos 0).ne']
  · show x 1 / P 1 ≤ x 2 / P 2
    rw [div_le_div_iff₀ (hPpos 1) (hPpos 2), hPsucc 1]
    have := mul_le_mul_of_nonneg_left hx2 (hPpos 1).le
    nlinarith [hPpos 1]
  · intro j hj
    obtain ⟨m, rfl⟩ : ∃ m, j = m + 1 := ⟨j - 1, by omega⟩
    simp only [Nat.add_sub_cancel]
    have hP1 := hPsucc (m + 1)
    have hP0 := hPsucc m
    rcases hstep (m + 1) hj with h | ⟨hgg, h⟩
    · left
      show μ * (x (m + 1) / P (m + 1)) ≤ x (m + 1 + 1) / P (m + 1 + 1)
      rw [hP1, mul_div_assoc', div_le_div_iff₀ (hPpos _) (mul_pos (hPpos _) (hgpos _))]
      nlinarith [mul_le_mul_of_nonneg_right h (hPpos (m + 1)).le]
    · right
      simp only [Nat.add_sub_cancel] at hgg h
      -- `x_{m+2}/P_{m+2} ≥ x_{m+1}/P_{m+1} - x_m/(P_m g²)` with `P_{m+1} = P_m g`
      have hg' := hgpos (m + 1)
      have hPm := hPpos m
      rw [hP1, hP0, ← hgg]
      rw [hP1, hP0, ← hgg] at *
      have e1 : x (m + 1) / (P m * g (m + 1)) - x m / P m / g (m + 1) ^ 2 =
          (g (m + 1) * x (m + 1) - x m) / (P m * g (m + 1) * g (m + 1)) := by
        field_simp
      rw [e1]
      exact div_le_div_of_nonneg_right h (by positivity)

/-- **From a chain bound to the Hempel-type inequality.** If `x ≥ κ^{-k} ∏_{i<k} 2 cosh c_i` with
`1 ≤ κ < 3` and every `2 cosh c_i ≥ 3`, then `log x ≥ (1 - log κ / log 3) Σ_{i<k} c_i`. -/
theorem mul_sum_le_log_of_chainBound {c : ℕ → ℝ} {k : ℕ} {κ x : ℝ} (hκ1 : 1 ≤ κ) (hκ3 : κ < 3)
    (hc : ∀ i, 3 ≤ 2 * cosh (c i)) (hx : (κ ^ k)⁻¹ * ∏ i ∈ range k, 2 * cosh (c i) ≤ x) :
    (1 - log κ / log 3) * ∑ i ∈ range k, c i ≤ log x := by
  have hl3 : 0 < log 3 := log_pos (by norm_num)
  have hlκ : 0 ≤ log κ := log_nonneg hκ1
  have hlκ3 : log κ < log 3 := log_lt_log (by linarith) hκ3
  have ha : 0 ≤ 1 - log κ / log 3 := by
    rw [sub_nonneg, div_le_one hl3]; exact hlκ3.le
  have hκ0 : 0 < κ := by linarith
  have hgpos : ∀ i, 0 < 2 * cosh (c i) := fun i => by linarith [hc i]
  have hprod : 0 < (κ ^ k)⁻¹ * ∏ i ∈ range k, 2 * cosh (c i) :=
    mul_pos (by positivity) (prod_pos fun i _ => hgpos i)
  have hlog : log ((κ ^ k)⁻¹ * ∏ i ∈ range k, 2 * cosh (c i)) =
      ∑ i ∈ range k, (log (2 * cosh (c i)) - log κ) := by
    rw [log_mul (by positivity) (prod_pos fun i _ => hgpos i).ne', log_inv, log_pow,
      log_prod (fun i _ => (hgpos i).ne'), sum_sub_distrib, sum_const, card_range, nsmul_eq_mul]
    ring
  calc (1 - log κ / log 3) * ∑ i ∈ range k, c i
      = ∑ i ∈ range k, (1 - log κ / log 3) * c i := by rw [mul_sum]
    _ ≤ ∑ i ∈ range k, (log (2 * cosh (c i)) - log κ) := by
        refine sum_le_sum fun i _ => ?_
        have hci : c i ≤ log (2 * cosh (c i)) := by
          rw [le_log_iff_exp_le (hgpos i)]; exact exp_le_two_cosh _
        have hg3 : log 3 ≤ log (2 * cosh (c i)) := log_le_log (by norm_num) (hc i)
        have e : (1 - log κ / log 3) * log (2 * cosh (c i)) ≤ log (2 * cosh (c i)) - log κ := by
          have : log κ / log 3 * log (2 * cosh (c i)) ≥ log κ := by
            rw [div_mul_eq_mul_div, ge_iff_le, le_div_iff₀ hl3]
            exact mul_le_mul_of_nonneg_left hg3 hlκ
          nlinarith
        nlinarith [mul_le_mul_of_nonneg_left hci ha]
    _ = log ((κ ^ k)⁻¹ * ∏ i ∈ range k, 2 * cosh (c i)) := hlog.symm
    _ ≤ log x := log_le_log hprod hx

/-- **The sharp form of the chain bound.** If every `c_i ≥ c`, then
`2 cosh Σ_{i<k} c_i ≥ (1 + e^{-2c})^{-k} ∏_{i<k} 2 cosh c_i`, because
`2 cosh c_i = e^{c_i}(1 + e^{-2c_i})` and `2 cosh s ≥ e^s`. -/
theorem prod_two_cosh_le {c : ℕ → ℝ} {k : ℕ} {c₀ : ℝ} (h : ∀ i, c₀ ≤ c i) :
    ((1 + exp (-2 * c₀)) ^ k)⁻¹ * ∏ i ∈ range k, 2 * cosh (c i) ≤
      2 * cosh (∑ i ∈ range k, c i) := by
  have hpos : 0 < (1 + exp (-2 * c₀)) ^ k := by positivity
  rw [inv_mul_le_iff₀ hpos]
  calc ∏ i ∈ range k, 2 * cosh (c i)
      ≤ ∏ i ∈ range k, (1 + exp (-2 * c₀)) * exp (c i) := by
        refine prod_le_prod₀ (fun i _ => by positivity) fun i _ => ?_
        have h1 : 2 * cosh (c i) = (1 + exp (-2 * c i)) * exp (c i) := by
          rw [cosh_eq, add_mul, one_mul, ← exp_add]; ring_nf
        rw [h1]
        refine mul_le_mul_of_nonneg_right ?_ (exp_pos _).le
        have : exp (-2 * c i) ≤ exp (-2 * c₀) := exp_le_exp.mpr (by linarith [h i])
        linarith
    _ = (1 + exp (-2 * c₀)) ^ k * exp (∑ i ∈ range k, c i) := by
        rw [prod_mul_distrib, prod_const, card_range, exp_sum]
    _ ≤ (1 + exp (-2 * c₀)) ^ k * (2 * cosh (∑ i ∈ range k, c i)) :=
        mul_le_mul_of_nonneg_left (exp_le_two_cosh _) hpos.le

/-! ### The sharp constant at `c₀ = arcosh(3/2)` -/

open scoped goldenRatio

lemma sqrt_five_div_four : √(5 / 4 : ℝ) = √5 / 2 := by
  rw [sqrt_div' _ (by norm_num : (0 : ℝ) ≤ 4), show (4 : ℝ) = 2 ^ 2 by norm_num,
    sqrt_sq (by norm_num)]

/-- `exp(arcosh(3/2)) = φ²`: the distance `c₀` between neighbouring holes with `2 cosh c₀ = 3` is
`2 log φ`. -/
theorem exp_arcosh_three_halves : exp (arcosh (3 / 2)) = φ ^ 2 := by
  rw [exp_arcosh (by norm_num), goldenRatio_sq, goldenRatio,
    show (3 / 2 : ℝ) ^ 2 - 1 = 5 / 4 by norm_num, sqrt_five_div_four]
  ring

lemma goldenRatio_pow_mul_goldenConj_pow (n : ℕ) : φ ^ n * ψ ^ n = (-1) ^ n := by
  rw [← mul_pow, goldenRatio_mul_goldenConj]

/-- `exp(j c₀) = φ^{2j}` at `c₀ = arcosh(3/2)`. -/
lemma exp_mul_arcosh_three_halves (j : ℕ) : exp (j * arcosh (3 / 2)) = φ ^ (2 * j) := by
  rw [exp_nat_mul, exp_arcosh_three_halves, ← pow_mul]

/-- `exp(-j c₀) = ψ^{2j}` at `c₀ = arcosh(3/2)`. -/
lemma exp_neg_mul_arcosh_three_halves (j : ℕ) :
    exp (-(j * arcosh (3 / 2))) = ψ ^ (2 * j) := by
  rw [exp_neg, exp_mul_arcosh_three_halves]
  have h := goldenRatio_pow_mul_goldenConj_pow (2 * j)
  rw [pow_mul (-1 : ℝ), neg_one_sq, one_pow] at h
  exact inv_eq_of_mul_eq_one_right h

/-- **`2 cosh(j c₀)` is a Lucas number**: `2 cosh(j arcosh(3/2)) = φ^{2j} + ψ^{2j} =
2F_{2j+1} - F_{2j} = L_{2j}`. -/
theorem two_cosh_mul_arcosh_three_halves (j : ℕ) :
    2 * cosh (j * arcosh (3 / 2)) = 2 * Nat.fib (2 * j + 1) - Nat.fib (2 * j) := by
  rw [cosh_eq, exp_mul_arcosh_three_halves, exp_neg_mul_arcosh_three_halves, coe_fib_eq,
    coe_fib_eq]
  have h5 : √5 ≠ 0 := by positivity
  field_simp
  rw [pow_succ, pow_succ]
  have hφ : 2 * φ - 1 = √5 := by rw [goldenRatio]; ring
  have hψ : 2 * ψ - 1 = -√5 := by rw [goldenConj]; ring
  linear_combination (φ ^ (2 * j)) * hφ - (ψ ^ (2 * j)) * hψ

/-- `sinh(j c₀) / sinh c₀ = F_{2j}` at `c₀ = arcosh(3/2)`: so `3 F_{2j} = 3 sinh(j c₀)/sinh c₀`,
the total `Hom` from `𝒪` along the straight chain of the double plane. -/
theorem sinh_mul_arcosh_three_halves_div (j : ℕ) :
    sinh (j * arcosh (3 / 2)) / sinh (arcosh (3 / 2)) = Nat.fib (2 * j) := by
  have hs : sinh (arcosh (3 / 2)) = √5 / 2 := by
    rw [sinh_arcosh (by norm_num), show (3 / 2 : ℝ) ^ 2 - 1 = 5 / 4 by norm_num,
      sqrt_five_div_four]
  rw [hs, sinh_eq, exp_mul_arcosh_three_halves, exp_neg_mul_arcosh_three_halves, coe_fib_eq]
  have h5 : √5 ≠ 0 := by positivity
  field_simp

/-- `3/φ² = 1 + φ^{-4}`, and this is `1 + exp(-2c₀)`: the sharp constant `κ` of the chain bound
at `c₀ = arcosh(3/2)`. -/
theorem three_div_goldenRatio_sq :
    3 / φ ^ 2 = 1 + (φ ^ 4)⁻¹ ∧ 1 + exp (-2 * arcosh (3 / 2)) = 1 + (φ ^ 4)⁻¹ := by
  have hφ : φ ≠ 0 := goldenRatio_ne_zero
  refine ⟨?_, ?_⟩
  · have hinv : (φ ^ 2)⁻¹ = ψ ^ 2 := by
      refine inv_eq_of_mul_eq_one_right ?_
      rw [← mul_pow, goldenRatio_mul_goldenConj, neg_one_sq]
    rw [div_eq_mul_inv, hinv, show φ ^ 4 = (φ ^ 2) ^ 2 by ring, ← inv_pow, hinv]
    linear_combination (-(ψ ^ 2 + ψ - 1)) * goldenConj_sq
  · rw [show -2 * arcosh (3 / 2) = -(2 * arcosh (3 / 2)) by ring, exp_neg,
      show 2 * arcosh (3 / 2) = ((2 : ℕ) : ℝ) * arcosh (3 / 2) by norm_num, exp_nat_mul,
      exp_arcosh_three_halves, ← pow_mul]

end Real

namespace Quiver.Kronecker

/-- `F_{n+4} = 3F_{n+2} - F_n`. -/
lemma fib_add_four (n : ℕ) : (Nat.fib (n + 4) : ℤ) = 3 * Nat.fib (n + 2) - Nat.fib n := by
  have h1 : Nat.fib (n + 2) = Nat.fib n + Nat.fib (n + 1) := Nat.fib_add_two
  have h2 : Nat.fib (n + 3) = Nat.fib (n + 1) + Nat.fib (n + 2) := Nat.fib_add_two
  have h3 : Nat.fib (n + 4) = Nat.fib (n + 2) + Nat.fib (n + 3) := Nat.fib_add_two
  rw [h3, h2, h1]; push_cast; ring

/-- The chain numbers of `g = 3` are the Fibonacci numbers of even index: `u₃(m) = F_{2m}`. -/
theorem u_three_eq_fib (m : ℕ) : u 3 m = Nat.fib (2 * m) := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    match m, ih with
    | 0, _ => simp
    | 1, _ => simp [Nat.fib_two]
    | m + 2, ih =>
      have h := u_add_one 3 ((m : ℤ) + 1)
      rw [show ((m : ℤ) + 1 + 1) = ((m + 2 : ℕ) : ℤ) by push_cast; ring,
        show ((m : ℤ) + 1 - 1) = (m : ℕ) by ring, show ((m : ℤ) + 1) = ((m + 1 : ℕ) : ℤ) by
          push_cast; ring, ih m (by omega), ih (m + 1) (by omega)] at h
      rw [h, show 2 * (m + 2) = 2 * m + 4 by ring, fib_add_four, show 2 * (m + 1) = 2 * m + 2 by
        ring]

end Quiver.Kronecker
