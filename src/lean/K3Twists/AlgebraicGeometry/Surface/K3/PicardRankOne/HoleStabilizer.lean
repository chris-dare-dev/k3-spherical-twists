/-
Copyright (c) 2026 Chris Dare. All rights reserved.
Released under the MIT license.
-/
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Data.Int.GCD
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.LinearCombination

/-!
# The stabilizer of a hole in `Γ₀⁺(d)`

Let `δ = (r, c, s)`, `r > 0`, be a root of the Picard-rank-one Mukai lattice of degree `2d`, so
`rs = dc² + 1`; then `gcd(r, d) = 1`. Its hole is `z = c/r + i/(r√d)`, with `|z|² = s/(dr)`. A
real matrix `[[A, B], [C, D]]` of determinant one fixes `z` exactly when `D - A = -2Cc/r` and
`B = -Cs/(dr)`, and then `(A + D)²/4 + C²/(dr²) = 1` (`trace_sq_add_of_fixes_hole`). The Fricke
group `Γ₀⁺(d)` is `Γ₀(d)` together with the coset of the Fricke involution, and the fixed-point
equation becomes, for integers:

* in `Γ₀(d)`, with `C = dk` and `t = A + D`: `t²r² + 4dk² = 4r²`
  (`gamma0_fixed_point_solutions`). The solutions are `t = ±2, k = 0` (the identity), `t = 0` only
  for `d = 1`, and `t = ±1` only for `d = 3` with `2k = ±r`; then the other entries are
  `B = ∓s/2` and `A = (±1 ± 3c)/2`, integral exactly when `r` and `s` are even, and then `c` is
  odd (`odd_of_even_of_even`);
* in the Fricke coset, with matrices `(1/√d)[[da, b], [dc', de]]`, `dae - bc' = 1` and `u = a + e`:
  `du²r² + 4c'² = 4r²` (`fricke_fixed_point_solutions`). The solutions are `u = 0, c' = ±r` (the
  involution), `u = ±1` only for `d = 3` with `2c' = ±r` or for `d = 4` with `c' = 0` (where
  `2a = ±1` has no integral solution), and `u = ±2, c' = 0` only for `d = 1`, where this coset is
  `Γ₀(1)` itself.

So the stabilizer of a hole in `Γ₀⁺(d)` is the involution alone, except for `d = 3` and `r`, `s`
even, where it is cyclic of order six (Fan–Lai, arXiv:2302.12663, Lemma 4.5). The lattice form,
with isometries of the Mukai lattice acting by `±1` on the discriminant group, is not stated here.
-/

namespace AlgebraicGeometry.K3.PicardRankOne

/-- **The fixed-point equation of a hole.** If `[[A, B], [C, D]]` has determinant one and fixes
the hole of `(r, c, s)` with `rs = dc² + 1`, that is `D - A = -2Cc/r` and `B = -Cs/(dr)`, then
`(A + D)²/4 + C²/(dr²) = 1`. -/
theorem trace_sq_add_of_fixes_hole {d r c s A B C D : ℝ} (hd : d ≠ 0) (hr : r ≠ 0)
    (hδ : r * s = d * c ^ 2 + 1) (hdet : A * D - B * C = 1) (h1 : D - A = -2 * C * c / r)
    (h2 : B = -C * s / (d * r)) : (A + D) ^ 2 / 4 + C ^ 2 / (d * r ^ 2) = 1 := by
  have e : (A + D) ^ 2 = (D - A) ^ 2 + 4 * (A * D) := by ring
  rw [show A * D = 1 + B * C by linarith, h1, h2] at e
  rw [e]
  field_simp
  linear_combination (-4 * C ^ 2) * hδ

/-- `a² ≠ p b²` for a prime `p` and `b ≠ 0`: `√p` is irrational. -/
lemma sq_ne_prime_mul_sq {p : ℕ} (hp : p.Prime) {a b : ℤ} (hb : b ≠ 0) :
    a ^ 2 ≠ p * b ^ 2 := by
  intro h
  apply hp.irrational_sqrt
  refine ⟨(|a| / |b| : ℚ), ?_⟩
  have hb' : (0 : ℝ) < |(b : ℝ)| := by positivity
  have hx : ((|a| / |b| : ℚ) : ℝ) = |(a : ℝ)| / |(b : ℝ)| := by push_cast; rfl
  rw [hx, eq_comm, Real.sqrt_eq_iff_mul_self_eq (by positivity) (by positivity)]
  have h' : ((a : ℝ)) ^ 2 = p * (b : ℝ) ^ 2 := by exact_mod_cast h
  field_simp
  rw [sq_abs, sq_abs, h']

/-- A root `(r, c, s)` has `gcd(r, d) = 1`. -/
lemma isCoprime_of_root {d r c s : ℤ} (hδ : r * s = d * c ^ 2 + 1) : IsCoprime r d :=
  ⟨s, -c ^ 2, by linear_combination hδ⟩

/-- A positive divisor of `n r²` with `gcd(r, d) = 1` divides `n`. -/
lemma dvd_of_dvd_mul_sq {d n r : ℤ} (hcop : IsCoprime r d) (h : d ∣ n * r ^ 2) : d ∣ n :=
  (IsCoprime.pow_left hcop).symm.dvd_of_dvd_mul_right h

/-- **The stabilizer of a hole in `Γ₀(d)`.** For `d ≥ 1`, a root `(r, c, s)` with `r > 0` and
integers `t`, `k` with `t²r² + 4dk² = 4r²`: either `t = ±2` and `k = 0`, or `t = 0`, `d = 1` and
`k = ±r`, or `t = ±1`, `d = 3` and `2k = ±r`. -/
theorem gamma0_fixed_point_solutions {d r c s t k : ℤ} (hd : 1 ≤ d) (hr : 0 < r)
    (hδ : r * s = d * c ^ 2 + 1) (h : t ^ 2 * r ^ 2 + 4 * d * k ^ 2 = 4 * r ^ 2) :
    ((t = 2 ∨ t = -2) ∧ k = 0) ∨ (t = 0 ∧ d = 1 ∧ (k = r ∨ k = -r)) ∨
      ((t = 1 ∨ t = -1) ∧ d = 3 ∧ (2 * k = r ∨ 2 * k = -r)) := by
  have hcop := isCoprime_of_root hδ
  have hr2 : 0 < r ^ 2 := by positivity
  have ht : t ^ 2 ≤ 4 := by
    by_contra h'
    push Not at h'
    nlinarith [sq_nonneg k, mul_lt_mul_of_pos_right h' hr2]
  have ht2 : -2 ≤ t ∧ t ≤ 2 := by constructor <;> nlinarith
  obtain ⟨ht1, ht2⟩ := ht2
  interval_cases t
  · left; refine ⟨Or.inr rfl, ?_⟩
    have : d * k ^ 2 = 0 := by linarith
    exact pow_eq_zero_iff two_ne_zero |>.mp ((mul_eq_zero.mp this).resolve_left (by omega))
  · -- `4dk² = 3r²`: `d ∣ 3`, and `d = 1` is irrational
    right; right
    have h3 : 4 * d * k ^ 2 = 3 * r ^ 2 := by linarith
    have hd3 : d ∣ 3 := dvd_of_dvd_mul_sq hcop ⟨4 * k ^ 2, by linear_combination -h3⟩
    have hdle : d ≤ 3 := Int.le_of_dvd (by norm_num) hd3
    interval_cases d
    · exact absurd (show (2 * k) ^ 2 = ((3 : ℕ) : ℤ) * r ^ 2 by push_cast; linarith)
        (sq_ne_prime_mul_sq Nat.prime_three hr.ne')
    · exact absurd hd3 (by norm_num)
    · refine ⟨Or.inr rfl, rfl, ?_⟩
      have : (2 * k) ^ 2 = r ^ 2 := by linarith
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp this with h' | h'
      · exact Or.inl h'
      · exact Or.inr h'
  · -- `dk² = r²`: `d ∣ 1`
    right; left
    have h1 : d * k ^ 2 = r ^ 2 := by linarith
    have hd1 : d ∣ 1 := dvd_of_dvd_mul_sq hcop ⟨k ^ 2, by linear_combination -h1⟩
    have hd1' : d = 1 := by
      have := Int.le_of_dvd (by norm_num) hd1
      omega
    subst hd1'
    refine ⟨rfl, rfl, ?_⟩
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp (by linarith : k ^ 2 = r ^ 2) with h' | h'
    · exact Or.inl h'
    · exact Or.inr h'
  · right; right
    have h3 : 4 * d * k ^ 2 = 3 * r ^ 2 := by linarith
    have hd3 : d ∣ 3 := dvd_of_dvd_mul_sq hcop ⟨4 * k ^ 2, by linear_combination -h3⟩
    have hdle : d ≤ 3 := Int.le_of_dvd (by norm_num) hd3
    interval_cases d
    · exact absurd (show (2 * k) ^ 2 = ((3 : ℕ) : ℤ) * r ^ 2 by push_cast; linarith)
        (sq_ne_prime_mul_sq Nat.prime_three hr.ne')
    · exact absurd hd3 (by norm_num)
    · refine ⟨Or.inl rfl, rfl, ?_⟩
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp (by linarith : (2 * k) ^ 2 = r ^ 2) with h' | h'
      · exact Or.inl h'
      · exact Or.inr h'
  · left; refine ⟨Or.inl rfl, ?_⟩
    have : d * k ^ 2 = 0 := by linarith
    exact pow_eq_zero_iff two_ne_zero |>.mp ((mul_eq_zero.mp this).resolve_left (by omega))

/-- In degree six, a root `(r, c, s)` with `r` and `s` even has `c` odd, so the entries
`A = (±1 ± 3c)/2` of the elements of order three are integral. -/
lemma odd_of_even_of_even {r c s : ℤ} (hδ : r * s = 3 * c ^ 2 + 1) (hr : Even r) (hs : Even s) :
    Odd c := by
  by_contra hc
  rw [Int.not_odd_iff_even] at hc
  obtain ⟨r', rfl⟩ := hr
  obtain ⟨s', rfl⟩ := hs
  obtain ⟨c', rfl⟩ := hc
  have h2 : (2 : ℤ) ∣ 1 := ⟨2 * r' * s' - 6 * c' ^ 2, by linear_combination -hδ⟩
  norm_num at h2

/-- **The stabilizer of a hole in the Fricke coset.** For `d ≥ 1`, a root `(r, c, s)` with `r > 0`
and integers `u`, `c'` with `du²r² + 4c'² = 4r²`: either `u = 0` and `c' = ±r` (the involution),
or `u = ±1` and (`d = 3`, `2c' = ±r`, or `d = 4`, `c' = 0`), or `u = ±2`, `d = 1` and `c' = 0`. -/
theorem fricke_fixed_point_solutions {d r u c' : ℤ} (hd : 1 ≤ d) (hr : 0 < r)
    (h : d * u ^ 2 * r ^ 2 + 4 * c' ^ 2 = 4 * r ^ 2) :
    (u = 0 ∧ (c' = r ∨ c' = -r)) ∨
      ((u = 1 ∨ u = -1) ∧ ((d = 3 ∧ (2 * c' = r ∨ 2 * c' = -r)) ∨ (d = 4 ∧ c' = 0))) ∨
      ((u = 2 ∨ u = -2) ∧ d = 1 ∧ c' = 0) := by
  have hr2 : 0 < r ^ 2 := by positivity
  have hu : u ^ 2 ≤ 4 := by
    by_contra h'
    push Not at h'
    nlinarith [sq_nonneg c', mul_le_mul_of_nonneg_right (show (1 : ℤ) * u ^ 2 ≤ d * u ^ 2 by
      nlinarith [sq_nonneg u]) hr2.le]
  have hu2 : -2 ≤ u ∧ u ≤ 2 := by constructor <;> nlinarith
  obtain ⟨hu1, hu2⟩ := hu2
  have hc0 : ∀ e : ℤ, e * r ^ 2 + 4 * c' ^ 2 = 4 * r ^ 2 → 4 ≤ e → e = 4 ∧ c' = 0 := by
    intro e he he4
    have : (e - 4) * r ^ 2 + 4 * c' ^ 2 = 0 := by linarith
    have h1 : 0 ≤ (e - 4) * r ^ 2 := mul_nonneg (by linarith) hr2.le
    have h2 : 0 ≤ 4 * c' ^ 2 := by positivity
    have h3 : (e - 4) * r ^ 2 = 0 := by linarith
    refine ⟨by nlinarith, ?_⟩
    have : c' ^ 2 = 0 := by linarith
    exact pow_eq_zero_iff two_ne_zero |>.mp this
  interval_cases u
  · obtain ⟨h4, hc⟩ := hc0 (4 * d) (by linarith) (by linarith)
    exact Or.inr (Or.inr ⟨Or.inr rfl, by linarith, hc⟩)
  · -- `4c'² = (4 - d) r²`
    right; left
    refine ⟨Or.inr rfl, ?_⟩
    have h' : 4 * c' ^ 2 = (4 - d) * r ^ 2 := by linarith
    have hd4 : d ≤ 4 := by nlinarith [sq_nonneg c']
    interval_cases d
    · exact absurd (show (2 * c') ^ 2 = ((3 : ℕ) : ℤ) * r ^ 2 by push_cast; linarith)
        (sq_ne_prime_mul_sq Nat.prime_three hr.ne')
    · have hc : c' ≠ 0 := by rintro rfl; nlinarith
      exact absurd (show r ^ 2 = ((2 : ℕ) : ℤ) * c' ^ 2 by push_cast; linarith)
        (sq_ne_prime_mul_sq Nat.prime_two hc)
    · refine Or.inl ⟨rfl, ?_⟩
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp (show (2 * c') ^ 2 = r ^ 2 by linarith) with h'' | h''
      · exact Or.inl h''
      · exact Or.inr h''
    · exact Or.inr ⟨rfl, pow_eq_zero_iff two_ne_zero |>.mp (by linarith)⟩
  · left
    refine ⟨rfl, ?_⟩
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp (show c' ^ 2 = r ^ 2 by linarith) with h'' | h''
    · exact Or.inl h''
    · exact Or.inr h''
  · right; left
    refine ⟨Or.inl rfl, ?_⟩
    have h' : 4 * c' ^ 2 = (4 - d) * r ^ 2 := by linarith
    have hd4 : d ≤ 4 := by nlinarith [sq_nonneg c']
    interval_cases d
    · exact absurd (show (2 * c') ^ 2 = ((3 : ℕ) : ℤ) * r ^ 2 by push_cast; linarith)
        (sq_ne_prime_mul_sq Nat.prime_three hr.ne')
    · have hc : c' ≠ 0 := by rintro rfl; nlinarith
      exact absurd (show r ^ 2 = ((2 : ℕ) : ℤ) * c' ^ 2 by push_cast; linarith)
        (sq_ne_prime_mul_sq Nat.prime_two hc)
    · refine Or.inl ⟨rfl, ?_⟩
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp (show (2 * c') ^ 2 = r ^ 2 by linarith) with h'' | h''
      · exact Or.inl h''
      · exact Or.inr h''
    · exact Or.inr ⟨rfl, pow_eq_zero_iff two_ne_zero |>.mp (by linarith)⟩
  · obtain ⟨h4, hc⟩ := hc0 (4 * d) (by linarith) (by linarith)
    exact Or.inr (Or.inr ⟨Or.inl rfl, by linarith, hc⟩)

end AlgebraicGeometry.K3.PicardRankOne
