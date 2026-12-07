/-
Copyright (c) 2026 Chris Dare. All rights reserved.
Released under the MIT license.
-/
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Int.Interval
import K3Twists.Algebra.BigOperators.RealCorners

/-!
# Sequences with slopes separated by a grid

Let `a > 0`, `h ∈ ℕ`, and `u : ℤ → ℝ` with slopes `d_j = u(j + 1) - u(j)` in `[-h a, h a]`. Call
the numbers `(2c - h) a`, `c ∈ ℤ`, the *grid*. Suppose that

* consecutive slopes are separated by a point of the grid: `d_{j-1} ≤ (2c - h) a ≤ d_j`, and
* `|u(i + j) - |j| h a| ≤ u(i)` for all integers `i` and `j`.

Then (`RealCorners.exists_eq_add_sum_abs_of_grid`):

* the slopes are eventually extreme: `u(j + 1) = u(j) + h a` and `u(-j - 1) = u(-j) + h a` for
  every integer `j > u(0)/a`;
* `u(k) = b + a ∑_{i<h} |k - ξ_i|` for all `k`, with `b ≥ 0` and `a ∑_i |ξ_i| ≤ u(0)`.

This is the arithmetic of the mass of the powers `T_A^k F` of a spherical twist: the grid
condition comes from the ranks of the two twist triangles at `T_A^k F`, and the second condition
is the twist estimate.

For two such functions, with corners bounded by `u(0)/a`, the quotients converge uniformly
(`RealCorners.tendstoUniformly_div_of_eq_add_sum_abs`): if `u_n = b_n + a_n ∑_i |k - ξ_{n,i}|`
converges pointwise to a positive `u = b + a ∑_i |k - ξ_i|` with `a_n → a > 0`, then
`u_n(k)/u(k) → 1` uniformly in `k ∈ ℤ`, since beyond the corners both are affine in `k` with
slopes `h a_n` and `h a`.
-/

open Filter Topology

namespace RealCorners

/-! ### The grid -/

section Grid

variable {u : ℤ → ℝ} {a : ℝ} {h : ℕ}

/-- The slopes of a sequence with grid-separated slopes are nondecreasing. -/
lemma monotone_slope_of_grid
    (hgrid : ∀ j : ℤ, ∃ c : ℤ, u j - u (j - 1) ≤ (2 * c - h) * a ∧
        (2 * c - h) * a ≤ u (j + 1) - u j) :
    Monotone fun j : ℤ => u (j + 1) - u j := by
  refine monotone_int_of_le_succ fun j => ?_
  obtain ⟨c, h1, h2⟩ := hgrid (j + 1)
  simp only [add_sub_cancel_right] at h1
  linarith

/-- `u(j) - u(0)` is the sum of the first `j` slopes. -/
lemma sub_eq_sum_slope (u : ℤ → ℝ) (j : ℕ) :
    u j - u 0 = ∑ i ∈ Finset.range j, (u (i + 1) - u i) := by
  induction j with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ← ih]
    push_cast
    ring

/-- **Eventually extreme slopes, to the right.** Under the grid condition and the estimate
`u(j) ≥ j h a - u(0)`, every slope `u(j + 1) - u(j)` with `j > u(0)/a` equals `h a`. -/
lemma slope_eq_of_lt (ha : 0 < a)
    (hgrid : ∀ j : ℤ, ∃ c : ℤ, u j - u (j - 1) ≤ (2 * c - h) * a ∧
        (2 * c - h) * a ≤ u (j + 1) - u j)
    (hslope : ∀ j, u (j + 1) - u j ≤ h * a) (hlow : ∀ j : ℕ, j * h * a - u 0 ≤ u j)
    {j : ℕ} (hj : u 0 / a < j) : u (j + 1) - u j = h * a := by
  refine le_antisymm (hslope j) (not_lt.1 fun hlt => ?_)
  obtain ⟨c, h1, h2⟩ := hgrid j
  -- the grid point below `d_j < h a` is at most `(h - 2) a`
  have hc : (2 * c - h : ℝ) ≤ h - 2 := by
    have : (2 * c - h : ℝ) < h := by nlinarith
    have : 2 * c - (h : ℤ) < h := by exact_mod_cast this
    have : 2 * c - (h : ℤ) ≤ h - 2 := by omega
    exact_mod_cast this
  have hmono := monotone_slope_of_grid hgrid
  have hle : ∀ i ∈ Finset.range j, u ((i : ℕ) + 1) - u i ≤ (h - 2) * a := by
    intro i hi
    have hij : (i : ℤ) ≤ j - 1 := by have := Finset.mem_range.1 hi; omega
    have := hmono hij
    simp only [sub_add_cancel] at this
    calc u ((i : ℕ) + 1) - u i = u ((i : ℤ) + 1) - u i := by ring_nf
      _ ≤ u j - u (j - 1) := this
      _ ≤ (2 * c - h) * a := h1
      _ ≤ (h - 2) * a := mul_le_mul_of_nonneg_right hc ha.le
  have hsum := Finset.sum_le_sum hle
  rw [← sub_eq_sum_slope, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hsum
  have := hlow j
  have hj' : u 0 < j * a := by rwa [div_lt_iff₀ ha] at hj
  nlinarith

end Grid

/-- **The exact formula from the grid.** Let `a > 0` and `u : ℤ → ℝ` with slopes in
`[-h a, h a]`, consecutive slopes separated by a point of the grid `(2c - h) a`, and
`|u(i + j) - |j| h a| ≤ u(i)` for all `i, j`. Then the slopes beyond `±u(0)/a` are `±h a`, and
`u(k) = b + a ∑_{i<h} |k - ξ_i|` for reals `ξ_i` and `b ≥ 0` with `a ∑_i |ξ_i| ≤ u(0)`. -/
theorem exists_eq_add_sum_abs_of_grid (u : ℤ → ℝ) {a : ℝ} (ha : 0 < a) (h : ℕ)
    (hgrid : ∀ j : ℤ, ∃ c : ℤ, u j - u (j - 1) ≤ (2 * c - h) * a ∧
        (2 * c - h) * a ≤ u (j + 1) - u j)
    (hslope : ∀ j, |u (j + 1) - u j| ≤ h * a)
    (hest : ∀ i j : ℤ, |u (i + j) - |(j : ℝ)| * h * a| ≤ u i) :
    (∀ j : ℕ, u 0 / a < j → u (j + 1) = u j + h * a) ∧
      (∀ j : ℕ, u 0 / a < j → u (-j - 1) = u (-j) + h * a) ∧
      ∃ (ξ : ℕ → ℝ) (b : ℝ), 0 ≤ b ∧
        (∀ k : ℤ, u k = b + a * ∑ i ∈ Finset.range h, |(k : ℝ) - ξ i|) ∧
        a * ∑ i ∈ Finset.range h, |ξ i| ≤ u 0 := by
  have hlow : ∀ (v : ℤ → ℝ), (∀ i j : ℤ, |v (i + j) - |(j : ℝ)| * h * a| ≤ v i) →
      ∀ j : ℕ, j * h * a - v 0 ≤ v j := by
    intro v hv j
    have := hv 0 j
    simp only [zero_add, Int.cast_natCast, Nat.abs_cast] at this
    linarith [(abs_le.1 this).1]
  -- the right side
  have hright : ∀ j : ℕ, u 0 / a < j → u (j + 1) = u j + h * a := by
    intro j hj
    have := slope_eq_of_lt ha hgrid (fun j => (abs_le.1 (hslope j)).2) (hlow u hest) hj
    linarith
  -- the left side, by reflection `k ↦ -k`
  set w : ℤ → ℝ := fun k => u (-k) with hw
  have hwgrid : ∀ j : ℤ, ∃ c : ℤ,
      w j - w (j - 1) ≤ (2 * c - h) * a ∧ (2 * c - h) * a ≤ w (j + 1) - w j := by
    intro j
    obtain ⟨c, h1, h2⟩ := hgrid (-j)
    refine ⟨h - c, ?_, ?_⟩
    · simp only [hw]
      rw [show -(j - 1) = -j + 1 by ring]
      push_cast
      linarith
    · simp only [hw]
      rw [show -(j + 1) = -j - 1 by ring]
      push_cast
      linarith
  have hwest : ∀ i j : ℤ, |w (i + j) - |(j : ℝ)| * h * a| ≤ w i := by
    intro i j
    have := hest (-i) (-j)
    simp only [hw, neg_add, Int.cast_neg, abs_neg] at this ⊢
    exact this
  have hwslope : ∀ j, w (j + 1) - w j ≤ h * a := by
    intro j
    have := hslope (-j - 1)
    rw [abs_le] at this
    simp only [hw, neg_add, sub_add_cancel] at this ⊢
    have e : -j + -1 = -j - 1 := by ring
    rw [e]
    linarith [this.1]
  have hleft : ∀ j : ℕ, u 0 / a < j → u (-j - 1) = u (-j) + h * a := by
    intro j hj
    have := slope_eq_of_lt (u := w) ha hwgrid hwslope (hlow w hwest) (by simpa [hw] using hj)
    simp only [hw, neg_add] at this
    have e : -(j : ℤ) + -1 = -j - 1 := by ring
    rw [e] at this
    linarith
  refine ⟨hright, hleft, ?_⟩
  -- the corners
  obtain ⟨N, hN⟩ : ∃ N : ℕ, u 0 / a < N := exists_nat_gt _
  set t : ℤ → ℝ := fun k => (u (k + 1) - u k) / a + h with ht
  have hinc : ∀ k, u (k + 1) - u k = a * (t k - h) := by
    intro k; simp only [ht]; field_simp; ring
  have htmono : Monotone t := by
    intro i j hij
    have := monotone_slope_of_grid hgrid hij
    simp only [ht]
    gcongr
  have hlo : ∃ K, ∀ k ≤ K, t k = 0 := by
    refine ⟨-N - 1, fun k hk => ?_⟩
    obtain ⟨m, hm⟩ : ∃ m : ℕ, k = -m - 1 := ⟨(-k - 1).toNat, by omega⟩
    have hmN : u 0 / a < m := lt_of_lt_of_le hN (by exact_mod_cast (by omega : N ≤ m))
    have := hleft m hmN
    simp only [ht, hm, sub_add_cancel]
    rw [this]; field_simp; ring
  have hhi : ∃ K, ∀ k, K ≤ k → t k = 2 * h := by
    refine ⟨N, fun k hk => ?_⟩
    obtain ⟨m, rfl⟩ : ∃ m : ℕ, k = m := ⟨k.toNat, by omega⟩
    have hmN : u 0 / a < m := lt_of_lt_of_le hN (by exact_mod_cast (by omega : N ≤ m))
    have := hright m hmN
    simp only [ht]
    rw [this]; field_simp; ring
  have hgrid' : ∀ k, ∃ j : ℤ, t k ≤ 2 * j ∧ (2 * j : ℝ) ≤ t (k + 1) := by
    intro k
    obtain ⟨c, h1, h2⟩ := hgrid (k + 1)
    simp only [add_sub_cancel_right] at h1
    refine ⟨c, ?_, ?_⟩
    · simp only [ht]
      rw [div_add' _ _ _ ha.ne', div_le_iff₀ ha]
      linarith
    · simp only [ht]
      rw [div_add' _ _ _ ha.ne', le_div_iff₀ ha]
      linarith
  obtain ⟨ξ, b, hfb⟩ := exists_eq_add_sum_abs u a h t hinc htmono hlo hhi hgrid'
  -- `b ≥ 0`, from `u(J) + u(-J) ≥ 2 J h a` beyond the corners
  obtain ⟨J, hJ⟩ : ∃ J : ℕ, ∑ i ∈ Finset.range h, |ξ i| < J := exists_nat_gt _
  have hξJ : ∀ i ∈ Finset.range h, |ξ i| < J := fun i hi =>
    lt_of_le_of_lt (Finset.single_le_sum (fun j _ => abs_nonneg (ξ j)) hi) hJ
  have hsumJ : ∑ i ∈ Finset.range h, (|((J : ℤ) : ℝ) - ξ i| + |((-J : ℤ) : ℝ) - ξ i|) =
      h * (2 * J) := by
    rw [Finset.sum_congr rfl (g := fun _ => (2 * J : ℝ)), Finset.sum_const, Finset.card_range,
      nsmul_eq_mul]
    intro i hi
    have := abs_lt.1 (hξJ i hi)
    push_cast
    rw [abs_of_pos (by linarith), abs_of_neg (by linarith)]
    ring
  have hJest := hest (-J) (2 * J)
  rw [show (-(J : ℤ)) + 2 * J = J by ring, abs_le] at hJest
  have hb : 0 ≤ b := by
    have e1 := hfb J
    have e2 := hfb (-J)
    have : u J + u (-J) = 2 * b + a * (h * (2 * J)) := by
      rw [e1, e2, ← hsumJ, Finset.sum_add_distrib]; ring
    push_cast at hJest
    rw [abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2 * J)] at hJest
    nlinarith [hJest.1]
  refine ⟨ξ, b, hb, hfb, ?_⟩
  have := hfb 0
  simp only [Int.cast_zero, zero_sub, abs_neg] at this
  linarith

/-! ### Uniform convergence of quotients -/

/-- **A mediant bound.** For `Q, β > 0` and `x ≥ 0`, the quotient `(P + x α)/(Q + x β)` is within
`max (|P - Q|/Q) (|α - β|/β)` of `1`. -/
lemma abs_div_sub_one_le_max {P Q α β x : ℝ} (hQ : 0 < Q) (hβ : 0 < β) (hx : 0 ≤ x) :
    |(P + x * α) / (Q + x * β) - 1| ≤ max (|P - Q| / Q) (|α - β| / β) := by
  have hden : 0 < Q + x * β := by positivity
  set M := max (|P - Q| / Q) (|α - β| / β)
  have h1 : |P - Q| ≤ M * Q := by
    rw [← div_le_iff₀ hQ]; exact le_max_left _ _
  have h2 : |α - β| ≤ M * β := by
    rw [← div_le_iff₀ hβ]; exact le_max_right _ _
  rw [div_sub_one hden.ne', abs_div, abs_of_pos hden, div_le_iff₀ hden]
  calc |P + x * α - (Q + x * β)| = |(P - Q) + x * (α - β)| := by ring_nf
    _ ≤ |P - Q| + x * |α - β| := by
        refine (abs_add_le _ _).trans ?_
        rw [abs_mul, abs_of_nonneg hx]
    _ ≤ M * Q + x * (M * β) := by gcongr
    _ = M * (Q + x * β) := by ring

/-- Beyond its corners, `b + a ∑_i |k - ξ_i|` is affine with slope `h a`. -/
lemma add_sum_abs_eq_of_le {h : ℕ} {a b : ℝ} {ξ : ℕ → ℝ} {J : ℝ}
    (hξ : ∀ i ∈ Finset.range h, |ξ i| ≤ J) {k : ℝ} (hk : J ≤ k) :
    b + a * ∑ i ∈ Finset.range h, |k - ξ i| =
      (b + a * ∑ i ∈ Finset.range h, |J - ξ i|) + h * a * (k - J) := by
  have : ∀ i ∈ Finset.range h, |k - ξ i| = |J - ξ i| + (k - J) := by
    intro i hi
    have := abs_le.1 (hξ i hi)
    rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]; ring
  rw [Finset.sum_congr rfl this, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range,
    nsmul_eq_mul]
  ring

/-- Before its corners, `b + a ∑_i |k - ξ_i|` is affine with slope `-h a`. -/
lemma add_sum_abs_eq_of_le_neg {h : ℕ} {a b : ℝ} {ξ : ℕ → ℝ} {J : ℝ}
    (hξ : ∀ i ∈ Finset.range h, |ξ i| ≤ J) {k : ℝ} (hk : k ≤ -J) :
    b + a * ∑ i ∈ Finset.range h, |k - ξ i| =
      (b + a * ∑ i ∈ Finset.range h, |-J - ξ i|) + h * a * (-J - k) := by
  have : ∀ i ∈ Finset.range h, |k - ξ i| = |-J - ξ i| + (-J - k) := by
    intro i hi
    have := abs_le.1 (hξ i hi)
    rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]; ring
  rw [Finset.sum_congr rfl this, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range,
    nsmul_eq_mul]
  ring

/-- **Uniform convergence of the quotients along a twist orbit.** Let
`u_n(k) = b_n + a_n ∑_{i<h} |k - ξ_{n,i}|` and `u(k) = b + a ∑_{i<h} |k - ξ_i|` with
`a_n, a > 0`, `b_n, b ≥ 0`, `a_n ∑_i |ξ_{n,i}| ≤ u_n(0)` and `a ∑_i |ξ_i| ≤ u(0)`. If
`a_n → a`, `u_n → u` pointwise, and `u` is positive, then `u_n(k)/u(k) → 1` uniformly in
`k ∈ ℤ`. -/
theorem tendstoUniformly_div_of_eq_add_sum_abs {h : ℕ} {a₀ b₀ : ℝ} {ξ₀ : ℕ → ℝ}
    {a b : ℕ → ℝ} {ξ : ℕ → ℕ → ℝ} {u : ℕ → ℤ → ℝ} {u₀ : ℤ → ℝ}
    (hu : ∀ n k, u n k = b n + a n * ∑ i ∈ Finset.range h, |(k : ℝ) - ξ n i|)
    (hu₀ : ∀ k, u₀ k = b₀ + a₀ * ∑ i ∈ Finset.range h, |(k : ℝ) - ξ₀ i|)
    (ha : ∀ n, 0 < a n) (ha₀ : 0 < a₀)
    (hξ : ∀ n, a n * ∑ i ∈ Finset.range h, |ξ n i| ≤ u n 0)
    (hξ₀ : a₀ * ∑ i ∈ Finset.range h, |ξ₀ i| ≤ u₀ 0)
    (hlim : Tendsto a atTop (𝓝 a₀)) (hconv : ∀ k, Tendsto (fun n => u n k) atTop (𝓝 (u₀ k)))
    (hpos : ∀ k, 0 < u₀ k) :
    TendstoUniformly (fun n k => u n k / u₀ k) (fun _ => (1 : ℝ)) atTop := by
  -- a common bound `J` for the corners
  set R := u₀ 0 / a₀ + 1
  have hratio : Tendsto (fun n => u n 0 / a n) atTop (𝓝 (u₀ 0 / a₀)) :=
    (hconv 0).div hlim ha₀.ne'
  have hev : ∀ᶠ n in atTop, u n 0 / a n < R :=
    hratio.eventually (gt_mem_nhds (by simp [R]))
  obtain ⟨J, hJ⟩ : ∃ J : ℕ, R < J := exists_nat_gt _
  have hcorner : ∀ {c : ℝ} {η : ℕ → ℝ} (hc : 0 < c) {B : ℝ},
      c * ∑ i ∈ Finset.range h, |η i| ≤ B → B / c ≤ R → ∀ i ∈ Finset.range h, |η i| ≤ J := by
    intro c η hc B hB hBR i hi
    have h1 : |η i| ≤ ∑ i ∈ Finset.range h, |η i| :=
      Finset.single_le_sum (fun j _ => abs_nonneg (η j)) hi
    have h2 : ∑ i ∈ Finset.range h, |η i| ≤ B / c := by rw [le_div_iff₀ hc]; linarith
    linarith
  have hJ₀ : ∀ i ∈ Finset.range h, |ξ₀ i| ≤ J :=
    hcorner ha₀ hξ₀ (by simp only [R]; linarith)
  have hJn : ∀ᶠ n in atTop, ∀ i ∈ Finset.range h, |ξ n i| ≤ J :=
    hev.mono fun n hn => hcorner (ha n) (hξ n) hn.le
  rw [Metric.tendstoUniformly_iff]
  intro ε hε
  -- the finitely many `|k| < J`, the two ends, and the slopes
  have hmid : ∀ᶠ n in atTop, ∀ k ∈ Finset.Ioo (-(J : ℤ)) J, dist 1 (u n k / u₀ k) < ε := by
    rw [Filter.eventually_all_finset]
    intro k _
    have := ((hconv k).div_const (u₀ k)).eventually (Metric.ball_mem_nhds _ hε)
    refine this.mono fun n hn => ?_
    rw [div_self (hpos k).ne'] at hn
    rwa [dist_comm]
  have hend : ∀ k : ℤ, ∀ᶠ n in atTop, |u n k / u₀ k - 1| < ε :=
    fun k => by
      have := ((hconv k).div_const (u₀ k)).eventually (Metric.ball_mem_nhds _ hε)
      rw [div_self (hpos k).ne'] at this
      exact this.mono fun n hn => by rwa [Real.dist_eq] at hn
  have hslope : ∀ᶠ n in atTop, |a n - a₀| / a₀ < ε := by
    have := (hlim.sub_const a₀).div_const a₀
    rw [sub_self, zero_div] at this
    have := this.eventually (Metric.ball_mem_nhds _ hε)
    exact this.mono fun n hn => by
      rw [Real.dist_eq, sub_zero, abs_div, abs_of_pos ha₀] at hn; exact hn
  filter_upwards [hmid, hend J, hend (-J), hslope, hJn] with n hn hJp hJm hsl hξn
  intro k
  rw [Real.dist_eq, abs_sub_comm]
  rcases le_or_gt k (-J) with hk | hk
  · -- `k ≤ -J`
    have hk' : (k : ℝ) ≤ -J := by exact_mod_cast hk
    rcases Nat.eq_zero_or_pos h with rfl | hh
    · simpa [hu, hu₀] using hJm
    have e₁ := add_sum_abs_eq_of_le_neg (b := b n) (a := a n) hξn hk'
    have e₀ := add_sum_abs_eq_of_le_neg (b := b₀) (a := a₀) hJ₀ hk'
    rw [hu, hu₀, e₁, e₀]
    have hP := hu n (-J); have hQ := hu₀ (-J)
    push_cast at hP hQ
    rw [← hP, ← hQ]
    have hβ : 0 < (h : ℝ) * a₀ := by positivity
    have hx : 0 ≤ -(J : ℝ) - k := by linarith
    have := abs_div_sub_one_le_max (P := u n (-J)) (α := h * a n) (hpos (-J)) hβ hx
    refine lt_of_le_of_lt (by convert this using 2; ring) (max_lt ?_ ?_)
    · rwa [← abs_of_pos (hpos (-J)), ← abs_div, abs_of_pos (hpos (-J)), sub_div,
        div_self (hpos (-J)).ne']
    · rw [← mul_sub, abs_mul, Nat.abs_cast, mul_div_mul_left _ _ (by positivity)]; exact hsl
  rcases lt_or_ge k J with hk2 | hk2
  · have := hn k (Finset.mem_Ioo.2 ⟨hk, hk2⟩)
    rwa [Real.dist_eq, abs_sub_comm] at this
  · -- `k ≥ J`
    have hk' : (J : ℝ) ≤ k := by exact_mod_cast hk2
    rcases Nat.eq_zero_or_pos h with rfl | hh
    · simpa [hu, hu₀] using hJp
    have e₁ := add_sum_abs_eq_of_le (b := b n) (a := a n) hξn hk'
    have e₀ := add_sum_abs_eq_of_le (b := b₀) (a := a₀) hJ₀ hk'
    rw [hu, hu₀, e₁, e₀]
    have hP := hu n J; have hQ := hu₀ J
    push_cast at hP hQ
    rw [← hP, ← hQ]
    have hβ : 0 < (h : ℝ) * a₀ := by positivity
    have hx : 0 ≤ (k : ℝ) - J := by linarith
    have := abs_div_sub_one_le_max (P := u n J) (α := h * a n) (hpos J) hβ hx
    refine lt_of_le_of_lt (by convert this using 2; ring) (max_lt ?_ ?_)
    · rwa [← abs_of_pos (hpos J), ← abs_div, abs_of_pos (hpos J), sub_div,
        div_self (hpos J).ne']
    · rw [← mul_sub, abs_mul, Nat.abs_cast, mul_div_mul_left _ _ (by positivity)]; exact hsl

end RealCorners
