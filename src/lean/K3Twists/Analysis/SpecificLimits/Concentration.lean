/-
Copyright (c) 2026 Chris Dare. All rights reserved.
Released under the MIT license.
-/
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Topology.Order.LiminfLimsup
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Concentration from a bound on exponential moments

For every `N` let finitely many weights `w N i ≥ 0` sit at positions `x N i ∈ ℝ`. Suppose the
exponential moments grow at most like `λ(s)ᴺ` and the total weight at least like `λ(0)ᴺ`, up to
polynomial factors:

  `Σᵢ w N i e^{s x N i} ≤ C(s) (1 + N)² λ(s)ᴺ` for real `s`,
  `Σᵢ w N i ≥ c λ(0)ᴺ / (1 + N)²`,

and that `log (λ(s)/λ(0)) ≤ s τ + K s²` for `|s| ≤ s₀`. Then the weights concentrate at `N τ`:
for every `ε > 0` the share of the total weight at positions with `|x/N - τ| ≥ ε` is at most
`C' e^{-c' N}` (`share_far_le_exp`).

The proof is the finite-sum Chernoff bound: a position with `x ≥ N(τ + ε)` has
`1 ≤ e^{s(x - N(τ + ε))}` for `s > 0`, and one with `x ≤ N(τ - ε)` has `1 ≤ e^{-s(x - N(τ - ε))}`;
summing and choosing `s` small against `K` gives the rate `e^{-sεN/2}`, and the polynomial factor
`(1 + N)⁴` costs half of it.

This is the analytic core of the concentration of the phases of the semistable factors of
`Φᴺ(E)` at the shifting number of a two-twist word, with `λ(s)` the spectral radius of the matrix
of one period at `q = eˢ`; the moment bounds themselves are statements about masses and are not
formalized.
-/

open Real Filter Topology Finset

/-- A polynomial factor is absorbed by half of an exponential rate:
`(1 + N)⁴ e^{-aN} ≤ B` for `a > 0`. -/
lemma exists_one_add_pow_mul_exp_neg_le {a : ℝ} (ha : 0 < a) :
    ∃ B : ℝ, ∀ N : ℕ, (1 + (N : ℝ)) ^ 4 * exp (-(a * N)) ≤ B := by
  have h0 := tendsto_pow_mul_exp_neg_atTop_nhds_zero 4
  have hlin : Tendsto (fun N : ℕ ↦ a * (1 + (N : ℝ))) atTop atTop :=
    (tendsto_atTop_add_const_left _ 1 tendsto_natCast_atTop_atTop).const_mul_atTop ha
  have ht := (h0.comp hlin).const_mul (exp a / a ^ 4)
  obtain ⟨B, hB⟩ := ht.bddAbove_range
  refine ⟨B, fun N ↦ (le_of_eq ?_).trans (hB ⟨N, rfl⟩)⟩
  simp only [Function.comp_apply]
  rw [show -(a * (1 + (N : ℝ))) = -a + -(a * N) by ring, exp_add, exp_neg a]
  field_simp

/-- **Concentration from exponential moments.** Under the moment bounds above, for every `ε > 0`
there are `C'` and `c' > 0` such that the share of the weight at positions with
`|x/N - τ| ≥ ε` is at most `C' e^{-c' N}` for every `N`. -/
theorem share_far_le_exp {ι : ℕ → Type*} [∀ N, Fintype (ι N)] {w x : (N : ℕ) → ι N → ℝ}
    (hw : ∀ N i, 0 ≤ w N i) {lam C : ℝ → ℝ} (hlam : ∀ s, 0 < lam s)
    (hup : ∀ s N, ∑ i, w N i * exp (s * x N i) ≤ C s * (1 + N) ^ 2 * lam s ^ N)
    {c : ℝ} (hc : 0 < c) (hlow : ∀ N : ℕ, c * lam 0 ^ N / (1 + N) ^ 2 ≤ ∑ i, w N i)
    {τ s₀ K : ℝ} (hs₀ : 0 < s₀) (hloc : ∀ s, |s| ≤ s₀ → log (lam s / lam 0) ≤ s * τ + K * s ^ 2)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ C' c' : ℝ, 0 < c' ∧ ∀ N : ℕ,
      (∑ i ∈ univ.filter fun i ↦ ε ≤ |x N i / N - τ|, w N i) / ∑ i, w N i ≤
        C' * exp (-(c' * N)) := by
  -- the choice of `s`
  set K' := max K 1
  have hK' : 0 < K' := lt_of_lt_of_le one_pos (le_max_right _ _)
  set s := min s₀ (ε / (2 * K'))
  have hs : 0 < s := lt_min hs₀ (by positivity)
  have hss₀ : s ≤ s₀ := min_le_left _ _
  have hsK : K' * s ≤ ε / 2 := by
    have := min_le_right s₀ (ε / (2 * K'))
    rw [le_div_iff₀ (by positivity)] at this
    linarith
  set a := s * ε / 2
  have ha : 0 < a := by positivity
  obtain ⟨B, hB⟩ := exists_one_add_pow_mul_exp_neg_le (half_pos ha)
  have hC : ∀ t, 0 ≤ C t := fun t ↦ by
    have h := hup t 0
    simp only [Nat.cast_zero, add_zero, one_pow, mul_one, pow_zero] at h
    exact (Finset.sum_nonneg fun i _ ↦ mul_nonneg (hw 0 i) (exp_pos _).le).trans h
  set D := (C s + C (-s)) / c
  have hD : 0 ≤ D := div_nonneg (add_nonneg (hC s) (hC (-s))) hc.le
  refine ⟨max 1 (D * B), a / 2, half_pos ha, fun N ↦ ?_⟩
  have htot : 0 < ∑ i, w N i :=
    lt_of_lt_of_le (div_pos (mul_pos hc (pow_pos (hlam 0) N)) (by positivity)) (hlow N)
  have hfar_le : ∑ i ∈ univ.filter (fun i ↦ ε ≤ |x N i / N - τ|), w N i ≤ ∑ i, w N i :=
    Finset.sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun i _ _ ↦ hw N i
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · refine ((div_le_one htot).2 hfar_le).trans ?_
    simp
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  -- pointwise Chernoff bound on the far positions
  set eP := exp (-(s * (N * (τ + ε))))
  set eM := exp (s * (N * (τ - ε)))
  have hpt : ∀ i, (if ε ≤ |x N i / N - τ| then w N i else 0) ≤
      w N i * (eP * exp (s * x N i) + eM * exp (-s * x N i)) := by
    intro i
    split_ifs with hi
    · refine le_mul_of_one_le_right (hw N i) ?_
      rw [← exp_add, ← exp_add]
      rcases le_abs'.1 hi with h | h
      · have hx : x N i ≤ N * (τ - ε) := by
          have h' : x N i / N ≤ τ - ε := by linarith
          rw [div_le_iff₀ hN'] at h'
          linarith
        have : 0 ≤ s * (N * (τ - ε)) + -s * x N i := by nlinarith
        linarith [one_le_exp this, (exp_pos (-(s * (N * (τ + ε))) + s * x N i)).le]
      · have hx : N * (τ + ε) ≤ x N i := by
          have h' : τ + ε ≤ x N i / N := by linarith
          rw [le_div_iff₀ hN'] at h'
          linarith
        have : 0 ≤ -(s * (N * (τ + ε))) + s * x N i := by nlinarith
        linarith [one_le_exp this, (exp_pos (s * (N * (τ - ε)) + -s * x N i)).le]
    · exact mul_nonneg (hw N i) (by positivity)
  have hfar : ∑ i ∈ univ.filter (fun i ↦ ε ≤ |x N i / N - τ|), w N i ≤
      eP * (C s * (1 + N) ^ 2 * lam s ^ N) + eM * (C (-s) * (1 + N) ^ 2 * lam (-s) ^ N) := by
    rw [Finset.sum_filter]
    refine (Finset.sum_le_sum fun i _ ↦ hpt i).trans ?_
    simp only [mul_add, Finset.sum_add_distrib]
    have h1 : ∑ i, w N i * (eP * exp (s * x N i)) = eP * ∑ i, w N i * exp (s * x N i) := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by ring
    have h2 : ∑ i, w N i * (eM * exp (-s * x N i)) = eM * ∑ i, w N i * exp (-s * x N i) := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by ring
    rw [h1, h2]
    exact add_le_add (mul_le_mul_of_nonneg_left (hup s N) (exp_pos _).le)
      (mul_le_mul_of_nonneg_left (hup (-s) N) (exp_pos _).le)
  -- the two exponential rates
  have hrate : ∀ t, |t| = s → ∀ σ : ℝ, σ = τ + ε ∨ σ = τ - ε → t * σ = t * τ + s * ε →
      exp (-(t * (N * σ))) * lam t ^ N ≤ exp (-(a * N)) * lam 0 ^ N := by
    intro t ht σ _ hσ
    have hl := hloc t (ht.le.trans hss₀)
    rw [log_div (hlam t).ne' (hlam 0).ne'] at hl
    have hpow : ∀ u : ℝ, 0 < u → u ^ N = exp (N * log u) := fun u hu ↦ by
      rw [← log_pow, exp_log (pow_pos hu N)]
    rw [hpow _ (hlam t), hpow _ (hlam 0), ← exp_add, ← exp_add]
    refine exp_le_exp.2 ?_
    have hts : t ^ 2 = s ^ 2 := by rw [← sq_abs, ht]
    have hK : K * t ^ 2 ≤ K' * s ^ 2 := by
      rw [hts]; exact mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _)
    have hKs : K' * s ^ 2 ≤ s * ε / 2 := by nlinarith
    have : log (lam t) ≤ log (lam 0) + t * τ + s * ε / 2 := by linarith
    have hNl : (N : ℝ) * log (lam t) ≤ N * (log (lam 0) + t * τ + s * ε / 2) :=
      mul_le_mul_of_nonneg_left this hN'.le
    simp only [a]
    nlinarith
  have hplus := hrate s (abs_of_pos hs) (τ + ε) (Or.inl rfl) (by ring)
  have hminus := hrate (-s) (by rw [abs_neg, abs_of_pos hs]) (τ - ε) (Or.inr rfl) (by ring)
  have heM : eM = exp (-(-s * (N * (τ - ε)))) := by simp only [eM]; ring_nf
  -- assemble
  rw [div_le_iff₀ htot]
  refine hfar.trans ?_
  have hpos1 : 0 ≤ (1 + (N : ℝ)) ^ 2 := by positivity
  have hcl : 0 ≤ c * lam 0 ^ N / (1 + N) ^ 2 := by
    have := hlam 0
    positivity
  calc eP * (C s * (1 + N) ^ 2 * lam s ^ N) + eM * (C (-s) * (1 + N) ^ 2 * lam (-s) ^ N)
      = C s * (1 + N) ^ 2 * (eP * lam s ^ N) + C (-s) * (1 + N) ^ 2 * (eM * lam (-s) ^ N) := by
        ring
    _ ≤ C s * (1 + N) ^ 2 * (exp (-(a * N)) * lam 0 ^ N) +
          C (-s) * (1 + N) ^ 2 * (exp (-(a * N)) * lam 0 ^ N) := by
        refine add_le_add (mul_le_mul_of_nonneg_left hplus (mul_nonneg (hC s) hpos1))
          (mul_le_mul_of_nonneg_left ?_ (mul_nonneg (hC (-s)) hpos1))
        rw [heM]; exact hminus
    _ = D * ((1 + N) ^ 4 * exp (-(a / 2 * N))) * exp (-(a / 2 * N)) *
          (c * lam 0 ^ N / (1 + N) ^ 2) := by
        rw [show exp (-(a * N)) = exp (-(a / 2 * N)) * exp (-(a / 2 * N)) by
          rw [← exp_add]; ring_nf]
        simp only [D]
        field_simp
    _ ≤ D * B * exp (-(a / 2 * N)) * (c * lam 0 ^ N / (1 + N) ^ 2) := by
        have hb := hB N
        gcongr
    _ ≤ max 1 (D * B) * exp (-(a / 2 * N)) * ∑ i, w N i :=
        mul_le_mul (mul_le_mul_of_nonneg_right (le_max_right _ _) (exp_pos _).le) (hlow N) hcl
          (by positivity)
