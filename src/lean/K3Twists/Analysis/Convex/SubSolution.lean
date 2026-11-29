/-
Copyright (c) 2026 Chris Dare. All rights reserved.
Released under the MIT license.
-/
import Mathlib.LinearAlgebra.Matrix.Irreducible.Defs
import K3Twists.Analysis.Convex.ProjectiveCocycle

/-!
# Sub-solutions of positive matrix recursions

A **sub-solution** of the recursion `z_{n+1} = A_n z_n` is a sequence of nonnegative vectors with
`0 ≤ z_{n+1} ≤ A_n z_n` entrywise. This file proves that a sub-solution is asymptotically a
multiple of the solution started at the vector `1`:

  `z_n = β C_n 1 + o(|C_n 1|)`,   `C_n = A_{n-1} ⋯ A_0`,

in two settings.

* **Cocycles over a finite alphabet of positive matrices.** For finitely many square matrices
  `M b` with positive entries and an infinite word `ω`, every sub-solution of
  `z_{n+1} ≤ M_{ω n} z_n` has `z_{n,i} / (C_n 1)_i → β` for every coordinate `i`, with `C_n` the
  cocycle `Matrix.cocycle M ω n` (`Matrix.exists_tendsto_div_cocycle_mulVec_one_of_le`), hence
  `z_n - β C_n 1 = o(C_n 1)` (`Matrix.exists_isLittleO_sub_smul_cocycle_mulVec_one_of_le`).
* **A primitive matrix.** For a nonnegative matrix `M` some power of which has positive entries
  (Mathlib's `Matrix.IsPrimitive`), every sub-solution of `z_{n+1} ≤ M z_n` has
  `z_{n,i} / (Mⁿ 1)_i → β` (`Matrix.IsPrimitive.exists_tendsto_div_pow_mulVec_one_of_le`). If `M`
  has a positive eigenvector `v` with eigenvalue `ρ`, then `Mⁿ 1 / ρⁿ` converges to a positive
  multiple of `v` and `z_n / ρⁿ → β' v` (`Matrix.IsPrimitive.exists_tendsto_inv_pow_smul_of_le`).
  For a `2 × 2` matrix with positive entries the eigenvector exists by the Birkhoff contraction of
  `Analysis/Convex/Birkhoff2.lean`, through the Perron ray of a periodic word
  (`Matrix.exists_mulVec_eq_smul_of_pos`), so there `z_n / ρⁿ → β v` with no further hypothesis
  (`Matrix.exists_tendsto_inv_pow_smul_of_le_of_pos`).

For an exact solution `z_n = C_n t` of a positive `2 × 2` cocycle the constant is
`β = (u(ω) ⬝ t) / (u(ω) ⬝ 1)`, with `u(ω)` the limit ray of `Analysis/Convex/ProjectiveCocycle.lean`
(`Matrix.tendsto_div_cocycle_mulVec_one`). For sub-solutions `z^E`, `z^P` with `β_P > 0` and real
numbers within `o(c ⬝ C_n 1)` of `c ⬝ z^E_n` and `c ⬝ z^P_n`, the ratio tends to `β_E / β_P`, for
every positive covector `c` (`Matrix.tendsto_div_of_isLittleO_cocycle_of_le`): this is the form
in which the limiting mass profile of a block word takes upper bounds on cell counts instead of
exact counts.

## Proof

The largest ratio `a_n = max_i z_{n,i} / q_{n,i}` with `q_n = C_n 1` does not increase: from
`z_n ≤ a_n q_n` and `A_n ≥ 0`, `z_{n+1} ≤ A_n z_n ≤ a_n q_{n+1}`. So `a_n` decreases to a limit
`β ≥ 0`. The smallest ratio is squeezed onto it by a positive step: if `B` (one letter, or a
positive power of a primitive matrix) has positive entries, and `q_n` has comparable entries, then
a coordinate `i` with ratio `r` below `a_n` lowers the bound by a fixed fraction of the gap,
`a_{n+p} ≤ a_n - κ (a_n - r)` with `κ > 0` independent of `n` (`Matrix.le_smul_mulVec_of_le`). So
`a_n - r_{n,i} ≤ (a_n - a_{n+p}) / κ → 0` (`exists_tendsto_div_of_le_smul`). No Perron–Frobenius
theory is used: Mathlib has the definition of a primitive matrix and not the Perron eigenvector.

## Main results

* `exists_tendsto_div_of_le_smul`: the squeeze, for any vectors `q_n > 0`.
* `Matrix.exists_tendsto_div_cocycle_mulVec_one_of_le`,
  `Matrix.exists_isLittleO_sub_smul_cocycle_mulVec_one_of_le`: cocycles of positive matrices.
* `Matrix.IsPrimitive.exists_tendsto_div_pow_mulVec_one_of_le`,
  `Matrix.IsPrimitive.exists_isLittleO_sub_smul_pow_mulVec_one_of_le`,
  `Matrix.IsPrimitive.exists_tendsto_inv_pow_smul_of_le`: a primitive matrix, in ratio,
  little-o and Perron form.
* `Matrix.exists_mulVec_eq_smul_of_pos`, `Matrix.exists_tendsto_inv_pow_smul_of_le_of_pos`: a
  positive `2 × 2` matrix.
* `Matrix.tendsto_div_cocycle_mulVec_one`, `Matrix.tendsto_div_of_isLittleO_cocycle_of_le`: the
  constant of an exact solution, and limits of ratios of sub-solutions with small errors.

## References

* G. Birkhoff, *Extensions of Jentzsch's theorem*, Trans. Amer. Math. Soc. 85 (1957).
* E. Seneta, *Non-negative matrices and Markov chains*, Springer (1981), Chapter 1 (primitive
  matrices).
-/

open Filter Topology Asymptotics Finset

/-! ### The squeeze -/

section Squeeze

variable {ι : Type*} [Fintype ι] [Nonempty ι]

/-- **The squeeze.** Let `q_n` be positive vectors and `z_n` nonnegative ones. If every bound
`z_n ≤ a q_n` passes to `z_{n+1} ≤ a q_{n+1}`, and, for some `p` and `κ > 0` and all large `n`,
a coordinate `i` lowers the bound after `p` steps by `κ` times its gap,
`z_{n+p} ≤ (a - κ (a - z_{n,i} / q_{n,i})) q_{n+p}`, then all the ratios `z_{n,i} / q_{n,i}`
converge to one limit `L ≥ 0`. -/
theorem exists_tendsto_div_of_le_smul {z q : ℕ → ι → ℝ} (hq : ∀ n i, 0 < q n i)
    (hz : ∀ n i, 0 ≤ z n i) (hmono : ∀ n (a : ℝ), z n ≤ a • q n → z (n + 1) ≤ a • q (n + 1))
    {p : ℕ} {κ : ℝ} (hκ : 0 < κ)
    (hgap : ∀ᶠ n in atTop, ∀ (a : ℝ) (i : ι), z n ≤ a • q n →
      z (n + p) ≤ (a - κ * (a - z n i / q n i)) • q (n + p)) :
    ∃ L, 0 ≤ L ∧ ∀ i, Tendsto (fun n ↦ z n i / q n i) atTop (𝓝 L) := by
  set a : ℕ → ℝ := fun n ↦ univ.sup' univ_nonempty fun i ↦ z n i / q n i with ha
  have hle_a : ∀ n i, z n i / q n i ≤ a n := fun n i ↦ le_sup' (fun i ↦ z n i / q n i) (mem_univ i)
  have hza : ∀ n, z n ≤ a n • q n := fun n i ↦ by
    have := hle_a n i
    rw [div_le_iff₀ (hq n i)] at this
    simpa using this
  have ha_le : ∀ n (b : ℝ), z n ≤ b • q n → a n ≤ b := fun n b h ↦ by
    refine sup'_le _ _ fun i _ ↦ ?_
    rw [div_le_iff₀ (hq n i)]
    simpa using h i
  have ha_nonneg : ∀ n, 0 ≤ a n := fun n ↦
    (div_nonneg (hz n (Classical.arbitrary ι)) (hq n _).le).trans (hle_a n _)
  have hanti : Antitone a := antitone_nat_of_succ_le fun n ↦ ha_le _ _ (hmono n _ (hza n))
  have hbdd : BddBelow (Set.range a) := ⟨0, by rintro _ ⟨n, rfl⟩; exact ha_nonneg n⟩
  have hlim := tendsto_atTop_ciInf hanti hbdd
  set L := ⨅ n, a n
  refine ⟨L, le_ciInf ha_nonneg, fun i ↦ ?_⟩
  have hlow : Tendsto (fun n ↦ a n - (a n - a (n + p)) / κ) atTop (𝓝 L) := by
    have h2 : Tendsto (fun n ↦ a (n + p)) atTop (𝓝 L) := hlim.comp (tendsto_add_atTop_nat p)
    simpa using hlim.sub ((hlim.sub h2).div_const κ)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow hlim ?_
    (Eventually.of_forall fun n ↦ hle_a n i)
  filter_upwards [hgap] with n hn
  have h := ha_le _ _ (hn (a n) i (hza n))
  have hgap : a n - z n i / q n i ≤ (a n - a (n + p)) / κ := by
    rw [le_div_iff₀ hκ]
    linarith
  linarith

omit [Nonempty ι] in
/-- **A sub-solution is a multiple of the solution, up to `o(q_n)`.** If every ratio
`z_{n,i} / q_{n,i}` of positive `q_n` tends to `L`, then `z_n - L q_n = o(q_n)`, in the sup norm. -/
theorem isLittleO_sub_smul_of_tendsto_div {z q : ℕ → ι → ℝ} (hq : ∀ n i, 0 < q n i) {L : ℝ}
    (h : ∀ i, Tendsto (fun n ↦ z n i / q n i) atTop (𝓝 L)) :
    (fun n ↦ z n - L • q n) =o[atTop] q := by
  refine isLittleO_iff.2 fun ε hε ↦ ?_
  have hev : ∀ᶠ n in atTop, ∀ i, |z n i / q n i - L| ≤ ε :=
    eventually_all.2 fun i ↦ by
      filter_upwards [(h i).sub_const L |>.abs.eventually (ge_mem_nhds (by simpa using hε))]
        with n hn
      simpa using hn
  filter_upwards [hev] with n hn
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i ↦ ?_
  have hqi := hq n i
  have heq : z n i - L * q n i = (z n i / q n i - L) * q n i := by field_simp
  rw [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Real.norm_eq_abs, heq, abs_mul, abs_of_pos hqi]
  calc |z n i / q n i - L| * q n i ≤ ε * q n i := mul_le_mul_of_nonneg_right (hn i) hqi.le
    _ ≤ ε * ‖q n‖ := by
      refine mul_le_mul_of_nonneg_left ?_ hε.le
      simpa [Real.norm_eq_abs, abs_of_pos hqi] using norm_le_pi_norm (q n) i

omit [Nonempty ι] in
/-- **Weighted averages of the ratios.** If every ratio `z_{n,i} / q_{n,i}` of positive `q_n`
tends to `L`, so does `(c ⬝ z_n) / (c ⬝ q_n)` for every nonnegative nonzero covector `c`. -/
theorem tendsto_dotProduct_div_of_tendsto_div {z q : ℕ → ι → ℝ} (hq : ∀ n i, 0 < q n i)
    {L : ℝ} (h : ∀ i, Tendsto (fun n ↦ z n i / q n i) atTop (𝓝 L)) {c : ι → ℝ}
    (hc : ∀ i, 0 ≤ c i) (hc' : c ≠ 0) :
    Tendsto (fun n ↦ c ⬝ᵥ z n / c ⬝ᵥ q n) atTop (𝓝 L) := by
  have hpos : ∀ n, 0 < c ⬝ᵥ q n := fun n ↦
    (Matrix.dotProduct_pos_of_nonneg (hq n) hc hc').trans_eq (dotProduct_comm _ _)
  have hsum : Tendsto (fun n ↦ ∑ i, |z n i / q n i - L|) atTop (𝓝 0) := by
    simpa using tendsto_finsetSum univ fun i _ ↦ ((h i).sub_const L).abs
  refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
    hsum)
  have hn := hpos n
  have heq : c ⬝ᵥ z n / c ⬝ᵥ q n - L =
      ∑ i, (c i * q n i / c ⬝ᵥ q n) * (z n i / q n i - L) := by
    have hsplit : ∑ i, (c i * q n i / c ⬝ᵥ q n) * (z n i / q n i - L) =
        (c ⬝ᵥ z n - L * c ⬝ᵥ q n) / c ⬝ᵥ q n := by
      rw [eq_div_iff hn.ne', Finset.sum_mul, dotProduct, dotProduct, Finset.mul_sum,
        ← Finset.sum_sub_distrib]
      have hS : (∑ x, c x * q n x) ≠ 0 := hn.ne'
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have := (hq n i).ne'
      field_simp
    rw [hsplit, sub_div, mul_div_assoc, div_self hn.ne', mul_one]
  rw [Real.norm_eq_abs, heq]
  refine (abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
  have hw0 : 0 ≤ c i * q n i / c ⬝ᵥ q n := div_nonneg (mul_nonneg (hc i) (hq n i).le) hn.le
  have hw1 : c i * q n i / c ⬝ᵥ q n ≤ 1 := by
    rw [div_le_one hn, dotProduct]
    exact Finset.single_le_sum (f := fun j ↦ c j * q n j)
      (fun j _ ↦ mul_nonneg (hc j) (hq n j).le) (mem_univ i)
  rw [abs_mul, abs_of_nonneg hw0]
  exact mul_le_of_le_one_left (abs_nonneg _) hw1

end Squeeze

namespace Matrix

/-! ### Nonnegative and positive matrices -/

section Positive

variable {ι : Type*} [Fintype ι]

/-- A matrix with nonnegative entries is monotone on vectors. -/
lemma mulVec_le_mulVec_of_nonneg {B : Matrix ι ι ℝ} (hB : ∀ i j, 0 ≤ B i j) {x y : ι → ℝ}
    (hxy : x ≤ y) : B *ᵥ x ≤ B *ᵥ y := fun i ↦
  Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (hxy j) (hB i j)

/-- A matrix with nonnegative entries maps nonnegative vectors to nonnegative vectors. -/
lemma mulVec_nonneg_of_nonneg {B : Matrix ι ι ℝ} (hB : ∀ i j, 0 ≤ B i j) {x : ι → ℝ}
    (hx : ∀ i, 0 ≤ x i) (i : ι) : 0 ≤ (B *ᵥ x) i :=
  Finset.sum_nonneg fun j _ ↦ mul_nonneg (hB i j) (hx j)

/-- **Comparable entries of an image.** If every entry of `B` is at most `c` times every other
entry, then for every nonnegative `x` every entry of `B x` is at most `c` times every other. -/
lemma mulVec_le_mul_mulVec {B : Matrix ι ι ℝ} {c : ℝ} (hc : ∀ i j k l, B i j ≤ c * B k l)
    {x : ι → ℝ} (hx : ∀ i, 0 ≤ x i) (i k : ι) : (B *ᵥ x) i ≤ c * (B *ᵥ x) k := by
  simp only [mulVec, dotProduct, Finset.mul_sum]
  exact Finset.sum_le_sum fun j _ ↦ by
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (hc i j k j) (hx j)

/-- **The gap step.** Let `B` have positive entries, each at most `c` times every other, and let
`q > 0` have entries each at most `c'` times every other. If `0 ≤ z ≤ a q`, `r = z_i / q_i` and
`z' ≤ B z`, then `z' ≤ (a - κ (a - r)) B q` for `κ = 1 / (|ι| c c')`. -/
lemma le_smul_mulVec_of_le {B : Matrix ι ι ℝ} (hB : ∀ i j, 0 < B i j) {c c' : ℝ}
    (hc : ∀ i j k l, B i j ≤ c * B k l) {q z z' : ι → ℝ} (hq : ∀ i, 0 < q i)
    (hq' : ∀ i j, q j ≤ c' * q i) {a : ℝ} (hza : z ≤ a • q) (i : ι) (hz' : z' ≤ B *ᵥ z) :
    z' ≤ (a - (Fintype.card ι * c * c')⁻¹ * (a - z i / q i)) • (B *ᵥ q) := by
  intro k
  have hqi := hq i
  have hgap0 : 0 ≤ a - z i / q i := by
    rw [sub_nonneg, div_le_iff₀ hqi]
    simpa using hza i
  -- `B z ≤ a B q - (a - r) B_{ki} q_i`
  have h1 : (B *ᵥ z) k ≤ a * (B *ᵥ q) k - (a - z i / q i) * (B k i * q i) := by
    have hsum : ∑ j, B k j * (a * q j - z j) ≥ B k i * (a * q i - z i) :=
      Finset.single_le_sum (f := fun j ↦ B k j * (a * q j - z j))
        (fun j _ ↦ mul_nonneg (hB k j).le (by simpa using sub_nonneg.2 (hza j))) (mem_univ i)
    have hexp : (B *ᵥ z) k = a * (B *ᵥ q) k - ∑ j, B k j * (a * q j - z j) := by
      simp only [mulVec, dotProduct, Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun j _ ↦ by ring
    have hri : (a - z i / q i) * (B k i * q i) = B k i * (a * q i - z i) := by
      field_simp
    rw [hexp, hri]
    linarith
  -- `B_{ki} q_i ≥ κ (B q)_k`
  have hcard : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.2 (Fintype.card_pos_iff.2 ⟨i⟩)
  have hc0 : 0 < c := by
    have := hc k i k i
    nlinarith [hB k i]
  have hc'0 : 0 < c' := by
    have := hq' i i
    nlinarith
  have h2 : (Fintype.card ι * c * c')⁻¹ * (B *ᵥ q) k ≤ B k i * q i := by
    rw [inv_mul_le_iff₀ (by positivity)]
    calc (B *ᵥ q) k = ∑ j, B k j * q j := rfl
      _ ≤ ∑ _j : ι, c * B k i * (c' * q i) := Finset.sum_le_sum fun j _ ↦
          mul_le_mul (hc k j k i) (hq' i j) (hq j).le (by have := hB k i; positivity)
      _ = Fintype.card ι * c * c' * (B k i * q i) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          ring
  calc z' k ≤ (B *ᵥ z) k := hz' k
    _ ≤ a * (B *ᵥ q) k - (a - z i / q i) * (B k i * q i) := h1
    _ ≤ a * (B *ᵥ q) k - (a - z i / q i) * ((Fintype.card ι * c * c')⁻¹ * (B *ᵥ q) k) :=
        sub_le_sub_left (mul_le_mul_of_nonneg_left h2 hgap0) _
    _ = ((a - (Fintype.card ι * c * c')⁻¹ * (a - z i / q i)) • (B *ᵥ q)) k := by
        simp only [Pi.smul_apply, smul_eq_mul]
        ring

omit [Fintype ι] in
/-- For finitely many matrices with positive entries there is one constant `c > 0` with every
entry of each matrix at most `c` times every other entry of the same matrix. -/
lemma exists_le_mul_of_pos {β : Type*} [Finite β] [Finite ι] {M : β → Matrix ι ι ℝ}
    (hM : ∀ b i j, 0 < M b i j) : ∃ c, 0 < c ∧ ∀ b i j k l, M b i j ≤ c * M b k l := by
  obtain ⟨c, hc⟩ := (Set.finite_range fun x : β × ι × ι × ι × ι ↦
    M x.1 x.2.1 x.2.2.1 / M x.1 x.2.2.2.1 x.2.2.2.2).bddAbove
  refine ⟨max c 1, by positivity, fun b i j k l ↦ ?_⟩
  have h := hc ⟨(b, i, j, k, l), rfl⟩
  rw [div_le_iff₀ (hM b k l)] at h
  exact h.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (hM b k l).le)

end Positive

/-! ### Cocycles of positive matrices -/

section Cocycle

variable {ι β : Type*} [Fintype ι] [DecidableEq ι] {M : β → Matrix ι ι ℝ}

/-- The solution started at `1` stays positive along a cocycle of positive matrices. -/
lemma cocycle_mulVec_one_pos [Nonempty ι] (hM : ∀ b i j, 0 < M b i j) (ω : ℕ → β) (n : ℕ)
    (i : ι) : 0 < (cocycle M ω n *ᵥ 1) i := by
  induction n generalizing i with
  | zero => simp
  | succ n ih => rw [cocycle_mulVec_succ]; exact mulVec_pos (hM (ω n)) ih i

/-- **Sub-solutions of a positive cocycle.** For finitely many matrices `M b` with positive entries,
an infinite word `ω` and nonnegative `z_n` with `z_{n+1} ≤ M_{ω n} z_n`, there is `β ≥ 0` with
`z_{n,i} / (C_n 1)_i → β` for every `i`, where `C_n` is the cocycle along `ω`. -/
theorem exists_tendsto_div_cocycle_mulVec_one_of_le [Nonempty ι] [Finite β]
    (hM : ∀ b i j, 0 < M b i j) (ω : ℕ → β) {z : ℕ → ι → ℝ} (hz : ∀ n i, 0 ≤ z n i)
    (hzM : ∀ n, z (n + 1) ≤ M (ω n) *ᵥ z n) :
    ∃ L, 0 ≤ L ∧ ∀ i, Tendsto (fun n ↦ z n i / (cocycle M ω n *ᵥ 1) i) atTop (𝓝 L) := by
  obtain ⟨c, hc0, hc⟩ := exists_le_mul_of_pos hM
  have hq := cocycle_mulVec_one_pos hM ω
  -- the entries of `C_n 1` are comparable, with constant `max c 1`
  have hcomp : ∀ n i j, (cocycle M ω n *ᵥ 1) j ≤ max c 1 * (cocycle M ω n *ᵥ 1) i := by
    intro n i j
    cases n with
    | zero => simp
    | succ n =>
      rw [cocycle_mulVec_succ]
      exact (mulVec_le_mul_mulVec (hc (ω n)) (fun l ↦ (hq n l).le) j i).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _)
          (mulVec_pos (hM (ω n)) (hq n) i).le)
  refine exists_tendsto_div_of_le_smul hq hz (fun n a h ↦ ?_) (p := 1)
    (κ := (Fintype.card ι * c * max c 1)⁻¹) (by
      have : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.2 Fintype.card_pos
      positivity) (Eventually.of_forall fun n a i h ↦ ?_)
  · rw [cocycle_mulVec_succ, ← mulVec_smul]
    exact (hzM n).trans (mulVec_le_mulVec_of_nonneg (fun i j ↦ (hM _ i j).le) h)
  · rw [cocycle_mulVec_succ]
    exact le_smul_mulVec_of_le (hM (ω n)) (hc (ω n)) (hq n) (hcomp n) h i (hzM n)

/-- **Sub-solutions of a positive cocycle, little-o form**: `z_n = β C_n 1 + o(C_n 1)`. -/
theorem exists_isLittleO_sub_smul_cocycle_mulVec_one_of_le [Nonempty ι] [Finite β]
    (hM : ∀ b i j, 0 < M b i j) (ω : ℕ → β) {z : ℕ → ι → ℝ} (hz : ∀ n i, 0 ≤ z n i)
    (hzM : ∀ n, z (n + 1) ≤ M (ω n) *ᵥ z n) :
    ∃ L : ℝ, 0 ≤ L ∧ (fun n ↦ z n - L • (cocycle M ω n *ᵥ 1)) =o[atTop]
      fun n ↦ cocycle M ω n *ᵥ 1 := by
  obtain ⟨L, hL, h⟩ := exists_tendsto_div_cocycle_mulVec_one_of_le hM ω hz hzM
  exact ⟨L, hL, isLittleO_sub_smul_of_tendsto_div (cocycle_mulVec_one_pos hM ω) h⟩

/-- **Limits of ratios of sub-solutions.** Let `z^E`, `z^P` be sub-solutions of a positive cocycle
with constants `β_E` and `β_P > 0`, and let `m_E n`, `m_P n` be within `o(c ⬝ C_n 1)` of
`c ⬝ z^E_n` and `c ⬝ z^P_n` for a positive covector `c`. Then `m_E n / m_P n → β_E / β_P`, a
limit that does not depend on `c`. -/
theorem tendsto_div_of_isLittleO_cocycle_of_le [Nonempty ι] (hM : ∀ b i j, 0 < M b i j)
    (ω : ℕ → β) {zE zP : ℕ → ι → ℝ} {LE LP : ℝ} (hLP : LP ≠ 0)
    (hE : ∀ i, Tendsto (fun n ↦ zE n i / (cocycle M ω n *ᵥ 1) i) atTop (𝓝 LE))
    (hP : ∀ i, Tendsto (fun n ↦ zP n i / (cocycle M ω n *ᵥ 1) i) atTop (𝓝 LP))
    {c : ι → ℝ} (hc : ∀ i, 0 < c i) {mE mP : ℕ → ℝ}
    (hmE : (fun n ↦ mE n - c ⬝ᵥ zE n) =o[atTop] fun n ↦ c ⬝ᵥ (cocycle M ω n *ᵥ 1))
    (hmP : (fun n ↦ mP n - c ⬝ᵥ zP n) =o[atTop] fun n ↦ c ⬝ᵥ (cocycle M ω n *ᵥ 1)) :
    Tendsto (fun n ↦ mE n / mP n) atTop (𝓝 (LE / LP)) := by
  have hq := cocycle_mulVec_one_pos hM ω
  have hc0 : ∀ i, 0 ≤ c i := fun i ↦ (hc i).le
  have hc' : c ≠ 0 := fun h ↦ (hc (Classical.arbitrary ι)).ne' (by simp [h])
  have hden : ∀ n, 0 < c ⬝ᵥ (cocycle M ω n *ᵥ 1) := fun n ↦
    (dotProduct_pos_of_nonneg (hq n) hc0 hc').trans_eq (dotProduct_comm _ _)
  set q := fun n ↦ c ⬝ᵥ (cocycle M ω n *ᵥ 1)
  have tE := tendsto_dotProduct_div_of_tendsto_div hq hE hc0 hc'
  have tP := tendsto_dotProduct_div_of_tendsto_div hq hP hc0 hc'
  -- `c ⬝ zP n` is comparable with `q n`
  have hPq : (fun n ↦ q n) =O[atTop] fun n ↦ c ⬝ᵥ zP n := by
    have hev : ∀ᶠ n in atTop, |LP| / 2 ≤ |c ⬝ᵥ zP n / q n| :=
      (tP.abs.eventually (Ici_mem_nhds (half_lt_self (abs_pos.2 hLP))))
    refine IsBigO.of_bound (2 / |LP|) ?_
    filter_upwards [hev] with n hn
    have hqn := hden n
    rw [abs_div, abs_of_pos hqn, le_div_iff₀ hqn] at hn
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hqn, div_mul_eq_mul_div,
      le_div_iff₀ (abs_pos.2 hLP)]
    linarith
  have hratio : Tendsto (fun n ↦ c ⬝ᵥ zE n / c ⬝ᵥ zP n) atTop (𝓝 (LE / LP)) := by
    refine (tE.div tP hLP).congr' ?_
    filter_upwards [tP.eventually_ne hLP] with n hn
    have hqn := (hden n).ne'
    have hzP : c ⬝ᵥ zP n ≠ 0 := fun h ↦ hn (by simp [h])
    simp only [Pi.div_apply]
    field_simp
  exact hratio.div_of_isLittleO (hmE.trans_isBigO hPq) (hmP.trans_isBigO hPq)

end Cocycle

/-! ### A primitive matrix -/

section Primitive

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {M : Matrix ι ι ℝ}

namespace IsPrimitive

/-- A primitive matrix has a positive entry in every row. -/
lemma exists_pos (hM : M.IsPrimitive) (i : ι) : ∃ j, 0 < M i j := by
  obtain ⟨k, hk, hpos⟩ := hM.exists_pos_pow
  by_contra h
  simp only [not_exists, not_lt] at h
  have hrow : ∀ j, M i j = 0 := fun j ↦ le_antisymm (h j) (hM.nonneg i j)
  have := hpos i i
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero hk.ne'
  rw [pow_succ', Matrix.mul_apply] at this
  simp [hrow] at this

/-- The solution started at `1` stays positive for a primitive matrix. -/
lemma pow_mulVec_one_pos (hM : M.IsPrimitive) (n : ℕ) (i : ι) : 0 < (M ^ n *ᵥ 1) i := by
  induction n generalizing i with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', ← mulVec_mulVec]
    obtain ⟨j, hj⟩ := hM.exists_pos i
    exact lt_of_lt_of_le (mul_pos hj (ih j)) (Finset.single_le_sum
      (f := fun l ↦ M i l * (M ^ n *ᵥ 1) l)
      (fun l _ ↦ mul_nonneg (hM.nonneg i l) (ih l).le) (mem_univ j))

/-- Powers of a nonnegative matrix are nonnegative. -/
lemma pow_nonneg' (hM : M.IsPrimitive) (n : ℕ) (i j : ι) : 0 ≤ (M ^ n) i j := by
  induction n generalizing i j with
  | zero => by_cases h : i = j <;> simp [h]
  | succ n ih =>
    rw [pow_succ', Matrix.mul_apply]
    exact Finset.sum_nonneg fun l _ ↦ mul_nonneg (hM.nonneg i l) (ih l j)

/-- A sub-solution of a nonnegative matrix is a sub-solution of its powers. -/
lemma le_pow_mulVec (hM : M.IsPrimitive) {z : ℕ → ι → ℝ} (hzM : ∀ n, z (n + 1) ≤ M *ᵥ z n)
    (n p : ℕ) : z (n + p) ≤ M ^ p *ᵥ z n := by
  induction p with
  | zero => simp
  | succ p ih =>
    rw [← add_assoc, pow_succ', ← mulVec_mulVec]
    exact (hzM _).trans (mulVec_le_mulVec_of_nonneg hM.nonneg ih)

/-- **Sub-solutions of a primitive matrix.** For a primitive `M` and nonnegative `z_n` with
`z_{n+1} ≤ M z_n` there is `β ≥ 0` with `z_{n,i} / (Mⁿ 1)_i → β` for every `i`. -/
theorem exists_tendsto_div_pow_mulVec_one_of_le [Nonempty ι] (hM : M.IsPrimitive)
    {z : ℕ → ι → ℝ} (hz : ∀ n i, 0 ≤ z n i) (hzM : ∀ n, z (n + 1) ≤ M *ᵥ z n) :
    ∃ L, 0 ≤ L ∧ ∀ i, Tendsto (fun n ↦ z n i / (M ^ n *ᵥ 1) i) atTop (𝓝 L) := by
  obtain ⟨p, hp, hpos⟩ := hM.exists_pos_pow
  obtain ⟨c, hc0, hc⟩ := exists_le_mul_of_pos (M := fun _ : Unit ↦ M ^ p) fun _ ↦ hpos
  have hq := hM.pow_mulVec_one_pos
  -- for `n ≥ p` the entries of `Mⁿ 1 = Mᵖ (M^{n-p} 1)` are comparable
  have hcomp : ∀ n ≥ p, ∀ i j, (M ^ n *ᵥ 1) j ≤ c * (M ^ n *ᵥ 1) i := by
    intro n hn i j
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
    rw [pow_add, ← mulVec_mulVec]
    exact mulVec_le_mul_mulVec (hc ()) (fun l ↦ (hq m l).le) j i
  refine exists_tendsto_div_of_le_smul hq hz (fun n a h ↦ ?_) (p := p)
    (κ := (Fintype.card ι * c * c)⁻¹) (by
      have : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.2 Fintype.card_pos
      positivity) ?_
  · rw [pow_succ', ← mulVec_mulVec, ← mulVec_smul]
    exact (hzM n).trans (mulVec_le_mulVec_of_nonneg hM.nonneg h)
  · filter_upwards [eventually_ge_atTop p] with n hn a i h
    rw [add_comm n p, pow_add, ← mulVec_mulVec, add_comm p n]
    exact le_smul_mulVec_of_le hpos (hc ()) (hq n) (hcomp n hn) h i (hM.le_pow_mulVec hzM n p)

/-- **Sub-solutions of a primitive matrix, little-o form**: `z_n = β Mⁿ 1 + o(Mⁿ 1)`. -/
theorem exists_isLittleO_sub_smul_pow_mulVec_one_of_le [Nonempty ι] (hM : M.IsPrimitive)
    {z : ℕ → ι → ℝ} (hz : ∀ n i, 0 ≤ z n i) (hzM : ∀ n, z (n + 1) ≤ M *ᵥ z n) :
    ∃ L : ℝ, 0 ≤ L ∧ (fun n ↦ z n - L • (M ^ n *ᵥ 1)) =o[atTop] fun n ↦ M ^ n *ᵥ 1 := by
  obtain ⟨L, hL, h⟩ := hM.exists_tendsto_div_pow_mulVec_one_of_le hz hzM
  exact ⟨L, hL, isLittleO_sub_smul_of_tendsto_div hM.pow_mulVec_one_pos h⟩

/-- **The Perron limit of the solution started at `1`.** If the primitive `M` has a positive
eigenvector `v` with eigenvalue `ρ > 0`, then `Mⁿ 1 / ρⁿ → v / λ` for some `λ > 0`. -/
theorem exists_tendsto_inv_pow_smul_pow_mulVec_one [Nonempty ι] (hM : M.IsPrimitive)
    {v : ι → ℝ} (hv : ∀ i, 0 < v i) {ρ : ℝ} (hρ : 0 < ρ) (hMv : M *ᵥ v = ρ • v) :
    ∃ l : ℝ, 0 < l ∧ Tendsto (fun n ↦ (ρ ^ n)⁻¹ • (M ^ n *ᵥ 1)) atTop (𝓝 (l⁻¹ • v)) := by
  have hsol : ∀ n, ρ ^ (n + 1) • v = M *ᵥ (ρ ^ n • v) := fun n ↦ by
    rw [mulVec_smul, hMv, smul_smul, pow_succ]
  obtain ⟨l, -, hlim⟩ := hM.exists_tendsto_div_pow_mulVec_one_of_le (z := fun n ↦ ρ ^ n • v)
    (fun n i ↦ by have := hv i; simp only [Pi.smul_apply, smul_eq_mul]; positivity)
    (fun n ↦ (hsol n).le)
  have hq := hM.pow_mulVec_one_pos
  -- `Mⁿ 1 ≤ C ρⁿ v` with `C = max_i 1 / v_i`, so `l ≥ 1 / C > 0`
  obtain ⟨C, hC0, hC⟩ : ∃ C, 0 < C ∧ ∀ i, 1 ≤ C * v i := by
    obtain ⟨C, hC⟩ := (Set.finite_range fun i ↦ (v i)⁻¹).bddAbove
    refine ⟨max C 1, by positivity, fun i ↦ ?_⟩
    have := (inv_le_iff_one_le_mul₀ (hv i)).1 ((hC ⟨i, rfl⟩).trans (le_max_left C 1))
    linarith [mul_comm (max C 1) (v i)]
  have hpowv : ∀ n, M ^ n *ᵥ v = ρ ^ n • v := fun n ↦ by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ', ← mulVec_mulVec, ih, ← hsol]
  have hbound : ∀ n i, (M ^ n *ᵥ 1) i ≤ C * (ρ ^ n * v i) := fun n i ↦ by
    have h1 : (1 : ι → ℝ) ≤ C • v := fun j ↦ by simpa using hC j
    have := mulVec_le_mulVec_of_nonneg (hM.pow_nonneg' n) h1 i
    rwa [mulVec_smul, hpowv, smul_smul, Pi.smul_apply, smul_eq_mul, mul_assoc] at this
  have hl : 0 < l := by
    obtain ⟨i⟩ := ‹Nonempty ι›
    refine lt_of_lt_of_le (inv_pos.2 hC0) (ge_of_tendsto (hlim i) (Eventually.of_forall
      fun n ↦ ?_))
    have hqn := hq n i
    simp only [Pi.smul_apply, smul_eq_mul]
    rw [le_div_iff₀ hqn, inv_mul_le_iff₀ hC0]
    exact hbound n i
  refine ⟨l, hl, tendsto_pi_nhds.2 fun i ↦ ?_⟩
  have h := ((hlim i).inv₀ hl.ne').mul_const (v i)
  simp only [Pi.smul_apply, smul_eq_mul] at h ⊢
  refine h.congr fun n ↦ ?_
  have hqn := (hq n i).ne'
  have hvi := (hv i).ne'
  have hρn := (pow_pos hρ n).ne'
  field_simp

/-- **Sub-solutions of a primitive matrix, Perron form.** If the primitive `M` has a positive
eigenvector `v` with eigenvalue `ρ > 0`, then every nonnegative `z_n` with `z_{n+1} ≤ M z_n` has
`z_n / ρⁿ → β v` for some `β ≥ 0`. -/
theorem exists_tendsto_inv_pow_smul_of_le [Nonempty ι] (hM : M.IsPrimitive) {v : ι → ℝ}
    (hv : ∀ i, 0 < v i) {ρ : ℝ} (hρ : 0 < ρ) (hMv : M *ᵥ v = ρ • v) {z : ℕ → ι → ℝ}
    (hz : ∀ n i, 0 ≤ z n i) (hzM : ∀ n, z (n + 1) ≤ M *ᵥ z n) :
    ∃ β : ℝ, 0 ≤ β ∧ Tendsto (fun n ↦ (ρ ^ n)⁻¹ • z n) atTop (𝓝 (β • v)) := by
  obtain ⟨L, hL, h⟩ := hM.exists_tendsto_div_pow_mulVec_one_of_le hz hzM
  obtain ⟨l, hl, hq⟩ := hM.exists_tendsto_inv_pow_smul_pow_mulVec_one hv hρ hMv
  refine ⟨L * l⁻¹, by positivity, tendsto_pi_nhds.2 fun i ↦ ?_⟩
  have hqi := tendsto_pi_nhds.1 hq i
  have hpos := hM.pow_mulVec_one_pos
  have key := (h i).mul hqi
  simp only [Pi.smul_apply, smul_eq_mul] at key ⊢
  rw [show L * l⁻¹ * v i = L * (l⁻¹ * v i) by ring]
  refine key.congr fun n ↦ ?_
  have hqn := (hpos n i).ne'
  field_simp

end IsPrimitive

end Primitive

/-! ### A positive `2 × 2` matrix -/

section TwoByTwo

/-- **The Perron eigenvector of a positive `2 × 2` matrix**, from the Birkhoff contraction: the
limit ray of the constant word in the transposed matrix is a positive eigenvector. -/
theorem exists_mulVec_eq_smul_of_pos {A : Matrix (Fin 2) (Fin 2) ℝ} (hA : ∀ i j, 0 < A i j) :
    ∃ v : Fin 2 → ℝ, (∀ i, 0 < v i) ∧ ∃ ρ : ℝ, 0 < ρ ∧ A *ᵥ v = ρ • v := by
  obtain ⟨ρ, hρ, h⟩ := exists_transpose_cocycle_mulVec_cocycleRay_eq_smul
    (M := fun _ : Unit ↦ Aᵀ) (ω := fun _ ↦ ()) (p := 1) (fun _ i j ↦ hA j i) fun _ ↦ rfl
  refine ⟨cocycleRay (fun _ : Unit ↦ Aᵀ) (fun _ ↦ ()), cocycleRay_pos _ _, ρ, hρ, ?_⟩
  simpa [cocycle_succ] using h

/-- A positive `2 × 2` matrix is primitive. -/
lemma isPrimitive_of_pos {ι : Type*} [Fintype ι] [DecidableEq ι] {A : Matrix ι ι ℝ}
    (hA : ∀ i j, 0 < A i j) : A.IsPrimitive :=
  ⟨fun i j ↦ (hA i j).le, 1, one_pos, by simpa using hA⟩

/-- **Sub-solutions of a positive `2 × 2` matrix, Perron form.** For `A` with positive entries
there are a positive eigenvector `v` and an eigenvalue `ρ > 0` such that every nonnegative `z_n`
with `z_{n+1} ≤ A z_n` has `z_n / ρⁿ → β v` for some `β ≥ 0`. -/
theorem exists_tendsto_inv_pow_smul_of_le_of_pos {A : Matrix (Fin 2) (Fin 2) ℝ}
    (hA : ∀ i j, 0 < A i j) :
    ∃ v : Fin 2 → ℝ, (∀ i, 0 < v i) ∧ ∃ ρ : ℝ, 0 < ρ ∧ A *ᵥ v = ρ • v ∧
      ∀ z : ℕ → Fin 2 → ℝ, (∀ n i, 0 ≤ z n i) → (∀ n, z (n + 1) ≤ A *ᵥ z n) →
        ∃ β : ℝ, 0 ≤ β ∧ Tendsto (fun n ↦ (ρ ^ n)⁻¹ • z n) atTop (𝓝 (β • v)) := by
  obtain ⟨v, hv, ρ, hρ, hAv⟩ := exists_mulVec_eq_smul_of_pos hA
  exact ⟨v, hv, ρ, hρ, hAv, fun z hz hzA ↦
    (isPrimitive_of_pos hA).exists_tendsto_inv_pow_smul_of_le hv hρ hAv hz hzA⟩

/-- **The constant of an exact solution.** Along a cocycle of finitely many positive `2 × 2`
matrices, the solution `z_n = C_n t` started at a nonnegative nonzero `t` has
`z_{n,i} / (C_n 1)_i → (u(ω) ⬝ t) / (u(ω) ⬝ 1)` for both coordinates, with `u(ω)` the limit ray. So
the constant of a sub-solution generalizes the limiting profile of the counts. -/
theorem tendsto_div_cocycle_mulVec_one {β : Type*} [Finite β] {M : β → Matrix (Fin 2) (Fin 2) ℝ}
    (hM : ∀ b i j, 0 < M b i j) (ω : ℕ → β) {t : Fin 2 → ℝ} (ht : ∀ i, 0 ≤ t i) (i : Fin 2) :
    Tendsto (fun n ↦ (cocycle M ω n *ᵥ t) i / (cocycle M ω n *ᵥ 1) i) atTop
      (𝓝 (cocycleRay M ω ⬝ᵥ t / cocycleRay M ω ⬝ᵥ 1)) := by
  obtain ⟨L, -, h⟩ := exists_tendsto_div_cocycle_mulVec_one_of_le hM ω
    (z := fun n ↦ cocycle M ω n *ᵥ t)
    (fun n i ↦ by
      induction n generalizing i with
      | zero => simpa using ht i
      | succ n ih =>
        rw [cocycle_mulVec_succ]
        exact mulVec_nonneg_of_nonneg (fun i j ↦ (hM _ i j).le) ih i)
    (fun n ↦ by rw [cocycle_mulVec_succ])
  have hone : (1 : Fin 2 → ℝ) ≠ 0 := fun h ↦ one_ne_zero (congrFun h 0)
  have h1 := tendsto_dotProduct_div_of_tendsto_div (cocycle_mulVec_one_pos hM ω) h
    (c := 1) (fun _ ↦ zero_le_one) hone
  have h2 := tendsto_dotProduct_cocycle_mulVec_div hM ω (c := 1) (fun _ ↦ one_pos) t
    (fun _ ↦ zero_le_one) hone
  rw [tendsto_nhds_unique h1 h2] at h
  exact h i

end TwoByTwo

end Matrix
