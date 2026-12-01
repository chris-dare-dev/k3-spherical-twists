/-
Copyright (c) 2026 Chris Dare. All rights reserved.
Released under the MIT license.
-/
import K3Twists.GroupTheory.GroupAction.MassComparison
import K3Twists.Topology.MetricSpace.FourPoint

/-!
# The envelope, the doubling test and the stopping rule from one four-point inequality

Let `H : Γ → ℝ` be a norm on a group with `H(g⁻¹) = H(g)`, `H(gh) ≤ K H(g) H(h)`, `K ≥ 1` and
`H ≥ 1` (`Gromov.GrowthNorm`). For a group of autoequivalences of a 2-Calabi–Yau category and
`H(g) = h(G, gG)` for a split generator `G` these hold by Serre duality and the diagonal estimate
(`MassComparisonHypotheses.toGrowthNorm`). Then `d(g, h) = log(K H(g⁻¹h))` for `g ≠ h`,
`d(g, g) = 0`, is a left-invariant pseudometric (`Gromov.GrowthNorm.dist`).

Suppose `d` satisfies the four-point inequality with constant `δ ≥ 0` and `g` has infinite order.
Write `H_n = H(gⁿ)` and `λ = lim H_n^{1/n}` (`Gromov.GrowthNorm.rate`, the exponential of the
translation length). Theorem A of `Topology/MetricSpace/FourPoint.lean` gives:

1. **The test** (`GrowthNorm.one_lt_rate_iff`): `λ > 1` if and only if `H_{2k} > e^{2δ} H_k` for
   some `k ≥ 1`.
2. **Positive entropy** (`GrowthNorm.le_envelope`): if `H_{2k₀} ≥ e^{4δ} H_{k₀}` and
   `H_{2k₀} > e^{2δ} H_{k₀}`, then `λⁿ / K ≤ H_n ≤ B λⁿ` for all `n ≥ 1`, with
   `B = e^{4δ} (H_{k₀}² / H_{2k₀}) max(1, K max_{1 ≤ r < k₀} H_r) ≤ H_{k₀} max(1, K max H_r)`:
   the envelope with `s = 0`.
3. **Zero entropy** (`GrowthNorm.doubling_of_rate_eq_one`, `GrowthNorm.le_poly_of_rate_eq_one`):
   if `λ = 1`, then `H_{2k} ≤ e^{2δ} H_k` for all `k ≥ 1` and `H_n ≤ H_1 n^s` with
   `s = (2δ + log(K H_1)) / log 2`.
4. **The stopping rule** (`GrowthNorm.rate_mem_Icc`): in case 2,
   `(H_n / B)^{1/n} ≤ λ ≤ (K H_n)^{1/n}` for every `n ≥ 1`.

**The transfer step** (`Gromov.fourPoint_of_abs_sub_le`, `GrowthNorm.fourPoint_of_log_approx`): if
a second distance `d'` satisfies the inequality with `δ` and `|d - d'| ≤ γ` off the diagonal, then
`d` satisfies it with `δ + 2γ`; in particular, for a norm `ν` with `|log H(g) - ν(g)| ≤ γ` for
`g ≠ 1`, the constant passes from `log K + ν` to `log(K H)` as `δ + 2γ`.

The four-point inequality is a hypothesis of these statements, not a field: for the generator norm
of a K3 surface it is proved only in special cases, on inputs that have not had a human review.
-/

open Filter Topology Real

namespace Gromov

variable {X : Type*}

/-- Four points of a pseudometric space of which two coincide satisfy the four-point inequality
with any `δ ≥ 0`: it is the triangle inequality. -/
lemma fourPoint_of_eq {d : X → X → ℝ} (hd : IsPseudoMetric d) {δ : ℝ} (hδ : 0 ≤ δ) {a b c e : X}
    (h : a = b ∨ c = e ∨ a = c ∨ b = e ∨ a = e ∨ b = c) :
    d a b + d c e ≤ max (d a c + d b e) (d a e + d b c) + 2 * δ := by
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl
  · have := hd.triangle c a e
    have := le_max_left (d a c + d a e) (d a e + d a c)
    rw [hd.self, hd.comm c a] at *; linarith
  · have := hd.triangle a c b
    have := le_max_right (d a c + d b c) (d a c + d b c)
    rw [hd.self, hd.comm c b] at *; linarith
  · have := le_max_right (d a a + d b e) (d a e + d b a)
    rw [hd.self, hd.comm b a] at *; linarith
  · have := le_max_right (d a c + d b b) (d a b + d b c)
    rw [hd.self, hd.comm c b] at *; linarith
  · have := le_max_left (d a c + d b a) (d a a + d b c)
    rw [hd.self, hd.comm c a, hd.comm b a] at *; linarith
  · have := le_max_left (d a b + d b e) (d a e + d b b)
    rw [hd.self] at *; linarith

/-- **The transfer step.** If `d` is a pseudometric, `d'` satisfies the four-point inequality with
`δ ≥ 0` and `|d x y - d' x y| ≤ γ` for `x ≠ y`, then `d` satisfies it with `δ + 2γ`. -/
theorem fourPoint_of_abs_sub_le {d d' : X → X → ℝ} (hd : IsPseudoMetric d) {δ γ : ℝ}
    (h' : FourPoint d' δ) (hδ : 0 ≤ δ) (hγ : 0 ≤ γ)
    (happrox : ∀ x y, x ≠ y → |d x y - d' x y| ≤ γ) : FourPoint d (δ + 2 * γ) := by
  intro a b c e
  by_cases h : a = b ∨ c = e ∨ a = c ∨ b = e ∨ a = e ∨ b = c
  · exact fourPoint_of_eq hd (by positivity) h
  push Not at h
  obtain ⟨hab, hce, hac, hbe, hae, hbc⟩ := h
  have e1 := abs_le.1 (happrox a b hab)
  have e2 := abs_le.1 (happrox c e hce)
  have e3 := abs_le.1 (happrox a c hac)
  have e4 := abs_le.1 (happrox b e hbe)
  have e5 := abs_le.1 (happrox a e hae)
  have e6 := abs_le.1 (happrox b c hbc)
  have h4 := h' a b c e
  have : max (d' a c + d' b e) (d' a e + d' b c) ≤
      max (d a c + d b e) (d a e + d b c) + 2 * γ := by
    rw [← max_add_add_right]
    exact max_le_max (by linarith) (by linarith)
  linarith

/-- **A norm for the envelope**: `H(g⁻¹) = H(g)`, `H(gh) ≤ K H(g) H(h)`, `K ≥ 1`, `H ≥ 1`. -/
structure GrowthNorm (Γ : Type*) [Group Γ] where
  /-- The norm, for instance `H(g) = h(G, gG)`. -/
  H : Γ → ℝ
  /-- The constant of the product inequality. -/
  K : ℝ
  one_le_K : 1 ≤ K
  one_le_H : ∀ g, 1 ≤ H g
  /-- Serre duality: `H(g⁻¹) = H(g)`. -/
  H_inv : ∀ g, H g⁻¹ = H g
  /-- The diagonal estimate: `H(gh) ≤ K H(g) H(h)`. -/
  H_mul_le : ∀ g h, H (g * h) ≤ K * H g * H h

namespace GrowthNorm

variable {Γ : Type*} [Group Γ] (N : GrowthNorm Γ)

lemma H_pos (g : Γ) : 0 < N.H g := one_pos.trans_le (N.one_le_H g)

lemma one_le_K_mul_H (g : Γ) : 1 ≤ N.K * N.H g := by
  nlinarith [N.one_le_K, N.one_le_H g]

lemma K_mul_H_pos (g : Γ) : 0 < N.K * N.H g := one_pos.trans_le (N.one_le_K_mul_H g)

/-- `d(g, h) = log(K H(g⁻¹h))` for `g ≠ h` and `d(g, g) = 0`. -/
noncomputable def dist (g h : Γ) : ℝ := by
  classical exact if g = h then 0 else log (N.K * N.H (g⁻¹ * h))

lemma dist_of_ne {g h : Γ} (hne : g ≠ h) : N.dist g h = log (N.K * N.H (g⁻¹ * h)) := by
  simp [dist, hne]

lemma dist_le (g h : Γ) : N.dist g h ≤ log (N.K * N.H (g⁻¹ * h)) := by
  by_cases hgh : g = h
  · simp only [dist, hgh, ite_true]
    exact log_nonneg (N.one_le_K_mul_H _)
  · rw [N.dist_of_ne hgh]

theorem isPseudoMetric : IsPseudoMetric N.dist where
  self g := by simp [dist]
  comm g h := by
    by_cases hgh : g = h
    · subst hgh; rfl
    · rw [N.dist_of_ne hgh, N.dist_of_ne (Ne.symm hgh), ← N.H_inv, mul_inv_rev, inv_inv]
  triangle a b c := by
    by_cases hac : a = c
    · subst hac
      simp only [dist, ite_true]
      by_cases hab : a = b
      · simp [hab]
      · simp only [hab, ite_false, Ne.symm hab]
        have := log_nonneg (N.one_le_K_mul_H (a⁻¹ * b))
        have := log_nonneg (N.one_le_K_mul_H (b⁻¹ * a))
        linarith
    rw [N.dist_of_ne hac]
    by_cases hab : a = b
    · subst hab; simp [dist, hac]
    by_cases hbc : b = c
    · subst hbc; simp [dist, hab]
    rw [N.dist_of_ne hab, N.dist_of_ne hbc, ← log_mul (by nlinarith [N.one_le_K_mul_H (a⁻¹ * b)])
      (by nlinarith [N.one_le_K_mul_H (b⁻¹ * c)])]
    refine log_le_log (by nlinarith [N.one_le_K_mul_H (a⁻¹ * c)]) ?_
    have := N.H_mul_le (a⁻¹ * b) (b⁻¹ * c)
    rw [show a⁻¹ * b * (b⁻¹ * c) = a⁻¹ * c by group] at this
    have hK := N.one_le_K
    have h1 := N.H_pos (a⁻¹ * b)
    have h2 := N.H_pos (b⁻¹ * c)
    nlinarith

lemma dist_left_inv (a g h : Γ) : N.dist (a * g) (a * h) = N.dist g h := by
  by_cases hgh : g = h
  · subst hgh; simp [dist]
  · rw [N.dist_of_ne hgh, N.dist_of_ne (fun h' => hgh (mul_left_cancel h')), mul_inv_rev,
      show g⁻¹ * a⁻¹ * (a * h) = g⁻¹ * h by group]

theorem leftInvPseudoMetric : LeftInvPseudoMetric N.dist :=
  { N.isPseudoMetric with left_inv := N.dist_left_inv }

/-- The four-point inequality for `d` gives the hypotheses of Theorem A. -/
theorem leftInvFourPoint {δ : ℝ} (h4 : FourPoint N.dist δ) (hδ : 0 ≤ δ) :
    LeftInvFourPoint N.dist δ :=
  { N.leftInvPseudoMetric with fourPoint := h4, delta_nonneg := hδ }

/-- The growth rate `λ(g) = exp τ`. -/
noncomputable def rate (g : Γ) : ℝ := exp (translationLength N.dist g)

variable {g : Γ}

lemma orbitLen_eq (hg : ∀ n : ℕ, 0 < n → g ^ n ≠ 1) {n : ℕ} (hn : 0 < n) :
    orbitLen N.dist g n = log (N.K * N.H (g ^ n)) := by
  rw [orbitLen, N.dist_of_ne (Ne.symm (hg n hn)), inv_one, one_mul]

lemma exp_orbitLen (hg : ∀ n : ℕ, 0 < n → g ^ n ≠ 1) {n : ℕ} (hn : 0 < n) :
    exp (orbitLen N.dist g n) = N.K * N.H (g ^ n) := by
  rw [N.orbitLen_eq hg hn, exp_log (by nlinarith [N.one_le_K_mul_H (g ^ n)])]

/-- `log H(gⁿ) / n → τ`. -/
theorem tendsto_log_div (hg : ∀ n : ℕ, 0 < n → g ^ n ≠ 1) :
    Tendsto (fun n : ℕ => log (N.H (g ^ n)) / n) atTop (𝓝 (translationLength N.dist g)) := by
  have hK : 0 < N.K := one_pos.trans_le N.one_le_K
  have h := (N.leftInvPseudoMetric.tendsto_translationLength g).sub
    (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop : Tendsto
      (fun n : ℕ => log N.K / (n : ℝ)) atTop (𝓝 0))
  rw [sub_zero] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  rw [N.orbitLen_eq hg hn, log_mul hK.ne' (N.H_pos _).ne', add_div]
  ring

/-- `H(gⁿ)^{1/n} → λ(g)`. -/
theorem tendsto_rate (hg : ∀ n : ℕ, 0 < n → g ^ n ≠ 1) :
    Tendsto (fun n : ℕ => N.H (g ^ n) ^ (n : ℝ)⁻¹) atTop (𝓝 (N.rate g)) :=
  tendsto_rpow_inv_of_log_div (fun _ => N.H_pos _) (N.tendsto_log_div hg)

lemma one_le_rate : 1 ≤ N.rate g := one_le_exp (N.leftInvPseudoMetric.translationLength_nonneg g)

/-- `λⁿ ≤ K H(gⁿ)` for `n ≥ 1`. -/
theorem rate_pow_le (hg : ∀ n : ℕ, 0 < n → g ^ n ≠ 1) {n : ℕ} (hn : 0 < n) :
    N.rate g ^ n ≤ N.K * N.H (g ^ n) := by
  rw [rate, ← exp_nat_mul, ← N.exp_orbitLen hg hn]
  exact exp_le_exp.2 (N.leftInvPseudoMetric.mul_le_orbitLen g n)

lemma log_doubling_iff (hg : ∀ n : ℕ, 0 < n → g ^ n ≠ 1) {c : ℝ} {k : ℕ} (hk : 0 < k) :
    orbitLen N.dist g k + c < orbitLen N.dist g (2 * k) ↔
      exp c * N.H (g ^ k) < N.H (g ^ (2 * k)) := by
  have hK : 0 < N.K := one_pos.trans_le N.one_le_K
  rw [N.orbitLen_eq hg hk, N.orbitLen_eq hg (by omega), ← exp_lt_exp, exp_add,
    exp_log (by nlinarith [N.one_le_K_mul_H (g ^ k)]),
    exp_log (by nlinarith [N.one_le_K_mul_H (g ^ (2 * k))])]
  constructor <;> intro h <;> nlinarith [exp_pos c]

lemma log_doubling_le_iff (hg : ∀ n : ℕ, 0 < n → g ^ n ≠ 1) {c : ℝ} {k : ℕ} (hk : 0 < k) :
    orbitLen N.dist g k + c ≤ orbitLen N.dist g (2 * k) ↔
      exp c * N.H (g ^ k) ≤ N.H (g ^ (2 * k)) := by
  have hK : 0 < N.K := one_pos.trans_le N.one_le_K
  rw [N.orbitLen_eq hg hk, N.orbitLen_eq hg (by omega), ← exp_le_exp, exp_add,
    exp_log (by nlinarith [N.one_le_K_mul_H (g ^ k)]),
    exp_log (by nlinarith [N.one_le_K_mul_H (g ^ (2 * k))])]
  constructor <;> intro h <;> nlinarith [exp_pos c]

variable {δ : ℝ} (h4 : FourPoint N.dist δ) (hδ : 0 ≤ δ) (hg : ∀ n : ℕ, 0 < n → g ^ n ≠ 1)
include h4 hδ hg

/-- **1. The test.** `λ(g) > 1` if and only if `H_{2k} > e^{2δ} H_k` for some `k ≥ 1`. -/
theorem one_lt_rate_iff :
    1 < N.rate g ↔ ∃ k : ℕ, 0 < k ∧ exp (2 * δ) * N.H (g ^ k) < N.H (g ^ (2 * k)) := by
  have hd := N.leftInvFourPoint h4 hδ
  rw [rate, one_lt_exp_iff]
  constructor
  · intro hτ
    obtain ⟨k, hk, -, h2⟩ := hd.exists_doubling_of_pos g hτ
    exact ⟨k, hk, (N.log_doubling_iff hg hk).1 h2⟩
  · rintro ⟨k, hk, h⟩
    have h2 := (N.log_doubling_iff hg hk).2 h
    have := hd.le_translationLength g hk h2
    have hk' : (0 : ℝ) < k := by exact_mod_cast hk
    exact lt_of_lt_of_le (div_pos (by linarith) hk') this

/-- **3. Zero entropy: the test fails.** If `λ(g) = 1`, then `H_{2k} ≤ e^{2δ} H_k` for all
`k ≥ 1`. -/
theorem doubling_of_rate_eq_one (h1 : N.rate g = 1) {k : ℕ} (hk : 0 < k) :
    N.H (g ^ (2 * k)) ≤ exp (2 * δ) * N.H (g ^ k) := by
  by_contra h
  push Not at h
  have := (N.one_lt_rate_iff h4 hδ hg).2 ⟨k, hk, h⟩
  linarith

/-- **3. Zero entropy: polynomial growth.** If `λ(g) = 1`, then `H_n ≤ H_1 n^s` for `n ≥ 1`, with
`s = (2δ + log(K H_1)) / log 2`. -/
theorem le_poly_of_rate_eq_one (h1 : N.rate g = 1) {n : ℕ} (hn : 0 < n) :
    N.H (g ^ n) ≤ N.H g * (n : ℝ) ^ ((2 * δ + log (N.K * N.H g)) / log 2) := by
  have hd := N.leftInvFourPoint h4 hδ
  have hτ : translationLength N.dist g = 0 := by
    rw [rate, exp_eq_one_iff] at h1; exact h1
  have hb := hd.orbitLen_le_log g hτ n hn
  have hK : 0 < N.K := one_pos.trans_le N.one_le_K
  have hD1 : orbitLen N.dist g 1 = log (N.K * N.H g) := by rw [N.orbitLen_eq hg one_pos, pow_one]
  rw [hD1, N.orbitLen_eq hg hn] at hb
  have hs : 0 ≤ 2 * δ + log (N.K * N.H g) := by
    have := log_nonneg (N.one_le_K_mul_H g); linarith
  have hlog : (Nat.log 2 n : ℝ) * log 2 ≤ log n := by
    have h' : ((2 : ℝ) ^ Nat.log 2 n) ≤ n := by exact_mod_cast Nat.pow_log_le_self 2 hn.ne'
    have := log_le_log (by positivity) h'
    rwa [log_pow] at this
  have hl2 : 0 < log 2 := log_pos (by norm_num)
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have key : log (N.K * N.H (g ^ n)) ≤
      log (N.K * N.H g) + (2 * δ + log (N.K * N.H g)) / log 2 * log n := by
    have : (2 * δ + log (N.K * N.H g)) * Nat.log 2 n ≤
        (2 * δ + log (N.K * N.H g)) / log 2 * log n := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hl2, mul_assoc]
      exact mul_le_mul_of_nonneg_left hlog hs
    linarith
  have := exp_le_exp.2 key
  rw [exp_add, exp_log (N.K_mul_H_pos _), exp_log (N.K_mul_H_pos _), mul_comm _ (log n),
    ← rpow_def_of_pos hn', mul_assoc] at this
  exact le_of_mul_le_mul_left this hK

/-- **2. Positive entropy: the envelope with `s = 0`.** If `H_{2k₀} ≥ e^{4δ} H_{k₀}` and
`H_{2k₀} > e^{2δ} H_{k₀}`, then for all `n ≥ 1`, `λⁿ/K ≤ H_n ≤ B λⁿ` with
`B = e^{4δ} (H_{k₀}²/H_{2k₀}) max(1, K max_{1 ≤ r < k₀} H_r)`. -/
theorem le_envelope {k₀ : ℕ} (hk₀ : 0 < k₀)
    (h4' : exp (4 * δ) * N.H (g ^ k₀) ≤ N.H (g ^ (2 * k₀)))
    (h2' : exp (2 * δ) * N.H (g ^ k₀) < N.H (g ^ (2 * k₀))) {n : ℕ} (hn : 0 < n) :
    N.rate g ^ n / N.K ≤ N.H (g ^ n) ∧
      N.H (g ^ n) ≤ exp (4 * δ) * N.H (g ^ k₀) ^ 2 / N.H (g ^ (2 * k₀)) *
        (Finset.range k₀).sup' (by simp; omega)
          (fun r => if r = 0 then 1 else N.K * N.H (g ^ r)) * N.rate g ^ n := by
  have hd := N.leftInvFourPoint h4 hδ
  have hK : 0 < N.K := one_pos.trans_le N.one_le_K
  refine ⟨by rw [div_le_iff₀ hK, mul_comm]; exact N.rate_pow_le hg hn, ?_⟩
  have h4 := (N.log_doubling_le_iff hg hk₀).2 h4'
  have h2 := (N.log_doubling_iff hg hk₀).2 h2'
  have hb := exp_le_exp.2 (hd.orbitLen_le_add g hk₀ h4 h2 n)
  have hM : exp ((Finset.range k₀).sup' (by simp; omega) (orbitLen N.dist g)) =
      (Finset.range k₀).sup' (by simp; omega)
        (fun r => if r = 0 then 1 else N.K * N.H (g ^ r)) := by
    rw [Finset.apply_sup'_eq_sup'_comp _ exp (fun x y => exp_monotone.map_max)]
    refine Finset.sup'_congr _ rfl fun r _ => ?_
    rcases Nat.eq_zero_or_pos r with rfl | hr
    · simp [hd.orbitLen_zero g]
    · simp [Function.comp, N.exp_orbitLen hg hr, hr.ne']
  rw [N.exp_orbitLen hg hn, exp_add, exp_add, exp_sub, exp_add, hM, exp_nat_mul,
    show (2 : ℝ) * orbitLen N.dist g k₀ = orbitLen N.dist g k₀ + orbitLen N.dist g k₀ by ring,
    exp_add, N.exp_orbitLen hg hk₀, N.exp_orbitLen hg (by omega)] at hb
  have hH2 := N.H_pos (g ^ (2 * k₀))
  have hr : N.K * N.H (g ^ n) ≤ N.K * (exp (4 * δ) * N.H (g ^ k₀) ^ 2 / N.H (g ^ (2 * k₀)) *
      (Finset.range k₀).sup' (by simp; omega)
        (fun r => if r = 0 then 1 else N.K * N.H (g ^ r)) * N.rate g ^ n) := by
    refine hb.trans (le_of_eq ?_)
    rw [rate]
    field_simp
  exact le_of_mul_le_mul_left hr hK

omit h4 hδ hg in
/-- The constant of the envelope is at most `H_{k₀} max(1, K max_{1 ≤ r < k₀} H_r)`. -/
theorem envelope_const_le {k₀ : ℕ} (hk₀ : 0 < k₀)
    (h4' : exp (4 * δ) * N.H (g ^ k₀) ≤ N.H (g ^ (2 * k₀))) :
    exp (4 * δ) * N.H (g ^ k₀) ^ 2 / N.H (g ^ (2 * k₀)) *
        (Finset.range k₀).sup' (by simp; omega)
          (fun r => if r = 0 then 1 else N.K * N.H (g ^ r)) ≤
      N.H (g ^ k₀) * (Finset.range k₀).sup' (by simp; omega)
          (fun r => if r = 0 then 1 else N.K * N.H (g ^ r)) := by
  have hM : 0 ≤ (Finset.range k₀).sup' (by simp; omega)
      (fun r => if r = 0 then 1 else N.K * N.H (g ^ r)) :=
    zero_le_one.trans (Finset.le_sup'_of_le _ (Finset.mem_range.2 hk₀) (by simp))
  refine mul_le_mul_of_nonneg_right ?_ hM
  rw [div_le_iff₀ (N.H_pos _), sq, ← mul_assoc]
  nlinarith [N.H_pos (g ^ k₀)]

/-- **4. The stopping rule.** Under the hypotheses of `le_envelope`, with `B` its constant,
`(H_n / B)^{1/n} ≤ λ ≤ (K H_n)^{1/n}` for every `n ≥ 1`. -/
theorem rate_mem_Icc {k₀ : ℕ} (hk₀ : 0 < k₀)
    (h4' : exp (4 * δ) * N.H (g ^ k₀) ≤ N.H (g ^ (2 * k₀)))
    (h2' : exp (2 * δ) * N.H (g ^ k₀) < N.H (g ^ (2 * k₀))) {n : ℕ} (hn : 0 < n) :
    (N.H (g ^ n) / (exp (4 * δ) * N.H (g ^ k₀) ^ 2 / N.H (g ^ (2 * k₀)) *
        (Finset.range k₀).sup' (by simp; omega)
          (fun r => if r = 0 then 1 else N.K * N.H (g ^ r)))) ^ (n : ℝ)⁻¹ ≤ N.rate g ∧
      N.rate g ≤ (N.K * N.H (g ^ n)) ^ (n : ℝ)⁻¹ := by
  have hrate : 0 ≤ N.rate g := zero_le_one.trans N.one_le_rate
  have hB : 0 < exp (4 * δ) * N.H (g ^ k₀) ^ 2 / N.H (g ^ (2 * k₀)) *
      (Finset.range k₀).sup' (by simp; omega)
        (fun r => if r = 0 then 1 else N.K * N.H (g ^ r)) := by
    have hM : 0 < (Finset.range k₀).sup' (by simp; omega)
        (fun r => if r = 0 then 1 else N.K * N.H (g ^ r)) :=
      zero_lt_one.trans_le (Finset.le_sup'_of_le _ (Finset.mem_range.2 hk₀) (by simp))
    have := N.H_pos (g ^ k₀)
    have := N.H_pos (g ^ (2 * k₀))
    positivity
  obtain ⟨hlow, hup⟩ := N.le_envelope h4 hδ hg hk₀ h4' h2' hn
  have hK : 0 < N.K := one_pos.trans_le N.one_le_K
  constructor
  · calc _ ≤ (N.rate g ^ n) ^ (n : ℝ)⁻¹ := by
          refine rpow_le_rpow (div_nonneg (N.H_pos _).le hB.le) ?_ (by positivity)
          rw [div_le_iff₀ hB, mul_comm]; exact hup
      _ = N.rate g := pow_rpow_inv_natCast hrate hn.ne'
  · calc N.rate g = (N.rate g ^ n) ^ (n : ℝ)⁻¹ := (pow_rpow_inv_natCast hrate hn.ne').symm
      _ ≤ _ := rpow_le_rpow (by positivity) (by rwa [div_le_iff₀ hK, mul_comm] at hlow)
          (by positivity)

omit h4 hδ hg in
/-- **The transfer step for a norm `ν`.** If the distance `log K + ν(g⁻¹h)` satisfies the
four-point inequality with `δ` and `|log H(g) - ν(g)| ≤ γ` for `g ≠ 1`, then `d` satisfies it with
`δ + 2γ`. -/
theorem fourPoint_of_log_approx [DecidableEq Γ] {ν : Γ → ℝ} {γ : ℝ} (hδ : 0 ≤ δ) (hγ : 0 ≤ γ)
    (h4 : FourPoint (fun g h => if g = h then 0 else log N.K + ν (g⁻¹ * h)) δ)
    (happrox : ∀ g, g ≠ 1 → |log (N.H g) - ν g| ≤ γ) : FourPoint N.dist (δ + 2 * γ) := by
  refine fourPoint_of_abs_sub_le N.isPseudoMetric h4 hδ hγ fun x y hxy => ?_
  have hK : 0 < N.K := one_pos.trans_le N.one_le_K
  simp only [hxy, ↓reduceIte]
  rw [N.dist_of_ne hxy, log_mul hK.ne' (N.H_pos _).ne',
    show log N.K + log (N.H (x⁻¹ * y)) - (log N.K + ν (x⁻¹ * y)) =
      log (N.H (x⁻¹ * y)) - ν (x⁻¹ * y) by ring]
  exact happrox _ (fun h => hxy (inv_mul_eq_one.1 h))

end GrowthNorm

end Gromov

/-! ### The norm of a split generator -/

namespace MassComparisonHypotheses

variable {Obj Γ Stab κ : Type*} [Group Γ] [MulAction Γ Obj] [MulAction Γ Stab] [Fintype κ]
  (I : MassComparisonHypotheses Obj Γ Stab κ)

/-- `H(gh) ≤ K H(g) H(h)`, from the diagonal estimate. -/
theorem H_mul_le (g h : Γ) : I.H (g * h) ≤ I.K * I.H g * I.H h := by
  simp only [H]
  rw [mul_smul, I.hom_G_smul]
  calc I.hom (g⁻¹ • I.G) (h • I.G)
      ≤ I.K * I.hom (g⁻¹ • I.G) I.G * I.hom I.G (h • I.G) := I.hom_diag _ _
    _ = I.K * I.hom I.G (g • I.G) * I.hom I.G (h • I.G) := by
      rw [I.hom_smul_left, inv_inv]

/-- The norm `H(g) = h(G, gG)` with the constant `max K 1`. -/
noncomputable def toGrowthNorm : Gromov.GrowthNorm Γ where
  H := I.H
  K := max I.K 1
  one_le_K := le_max_right _ _
  one_le_H := I.one_le_hom_G
  H_inv := I.H_inv
  H_mul_le g h := (I.H_mul_le g h).trans (by
    have := (I.H_pos g).le
    have := (I.H_pos h).le
    gcongr
    exact le_max_left _ _)

/-- For `g` of infinite order the translation length of `d` is the categorical entropy. -/
theorem hcat_eq_translationLength {g : Γ} (hg : ∀ n : ℕ, 0 < n → g ^ n ≠ 1) :
    I.hcat g = Gromov.translationLength I.toGrowthNorm.dist g :=
  tendsto_nhds_unique (I.tendsto_hcat g) (I.toGrowthNorm.tendsto_log_div hg)

end MassComparisonHypotheses
