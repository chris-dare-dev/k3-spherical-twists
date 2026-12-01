/-
Copyright (c) 2026 Chris Dare. All rights reserved.
Released under the MIT license.
-/
import K3Twists.Analysis.SpecialFunctions.CoshChain
import K3Twists.GroupTheory.GroupAction.MassComparison
import Mathlib.Analysis.Subadditive
import Mathlib.Topology.MetricSpace.IsometricSMul

/-!
# The Hempel inequality and the entropy bound

**From a Hempel-type inequality to entropy.** Let `Γ` act by isometries on a pseudometric space
`Y`, and let `p ∈ Y`. The displacements `dist(p, gⁿ p)` are subadditive in `n`, so the asymptotic
translation length `τ(g) = lim dist(p, gⁿ p)/n` exists by Fekete's lemma
(`translationLength`, `tendsto_translationLength`). If a Hempel-type inequality

  `dist(p, g p) ≤ a log h(L, g L) + b` for every `g`

holds for a summand `L` of the split generator, then `h_cat(g) ≥ τ(g)/a` for every `g`
(`MassComparisonHypotheses.translationLength_div_le_hcat`): with `h(L, gⁿL) ≤ h(G, gⁿG)` the
inequality bounds `log h(G, gⁿG)/n` from below by `(dist(p, gⁿp) - b)/(an)`.

**A chain certificate.** `GeodesicChain` holds objects `A₀, …, A_k` along a broken geodesic of the
completed cover with segment lengths `c_i`, `h(A_i, A_{i+1}) = 2 cosh c_i`, and the rule at each
inner point: an integral turn gives `x_{j+1} ≥ 2 cosh(c_j) x_j - x_{j-1}` for `x_j = h(A₀, A_j)`,
and the first inner point gives `x₂ = n (2 cosh c₀)²` or `x₂ ≥ 2 cosh(c₁) x₁`. Under the
hypothesis `(N)` at the later fractional turns, `h(A₀, A_k) ≥ 2 cosh Σ c_i`
(`GeodesicChain.two_cosh_le_hom`), strictly for `k ≥ 2` (`GeodesicChain.two_cosh_lt_hom`): the
chain inequality `Real.two_cosh_chainLength_le` applied to the certificate. The inequality `(N)`
is an open statement, so it is a hypothesis of these theorems and not a field.
-/

open Filter Topology Real

/-! ### Asymptotic translation length -/

section TranslationLength

variable {Γ Y : Type*} [Group Γ] [PseudoMetricSpace Y] [MulAction Γ Y] [IsIsometricSMul Γ Y]

/-- The displacements `n ↦ dist(p, gⁿ p)` of an isometry are subadditive. -/
lemma subadditive_dist_pow_smul (p : Y) (g : Γ) :
    Subadditive fun n : ℕ => dist p (g ^ n • p) := by
  intro m n
  calc dist p (g ^ (m + n) • p) ≤ dist p (g ^ m • p) + dist (g ^ m • p) (g ^ (m + n) • p) :=
        dist_triangle _ _ _
    _ = dist p (g ^ m • p) + dist p (g ^ n • p) := by
        rw [pow_add, mul_smul, dist_smul]

/-- The asymptotic translation length `τ(g) = lim dist(p, gⁿ p)/n`. -/
noncomputable def translationLength (p : Y) (g : Γ) : ℝ :=
  (subadditive_dist_pow_smul p g).lim

/-- `dist(p, gⁿ p)/n → τ(g)`, by Fekete's lemma. -/
theorem tendsto_translationLength (p : Y) (g : Γ) :
    Tendsto (fun n : ℕ => dist p (g ^ n • p) / n) atTop (𝓝 (translationLength p g)) :=
  (subadditive_dist_pow_smul p g).tendsto_lim
    ⟨0, by rintro _ ⟨n, rfl⟩; exact div_nonneg dist_nonneg (Nat.cast_nonneg n)⟩

end TranslationLength

/-! ### The entropy bound -/

namespace MassComparisonHypotheses

variable {Obj Γ Stab κ : Type*} [Group Γ] [MulAction Γ Obj] [MulAction Γ Stab] [Fintype κ]
  (I : MassComparisonHypotheses Obj Γ Stab κ)

/-- `h(S_k, g S_k) ≤ h(G, g G)` for a summand `S_k` of the split generator `G`. -/
theorem hom_S_smul_le_H (k : κ) (g : Γ) : I.hom (I.S k) (g • I.S k) ≤ I.H g := by
  have hsum : ∀ V, I.hom (I.S k) V ≤ I.hom I.G V := fun V => by
    rw [I.hom_G]
    exact Finset.single_le_sum (f := fun j => I.hom (I.S j) V) (fun j _ => I.hom_nonneg _ _)
      (Finset.mem_univ k)
  calc I.hom (I.S k) (g • I.S k) = I.hom (I.S k) (g⁻¹ • I.S k) := by
        rw [← I.hom_smul g (I.S k) (g⁻¹ • I.S k), smul_inv_smul, I.hom_comm]
    _ ≤ I.hom I.G (g⁻¹ • I.S k) := hsum _
    _ = I.hom (g • I.G) (I.S k) := by rw [I.hom_smul_left]
    _ = I.hom (I.S k) (g • I.G) := I.hom_comm _ _
    _ ≤ I.hom I.G (g • I.G) := hsum _

variable {Y : Type*} [PseudoMetricSpace Y] [MulAction Γ Y] [IsIsometricSMul Γ Y]

/-- **The entropy bound from a Hempel-type inequality.** If
`dist(p, g p) ≤ a log h(S_k, g S_k) + b` for every `g`, with `a > 0` and `S_k` a summand of the
split generator, then `h_cat(Φ) ≥ τ(Φ)/a` for the asymptotic translation length `τ` of `Φ`. -/
theorem translationLength_div_le_hcat (p : Y) (k : κ) {a b : ℝ} (ha : 0 < a)
    (hhempel : ∀ g : Γ, dist p (g • p) ≤ a * log (I.hom (I.S k) (g • I.S k)) + b) (Φ : Γ) :
    translationLength p Φ / a ≤ I.hcat Φ := by
  have hlim : Tendsto (fun n : ℕ => (dist p (Φ ^ n • p) / n - b / n) / a) atTop
      (𝓝 ((translationLength p Φ - 0) / a)) :=
    ((tendsto_translationLength p Φ).sub (tendsto_const_div_atTop_nhds_zero_nat b)).div_const a
  rw [sub_zero] at hlim
  refine le_of_tendsto_of_tendsto hlim (I.tendsto_hcat Φ) ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hH := I.H_pos (Φ ^ n)
  have hlog : log (I.hom (I.S k) (Φ ^ n • I.S k)) ≤ log (I.H (Φ ^ n)) := by
    rcases (I.hom_nonneg (I.S k) (Φ ^ n • I.S k)).lt_or_eq with h | h
    · exact log_le_log h (I.hom_S_smul_le_H k _)
    · rw [← h, log_zero]
      exact log_nonneg (I.one_le_hom_G _)
  have h1 : dist p (Φ ^ n • p) - b ≤ a * log (I.H (Φ ^ n)) := by
    nlinarith [hhempel (Φ ^ n), mul_le_mul_of_nonneg_left hlog ha.le]
  rw [← sub_div, div_div, div_le_div_iff₀ (by positivity) hn']
  nlinarith [mul_le_mul_of_nonneg_right h1 hn'.le]

end MassComparisonHypotheses

/-! ### A chain certificate -/

/-- **A chain certificate along a broken geodesic.** Objects `A₀, …, A_k` (as a sequence) along a
geodesic of the completed cover of the punctured half-plane, through the cone points of `A_i`,
with segment lengths `c_i ≥ 0`, and the inequalities the chain inequality needs at each inner
point. `hom` is the total dimension of `Ext^*`. `IsIntegral j` says that the turn at `A_j` is an
integral multiple of `π`.

The fields `hom_succ`, `integral_step` and `first_integral` restate a part of the notes with no
published proof and no human review: `hom_succ` is the computation of `Ext^*` between spherical
objects that see each other, and `integral_step`, `first_integral` are the rule
`A_{j+1} = T_{A_j}^{±n} A_{j-1}` at an integral turn with the bound
`h(B, T_A^{±n} Y) ≥ n h(B, A) h(A, Y) - h(B, Y)` and its equality case at the first point.
`first_fractional` is the no-cancellation lemma on one side of a twist at the first point. No
field has an instance in the library: the missing input is the 2-Calabi–Yau category `D^b(X)` of
a K3 surface with its spherical twist functors and the completed cover of the stability space. -/
structure GeodesicChain (Obj : Type*) where
  /-- Total `Hom` dimension. -/
  hom : Obj → Obj → ℝ
  /-- The number of segments. -/
  k : ℕ
  /-- The objects of the chain. -/
  A : ℕ → Obj
  /-- The segment lengths. -/
  c : ℕ → ℝ
  c_nonneg : ∀ i, 0 ≤ c i
  /-- `A₀` is spherical: `h(A₀, A₀) = 2`. -/
  hom_self : hom (A 0) (A 0) = 2
  /-- `h(A_i, A_{i+1}) = 2 cosh c_i` for consecutive cone points, which see each other. -/
  hom_succ : ∀ i < k, hom (A i) (A (i + 1)) = 2 * cosh (c i)
  /-- The kind of turn at each inner point. -/
  IsIntegral : ℕ → Prop
  /-- An integral turn at `A_j`, `j ≥ 1`: `c_j = c_{j-1}` and
  `x_{j+1} ≥ 2 cosh(c_j) x_j - x_{j-1}`. -/
  integral_step : ∀ j, 1 ≤ j → j < k → IsIntegral j →
    c j = c (j - 1) ∧
      2 * cosh (c j) * hom (A 0) (A j) - hom (A 0) (A (j - 1)) ≤ hom (A 0) (A (j + 1))
  /-- An integral turn at `A₁`: `x₂ = n h(A₀, A₁)²` with `n ≥ 1`. -/
  first_integral : 2 ≤ k → IsIntegral 1 → ∃ n : ℕ, 1 ≤ n ∧ hom (A 0) (A 2) = n * hom (A 0) (A 1) ^ 2
  /-- A fractional turn at `A₁`: `x₂ ≥ 2 cosh(c₁) x₁`. -/
  first_fractional : 2 ≤ k → ¬ IsIntegral 1 → 2 * cosh (c 1) * hom (A 0) (A 1) ≤ hom (A 0) (A 2)

namespace GeodesicChain

variable {Obj : Type*} (Q : GeodesicChain Obj)

/-- The dimensions `x_j = h(A₀, A_j)`. -/
def x (j : ℕ) : ℝ := Q.hom (Q.A 0) (Q.A j)

/-- **Hypothesis `(N)` at the later fractional turns**, in the weak form the chain inequality
uses: `x_{j+1} ≥ 2 cosh(c_j) x_j - 2 cosh(d_j - c_j)`. -/
def SatisfiesN : Prop :=
  ∀ j, 2 ≤ j → j < Q.k → ¬ Q.IsIntegral j →
    2 * cosh (Q.c j) * Q.x j - 2 * cosh (chainLength Q.c j - Q.c j) ≤ Q.x (j + 1)

lemma chainStep (hN : Q.SatisfiesN) : ∀ j, 1 ≤ j → j < Q.k → ChainStep Q.c Q.x j := by
  intro j hj hjk
  by_cases hint : Q.IsIntegral j
  · exact Or.inl (Q.integral_step j hj hjk hint)
  · right
    rcases (show j = 1 ∨ 2 ≤ j by omega) with rfl | h2
    · have := Q.first_fractional (by omega) hint
      have hc : 0 ≤ 2 * cosh (chainLength Q.c 1 - Q.c 1) := by positivity
      simp only [x]
      linarith
    · exact hN j h2 hjk hint

lemma x_zero : Q.x 0 = 2 := Q.hom_self

lemma x_one (hk : 1 ≤ Q.k) : Q.x 1 = 2 * cosh (Q.c 0) := Q.hom_succ 0 hk

/-- **The Hempel inequality along a chain certificate:** `h(A₀, A_k) ≥ 2 cosh Σ_{i<k} c_i` under
`(N)` at the later fractional turns. -/
theorem two_cosh_le_hom (hN : Q.SatisfiesN) (hk : 1 ≤ Q.k) :
    2 * cosh (∑ i ∈ Finset.range Q.k, Q.c i) ≤ Q.hom (Q.A 0) (Q.A Q.k) :=
  two_cosh_chainLength_le Q.c_nonneg Q.x_zero (Q.x_one hk) (Q.chainStep hN) le_rfl

/-- The inequality is strict for `k ≥ 2`. -/
theorem two_cosh_lt_hom (hN : Q.SatisfiesN) (hk : 2 ≤ Q.k) :
    2 * cosh (∑ i ∈ Finset.range Q.k, Q.c i) < Q.hom (Q.A 0) (Q.A Q.k) := by
  have h2 : 2 ≤ chainExcess Q.c Q.x 2 := by
    by_cases hint : Q.IsIntegral 1
    · obtain ⟨n, hn, hx2⟩ := Q.first_integral hk hint
      have hc := (Q.integral_step 1 le_rfl (by omega) hint).1
      refine two_le_chainExcess_two_of_integral hc hn ?_
      simp only [x, hx2, Q.hom_succ 0 (by omega)]
    · exact two_le_chainExcess_two_of_fractional (Q.x_one (by omega))
        (Q.first_fractional hk hint)
  exact two_cosh_chainLength_lt Q.c_nonneg Q.x_zero (Q.x_one (by omega)) (Q.chainStep hN) h2 hk
    le_rfl

end GeodesicChain
