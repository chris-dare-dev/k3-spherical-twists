/-
Copyright (c) 2026 Chris Dare. All rights reserved.
Released under the MIT license.
-/
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import K3Twists.Analysis.SpecialFunctions.SinhRatio

/-!
# The bound from classes for a general pair of points

Let `θ > 1`, `λ = θ²`, `h = log λ`, and let `p`, `q` be the pair of points of a stability
condition in the coordinate in which the composite `Φ` of the two twists is `r ↦ λr`
(`UpperHalfPlane.pairPoint`). Two families of classes bound the displacement of `Φ` from below:

* the far classes, through `ψ(r) = log (|λr - p| |λr - q| / (λ |r - p| |r - q|))`, `r ∈ ℝ`
  (`Real.classPsi`), with `E₊ = sup ψ` and `E₋ = -inf ψ`;
* the holes `iθᵏ` on the axis, through `ρ_k = log (|λθᵏ + pq/(λθᵏ)| / |θᵏ + pq/θᵏ|)`
  (`Real.axisRatioC`), with `R₊ = sup ρ_k` and `R₋ = sup (-ρ_k)`.

This file proves:

* `Real.axisRatioC_eq`: **formula (1)**. Writing `pq = -c² e^{iω}` with `c > 0`,
  `ρ_k = ½ log ((cosh (2t_k + 2h) - cos ω) / (cosh 2t_k - cos ω))` with `t_k = k h/2 - log c`; so
  the holes on the axis see the pair only through `pq`. At `ω = 0` this is `Real.axisRatio`
  (`Real.axisRatioC_neg_sq`);
* `Real.mul_im_eq_zero_and_mul_re_neg`: **if `E₊ = E₋ = h` then `pq < 0`**. The bounds `ψ ≤ h`
  and `ψ ≥ -h` on all of `ℝ` force the first-order terms of `ψ` at `∞` and at `0` to vanish:
  `Re (p + q) = 0` and `Re p/|p|² + Re q/|q|² = 0`; so `Re p = Re q = 0`, or `q = -p̄`.

Not here: the strict inequality `inf B > h` over all pairs, which needs the lower semicontinuity
of `B` and a compactness argument over the closed half-plane with three cases at the boundary.
-/

open Complex Real

namespace Real

/-! ### Formula (1) -/

/-- `ρ_k = log (|λθᵏ + w/(λθᵏ)| / |θᵏ + w/θᵏ|)` with `λ = θ²` and `w = pq`: the logarithmic ratio
at the hole `iθᵏ` on the axis. -/
noncomputable def axisRatioC (θ : ℝ) (w : ℂ) (k : ℤ) : ℝ :=
  log (‖((θ ^ 2 * θ ^ k : ℝ) : ℂ) + w / ((θ ^ 2 * θ ^ k : ℝ) : ℂ)‖ /
    ‖((θ ^ k : ℝ) : ℂ) + w / ((θ ^ k : ℝ) : ℂ)‖)

/-- `|x - c² e^{iω}/x|² = 2c² (cosh (2 log (x/c)) - cos ω)` for `x, c > 0`. -/
lemma norm_sq_add_div {x c : ℝ} (hx : 0 < x) (hc : 0 < c) (ω : ℝ) :
    ‖(x : ℂ) + -(c : ℂ) ^ 2 * Complex.exp (ω * I) / (x : ℂ)‖ ^ 2 =
      2 * c ^ 2 * (cosh (2 * log (x / c)) - Real.cos ω) := by
  rw [Complex.sq_norm, normSq_apply]
  have hx' : (x : ℂ) ≠ 0 := by exact_mod_cast hx.ne'
  have hre : ((x : ℂ) + -(c : ℂ) ^ 2 * Complex.exp (ω * I) / (x : ℂ)).re =
      x - c ^ 2 * Real.cos ω / x := by
    rw [add_re, ofReal_re, div_ofReal_re, neg_mul, neg_re, mul_re, exp_ofReal_mul_I_re,
      exp_ofReal_mul_I_im]
    simp [sq]
    ring
  have him : ((x : ℂ) + -(c : ℂ) ^ 2 * Complex.exp (ω * I) / (x : ℂ)).im =
      -(c ^ 2 * Real.sin ω / x) := by
    rw [add_im, ofReal_im, div_ofReal_im, neg_mul, neg_im, mul_im, exp_ofReal_mul_I_re,
      exp_ofReal_mul_I_im]
    simp [sq]
    ring
  rw [hre, him, cosh_eq, show 2 * log (x / c) = log ((x / c) ^ 2) by
    rw [log_pow]; push_cast; ring, exp_neg, exp_log (by positivity)]
  have hs := sin_sq_add_cos_sq ω
  field_simp
  linear_combination c ^ 4 * hs

/-- **Formula (1)**: for `pq = -c² e^{iω}`, `c > 0`,
`ρ_k = ½ log ((cosh (2t_k + 2h) - cos ω) / (cosh 2t_k - cos ω))`, `h = 2 log θ`,
`t_k = k h/2 - log c`. -/
theorem axisRatioC_eq {θ c : ℝ} (hθ : 0 < θ) (hc : 0 < c) (ω : ℝ) (k : ℤ) :
    axisRatioC θ (-(c : ℂ) ^ 2 * Complex.exp (ω * I)) k =
      (1 / 2) * log ((cosh (2 * (k * (2 * log θ) / 2 - log c) + 2 * (2 * log θ)) - Real.cos ω) /
        (cosh (2 * (k * (2 * log θ) / 2 - log c)) - Real.cos ω)) := by
  have hk : 0 < θ ^ k := zpow_pos hθ k
  have hN := norm_sq_add_div (x := θ ^ 2 * θ ^ k) (mul_pos (pow_pos hθ 2) hk) hc ω
  have hD := norm_sq_add_div (x := θ ^ k) hk hc ω
  have e1 : 2 * log (θ ^ 2 * θ ^ k / c) = 2 * (k * (2 * log θ) / 2 - log c) + 2 * (2 * log θ) := by
    rw [log_div (mul_pos (pow_pos hθ 2) hk).ne' hc.ne', log_mul (pow_pos hθ 2).ne' hk.ne', log_pow,
      log_zpow]
    push_cast; ring
  have e2 : 2 * log (θ ^ k / c) = 2 * (k * (2 * log θ) / 2 - log c) := by
    rw [log_div hk.ne' hc.ne', log_zpow]; ring
  rw [e1] at hN
  rw [e2] at hD
  have hA : 0 ≤ cosh (2 * (k * (2 * log θ) / 2 - log c) + 2 * (2 * log θ)) - Real.cos ω := by
    linarith [one_le_cosh (2 * (k * (2 * log θ) / 2 - log c) + 2 * (2 * log θ)),
      Real.cos_le_one ω]
  have hB : 0 ≤ cosh (2 * (k * (2 * log θ) / 2 - log c)) - Real.cos ω := by
    linarith [one_le_cosh (2 * (k * (2 * log θ) / 2 - log c)), Real.cos_le_one ω]
  have hc2 : 0 < 2 * c ^ 2 := by positivity
  rw [axisRatioC, ← sqrt_sq (norm_nonneg _), ← sqrt_sq (norm_nonneg (((θ ^ k : ℝ) : ℂ) + _)),
    hN, hD, ← sqrt_div' _ (mul_nonneg hc2.le hB), log_sqrt (div_nonneg (mul_nonneg hc2.le hA)
      (mul_nonneg hc2.le hB)), mul_div_mul_left _ _ hc2.ne']
  ring

/-- At `ω = 0` the general ratio is `Real.axisRatio`. -/
theorem axisRatioC_neg_sq (θ c : ℝ) (k : ℤ) :
    axisRatioC θ (-(c : ℂ) ^ 2) k = axisRatio θ c k := by
  rw [axisRatioC, axisRatio]
  congr 1
  rw [← ofReal_pow, ← ofReal_neg, ← ofReal_div, ← ofReal_add, ← ofReal_div, ← ofReal_add,
    norm_real, norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
  congr 2 <;> ring

/-! ### No pair has `E₊ = E₋ = h` unless `pq < 0` -/

/-- `ψ(r) = log (|λr - p| |λr - q| / (λ |r - p| |r - q|))`, the logarithmic ratio of a far class in
the direction of the boundary point `r`. -/
noncomputable def classPsi (l : ℝ) (p q : ℂ) (r : ℝ) : ℝ :=
  log (‖((l * r : ℝ) : ℂ) - p‖ * ‖((l * r : ℝ) : ℂ) - q‖ / (l * (‖(r : ℂ) - p‖ * ‖(r : ℂ) - q‖)))

/-- A continuous `g` with `s g(s) ≥ 0` for all `s ≠ 0` vanishes at `0`. -/
lemma eq_zero_of_forall_mul_nonneg {g : ℝ → ℝ} (hg : Continuous g)
    (h : ∀ s ≠ 0, 0 ≤ s * g s) : g 0 = 0 := by
  by_contra hne
  obtain ⟨δ, hδ, hball⟩ := Metric.continuous_iff.1 hg 0 |g 0| (abs_pos.2 hne)
  have key : ∀ s, |s| < δ → 0 < g s * g 0 := by
    intro s hs
    have := hball s (by rwa [Real.dist_eq, sub_zero])
    rw [Real.dist_eq] at this
    rcases lt_or_gt_of_ne hne with h0 | h0
    · rw [abs_of_neg h0] at this
      have := (abs_lt.1 this).2
      nlinarith
    · rw [abs_of_pos h0] at this
      have := (abs_lt.1 this).1
      nlinarith
  have hs : |δ / 2| < δ := by rw [abs_of_pos (by positivity)]; linarith
  have hs' : |-(δ / 2)| < δ := by rwa [abs_neg]
  rcases lt_or_gt_of_ne hne with h0 | h0
  · have h1 := key (δ / 2) hs
    have h2 := h (δ / 2) (by positivity)
    have : g (δ / 2) < 0 := by nlinarith
    nlinarith
  · have h1 := key (-(δ / 2)) hs'
    have h2 := h (-(δ / 2)) (by have : 0 < δ / 2 := by positivity
                                exact (show -(δ / 2) < 0 by linarith).ne)
    have : 0 < g (-(δ / 2)) := by nlinarith
    nlinarith

lemma normSq_ofReal_sub (x : ℝ) (p : ℂ) :
    ‖(x : ℂ) - p‖ ^ 2 = x ^ 2 - 2 * p.re * x + (p.re ^ 2 + p.im ^ 2) := by
  rw [Complex.sq_norm, normSq_apply]
  simp
  ring

lemma norm_ofReal_sub_pos (x : ℝ) {p : ℂ} (hp : 0 < p.im) : 0 < ‖(x : ℂ) - p‖ := by
  apply norm_pos_iff.2
  intro h
  have := congrArg Complex.im h
  simp at this
  linarith

/-- `ψ ≤ log λ` gives `|λr - p|² |λr - q|² ≤ λ⁴ |r - p|² |r - q|²`. -/
lemma sq_le_of_classPsi_le {l : ℝ} (hl : 1 < l) {p q : ℂ} (hp : 0 < p.im) (hq : 0 < q.im)
    {r : ℝ} (h : classPsi l p q r ≤ log l) :
    (‖((l * r : ℝ) : ℂ) - p‖ ^ 2) * ‖((l * r : ℝ) : ℂ) - q‖ ^ 2 ≤
      l ^ 4 * (‖(r : ℂ) - p‖ ^ 2 * ‖(r : ℂ) - q‖ ^ 2) := by
  have h1 := norm_ofReal_sub_pos (l * r) hp
  have h2 := norm_ofReal_sub_pos (l * r) hq
  have h3 := norm_ofReal_sub_pos r hp
  have h4 := norm_ofReal_sub_pos r hq
  have hl0 : 0 < l := by linarith
  rw [classPsi, log_le_log_iff (by positivity) hl0, div_le_iff₀ (by positivity)] at h
  have := pow_le_pow_left₀ (by positivity) h 2
  nlinarith

/-- `ψ ≥ -log λ` gives `|r - p|² |r - q|² ≤ |λr - p|² |λr - q|²`. -/
lemma sq_le_of_neg_le_classPsi {l : ℝ} (hl : 1 < l) {p q : ℂ} (hp : 0 < p.im) (hq : 0 < q.im)
    {r : ℝ} (h : -log l ≤ classPsi l p q r) :
    (‖(r : ℂ) - p‖ ^ 2) * ‖(r : ℂ) - q‖ ^ 2 ≤
      ‖((l * r : ℝ) : ℂ) - p‖ ^ 2 * ‖((l * r : ℝ) : ℂ) - q‖ ^ 2 := by
  have h1 := norm_ofReal_sub_pos (l * r) hp
  have h2 := norm_ofReal_sub_pos (l * r) hq
  have h3 := norm_ofReal_sub_pos r hp
  have h4 := norm_ofReal_sub_pos r hq
  have hl0 : 0 < l := by linarith
  rw [classPsi, ← log_inv, log_le_log_iff (by positivity) (by positivity),
    le_div_iff₀ (by positivity)] at h
  have h' : ‖(r : ℂ) - p‖ * ‖(r : ℂ) - q‖ ≤ ‖((l * r : ℝ) : ℂ) - p‖ * ‖((l * r : ℝ) : ℂ) - q‖ := by
    have : l⁻¹ * (l * (‖(r : ℂ) - p‖ * ‖(r : ℂ) - q‖)) = ‖(r : ℂ) - p‖ * ‖(r : ℂ) - q‖ := by
      field_simp
    linarith
  have := pow_le_pow_left₀ (by positivity) h' 2
  nlinarith

/-- **If `E₊ = E₋ = h` then `pq < 0`.** For `λ > 1` and `p`, `q` in the upper half-plane, if
`-log λ ≤ ψ ≤ log λ` on all of `ℝ` (that is, `E₊ ≤ h` and `E₋ ≤ h`; one always has `E± ≥ h`),
then `pq` is a negative real number. -/
theorem mul_im_eq_zero_and_mul_re_neg {l : ℝ} (hl : 1 < l) {p q : ℂ} (hp : 0 < p.im)
    (hq : 0 < q.im) (hup : ∀ r : ℝ, classPsi l p q r ≤ log l)
    (hlow : ∀ r : ℝ, -log l ≤ classPsi l p q r) :
    (p * q).im = 0 ∧ (p * q).re < 0 := by
  set a₁ := p.re
  set b₁ := p.im
  set a₂ := q.re
  set b₂ := q.im
  set m₁ := a₁ ^ 2 + b₁ ^ 2
  set m₂ := a₂ ^ 2 + b₂ ^ 2
  have hl0 : 0 < l := by linarith
  -- at `∞`: `Re (p + q) = 0`
  let g : ℝ → ℝ := fun s ↦
    l ^ 4 * ((-2 * a₁ + m₁ * s) + (-2 * a₂ + m₂ * s) + s * (-2 * a₁ + m₁ * s) * (-2 * a₂ + m₂ * s))
      - l ^ 2 * ((-2 * l * a₁ + m₁ * s) + (-2 * l * a₂ + m₂ * s))
      - s * (-2 * l * a₁ + m₁ * s) * (-2 * l * a₂ + m₂ * s)
  have hg : Continuous g := by fun_prop
  have hg0 := eq_zero_of_forall_mul_nonneg hg fun s hs ↦ by
    have h := sq_le_of_classPsi_le hl hp hq (hup s⁻¹)
    rw [normSq_ofReal_sub, normSq_ofReal_sub, normSq_ofReal_sub, normSq_ofReal_sub] at h
    have hs4 : 0 < s ^ 4 := by positivity
    have key : s * g s = s ^ 4 * (l ^ 4 * (((s⁻¹) ^ 2 - 2 * a₁ * s⁻¹ + m₁) *
        ((s⁻¹) ^ 2 - 2 * a₂ * s⁻¹ + m₂)) - ((l * s⁻¹) ^ 2 - 2 * a₁ * (l * s⁻¹) + m₁) *
        ((l * s⁻¹) ^ 2 - 2 * a₂ * (l * s⁻¹) + m₂)) := by
      simp only [g]
      field_simp
      ring
    rw [key]
    exact mul_nonneg hs4.le (by linarith)
  have hsum : a₁ + a₂ = 0 := by
    have : -2 * (a₁ + a₂) * (l ^ 4 - l ^ 3) = 0 := by simp only [g] at hg0; linarith
    have hl43 : l ^ 4 - l ^ 3 ≠ 0 := by
      have : l ^ 3 * (l - 1) ≠ 0 := mul_ne_zero (by positivity) (by linarith)
      intro h0; apply this; linarith
    have := mul_eq_zero.1 this
    rcases this with h0 | h0
    · linarith
    · exact absurd h0 hl43
  -- at `0`: `Re p |q|² + Re q |p|² = 0`
  let g₂ : ℝ → ℝ := fun r ↦
    m₁ * (-2 * l * a₂ + l ^ 2 * r) + m₂ * (-2 * l * a₁ + l ^ 2 * r) +
      r * (-2 * l * a₁ + l ^ 2 * r) * (-2 * l * a₂ + l ^ 2 * r)
      - (m₁ * (-2 * a₂ + r) + m₂ * (-2 * a₁ + r) + r * (-2 * a₁ + r) * (-2 * a₂ + r))
  have hg₂ : Continuous g₂ := by fun_prop
  have hg₂0 := eq_zero_of_forall_mul_nonneg hg₂ fun r _ ↦ by
    have h := sq_le_of_neg_le_classPsi hl hp hq (hlow r)
    rw [normSq_ofReal_sub, normSq_ofReal_sub, normSq_ofReal_sub, normSq_ofReal_sub] at h
    have key : r * g₂ r = ((l * r) ^ 2 - 2 * a₁ * (l * r) + m₁) *
        ((l * r) ^ 2 - 2 * a₂ * (l * r) + m₂) -
        (r ^ 2 - 2 * a₁ * r + m₁) * (r ^ 2 - 2 * a₂ * r + m₂) := by
      simp only [g₂]
      ring
    rw [key]
    linarith
  have hmix : a₁ * (m₂ - m₁) = 0 := by
    have : -2 * (l - 1) * (m₁ * a₂ + m₂ * a₁) = 0 := by simp only [g₂] at hg₂0; linarith
    have hl1 : -2 * (l - 1) ≠ 0 := by linarith
    have := (mul_eq_zero.1 this).resolve_left hl1
    have ha₂ : a₂ = -a₁ := by linarith
    rw [ha₂] at this
    linarith
  have hb : a₁ = 0 ∨ b₁ = b₂ := by
    rcases mul_eq_zero.1 hmix with h | h
    · exact Or.inl h
    · right
      have ha₂ : a₂ = -a₁ := by linarith
      have : b₂ ^ 2 = b₁ ^ 2 := by simp only [m₁, m₂, ha₂] at h; linarith
      have := (sq_eq_sq₀ hq.le hp.le).1 this
      exact this.symm
  have ha₂ : a₂ = -a₁ := by linarith
  refine ⟨?_, ?_⟩
  · rw [mul_im]
    change a₁ * b₂ + b₁ * a₂ = 0
    rcases hb with h | h
    · rw [ha₂, h]; ring
    · rw [ha₂, h]; ring
  · rw [mul_re]
    change a₁ * a₂ - b₁ * b₂ < 0
    rw [ha₂]
    nlinarith [sq_nonneg a₁, mul_pos hp hq]

end Real
