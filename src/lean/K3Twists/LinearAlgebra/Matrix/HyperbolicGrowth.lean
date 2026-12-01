/-
Copyright (c) 2026 Chris Dare. All rights reserved.
Released under the MIT license.
-/
import K3Twists.LinearAlgebra.Matrix.SignatureTwoOne
import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Instances.Matrix

/-!
# Exponential growth of a hyperbolic isometry in signature `(2, 1)`

Let `M` be an isometry of determinant one of a nondegenerate symmetric form on a space of
dimension three, with trace `t > 3`. Its characteristic polynomial is
`(X - 1)(X² - (t - 1)X + 1)` (`Matrix.charpoly_eq_of_isometry`), with the real roots `1`, `ρ` and
`ρ⁻¹`, where `ρ > 1` solves `ρ² - (t - 1)ρ + 1 = 0` (`Matrix.exists_hyperbolicRoot`). By
Cayley–Hamilton and Lagrange interpolation at `ρ`, `1`, `ρ⁻¹`,

  `ρ⁻ⁿ Mⁿ → Π_ρ = (M - 1)(M - ρ⁻¹) / ((ρ - 1)(ρ - ρ⁻¹))` (`Matrix.tendsto_inv_pow_smul_pow`),

the projection onto the eigenline of `ρ` along the other two eigenlines. Its kernel consists of the
sums of eigenvectors for `1` and `ρ⁻¹` (`Matrix.hyperbolicProj_mulVec_eq_zero_iff`). So for every
`v` outside the span of the other eigenvectors, `‖Mⁿ v‖ ≍ ρⁿ`: there are `0 < c ≤ C` with
`c ρⁿ ≤ ‖Mⁿ v‖ ≤ C ρⁿ` for `n` large (`Matrix.exists_bounds_norm_pow_mulVec`), and
`log ‖Mⁿ v‖ / n → log ρ` (`Matrix.tendsto_log_norm_pow_mulVec_div`). For the Mukai form of a K3
surface of Picard rank one this is the growth in the hyperbolic case, next to the quadratic growth
of the parabolic case (`Matrix.pow_eq_of_sub_one_pow_three`).

The same file records the rate given by the chain inequality: if `x_j ≥ 2 cosh d_j` along a chain
whose length grows at the rate `ℓ`, then `log x_j / j` has every limit at least `ℓ`
(`Real.le_of_tendsto_log_div_of_two_cosh_le`).
-/

open Polynomial Filter Topology

namespace Matrix

variable {G M : Matrix (Fin 3) (Fin 3) ℝ}

/-- **The root of modulus above one.** For `t > 3` the quadratic `X² - (t - 1)X + 1` has a root
`ρ > 1`; the other root is `ρ⁻¹`. -/
theorem exists_hyperbolicRoot {t : ℝ} (ht : 3 < t) :
    ∃ ρ : ℝ, 1 < ρ ∧ ρ ^ 2 - (t - 1) * ρ + 1 = 0 := by
  have hdisc : 0 ≤ (t - 1) ^ 2 - 4 := by nlinarith
  refine ⟨((t - 1) + Real.sqrt ((t - 1) ^ 2 - 4)) / 2, ?_, ?_⟩
  · have := Real.sqrt_nonneg ((t - 1) ^ 2 - 4)
    linarith
  · have hs := Real.sq_sqrt hdisc
    nlinarith

/-- The projection `Π_ρ = (M - 1)(M - ρ⁻¹)/((ρ - 1)(ρ - ρ⁻¹))` onto the eigenline of `ρ`. -/
noncomputable def hyperbolicProj (M : Matrix (Fin 3) (Fin 3) ℝ) (ρ : ℝ) :
    Matrix (Fin 3) (Fin 3) ℝ :=
  ((ρ - 1) * (ρ - ρ⁻¹))⁻¹ • aeval M ((X - 1) * (X - C ρ⁻¹))

/-- An eigenvalue relation from a factor of an annihilating polynomial. -/
lemma mul_aeval_eq_smul_of_aeval_eq_zero {a : ℝ} {q : ℝ[X]} (h : aeval M ((X - C a) * q) = 0) :
    M * aeval M q = a • aeval M q := by
  rw [map_mul, map_sub, aeval_X, aeval_C, Algebra.algebraMap_eq_smul_one, sub_mul,
    smul_mul_assoc, one_mul, sub_eq_zero] at h
  exact h

lemma pow_mul_aeval_eq_smul {a : ℝ} {q : ℝ[X]} (h : M * aeval M q = a • aeval M q) (n : ℕ) :
    M ^ n * aeval M q = a ^ n • aeval M q := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, mul_assoc, h, mul_smul_comm, ih, smul_smul, pow_succ, mul_comm a]

section Isometry

variable (hG : IsUnit G.det) (hM : Mᵀ * G * M = G) (hdet : M.det = 1) {ρ : ℝ}
  (hρ1 : 1 < ρ) (hρ : ρ ^ 2 - (M.trace - 1) * ρ + 1 = 0)

include hG hM hdet hρ1 hρ

/-- Cayley–Hamilton in factored form: `(M - 1)(M - ρ)(M - ρ⁻¹) = 0`. -/
theorem aeval_cubic_eq_zero : aeval M ((X - 1) * (X - C ρ) * (X - C ρ⁻¹)) = 0 := by
  have hρ0 : ρ ≠ 0 := by positivity
  have h1 : ρ + ρ⁻¹ = M.trace - 1 := by
    field_simp
    linarith
  have hq : (X - C ρ) * (X - C ρ⁻¹) = X ^ 2 - C (M.trace - 1) * X + 1 := by
    calc (X - C ρ) * (X - C ρ⁻¹) = X ^ 2 - (C ρ + C ρ⁻¹) * X + C ρ * C ρ⁻¹ := by ring
      _ = X ^ 2 - C (M.trace - 1) * X + 1 := by
        rw [← C_add, ← C_mul, h1, mul_inv_cancel₀ hρ0, C_1]
  rw [mul_assoc, hq]
  have h := sub_one_mul_eq_zero_of_isometry hG hM hdet
  generalize M.trace - 1 = c at h ⊢
  simpa [Algebra.algebraMap_eq_smul_one, smul_mul_assoc] using h

/-- `M Π = ρ Π` for the numerator `Π = (M - 1)(M - ρ⁻¹)` of the projection. -/
theorem mul_aeval_eigenRho : M * aeval M ((X - 1) * (X - C ρ⁻¹)) =
    ρ • aeval M ((X - 1) * (X - C ρ⁻¹)) :=
  mul_aeval_eq_smul_of_aeval_eq_zero (by
    rw [← aeval_cubic_eq_zero hG hM hdet hρ1 hρ]
    congr 1
    ring)

theorem mul_aeval_eigenOne : M * aeval M ((X - C ρ) * (X - C ρ⁻¹)) =
    (1 : ℝ) • aeval M ((X - C ρ) * (X - C ρ⁻¹)) :=
  mul_aeval_eq_smul_of_aeval_eq_zero (by
    rw [← aeval_cubic_eq_zero hG hM hdet hρ1 hρ]
    congr 1
    rw [C_1]
    ring)

theorem mul_aeval_eigenInv : M * aeval M ((X - C ρ) * (X - 1)) =
    ρ⁻¹ • aeval M ((X - C ρ) * (X - 1)) :=
  mul_aeval_eq_smul_of_aeval_eq_zero (by
    rw [← aeval_cubic_eq_zero hG hM hdet hρ1 hρ]
    congr 1
    ring)

omit hG hM hdet hρ1 hρ in
/-- **Lagrange interpolation at `ρ`, `1`, `ρ⁻¹`.** -/
lemma lagrange_rho_one_inv :
    (1 - ρ⁻¹) • ((X - 1) * (X - C ρ⁻¹)) - (ρ - ρ⁻¹) • ((X - C ρ) * (X - C ρ⁻¹)) +
        (ρ - 1) • ((X - C ρ) * (X - 1)) =
      C ((ρ - 1) * (ρ - ρ⁻¹) * (1 - ρ⁻¹)) := by
  rw [← C_mul', ← C_mul', ← C_mul']
  simp only [map_sub, map_mul, C_1]
  ring

/-- **The decomposition of the powers**:
`D Mⁿ = (1 - ρ⁻¹) ρⁿ Π_ρ' - (ρ - ρ⁻¹) Π_1' + (ρ - 1) ρ⁻ⁿ Π_{ρ⁻¹}'` with
`D = (ρ - 1)(ρ - ρ⁻¹)(1 - ρ⁻¹)` and `Π'` the three products of two linear factors. -/
theorem smul_pow_eq_lagrange (n : ℕ) :
    ((ρ - 1) * (ρ - ρ⁻¹) * (1 - ρ⁻¹)) • M ^ n =
      ((1 - ρ⁻¹) * ρ ^ n) • aeval M ((X - 1) * (X - C ρ⁻¹)) -
        (ρ - ρ⁻¹) • aeval M ((X - C ρ) * (X - C ρ⁻¹)) +
          ((ρ - 1) * ρ⁻¹ ^ n) • aeval M ((X - C ρ) * (X - 1)) := by
  have hL := congrArg (aeval M) (lagrange_rho_one_inv (ρ := ρ))
  rw [map_add, map_sub, map_smul, map_smul, map_smul, aeval_C,
    Algebra.algebraMap_eq_smul_one] at hL
  have e : ((ρ - 1) * (ρ - ρ⁻¹) * (1 - ρ⁻¹)) • M ^ n =
      M ^ n * (((ρ - 1) * (ρ - ρ⁻¹) * (1 - ρ⁻¹)) • (1 : Matrix (Fin 3) (Fin 3) ℝ)) := by
    rw [mul_smul_comm, mul_one]
  rw [e, ← hL, mul_add, mul_sub, mul_smul_comm, mul_smul_comm, mul_smul_comm,
    pow_mul_aeval_eq_smul (mul_aeval_eigenRho hG hM hdet hρ1 hρ),
    pow_mul_aeval_eq_smul (mul_aeval_eigenOne hG hM hdet hρ1 hρ),
    pow_mul_aeval_eq_smul (mul_aeval_eigenInv hG hM hdet hρ1 hρ), one_pow, one_smul,
    smul_smul, smul_smul]

/-- **`ρ⁻ⁿ Mⁿ → Π_ρ`.** -/
theorem tendsto_inv_pow_smul_pow :
    Tendsto (fun n : ℕ => (ρ ^ n)⁻¹ • M ^ n) atTop (𝓝 (hyperbolicProj M ρ)) := by
  have hρ0 : ρ ≠ 0 := by positivity
  have hinv1 : ρ⁻¹ < 1 := inv_lt_one_of_one_lt₀ hρ1
  have hinv0 : 0 ≤ ρ⁻¹ := by positivity
  have h1 : ρ - ρ⁻¹ ≠ 0 := by linarith
  have h2 : (1 : ℝ) - ρ⁻¹ ≠ 0 := by linarith
  have h3 : ρ - 1 ≠ 0 := by linarith
  have hD : (ρ - 1) * (ρ - ρ⁻¹) * (1 - ρ⁻¹) ≠ 0 := by positivity
  set A := aeval M ((X - 1) * (X - C ρ⁻¹))
  set B := aeval M ((X - C ρ) * (X - C ρ⁻¹))
  set E := aeval M ((X - C ρ) * (X - 1))
  have hr : Tendsto (fun n : ℕ => ρ⁻¹ ^ n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one hinv0 hinv1
  have hfun : ∀ n : ℕ, (ρ ^ n)⁻¹ • M ^ n =
      ((ρ - 1) * (ρ - ρ⁻¹) * (1 - ρ⁻¹))⁻¹ • ((1 - ρ⁻¹) • A - ((ρ - ρ⁻¹) * ρ⁻¹ ^ n) • B +
        ((ρ - 1) * (ρ⁻¹ ^ n * ρ⁻¹ ^ n)) • E) := by
    intro n
    have h := smul_pow_eq_lagrange hG hM hdet hρ1 hρ n
    have hn : ρ ^ n ≠ 0 := pow_ne_zero n hρ0
    have e : (ρ ^ n)⁻¹ • M ^ n = (((ρ - 1) * (ρ - ρ⁻¹) * (1 - ρ⁻¹))⁻¹ * (ρ ^ n)⁻¹) •
        (((ρ - 1) * (ρ - ρ⁻¹) * (1 - ρ⁻¹)) • M ^ n) := by
      rw [smul_smul, mul_right_comm, inv_mul_cancel₀ hD, one_mul]
    rw [e, h]
    match_scalars <;> (try simp only [inv_pow]) <;> field_simp
  simp_rw [hfun]
  have hlim : hyperbolicProj M ρ = ((ρ - 1) * (ρ - ρ⁻¹) * (1 - ρ⁻¹))⁻¹ •
      ((1 - ρ⁻¹) • A - ((ρ - ρ⁻¹) * 0) • B + ((ρ - 1) * (0 * 0)) • E) := by
    rw [hyperbolicProj, mul_zero, zero_smul, sub_zero, zero_mul, mul_zero, zero_smul, add_zero,
      smul_smul]
    congr 1
    field_simp
  rw [hlim]
  refine Tendsto.const_smul (((tendsto_const_nhds.sub ?_).add ?_)) _
  · exact (tendsto_const_nhds.mul hr).smul_const B
  · exact (tendsto_const_nhds.mul (hr.mul hr)).smul_const E

/-- **`ρ⁻ⁿ Mⁿ v → Π_ρ v`.** -/
theorem tendsto_inv_pow_smul_pow_mulVec (v : Fin 3 → ℝ) :
    Tendsto (fun n : ℕ => (ρ ^ n)⁻¹ • (M ^ n *ᵥ v)) atTop (𝓝 (hyperbolicProj M ρ *ᵥ v)) := by
  have hc : Continuous fun A : Matrix (Fin 3) (Fin 3) ℝ => A *ᵥ v :=
    continuous_id.matrix_mulVec continuous_const
  have := (hc.tendsto _).comp (tendsto_inv_pow_smul_pow hG hM hdet hρ1 hρ)
  refine this.congr fun n => ?_
  simp [Function.comp, smul_mulVec]

/-- **The kernel of `Π_ρ`**: `Π_ρ v = 0` exactly when `v` is a sum of eigenvectors for `1` and
`ρ⁻¹`, that is, when `v` lies in the span of the other eigenvectors. -/
theorem hyperbolicProj_mulVec_eq_zero_iff (v : Fin 3 → ℝ) :
    hyperbolicProj M ρ *ᵥ v = 0 ↔
      ∃ u w : Fin 3 → ℝ, M *ᵥ u = u ∧ M *ᵥ w = ρ⁻¹ • w ∧ v = u + w := by
  have hρ0 : ρ ≠ 0 := by positivity
  have hinv1 : ρ⁻¹ < 1 := inv_lt_one_of_one_lt₀ hρ1
  have hD : (ρ - 1) * (ρ - ρ⁻¹) * (1 - ρ⁻¹) ≠ 0 := by
    have : ρ - ρ⁻¹ ≠ 0 := by linarith
    have : (1 : ℝ) - ρ⁻¹ ≠ 0 := by linarith
    have : ρ - 1 ≠ 0 := by linarith
    positivity
  have hD' : (ρ - 1) * (ρ - ρ⁻¹) ≠ 0 := by
    have : ρ - ρ⁻¹ ≠ 0 := by linarith
    have : ρ - 1 ≠ 0 := by linarith
    positivity
  have hA : hyperbolicProj M ρ *ᵥ v = 0 ↔ aeval M ((X - 1) * (X - C ρ⁻¹)) *ᵥ v = 0 := by
    rw [hyperbolicProj, smul_mulVec, smul_eq_zero, or_iff_right (inv_ne_zero hD')]
  rw [hA]
  set D := (ρ - 1) * (ρ - ρ⁻¹) * (1 - ρ⁻¹)
  set A := aeval M ((X - 1) * (X - C ρ⁻¹))
  set B := aeval M ((X - C ρ) * (X - C ρ⁻¹))
  set E := aeval M ((X - C ρ) * (X - 1))
  have hA' : A = (M - ρ⁻¹ • 1) * (M - 1) := by
    simp only [A]
    rw [mul_comm, map_mul]
    simp [Algebra.algebraMap_eq_smul_one]
  constructor
  · intro h0
    have h := smul_pow_eq_lagrange hG hM hdet hρ1 hρ 0
    simp only [pow_zero, mul_one] at h
    have hv : D • v = (1 - ρ⁻¹) • (A *ᵥ v) - (ρ - ρ⁻¹) • (B *ᵥ v) + (ρ - 1) • (E *ᵥ v) := by
      have := congrArg (· *ᵥ v) h
      simp only [add_mulVec, sub_mulVec, smul_mulVec, one_mulVec] at this
      exact this
    refine ⟨-(D⁻¹ * (ρ - ρ⁻¹)) • (B *ᵥ v), (D⁻¹ * (ρ - 1)) • (E *ᵥ v), ?_, ?_, ?_⟩
    · rw [mulVec_smul, mulVec_mulVec, mul_aeval_eigenOne hG hM hdet hρ1 hρ, one_smul]
    · rw [mulVec_smul, mulVec_mulVec, mul_aeval_eigenInv hG hM hdet hρ1 hρ, smul_mulVec,
        smul_comm]
    · calc v = D⁻¹ • (D • v) := by rw [smul_smul, inv_mul_cancel₀ hD, one_smul]
        _ = _ := by
          rw [hv, h0, smul_zero, zero_sub]
          module
  · rintro ⟨u, w, hu, hw, rfl⟩
    have hu0 : (M - 1) *ᵥ u = 0 := by
      rw [sub_mulVec, one_mulVec, hu, sub_self]
    have hw0 : (M - ρ⁻¹ • 1) *ᵥ w = 0 := by
      rw [sub_mulVec, smul_mulVec, one_mulVec, hw, sub_self]
    have hcomm : (M - ρ⁻¹ • 1) * (M - 1) = (M - 1) * (M - ρ⁻¹ • 1) := by
      simp only [sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, one_mul, mul_one]
      module
    rw [hA', mulVec_add, ← mulVec_mulVec, hu0, mulVec_zero, zero_add, hcomm, ← mulVec_mulVec,
      hw0, mulVec_zero]

/-- **`‖Mⁿ v‖ ≍ ρⁿ`** for `v` outside the span of the eigenvectors for `1` and `ρ⁻¹`. -/
theorem exists_bounds_norm_pow_mulVec {v : Fin 3 → ℝ} (hv : hyperbolicProj M ρ *ᵥ v ≠ 0) :
    ∃ c K : ℝ, 0 < c ∧ 0 < K ∧ ∀ᶠ n : ℕ in atTop,
      c * ρ ^ n ≤ ‖M ^ n *ᵥ v‖ ∧ ‖M ^ n *ᵥ v‖ ≤ K * ρ ^ n := by
  set L := ‖hyperbolicProj M ρ *ᵥ v‖
  have hL : 0 < L := norm_pos_iff.mpr hv
  have ht := (tendsto_inv_pow_smul_pow_mulVec hG hM hdet hρ1 hρ v).norm
  have h1 := ht.eventually (lt_mem_nhds (show L / 2 < L by linarith))
  have h2 := ht.eventually (gt_mem_nhds (show L < 2 * L by linarith))
  refine ⟨L / 2, 2 * L, by positivity, by positivity, (h1.and h2).mono fun n hn => ?_⟩
  have hpos : 0 < ρ ^ n := by positivity
  rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hpos, inv_mul_eq_div] at hn
  obtain ⟨hn1, hn2⟩ := hn
  constructor
  · rw [lt_div_iff₀ hpos] at hn1; linarith
  · rw [div_lt_iff₀ hpos] at hn2; linarith

/-- **The rate**: `log ‖Mⁿ v‖ / n → log ρ` for `v` outside the span of the eigenvectors for `1`
and `ρ⁻¹`. -/
theorem tendsto_log_norm_pow_mulVec_div {v : Fin 3 → ℝ} (hv : hyperbolicProj M ρ *ᵥ v ≠ 0) :
    Tendsto (fun n : ℕ => Real.log ‖M ^ n *ᵥ v‖ / n) atTop (𝓝 (Real.log ρ)) := by
  obtain ⟨c, K, hc, hK, hb⟩ := exists_bounds_norm_pow_mulVec hG hM hdet hρ1 hρ hv
  have hρ0 : 0 < ρ := by linarith
  have hlow : Tendsto (fun n : ℕ => (Real.log c + n * Real.log ρ) / n) atTop
      (𝓝 (Real.log ρ)) := by
    have : Tendsto (fun n : ℕ => Real.log c / n + Real.log ρ) atTop (𝓝 (0 + Real.log ρ)) :=
      (tendsto_const_div_atTop_nhds_zero_nat _).add tendsto_const_nhds
    rw [zero_add] at this
    refine this.congr' ((eventually_ne_atTop 0).mono fun n hn => ?_)
    field_simp
  have hupp : Tendsto (fun n : ℕ => (Real.log K + n * Real.log ρ) / n) atTop
      (𝓝 (Real.log ρ)) := by
    have : Tendsto (fun n : ℕ => Real.log K / n + Real.log ρ) atTop (𝓝 (0 + Real.log ρ)) :=
      (tendsto_const_div_atTop_nhds_zero_nat _).add tendsto_const_nhds
    rw [zero_add] at this
    refine this.congr' ((eventually_ne_atTop 0).mono fun n hn => ?_)
    field_simp
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow hupp ?_ ?_
  · filter_upwards [hb, eventually_gt_atTop 0] with n hn hn0
    have hpos : 0 < c * ρ ^ n := by positivity
    have := Real.log_le_log hpos hn.1
    rw [Real.log_mul hc.ne' (by positivity), Real.log_pow] at this
    exact div_le_div_of_nonneg_right this (by positivity)
  · filter_upwards [hb, eventually_gt_atTop 0] with n hn hn0
    have hpos : 0 < ‖M ^ n *ᵥ v‖ := lt_of_lt_of_le (by positivity) hn.1
    have := Real.log_le_log hpos hn.2
    rw [Real.log_mul hK.ne' (by positivity), Real.log_pow] at this
    exact div_le_div_of_nonneg_right this (by positivity)

end Isometry

end Matrix

namespace Real

/-- **The rate from the chain inequality.** If `x_j ≥ 2 cosh d_j` for all `j`, the chain length
`d_j` grows at the rate `ℓ` (`d_j / j → ℓ`), and `log x_j / j → η`, then `ℓ ≤ η`. With
`Real.two_cosh_chainLength_le` this bounds the growth rate of `h(A₀, A_k)` along a chain below by
the rate of its length. -/
theorem le_of_tendsto_log_div_of_two_cosh_le {d x : ℕ → ℝ} {ℓ η : ℝ}
    (hx : ∀ j, 2 * cosh (d j) ≤ x j) (hd : Tendsto (fun j : ℕ => d j / j) atTop (𝓝 ℓ))
    (hη : Tendsto (fun j : ℕ => log (x j) / j) atTop (𝓝 η)) : ℓ ≤ η := by
  refine le_of_tendsto_of_tendsto' hd hη fun j => ?_
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · simp
  · have hexp : exp (d j) ≤ x j := by
      have := cosh_eq (d j)
      have := exp_pos (-d j)
      linarith [hx j]
    have := log_le_log (exp_pos _) hexp
    rw [log_exp] at this
    exact div_le_div_of_nonneg_right this (by positivity)

end Real
