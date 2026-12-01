/-
Copyright (c) 2026 Chris Dare. All rights reserved.
Released under the MIT license.
-/
import Mathlib.Analysis.Normed.Module.Seminorm.Norm
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.LinearAlgebra.Complex.Determinant
import Mathlib.Topology.UniformSpace.UniformConvergence

/-!
# The seminorms `z ↦ ‖a z + b z̄‖` and the circle as their limit

Every `ℝ`-linear map of `ℂ` is `z ↦ a z + b z̄` for unique `a, b ∈ ℂ` (`exists_eq_conjLinear`,
`conjLinear_injective`), with determinant `‖a‖² - ‖b‖²` (`det_conjLinear`). Its norm
`p_{a,b}(z) = ‖a z + b z̄‖` is a seminorm on `ℂ` over `ℝ` (`conjSeminorm`). On the unit circle,
`‖a e^{iθ} + b e^{-iθ}‖ = ‖a‖ ‖1 + (b/a) e^{-2iθ}‖` (`norm_conjLinear_exp`).

**The limit.** As `b/a → e^{2iψ}`, the normalized seminorms `‖a‖⁻¹ p_{a,b}` converge to the
directional seminorm `z ↦ 2 |Re(e^{-iψ} z)|`, uniformly on bounded sets
(`tendstoUniformlyOn_inv_norm_mul_conjLinear`): the ellipse `p_{a,b} = 1` degenerates to the pair
of lines `Re(e^{-iψ} z) = ±1/2` as its eccentricity tends to one. The key identity is
`‖z + e^{2iψ} z̄‖ = 2 |Re(e^{-iψ} z)|` (`norm_add_exp_mul_conj`).
-/

open Complex ComplexConjugate Filter Topology

noncomputable section

namespace Complex

/-- The `ℝ`-linear map `z ↦ a z + b z̄`. -/
def conjLinear (a b : ℂ) : ℂ →ₗ[ℝ] ℂ :=
  LinearMap.mulLeft ℝ a + (LinearMap.mulLeft ℝ b).comp conjAe.toLinearEquiv.toLinearMap

@[simp]
theorem conjLinear_apply (a b z : ℂ) : conjLinear a b z = a * z + b * conj z := rfl

/-- **Every `ℝ`-linear map of `ℂ` is `z ↦ a z + b z̄`**, with `a = (f 1 - i f(i))/2` and
`b = (f 1 + i f(i))/2`. -/
theorem exists_eq_conjLinear (f : ℂ →ₗ[ℝ] ℂ) : ∃ a b : ℂ, f = conjLinear a b := by
  refine ⟨(f 1 - I * f I) / 2, (f 1 + I * f I) / 2, LinearMap.ext fun z => ?_⟩
  have hz : z = (z.re : ℝ) • (1 : ℂ) + (z.im : ℝ) • I := by
    apply Complex.ext <;> simp
  conv_lhs => rw [hz, map_add, map_smul, map_smul]
  conv_rhs => rw [conjLinear_apply]
  rw [Complex.real_smul, Complex.real_smul]
  apply Complex.ext <;> simp [Complex.conj_re, Complex.conj_im] <;> ring

/-- The pair `(a, b)` is determined by the map: `a z + b z̄ = a' z + b' z̄` for all `z` forces
`a = a'` and `b = b'`. -/
theorem conjLinear_injective {a b a' b' : ℂ} (h : conjLinear a b = conjLinear a' b') :
    a = a' ∧ b = b' := by
  have h1 := LinearMap.congr_fun h 1
  have hI := LinearMap.congr_fun h I
  simp only [conjLinear_apply, map_one, mul_one, conj_I] at h1 hI
  constructor
  · linear_combination (1 / 2 : ℂ) * h1 + (-I / 2) * hI + ((a - b - a' + b') / 2) * I_sq
  · linear_combination (1 / 2 : ℂ) * h1 + (I / 2) * hI - ((a - b - a' + b') / 2) * I_sq

/-- **The determinant** of `z ↦ a z + b z̄` is `‖a‖² - ‖b‖²`. -/
theorem det_conjLinear (a b : ℂ) : LinearMap.det (conjLinear a b) = ‖a‖ ^ 2 - ‖b‖ ^ 2 := by
  rw [← LinearMap.det_toMatrix basisOneI, Matrix.det_fin_two]
  simp only [LinearMap.toMatrix_apply, coe_basisOneI, coe_basisOneI_repr]
  simp [Complex.sq_norm, Complex.normSq_apply]
  ring

/-- The seminorm `p_{a,b}(z) = ‖a z + b z̄‖` on `ℂ` over `ℝ`. -/
def conjSeminorm (a b : ℂ) : Seminorm ℝ ℂ := (normSeminorm ℝ ℂ).comp (conjLinear a b)

@[simp]
theorem conjSeminorm_apply (a b z : ℂ) : conjSeminorm a b z = ‖a * z + b * conj z‖ := rfl

/-- `‖a e^{iθ} + b e^{-iθ}‖ = ‖a‖ ‖1 + (b/a) e^{-2iθ}‖` for `a ≠ 0`. -/
theorem norm_conjLinear_exp {a : ℂ} (ha : a ≠ 0) (b : ℂ) (θ : ℝ) :
    ‖a * exp (θ * I) + b * conj (exp (θ * I))‖ = ‖a‖ * ‖1 + b / a * exp (-(2 * θ * I))‖ := by
  have hc : conj (exp (θ * I)) = exp (-(θ * I)) := by
    rw [← Complex.exp_conj, map_mul, conj_ofReal, conj_I, mul_neg]
  have h : a * exp (θ * I) + b * exp (-(θ * I)) =
      a * exp (θ * I) * (1 + b / a * exp (-(2 * θ * I))) := by
    rw [mul_add, mul_one, show a * exp (θ * I) * (b / a * exp (-(2 * θ * I))) =
      b * (exp (θ * I) * exp (-(2 * θ * I))) by field_simp, ← Complex.exp_add]
    ring_nf
  rw [hc, h, norm_mul, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one]

/-- **`‖z + e^{2iψ} z̄‖ = 2 |Re(e^{-iψ} z)|`.** -/
theorem norm_add_exp_mul_conj (ψ : ℝ) (z : ℂ) :
    ‖z + exp (2 * ψ * I) * conj z‖ = 2 * |(exp (-(ψ * I)) * z).re| := by
  set w := exp (-(ψ * I)) * z
  have hcw : conj w = exp (ψ * I) * conj z := by
    simp only [w, map_mul, ← Complex.exp_conj, map_neg, conj_ofReal, conj_I, mul_neg, neg_neg]
  have e1 : exp (ψ * I) * exp (-(ψ * I)) = 1 := by
    rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
  have e2 : exp (ψ * I) * exp (ψ * I) = exp (2 * ψ * I) := by
    rw [← Complex.exp_add]; ring_nf
  have hw : z + exp (2 * ψ * I) * conj z = exp (ψ * I) * (w + conj w) := by
    rw [hcw]
    simp only [w]
    linear_combination (-z) * e1 + (-conj z) * e2
  rw [hw, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, Complex.add_conj, Complex.norm_real,
    Real.norm_eq_abs, abs_mul, abs_two]

/-- `‖a‖⁻¹ ‖a z + b z̄‖ = ‖z + (b/a) z̄‖` for `a ≠ 0`. -/
theorem inv_norm_mul_norm_conjLinear {a : ℂ} (ha : a ≠ 0) (b z : ℂ) :
    ‖a‖⁻¹ * ‖a * z + b * conj z‖ = ‖z + b / a * conj z‖ := by
  have : a * z + b * conj z = a * (z + b / a * conj z) := by field_simp
  rw [this, norm_mul, ← mul_assoc, inv_mul_cancel₀ (norm_ne_zero_iff.mpr ha), one_mul]

/-- `|‖z + c z̄‖ - ‖z + c' z̄‖| ≤ ‖c - c'‖ ‖z‖`. -/
theorem abs_norm_add_mul_conj_sub_le (c c' z : ℂ) :
    |‖z + c * conj z‖ - ‖z + c' * conj z‖| ≤ ‖c - c'‖ * ‖z‖ := by
  calc |‖z + c * conj z‖ - ‖z + c' * conj z‖| ≤ ‖(z + c * conj z) - (z + c' * conj z)‖ :=
        abs_norm_sub_norm_le _ _
    _ = ‖c - c'‖ * ‖z‖ := by
        rw [show z + c * conj z - (z + c' * conj z) = (c - c') * conj z by ring, norm_mul,
          Complex.norm_conj]

/-- **The circle as a limit of ellipses.** If `b i / a i → e^{2iψ}` (with `a i ≠ 0`
eventually), then `‖a i‖⁻¹ ‖a i z + b i z̄‖ → 2 |Re(e^{-iψ} z)|` uniformly on every ball. -/
theorem tendstoUniformlyOn_inv_norm_mul_conjLinear {ι : Type*} {l : Filter ι} {a b : ι → ℂ}
    {ψ : ℝ} (ha : ∀ᶠ i in l, a i ≠ 0) (hba : Tendsto (fun i => b i / a i) l
      (𝓝 (exp (2 * ψ * I)))) (R : ℝ) :
    TendstoUniformlyOn (fun i z => ‖a i‖⁻¹ * ‖a i * z + b i * conj z‖)
      (fun z => 2 * |(exp (-(ψ * I)) * z).re|) l (Metric.closedBall 0 R) := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  have hR : 0 < max R 1 := lt_of_lt_of_le one_pos (le_max_right _ _)
  have hball : ∀ᶠ i in l, dist (b i / a i) (exp (2 * ψ * I)) < ε / max R 1 :=
    (Metric.tendsto_nhds.mp hba) _ (div_pos hε hR)
  filter_upwards [ha, hball] with i hai hi z hz
  rw [inv_norm_mul_norm_conjLinear hai, ← norm_add_exp_mul_conj, Real.dist_eq, abs_sub_comm]
  rw [Metric.mem_closedBall, dist_zero_right] at hz
  calc |‖z + b i / a i * conj z‖ - ‖z + exp (2 * ψ * I) * conj z‖|
      ≤ ‖b i / a i - exp (2 * ψ * I)‖ * ‖z‖ := abs_norm_add_mul_conj_sub_le _ _ _
    _ ≤ ‖b i / a i - exp (2 * ψ * I)‖ * max R 1 :=
        mul_le_mul_of_nonneg_left (hz.trans (le_max_left _ _)) (norm_nonneg _)
    _ < ε / max R 1 * max R 1 := by
        rw [← dist_eq_norm]; exact mul_lt_mul_of_pos_right hi hR
    _ = ε := div_mul_cancel₀ _ hR.ne'

/-- The pointwise form: `‖a i‖⁻¹ ‖a i z + b i z̄‖ → 2 |Re(e^{-iψ} z)|` for every `z`. -/
theorem tendsto_inv_norm_mul_conjLinear {ι : Type*} {l : Filter ι} {a b : ι → ℂ} {ψ : ℝ}
    (ha : ∀ᶠ i in l, a i ≠ 0) (hba : Tendsto (fun i => b i / a i) l (𝓝 (exp (2 * ψ * I))))
    (z : ℂ) :
    Tendsto (fun i => ‖a i‖⁻¹ * ‖a i * z + b i * conj z‖) l
      (𝓝 (2 * |(exp (-(ψ * I)) * z).re|)) :=
  (tendstoUniformlyOn_inv_norm_mul_conjLinear ha hba ‖z‖).tendsto_at
    (Metric.mem_closedBall.mpr (by rw [dist_zero_right]))

end Complex
