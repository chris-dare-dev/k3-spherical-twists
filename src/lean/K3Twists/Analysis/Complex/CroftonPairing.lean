/-
Copyright (c) 2026 Chris Dare. All rights reserved.
Released under the MIT license.
-/
import K3Twists.Analysis.Complex.Crofton
import K3Twists.LinearAlgebra.Lattice.Arrangement.AbelianChart
import Mathlib.MeasureTheory.Integral.Prod

/-!
# The Crofton pairing on measures

Let `B` be a symmetric bilinear form on a finite-dimensional real space `V`. For two measures put

  `i(μ, μ') = ∫∫ |B(w, w')| dμ'(w') dμ(w)`.

A central charge `Ω = a + i b` gives the measure `μ_Ω`, a quarter of the push-forward of the
Lebesgue measure on `(0, 2π]` under `θ ↦ cos θ a + sin θ b = Re(e^{-iθ} Ω)` (`ellipseMeasure`),
and a class `v` the point mass `δ_v`. Then:

* `crofton_dirac_dirac`: `i(δ_v, δ_w) = |B(v, w)|`, the Hom count of two semirigid objects of an
  abelian surface whose classes pair to a nonzero number;
* `crofton_ellipseMeasure_dirac`: **the Crofton formula**, `i(μ_Ω, δ_v) = ‖B(a, v) + i B(b, v)‖`,
  the modulus of the charge of `v`, which is the mass of a semirigid object of class `v`
  (`Complex.sum_norm_eq_integral` for one summand);
* `crofton_comm`, `crofton_add_left`, `crofton_smul_left`: the pairing is symmetric and additive
  and homogeneous in each argument, wherever the integrals exist;
* `exists_circle_of_ellipseMeasure_eq`: **`μ_Ω` determines `Ω` up to `U(1)` and conjugation**: if
  `μ_Ω = μ_Ω'`, the charges of `Ω` and `Ω'` have the same modulus on every class, so
  `Ω' ∈ U(1) Ω ∪ U(1) Ω̄` (`Mukai.forall_norm_eq_iff`).

So the stability conditions and the semirigid objects of an abelian surface live in one cone of
measures with one pairing that computes both masses and Hom counts.

Not here: the restriction to measures on the unit vectors of nonnegative square with the
homogeneous extension, the continuity of the pairing for the weak topology, and the converse
`μ_{e^{iψ}Ω} = μ_Ω` (invariance of the Lebesgue measure on the circle under rotation and
reflection).
-/

open MeasureTheory Complex Real Set
open scoped ENNReal

namespace Mukai

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

/-- The **Crofton pairing** `i(μ, μ') = ∫∫ |B(w, w')| dμ'(w') dμ(w)`. -/
noncomputable def crofton (B : LinearMap.BilinForm ℝ V) (μ μ' : Measure V) : ℝ :=
  ∫ w, ∫ w', |B w w'| ∂μ' ∂μ

/-- The point of the ellipse of `Ω = a + i b` at the angle `θ`: `Re(e^{-iθ} Ω)`. -/
noncomputable def ellipsePoint (a b : V) (θ : ℝ) : V := Real.cos θ • a + Real.sin θ • b

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
theorem continuous_ellipsePoint (a b : V) : Continuous (ellipsePoint a b) := by
  unfold ellipsePoint; fun_prop

/-- The measure `μ_Ω = (π/2) (1/2π) ∫₀^{2π} δ_{Re(e^{-iθ} Ω)} dθ` of a central charge
`Ω = a + i b`. -/
noncomputable def ellipseMeasure (a b : V) : Measure V :=
  (1 / 4 : ℝ≥0∞) • (volume.restrict (Ioc 0 (2 * π))).map (ellipsePoint a b)

variable (B : LinearMap.BilinForm ℝ V)

omit [MeasurableSpace V] [BorelSpace V] in
theorem continuous_bilin_left (v : V) : Continuous fun w => B w v :=
  (B.flip v).continuous_of_finiteDimensional

/-- `i(δ_v, δ_w) = |B(v, w)|`. -/
theorem crofton_dirac_dirac (v w : V) : crofton B (Measure.dirac v) (Measure.dirac w) =
    |B v w| := by
  simp [crofton, integral_dirac]

/-- **The Crofton formula.** `i(μ_Ω, δ_v) = ‖B(a, v) + i B(b, v)‖`, the modulus of the charge
of `Ω = a + i b` at `v`. -/
theorem crofton_ellipseMeasure_dirac (a b v : V) :
    crofton B (ellipseMeasure a b) (Measure.dirac v) = ‖(B a v : ℂ) + B b v * I‖ := by
  simp only [crofton, integral_dirac, ellipseMeasure]
  rw [integral_smul_measure, integral_map (continuous_ellipsePoint a b).aemeasurable
    ((continuous_bilin_left B v).abs.aestronglyMeasurable)]
  have h := Complex.sum_norm_eq_integral {()} fun _ => (B a v : ℂ) + B b v * I
  simp only [Finset.sum_singleton] at h
  rw [h, intervalIntegral.integral_of_le (by positivity)]
  have e : ∀ θ : ℝ, |B (ellipsePoint a b θ) v| =
      |(Complex.exp (-(θ * I)) * ((B a v : ℂ) + B b v * I)).re| := by
    intro θ
    congr 1
    simp only [ellipsePoint, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
      smul_eq_mul, Complex.mul_re, Complex.add_re, Complex.add_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.mul_im, Complex.I_re, Complex.I_im, Complex.exp_re,
      Complex.exp_im, Complex.neg_re, Complex.neg_im]
    simp
  simp only [e, ENNReal.toReal_div, ENNReal.toReal_one, smul_eq_mul]
  norm_num

/-- `i(δ_w, δ_w) = B(w, w)` for `B(w, w) ≥ 0`. -/
theorem crofton_dirac_self {w : V} (hw : 0 ≤ B w w) :
    crofton B (Measure.dirac w) (Measure.dirac w) = B w w := by
  rw [crofton_dirac_dirac, abs_of_nonneg hw]

omit [FiniteDimensional ℝ V] [BorelSpace V] in
/-- **Symmetry** of the Crofton pairing, for a symmetric form and finite measures on which the
kernel is integrable. -/
theorem crofton_comm (hB : ∀ x y, B x y = B y x) {μ μ' : Measure V} [SFinite μ] [SFinite μ']
    (hi : Integrable (fun p : V × V => |B p.1 p.2|) (μ.prod μ')) :
    crofton B μ μ' = crofton B μ' μ := by
  unfold crofton
  rw [integral_integral_swap hi]
  simp_rw [hB]

omit [FiniteDimensional ℝ V] [BorelSpace V] in
/-- **Additivity** in the first argument, where the inner integrals are integrable. -/
theorem crofton_add_left {μ₁ μ₂ μ' : Measure V}
    (h₁ : Integrable (fun w => ∫ w', |B w w'| ∂μ') μ₁)
    (h₂ : Integrable (fun w => ∫ w', |B w w'| ∂μ') μ₂) :
    crofton B (μ₁ + μ₂) μ' = crofton B μ₁ μ' + crofton B μ₂ μ' :=
  integral_add_measure h₁ h₂

omit [FiniteDimensional ℝ V] [BorelSpace V] in
/-- **Homogeneity** in the first argument. -/
theorem crofton_smul_left (c : ℝ≥0∞) (μ μ' : Measure V) :
    crofton B (c • μ) μ' = c.toReal * crofton B μ μ' := by
  simp [crofton, integral_smul_measure]

/-- **`μ_Ω` determines `Ω` up to `U(1)` and conjugation.** If two central charges
`Ω = a + i b` and `Ω' = a' + i b'` have the same measure, their charges
`Z = B(a, ·) + i B(b, ·)` and `Z'` satisfy `Z' = u Z` or `Z' = u Z̄` with `‖u‖ = 1`. -/
theorem exists_circle_of_ellipseMeasure_eq {a b a' b' : V}
    (h : ellipseMeasure a b = ellipseMeasure a' b') :
    ∃ u : Circle, (∀ v, (B a' v : ℂ) + B b' v * I = u * ((B a v : ℂ) + B b v * I)) ∨
      ∀ v, (B a' v : ℂ) + B b' v * I = u * (starRingEnd ℂ) ((B a v : ℂ) + B b v * I) := by
  let Z : V →ₗ[ℝ] ℂ := Complex.ofRealCLM.toLinearMap ∘ₗ B a +
    (LinearMap.toSpanSingleton ℝ ℂ I) ∘ₗ B b
  let Z' : V →ₗ[ℝ] ℂ := Complex.ofRealCLM.toLinearMap ∘ₗ B a' +
    (LinearMap.toSpanSingleton ℝ ℂ I) ∘ₗ B b'
  have hZ : ∀ v, Z v = (B a v : ℂ) + B b v * I := fun v => by
    simp [Z, Complex.real_smul]
  have hZ' : ∀ v, Z' v = (B a' v : ℂ) + B b' v * I := fun v => by
    simp [Z', Complex.real_smul]
  obtain ⟨u, hu⟩ := (forall_norm_eq_iff (Z := Z) (Z' := Z')).1 fun v => by
    rw [hZ, hZ', ← crofton_ellipseMeasure_dirac, ← crofton_ellipseMeasure_dirac, h]
  refine ⟨u, hu.imp (fun hu v => ?_) fun hu v => ?_⟩
  · rw [← hZ, ← hZ', hu]
  · rw [← hZ, ← hZ', hu]

end Mukai
