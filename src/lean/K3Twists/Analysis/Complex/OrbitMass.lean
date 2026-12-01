/-
Copyright (c) 2026 Chris Dare. All rights reserved.
Released under the MIT license.
-/
import Mathlib.Analysis.Convex.Function
import Mathlib.Analysis.Complex.Basic
import Mathlib.Topology.EMetricSpace.Lipschitz

/-!
# Orbit masses are convex and Lipschitz in the conformal parameter

For a finite family of real pairs `(α_j, c_j)` put

  `f(τ) = Σ_j ‖α_j + c_j τ‖`,     `τ ∈ ℂ`.

This is the mass along the orbit of a stability condition under the real matrices that fix `1` and
send `i` to `τ`, when the HN factors have charges `α_j + i c_j`: the matrix maps `x + iy` to
`x + τy`. Three facts hold for every family:

* `Complex.convexOn_orbitMass`: `f` is convex on `ℂ`;
* `Complex.lipschitzWith_orbitMass`: `f` is Lipschitz with constant `Σ_j |c_j|`;
* `Complex.abs_orbitMass_sub_le`: `|f(τ) - ‖τ‖ Σ_j |c_j|| ≤ Σ_j |α_j|`, so `f` grows like
  `‖τ‖ Σ_j |c_j|`.

Each summand is the norm of an affine function of `τ`; the three facts are the triangle inequality.
-/

open scoped NNReal

namespace Complex

variable {ι : Type*} [Fintype ι]

/-- The orbit mass `f(τ) = Σ_j ‖α_j + c_j τ‖` of a finite family of real pairs. -/
noncomputable def orbitMass (α c : ι → ℝ) (τ : ℂ) : ℝ := ∑ j, ‖(α j : ℂ) + c j * τ‖

lemma orbitMass_def (α c : ι → ℝ) (τ : ℂ) : orbitMass α c τ = ∑ j, ‖(α j : ℂ) + c j * τ‖ :=
  rfl

lemma orbitMass_nonneg (α c : ι → ℝ) (τ : ℂ) : 0 ≤ orbitMass α c τ :=
  Finset.sum_nonneg fun _ _ ↦ norm_nonneg _

/-- **Orbit masses are convex** in the conformal parameter. -/
theorem convexOn_orbitMass (α c : ι → ℝ) : ConvexOn ℝ Set.univ (orbitMass α c) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  simp only [orbitMass, smul_eq_mul, Finset.mul_sum]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  have h : (α j : ℂ) + c j * ((a : ℂ) * x + (b : ℂ) * y) =
      (a : ℂ) * ((α j : ℂ) + c j * x) + (b : ℂ) * ((α j : ℂ) + c j * y) := by
    have hab' : (a : ℂ) + b = 1 := by exact_mod_cast hab
    linear_combination (α j : ℂ) * hab'.symm
  have hsmul : ((a • x + b • y : ℂ)) = (a : ℂ) * x + (b : ℂ) * y := by
    simp [Complex.real_smul]
  rw [hsmul, h]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg ha,
    Real.norm_of_nonneg hb]

/-- `|f(τ) - f(τ')| ≤ (Σ_j |c_j|) ‖τ - τ'‖`. -/
theorem abs_orbitMass_sub_orbitMass_le (α c : ι → ℝ) (τ τ' : ℂ) :
    |orbitMass α c τ - orbitMass α c τ'| ≤ (∑ j, |c j|) * ‖τ - τ'‖ := by
  rw [orbitMass, orbitMass, ← Finset.sum_sub_distrib, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
  refine (abs_norm_sub_norm_le _ _).trans (le_of_eq ?_)
  rw [show (α j : ℂ) + c j * τ - ((α j : ℂ) + c j * τ') = c j * (τ - τ') by ring, norm_mul,
    Complex.norm_real, Real.norm_eq_abs]

/-- **Orbit masses are Lipschitz** in the conformal parameter, with constant `Σ_j |c_j|`. -/
theorem lipschitzWith_orbitMass (α c : ι → ℝ) :
    LipschitzWith (∑ j, ‖c j‖₊) (orbitMass α c) := by
  refine LipschitzWith.of_dist_le_mul fun τ τ' ↦ ?_
  rw [Real.dist_eq, dist_eq_norm, NNReal.coe_sum]
  simpa only [coe_nnNorm, Real.norm_eq_abs] using abs_orbitMass_sub_orbitMass_le α c τ τ'

/-- **The linear growth of orbit masses.** `|f(τ) - ‖τ‖ Σ_j |c_j|| ≤ Σ_j |α_j|`. -/
theorem abs_orbitMass_sub_le (α c : ι → ℝ) (τ : ℂ) :
    |orbitMass α c τ - ‖τ‖ * (∑ j, |c j|)| ≤ ∑ j, |α j| := by
  rw [orbitMass, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
  have h : ‖τ‖ * |c j| = ‖(c j : ℂ) * τ‖ := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_comm]
  rw [h]
  refine (abs_norm_sub_norm_le _ _).trans (le_of_eq ?_)
  rw [add_sub_cancel_right, Complex.norm_real, Real.norm_eq_abs]

end Complex
