/-
Copyright (c) 2026 Chris Dare. All rights reserved.
Released under the MIT license.
-/
import K3Twists.LinearAlgebra.Lattice.Arrangement.Projection.Closure

/-!
# The closure of the projected period domain: a model

The model space `ℂ × ℝ^ρ` of signature `(2, ρ)` (`Mukai.AbelianChart.form`) splits as
`N = ℂ × 0`, a positive plane, and `K = 0 × ℝ^ρ`, negative definite. For `ρ ≥ 1`, `K ≠ 0`, so
the projection maps the closure of the conformal positive pairs onto the closure of the positive
pairs of `N`, and the closed period cone onto the positive semidefinite pairs of `N`.

Built by `lake test`.
-/

open Set Mukai Mukai.AbelianChart

namespace ProjectionClosureModel

variable (ρ : ℕ)

/-- `N = ℂ × 0`. -/
noncomputable abbrev N : Submodule ℝ (ℂ × (Fin ρ → ℝ)) := LinearMap.range (LinearMap.inl ℝ _ _)

/-- `K = 0 × ℝ^ρ`. -/
noncomputable abbrev K : Submodule ℝ (ℂ × (Fin ρ → ℝ)) := LinearMap.range (LinearMap.inr ℝ _ _)

theorem negSplitting : NegSplitting (form ρ) (N ρ) (K ρ) where
  isCompl := LinearMap.isCompl_range_inl_inr
  symm := form_comm
  orthogonal := by
    rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩
    simp
  negDef := by
    rintro _ ⟨y, rfl⟩ hy
    have hy' : y ≠ 0 := fun h0 => hy (by simp [h0])
    obtain ⟨j, hj⟩ := Function.ne_iff.1 hy'
    simp only [LinearMap.inr_apply, form_apply, Complex.zero_re, mul_zero, Complex.zero_im,
      add_zero, zero_sub, Left.neg_neg_iff]
    exact lt_of_lt_of_le (mul_self_pos.2 hj)
      (Finset.single_le_sum (f := fun j => y j * y j) (fun i _ => mul_self_nonneg (y i))
        (Finset.mem_univ j))

theorem K_ne_bot (hρ : 0 < ρ) : K ρ ≠ ⊥ := by
  intro h0
  have : ((0 : ℂ), (Pi.single ⟨0, hρ⟩ 1 : Fin ρ → ℝ)) ∈ K ρ := ⟨_, rfl⟩
  rw [h0, Submodule.mem_bot] at this
  have := congrArg (fun p => p.2 ⟨0, hρ⟩) this
  simp at this

theorem exists_isPosPlane : ∃ x ∈ N ρ, ∃ y ∈ N ρ, IsPosPlane (form ρ) x y := by
  refine ⟨(1, 0), ⟨1, rfl⟩, (Complex.I, 0), ⟨Complex.I, rfl⟩, fun a b hab => ?_⟩
  simp only [Prod.smul_mk, Prod.mk_add_mk, smul_zero, add_zero, form_apply, Complex.add_re,
    Complex.smul_re, Complex.one_re, Complex.I_re, Complex.add_im, Complex.smul_im,
    Complex.one_im, Complex.I_im, smul_eq_mul, Pi.zero_apply, mul_zero, Finset.sum_const_zero,
    sub_zero, mul_one]
  rcases hab with ha | hb
  · have := mul_self_pos.2 ha; nlinarith [mul_self_nonneg b]
  · have := mul_self_pos.2 hb; nlinarith [mul_self_nonneg a]

/-- For `ρ ≥ 1` the projection maps the closure of the period domain onto the closure of the
projected domain. -/
example (hρ : 0 < ρ) :
    (negSplitting ρ).pairProj '' closure (periodCone (form ρ)) =
      closure (posCone (form ρ) ∩ (N ρ ×ˢ N ρ : Set _)) :=
  ((negSplitting ρ).image_closure_periodCone_eq_iff (exists_isPosPlane ρ)).2 (K_ne_bot ρ hρ)

/-- For `ρ ≥ 1` the closed period cone maps onto the positive semidefinite pairs of `N`. -/
example (hρ : 0 < ρ) :
    (negSplitting ρ).pairProj '' closedPeriodCone (form ρ) =
      {p | p.1 ∈ N ρ ∧ p.2 ∈ N ρ ∧ ‖periodC (form ρ) p.1 p.2‖ ≤ periodA (form ρ) p.1 p.2} :=
  (negSplitting ρ).image_closedPeriodCone (K_ne_bot ρ hρ)

end ProjectionClosureModel
