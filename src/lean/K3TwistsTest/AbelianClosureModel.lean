/-
Copyright (c) 2026 Chris Dare. All rights reserved.
Released under the MIT license.
-/
import K3Twists.Analysis.Complex.CroftonPairing
import K3Twists.Analysis.SpecialFunctions.Integrals.RotatedHeart
import K3Twists.Analysis.Subadditive
import K3Twists.CategoryTheory.MassProfile.AbelianClosure
import K3Twists.CategoryTheory.MassProfile.TwistInvariant
import K3Twists.CategoryTheory.Triangulated.StabilityCondition.Mass.TwistCone
import K3Twists.LinearAlgebra.Matrix.Cartan.Opposition

/-!
# The abelian mass closure: the consistency model and examples

* The consistency model `AbelianMassClosureHypotheses.model ρ`, whose stability conditions are the
  points of the chart domain and whose objects are all classes, satisfies the hypotheses of the
  closed-ball theorem for every `ρ ≥ 1`: the classes contain the null cone of the model form,
  which has a hyperbolic pair, so they determine the form, and the vectors of a basis span. Its
  mass closure is a closed ball of dimension `2ρ + 2`.
* The chart point `0` is the round frame of the positive plane `P₀`, with charge `x ↦ x/2` on it.
* Small checks of the twist, Fekete, Crofton and ADE statements.

Built by `lake test`.
-/

open Set Metric Mukai Mukai.AbelianChart

namespace AbelianClosureModel

/-- The classes of the model determine the form, for `ρ ≥ 1`. -/
theorem determinesForm_model {ρ : ℕ} (hρ : 0 < ρ) :
    DeterminesForm (form ρ) (range (AbelianMassClosureHypotheses.model ρ).cls) := by
  obtain ⟨he, hf, hef⟩ := form_hyperbolic hρ
  refine determinesForm_of_subset form_comm he hf hef fun v _ => ?_
  exact ⟨v, rfl⟩

/-- A basis of the model space, as a finite set of objects whose classes span. -/
noncomputable def basisSet (ρ : ℕ) : Finset (ℂ × (Fin ρ → ℝ)) :=
  Finset.univ.image (Module.finBasis ℝ (ℂ × (Fin ρ → ℝ)))

theorem span_basisSet (ρ : ℕ) :
    Submodule.span ℝ ((AbelianMassClosureHypotheses.model ρ).cls '' (basisSet ρ : Set _)) = ⊤ := by
  have : (AbelianMassClosureHypotheses.model ρ).cls '' (basisSet ρ : Set _) =
      range (Module.finBasis ℝ (ℂ × (Fin ρ → ℝ))) := by
    simp [basisSet, AbelianMassClosureHypotheses.model]
  rw [this]
  exact (Module.finBasis ℝ _).span_eq

/-- **The mass closure of the model is a closed ball of dimension `2ρ + 2`.** -/
example {ρ : ℕ} (hρ : 0 < ρ) :
    ∃ e : closure (range ((AbelianMassClosureHypotheses.model ρ).normalizedMass (basisSet ρ))) ≃ₜ
        closedBall (0 : EuclideanSpace ℝ (Fin (2 * ρ + 2))) 1,
      ∀ x, ((e x : EuclideanSpace ℝ (Fin (2 * ρ + 2))) ∈ ball 0 1 ↔
        (x : (ℂ × (Fin ρ → ℝ)) → ℝ) ∈
          range ((AbelianMassClosureHypotheses.model ρ).normalizedMass (basisSet ρ))) :=
  (AbelianMassClosureHypotheses.model ρ).exists_homeomorph_closure_range_normalizedMass hρ
    (determinesForm_model hρ) (span_basisSet ρ)

/-- The origin of the chart is the round frame of `P₀`: it lies in the chart domain. -/
example (ρ : ℕ) : (0 : ℂ × (Fin ρ → ℂ)) ∈ chartDomain ρ := by
  simp [chartDomain]

/-- The charge of the origin is `x ↦ x/2` on `P₀`. -/
example (ρ : ℕ) (x : ℂ) : charge (0 : ℂ × (Fin ρ → ℂ)) (x, 0) = x / 2 := by
  simp

/-- The point `(1, 0)` lies on the boundary: `‖z‖ = 1`. -/
example (ρ : ℕ) : ((1 : ℂ), (0 : Fin ρ → ℂ)) ∈ chartClosure ρ \ chartDomain ρ := by
  simp [chartClosure, chartDomain]

/-- A profile vanishing on the centre of a twist is twist-invariant: the zero profile. -/
example (T : ℕ ≃ ℕ) : ⇑(0 : Profile ℕ) ∘ T = ⇑(0 : Profile ℕ) :=
  Profile.comp_equiv_eq_of_apply_eq_zero 0 T (fun _ => 1) 0 (fun _ => by simp)
    (fun _ => by simp) rfl

/-- Fekete between two linear bounds for `λ_k = k`: the limit is `1`. -/
example : ∃ c ∈ Icc (1 : ℝ) 1, Filter.Tendsto (fun k : ℕ => (k : ℝ) / k) Filter.atTop
    (nhds c) :=
  Subadditive.exists_tendsto_div_of_le (u := fun k : ℕ => (k : ℝ))
    (fun m n => by push_cast; exact le_rfl) (w := 0) (fun k => by simp) (fun k => by simp)

/-- The Crofton pairing of two point masses of the model is the absolute pairing. -/
example (ρ : ℕ) (v w : ℂ × (Fin ρ → ℝ)) :
    crofton (form ρ) (MeasureTheory.Measure.dirac v) (MeasureTheory.Measure.dirac w) =
      |form ρ v w| :=
  crofton_dirac_dirac _ v w

/-- The rotated-heart average at `φ = 0`. -/
example : (Real.pi / 2 : ℂ) * ((∫ θ in (0 : ℝ)..0, Complex.exp (-(Real.pi * Complex.I) * θ)) -
    ∫ θ in (0 : ℝ)..1, Complex.exp (-(Real.pi * Complex.I) * θ)) = Complex.I := by
  simpa using integral_rotatedHeart 0

open Matrix in
/-- The weight `λ - w₀λ` of `E₈` for the fundamental weight at the end of the long arm. -/
example : CartanMatrix.oppositionMatrixE₈ *ᵥ ![0, 0, 0, 0, 0, 0, 0, 1] =
    ![4, 6, 8, 12, 10, 8, 6, 4] := by
  decide

end AbelianClosureModel
