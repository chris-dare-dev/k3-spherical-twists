/-
Copyright (c) 2026 Chris Dare. All rights reserved.
Released under the MIT license.
-/
import K3Twists.AlgebraicGeometry.LocalProjectivePlane.Hypotheses

/-!
# Finitely many chambers from bounds on two linear forms

The compactness argument for the local projective plane bounds, for a translate `Φ U` of the
geometric chamber, the sums `Σ_j Σ_{F ∈ 𝓕(Φ⁻¹ G_j)} |ℓ(A(Φ)(r(F), d(F)))|` for two linear forms
`ℓ₁, ℓ₂` on `Q_ℝ = ℝ²` (the imaginary parts of two central charges, through the bound of the slope
factors by the mass). If `‖w‖₁ ≤ K (|ℓ₁ w| + |ℓ₂ w|)`, such bounds bound `h_Φ`, and the chamber
bound `LocalPlaneHypotheses.finite_translates` leaves finitely many translates.

## Main results

* `LocalPlaneHypotheses.hPhi_le_of_forms`: `h_Φ ≤ K (s_{ℓ₁}(Φ) + s_{ℓ₂}(Φ))`.
* `LocalPlaneHypotheses.finite_translates_of_forms_le`: finitely many translates `Φ U` have
  `s_{ℓ₁}(Φ) ≤ M` and `s_{ℓ₂}(Φ) ≤ M`.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated CategoryTheory.Triangulated
open scoped Pointwise
open Matrix Matrix.SymmetricAction

namespace LocalProjectivePlane

namespace LocalPlaneHypotheses

variable {C : Type*} [Category C] [HasZeroObject C] [HasShift C ℤ]
  [Preadditive C] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]
  {v : K₀ C →+ PlaneClass} {Stab : Type*} [TopologicalSpace Stab] {Γ : Type*} [Group Γ]
  [MulAction Γ Stab] {Aut : Type*} (H : LocalPlaneHypotheses C v Stab Γ Aut)

/-- `Σ_{F ∈ 𝓕(Φ⁻¹ E)} |ℓ(A(Φ)(r(F), d(F)))|`. -/
def formObj (ℓ : (Fin 2 → ℝ) → ℝ) (g : Γ) (E : C) : ℝ :=
  ((H.slopeFactors ((H.tri g).e.inverse.obj E)).map fun F =>
    |ℓ (toReal (H.A g : Matrix (Fin 2) (Fin 2) ℤ) *ᵥ rdR F)|).sum

/-- `s_ℓ(Φ) = Σ_{j = -1, 0, 1} Σ_{F ∈ 𝓕(Φ⁻¹ G_j)} |ℓ(A(Φ)(r(F), d(F)))|`. -/
def formSum (ℓ : (Fin 2 → ℝ) → ℝ) (g : Γ) : ℝ :=
  H.formObj ℓ g (H.G (-1)) + H.formObj ℓ g (H.G 0) + H.formObj ℓ g (H.G 1)

lemma hObj_le_of_forms {K : ℝ} (ℓ₁ ℓ₂ : (Fin 2 → ℝ) → ℝ)
    (hK : ∀ w, l1 w ≤ K * (|ℓ₁ w| + |ℓ₂ w|)) (g : Γ) (E : C) :
    H.hObj g E ≤ K * (H.formObj ℓ₁ g E + H.formObj ℓ₂ g E) := by
  unfold hObj formObj
  generalize H.slopeFactors ((H.tri g).e.inverse.obj E) = l
  induction l with
  | nil => simp
  | cons F l ih =>
    simp only [List.map_cons, List.sum_cons]
    have := hK (toReal (H.A g : Matrix (Fin 2) (Fin 2) ℤ) *ᵥ rdR F)
    linarith

/-- **`h_Φ ≤ K (s_{ℓ₁}(Φ) + s_{ℓ₂}(Φ))`** when `‖w‖₁ ≤ K (|ℓ₁ w| + |ℓ₂ w|)`. -/
theorem hPhi_le_of_forms {K : ℝ} (ℓ₁ ℓ₂ : (Fin 2 → ℝ) → ℝ)
    (hK : ∀ w, l1 w ≤ K * (|ℓ₁ w| + |ℓ₂ w|)) (g : Γ) :
    H.hPhi g ≤ K * (H.formSum ℓ₁ g + H.formSum ℓ₂ g) := by
  have h1 := H.hObj_le_of_forms ℓ₁ ℓ₂ hK g (H.G (-1))
  have h2 := H.hObj_le_of_forms ℓ₁ ℓ₂ hK g (H.G 0)
  have h3 := H.hObj_le_of_forms ℓ₁ ℓ₂ hK g (H.G 1)
  simp only [hPhi, formSum]
  linarith

/-- **Finitely many chambers.** If `‖w‖₁ ≤ K (|ℓ₁ w| + |ℓ₂ w|)` with `K ≥ 0`, only finitely many
translates `Φ U` have `s_{ℓ₁}(Φ) ≤ M` and `s_{ℓ₂}(Φ) ≤ M`. -/
theorem finite_translates_of_forms_le {K : ℝ} (hK₀ : 0 ≤ K) (ℓ₁ ℓ₂ : (Fin 2 → ℝ) → ℝ)
    (hK : ∀ w, l1 w ≤ K * (|ℓ₁ w| + |ℓ₂ w|)) (M : ℝ) :
    {S : Set Stab | ∃ g : Γ, S = g • H.U ∧ H.formSum ℓ₁ g ≤ M ∧ H.formSum ℓ₂ g ≤ M}.Finite := by
  refine (H.finite_translates (K * (M + M))).subset ?_
  rintro S ⟨g, rfl, h₁, h₂⟩
  refine ⟨g, rfl, (H.hPhi_le_of_forms ℓ₁ ℓ₂ hK g).trans ?_⟩
  exact mul_le_mul_of_nonneg_left (by linarith) hK₀

end LocalPlaneHypotheses

end LocalProjectivePlane
