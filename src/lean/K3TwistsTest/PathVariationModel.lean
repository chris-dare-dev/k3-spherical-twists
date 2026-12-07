/-
Copyright (c) 2026 Chris Dare. All rights reserved.
Released under the MIT license.
-/
import K3Twists.CategoryTheory.Triangulated.StabilityCondition.Mass.PathVariation

/-!
# The bounds of a path of charges can hold together

`PathChargeBounds` holds on the constant path at one prestability condition, with `c₀ = 0` (the
charges do not move) and `K₀ = 0` for the zero function on classes. Its theorems then say that the
mass of an object is constant along the path.

This is a relative check: Mathlib has no triangulated category with a slicing yet, so the
prestability condition is a variable here.

Built by `lake test`.
-/

namespace CategoryTheory.Triangulated.PathVariationModel

open CategoryTheory CategoryTheory.Limits Set

variable {C : Type*} [Category C] [HasZeroObject C] [HasShift C ℤ]
  [Preadditive C] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]
  {Λ : Type*} [AddCommGroup Λ] {v : K₀ C →+ Λ}

/-- **The constant path** satisfies the charge bounds with `c₀ = K₀ = 0`. -/
theorem constantPath (σ : PreStabilityCondition.WithClassMap C v) (I : Set ℝ) (δ : Λ) :
    PathChargeBounds (fun _ ↦ σ) I (fun _ ↦ 0) δ 0 0 where
  K₀_nonneg := le_rfl
  c₀_nonneg := le_rfl
  lipschitz _ _ _ _ _ := by simp
  support _ _ _ _ _ _ := by simp

/-- On the constant path the theorem of the nondecreasing direction applies. -/
example (σ : PreStabilityCondition.WithClassMap C v) (δ : Λ) (E : C)
    (hE : LocalFactorBound (fun _ ↦ σ) (Icc 0 1) E) :
    MonotoneOn (fun s ↦ Real.exp (0 * 0 * s) * σ.mass E) (Icc 0 1) :=
  (constantPath σ (Icc 0 1) δ).monotoneOn_exp_mul_mass ordConnected_Icc continuousOn_const hE
    (monotoneOn_const)

end CategoryTheory.Triangulated.PathVariationModel
