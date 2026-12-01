/-
Copyright (c) 2026 Chris Dare. All rights reserved.
Released under the MIT license.
-/
import K3Twists.Analysis.Complex.ConjugateLinear
import K3Twists.CategoryTheory.Triangulated.StabilityCondition.Mass.Directional

/-!
# Masses for the seminorms `z ↦ ‖a z + b z̄‖` and their directional limit

For a prestability condition `σ` and `a, b ∈ ℂ`, the mass `M_{σ,p_{a,b}}` for the seminorm
`p_{a,b}(z) = ‖a z + b z̄‖` (`Complex.conjSeminorm`) is the mass of `σ` after composing its charge
with the real linear map `z ↦ a z + b z̄`. When `a` and `b` vary with `b/a → e^{2iψ}`, the
normalized masses converge on every object to twice the directional profile:

  `M_{σ,p_{a,b}}(E) / ‖a‖ → 2 ν_{σ,ψ}(E)` (`tendsto_inv_norm_mul_massBy_conjSeminorm`).

The limit is termwise over one HN filtration, from the limit of the seminorms in
`Analysis/Complex/ConjugateLinear.lean`.

## Real objects

As in `Mass/Directional.lean`: the statement holds for every prestability condition, and Mathlib
has no triangulated category carrying a slicing to instantiate it with.
-/

open CategoryTheory CategoryTheory.Limits Filter Topology

namespace CategoryTheory.Triangulated.PreStabilityCondition.WithClassMap

universe u v u'

variable {C : Type u} [Category.{v} C] [HasZeroObject C] [HasShift C ℤ]
  [Preadditive C] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]
variable {Λ : Type u'} [AddCommGroup Λ] {v : K₀ C →+ Λ}

/-- **The directional profile as a limit of masses for `p_{a,b}`.** If `b i / a i → e^{2iψ}`
with `a i ≠ 0` eventually, then `‖a i‖⁻¹ M_{σ,p_{a i, b i}}(E) → 2 ν_{σ,ψ}(E)` for every
object `E`. -/
theorem tendsto_inv_norm_mul_massBy_conjSeminorm (σ : WithClassMap C v) {ι : Type*}
    {l : Filter ι} {a b : ι → ℂ} {ψ : ℝ} (ha : ∀ᶠ i in l, a i ≠ 0)
    (hba : Tendsto (fun i => b i / a i) l (𝓝 (Complex.exp (2 * ψ * Complex.I)))) (E : C) :
    Tendsto (fun i => ‖a i‖⁻¹ * σ.massBy (Complex.conjSeminorm (a i) (b i)) E) l
      (𝓝 (2 * σ.directional ψ E)) := by
  obtain ⟨F⟩ := σ.slicing.hn_exists E
  simp_rw [σ.massBy_eq_sum _ F, σ.directional_eq_sum ψ F, Finset.mul_sum,
    Complex.conjSeminorm_apply]
  exact tendsto_finsetSum _ fun j _ => Complex.tendsto_inv_norm_mul_conjLinear ha hba _

end CategoryTheory.Triangulated.PreStabilityCondition.WithClassMap
