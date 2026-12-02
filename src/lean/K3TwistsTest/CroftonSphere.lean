/-
Copyright (c) 2026 Chris Dare. All rights reserved.
Released under the MIT license.
-/
import K3Twists.Analysis.Complex.CroftonPairing.Sphere

/-!
# The Crofton pairing on the unit vectors of nonnegative square: examples

* The measure of a central charge does not change under `Ω ↦ iΩ` (rotation by `π/2`) nor under
  conjugation.
* The pairing of two point masses is unchanged when the first is normalized to the sphere, so
  `i(δ_v, δ_w) = |B(v, w)|` holds for the normalized measure too.
* The pairing on `Σ` is weakly continuous.

Built by `lake test`.
-/

open MeasureTheory Mukai

namespace CroftonSphere

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

/-- `μ_{iΩ} = μ_Ω`: `i(a + ib) = -b + ia`. -/
example (a b : V) : ellipseMeasure (-b) a = ellipseMeasure a b := by
  have := ellipseMeasure_rotate a b (Real.pi / 2)
  simpa using this

example (a b : V) : ellipseMeasure a (-b) = ellipseMeasure a b := ellipseMeasure_conj a b

example (B : LinearMap.BilinForm ℝ V) (v w : V) :
    crofton B (toUnitMeasure (Measure.dirac v)) (Measure.dirac w) = |B v w| := by
  rw [crofton_toUnitMeasure_left, crofton_dirac_dirac]

example (B : LinearMap.BilinForm ℝ V) :
    Continuous fun p : FiniteMeasure (unitCone B) × FiniteMeasure (unitCone B) =>
      croftonOn B (unitCone B) p.1 p.2 :=
  continuous_croftonOn_unitCone B

end CroftonSphere
