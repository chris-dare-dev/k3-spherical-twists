/-
Copyright (c) 2026 Chris Dare. All rights reserved.
Released under the MIT license.
-/
import K3Twists.CategoryTheory.MassProfile.TensorPowerMass

/-!
# The inputs of the tensor-power estimate are consistent

A model of `TensorPowerMassHypotheses` on one object of mass one and rank zero, with `e = 1` and
every tensor product the identity. Every field holds, and the estimate reads `|1| ≤ 3 + 2k`.

The model says nothing about K3 surfaces; it only shows that the list of inputs can be met.

Built by `lake test`.
-/

namespace K3TwistsTest.TensorPowerMassModel

open scoped NNReal

/-- The model: one object, mass one, rank zero. -/
noncomputable def model : TensorPowerMassHypotheses Unit where
  mass _ := 1
  tensor _ E := E
  tensor_zero _ := rfl
  curve _ E := E
  rank _ := 0
  e := 1
  e_nonneg := zero_le_one
  lower _ _ := by norm_num
  curve_step _ _ := by norm_num
  tensor_step _ _ := by norm_num
  curve_zero_le _ := by norm_num

example (k : ℕ) :
    |(model.mass (model.tensor k ()) : ℝ) - model.e * k ^ 2 * model.rank () / 2| ≤
      3 * model.mass () + k * (model.mass () + model.mass (model.tensor (-1) ()) +
        model.e * model.rank () / 2) :=
  model.abs_mass_tensor_sub_le () k

end K3TwistsTest.TensorPowerMassModel
