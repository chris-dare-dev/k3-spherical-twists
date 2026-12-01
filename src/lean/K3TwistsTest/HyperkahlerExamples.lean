/-
Copyright (c) 2026 Chris Dare. All rights reserved.
Released under the MIT license.
-/
import K3Twists.Analysis.Quaternion.Hyperkahler
import K3Twists.LinearAlgebra.ExteriorPower.PluckerFour

/-!
# Linear hyperkähler algebra and Plücker coordinates: examples

Regression tests for `Analysis/Quaternion/Hyperkahler.lean` and
`LinearAlgebra/ExteriorPower/PluckerFour.lean`.

* **The plane of `1` and `i` is a complex line for `I`**: `ω_I(1, i) = 1 = area(1, i)`, the
  equality case of Wirtinger's inequality with `s = 0`, `t = 1`; it is `ω_J`-isotropic.
* **The coordinate planes in Plücker coordinates**: `e₁ ∧ e₂ = (1, 0, 0, 0, 0, 0)`,
  `(e₁ ∧ e₂) · (e₃ ∧ e₄) = 1`, and the class `e₁ ∧ e₂ + e₃ ∧ e₄` of a symplectic form has
  square `2`, so it is not decomposable.

Built by `lake test`.
-/

namespace K3TwistsTest.HyperkahlerExamples

open Quaternion Quaternion.Hyperkahler

/-- `ω_I(1, i) = ⟪i, i⟫ = 1`. -/
example : omega unitI 1 unitI = 1 := by
  rw [omega_unitI]
  simp [unitI]

/-- The plane of `1` and `i` is a complex line for `I`: equality in Wirtinger's inequality. -/
example : omega unitI 1 unitI = area 1 unitI :=
  (omega_eq_area_iff (by simp [unitI]) (by simp [unitI, normSq_def']) 1 unitI).mpr
    ⟨0, 1, zero_le_one, by simp [unitI]⟩

/-- It is isotropic for `ω_J`. -/
example : omega unitJ 1 unitI = 0 := by
  rw [omega_unitJ]
  simp [unitI]

/-- `e₁ ∧ e₂ = (1, 0, 0, 0, 0, 0)`. -/
example : Plucker.wedge (R := ℤ) ![1, 0, 0, 0] ![0, 1, 0, 0] = ![1, 0, 0, 0, 0, 0] := by
  ext i; fin_cases i <;> simp [Plucker.wedge]

/-- `(e₁ ∧ e₂) · (e₃ ∧ e₄) = 1`. -/
example : Plucker.pairing (R := ℤ) (Plucker.wedge ![1, 0, 0, 0] ![0, 1, 0, 0])
    (Plucker.wedge ![0, 0, 1, 0] ![0, 0, 0, 1]) = 1 := by
  simp [Plucker.pairing, Plucker.wedge]

/-- `e₁ ∧ e₂ + e₃ ∧ e₄` has square `2`, so it is not of the form `a ∧ b`. -/
example : ¬ ∃ a b : Fin 4 → ℚ, (![1, 0, 0, 0, 0, 1] : Fin 6 → ℚ) = Plucker.wedge a b := by
  rintro ⟨a, b, h⟩
  have h1 := Plucker.pairing_wedge_self a b
  rw [← h] at h1
  simp [Plucker.pairing] at h1

end K3TwistsTest.HyperkahlerExamples
