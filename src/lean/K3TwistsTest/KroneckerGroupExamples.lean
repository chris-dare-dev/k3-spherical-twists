/-
Copyright (c) 2026 Chris Dare. All rights reserved.
Released under the MIT license.
-/
import K3Twists.Combinatorics.Quiver.Kronecker.CentralCharge
import K3Twists.LinearAlgebra.Matrix.SpecialLinearGroup.CountRepTrace

/-!
# The group `Γ_g` at `g = 3`: examples

`ρ(T₁T₂) = ab` has trace `-7 = 2 - 3²`, the least hyperbolic trace, so `T₁T₂` is not conjugate to
a power of a generator; `T₂⁻¹T₁` has the next trace `11`; the separating functional `Λ` takes the
value `2` at `z = -1 < -1/3`.

Built by `lake test`.
-/

namespace K3TwistsTest.KroneckerGroupExamples

open Matrix Quiver.Kronecker

example : (countRep 3 (FreeGroup.of 0 * FreeGroup.of 1) : Matrix (Fin 2) (Fin 2) ℤ).trace = -7 := by
  rw [trace_countRep_of_mul_of]; norm_num

example :
    (countRep 3 ((FreeGroup.of 1)⁻¹ * FreeGroup.of 0) : Matrix (Fin 2) (Fin 2) ℤ).trace = 11 := by
  rw [trace_countRep_inv_of_mul_of]; norm_num

/-- `T₁T₂` is not conjugate to a power of a generator. -/
example : ¬ ∃ (h : FreeGroup (Fin 2)) (i : Fin 2) (k : ℤ),
    FreeGroup.of 0 * FreeGroup.of 1 = h * FreeGroup.of i ^ k * h⁻¹ := fun h => by
  have := (trace_countRep_eq_two_iff (n := 3) (by norm_num) _).2 h
  rw [trace_countRep_of_mul_of] at this
  norm_num at this

/-- Every hyperbolic trace of `Γ₃` has absolute value at least `7`. -/
example (w : FreeGroup (Fin 2))
    (h : ¬ ∃ (h : FreeGroup (Fin 2)) (i : Fin 2) (k : ℤ), w = h * FreeGroup.of i ^ k * h⁻¹) :
    7 ≤ |(countRep 3 w : Matrix (Fin 2) (Fin 2) ℤ).trace| := by
  have := (sq_sub_two_le_abs_trace_countRep_of_not_conj (n := 3) (by norm_num) w h).2
  norm_num at this
  exact this

example : sepFun 3 (-1, 1) = 2 := sepFun_eq_two (by norm_num) (by norm_num)

end K3TwistsTest.KroneckerGroupExamples
