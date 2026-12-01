/-
Copyright (c) 2026 Chris Dare. All rights reserved.
Released under the MIT license.
-/
import K3Twists.Analysis.Convex.TwistCountCone
import K3Twists.GroupTheory.PresentedGroup.CyclicFreeProduct
import K3Twists.LinearAlgebra.Lattice.Mukai.DoublePlaneDeck
import K3Twists.LinearAlgebra.Lattice.Mukai.Rotation
import K3Twists.LinearAlgebra.Matrix.SpecialLinearGroup.TraceGap

/-!
# Examples of the deck representations of a double plane

Integer-matrix checks of `DoublePlaneDeck`, kept as examples that must keep compiling: the
generators, a slope position, faithfulness on a commutator, the three-by-three representation on
a line bundle, the kernel basis of `ℤ/4 * ℤ` (generation only), the trace gap on `N(L²T_𝒪)` and
the faithful count representation of two twists at `n = 3`.
-/

open Matrix DoublePlaneDeck
open scoped MatrixGroups

/-- `ρ(T₁) = !![4, -1; 9, -2]` and `ρ(T₂) = !![7, -1; 36, -5]`. -/
example : (rep (FreeGroup.of 1) : Matrix (Fin 2) (Fin 2) ℤ) = !![4, -1; 9, -2] ∧
    (rep (FreeGroup.of 2) : Matrix (Fin 2) (Fin 2) ℤ) = !![7, -1; 36, -5] := by
  refine ⟨?_, ?_⟩ <;> rw [rep_of, coe_gen, genMatrix] <;> norm_num

/-- `ρ(T₀T₁) v₂` has slope in the interval `(-∞, 0)` of `T₀`. -/
example : let w := (rep (FreeGroup.mk [(0, true), (1, true)]) : Matrix (Fin 2) (Fin 2) ℤ) *ᵥ vc 2
    w 0 ≠ 0 ∧ (w 1 : ℚ) / w 0 < 0 := by
  have := slope_rep_mk_mem 2 (0, true) [(1, true)] (by simp) (by decide)
  simpa [slopeInterval] using this

/-- The commutator `[T₀, T₁]` acts non-trivially. -/
example : rep (FreeGroup.of 0 * FreeGroup.of 1 * (FreeGroup.of 0)⁻¹ * (FreeGroup.of 1)⁻¹) ≠ 1 := by
  rw [← map_one rep, rep_injective.ne_iff]
  decide

/-- `ρ₃(T₀)` sends `v(L) = (1, 1, 2)` to `(-2, 1, -1)`, and `(r, 3c) = (-2, 3) = ρ(T₀) v₁`. -/
example : rho3 (0 : ℤ) (MukaiVector.lineBundle 1 1) = ⟨-2, 1, -1⟩ := by
  ext <;> simp [rho3_apply, MukaiVector.lineBundle]

/-- In `ℤ/4 * ℤ` the four elements `T 0, …, T 3` generate the kernel of `χ`. -/
example : (CyclicFreeProduct.kernelBasis 4).range = CyclicFreeProduct.chi.ker :=
  CyclicFreeProduct.range_kernelBasis (by norm_num)

/-- `N(L² T_𝒪) = u² N₀` has trace `-4`: the bound `|tr| ≥ 4` is attained. -/
example : Matrix.trace ((cuspU ^ 2 * deckGen 0 : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) = -4 := by
  rw [SpecialLinearGroup.coe_mul, SpecialLinearGroup.coe_pow, coe_cuspU, coe_deckGen, deckMatrix]
  simp [trace_fin_two, sq]

/-- In degree 2 the rotation has order six. -/
example : orderOf (MukaiVector.rotationMatrix (1 : ℤ)) = 6 := MukaiVector.orderOf_rotationMatrix_one

/-- The count representation at `n = 3` sends the commutator of the two twists to a non-identity
matrix. -/
example : Matrix.twistCountRep 3 (FreeGroup.of 0 * FreeGroup.of 1 * (FreeGroup.of 0)⁻¹ *
    (FreeGroup.of 1)⁻¹) ≠ 1 := by
  rw [← map_one (Matrix.twistCountRep 3), (Matrix.twistCountRep_injective le_rfl).ne_iff]
  decide
