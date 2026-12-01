/-
Copyright (c) 2026 Chris Dare. All rights reserved.
Released under the MIT license.
-/
import K3Twists.LinearAlgebra.Lattice.Mukai.PicardRankOne
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Group.Commute.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Group

/-!
# The rotation `Φ = T_𝒪 ∘ (⊗L)` and the chain words

Let `X` be a K3 surface of Picard rank one and degree `2d`, `L = 𝒪_X(H)` and `T_m` the twist along
`L^m`. Since `T_m = L^m T₀ L^{-m}`, the chain word `T₀ T₁ ⋯ T_{n-1}` is `Φⁿ L^{-n}` with
`Φ = T₀ ∘ L` (`prod_map_range_conj`, a statement about any group).

On the Mukai lattice `⊗L` acts by `(r, c, s) ↦ (r, c + r, s + 2dc + dr)` and `T₀` by the reflection
`(r, c, s) ↦ (-s, c, -r)` in `v(𝒪) = (1, 0, 1)`. So `Φ` has the matrix
`!![-d, -2d, -1; 1, 1, 0; -1, 0, 0]`, with characteristic polynomial `(X + 1)(X² + (d - 2)X + 1)`.
It has order `6`, `4`, `6` for `d = 1, 2, 3`, with `Φ³ = -1` for `d = 1`; for `d = 4`, `-Φ` is
unipotent and not `1`.

The functor identities `Φ⁴ = [2]` (degree 4) and `Φ⁶ = [2]` (degree 2) are the theorem of
Canonaco and Karp on Calabi–Yau hypersurfaces in weighted projective spaces; they are not
formalized here.

## Main results

* `prod_map_range_conj`: `∏_{m<n} L^m T₀ L^{-m} = (T₀ L)ⁿ L^{-n}` in any group.
* `MukaiVector.lineTensor`, `MukaiVector.rotation`, `MukaiVector.rotation_eq_reflect`: `⊗L` and
  `Φ`, with `Φ` the reflection of `mukaiForm d` in `v(𝒪)` after `⊗L`.
* `MukaiVector.rotationMatrix`, `MukaiVector.charpoly_rotationMatrix`: the matrix and its
  characteristic polynomial.
* `MukaiVector.orderOf_rotationMatrix_one`, `MukaiVector.rotationMatrix_one_pow_three`,
  `MukaiVector.orderOf_rotationMatrix_two`, `MukaiVector.orderOf_rotationMatrix_three`,
  `MukaiVector.rotationMatrix_four_add_one_pow_three`, `MukaiVector.rotationMatrix_four_ne`:
  the orders in degrees `2`, `4`, `6` and the unipotent case in degree `8`.
* `MukaiVector.sum_chain_four`: `∑_{i,j<4} (2 + 2(j - 4n - i)²) = 112 + 512 n²`, the sum of the
  sixteen Ext numbers `h(L^i, D₄ⁿ L^j)` in degree 8.
-/

open Matrix

/-- **Chain words.** With `T m = L^m T₀ L^{-m}`, `T 0 * T 1 * ⋯ * T (n - 1) = (T₀ L)ⁿ L^{-n}`. -/
theorem prod_map_range_conj {G : Type*} [Group G] (T₀ L : G) (n : ℕ) :
    ((List.range n).map fun m : ℕ => L ^ (m : ℤ) * T₀ * L ^ (-(m : ℤ))).prod =
      (T₀ * L) ^ n * L ^ (-(n : ℤ)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.prod_append, ih, List.map_singleton,
      List.prod_singleton, pow_succ]
    push_cast
    rw [zpow_neg, zpow_neg, zpow_add_one, ← zpow_natCast]
    group

namespace MukaiVector

variable {R : Type*} [CommRing R]

/-- `⊗L` in degree `2d`: `(r, c, s) ↦ (r, c + r, s + 2dc + dr)`. -/
def lineTensor (d : R) (u : MukaiVector R) : MukaiVector R :=
  ⟨u.r, u.c + u.r, u.s + 2 * d * u.c + d * u.r⟩

/-- `lineTensor d` is multiplication by `e^H`, sending `v(L^m)` to `v(L^{m+1})`. -/
theorem lineTensor_lineBundle (d m : R) : lineTensor d (lineBundle d m) = lineBundle d (m + 1) := by
  ext <;> simp [lineTensor, lineBundle]; ring

/-- `T₀` on Mukai vectors: `(r, c, s) ↦ (-s, c, -r)`. -/
theorem reflect_lineBundle_zero (d : R) (u : MukaiVector R) :
    BilinearForm.reflect (mukaiForm d) (lineBundle d 0) u = ⟨-u.s, u.c, -u.r⟩ := by
  rw [bilinearFormReflect_apply]
  ext <;> simp [pairing, lineBundle]; ring

/-- The rotation `Φ = T₀ ∘ (⊗L)`. -/
def rotation (d : R) (u : MukaiVector R) : MukaiVector R :=
  ⟨-d * u.r - 2 * d * u.c - u.s, u.r + u.c, -u.r⟩

theorem rotation_eq_reflect (d : R) (u : MukaiVector R) :
    rotation d u = BilinearForm.reflect (mukaiForm d) (lineBundle d 0) (lineTensor d u) := by
  rw [reflect_lineBundle_zero]
  ext <;> simp [rotation, lineTensor] <;> ring

/-- The matrix of `Φ` in the coordinates `(r, c, s)`. -/
def rotationMatrix (d : R) : Matrix (Fin 3) (Fin 3) R :=
  !![-d, -2 * d, -1; 1, 1, 0; -1, 0, 0]

theorem rotationMatrix_mulVec (d : R) (u : MukaiVector R) :
    rotationMatrix d *ᵥ ![u.r, u.c, u.s] =
      ![(rotation d u).r, (rotation d u).c, (rotation d u).s] := by
  ext i; fin_cases i <;>
    simp [rotationMatrix, rotation, mulVec, dotProduct, Fin.sum_univ_three]
  ring

theorem trace_rotationMatrix (d : R) : (rotationMatrix d).trace = 1 - d := by
  simp [rotationMatrix, trace_fin_three]; ring

/-- `χ_Φ = (X + 1)(X² + (d - 2)X + 1)`. -/
theorem charpoly_rotationMatrix (d : R) :
    (rotationMatrix d).charpoly =
      (Polynomial.X + 1) * (Polynomial.X ^ 2 + Polynomial.C (d - 2) * Polynomial.X + 1) := by
  rw [Matrix.charpoly, Matrix.det_fin_three]
  simp [rotationMatrix, map_ofNat Polynomial.C 2]
  ring

/-- Degree 2: `Φ³ = -1`. -/
theorem rotationMatrix_one_pow_three : rotationMatrix (1 : ℤ) ^ 3 = -1 := by
  decide

/-- Degree 2: `Φ` has order `6`. -/
theorem orderOf_rotationMatrix_one : orderOf (rotationMatrix (1 : ℤ)) = 6 := by
  rw [orderOf_eq_iff (by norm_num)]
  refine ⟨by decide, fun m hm hm0 => ?_⟩
  interval_cases m <;> decide

/-- Degree 4: `Φ` has order `4`. -/
theorem orderOf_rotationMatrix_two : orderOf (rotationMatrix (2 : ℤ)) = 4 := by
  rw [orderOf_eq_iff (by norm_num)]
  refine ⟨by decide, fun m hm hm0 => ?_⟩
  interval_cases m <;> decide

/-- Degree 6: `Φ` has order `6`. -/
theorem orderOf_rotationMatrix_three : orderOf (rotationMatrix (3 : ℤ)) = 6 := by
  rw [orderOf_eq_iff (by norm_num)]
  refine ⟨by decide, fun m hm hm0 => ?_⟩
  interval_cases m <;> decide

/-- Degree 8: `-Φ = 1 - (Φ + 1)` is unipotent, `(Φ + 1)³ = 0`. -/
theorem rotationMatrix_four_add_one_pow_three : (rotationMatrix (4 : ℤ) + 1) ^ 3 = 0 := by
  decide

theorem rotationMatrix_four_ne : rotationMatrix (4 : ℤ) ≠ -1 := by
  decide

/-- The sixteen Ext numbers `h(L^i, D₄ⁿ L^j) = 2 + 2(j - 4n - i)²` in degree 8 add up to
`112 + 512 n²`. -/
theorem sum_chain_four (n : ℤ) :
    ∑ i : Fin 4, ∑ j : Fin 4, (2 + 2 * ((j : ℤ) - 4 * n - i) ^ 2) = 112 + 512 * n ^ 2 := by
  simp [Fin.sum_univ_four]
  ring

end MukaiVector
