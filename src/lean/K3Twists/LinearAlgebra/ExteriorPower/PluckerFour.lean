/-
Copyright (c) 2026 Chris Dare. All rights reserved.
Released under the MIT license.
-/
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Algebra.Field.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-!
# Plücker coordinates on `Λ² R⁴` and the wedge form

The second exterior power of `R⁴` is written in the six Plücker coordinates
`c = (c₁₂, c₁₃, c₁₄, c₂₃, c₂₄, c₃₄)`, indexed by `Fin 6` in this order. The wedge of two vectors is
`(a ∧ b)ᵢⱼ = aᵢ bⱼ - aⱼ bᵢ` (`wedge`), and the **wedge form** is the polarized Pfaffian

  `c · c' = c₁₂ c'₃₄ - c₁₃ c'₂₄ + c₁₄ c'₂₃ + c₂₃ c'₁₄ - c₂₄ c'₁₃ + c₃₄ c'₁₂` (`pairing`),

so that `(a ∧ b) ∧ (c ∧ d) = det(a, b, c, d) e₁ ∧ e₂ ∧ e₃ ∧ e₄`
(`pairing_wedge_wedge`). Over `ℝ` it has signature `(3, 3)`
(`LinearAlgebra/ExteriorPower/PluckerFourSignature.lean`).

* `pairing_wedge_self`: **decomposable classes are isotropic**, `(a ∧ b) · (a ∧ b) = 0` (the
  Plücker relation);
* `exists_wedge_eq_of_pairing_self_eq_zero`: conversely, **over a field every isotropic class is
  decomposable**: `c · c = 0` implies `c = a ∧ b`.

For the flat four-torus `T = ℝ⁴/ℤ⁴`, `H²(T, ℤ) = Λ² ℤ⁴` with the cup product as the wedge form,
and a class `a ∧ b` is the class of the subtorus spanned by `a` and `b`. The integral statement
(a primitive isotropic class is `± a ∧ b` for a basis of a saturated sublattice of rank two) is in
`LinearAlgebra/ExteriorPower/PluckerFourLattice.lean`; the integrality of `g` when `Λ² g` is
integral is not here.
-/

namespace Plucker

variable {R : Type*} [CommRing R]

/-- The Plücker coordinates `(a ∧ b)ᵢⱼ = aᵢ bⱼ - aⱼ bᵢ`, in the order `12, 13, 14, 23, 24, 34`. -/
def wedge (a b : Fin 4 → R) : Fin 6 → R :=
  ![a 0 * b 1 - a 1 * b 0, a 0 * b 2 - a 2 * b 0, a 0 * b 3 - a 3 * b 0,
    a 1 * b 2 - a 2 * b 1, a 1 * b 3 - a 3 * b 1, a 2 * b 3 - a 3 * b 2]

/-- The wedge form `c · c' = c₁₂ c'₃₄ - c₁₃ c'₂₄ + c₁₄ c'₂₃ + c₂₃ c'₁₄ - c₂₄ c'₁₃ + c₃₄ c'₁₂`. -/
def pairing (c c' : Fin 6 → R) : R :=
  c 0 * c' 5 - c 1 * c' 4 + c 2 * c' 3 + c 3 * c' 2 - c 4 * c' 1 + c 5 * c' 0

theorem pairing_comm (c c' : Fin 6 → R) : pairing c c' = pairing c' c := by
  simp only [pairing]; ring

theorem wedge_swap (a b : Fin 4 → R) : wedge b a = -wedge a b := by
  ext i; fin_cases i <;> simp [wedge] <;> ring

theorem wedge_self (a : Fin 4 → R) : wedge a a = 0 := by
  ext i; fin_cases i <;> simp [wedge] <;> ring

/-- **`(a ∧ b) · (c ∧ d) = det(a, b, c, d)`.** -/
theorem pairing_wedge_wedge (a b c d : Fin 4 → R) :
    pairing (wedge a b) (wedge c d) = Matrix.det (Matrix.of ![a, b, c, d]) := by
  rw [Matrix.det_succ_row_zero]
  simp [Fin.sum_univ_succ, Matrix.det_fin_three, Fin.succAbove, pairing, wedge]
  ring

/-- **The Plücker relation**: `(a ∧ b) · (a ∧ b) = 0`. -/
theorem pairing_wedge_self (a b : Fin 4 → R) : pairing (wedge a b) (wedge a b) = 0 := by
  simp only [pairing, wedge, Matrix.cons_val]
  ring

/-- `c · c = 2 (c₁₂ c₃₄ - c₁₃ c₂₄ + c₁₄ c₂₃)`. -/
theorem pairing_self (c : Fin 6 → R) :
    pairing c c = 2 * (c 0 * c 5 - c 1 * c 4 + c 2 * c 3) := by
  simp only [pairing]; ring

/-- **Isotropic classes are decomposable over a field.** If `c · c = 0`, with `2 ≠ 0`, then
`c = a ∧ b` for some `a, b`: for `c₁₂ ≠ 0` take `a = (1, 0, -c₂₃/c₁₂, -c₂₄/c₁₂)` and
`b = (0, c₁₂, c₁₃, c₁₄)`, and similarly in the other charts. -/
theorem exists_wedge_eq_of_pairing_self_eq_zero {K : Type*} [Field K] (h2 : (2 : K) ≠ 0)
    {c : Fin 6 → K} (hc : pairing c c = 0) : ∃ a b : Fin 4 → K, c = wedge a b := by
  have hP : c 0 * c 5 - c 1 * c 4 + c 2 * c 3 = 0 := by
    rw [pairing_self] at hc
    exact (mul_eq_zero.mp hc).resolve_left h2
  -- in the chart `cᵢⱼ ≠ 0` take `a = uᵢ / cᵢⱼ`, `b = uⱼ` for the rows `u` of the matrix of `c`
  have key : ∀ (a b : Fin 4 → K), (∀ i, c i = wedge a b i) → ∃ a b : Fin 4 → K, c = wedge a b :=
    fun a b h => ⟨a, b, funext h⟩
  by_cases h0 : c 0 ≠ 0
  · refine key ((c 0)⁻¹ • ![0, c 0, c 1, c 2]) ![-c 0, 0, c 3, c 4] fun i => ?_
    fin_cases i <;> simp [wedge] <;> field_simp
    linear_combination hP
  by_cases h1 : c 1 ≠ 0
  · refine key ((c 1)⁻¹ • ![0, c 0, c 1, c 2]) ![-c 1, -c 3, 0, c 5] fun i => ?_
    fin_cases i <;> simp [wedge] <;> field_simp
    linear_combination -hP
  by_cases h2' : c 2 ≠ 0
  · refine key ((c 2)⁻¹ • ![0, c 0, c 1, c 2]) ![-c 2, -c 4, -c 5, 0] fun i => ?_
    fin_cases i <;> simp [wedge] <;> field_simp
    linear_combination hP
  by_cases h3 : c 3 ≠ 0
  · refine key ((c 3)⁻¹ • ![-c 0, 0, c 3, c 4]) ![-c 1, -c 3, 0, c 5] fun i => ?_
    fin_cases i <;> simp [wedge] <;> field_simp
    linear_combination hP
  by_cases h4 : c 4 ≠ 0
  · refine key ((c 4)⁻¹ • ![-c 0, 0, c 3, c 4]) ![-c 2, -c 4, -c 5, 0] fun i => ?_
    fin_cases i <;> simp [wedge] <;> field_simp
    linear_combination -hP
  by_cases h5 : c 5 ≠ 0
  · refine key ((c 5)⁻¹ • ![-c 1, -c 3, 0, c 5]) ![-c 2, -c 4, -c 5, 0] fun i => ?_
    fin_cases i <;> simp [wedge] <;> field_simp
    linear_combination hP
  simp only [ne_eq, not_not] at h0 h1 h2' h3 h4 h5
  refine key 0 0 fun i => ?_
  fin_cases i <;> simp [wedge, h0, h1, h2', h3, h4, h5]

end Plucker
