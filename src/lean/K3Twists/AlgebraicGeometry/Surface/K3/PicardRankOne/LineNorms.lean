/-
Copyright (c) 2026 Chris Dare. All rights reserved.
Released under the MIT license.
-/
import K3Twists.AlgebraicGeometry.Surface.K3.PicardRankOne.TwistWords
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Norms along the lines of the double plane, and the four-point inequality on a line

On a line of the tree of a double plane the norm grows like an affine function `f N = α + βN` of
the distance `N` (along the axis of a twist) or like `φ N = 30 + 81N²` (along the axis of
`D = T₀T₁T₂`). For four points of a line with gaps `A, B, E ≥ 0` the three products of norms are
`P₁ = f(A) f(E)`, `P₂ = f(A + B + E) f(B)` and `P₃ = f(A + B) f(B + E)`, and

* `P₁ + P₂ - P₃ = α² + αβ(A + E)` and `P₃ - P₂ = β² A E` (`affine_products_add`,
  `affine_products_sub`), and `P₁ ≤ P₃`; so `P₃` is the largest and at most `P₁ + P₂`, hence at
  most twice the second (`affine_four_point`);
* for `ψ N = 9N + √30`, `ψ(N)²/2 ≤ φ(N) ≤ ψ(N)²` (`phi_le_psi_sq`, `psi_sq_le_two_mul_phi`),
  which turns the factor two of `ψ` into the factor `16` for `φ` (`phi_four_point`).

Along the axis of a twist `T_b` the norm is `2σ_b - 2 + (σ_b - 2)² |n|` with
`σ_b = Σ_c h(L^b, L^c)`: `20 + 81|n|` for `b = 0, 2` (`σ = 11`) and `14 + 36|n|` for `b = 1`
(`σ = 8`) (`twist_axis_norm`). Along the axis of `D` it is
`H(Dⁿ) = Σ_{k,c ≤ 2} (2 + (c - k - 3n)²) = 30 + 81n²` (`D_axis_norm`, a case of
`standard_H_formula`).
-/

namespace AlgebraicGeometry.K3.PicardRankOne

open Real

section Affine

variable {α β A B E : ℝ}

/-- `f(A) f(E) + f(A + B + E) f(B) - f(A + B) f(B + E) = α² + αβ(A + E)` for `f N = α + βN`. -/
theorem affine_products_add (α β A B E : ℝ) :
    (α + β * A) * (α + β * E) + (α + β * (A + B + E)) * (α + β * B) -
      (α + β * (A + B)) * (α + β * (B + E)) = α ^ 2 + α * β * (A + E) := by
  ring

/-- `f(A + B) f(B + E) - f(A + B + E) f(B) = β² A E`. -/
theorem affine_products_sub (α β A B E : ℝ) :
    (α + β * (A + B)) * (α + β * (B + E)) - (α + β * (A + B + E)) * (α + β * B) =
      β ^ 2 * A * E := by
  ring

/-- **The four-point inequality on a line.** With `α, β > 0` and gaps `A, B, E ≥ 0`, the product
`P₃ = f(A + B) f(B + E)` is the largest of the three and `P₃ ≤ P₁ + P₂ ≤ 2 max(P₁, P₂)`. -/
theorem affine_four_point (hα : 0 < α) (hβ : 0 < β) (hA : 0 ≤ A) (hB : 0 ≤ B) (hE : 0 ≤ E) :
    (α + β * A) * (α + β * E) ≤ (α + β * (A + B)) * (α + β * (B + E)) ∧
      (α + β * (A + B + E)) * (α + β * B) ≤ (α + β * (A + B)) * (α + β * (B + E)) ∧
      (α + β * (A + B)) * (α + β * (B + E)) ≤
        (α + β * A) * (α + β * E) + (α + β * (A + B + E)) * (α + β * B) ∧
      (α + β * (A + B)) * (α + β * (B + E)) ≤
        2 * max ((α + β * A) * (α + β * E)) ((α + β * (A + B + E)) * (α + β * B)) := by
  have h1 := affine_products_add α β A B E
  have h2 := affine_products_sub α β A B E
  have hp1 : (α + β * A) * (α + β * E) ≤ (α + β * (A + B)) * (α + β * (B + E)) :=
    mul_le_mul (by nlinarith) (by nlinarith) (by positivity) (by positivity)
  have hp2 : 0 ≤ β ^ 2 * A * E := by positivity
  have hp3 : 0 ≤ α ^ 2 + α * β * (A + E) := by positivity
  refine ⟨hp1, by linarith, by linarith, ?_⟩
  have := le_max_left ((α + β * A) * (α + β * E)) ((α + β * (A + B + E)) * (α + β * B))
  have := le_max_right ((α + β * A) * (α + β * E)) ((α + β * (A + B + E)) * (α + β * B))
  linarith

end Affine

/-! ### The axis of `D` -/

/-- `φ N = 30 + 81N²`, the norm `H(Dⁿ)` on the double plane. -/
def phi (N : ℝ) : ℝ := 30 + 81 * N ^ 2

/-- `ψ N = 9N + √30`. -/
noncomputable def psi (N : ℝ) : ℝ := 9 * N + √30

lemma psi_sq (N : ℝ) : psi N ^ 2 = 81 * N ^ 2 + 18 * √30 * N + 30 := by
  have h : √30 ^ 2 = 30 := Real.sq_sqrt (by norm_num)
  unfold psi
  linear_combination h

/-- `φ ≤ ψ²` for `N ≥ 0`. -/
theorem phi_le_psi_sq {N : ℝ} (hN : 0 ≤ N) : phi N ≤ psi N ^ 2 := by
  rw [psi_sq, phi]
  have := Real.sqrt_nonneg 30
  nlinarith

/-- `ψ² ≤ 2φ`, that is `ψ²/2 ≤ φ`. -/
theorem psi_sq_le_two_mul_phi (N : ℝ) : psi N ^ 2 ≤ 2 * phi N := by
  have h : √30 ^ 2 = 30 := Real.sq_sqrt (by norm_num)
  have : 0 ≤ (9 * N - √30) ^ 2 := sq_nonneg _
  rw [psi_sq, phi]
  nlinarith

lemma psi_nonneg {N : ℝ} (hN : 0 ≤ N) : 0 ≤ psi N := by
  unfold psi; have := Real.sqrt_nonneg 30; linarith

lemma phi_pos (N : ℝ) : 0 < phi N := by unfold phi; positivity

/-- **The factor `16` along the axis of `D`.** For gaps `A, B, E ≥ 0`,
`φ(A + B) φ(B + E) ≤ 16 max(φ(A) φ(E), φ(A + B + E) φ(B))`. -/
theorem phi_four_point {A B E : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (hE : 0 ≤ E) :
    phi (A + B) * phi (B + E) ≤ 16 * max (phi A * phi E) (phi (A + B + E) * phi B) := by
  have hs : (0 : ℝ) < √30 := by positivity
  obtain ⟨-, -, h3, -⟩ := affine_four_point (α := √30) (β := 9) hs (by norm_num) hA hB hE
  have hψ : ∀ N, psi N = √30 + 9 * N := fun N => by unfold psi; ring
  simp only [← hψ] at h3
  -- `φ(A + B) φ(B + E) ≤ (ψ(A + B) ψ(B + E))² ≤ (P₁ + P₂)² ≤ 4 max(P₁², P₂²) ≤ 16 max(Q₁, Q₂)`
  set P₁ := psi A * psi E
  set P₂ := psi (A + B + E) * psi B
  have hP₁ : 0 ≤ P₁ := mul_nonneg (psi_nonneg hA) (psi_nonneg hE)
  have hP₂ : 0 ≤ P₂ := mul_nonneg (psi_nonneg (by linarith)) (psi_nonneg hB)
  have hQ3 : phi (A + B) * phi (B + E) ≤ (psi (A + B) * psi (B + E)) ^ 2 := by
    rw [mul_pow]
    exact mul_le_mul (phi_le_psi_sq (by linarith)) (phi_le_psi_sq (by linarith))
      (phi_pos _).le (sq_nonneg _)
  have hPQ1 : P₁ ^ 2 ≤ 4 * (phi A * phi E) := by
    simp only [P₁, mul_pow]
    have := mul_le_mul (psi_sq_le_two_mul_phi A) (psi_sq_le_two_mul_phi E) (sq_nonneg _)
      (by have := phi_pos A; linarith)
    linarith
  have hPQ2 : P₂ ^ 2 ≤ 4 * (phi (A + B + E) * phi B) := by
    simp only [P₂, mul_pow]
    have := mul_le_mul (psi_sq_le_two_mul_phi (A + B + E)) (psi_sq_le_two_mul_phi B)
      (sq_nonneg _) (by have := phi_pos (A + B + E); linarith)
    linarith
  have h0 : 0 ≤ psi (A + B) * psi (B + E) :=
    mul_nonneg (psi_nonneg (by linarith)) (psi_nonneg (by linarith))
  have hsq : (psi (A + B) * psi (B + E)) ^ 2 ≤ (P₁ + P₂) ^ 2 := pow_le_pow_left₀ h0 h3 2
  have hm1 := le_max_left (phi A * phi E) (phi (A + B + E) * phi B)
  have hm2 := le_max_right (phi A * phi E) (phi (A + B + E) * phi B)
  nlinarith

/-! ### The norms along the axes -/

/-- The norm along the axis of a twist: `2σ - 2 + (σ - 2)²|n|` is `20 + 81|n|` for `σ = 11` and
`14 + 36|n|` for `σ = 8`, where `σ_b = Σ_c (2 + (c - b)²)` over `c ∈ {0, 1, 2}`. -/
theorem twist_axis_norm (n : ℤ) :
    (∑ c : Fin 3, (2 + ((c : ℤ) - 0) ^ 2) = 11 ∧ ∑ c : Fin 3, (2 + ((c : ℤ) - 1) ^ 2) = 8 ∧
      ∑ c : Fin 3, (2 + ((c : ℤ) - 2) ^ 2) = 11) ∧
    2 * 11 - 2 + (11 - 2) ^ 2 * |n| = 20 + 81 * |n| ∧
    2 * 8 - 2 + (8 - 2) ^ 2 * |n| = 14 + 36 * |n| := by
  refine ⟨⟨?_, ?_, ?_⟩, by ring, by ring⟩ <;> simp [Fin.sum_univ_three]

/-- The norm along the axis of `D`: `Σ_{k,c ≤ 2} (2 + (c - k - 3n)²) = 30 + 81n²`. -/
theorem D_axis_norm (n : ℤ) :
    ∑ k : Fin 3, ∑ c : Fin 3, (2 + ((c : ℤ) - k - 3 * n) ^ 2) = 30 + 81 * n ^ 2 := by
  simp [Fin.sum_univ_three]
  ring

end AlgebraicGeometry.K3.PicardRankOne
