/-
Copyright (c) 2026 Chris Dare. All rights reserved.
Released under the MIT license.
-/
import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
import K3Twists.LinearAlgebra.Matrix.SpecialLinearGroup.DeckRepresentation
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-!
# `SL₂` acting on symmetric 2×2 matrices

A triple `(r, d, c)` gives the symmetric matrix `V(r, d, c) = !![r, d; d, r + 2c]`, whose first
column is `(r, d)`. On these matrices `C ∈ SL₂` acts by `V ↦ C V Cᵀ`: this is the action of
`SL₂(ℤ)` on binary quadratic forms. This file proves the linear algebra of that action which bounds
a matrix of `SL₂(ℤ)` by its values on three symmetric matrices.

* `symV r d c` and `basisV j = V(1, j, j²/2)`, `j = -1, 0, 1`, a basis of the symmetric matrices
  (`sym_eq_basisV`).
* `symV_tensor`, `symV_twist`: with `C_L = !![1, 0; 1, 1]` and the rotation `J = !![0, -1; 1, 0]`,
  the substitutions `(r, d, c) ↦ (r, d + r, c + d + r/2)` and `(r, d, c) ↦ (-r - 2c, d, c)` are
  `V ↦ C_L V C_Lᵀ` and `V ↦ -J V Jᵀ`.
* `det_conj`, `det_neg_conj`: `V ↦ ±C V Cᵀ` preserves the determinant when `det C = ±1`;
  `det_sym_eq` writes the determinant as `((x+z)/2)² - ((x-z)/2)² - y²`, a form of signature
  `(1, 2)`; `neg_rot_conj` shows that `V ↦ -J V Jᵀ` is `V ↦ V - (tr V) · 1`, the reflection in the
  identity matrix `V(1, 0, 0)` for the polarization of the determinant; `det_symV_point` says that
  `V(0, 0, 1)` is isotropic.
* `l1_mulVec_e₂_le`: **the bound.** If `det C = 1` and `‖A C⁻¹ V_j C⁻ᵀ e₁‖₁ ≤ h_j` for
  `j = -1, 0, 1`, then `‖A e₂‖₁ ≤ 3 (h₋₁ + h₀ + h₁)`. The proof writes `A e₂` as the value at the
  reflection exchanging `C⁻ᵀ e₁` and `C e₂`, a symmetric matrix with entries of modulus at most one.
* `eq_cuspU_zpow_of_mulVec_e₂`: an integral matrix of determinant one which fixes `e₂` is a power
  of `DoublePlaneDeck.cuspU = !![1, 0; 1, 1]`.

## Tags

special linear group, binary quadratic form, symmetric matrix
-/

noncomputable section

open Matrix
open scoped MatrixGroups

namespace Matrix.SymmetricAction

lemma transpose_two {α : Type*} (a b c d : α) : !![a, b; c, d]ᵀ = !![a, c; b, d] := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

/-- The symmetric matrix `V(r, d, c) = !![r, d; d, r + 2c]`. -/
def symV (r d c : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := !![r, d; d, r + 2 * c]

/-- The three matrices `V_j = V(1, j, j²/2) = !![1, j; j, 1 + j²]`, for `j = -1, 0, 1`. -/
def basisV (j : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := symV 1 j (j ^ 2 / 2)

/-- The rotation `J` by a right angle. -/
def rot : Matrix (Fin 2) (Fin 2) ℝ := !![0, -1; 1, 0]

/-- `C_L = !![1, 0; 1, 1]` over `ℝ`. -/
def tensorMat : Matrix (Fin 2) (Fin 2) ℝ := !![1, 0; 1, 1]

/-- The symmetric matrices are spanned by `V_{-1}`, `V_0`, `V_1`:
`!![x, y; y, z] = (2x - z) V_0 + (z - x - y)/2 · V_{-1} + (z - x + y)/2 · V_1`. -/
theorem sym_eq_basisV (x y z : ℝ) :
    !![x, y; y, z] = (2 * x - z) • basisV 0 + ((z - x - y) / 2) • basisV (-1) +
      ((z - x + y) / 2) • basisV 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [basisV, symV] <;> ring

/-- The tensor product with `𝒪(1)` on signed classes: `V(r, d + r, c + d + r/2) = C_L V C_Lᵀ`. -/
theorem symV_tensor (r d c : ℝ) :
    symV r (d + r) (c + d + r / 2) = tensorMat * symV r d c * tensorMatᵀ := by
  simp only [symV, tensorMat, transpose_two, Matrix.mul_fin_two]
  ext i j; fin_cases i <;> fin_cases j <;> simp <;> ring

/-- The twist on signed classes: `V(-r - 2c, d, c) = -J V Jᵀ`. -/
theorem symV_twist (r d c : ℝ) : symV (-r - 2 * c) d c = -(rot * symV r d c * rotᵀ) := by
  simp only [symV, rot, transpose_two, Matrix.mul_fin_two]
  ext i j; fin_cases i <;> fin_cases j <;> simp; ring

/-- `V ↦ C V Cᵀ` preserves the determinant when `det C = ±1`. -/
theorem det_conj (C V : Matrix (Fin 2) (Fin 2) ℝ) (hC : C.det = 1 ∨ C.det = -1) :
    (C * V * Cᵀ).det = V.det := by
  rw [det_mul, det_mul, det_transpose]
  rcases hC with h | h <;> rw [h] <;> ring

/-- On 2×2 matrices `V ↦ -V` preserves the determinant, so `V ↦ -C V Cᵀ` does as well. -/
theorem det_neg_conj (C V : Matrix (Fin 2) (Fin 2) ℝ) (hC : C.det = 1 ∨ C.det = -1) :
    (-(C * V * Cᵀ)).det = V.det := by
  rw [det_neg, det_conj C V hC]; simp

/-- The determinant on symmetric matrices is `((x+z)/2)² - ((x-z)/2)² - y²`: a quadratic form of
signature `(1, 2)`. -/
theorem det_sym_eq (x y z : ℝ) :
    (!![x, y; y, z]).det = ((x + z) / 2) ^ 2 - ((x - z) / 2) ^ 2 - y ^ 2 := by
  rw [det_fin_two_of]; ring

/-- `V ↦ -J V Jᵀ` is `V ↦ V - (tr V) · 1`. Since the polarization of the determinant on 2×2
matrices is `b(V, W) = (tr V tr W - tr (V W))/2`, with `b(V, 1) = tr V / 2` and `b(1, 1) = 1`,
this is the reflection `V ↦ V - 2 b(V, 1)/b(1, 1) · 1` in the identity matrix `V(1, 0, 0)`. -/
theorem neg_rot_conj (x y z : ℝ) :
    -(rot * !![x, y; y, z] * rotᵀ) =
      !![x, y; y, z] - (!![x, y; y, z]).trace • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  simp only [rot, transpose_two, Matrix.mul_fin_two, Matrix.trace_fin_two_of]
  ext i j; fin_cases i <;> fin_cases j <;> simp

/-- The identity matrix is `V(1, 0, 0)`, the matrix of the class `(1, 0, 0)`. -/
theorem symV_one : symV 1 0 0 = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [symV]

/-- The matrix `V(0, 0, 1)` of the class of a point is isotropic for the determinant. -/
theorem det_symV_point : (symV 0 0 1).det = 0 := by
  simp [symV, det_fin_two_of]

/-- The `ℓ¹`-norm `|x₀| + |x₁|` on `ℝ²`. -/
def l1 (x : Fin 2 → ℝ) : ℝ := |x 0| + |x 1|

lemma l1_nonneg (x : Fin 2 → ℝ) : 0 ≤ l1 x := by unfold l1; positivity

lemma l1_add_le (x y : Fin 2 → ℝ) : l1 (x + y) ≤ l1 x + l1 y := by
  unfold l1
  simp only [Pi.add_apply]
  linarith [abs_add_le (x 0) (y 0), abs_add_le (x 1) (y 1)]

lemma l1_smul (c : ℝ) (x : Fin 2 → ℝ) : l1 (c • x) = |c| * l1 x := by
  unfold l1; simp only [Pi.smul_apply, smul_eq_mul, abs_mul]; ring

/-- The vector `b(S) = A C⁻¹ S C⁻ᵀ e₁`. -/
def bvec (A C S : Matrix (Fin 2) (Fin 2) ℝ) : Fin 2 → ℝ :=
  A *ᵥ ((C⁻¹ * S * C⁻¹ᵀ) *ᵥ Pi.single 0 1)

lemma bvec_add (A C S T : Matrix (Fin 2) (Fin 2) ℝ) :
    bvec A C (S + T) = bvec A C S + bvec A C T := by
  simp only [bvec, Matrix.mul_add, Matrix.add_mul, Matrix.add_mulVec, Matrix.mulVec_add]

lemma bvec_smul (A C S : Matrix (Fin 2) (Fin 2) ℝ) (c : ℝ) :
    bvec A C (c • S) = c • bvec A C S := by
  simp only [bvec, Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_mulVec, Matrix.mulVec_smul]

/-- **The reflection.** For `C = !![α, β; γ, δ]` of determinant one put `u = C⁻ᵀ e₁ = (δ, -β)`.
The reflection `S` exchanging `u` and `C e₂ = J u` is symmetric, and `b(S) = A e₂`. -/
lemma bvec_reflection (A C : Matrix (Fin 2) (Fin 2) ℝ) (hC : C.det = 1) :
    let p := C 1 1
    let q := -C 0 1
    let N := p ^ 2 + q ^ 2
    bvec A C !![-2 * p * q / N, (p ^ 2 - q ^ 2) / N; (p ^ 2 - q ^ 2) / N, 2 * p * q / N] =
      A *ᵥ Pi.single 1 1 := by
  intro p q N
  have hdet : C 0 0 * C 1 1 - C 0 1 * C 1 0 = 1 := by rw [← det_fin_two]; exact hC
  have hN : N ≠ 0 := by
    intro h0
    have hp : C 1 1 = 0 := by nlinarith [sq_nonneg (C 1 1), sq_nonneg (C 0 1)]
    have hq : C 0 1 = 0 := by nlinarith [sq_nonneg (C 1 1), sq_nonneg (C 0 1)]
    rw [hp, hq] at hdet; simp at hdet
  have hinv : C⁻¹ = !![C 1 1, -C 0 1; -C 1 0, C 0 0] := by
    rw [Matrix.inv_def, Matrix.adjugate_fin_two, hC]; simp
  simp only [bvec, hinv, transpose_two, Matrix.mul_fin_two]
  congr 1
  have hN' : C 1 1 ^ 2 + C 0 1 ^ 2 ≠ 0 := by simpa [N, p, q] using hN
  ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Pi.single_apply, p, q, N]
  · field_simp; ring
  · field_simp; linear_combination (C 1 1 ^ 2 + C 0 1 ^ 2) * hdet

/-- **The bound.** If `det C = 1` and `‖A C⁻¹ V_j C⁻ᵀ e₁‖₁ ≤ h_j` for `j = -1, 0, 1`, then
`‖A e₂‖₁ ≤ 3 (h₋₁ + h₀ + h₁)`. -/
theorem l1_mulVec_e₂_le (A C : Matrix (Fin 2) (Fin 2) ℝ) (hC : C.det = 1) {hm h0 hp : ℝ}
    (hm' : l1 (bvec A C (basisV (-1))) ≤ hm) (h0' : l1 (bvec A C (basisV 0)) ≤ h0)
    (hp' : l1 (bvec A C (basisV 1)) ≤ hp) :
    l1 (A *ᵥ Pi.single 1 1) ≤ 3 * (hm + h0 + hp) := by
  have href := bvec_reflection A C hC
  simp only at href
  rw [← href, sym_eq_basisV, bvec_add, bvec_add, bvec_smul, bvec_smul, bvec_smul]
  set p := C 1 1
  set q := -C 0 1
  have hdet : C 0 0 * C 1 1 - C 0 1 * C 1 0 = 1 := by rw [← det_fin_two]; exact hC
  have hNpos : 0 < p ^ 2 + q ^ 2 := by
    rcases (sq_nonneg p).lt_or_eq with h | h
    · nlinarith [sq_nonneg q]
    · have hp0 : p = 0 := by nlinarith
      have : q ≠ 0 := by
        intro hq
        have : C 0 1 = 0 := by simp only [q] at hq; linarith
        rw [show C 1 1 = 0 from hp0, this] at hdet; simp at hdet
      positivity
  set N := p ^ 2 + q ^ 2
  have hpq : |p * q| ≤ N / 2 := by
    rw [abs_le]; constructor <;> nlinarith [sq_nonneg (p + q), sq_nonneg (p - q)]
  have hpq2 : |p ^ 2 - q ^ 2| ≤ N := by
    rw [abs_le]; constructor <;> nlinarith [sq_nonneg p, sq_nonneg q]
  have c0 : |2 * (-2 * p * q / N) - 2 * p * q / N| ≤ 3 := by
    rw [show 2 * (-2 * p * q / N) - 2 * p * q / N = -6 * (p * q) / N by ring, abs_div,
      abs_of_pos hNpos, div_le_iff₀ hNpos, abs_mul]
    rw [abs_mul] at hpq
    norm_num; linarith
  have cm : |(2 * p * q / N - -2 * p * q / N - (p ^ 2 - q ^ 2) / N) / 2| ≤ 3 / 2 := by
    rw [show (2 * p * q / N - -2 * p * q / N - (p ^ 2 - q ^ 2) / N) / 2 =
      (4 * (p * q) - (p ^ 2 - q ^ 2)) / (2 * N) by field_simp; ring, abs_div,
      abs_of_pos (by positivity : 0 < 2 * N), div_le_iff₀ (by positivity)]
    have := abs_sub (4 * (p * q)) (p ^ 2 - q ^ 2)
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)] at this
    linarith
  have cp : |(2 * p * q / N - -2 * p * q / N + (p ^ 2 - q ^ 2) / N) / 2| ≤ 3 / 2 := by
    rw [show (2 * p * q / N - -2 * p * q / N + (p ^ 2 - q ^ 2) / N) / 2 =
      (4 * (p * q) + (p ^ 2 - q ^ 2)) / (2 * N) by field_simp; ring, abs_div,
      abs_of_pos (by positivity : 0 < 2 * N), div_le_iff₀ (by positivity)]
    have := abs_add_le (4 * (p * q)) (p ^ 2 - q ^ 2)
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)] at this
    linarith
  have hm0 : 0 ≤ hm := (l1_nonneg _).trans hm'
  have hp0 : 0 ≤ hp := (l1_nonneg _).trans hp'
  have h00 : 0 ≤ h0 := (l1_nonneg _).trans h0'
  refine (l1_add_le _ _).trans ?_
  refine (add_le_add (l1_add_le _ _) le_rfl).trans ?_
  rw [l1_smul, l1_smul, l1_smul]
  have e0 := mul_le_mul c0 h0' (l1_nonneg _) (by norm_num)
  have em := mul_le_mul cm hm' (l1_nonneg _) (by norm_num)
  have ep := mul_le_mul cp hp' (l1_nonneg _) (by norm_num)
  nlinarith

/-- An integral matrix of determinant one which fixes `e₂` is a power of
`DoublePlaneDeck.cuspU = !![1, 0; 1, 1]`. -/
theorem eq_cuspU_zpow_of_mulVec_e₂ (M : SL(2, ℤ))
    (h : (M : Matrix (Fin 2) (Fin 2) ℤ) *ᵥ Pi.single 1 1 = Pi.single 1 1) :
    ∃ k : ℤ, M = DoublePlaneDeck.cuspU ^ k := by
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  simp [Matrix.mulVec, dotProduct, Pi.single_apply] at h0 h1
  have hdet := M.2
  rw [det_fin_two, h0, h1] at hdet
  refine ⟨(M : Matrix (Fin 2) (Fin 2) ℤ) 1 0, ?_⟩
  ext i j
  rw [DoublePlaneDeck.coe_cuspU_zpow]
  fin_cases i <;> fin_cases j <;> simp [h0, h1]; linarith

end Matrix.SymmetricAction
