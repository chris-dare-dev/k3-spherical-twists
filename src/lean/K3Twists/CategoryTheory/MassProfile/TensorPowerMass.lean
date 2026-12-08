/-
Copyright (c) 2026 Chris Dare. All rights reserved.
Released under the MIT license.
-/
import K3Twists.CategoryTheory.MassProfile.Basic

/-!
# The mass of the tensor powers of a very ample line bundle

Let `X` be a projective K3 surface, `L` a very ample line bundle with `e = c₁(L)²`, `σ` a
stability condition on `D^b(X)` in which every skyscraper sheaf has mass one, `m = m_σ`, and
`R(E) = Σ_j rk 𝓗^j(E)`. Then for every object `E` and every `k ≥ 0`

  `|m(E ⊗ L^{±k}) - ek²R(E)/2| ≤ 3m(E) + k(m(E) + m(E ⊗ L⁻¹) + eR(E)/2)`

(`TensorPowerMassHypotheses.abs_mass_tensor_sub_le`,
`TensorPowerMassHypotheses.abs_mass_tensor_neg_sub_le`).

The geometry enters through four inequalities, each the subadditivity of the mass in a triangle
(Ikeda's triangle inequality) combined with `m(E ⊗ 𝒪_x) = R(E)` for `x` off a proper closed
subset (the cohomology sheaves of `E` are locally free there):

* **Koszul** (`TensorPowerMassHypotheses.lower`): two general members of `|L^k|` meet
  transversally in `ek²` points off that subset, and the Koszul complex
  `0 → L^{-k} → 𝒪² → L^k → 𝒪_{D_k} → 0` tensored with `E` gives
  `ek²R(E) ≤ m(E ⊗ L^{-k}) + 2m(E) + m(E ⊗ L^k)`.
* **Along a curve** (`TensorPowerMassHypotheses.curve_step`): for general `C, C' ∈ |L|` with
  `D = C ∩ C'`, the sequence `0 → 𝒪_C ⊗ L^{j-1} → 𝒪_C ⊗ L^j → 𝒪_D → 0` gives
  `|m(E ⊗ 𝒪_C ⊗ L^j) - m(E ⊗ 𝒪_C ⊗ L^{j-1})| ≤ eR(E)`.
* **Restriction to the curve** (`TensorPowerMassHypotheses.tensor_step`,
  `TensorPowerMassHypotheses.curve_zero_le`): the sequence `0 → L^{j-1} → L^j → 𝒪_C ⊗ L^j → 0`
  gives `|m(E ⊗ L^j) - m(E ⊗ L^{j-1})| ≤ m(E ⊗ 𝒪_C ⊗ L^j)`, and at `j = 0`
  `m(E ⊗ 𝒪_C) ≤ m(E) + m(E ⊗ L⁻¹)`.

From these the file proves the telescoped upper bound
`m(E ⊗ L^{±k}) ≤ m(E) + k m(E ⊗ 𝒪_C) + k(k+1)eR(E)/2`
(`TensorPowerMassHypotheses.mass_tensor_le`, `TensorPowerMassHypotheses.mass_tensor_neg_le`) and
then the estimate.

## Real objects

Mathlib has neither `D^b(X)` nor the derived tensor product on it, nor Bertini's theorem, so the
four inequalities are fields. `K3TwistsTest/TensorPowerMassModel.lean` is a consistency model.

## Main definitions

* `TensorPowerMassHypotheses Obj`: the mass, the tensor action of `L`, the objects
  `E ⊗ 𝒪_C ⊗ L^j`, the rank functional, `e`, and the four inequalities.
-/

open scoped NNReal

/-- **Tensor powers of a very ample line bundle.** The mass `m`, the objects `E ⊗ L^j`
(`tensor j E`) and `E ⊗ 𝒪_C ⊗ L^j` (`curve j E`) for a general curve `C ∈ |L|`, the rank
functional `R`, the degree `e = c₁(L)²`, and the inequalities that subadditivity of the mass in
triangles gives from the Koszul complex and the restriction sequences to `C`. -/
structure TensorPowerMassHypotheses (Obj : Type*) where
  /-- The mass profile `m_σ` of a stability condition in which skyscraper sheaves have mass one. -/
  mass : Profile Obj
  /-- `E ↦ E ⊗ L^j`. -/
  tensor : ℤ → Obj → Obj
  tensor_zero : ∀ E, tensor 0 E = E
  /-- `E ↦ E ⊗ 𝒪_C ⊗ L^j` for a general curve `C` in `|L|`. -/
  curve : ℤ → Obj → Obj
  /-- The rank functional `R(E) = Σ_j rk 𝓗^j(E)`. -/
  rank : Profile Obj
  /-- The degree `e = c₁(L)²`. -/
  e : ℝ
  e_nonneg : 0 ≤ e
  /-- **The Koszul bound** `ek²R(E) ≤ m(E ⊗ L^{-k}) + 2m(E) + m(E ⊗ L^k)`: the Koszul complex of
  two general sections of `L^k`, meeting transversally in `ek²` points (Bertini), tensored with
  `E`, Ikeda's triangle inequality and `m(E ⊗ 𝒪_x) = R(E)` off a proper closed subset. -/
  lower : ∀ E (k : ℕ), e * (k : ℝ) ^ 2 * rank E ≤
    mass (tensor (-k) E) + 2 * mass E + mass (tensor k E)
  /-- **Along the curve**: `|m(E ⊗ 𝒪_C ⊗ L^j) - m(E ⊗ 𝒪_C ⊗ L^{j-1})| ≤ eR(E)`, from
  `0 → 𝒪_C ⊗ L^{j-1} → 𝒪_C ⊗ L^j → 𝒪_D → 0` with `D = C ∩ C'` of `e` points. -/
  curve_step : ∀ E (j : ℤ), |(mass (curve j E) : ℝ) - mass (curve (j - 1) E)| ≤ e * rank E
  /-- **Restriction to the curve**: `|m(E ⊗ L^j) - m(E ⊗ L^{j-1})| ≤ m(E ⊗ 𝒪_C ⊗ L^j)`, from
  `0 → L^{j-1} → L^j → 𝒪_C ⊗ L^j → 0`. -/
  tensor_step : ∀ E (j : ℤ), |(mass (tensor j E) : ℝ) - mass (tensor (j - 1) E)| ≤
    mass (curve j E)
  /-- `m(E ⊗ 𝒪_C) ≤ m(E) + m(E ⊗ L⁻¹)`, from the same sequence at `j = 0`. -/
  curve_zero_le : ∀ E, (mass (curve 0 E) : ℝ) ≤ mass E + mass (tensor (-1) E)

namespace TensorPowerMassHypotheses

variable {Obj : Type*} (H : TensorPowerMassHypotheses Obj) (E : Obj)

/-- `m(E ⊗ 𝒪_C ⊗ L^j) ≤ m(E ⊗ 𝒪_C) + |j| eR(E)`. -/
theorem mass_curve_le (j : ℤ) :
    (H.mass (H.curve j E) : ℝ) ≤ H.mass (H.curve 0 E) + |(j : ℝ)| * (H.e * H.rank E) := by
  induction j using Int.induction_on with
  | zero => simp
  | succ i ih =>
    have h := (abs_le.1 (H.curve_step E (i + 1))).2
    rw [add_sub_cancel_right] at h
    have hi : |(((i : ℤ) + 1 : ℤ) : ℝ)| = |((i : ℤ) : ℝ)| + 1 := by
      push_cast
      rw [abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)]
    rw [hi]; linarith
  | pred i ih =>
    have h := (abs_le.1 (H.curve_step E (-i))).1
    have hi : |((-(i : ℤ) - 1 : ℤ) : ℝ)| = |((-(i : ℤ) : ℤ) : ℝ)| + 1 := by
      push_cast
      rw [abs_of_nonpos (by linarith [(Nat.cast_nonneg i : (0 : ℝ) ≤ i)]),
        abs_of_nonpos (by linarith [(Nat.cast_nonneg i : (0 : ℝ) ≤ i)])]
      ring
    rw [hi]; linarith

/-- **The telescoped upper bound**, positive powers:
`m(E ⊗ L^k) ≤ m(E) + k m(E ⊗ 𝒪_C) + k(k+1)eR(E)/2`. -/
theorem mass_tensor_le (k : ℕ) :
    (H.mass (H.tensor k E) : ℝ) ≤
      H.mass E + k * H.mass (H.curve 0 E) + k * (k + 1) / 2 * (H.e * H.rank E) := by
  induction k with
  | zero => simp [H.tensor_zero]
  | succ k ih =>
    have h := (abs_le.1 (H.tensor_step E (k + 1))).2
    rw [add_sub_cancel_right] at h
    have hc := H.mass_curve_le E (k + 1)
    have hk : |(((k : ℤ) + 1 : ℤ) : ℝ)| = k + 1 := by
      push_cast; exact abs_of_nonneg (by positivity)
    rw [hk] at hc
    push_cast at h hc ⊢
    nlinarith

/-- **The telescoped upper bound**, negative powers:
`m(E ⊗ L^{-k}) ≤ m(E) + k m(E ⊗ 𝒪_C) + k(k+1)eR(E)/2`. -/
theorem mass_tensor_neg_le (k : ℕ) :
    (H.mass (H.tensor (-k) E) : ℝ) ≤
      H.mass E + k * H.mass (H.curve 0 E) + k * (k + 1) / 2 * (H.e * H.rank E) := by
  have heR : 0 ≤ H.e * H.rank E := mul_nonneg H.e_nonneg (H.rank E).2
  induction k with
  | zero => simp [H.tensor_zero]
  | succ k ih =>
    have h := (abs_le.1 (H.tensor_step E (-k))).1
    have e1 : -(k : ℤ) - 1 = -((k + 1 : ℕ) : ℤ) := by push_cast; ring
    rw [e1] at h
    have hc := H.mass_curve_le E (-k)
    have hk : |((-(k : ℤ) : ℤ) : ℝ)| = k := by
      push_cast; rw [abs_neg]; exact abs_of_nonneg (Nat.cast_nonneg _)
    rw [hk] at hc
    push_cast at h hc ih ⊢
    nlinarith

/-- **The tensor-power estimate**, positive powers:
`|m(E ⊗ L^k) - ek²R(E)/2| ≤ 3m(E) + k(m(E) + m(E ⊗ L⁻¹) + eR(E)/2)`. -/
theorem abs_mass_tensor_sub_le (k : ℕ) :
    |(H.mass (H.tensor k E) : ℝ) - H.e * k ^ 2 * H.rank E / 2| ≤
      3 * H.mass E + k * (H.mass E + H.mass (H.tensor (-1) E) + H.e * H.rank E / 2) := by
  have hl := H.lower E k
  have hp := H.mass_tensor_le E k
  have hn := H.mass_tensor_neg_le E k
  have hc := H.curve_zero_le E
  have hm : (0 : ℝ) ≤ H.mass E := (H.mass E).2
  have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hkc := mul_le_mul_of_nonneg_left hc hk
  rw [abs_le]; constructor <;> nlinarith

/-- **The tensor-power estimate**, negative powers:
`|m(E ⊗ L^{-k}) - ek²R(E)/2| ≤ 3m(E) + k(m(E) + m(E ⊗ L⁻¹) + eR(E)/2)`. -/
theorem abs_mass_tensor_neg_sub_le (k : ℕ) :
    |(H.mass (H.tensor (-k) E) : ℝ) - H.e * k ^ 2 * H.rank E / 2| ≤
      3 * H.mass E + k * (H.mass E + H.mass (H.tensor (-1) E) + H.e * H.rank E / 2) := by
  have hl := H.lower E k
  have hp := H.mass_tensor_le E k
  have hn := H.mass_tensor_neg_le E k
  have hc := H.curve_zero_le E
  have hm : (0 : ℝ) ≤ H.mass E := (H.mass E).2
  have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hkc := mul_le_mul_of_nonneg_left hc hk
  rw [abs_le]; constructor <;> nlinarith

end TensorPowerMassHypotheses
