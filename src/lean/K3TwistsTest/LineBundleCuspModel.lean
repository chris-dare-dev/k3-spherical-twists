/-
Copyright (c) 2026 Chris Dare. All rights reserved.
Released under the MIT license.
-/
import K3Twists.CategoryTheory.MassProfile.LineBundleCusp

/-!
# The inputs of the cusp point along line bundles are consistent

A model of `LineBundleCuspHypotheses` on the objects `Lᵏ` (`Sum.inl k`) and `𝒪_D ⊗ Lᵏ`
(`Sum.inr k`), `k ∈ ℤ`, with `L` acting by translation, the masses `m(Lᵏ) = k² + 1` and
`m(𝒪_D ⊗ Lᵏ) = 2|k| + 1`, the rank `1` on line bundles and `0` on the torsion objects. Every field
holds, and the theorems give `m(Lᵏ⁺ⁿ)/m(Lⁿ) → 1` and `m(𝒪_D ⊗ Lⁿ)/m(Lⁿ) → 0` as `n → ±∞`.

The model says nothing about K3 surfaces; it only shows that the list of inputs can be met.

Built by `lake test`.
-/

namespace K3TwistsTest.LineBundleCuspModel

open Filter Topology
open scoped NNReal

/-- The objects: `Sum.inl k = Lᵏ`, `Sum.inr k = 𝒪_D ⊗ Lᵏ`. -/
abbrev Obj := ℤ ⊕ ℤ

/-- The mass, as a real number. -/
noncomputable def massR : Obj → ℝ
  | .inl k => (k : ℝ) ^ 2 + 1
  | .inr k => 2 * |(k : ℝ)| + 1

lemma massR_nonneg (E : Obj) : 0 ≤ massR E := by
  cases E <;> simp only [massR] <;> positivity

lemma coe_toNNReal_massR (E : Obj) : ((massR E).toNNReal : ℝ) = massR E :=
  Real.coe_toNNReal _ (massR_nonneg E)

/-- The tensor action by `Lⁿ`. -/
def tensor (n : ℤ) : Obj → Obj
  | .inl k => .inl (k + n)
  | .inr k => .inr (k + n)

/-- The model. -/
noncomputable def model : LineBundleCuspHypotheses Obj where
  mass E := (massR E).toNNReal
  tensor := tensor
  unit := .inl 0
  rank
    | .inl _ => 1
    | .inr _ => 0
  rank_unit := rfl
  IsTorsion E := ∃ k, E = .inr k
  abs_mass_tensor_torsion_sub_le := by
    rintro _ ⟨k, rfl⟩
    refine ⟨2, fun n ↦ ?_⟩
    simp only [tensor, coe_toNNReal_massR]
    simp only [massR]
    push_cast
    have := abs_abs_sub_abs_le_abs_sub ((k : ℝ) + n) k
    rw [add_sub_cancel_left] at this
    rw [show 2 * |(k : ℝ) + n| + 1 - (2 * |(k : ℝ)| + 1) =
      2 * (|(k : ℝ) + n| - |(k : ℝ)|) by ring, abs_mul, abs_two]
    linarith
  abs_mass_tensor_sub_rank_le := by
    rintro (k | k)
    · refine ⟨-k, .inr 0, ⟨0, rfl⟩, fun n ↦ ?_⟩
      simp only [tensor, coe_toNNReal_massR, NNReal.coe_one, one_mul,
        show n - -k = 0 + (k + n) by ring, zero_add, sub_self, abs_zero]
      exact massR_nonneg _
    · refine ⟨0, .inr k, ⟨k, rfl⟩, fun n ↦ ?_⟩
      simp only [tensor, coe_toNNReal_massR, NNReal.coe_zero, zero_mul, sub_zero]
      rw [abs_of_nonneg (massR_nonneg _)]
  abs_mass_pow_succ_sub_le := by
    refine ⟨.inr 0, ⟨0, rfl⟩, fun j ↦ ?_⟩
    simp only [tensor, coe_toNNReal_massR]
    simp only [massR, zero_add]
    push_cast
    rw [show (j : ℝ) ^ 2 + 1 - (((j : ℝ) - 1) ^ 2 + 1) = 2 * j - 1 by ring]
    rw [abs_le]
    constructor <;> linarith [abs_nonneg (j : ℝ), le_abs_self (j : ℝ), neg_abs_le (j : ℝ)]
  mass_pow_ge := by
    refine ⟨1, one_pos, 0, fun n ↦ ?_⟩
    simp only [tensor, coe_toNNReal_massR]
    simp only [massR, zero_add]
    linarith

/-- `m(Lᵏ⁺ⁿ)/m(Lⁿ) → 1`. -/
example (k : ℤ) :
    Tendsto (fun n : ℤ ↦ (model.mass (model.tensor n (.inl k)) : ℝ) / model.mass (model.pow n))
      cofinite (𝓝 1) :=
  model.tendsto_mass_tensor_div (.inl k)

/-- `m(𝒪_D ⊗ Lⁿ)/m(Lⁿ) → 0`. -/
example (k : ℤ) :
    Tendsto (fun n : ℤ ↦ (model.mass (model.tensor n (.inr k)) : ℝ) / model.mass (model.pow n))
      cofinite (𝓝 0) :=
  model.tendsto_mass_tensor_div (.inr k)

/-- The normalized profiles converge to the rank functional. -/
example : Tendsto (fun n : ℤ ↦ Profile.normalize
    (Profile.ofFun fun E ↦ model.mass (model.tensor n E)) model.unit) cofinite (𝓝 model.rank) :=
  model.tendsto_normalize

end K3TwistsTest.LineBundleCuspModel
