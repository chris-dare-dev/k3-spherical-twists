/-
Copyright (c) 2026 Chris Dare. All rights reserved.
Released under the MIT license.
-/
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Analysis.SpecialFunctions.Exp
import K3Twists.GroupTheory.GroupAction.MassComparison

/-!
# Heights and normalized masses

For the comparison inputs `I : MassComparisonHypotheses`, the *height* of an object `E` is
`H(E) = h(G, E)`, the total dimension of `Ext^*(G, E)` for the split generator `G`, and the
normalized mass at `σ` is `p_σ(E) = m_σ(E)/m_σ(G)`. This file compares them:

* `MassComparisonHypotheses.normMass_le`: `p_σ(E) ≤ κ H(E)` with `κ = 1/C₁` independent of `σ`
  (the input `dhkk_comparison`);
* `MassComparisonHypotheses.heightConst_mul_le_normMass`: `p_σ(E) ≥ a(σ) H(E)` with
  `a(σ) = (L_σ m_σ(G))⁻¹ > 0`, `L_σ` the constant of the lower comparison;
* `MassComparisonHypotheses.continuous_heightConst`: `a` is continuous on a topological space of
  stability conditions on which the masses and the distances `δ(g σ, σ)` vary continuously;
* `MassComparisonHypotheses.heightConst_eq_of_rescale`: `a` takes the same value at two points
  whose masses differ by a positive factor and whose distances to their images under the twists
  of the summands of `G` agree, as for the action of `ℂ` on stability conditions, so `a` descends
  to the quotient by that action.
-/

open Real

namespace MassComparisonHypotheses

variable {Obj Γ Stab κ : Type*} [Group Γ] [MulAction Γ Obj] [MulAction Γ Stab] [Fintype κ]
  (I : MassComparisonHypotheses Obj Γ Stab κ)

/-- The normalized mass `p_σ(E) = m_σ(E)/m_σ(G)`. -/
noncomputable def normMass (σ : Stab) (E : Obj) : ℝ := I.mass σ E / I.mass σ I.G

/-- The constant `a(σ) = (L_σ m_σ(G))⁻¹` of the lower comparison of heights. -/
noncomputable def heightConst (σ : Stab) : ℝ := (I.lowerConst σ * I.mass σ I.G)⁻¹

/-- **The upper comparison of heights**: `p_σ(E) ≤ H(E)/C₁`, with `C₁` independent of `σ`. -/
theorem normMass_le [Nonempty κ] (σ : Stab) (E : Obj) :
    I.normMass σ E ≤ I.hom I.G E / I.C₁ := by
  have hG := I.mass_G_pos σ
  rw [normMass, div_le_div_iff₀ hG I.C₁_pos, mul_comm]
  have := I.dhkk_comparison σ E
  linarith

lemma heightConst_pos [Nonempty κ] (σ : Stab) : 0 < I.heightConst σ :=
  inv_pos.2 (mul_pos (I.lowerConst_pos σ) (I.mass_G_pos σ))

/-- **The lower comparison of heights**: `a(σ) H(E) ≤ p_σ(E)`. -/
theorem heightConst_mul_le_normMass [Nonempty κ] (σ : Stab) (E : Obj) :
    I.heightConst σ * I.hom I.G E ≤ I.normMass σ E := by
  have hG := I.mass_G_pos σ
  have hL := I.lowerConst_pos σ
  rw [heightConst, normMass, inv_mul_eq_div, div_le_div_iff₀ (mul_pos hL hG) hG]
  have := I.hom_G_le_mul_mass σ E
  nlinarith

/-- **`a` is continuous** when the masses and the distances `δ(T_{S_k}⁻¹ σ, σ)` are. -/
theorem continuous_heightConst [Nonempty κ] [TopologicalSpace Stab]
    (hmass : ∀ U, Continuous fun σ => I.mass σ U)
    (hδ : ∀ k, Continuous fun σ => I.δ ((I.twist (I.S k))⁻¹ • σ) σ) :
    Continuous I.heightConst := by
  have hL : Continuous I.lowerConst := by
    refine continuous_finsetSum _ fun k _ => ?_
    exact ((continuous_const.add ((hδ k).rexp)).div (hmass _)) fun σ =>
      (I.mass_pos_of_spherical σ _ (I.spherical_S k)).ne'
  exact (hL.mul (hmass _)).inv₀ fun σ => (mul_pos (I.lowerConst_pos σ) (I.mass_G_pos σ)).ne'

/-- **`a` is unchanged by rescaling.** If the masses at `σ'` are those at `σ` times `c > 0`, and
the distances from `σ'` and `σ` to their images under the inverse twists of the summands of `G`
agree, then `a(σ') = a(σ)`. -/
theorem heightConst_eq_of_rescale {σ σ' : Stab} {c : ℝ} (hc : 0 < c)
    (hm : ∀ U, I.mass σ' U = c * I.mass σ U)
    (hδ : ∀ k, I.δ ((I.twist (I.S k))⁻¹ • σ') σ' = I.δ ((I.twist (I.S k))⁻¹ • σ) σ) :
    I.heightConst σ' = I.heightConst σ := by
  have hL : I.lowerConst σ' = c⁻¹ * I.lowerConst σ := by
    rw [lowerConst, lowerConst, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [hδ, hm]
    field_simp
  rw [heightConst, heightConst, hL, hm]
  congr 1
  field_simp

/-- The normalized mass is unchanged by rescaling. -/
lemma normMass_eq_of_rescale {σ σ' : Stab} {c : ℝ} (hc : 0 < c)
    (hm : ∀ U, I.mass σ' U = c * I.mass σ U) (E : Obj) : I.normMass σ' E = I.normMass σ E := by
  rw [normMass, normMass, hm, hm, mul_div_mul_left _ _ hc.ne']

end MassComparisonHypotheses
