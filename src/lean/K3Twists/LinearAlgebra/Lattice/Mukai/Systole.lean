/-
Copyright (c) 2026 Chris Dare. All rights reserved.
Released under the MIT license.
-/
import Mathlib.Analysis.Normed.Operator.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.Topology.EMetricSpace.Lipschitz

/-!
# The root systole of a central charge

For a set `Δ` of nonzero vectors of a real normed space `V` (the roots of the real Mukai lattice)
and a real-linear central charge `Z : V → ℂ`, the **systole** is
`s(Z) = inf_{d ∈ Δ} |Z(d)|/‖d‖` (`Mukai.systole`).

* `Mukai.inv_le_systole`: a support bound `‖d‖ ≤ D |Z(d)|` on `Δ` gives `s(Z) ≥ 1/D > 0`; on a
  K3 surface such a bound holds at every positive period killing no root
  (`Mukai.exists_supportProperty_realCharge`).
* `Mukai.abs_systole_sub_le`, `Mukai.lipschitzWith_systole`: `|s(Z) - s(Z')| ≤ ‖Z - Z'‖`, so the
  systole is `1`-Lipschitz in the charge, hence continuous on the space of stability conditions
  through the normalized charge.

That the superlevel sets `{s ≥ c}` are compact in the space of stability conditions modulo `ℂ` is
the content which needs the compactification of a K3 surface by its periods; it is not proved
here.
-/

open Set

namespace Mukai

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The root systole `inf_{d ∈ Δ} |Z(d)|/‖d‖` of a charge `Z`. -/
noncomputable def systole (Δ : Set V) (Z : V →L[ℝ] ℂ) : ℝ :=
  ⨅ d : Δ, ‖Z d‖ / ‖(d : V)‖

variable {Δ : Set V}

theorem systole_nonneg (Z : V →L[ℝ] ℂ) : 0 ≤ systole Δ Z :=
  Real.iInf_nonneg fun _ => by positivity

theorem systole_le (Z : V →L[ℝ] ℂ) {d : V} (hd : d ∈ Δ) : systole Δ Z ≤ ‖Z d‖ / ‖d‖ :=
  ciInf_le ⟨0, by rintro _ ⟨d, rfl⟩; positivity⟩ (⟨d, hd⟩ : Δ)

/-- **Positivity.** A support bound `‖d‖ ≤ D |Z(d)|` on the nonempty set `Δ` of nonzero vectors
gives `s(Z) ≥ 1/D`. -/
theorem inv_le_systole (hΔ : Δ.Nonempty) (h0 : (0 : V) ∉ Δ) {Z : V →L[ℝ] ℂ} {D : ℝ}
    (hD : 0 < D) (hbound : ∀ d ∈ Δ, ‖d‖ ≤ D * ‖Z d‖) : D⁻¹ ≤ systole Δ Z := by
  have : Nonempty Δ := hΔ.to_subtype
  refine le_ciInf fun ⟨d, hd⟩ => ?_
  have hd0 : 0 < ‖d‖ := norm_pos_iff.2 fun h => h0 (h ▸ hd)
  rw [le_div_iff₀ hd0, inv_mul_le_iff₀ hD]
  exact hbound d hd

/-- **The systole is `1`-Lipschitz in the charge**: `|s(Z) - s(Z')| ≤ ‖Z - Z'‖`. -/
theorem abs_systole_sub_le (hΔ : Δ.Nonempty) (h0 : (0 : V) ∉ Δ) (Z Z' : V →L[ℝ] ℂ) :
    |systole Δ Z - systole Δ Z'| ≤ ‖Z - Z'‖ := by
  have : Nonempty Δ := hΔ.to_subtype
  have key : ∀ Z Z' : V →L[ℝ] ℂ, systole Δ Z ≤ systole Δ Z' + ‖Z - Z'‖ := fun Z Z' => by
    rw [← sub_le_iff_le_add]
    refine le_ciInf fun ⟨d, hd⟩ => ?_
    have hd0 : 0 < ‖d‖ := norm_pos_iff.2 fun h => h0 (h ▸ hd)
    have h1 := systole_le Z hd
    have h2 : ‖Z d‖ ≤ ‖Z' d‖ + ‖Z - Z'‖ * ‖d‖ := by
      have := (Z - Z').le_opNorm d
      rw [sub_apply] at this
      linarith [norm_sub_norm_le (Z d) (Z' d)]
    have h3 : ‖Z d‖ / ‖d‖ ≤ ‖Z' d‖ / ‖d‖ + ‖Z - Z'‖ := by
      rw [div_le_iff₀ hd0, add_mul, div_mul_cancel₀ _ hd0.ne']; exact h2
    linarith
  rw [abs_le]
  constructor
  · have := key Z' Z; rw [← norm_neg (Z - Z'), neg_sub]; linarith
  · linarith [key Z Z']

/-- The systole is `1`-Lipschitz, in particular continuous, in the charge. -/
theorem lipschitzWith_systole (hΔ : Δ.Nonempty) (h0 : (0 : V) ∉ Δ) :
    LipschitzWith 1 (systole Δ) :=
  LipschitzWith.of_dist_le_mul fun Z Z' => by
    rw [NNReal.coe_one, one_mul, Real.dist_eq, dist_eq_norm]
    exact abs_systole_sub_le hΔ h0 Z Z'

theorem continuous_systole (hΔ : Δ.Nonempty) (h0 : (0 : V) ∉ Δ) : Continuous (systole Δ) :=
  (lipschitzWith_systole hΔ h0).continuous

end Mukai
