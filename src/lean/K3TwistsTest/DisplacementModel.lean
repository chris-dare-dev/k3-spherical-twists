/-
Copyright (c) 2026 Chris Dare. All rights reserved.
Released under the MIT license.
-/
import K3Twists.CategoryTheory.MassProfile.Displacement

/-!
# A consistency model of `DisplacementHypotheses`

The integers act on themselves by translation, as objects and as stability conditions, with the
mass `m_σ(E) = 2^|E - σ|` on all objects. The stretch factor of a translation by `g` is `2^|g|`
(`DisplacementModel.stretch_eq`), so its growth rate is `|g| log 2`, which the model takes as the
entropy. The displacement of every stability condition by `g` is then `|g| log 2`, the entropy:
the bound `DisplacementHypotheses.hcat_le_halfHilbertEDist` is an equality here
(`DisplacementModel.halfHilbertEDist_eq`).

The model says nothing about a K3 surface; it shows that the fields can hold together.

Built by `lake test`.
-/

open Real Filter Topology
open scoped NNReal ENNReal

namespace DisplacementModel

/-- The mass `m_σ(E) = 2^|E - σ|`. -/
noncomputable def mass (σ : ℤ) : Profile ℤ := Profile.ofFun fun E ↦ (2 : ℝ≥0) ^ (E - σ).natAbs

@[simp]
lemma mass_apply (σ E : ℤ) : mass σ E = (2 : ℝ≥0) ^ (E - σ).natAbs := rfl

lemma smul_eq (g : Multiplicative ℤ) (E : ℤ) : g • E = g.toAdd + E := rfl

/-- The stretch factor of the translation by `g` is `2^|g|`. -/
lemma stretch_eq (σ : ℤ) (g : Multiplicative ℤ) :
    Profile.stretch Set.univ (mass σ) g = (2 : ℝ≥0∞) ^ g.toAdd.natAbs := by
  refine le_antisymm (Profile.stretch_le_iff.2 fun E _ ↦ ?_) ?_
  · rw [ENNReal.div_le_iff (by simp) (by simp)]
    simp only [mass_apply, smul_eq, ENNReal.coe_pow, ENNReal.coe_ofNat, ← pow_add]
    refine pow_le_pow_right₀ (by norm_num) ?_
    have := Int.natAbs_add_le g.toAdd (E - σ)
    rw [show g.toAdd + E - σ = g.toAdd + (E - σ) by ring]
    exact this
  · refine le_trans ?_ (Profile.le_stretch (μ := mass σ) (g := g) (Set.mem_univ σ))
    simp [smul_eq]

/-- The model. -/
noncomputable def hyp : DisplacementHypotheses ℤ ℤ (Multiplicative ℤ) where
  S := Set.univ
  S_smul _ _ _ := Set.mem_univ _
  S_nonempty := Set.univ_nonempty
  mass := mass
  mass_pos σ E _ := by simp
  mass_smul g σ := by
    refine Profile.ext fun E ↦ ?_
    change (2 : ℝ≥0) ^ (E - (g.toAdd + σ)).natAbs = (2 : ℝ≥0) ^ ((g⁻¹).toAdd + E - σ).natAbs
    rw [toAdd_inv, show E - (g.toAdd + σ) = -g.toAdd + E - σ by ring]
  stretch_ne_top σ g := by rw [stretch_eq]; simp
  hcat g := g.toAdd.natAbs * log 2
  tendsto_log_stretch σ g := by
    refine tendsto_const_nhds.congr' (eventually_atTop.2 ⟨1, fun k hk ↦ ?_⟩)
    have hk' : (k : ℝ) ≠ 0 := by positivity
    dsimp only
    rw [stretch_eq, toAdd_pow, nsmul_eq_mul, Int.natAbs_mul, Int.natAbs_natCast, ENNReal.toReal_pow,
      ENNReal.toReal_ofNat, log_pow]
    push_cast
    field_simp

/-- The displacement of every stability condition by `g` is `|g| log 2`, the entropy. -/
theorem halfHilbertEDist_eq (σ : ℤ) (g : Multiplicative ℤ) :
    Profile.halfHilbertEDist hyp.S (hyp.mass σ) (hyp.mass (g • σ)) =
      ENNReal.ofReal (hyp.hcat g) := by
  rw [hyp.halfHilbertEDist_eq]
  change ENNReal.ofReal (1 / 2 * log ((Profile.stretch Set.univ (mass σ) g).toReal *
    (Profile.stretch Set.univ (mass σ) g⁻¹).toReal)) = _
  rw [stretch_eq, stretch_eq, toAdd_inv, Int.natAbs_neg, ← ENNReal.toReal_mul, ← pow_add,
    ENNReal.toReal_pow, ENNReal.toReal_ofNat, log_pow]
  congr 1
  change _ = (g.toAdd.natAbs : ℝ) * log 2
  push_cast
  ring

example (σ : ℤ) (g : Multiplicative ℤ) :
    ENNReal.ofReal (hyp.hcat g) ≤ Profile.halfHilbertEDist hyp.S (hyp.mass σ) (hyp.mass (g • σ)) :=
  hyp.hcat_le_halfHilbertEDist σ (by simp [hyp])

end DisplacementModel
