/-
Copyright (c) 2026 Chris Dare. All rights reserved.
Released under the MIT license.
-/
import K3Twists.Analysis.Matrix.SLTwoRate
import K3Twists.LinearAlgebra.Matrix.SpecialLinearGroup.TraceGap

/-!
# An entropy gap from a deck representation

Let `N : G →* SL(2, ℤ)` be a representation of a group of autoequivalences and `λ : G → ℝ` a
growth rate, multiplicative on powers. Suppose the **deck bound** `ρ(N(γ)) ≤ λ(γ)` holds on a
subgroup `Γ₀`, where `ρ` is the Gelfand radius, and that every `g` has a power `g^m = γ z`,
`m ≥ 1`, with `γ ∈ Γ₀`, `N(z) = 1` and `λ(γ z) = λ(γ)`. Then the deck bound holds for every `g`
(`EntropyGapHypotheses.gelfandRadius_le`):

  `ρ(N(g)) ≤ λ(g)`.

If moreover the image lies in the matrices with `b ≡ 0 (mod 3)`, a hyperbolic `N(g)` has
`|tr N(g)| ≥ 4` (`DoublePlaneDeck.four_le_abs_trace`), so **`λ(g) ≥ 2 + √3`**
(`EntropyGapHypotheses.two_add_sqrt_three_le`): every autoequivalence with hyperbolic deck matrix
has categorical entropy at least `log(2 + √3)`.

## Status of the fields

On a double plane of Picard rank one, `G` is the group of autoequivalences modulo shifts, `N` the
deck representation, `Γ₀ = ⟨T₀, T₁, T₂⟩`, and the power is `m = 3` with `z` a power of `ι[1]`,
which is central of order two and acts trivially on growth. The deck bound on `Γ₀` comes from the
action of the covering involution on `Ext` (an unreviewed part of the notes, re-derived by two AI
readers), and the cube of every element lying in `Γ₀` up to `ι[1]` from the notes (AI-reviewed,
from published inputs). Neither has a published proof, so both are fields. The library has no
derived category of a double plane; `K3TwistsTest/EntropyGapModel.lean` is the consistency model,
on the free group with the deck representation of `LinearAlgebra/Matrix/SpecialLinearGroup/
DeckRepresentation.lean`.
-/

open Matrix
open scoped MatrixGroups Matrix.Norms.Operator

namespace Matrix

/-- The real matrix of an element of `SL(2, ℤ)`. -/
noncomputable def realSL (A : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℝ :=
  (Int.castRingHom ℝ).mapMatrix (A : Matrix (Fin 2) (Fin 2) ℤ)

lemma realSL_mul (A B : SL(2, ℤ)) : realSL (A * B) = realSL A * realSL B := by
  simp only [realSL, SpecialLinearGroup.coe_mul, map_mul]

lemma realSL_one : realSL 1 = 1 := by
  simp only [realSL, SpecialLinearGroup.coe_one, map_one]

lemma realSL_pow (A : SL(2, ℤ)) (n : ℕ) : realSL (A ^ n) = realSL A ^ n := by
  induction n with
  | zero => simp [realSL_one]
  | succ n ih => rw [pow_succ, realSL_mul, ih, pow_succ]

lemma det_realSL (A : SL(2, ℤ)) : (realSL A).det = 1 := by
  rw [realSL, ← RingHom.map_det, SpecialLinearGroup.det_coe, map_one]

lemma trace_realSL (A : SL(2, ℤ)) :
    (realSL A).trace = ((A : Matrix (Fin 2) (Fin 2) ℤ).trace : ℝ) := by
  simp [realSL, Matrix.trace, Fin.sum_univ_two, RingHom.mapMatrix_apply]

/-- A hyperbolic matrix of `SL(2, ℤ)` has Gelfand radius `sl2Rate |tr|`. -/
theorem gelfandRadius_realSL (A : SL(2, ℤ)) (h2 : 2 < |(A : Matrix (Fin 2) (Fin 2) ℤ).trace|) :
    gelfandRadius (realSL A) = sl2Rate |((A : Matrix (Fin 2) (Fin 2) ℤ).trace : ℝ)| := by
  have h2' : (2 : ℝ) < |((A : Matrix (Fin 2) (Fin 2) ℤ).trace : ℝ)| := by
    rw [← Int.cast_abs]; exact_mod_cast h2
  rcases le_or_gt 0 ((A : Matrix (Fin 2) (Fin 2) ℤ).trace : ℝ) with h | h
  · rw [abs_of_nonneg h] at h2' ⊢
    rw [← trace_realSL] at h2' ⊢
    exact gelfandRadius_eq_sl2Rate _ (det_realSL A) h2'
  · rw [abs_of_neg h] at h2' ⊢
    rw [← gelfandRadius_neg, ← trace_realSL, ← Matrix.trace_neg]
    rw [← trace_realSL, ← Matrix.trace_neg] at h2'
    refine gelfandRadius_eq_sl2Rate _ ?_ h2'
    rw [Matrix.det_neg, det_realSL]
    simp

end Matrix

/-- **The entropy-gap hypotheses**: a deck representation `N`, a growth rate `λ`, multiplicative
on powers, the deck bound on a subgroup `Γ₀`, and a power of every element in `Γ₀` up to an
element with trivial deck matrix and no effect on growth. -/
structure EntropyGapHypotheses (G : Type*) [Group G] where
  /-- The deck representation. -/
  N : G →* SL(2, ℤ)
  /-- The growth rate `λ(g)`. -/
  lam : G → ℝ
  /-- Growth rates are nonnegative. -/
  lam_nonneg : ∀ g, 0 ≤ lam g
  /-- `λ(g^n) = λ(g)^n`. -/
  lam_pow : ∀ (g : G) (n : ℕ), lam (g ^ n) = lam g ^ n
  /-- The subgroup on which the deck bound is known, `⟨T₀, T₁, T₂⟩` on a double plane. -/
  Γ₀ : Subgroup G
  /-- **The deck bound** `ρ(N(γ)) ≤ λ(γ)` on `Γ₀`. From the action of the covering involution on
  `Ext`: no published proof and no human review. -/
  deck_bound : ∀ γ ∈ Γ₀, gelfandRadius (Matrix.realSL (N γ)) ≤ lam γ
  /-- **A power in `Γ₀`**: `g^m = γ z` with `m ≥ 1`, `γ ∈ Γ₀`, `N(z) = 1` and `λ(γ z) = λ(γ)` (on a
  double plane `m = 3` and `z` a power of the central `ι[1]`). From the notes: no published
  proof and no human review. -/
  power_mem : ∀ g : G, ∃ m : ℕ, 1 ≤ m ∧ ∃ γ ∈ Γ₀, ∃ z : G,
    N z = 1 ∧ g ^ m = γ * z ∧ lam (γ * z) = lam γ

namespace EntropyGapHypotheses

variable {G : Type*} [Group G] (E : EntropyGapHypotheses G)

/-- **The deck bound for every element**: `ρ(N(g)) ≤ λ(g)`. -/
theorem gelfandRadius_le (g : G) : gelfandRadius (Matrix.realSL (E.N g)) ≤ E.lam g := by
  obtain ⟨m, hm, γ, hγ, z, hz, hg, hlam⟩ := E.power_mem g
  have hN : E.N g ^ m = E.N γ := by
    rw [← map_pow, hg, map_mul, hz, mul_one]
  have h1 : gelfandRadius (Matrix.realSL (E.N g)) ^ m ≤ E.lam g ^ m := by
    rw [← gelfandRadius_pow_of_ne_zero _ (by omega), ← Matrix.realSL_pow, hN, ← E.lam_pow, hg,
      hlam]
    exact E.deck_bound γ hγ
  exact (pow_le_pow_iff_left₀ (gelfandRadius_nonneg _) (E.lam_nonneg g) (by omega)).1 h1

/-- **The entropy gap.** If `N(g)` is hyperbolic and its upper right entry is divisible by `3`
(as for every deck matrix of a double plane, `DoublePlaneDeck.deckRep_mem`), then
`λ(g) ≥ 2 + √3`. -/
theorem two_add_sqrt_three_le (g : G) (h3 : (3 : ℤ) ∣ E.N g 0 1)
    (h2 : 2 < |((E.N g : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ).trace|) :
    2 + √3 ≤ E.lam g := by
  have := E.gelfandRadius_le g
  rw [Matrix.gelfandRadius_realSL _ h2] at this
  exact (DoublePlaneDeck.sl2Rate_abs_trace_ge _ h3 h2).trans this

/-- The entropy gap when the image lies in `Γ¹(3)`, the matrices with `a ≡ d ≡ 1` and
`b ≡ 0 (mod 3)`. -/
theorem two_add_sqrt_three_le_of_mem (g : G) (hmem : E.N g ∈ DoublePlaneDeck.upperGammaOne 3)
    (h2 : 2 < |((E.N g : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ).trace|) :
    2 + √3 ≤ E.lam g := by
  refine E.two_add_sqrt_three_le g ?_ h2
  have := (DoublePlaneDeck.mem_upperGammaOne.1 hmem).2.2
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).1 this

end EntropyGapHypotheses
