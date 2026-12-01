/-
Copyright (c) 2026 Chris Dare. All rights reserved.
Released under the MIT license.
-/
import K3Twists.LinearAlgebra.Matrix.SpecialLinearGroup.EntropyGap
import K3Twists.LinearAlgebra.Matrix.SpecialLinearGroup.DeckRepresentation

/-!
# A consistency model of the entropy gap

On the free group on three letters with the deck representation `DoublePlaneDeck.deckRep`, the
growth rate `λ(g) = ρ(N(g))` satisfies the fields of `EntropyGapHypotheses` with `Γ₀` the whole
group and `m = 1`. In the model the gap reads: every word with a hyperbolic deck matrix has
`ρ(N(g)) ≥ 2 + √3`, and `L²T_𝒪` (deck matrix `!![1, -3; 2, -5]`, trace `-4`) attains it on the
double plane; here `T₀T₁` has trace `-7`.

Built by `lake test`.
-/

open Matrix DoublePlaneDeck
open scoped MatrixGroups Matrix.Norms.Operator

namespace K3TwistsTest.EntropyGapModel

/-- The deck representation with its own Gelfand radius as the growth rate. -/
noncomputable def deckModel : EntropyGapHypotheses (FreeGroup (Fin 3)) where
  N := deckRep
  lam g := gelfandRadius (realSL (deckRep g))
  lam_nonneg _ := gelfandRadius_nonneg _
  lam_pow g n := by rw [map_pow, realSL_pow, gelfandRadius_pow]
  Γ₀ := ⊤
  deck_bound _ _ := le_rfl
  power_mem g := ⟨1, le_rfl, g, Subgroup.mem_top _, 1, map_one _, by simp, by simp⟩

/-- In the model every word with a hyperbolic deck matrix has rate at least `2 + √3`. -/
theorem deckModel_gap (g : FreeGroup (Fin 3))
    (h2 : 2 < |((deckRep g : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ).trace|) :
    2 + √3 ≤ gelfandRadius (realSL (deckRep g)) :=
  deckModel.two_add_sqrt_three_le_of_mem g (deckRep_mem g) h2

end K3TwistsTest.EntropyGapModel
