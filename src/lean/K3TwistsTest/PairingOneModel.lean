/-
Copyright (c) 2026 Chris Dare. All rights reserved.
Released under the MIT license.
-/
import K3Twists.RepresentationTheory.Quiver.Kronecker.PairingOne

/-!
# Pairing one on explicit representations

* The node: the sum `S ⊕ T` of the two simples, on `ℚ` at both vertices with zero arrows, is
  semirigid, `e = 2 · 1 · 1`.
* `S ⊕ T ⊕ P² ⊕ Q` in normal form also has `e = 2`, and `S² ⊕ T ⊕ P` has `e = 4`.
* A module of length two, `ℚ → ℚ` with `A` the identity and `B = 0`, is rigid.
-/

open Module Quiver.Kronecker

/-- The sum of the two simples: both arrows zero. -/
def nodeRep : DoubledRep ℚ Unit ℚ ℚ where
  A _ := 0
  B _ := 0

lemma nodeRep_isPreprojective : nodeRep.IsPreprojective := by
  constructor <;> simp [nodeRep]

/-- The node is semirigid. -/
example : DoubledRep.selfExtDim nodeRep = 2 := by
  have hA : LinearMap.range (nodeRep.A default) = ⊥ := LinearMap.range_eq_bot.2 rfl
  have hB : LinearMap.range (nodeRep.B default) = ⊥ := LinearMap.range_eq_bot.2 rfl
  rw [DoubledRep.selfExtDim_eq_of_unique nodeRep_isPreprojective, hA, hB, finrank_bot,
    Module.finrank_self]

/-- The module of length two with `A = id` and `B = 0`. -/
def lengthTwoRep : DoubledRep ℚ Unit ℚ ℚ where
  A _ := LinearMap.id
  B _ := 0

lemma lengthTwoRep_isPreprojective : lengthTwoRep.IsPreprojective := by
  constructor <;> simp [lengthTwoRep]

/-- It is rigid. -/
example : DoubledRep.selfExtDim lengthTwoRep = 0 := by
  have hA : LinearMap.range (lengthTwoRep.A default) = ⊤ :=
    LinearMap.range_eq_top.2 fun y ↦ ⟨y, rfl⟩
  have hB : LinearMap.range (lengthTwoRep.B default) = ⊥ := LinearMap.range_eq_bot.2 rfl
  rw [DoubledRep.selfExtDim_eq_zero_iff_of_unique lengthTwoRep_isPreprojective, hA, hB,
    finrank_bot, finrank_top, Module.finrank_self]
  simp

/-- `S ⊕ T ⊕ P² ⊕ Q` is semirigid. -/
example : DoubledRep.selfExtDim
    (DoubledRep.pairingOne ℚ Unit (Fin 1 → ℚ) (Fin 1 → ℚ) (Fin 2 → ℚ) (Fin 1 → ℚ)) = 2 := by
  rw [DoubledRep.selfExtDim_pairingOne Fintype.card_unit]
  simp

/-- `S² ⊕ T ⊕ P` has `e = 4`. -/
example : DoubledRep.selfExtDim
    (DoubledRep.pairingOne ℚ Unit (Fin 2 → ℚ) (Fin 1 → ℚ) (Fin 1 → ℚ) (Fin 0 → ℚ)) = 4 := by
  rw [DoubledRep.selfExtDim_pairingOne Fintype.card_unit]
  simp
