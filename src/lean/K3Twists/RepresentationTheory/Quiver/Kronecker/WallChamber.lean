/-
Copyright (c) 2026 Chris Dare. All rights reserved.
Released under the MIT license.
-/
import K3Twists.RepresentationTheory.Quiver.Kronecker.HarderNarasimhan

/-!
# The heart model on the wall

Let `M` be a representation of the doubled `g`-Kronecker quiver and `Z(i, j) = i Z₀ + j Z₁` a
central charge on dimension vectors, with `Z₀`, `Z₁` in the upper half-plane or on the negative
real axis, given by `rk = Im Z` and `deg = -Re Z` (`DoubledRep.chargeFunction`). On the wall
`Z₁/Z₀ > 0`, that is `d₀ r₁ = d₁ r₀`, all charges lie on one ray, so every subquotient of `M` has
the phase of `M`:

* `DoubledRep.chargeFunction_isSemistable_of_wall`: **on the wall every interval of
  subrepresentations is semistable**, so every representation is semistable of one phase
  (`DoubledRep.chargeFunction_isSemistable_bot_top_of_wall`). Its HN filtration has one step, so
  its mass is `|Z(M)| = a(M)|Z₀| + b(M)|Z₁|`; the mass is not formalized here.

Off the wall the phase order of `DoubledRep.chargeFunction` is that of `DoubledRep.wallSlope` or of
its negative (`DoubledRep.chargeFunction_phase_le_phase_iff`,
`DoubledRep.chargeFunction_phase_le_phase_iff_neg`), which fixes the HN type on each side.

These are statements about the heart of the wall category, the nilpotent representations of the
doubled quiver with the preprojective relations. The statements about the derived category and
the twists `T_i` have no counterpart here: Mathlib has no triangulated category of
representations.

## Tags

Kronecker quiver, wall, central charge, semistable, Harder–Narasimhan
-/

namespace Quiver.Kronecker

open Module Order

namespace DoubledRep

variable {k ι V₀ V₁ : Type*} [Field k] [AddCommGroup V₀] [Module k V₀] [AddCommGroup V₁]
  [Module k V₁] [FiniteDimensional k V₀] [FiniteDimensional k V₁]
  {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- **On the wall every interval is semistable.** If `d₀ r₁ = d₁ r₀`, the charges of all
dimension vectors lie on one ray, and every interval `[x, y]` of subrepresentations of `M` is
semistable for `DoubledRep.chargeFunction`: the semistability inequality is an equality,
`(d₀ r₁ - d₁ r₀)(u₀ w₁ - u₁ w₀) = 0`. -/
theorem chargeFunction_isSemistable_of_wall (M : DoubledRep k ι V₀ V₁) {r₀ r₁ d₀ d₁ : K}
    (h₀ : 0 < r₀ ∨ (r₀ = 0 ∧ 0 < d₀)) (h₁ : 0 < r₁ ∨ (r₁ = 0 ∧ 0 < d₁))
    (hD : d₀ * r₁ = d₁ * r₀) {x y : M.subreps} (hxy : x < y) :
    (M.chargeFunction h₀ h₁).IsSemistable x y := by
  refine ⟨hxy, fun z _ _ => le_of_eq ?_⟩
  simp only [chargeFunction_rk, chargeFunction_deg]
  set u₀ : K := ((dimVec z).1 : K) - (dimVec x).1
  set u₁ : K := ((dimVec z).2 : K) - (dimVec x).2
  set w₀ : K := ((dimVec y).1 : K) - (dimVec x).1
  set w₁ : K := ((dimVec y).2 : K) - (dimVec x).2
  linear_combination (u₀ * w₁ - u₁ * w₀) * hD

/-- **On the wall every representation is semistable**: the whole interval `[⊥, ⊤]` of a nonzero
representation is semistable. -/
theorem chargeFunction_isSemistable_bot_top_of_wall (M : DoubledRep k ι V₀ V₁) {r₀ r₁ d₀ d₁ : K}
    (h₀ : 0 < r₀ ∨ (r₀ = 0 ∧ 0 < d₀)) (h₁ : 0 < r₁ ∨ (r₁ = 0 ∧ 0 < d₁))
    (hD : d₀ * r₁ = d₁ * r₀) (hM : (⊥ : M.subreps) < ⊤) :
    (M.chargeFunction h₀ h₁).IsSemistable ⊥ ⊤ :=
  M.chargeFunction_isSemistable_of_wall h₀ h₁ hD hM

end DoubledRep

end Quiver.Kronecker
