/-
Copyright (c) 2026 Chris Dare. All rights reserved.
Released under the MIT license.
-/
import K3Twists.CategoryTheory.Triangulated.StabilityCondition.Mass.TwistLadder

/-!
# The exact mass increment of an inner twist power

Let `A₁, A₂` be the spherical simples of an `A₂` wall, `z = (T₁T₂T₁)²` the full twist and `B` a
spherical object adjacent to `A₂`. The comparison `z^k B → z^k T₂^m B` has as cone a single
ladder of `m` cells, the shifts `A₂[-2k - j]`, `j < m`, each of mass `m(A₂)`. When the top cell
lies in phases below the lowest phase of `z^k B`, zero loss
(`CategoryTheory.Triangulated.PreStabilityCondition.WithClassMap.TwistLadderHypotheses.zero_loss`)
gives the exact formula

  `m(z^k T₂^m B) = m(z^k B) + m · m(A₂)`

(`TwistLadderHypotheses.mass_eq_add_of_single_ladder`); at a period where `m(A₂) = t²` the
increment is `m t²`. Nothing beyond zero loss is proved: the ladder shape of the cone and the
lower phase bound of `z^k B` are the inputs, the hypotheses of the theorem. They come from an
unpublished argument, which has no published proof and no human review. Mathlib has no twist
functors, so there is no instance from real objects (see
`StabilityCondition/Mass/TwistLadder.lean`).
-/

universe v u u'

namespace CategoryTheory.Triangulated.PreStabilityCondition.WithClassMap.TwistLadderHypotheses

open CategoryTheory CategoryTheory.Limits

variable {C : Type u} [Category.{v} C] [HasZeroObject C] [HasShift C ℤ]
  [Preadditive C] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] [IsTriangulated C]
  {Λ : Type u'} [AddCommGroup Λ] {v : K₀ C →+ Λ} {σ : WithClassMap C v} {E F : C} {f : E ⟶ F}

/-- **The exact increment of an inner twist power.** For a twist ladder with a single ladder of
`m` cells of mass `a` whose top phase is at most a lower phase bound `s` of `E`, the mass grows
by exactly `m a`. For `E = z^k B`, `F = z^k T₂^m B` and `a = m(A₂) = t²` this is the increment
`m t²`. -/
theorem mass_eq_add_of_single_ladder (T : σ.TwistLadderHypotheses f) (hN : T.N = 1) {m : ℕ}
    (hk : T.k = m) {s : ℝ} (hE : σ.slicing.geProp C s E) (hψ : ∀ c, T.ψ c ≤ s) :
    σ.mass F = σ.mass E + m * T.a := by
  rw [T.zero_loss hE hψ, hN, hk, Nat.cast_one, one_mul]

end CategoryTheory.Triangulated.PreStabilityCondition.WithClassMap.TwistLadderHypotheses
