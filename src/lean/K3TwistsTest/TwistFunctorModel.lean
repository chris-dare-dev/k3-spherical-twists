/-
Copyright (c) 2026 Chris Dare. All rights reserved.
Released under the MIT license.
-/
import K3Twists.CategoryTheory.Triangulated.SphericalTwist.Realizes

/-!
# A model of `TwistFunctor`

The fields of `SphericalTwist.TwistFunctor` are consistent: at `S = 0` the identity functor, with
the zero copower and the triangles `0 → E → E → 0⟦1⟧`, is a twist functor in every `k`-linear
triangulated category with bounded finite-dimensional graded `Hom` spaces, for every `n`. The model
says nothing about sphericity, which `0` lacks; the theorems that need it take it as a hypothesis.
-/

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open CategoryTheory.Triangulated CategoryTheory.Triangulated.SphericalTwist
open CategoryTheory.Triangulated.WeakStabilityCondition.StabilityCondition.GroupAction
open scoped ZeroObject

namespace K3TwistsTest.TwistFunctorModel

variable (k : Type*) [Field k] (C : Type*) [Category C] [Preadditive C] [Linear k C]
  [HasZeroObject C] [HasShift C ℤ] [∀ m : ℤ, (shiftFunctor C m).Additive] [Pretriangulated C]
  [IsTriangulated C] [HomFiniteBounded k C]

/-- The twist functor of the zero object: the identity. -/
noncomputable def zeroTwist (n : ℤ) : TwistFunctor k C n (0 : C) where
  T := 𝟭 C
  additive := inferInstance
  commShift := inferInstance
  isTriangulated := inferInstance
  copower := (Functor.const C).obj 0
  ev := { app := fun _ => 0 }
  π := 𝟙 (𝟭 C)
  δ := { app := fun _ => 0 }
  distinguished F := contractible_distinguished₁ F
  copower_class F := by
    change K₀.of C (0 : C) = _
    rw [K₀.of_zero, smul_zero]
  equiv := TriEquiv.id
  equivIso := Iso.refl _
  twistSelf := (isZero_zero C).iso ((shiftFunctor C (1 - n)).map_isZero (isZero_zero C))

example (n : ℤ) (E : C) : ((zeroTwist k C n).pow 3).obj E = E := rfl

end K3TwistsTest.TwistFunctorModel
