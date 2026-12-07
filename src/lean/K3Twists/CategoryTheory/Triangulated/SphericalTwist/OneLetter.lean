/-
Copyright (c) 2026 Chris Dare. All rights reserved.
Released under the MIT license.
-/
import K3Twists.CategoryTheory.Triangulated.SphericalTwist.Functor

/-!
# One twist of a pair of spherical objects with `χ(S, Q) = -1`

Let `S` and `Q` be `2`-spherical objects with Euler pairing `χ(S, Q) = -1`, as for the two simple
objects of the `2`-Calabi–Yau category of the quiver `A₂`, where `Hom^•(S, Q)` is one-dimensional
in degree one. Put `P = T_S Q`. Then on classes

* `[P] = [Q] + [S]` (`TwistFunctor.class_twist_of_chi_eq_neg_one`), so the charge of `P` is
  `Z(Q) + Z(S)`;
* `[T_S P] = [Q]` (`TwistFunctor.class_twist_twist_of_chi_eq_neg_one`), so `T_S P` has the charge
  of `Q`; with `Z(S) = -r` and `Z(Q) = i + r/2` the charges are `Z(P) = i - r/2` and
  `Z(T_S P) = i + r/2` (`TwistFunctor.charge_twist_twist_of_chi_eq_neg_one`);
* `T_S⁻¹ P ≅ Q` (`TwistFunctor.inverseObjTwistIso`), for every object `Q`.

What these leave of the example in the `A₂` category is the categorical part: that `P` is the
nonsplit extension of `S` by `Q` and is stable at the charge above, and that `T_S P` has the two
stable factors `P` and `S⟦-1⟧`. Both need the heart of the `A₂` category, which neither library
constructs.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated

universe w v u

namespace CategoryTheory.Triangulated.SphericalTwist.TwistFunctor

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [HasZeroObject C] [HasShift C ℤ] [∀ m : ℤ, (shiftFunctor C m).Additive] [Pretriangulated C]
  [HomFiniteBounded k C]
variable {n : ℤ} {S : C} (X : TwistFunctor k C n S)

/-- **The inverse twist undoes the twist**: `T_S⁻¹ (T_S Q) ≅ Q`. -/
def inverseObjTwistIso (Q : C) : X.equiv.e.inverse.obj (X.T.obj Q) ≅ Q :=
  X.equiv.e.inverse.mapIso (X.equivIso.app Q).symm ≪≫ X.equiv.e.unitIso.symm.app Q

variable [∀ m : ℤ, (shiftFunctor C m).Linear k]

/-- If `χ(S, Q) = -1`, then `[T_S Q] = [Q] + [S]`. -/
theorem class_twist_of_chi_eq_neg_one {Q : C} (hQ : chiK₀ k C (K₀.of C S) (K₀.of C Q) = -1) :
    K₀.of C (X.T.obj Q) = K₀.of C Q + K₀.of C S := by
  rw [X.class_twist, ← chiK₀_of, hQ, neg_one_smul, sub_neg_eq_add]

/-- If `S` is `2`-spherical and `χ(S, Q) = -1`, then `[T_S (T_S Q)] = [Q]`. -/
theorem class_twist_twist_of_chi_eq_neg_one (hS : IsSphericalObject k 2 S) {Q : C}
    (hQ : chiK₀ k C (K₀.of C S) (K₀.of C Q) = -1) :
    K₀.of C (X.T.obj (X.T.obj Q)) = K₀.of C Q := by
  rw [X.class_twist, X.class_twist_of_chi_eq_neg_one hQ, ← chiK₀_of, map_add, hQ,
    chiK₀_of_self_eq_two hS]
  abel

/-- **The charges of the example.** If `S` is `2`-spherical, `χ(S, Q) = -1`, `Z(S) = -r` and
`Z(Q) = i + r/2`, then `Z(T_S Q) = i - r/2` and `Z(T_S (T_S Q)) = i + r/2`, for any charge `Z`
on `K₀`. -/
theorem charge_twist_twist_of_chi_eq_neg_one (hS : IsSphericalObject k 2 S) {Q : C}
    (hQ : chiK₀ k C (K₀.of C S) (K₀.of C Q) = -1) (Z : K₀ C →+ ℂ) {r : ℝ}
    (hZS : Z (K₀.of C S) = -r) (hZQ : Z (K₀.of C Q) = Complex.I + r / 2) :
    Z (K₀.of C (X.T.obj Q)) = Complex.I - r / 2 ∧
      Z (K₀.of C (X.T.obj (X.T.obj Q))) = Complex.I + r / 2 := by
  refine ⟨?_, by rw [X.class_twist_twist_of_chi_eq_neg_one hS hQ, hZQ]⟩
  rw [X.class_twist_of_chi_eq_neg_one hQ, map_add, hZS, hZQ]
  ring

end CategoryTheory.Triangulated.SphericalTwist.TwistFunctor
