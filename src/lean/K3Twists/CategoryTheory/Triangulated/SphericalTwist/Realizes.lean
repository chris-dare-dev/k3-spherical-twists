/-
Copyright (c) 2026 Chris Dare. All rights reserved.
Released under the MIT license.
-/
import K3Twists.CategoryTheory.Triangulated.SphericalTwist.Functor
import K3Twists.CategoryTheory.Triangulated.SphericalTwistData.Units
import K3Twists.CategoryTheory.Triangulated.StabilityCondition.Mass.TwistLadder
import K3Twists.CategoryTheory.Triangulated.StabilityCondition.Mass.TwistLimit
import K3Twists.CategoryTheory.Triangulated.TwistTower

/-!
# The structures with a twist, realized by a twist functor

Five structures of this library carry the twist `T_S` of a spherical object through the objects,
triangles and counts they use, not as a functor: `Pretriangulated.SphericalTwistData` (the powers
`T_S^m D` with the triangles of `D → T_S^m D`), `Pretriangulated.TwistUnits` (the units
`T_S^m D → T_S^{m+1} D`), `Pretriangulated.TwistTower` (the orbit `F_m = T_S^m F`),
`TwistConeHypotheses` (the powers `T_A^m E`, `m ∈ ℤ`) and `TwistLadderHypotheses` (a map
`E → T_A^m E`). For a twist functor `X` (`SphericalTwist.TwistFunctor`) each has a predicate
saying that its objects and maps are those of `X`, up to isomorphism: `X.RealizesCountData Z`,
`X.RealizesUnits U`, `X.RealizesTower T`, `X.RealizesCone H` and `X.RealizesLadder L`. A theorem
proved over one of the five structures applies to the twist functor `X` through an instance of
the structure that `X` realizes.

The fields that the five structures add to the twist (the counts of their cells, the ghost
property of the unit, the shapes of the cones) stay their own: they are not consequences of the
fields of `TwistFunctor`, which has no tensor product `Hom^•(S, E) ⊗ S`.

## Main definitions

* `TwistFunctor.powUnitApp X m E`: the natural map `E → T_S^m E`, the composite of `m` units.
* `TwistFunctor.RealizesCountData`, `RealizesUnits`, `RealizesTower`, `RealizesCone`,
  `RealizesLadder`.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated

namespace CategoryTheory.Triangulated.SphericalTwist.TwistFunctor

variable {k : Type*} [Field k] {C : Type*} [Category C] [Preadditive C] [Linear k C]
  [HasZeroObject C] [HasShift C ℤ] [∀ m : ℤ, (shiftFunctor C m).Additive] [Pretriangulated C]
  [HomFiniteBounded k C] {n : ℤ} {S : C} (X : TwistFunctor k C n S)

/-- The natural map `E → T_S^m E`: the composite of the units `T_S^i E → T_S^{i+1} E`. -/
def powUnitApp : (m : ℕ) → (E : C) → (E ⟶ (X.pow m).obj E)
  | 0, E => 𝟙 E
  | m + 1, E => powUnitApp m E ≫ X.π.app ((X.pow m).obj E)

@[simp] theorem powUnitApp_zero (E : C) : X.powUnitApp 0 E = 𝟙 E := rfl

theorem powUnitApp_succ (m : ℕ) (E : C) :
    X.powUnitApp (m + 1) E = X.powUnitApp m E ≫ X.π.app ((X.pow m).obj E) := rfl

section Counts

variable [∀ (A B : C) (j : ℤ), FiniteDimensional k (ShiftedHom A B j)]

/-- **`Z` is realized by `X`**: its spherical object is `S`, and its powers `TⁿD` with the maps
`D → TⁿD` are `T_S^m D` with the composite units, up to isomorphism. -/
def RealizesCountData (Z : Pretriangulated.SphericalTwistData k C) : Prop :=
  Nonempty (Z.S ≅ S) ∧ ∃ e : ∀ m D, Z.twistPow m D ≅ (X.pow m).obj D,
    ∀ m D, Z.Admissible D → Z.twistMap m D ≫ (e m D).hom = X.powUnitApp m D

/-- **The units of `U` are those of `X`**: under isomorphisms `TⁿD ≅ T_S^m D` realizing `Z`, the
unit `TⁿD → T^{n+1}D` of `U` is the unit of `T_S` at `T_S^m D`. -/
def RealizesUnits {Z : Pretriangulated.SphericalTwistData k C} (U : Pretriangulated.TwistUnits Z) :
    Prop :=
  Nonempty (Z.S ≅ S) ∧ ∃ e : ∀ m D, Z.twistPow m D ≅ (X.pow m).obj D,
    (∀ m D, Z.Admissible D → Z.twistMap m D ≫ (e m D).hom = X.powUnitApp m D) ∧
      ∀ m D, Z.Admissible D →
        U.unit m D ≫ (e (m + 1) D).hom = (e m D).hom ≫ X.π.app ((X.pow m).obj D)

omit [∀ (A B : C) (j : ℤ), FiniteDimensional k (ShiftedHom A B j)] in
theorem RealizesUnits.realizesCountData {Z : Pretriangulated.SphericalTwistData k C}
    {U : Pretriangulated.TwistUnits Z} (h : X.RealizesUnits U) : X.RealizesCountData Z :=
  ⟨h.1, h.2.choose, h.2.choose_spec.1⟩

/-- **The tower `T` is an orbit of `X`**: its spherical object is `S`, `F_m ≅ T_S^m F_0` and
`T_S^m F_{-m} ≅ F_0` for `m ≥ 0`, with `η_m` the unit of `T_S` at `F_m`. -/
def RealizesTower (T : Pretriangulated.TwistTower k C) : Prop :=
  Nonempty (T.S ≅ S) ∧ (∀ m : ℕ, Nonempty ((X.pow m).obj (T.F (-(m : ℤ))) ≅ T.F 0)) ∧
    ∃ e : ∀ m : ℤ, T.F (m + 1) ≅ X.T.obj (T.F m), ∀ m, T.η m ≫ (e m).hom = X.π.app (T.F m)

end Counts

section Cone

variable [IsTriangulated C]

/-- **The powers of `H` are those of `X`**: its centre is `S`, `T_A^m E ≅ T_S^m E` and
`T_S^m (T_A^{-m} E) ≅ E` for `m ≥ 0`. -/
def RealizesCone (H : TwistConeHypotheses (C := C)) : Prop :=
  Nonempty (H.centre ≅ S) ∧ (∀ (m : ℕ) (E : C), Nonempty (H.twist m E ≅ (X.pow m).obj E)) ∧
    ∀ (m : ℕ) (E : C), Nonempty ((X.pow m).obj (H.twist (-(m : ℤ)) E) ≅ E)

end Cone

/-- **The map of a ladder is a power of the unit of `X`**: `f : E ⟶ F` is `E → T_S^m E` up to an
isomorphism `F ≅ T_S^m E`, for some `m`. -/
def RealizesLadder {Λ : Type*} [AddCommGroup Λ] {v : K₀ C →+ Λ}
    {σ : PreStabilityCondition.WithClassMap C v} {E F : C} {f : E ⟶ F}
    (_L : σ.TwistLadderHypotheses f) : Prop :=
  ∃ (m : ℕ) (e : F ≅ (X.pow m).obj E), f ≫ e.hom = X.powUnitApp m E

end CategoryTheory.Triangulated.SphericalTwist.TwistFunctor
