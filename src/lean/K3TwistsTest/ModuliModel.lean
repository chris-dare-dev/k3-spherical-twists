/-
Copyright (c) 2026 Chris Dare. All rights reserved.
Released under the MIT license.
-/
import K3Twists.CategoryTheory.Triangulated.DiscreteValuation.ElementaryModification
import K3Twists.CategoryTheory.Triangulated.StabilityCondition.StableNorm.Calibrated
import K3Twists.AlgebraicGeometry.Moduli.Semistable.FiniteHeart
import K3Twists.AlgebraicGeometry.Moduli.Semistable.Interface
import K3Twists.AlgebraicGeometry.Moduli.Semistable.Valuative

/-!
# Consistency models for the structures of the moduli files

* `DVRFamilyHypotheses`: on every pretriangulated category, with `i_*` the zero functor and
  `ϖ = 0` (`zeroDVR`). There is no instance from the derived category of a family over a discrete
  valuation ring, which Lean does not have.
* `CalibratedRealization`: the realization by the classes, `ofCharge`, exists for every stability
  condition; its stable norm is `|Z|`.
* `SemistableModuliInterface`: the trivial interface, in which the existence theorem holds.
* `SemistableModuliInterface.TestStacks`: the trivial test stacks over it, one ring and one
  morphism of each kind (`SemistableModuliInterface.TestStacks.trivial`).
* `KingModuliInterface`: on every category with finite biproducts and a dimension vector, the
  points of the quotient are the isomorphism classes of polystable objects themselves
  (`kingModel`), and the comparison of nested semistable loci has a unique morphism between any
  two spaces (`kingComparisonModel`).

Built by `lake test`.
-/

noncomputable section

namespace CategoryTheory.Triangulated.ModuliModel

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open scoped ZeroObject

universe v u

variable {D : Type u} [Category.{v} D] [HasZeroObject D] [HasShift D ℤ] [Preadditive D]
  [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D]

/-- The zero model of `DVRFamilyHypotheses`: `i_*` is the zero functor, `ϖ = 0`, and every object
is a family. -/
def zeroDVR : DVRFamilyHypotheses D D where
  iStar := (Functor.const D).obj 0
  ϖ := 0
  PR := ⊤
  Pκ := ⊤
  ϖ_app_iStar _ := rfl
  hom_iStar_shift_eq_zero _ _ _ _ n _ _ :=
    ((shiftFunctor D n).map_isZero (isZero_zero D)).eq_of_tgt _ _

variable {C : Type u} [Category.{v} C] [HasZeroObject C] [HasShift C ℤ] [Preadditive C]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] {Λ : Type} [AddCommGroup Λ]
  {cl : K₀ C →+ Λ}

example (σ : PreStabilityCondition.WithClassMap C cl) (w : Λ) :
    (PreStabilityCondition.WithClassMap.CalibratedRealization.ofCharge σ).stableNorm w =
      ‖σ.Z w‖ :=
  PreStabilityCondition.WithClassMap.CalibratedRealization.stableNorm_ofCharge σ w

example : (SemistableModuliInterface.trivial ℕ ℤ).ExistenceStatement :=
  SemistableModuliInterface.existenceStatement_trivial ℕ ℤ

example : (SemistableModuliInterface.trivial ℕ ℤ).ExistenceStatement :=
  SemistableModuliInterface.TestStacks.existenceStatement_trivial ℕ ℤ

/-- The model of `KingModuliInterface`: every predicate is true, and the points of the quotient
and the closed points of the stack are the isomorphism classes of the polystable objects. -/
def kingModel {M : Type} [Category.{0} M] [Preadditive M] [HasFiniteBiproducts M] (ι : Type)
    [Fintype ι] (dim : M → ι → ℕ) : KingModuliInterface.{0} M ι dim where
  Stack := (ι → ℕ) × (ι → ℤ)
  Space := (ι → ℕ) × (ι → ℤ)
  stack d θ := (d, θ)
  space d θ := (d, θ)
  IsGoodModuliSpace _ _ := True
  IsProjective _ := True
  Point p := IsoClasses (kingPolystable dim (fun i => (p.2 i : ℝ)) p.1)
  ClosedPoint p := IsoClasses (kingPolystable dim (fun i => (p.2 i : ℝ)) p.1)
  isGoodModuliSpace _ _ _ := trivial
  isProjective _ _ := trivial
  pointEquiv _ _ _ := Equiv.refl _
  closedPointEquiv _ _ _ := Equiv.refl _

/-- The model of `KingModuliInterface.Comparison` over `kingModel`: a unique morphism between any
two spaces, every predicate true. -/
def kingComparisonModel {M : Type} [Category.{0} M] [Preadditive M] [HasFiniteBiproducts M]
    (ι : Type) [Fintype ι] (dim : M → ι → ℕ) : (kingModel ι dim).Comparison where
  Hom _ _ := PUnit
  IsProjectiveHom _ := True
  IsOpenImmersion _ _ := True
  isOpenImmersion _ _ _ _ _ _ := trivial
  hom _ _ _ _ _ _ := PUnit.unit
  isProjectiveHom _ _ _ _ _ _ := trivial

end CategoryTheory.Triangulated.ModuliModel
