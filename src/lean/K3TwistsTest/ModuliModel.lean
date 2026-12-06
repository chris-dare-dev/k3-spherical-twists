/-
Copyright (c) 2026 Chris Dare. All rights reserved.
Released under the MIT license.
-/
import K3Twists.CategoryTheory.Triangulated.DiscreteValuation.ElementaryModification
import K3Twists.CategoryTheory.Triangulated.StabilityCondition.StableNorm.Calibrated
import K3Twists.AlgebraicGeometry.Moduli.Semistable.Interface

/-!
# Consistency models for the structures of the moduli files

* `DVRFamilyHypotheses`: on every pretriangulated category, with `i_*` the zero functor and
  `ϖ = 0` (`zeroDVR`). There is no instance from the derived category of a family over a discrete
  valuation ring, which Lean does not have.
* `CalibratedRealization`: the realization by the classes, `ofCharge`, exists for every stability
  condition; its stable norm is `|Z|`.
* `SemistableModuliInterface`: the trivial interface, in which the existence theorem holds.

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

end CategoryTheory.Triangulated.ModuliModel
