/-
Copyright (c) 2026 Chris Dare. All rights reserved.
Released under the MIT license.
-/
import K3Twists.CategoryTheory.Triangulated.StabilityCondition.WallAlgorithm
import K3TwistsTest.WallStepModel

/-!
# A consistency model of the Picard-rank-one wall inputs

`AlgebraicGeometry.K3.PicardRankOne.RankOneWall` asks that the classes of stable spheres at a wall
be roots, that non-isomorphic stable spheres of one phase pair nonnegatively, and that the charge
not send the Mukai lattice into a real line. On the wall step that crosses no wall
(`CategoryTheory.Triangulated.WallStepModel.stayWall`), relative to a pre-stability condition on
which no nonzero semistable object is rigid and whose charge is not collinear (the charge
`(r, c, s) ↦ r + ci` is one, `chargeRC_not_collinear`), there are no stable spheres: the fields
hold, each phase has at most two sphere types by `RankOneWall.card_le_two`, and
the wall is anisotropic by `RankOneWall.anisotropic`, and so is the transport step of the trivial
grouping and this wall (`CarrierStep.ofGrouping`), whose Gram matrices are those of the wall. Like
the other wall models it is relative to these variables; an instance from real objects needs the
bounded derived category of a K3 surface of Picard rank one.

Built by `lake test`.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace CategoryTheory.Triangulated.WallStepModel

open AlgebraicGeometry.K3.PicardRankOne MukaiVector

universe w u

variable {C : Type u} [Category.{w} C] [HasZeroObject C] [HasShift C ℤ] [Preadditive C]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] {v : K₀ C →+ MukaiVector ℤ}

/-- With no rigid nonzero semistable object, the wall step with no wall has no sphere types. -/
theorem isEmpty_sphereType_stayWall {d : ℤ} (σ : PreStabilityCondition.WithClassMap C v)
    (b : MukaiBudget C) (P : C) (φ₀ : ℝ) (hP : σ.slicing.P φ₀ P) (hP0 : ¬IsZero P)
    (hiso : mukaiForm d (classOf C v P) (classOf C v P) = 0)
    (hrig : ∀ φ M, σ.slicing.P φ M → ¬IsZero M → b.e M ≠ 0) (φ : ℝ) :
    IsEmpty ((stayWall (q := mukaiForm d) σ b P φ₀ hP hP0 hiso).SphereType φ) :=
  ⟨fun x ↦ Quotient.inductionOn x fun S ↦ hrig φ S.1 S.2.1.1 S.2.1.2 S.2.2⟩

/-- **A model of `RankOneWall`**: the wall step with no wall, when no nonzero semistable object is
rigid. -/
theorem rankOneWall_stayWall {d : ℤ} (σ : PreStabilityCondition.WithClassMap C v)
    (b : MukaiBudget C) (P : C) (φ₀ : ℝ) (hP : σ.slicing.P φ₀ P) (hP0 : ¬IsZero P)
    (hiso : mukaiForm d (classOf C v P) (classOf C v P) = 0)
    (hrig : ∀ φ M, σ.slicing.P φ M → ¬IsZero M → b.e M ≠ 0)
    (hZ : ∀ u : ℂ, ∃ x, ∀ r : ℝ, σ.Z x ≠ r * u) :
    RankOneWall (stayWall (q := mukaiForm d) σ b P φ₀ hP hP0 hiso) where
  isRoot φ S hS := absurd hS.2 (hrig φ S hS.1.1 hS.1.2)
  pairing_nonneg φ S _ hS := absurd hS.2 (hrig φ S hS.1.1 hS.1.2)
  charge_not_collinear := hZ

/-- The charge `(r, c, s) ↦ r + ci` on the Mukai lattice. -/
def chargeRC : MukaiVector ℤ →+ ℂ where
  toFun x := x.r + x.c * Complex.I
  map_zero' := by
    show ((0 : ℤ) : ℂ) + ((0 : ℤ) : ℂ) * Complex.I = 0
    simp
  map_add' x y := by
    show (((x.r + y.r : ℤ)) : ℂ) + ((x.c + y.c : ℤ) : ℂ) * Complex.I = _
    push_cast
    ring

/-- `chargeRC` does not send the Mukai lattice into a real line. -/
theorem chargeRC_not_collinear (u : ℂ) : ∃ x, ∀ r : ℝ, chargeRC x ≠ r * u := by
  by_cases hu : u.im = 0
  · refine ⟨⟨0, 1, 0⟩, fun r h => ?_⟩
    have := congrArg Complex.im h
    simp [chargeRC, hu] at this
  · refine ⟨⟨1, 0, 0⟩, fun r h => ?_⟩
    have him := congrArg Complex.im h
    have hre := congrArg Complex.re h
    simp [chargeRC] at him hre
    rcases him with h0 | h0
    · simp [h0] at hre
    · exact hu h0

/-- Its charge is plain. -/
example : chargeRC.IsPlain := isPlain_of_not_collinear _ chargeRC_not_collinear

/-- The model wall is anisotropic, by the rank-one argument. -/
example {d : ℤ} (hd : 0 < d) (σ : PreStabilityCondition.WithClassMap C v) (b : MukaiBudget C)
    (P : C) (φ₀ : ℝ) (hP : σ.slicing.P φ₀ P) (hP0 : ¬IsZero P)
    (hiso : mukaiForm d (classOf C v P) (classOf C v P) = 0)
    (hrig : ∀ φ M, σ.slicing.P φ M → ¬IsZero M → b.e M ≠ 0)
    (hZ : ∀ u : ℂ, ∃ x, ∀ r : ℝ, σ.Z x ≠ r * u) :
    (stayWall (q := mukaiForm d) σ b P φ₀ hP hP0 hiso).Anisotropic :=
  (rankOneWall_stayWall σ b P φ₀ hP hP0 hiso hrig hZ).anisotropic hd

/-- The transport step of the trivial grouping and the model wall is anisotropic. -/
example {d : ℤ} (hd : 0 < d) (σ : PreStabilityCondition.WithClassMap C v) (b : MukaiBudget C)
    (P : C) (φ₀ : ℝ) (hP : σ.slicing.P φ₀ P) (hP0 : ¬IsZero P)
    (hiso : mukaiForm d (classOf C v P) (classOf C v P) = 0)
    (hrig : ∀ φ M, σ.slicing.P φ M → ¬IsZero M → b.e M ≠ 0)
    (hZ : ∀ u : ℂ, ∃ x, ∀ r : ℝ, σ.Z x ≠ r * u) :
    (CarrierStep.ofGrouping (t₁ := σ.slicing) (fun _ _ h ↦ h)
      (stayWall (q := mukaiForm d) σ b P φ₀ hP hP0 hiso)).Anisotropic :=
  CarrierStep.anisotropic_ofGrouping _
    ((rankOneWall_stayWall σ b P φ₀ hP hP0 hiso hrig hZ).anisotropic hd)

end CategoryTheory.Triangulated.WallStepModel

end
