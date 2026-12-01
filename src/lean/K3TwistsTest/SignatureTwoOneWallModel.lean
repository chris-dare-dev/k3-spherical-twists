/-
Copyright (c) 2026 Chris Dare. All rights reserved.
Released under the MIT license.
-/
import K3Twists.AlgebraicGeometry.Surface.K3.PicardRankOne.SignatureTwoOne
import K3Twists.LinearAlgebra.Lattice.Arrangement.A2Sum
import K3TwistsTest.RankOneWallModel

/-!
# A consistency model of the signature-`(2, 1)` wall inputs

`CategoryTheory.Triangulated.WallStep.SignatureTwoOneWall` asks for a real model of signature
`(2, 1)` of the lattice, that the classes of stable spheres be roots, that non-isomorphic stable
spheres of one phase pair nonnegatively, and that the charge factor through the real model by a
map that does not send it into a real line.

* **Lattice level.** The lattices `A₂ ⊕ ⟨-n⟩` for `n = 4, 6, 12` are real models of signature
  `(2, 1)` (`Mukai.A2Sum.signatureTwoOneModel`); on `A₂ ⊕ ⟨-4⟩` two hexagon roots pair to `3`, and
  distinct roots that are not opposite pair to at least `3` in absolute value.
* **Wall level.** On the wall step that crosses no wall (`WallStepModel.stayWall`) over
  `A₂ ⊕ ⟨-6⟩`, which has the isotropic vector `(2, 1, 1)`, relative to a pre-stability condition
  with no rigid nonzero semistable object and the charge of a positive period, the fields hold;
  the wall has at most two sphere types in each phase and is anisotropic. The rank-one model
  satisfies the inputs too, through `RankOneWall.signatureTwoOneWall`.

An instance from real objects needs a `2`-Calabi–Yau category with numerical lattice of
signature `(2, 1)` and a stability condition on it, which the library does not have.

Built by `lake test`.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace CategoryTheory.Triangulated.WallStepModel

open AlgebraicGeometry.K3.PicardRankOne MukaiVector Mukai.A2Sum

universe w u

/-! ### Lattice level -/

/-- `A₂ ⊕ ⟨-4⟩`, `A₂ ⊕ ⟨-6⟩` and `A₂ ⊕ ⟨-12⟩` are lattices of signature `(2, 1)`. -/
example : Mukai.SignatureTwoOneModel (form (4 : ℤ)) (form ((4 : ℤ) : ℝ)) castHom :=
  signatureTwoOneModel (by norm_num)

example : Mukai.SignatureTwoOneModel (form (6 : ℤ)) (form ((6 : ℤ) : ℝ)) castHom :=
  signatureTwoOneModel (by norm_num)

example : Mukai.SignatureTwoOneModel (form (12 : ℤ)) (form ((12 : ℤ) : ℝ)) castHom :=
  signatureTwoOneModel (by norm_num)

/-- The hexagon roots `(1, 0, 1)` and `-(1, 1, 1)` of `A₂ ⊕ ⟨-4⟩` are neither equal nor opposite,
so they pair to at least `3` by the signature alone; the pairing is `3`. -/
example : 3 ≤ |form (4 : ℤ) ![1, 0, 1] ![-1, -1, -1]| :=
  (signatureTwoOneModel (n := 4) (by norm_num)).three_le_abs isRoot_four
    pairing_hexagon_four.1
    (fun h => by have := congrFun h 0; norm_num at this)
    (fun h => by have := congrFun h 1; norm_num at this)

/-- Their Gram matrix has no isotropic sphere sum. -/
example : ¬(!![(-2 : ℤ), 3; 3, -2]).IsotropicSphereSum :=
  Matrix.noIsotropic_two (by norm_num)

/-! ### Wall level -/

variable {C : Type u} [Category.{w} C] [HasZeroObject C] [HasShift C ℤ] [Preadditive C]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]

/-- The positive plane `(1, 0, 0)`, `(0, 1, 0)` of `A₂ ⊕ ⟨-n⟩`. -/
theorem isPosPlane_form {n : ℝ} :
    Mukai.IsPosPlane (form n) ![1, 0, 0] ![0, 1, 0] := by
  intro a b hab
  rw [form_self]
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, mul_zero, mul_one, add_zero,
    zero_add]
  rcases hab with h | h
  · nlinarith [sq_pos_of_ne_zero h, sq_nonneg (a - b), sq_nonneg b]
  · nlinarith [sq_pos_of_ne_zero h, sq_nonneg (a - b), sq_nonneg a]

/-- **A model of `SignatureTwoOneWall`** over `A₂ ⊕ ⟨-6⟩`: the wall step with no wall, when no
nonzero semistable object is rigid and the charge is that of the positive plane
`(1, 0, 0)`, `(0, 1, 0)`. -/
theorem signatureTwoOneWall_stayWall {v : K₀ C →+ (Fin 3 → ℤ)}
    (σ : PreStabilityCondition.WithClassMap C v) (b : MukaiBudget C) (P : C) (φ₀ : ℝ)
    (hP : σ.slicing.P φ₀ P) (hP0 : ¬IsZero P)
    (hiso : form (6 : ℤ) (classOf C v P) (classOf C v P) = 0)
    (hrig : ∀ φ M, σ.slicing.P φ M → ¬IsZero M → b.e M ≠ 0)
    (hZ : ∀ x, σ.Z x = form ((6 : ℤ) : ℝ) ![1, 0, 0] (castHom x) +
      form ((6 : ℤ) : ℝ) ![0, 1, 0] (castHom x) * Complex.I) :
    (stayWall (q := form (6 : ℤ)) σ b P φ₀ hP hP0 hiso).SignatureTwoOneWall
      (form ((6 : ℤ) : ℝ)) castHom :=
  WallStep.SignatureTwoOneWall.ofPeriod (signatureTwoOneModel (by norm_num))
    (fun φ S hS => absurd hS.2 (hrig φ S hS.1.1 hS.1.2))
    (fun φ S _ hS => absurd hS.2 (hrig φ S hS.1.1 hS.1.2)) isPosPlane_form hZ

/-- The model wall over `A₂ ⊕ ⟨-6⟩` has at most two sphere types in each phase and is
anisotropic. -/
example {v : K₀ C →+ (Fin 3 → ℤ)} (σ : PreStabilityCondition.WithClassMap C v)
    (b : MukaiBudget C) (P : C) (φ₀ : ℝ) (hP : σ.slicing.P φ₀ P) (hP0 : ¬IsZero P)
    (hiso : form (6 : ℤ) (classOf C v P) (classOf C v P) = 0)
    (hrig : ∀ φ M, σ.slicing.P φ M → ¬IsZero M → b.e M ≠ 0)
    (hZ : ∀ x, σ.Z x = form ((6 : ℤ) : ℝ) ![1, 0, 0] (castHom x) +
      form ((6 : ℤ) : ℝ) ![0, 1, 0] (castHom x) * Complex.I) (φ : ℝ) :
    Nat.card ((stayWall (q := form (6 : ℤ)) σ b P φ₀ hP hP0 hiso).SphereType φ) ≤ 2 ∧
      (stayWall (q := form (6 : ℤ)) σ b P φ₀ hP hP0 hiso).Anisotropic :=
  ⟨(signatureTwoOneWall_stayWall σ b P φ₀ hP hP0 hiso hrig hZ).card_le_two φ,
    (signatureTwoOneWall_stayWall σ b P φ₀ hP hP0 hiso hrig hZ).anisotropic⟩

/-- The rank-one model satisfies the signature-`(2, 1)` inputs. -/
example {d : ℤ} (hd : 0 < d) {v : K₀ C →+ MukaiVector ℤ}
    (σ : PreStabilityCondition.WithClassMap C v) (b : MukaiBudget C)
    (P : C) (φ₀ : ℝ) (hP : σ.slicing.P φ₀ P) (hP0 : ¬IsZero P)
    (hiso : mukaiForm d (classOf C v P) (classOf C v P) = 0)
    (hrig : ∀ φ M, σ.slicing.P φ M → ¬IsZero M → b.e M ≠ 0)
    (hZ : ∀ u : ℂ, ∃ x, ∀ r : ℝ, σ.Z x ≠ r * u) :
    (stayWall (q := mukaiForm d) σ b P φ₀ hP hP0 hiso).SignatureTwoOneWall
      (mukaiForm (d : ℝ)) toRealHom :=
  (rankOneWall_stayWall σ b P φ₀ hP hP0 hiso hrig hZ).signatureTwoOneWall hd

end CategoryTheory.Triangulated.WallStepModel

end
