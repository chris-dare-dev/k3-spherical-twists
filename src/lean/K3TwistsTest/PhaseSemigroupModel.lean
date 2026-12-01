/-
Copyright (c) 2026 Chris Dare. All rights reserved.
Released under the MIT license.
-/
import K3Twists.AlgebraicGeometry.Surface.K3.PicardRankOne.PhaseSemigroup
import K3Twists.CategoryTheory.Triangulated.StabilityCondition.PhaseSemigroup
import K3Twists.LinearAlgebra.Lattice.Arithmetic.Orthogonal
import K3Twists.LinearAlgebra.Lattice.Mukai.GeometricChamber
import K3Twists.LinearAlgebra.Lattice.Mukai.MixedDegree
import K3TwistsTest.BudgetModel

/-!
# The phase semigroup: a consistency model and examples

* **A consistency model of `PhaseSemigroupHypotheses`**, relative to a stability condition with
  zero central charge on a `k`-linear category whose objects are all zero
  (`phaseSemigroupHypotheses_of_isZero`): `TwoCYHypotheses` holds there
  (`BudgetModel.twoCYOfIsZero`), no object is nonzero, and with `Z = 0` no class lies on a ray,
  so the phase has no generators. The fields can hold together; it is not an instance from real
  objects, which needs `D^b(X)` of a K3 surface.
* **Picard rank one**: the middle case of the isotropic criterion is empty, checked on the point
  class and the structure sheaf; the class `(1, 0, 1)` pairs to `-1` with the point class.
* **The walls of the geometric chamber** on `ℤ ⊕ ℤ ⊕ ℤ` with `C² = -2`: at type `C` the point class
  is `(0, C, 2) + (0, -C, -1)`, two roots orthogonal to it; at type `A` with `δ = (2, 0, 1)`, the
  point class is `2δ + s_δ(pt)`.
* **The splitting of `κ^⊥` in the hyperbolic plane**: in `ℤ²` with Gram matrix
  `[[0, 1], [1, 0]]` and `κ = (1, 1)`, `N_κ` is spanned by `(1, -1)` of square `-2`, a
  nondegenerate sublattice, so `N_κ ∩ M_κ = 0`.

Built by `lake test`.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Triangulated

namespace K3TwistsTest.PhaseSemigroupModel

/-! ### A consistency model -/

section Model

universe w v u

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [HasZeroObject C] [HasShift C ℤ]
  [Preadditive C] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] [Linear k C]

/-- **`PhaseSemigroupHypotheses` holds** on a `k`-linear pretriangulated category whose objects
are all zero, for every stability condition with zero central charge. -/
theorem phaseSemigroupHypotheses_of_isZero (hC : ∀ X : C, IsZero X) {Λ : Type*}
    [AddCommGroup Λ] (q : LinearMap.BilinForm ℤ Λ) (v : K₀ C →+ Λ)
    (σ : StabilityCondition.WithClassMap C v) (hZ : σ.Z = 0) (φ : ℝ) :
    PhaseSemigroupHypotheses k C q v σ φ where
  twoCY := BudgetModel.twoCYOfIsZero k hC q v
  finiteLength E _ hE0 := absurd (hC E) hE0
  finrank_end S hS := absurd (hC S) hS.2.1
  hom_of_euler A S _ _ h := by
    simp [classOf_isZero C v (hC A)] at h
  kernel _ S _ _ hS _ := absurd (hC S) hS.2.1
  cokernel S _ _ hS _ _ := absurd (hC S) hS.2.1
  nonempty γ hγ := by
    have := hγ.2.ne_zero
    rw [hZ] at this
    exact absurd rfl this

end Model

/-! ### Picard rank one -/

section RankOne

open AlgebraicGeometry.K3.PicardRankOne MukaiVector

/-- The structure sheaf `(1, 0, 1)` is a root at `d = 1`, the point class is isotropic, and they
pair to `-1`, not `0`: the middle case is empty. -/
example : pairing (1 : ℤ) (point : MukaiVector ℤ) ⟨1, 0, 1⟩ ≠ 0 :=
  pairing_ne_zero_of_isRoot_of_isIsotropic one_pos isRoot_structureSheaf
    (isIsotropic_point _) (by simp [point, MukaiVector.ext_iff])

example : pairing (1 : ℤ) (point : MukaiVector ℤ) ⟨1, 0, 1⟩ = -1 := by
  simp [pairing, point]

end RankOne

/-! ### The walls of the geometric chamber -/

section Walls

open Mukai

/-- The form `-2xy` on `ℤ`, so that `C = 1` has `C² = -2`. -/
def curveForm : ℤ →ₗ[ℤ] ℤ →ₗ[ℤ] ℤ := (-2 : ℤ) • LinearMap.mul ℤ ℤ

lemma curveForm_apply (x y : ℤ) : curveForm x y = -2 * x * y := by
  simp [curveForm]; ring

/-- Type `C`: `pt = (0, C, 2) + (0, -C, -1)`, two roots. -/
example : (corankUnit : MukaiLattice ℤ ℤ) = (0, 1, 0 + 2) + (0, -1, -0 - 1) ∧
    IsSpherical curveForm ((0, 1, 0 + 2) : MukaiLattice ℤ ℤ) ∧
    IsSpherical curveForm ((0, -1, -0 - 1) : MukaiLattice ℤ ℤ) :=
  ⟨corankUnit_eq_add 1 0, isSpherical_curveClass _ (by simp [curveForm_apply]) _,
    isSpherical_curveClass _ (by simp [curveForm_apply]) _⟩

/-- Type `A`: `pt = 2δ + s_δ(pt)` for `δ = (2, 0, 1)`. -/
example : (corankUnit : MukaiLattice ℤ ℤ) =
    (2 : ℤ) • ((2, 0, 1) : MukaiLattice ℤ ℤ) + reflect curveForm (2, 0, 1) corankUnit :=
  corankUnit_eq_smul_add_reflect curveForm (2, 0, 1)

end Walls

/-! ### The splitting of `κ^⊥` in the hyperbolic plane -/

section Hyperbolic

/-- The hyperbolic form `x₀y₁ + x₁y₀` on `ℤ²`. -/
def hyp : LinearMap.BilinForm ℤ (Fin 2 → ℤ) :=
  LinearMap.mk₂ ℤ (fun x y => x 0 * y 1 + x 1 * y 0) (fun _ _ _ => by simp; ring)
    (fun _ _ _ => by simp; ring) (fun _ _ _ => by simp; ring) (fun _ _ _ => by simp; ring)

/-- The vector `(1, -1)` has square `-2`: its Gram determinant is nonzero. -/
example : (BilinearForm.gram hyp ![![1, -1]]).det = -2 := by
  simp [BilinearForm.gram, hyp, Matrix.det_unique]

/-- So the sublattice it spans meets its orthogonal complement in zero. -/
example : Submodule.span ℤ (Set.range ![(![1, -1] : Fin 2 → ℤ)]) ⊓
    hyp.orthogonal (Submodule.span ℤ (Set.range ![(![1, -1] : Fin 2 → ℤ)])) = ⊥ :=
  IntegralLattice.inf_orthogonal_eq_bot hyp _ (by
    simp [BilinearForm.gram, hyp, Matrix.det_unique])

end Hyperbolic

end K3TwistsTest.PhaseSemigroupModel
