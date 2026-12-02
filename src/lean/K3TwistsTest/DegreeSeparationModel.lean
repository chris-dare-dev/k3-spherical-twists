/-
Copyright (c) 2026 Chris Dare. All rights reserved.
Released under the MIT license.
-/
import K3Twists.CategoryTheory.Triangulated.SphericalTwistData.Units
import K3Twists.CategoryTheory.Triangulated.StabilityCondition.Budget.Truncation
import K3Twists.LinearAlgebra.LinearIndependent.IsolatedTowers
import K3Twists.LinearAlgebra.Matrix.HyperbolicGrowth
import K3TwistsTest.HempelChainModel

/-!
# Consistency models for degree separation, the twist units and the isolated towers

* **`TwistUnits` over the twist data with `S = 0`** (`HempelChainModel.zeroModel`): the units are
  identities, which kill every map from `0⟦i⟧`, and `P_n = 0` lies in the first level of
  `thick(0)`. The rank defect is then zero for every `n`, and so is `dim I_S`.
* **`IsolatedTowers` on the standard basis** of `ℕ →₀ ℤ`, with `h_N = e_N` and the coordinate
  functionals: the field holds with the unit `1`, and no finite automaton holds all the `e_N`.
* A trace above three has its root `ρ > 1`; the degree separation of a tower with no factors.

Built by `lake test`.
-/

namespace DegreeSeparationModel

open CategoryTheory Limits Pretriangulated Triangulated

/-! ### Twist units with `S = 0` -/

section ZeroUnits

variable (k : Type*) [Field k] (C : Type*) [Category C] [Preadditive C] [HasShift C ℤ]
  [Linear k C] [HasZeroObject C] [∀ n : ℤ, (CategoryTheory.shiftFunctor C n).Additive]
  [Pretriangulated C] [∀ (X Y : C) (j : ℤ), FiniteDimensional k (ShiftedHom X Y j)]
  (hfin : ∀ X Y : C, (Function.support fun j : ℤ ↦ Module.finrank k (ShiftedHom X Y j)).Finite)

/-- **The consistency model of `TwistUnits`:** over `S = 0`, the units are identities. -/
noncomputable def zeroUnits : TwistUnits (HempelChainModel.zeroModel k C hfin) where
  unit := fun _ D => 𝟙 D
  twistMap_succ := fun _ _ _ => (Category.comp_id _).symm
  unit_ghost := fun _ _ _ i _ =>
    ((CategoryTheory.shiftFunctor C i).map_isZero (isZero_zero C)).eq_of_src _ _
  cone_thick := fun _ _ _ => ⟨0, ObjectProperty.le_retractClosure _ _
    (ObjectProperty.IsShiftSum.zero (isZero_zero C))⟩

/-- In the model the rank defect does not fall, trivially. -/
example (D E : C) :
    Monotone fun n => (HempelChainModel.zeroModel k C hfin).rankDefect n D E :=
  (zeroUnits k C hfin).rankDefect_mono trivial E

end ZeroUnits

/-! ### Isolated towers on the standard basis -/

/-- **The consistency model of `IsolatedTowers`:** `h_N = e_N` in `ℕ →₀ ℤ`, with the coordinate
functionals. -/
noncomputable def standardTowers : IsolatedTowers ℤ (ℕ →₀ ℤ) ℕ where
  coord := fun c => Finsupp.lapply c
  h := fun N => Finsupp.single N 1
  isolated := fun N _ => ⟨N, by simp, fun N' _ hN' => by
    simp only [Finsupp.lapply_apply]
    exact Finsupp.single_eq_of_ne hN'.symm⟩

/-- No finite automaton holds all the `e_N`. -/
example : ¬ ∃ (S : Type) (_ : Finite S) (V : S → Submodule ℤ (ℕ →₀ ℤ)),
    (∀ s, (V s).FG) ∧ ∀ N, 1 ≤ N → ∃ s, standardTowers.h N ∈ V s :=
  standardTowers.not_finiteAutomaton

/-! ### Hyperbolic roots -/

/-- At trace five the root above one solves `ρ² - 4ρ + 1 = 0`. -/
example : ∃ ρ : ℝ, 1 < ρ ∧ ρ ^ 2 - (5 - 1) * ρ + 1 = 0 :=
  Matrix.exists_hyperbolicRoot (by norm_num)

/-! ### Degree separation along a tower with no factors -/

section Separation

variable {C : Type*} [Category C] [HasZeroObject C] [HasShift C ℤ] [Preadditive C]
  [∀ n : ℤ, (CategoryTheory.shiftFunctor C n).Additive] [Pretriangulated C]

/-- A tower with no factors separates degrees against every `D`: the restriction to any `P`
filtered by negative shifts of `C₀` vanishes. -/
example {C₀ D E P : C} (FE : PostnikovTower C E) (hE : FE.n = 0) (FP : PostnikovTower C P)
    (hP : ∀ i, ∃ m : ℤ, 1 ≤ m ∧ Nonempty (FP.factor i ≅ C₀⟦-m⟧)) (p : P ⟶ D) (k : ℤ)
    (f : D ⟶ E⟦k⟧) : p ≫ f = 0 :=
  comp_eq_zero_of_degreeSeparation FE FP hP (fun l => absurd l.2 (by lia)) p k f

/-- A rigid object has rigid truncations at every t-structure. -/
example (b : MukaiBudget C) (t : TStructure C) {X : C} (hX : b.e X = 0) (n : ℤ) :
    b.e ((t.truncLEGE n n).obj X) = 0 :=
  b.e_truncLEGE_eq_zero t hX n n

end Separation

end DegreeSeparationModel
