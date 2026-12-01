/-
Copyright (c) 2026 Chris Dare. All rights reserved.
Released under the MIT license.
-/
import K3Twists.AlgebraicGeometry.Surface.K3.PicardRankOne.ThetaWords
import K3Twists.CategoryTheory.Triangulated.SphericalTwistData
import K3Twists.GroupTheory.GroupAction.MassComparison.Hempel
import K3Twists.LinearAlgebra.Lattice.Mukai.HalfTurn
import K3Twists.LinearAlgebra.Lattice.Mukai.Hole

/-!
# Consistency models for the chain certificate and the twist data

* **The straight chain of the double plane** is a `GeodesicChain`: segments of length
  `c₀ = arcosh(3/2)`, every turn integral, `h(𝒪, A₀) = 2` and `h(𝒪, A_j) = 3F_{2j}` for `j ≥ 1`.
  The integral steps hold with equality from `j = 2` on (`F_{2j+4} = 3F_{2j+2} - F_{2j}`), and the
  first point has `x₂ = 9 = 3²`. The chain theorem then gives `3F_{2k} > L_{2k} = 2 cosh(k c₀)`
  for `k ≥ 2`.
* **`SphericalTwistData` with `S = 0`** in any `k`-linear pretriangulated category with finite,
  bounded graded `Hom`: every object is admissible, `TⁿD = D`, `P_n = 0`, and the twist triangle
  is the contractible `0 → D → D → 0⟦1⟧`.
* On the lattice: in degree two the holes of `𝒪` and `𝒪(H)` are at distance `arcosh(3/2)`, and
  the half-turn chain of `𝒪(H)` and `𝒪` consists of roots of positive rank.

Built by `lake test`.
-/

namespace HempelChainModel

open Real CategoryTheory Limits Pretriangulated

/-! ### The straight chain -/

/-- `h(𝒪, A_j)` along the straight chain: `2` at `j = 0`, `3F_{2j}` after. -/
noncomputable def x (j : ℕ) : ℝ := if j = 0 then 2 else 3 * Nat.fib (2 * j)

/-- Total `Hom` on the chain: from `A₀` it is `x`, between consecutive points it is `3`. -/
noncomputable def hom (a b : ℕ) : ℝ := if a = 0 then x b else 3

lemma two_cosh_arcosh : 2 * cosh (arcosh (3 / 2)) = 3 := by
  rw [cosh_arcosh (by norm_num)]; norm_num

lemma fib_step (j : ℕ) : (3 * Nat.fib (2 * (j + 2)) : ℝ) =
    3 * (3 * Nat.fib (2 * (j + 1))) - 3 * Nat.fib (2 * j) := by
  have h := Quiver.Kronecker.fib_add_four (2 * j)
  rw [show 2 * (j + 2) = 2 * j + 4 by ring, show 2 * (j + 1) = 2 * j + 2 by ring]
  have h' : ((Nat.fib (2 * j + 4) : ℤ) : ℝ) =
      ((3 * Nat.fib (2 * j + 2) - Nat.fib (2 * j) : ℤ) : ℝ) := by
    rw [h]
  push_cast at h'
  linarith

/-- **The straight chain of the double plane is a chain certificate**, with `k` segments. -/
noncomputable def straightChain (k : ℕ) : GeodesicChain ℕ where
  hom := hom
  k := k
  A := id
  c := fun _ => arcosh (3 / 2)
  c_nonneg := fun _ => arcosh_nonneg (by norm_num)
  hom_self := by simp [hom, x]
  hom_succ := fun i _ => by
    rw [two_cosh_arcosh]
    rcases Nat.eq_zero_or_pos i with rfl | hi
    · simp [hom, x, Nat.fib_two]
    · simp [hom, hi.ne']
  IsIntegral := fun _ => True
  integral_step := fun j hj _ _ => by
    refine ⟨rfl, ?_⟩
    rw [two_cosh_arcosh]
    obtain ⟨m, rfl⟩ : ∃ m, j = m + 1 := ⟨j - 1, by omega⟩
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · norm_num [hom, x, Nat.fib_two, show Nat.fib 4 = 3 by rfl]
    · have := fib_step m
      simp [hom, x, hm.ne']
      linarith
  first_integral := fun _ _ => ⟨1, le_rfl, by
    simp [hom, x, Nat.fib_two, show Nat.fib 4 = 3 by rfl]; norm_num⟩
  first_fractional := fun _ h => absurd trivial h

/-- `(N)` holds vacuously on the straight chain: every turn is integral. -/
lemma satisfiesN (k : ℕ) : (straightChain k).SatisfiesN := fun _ _ _ h => absurd trivial h

/-- The chain theorem on the straight chain: `3F_{2k} > 2 cosh(k arcosh(3/2))` for `k ≥ 2`. -/
example (k : ℕ) (hk : 2 ≤ k) :
    2 * cosh (∑ _i ∈ Finset.range k, arcosh (3 / 2)) < 3 * Nat.fib (2 * k) := by
  have h := (straightChain k).two_cosh_lt_hom (satisfiesN k) hk
  simpa [straightChain, hom, x, show k ≠ 0 by omega] using h

/-! ### Twist data with `S = 0` -/

section ZeroModel

variable (k : Type*) [Field k] (C : Type*) [Category C] [Preadditive C] [HasShift C ℤ]
  [Linear k C] [HasZeroObject C] [∀ n : ℤ, (CategoryTheory.shiftFunctor C n).Additive]
  [Pretriangulated C] [∀ (X Y : C) (j : ℤ), FiniteDimensional k (ShiftedHom X Y j)]

open ZeroObject

omit [Pretriangulated C] [∀ (X Y : C) (j : ℤ), FiniteDimensional k (ShiftedHom X Y j)] in
lemma poincareOne_homDim_zero_right
    (hfin : ∀ X Y : C, (Function.support fun j : ℤ ↦ Module.finrank k (ShiftedHom X Y j)).Finite)
    (E : C) : (homDim k E (0 : C) (hfin _ _)).poincareOne = 0 := by
  have : homDim k E (0 : C) (hfin _ _) = 0 := by
    ext j
    have hz : IsZero ((0 : C)⟦j⟧) := (CategoryTheory.shiftFunctor C j).map_isZero (isZero_zero C)
    have : Subsingleton (ShiftedHom E (0 : C) j) := ⟨fun a b => hz.eq_of_tgt a b⟩
    simp [Module.finrank_zero_of_subsingleton]
  rw [this]; rfl

/-- **The consistency model of `SphericalTwistData`:** `S = 0`, `TⁿD = D`, `P_n = 0`. -/
noncomputable def zeroModel
    (hfin : ∀ X Y : C, (Function.support fun j : ℤ ↦ Module.finrank k (ShiftedHom X Y j)).Finite) :
    SphericalTwistData k C where
  support_finite := hfin
  S := 0
  Admissible := fun _ => True
  twistPow := fun _ D => D
  cone := fun _ _ => 0
  coneMap := fun _ _ => 0
  twistMap := fun _ D => 𝟙 D
  connecting := fun _ _ => 0
  distinguished := fun _ D _ => contractible_distinguished₁ D
  cell_count := fun n D E _ => by
    rw [poincareOne_homDim_zero_right k C hfin E]
    simp

end ZeroModel

/-! ### The lattice -/

open MukaiVector

/-- In degree two the holes of `𝒪` and `𝒪(H)` are at distance `arcosh(3/2)`. -/
example : cosh (dist (hole ((1 : ℤ) : ℝ) (lineBundle (1 : ℤ) 0).toReal)
    (hole ((1 : ℤ) : ℝ) (lineBundle (1 : ℤ) 1).toReal)) = 3 / 2 := by
  rw [cosh_dist_hole_toReal (by norm_num) (isRoot_lineBundle 1 0) (isRoot_lineBundle 1 1)
    (by simp [lineBundle]) (by simp [lineBundle]), pairing_lineBundle]
  norm_num

/-- The half-turn chain of `𝒪(H)` and `𝒪` in degree two consists of roots of positive rank. -/
example (m : ℕ) : 0 < (halfTurnChain (-pairing (1 : ℤ) (lineBundle 1 1) (lineBundle 1 0))
    (lineBundle 1 1) (lineBundle 1 0) m).r :=
  r_pos_halfTurnChain (by norm_num) (isRoot_lineBundle 1 1) (isRoot_lineBundle 1 0)
    (by simp [lineBundle]) (by simp [lineBundle]) m

end HempelChainModel
