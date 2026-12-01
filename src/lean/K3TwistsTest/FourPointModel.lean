/-
Copyright (c) 2026 Chris Dare. All rights reserved.
Released under the MIT license.
-/
import K3Twists.AlgebraicGeometry.Surface.K3.PicardRankOne.EulerMass
import K3Twists.GroupTheory.GroupAction.FourPointEnvelope

/-!
# Models of the four-point inequality and of `Gromov.GrowthNorm`

* The integers with `d(i, j) = |i - j|` satisfy the hypotheses of Theorem A with `δ = 0`, through
  the converse on a cyclic group; the generator has translation length one.
* The constant norm `H = 1`, `K = 1` on any group is a consistency model of `Gromov.GrowthNorm`
  satisfying the four-point inequality with `δ = 0`; every element has rate one and the
  zero-entropy bound applies.
* The lattice instance `AlgebraicGeometry.K3.PicardRankOne.eulerMass` of the mass comparison inputs
  gives an instance of `Gromov.GrowthNorm` from the classes of a K3 surface.
-/

open Gromov

/-- The line `ℤ` satisfies the four-point inequality with `δ = 0`. -/
example : FourPoint (fun i j : ℤ => ((i - j).natAbs : ℝ)) 0 :=
  fourPoint_cyclic (D := fun n => n) (τ := 1) zero_le_one (fun n => by simp) (fun n => by simp)

/-- The constant norm. -/
noncomputable def constNorm (Γ : Type*) [Group Γ] : GrowthNorm Γ where
  H _ := 1
  K := 1
  one_le_K := le_rfl
  one_le_H _ := le_rfl
  H_inv _ := rfl
  H_mul_le _ _ := by norm_num

lemma constNorm_dist {Γ : Type*} [Group Γ] (g h : Γ) : (constNorm Γ).dist g h = 0 := by
  by_cases hgh : g = h
  · simp [GrowthNorm.dist, hgh]
  · rw [GrowthNorm.dist_of_ne _ hgh]; simp [constNorm]

lemma constNorm_fourPoint (Γ : Type*) [Group Γ] : FourPoint (constNorm Γ).dist 0 := by
  intro a b c e
  simp [constNorm_dist]

/-- In the consistency model the zero-entropy bound reads `1 ≤ 1 · n^0`. -/
example (g : Multiplicative ℤ) (hg : ∀ n : ℕ, 0 < n → g ^ n ≠ 1) (n : ℕ) (hn : 0 < n) :
    (constNorm (Multiplicative ℤ)).H (g ^ n) ≤ (constNorm (Multiplicative ℤ)).H g *
      (n : ℝ) ^ ((2 * 0 + Real.log ((constNorm (Multiplicative ℤ)).K *
        (constNorm (Multiplicative ℤ)).H g)) / Real.log 2) := by
  have hrate : (constNorm (Multiplicative ℤ)).rate g = 1 := by
    rw [GrowthNorm.rate, Real.exp_eq_one_iff]
    refine le_antisymm (ciInf_le_of_le ⟨0, ?_⟩ 0 ?_) ((constNorm _).leftInvPseudoMetric
      |>.translationLength_nonneg g)
    · rintro _ ⟨m, rfl⟩
      simp [orbitLen, constNorm_dist]
    · simp [orbitLen, constNorm_dist]
  exact (constNorm _).le_poly_of_rate_eq_one (constNorm_fourPoint _) le_rfl hg hrate hn

/-- The instance from the classes of a K3 surface of degree `2d`. -/
noncomputable example (d : ℤ) (hd : 1 ≤ d) :
    GrowthNorm (AlgebraicGeometry.K3.PicardRankOne.mukaiIsometries d) :=
  (AlgebraicGeometry.K3.PicardRankOne.eulerMass d hd).toGrowthNorm
