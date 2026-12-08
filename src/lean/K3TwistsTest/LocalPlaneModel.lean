/-
Copyright (c) 2026 Chris Dare. All rights reserved.
Released under the MIT license.
-/
import K3Twists.AlgebraicGeometry.LocalProjectivePlane.Hypotheses

/-!
# The local projective plane: a consistency model and tests

* `lineBundlesOnly`: a model of `DrezetLePotier` whose exceptional slopes are the integers (the line
  bundles) and whose `δ_∞` is the constant `1`. The accumulation field holds because the integers
  are isolated. It shows that the fields can hold together; it is not the function of Drézet and
  Le Potier, whose exceptional slopes are dense in `ℝ`.
* Tests of the lattice: the classes of the line bundles, the twist and the tensor product on
  classes, and the values of `A(T)`, `A(L)` on `e₂`.

`LocalPlaneHypotheses` itself has no model here: every field asks first for a pretriangulated
category with a space of prestability conditions, which Mathlib does not have; the missing input
is the derived category of the local projective plane with Bayer and Macrì's component.

Built by `lake test`.
-/

noncomputable section

namespace LocalProjectivePlane.LocalPlaneModel

open LocalProjectivePlane LocalProjectivePlane.PlaneClass

/-- The integers are isolated: an integer `α ≠ B` is at distance at least `η(B) > 0` from `B`. -/
lemma int_far (B : ℝ) : ∃ η > 0, ∀ m : ℤ, (m : ℝ) ≠ B → η ≤ |(m : ℝ) - B| := by
  set k := ⌊B⌋
  have hk : (k : ℝ) ≤ B := Int.floor_le B
  have hk1 : B < k + 1 := Int.lt_floor_add_one B
  by_cases hB : (k : ℝ) = B
  · refine ⟨1, one_pos, fun m hm => ?_⟩
    rw [← hB] at hm ⊢
    have hne : m ≠ k := fun h => hm (by rw [h])
    rcases lt_or_gt_of_ne hne with h | h
    · have : (m : ℝ) + 1 ≤ k := by exact_mod_cast h
      rw [abs_of_neg (by linarith)]; linarith
    · have : (k : ℝ) + 1 ≤ m := by exact_mod_cast h
      rw [abs_of_pos (by linarith)]; linarith
  · have hlt : (k : ℝ) < B := lt_of_le_of_ne hk hB
    refine ⟨min (B - k) (k + 1 - B), lt_min (by linarith) (by linarith), fun m _ => ?_⟩
    rcases le_or_gt m k with h | h
    · have : (m : ℝ) ≤ k := by exact_mod_cast h
      rw [abs_of_neg (by linarith)]
      exact (min_le_left _ _).trans (by linarith)
    · have : (k : ℝ) + 1 ≤ m := by exact_mod_cast h
      rw [abs_of_pos (by linarith)]
      exact (min_le_right _ _).trans (by linarith)

/-- **A consistency model** of `DrezetLePotier`: the line bundles alone, with `δ_∞ = 1`. -/
def lineBundlesOnly : DrezetLePotier where
  slopes := Set.range (Int.cast : ℤ → ℚ)
  int_mem k := ⟨k, rfl⟩
  deltaInf _ := 1
  continuous_deltaInf := continuous_const
  half_le_deltaInf _ := by norm_num
  deltaInf_le_one _ := le_rfl
  accumulation B ε _ := by
    obtain ⟨η, hη, hfar⟩ := int_far B
    refine ⟨η, hη, ?_⟩
    rintro α ⟨m, rfl⟩ hne hlt
    push_cast at hne hlt
    exact absurd hlt (not_lt.mpr (hfar m hne))

/-- In the model `δ(0) = 0`: the slope of `𝒪` is exceptional, of rank one. -/
example : lineBundlesOnly.delta 0 = 0 := by
  have h := lineBundlesOnly.delta_of_mem (α := 0) ⟨0, rfl⟩
  simpa [DrezetLePotier.disc] using h

/-! ### Tests of the lattice -/

example : lineBundle (-1) = (1, -1, 1) := by decide
example : lineBundle 2 = (1, 2, 1) := by decide
example : ch2 (lineBundle 3) = 9 / 2 := by rw [ch2_lineBundle]; norm_num
example : twistT (lineBundle 0) = (1, 0, 0) := by decide
example : twistT (lineBundle 1) = (-2, 1, 0) := by decide
example : tensorL (lineBundle 0) = lineBundle 1 := by decide
example : tensorL (lineBundle 1) = lineBundle 2 := by decide
example : euler (lineBundle 0) (lineBundle 1) = 3 := by decide
example : matT.mulVec ![0, 1] = ![-3, 1] := by decide
example : matL.mulVec ![0, 1] = ![0, 1] := by decide

end LocalProjectivePlane.LocalPlaneModel
