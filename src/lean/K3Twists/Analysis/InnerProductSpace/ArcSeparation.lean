/-
Copyright (c) 2026 Chris Dare. All rights reserved.
Released under the MIT license.
-/
import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# The separation lemma for convex hulls of sets on a circle

In the Klein model of the hyperbolic plane, hyperbolic convex hulls are Euclidean convex hulls
intersected with the open unit disc, and an arc of the boundary circle of visual angle `ε` about
the centre is `{s : cos(ε/2) ≤ ⟪e, s⟫}` for a unit vector `e`. The separation lemma says that a
set of the circle that lies in no such arc has a convex hull meeting the disc of radius
`cos(ε/2)` about the centre. So only finitely many members of a locally finite family of hulls
can fail to lie in a short arc, which is how the null-family property of a tiling follows from its
local finiteness.

* `exists_mem_convexHull_inter_ball`: in any real inner product space, if for every unit vector
  `e` some `s ∈ S` has `⟪e, s⟫ < r`, `r > 0`, then the convex hull of `S` meets the open ball of
  radius `r` about `0`. The proof separates the ball from the hull by a continuous linear
  functional (geometric Hahn–Banach) and represents the functional by a vector (Riesz).
* `exists_mem_convexHull_inter_ball_cos`: the case `r = cos(ε/2)`, `0 < ε < π`.
-/

open Metric Set
open scoped RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [Nontrivial E]

/-- **The separation lemma.** If for every unit vector `e` some point `s ∈ S` has `⟪e, s⟫ < r`,
with `r > 0`, then the convex hull of `S` meets the open ball of radius `r` about `0`. -/
theorem exists_mem_convexHull_inter_ball {S : Set E} {r : ℝ} (hr : 0 < r)
    (hS : ∀ e : E, ‖e‖ = 1 → ∃ s ∈ S, ⟪e, s⟫ < r) :
    (convexHull ℝ S ∩ ball 0 r).Nonempty := by
  by_contra hne
  have disj : Disjoint (ball (0 : E) r) (convexHull ℝ S) := by
    rw [Set.disjoint_iff_inter_eq_empty, Set.inter_comm]
    exact Set.not_nonempty_iff_eq_empty.1 hne
  obtain ⟨f, u, hf1, hf2⟩ :=
    geometric_hahn_banach_open (convex_ball 0 r) isOpen_ball (convex_convexHull ℝ S) disj
  set w := (InnerProductSpace.toDual ℝ E).symm f
  have hfw : ∀ x, f x = ⟪w, x⟫ := fun x => InnerProductSpace.toDual_symm_apply.symm
  have hu : 0 < u := by simpa using hf1 0 (mem_ball_self hr)
  obtain ⟨e0, he0⟩ := exists_norm_eq E zero_le_one
  obtain ⟨s0, hs0, -⟩ := hS e0 he0
  have hw : w ≠ 0 := by
    intro h0
    have := hf2 s0 (subset_convexHull ℝ S hs0)
    rw [hfw, h0, inner_zero_left] at this
    linarith
  have hwpos : 0 < ‖w‖ := norm_pos_iff.2 hw
  set e := ‖w‖⁻¹ • w
  have he : ‖e‖ = 1 := by
    simp only [e, norm_smul, norm_inv, norm_norm]
    exact inv_mul_cancel₀ hwpos.ne'
  have hwe : ∀ x, ⟪w, x⟫ = ‖w‖ * ⟪e, x⟫ := fun x => by
    simp only [e, real_inner_smul_left]
    field_simp
  have hru : r * ‖w‖ ≤ u := by
    by_contra hlt
    push Not at hlt
    have ha : (u / ‖w‖) • e ∈ ball (0 : E) r := by
      rw [mem_ball_zero_iff, norm_smul, he, Real.norm_eq_abs, abs_of_pos (by positivity),
        mul_one, div_lt_iff₀ hwpos]
      linarith
    have := hf1 _ ha
    rw [hfw, hwe, real_inner_smul_right, real_inner_self_eq_norm_sq, he] at this
    field_simp at this
    linarith
  obtain ⟨s, hs, hlt⟩ := hS e he
  have := hf2 s (subset_convexHull ℝ S hs)
  rw [hfw, hwe] at this
  have : r * ‖w‖ ≤ ‖w‖ * ⟪e, s⟫ := hru.trans this
  nlinarith

/-- **The separation lemma for arcs.** For `0 < ε < π`, a set `S` that lies in no arc
`{s : cos(ε/2) ≤ ⟪e, s⟫}`, `‖e‖ = 1`, has a convex hull meeting the open ball of radius
`cos(ε/2)` about `0`. On the unit circle of the Klein model these arcs are the closed arcs of
visual angle `ε` about the centre. -/
theorem exists_mem_convexHull_inter_ball_cos {S : Set E} {ε : ℝ} (hε : 0 < ε)
    (hεπ : ε < Real.pi) (hS : ∀ e : E, ‖e‖ = 1 → ¬ ∀ s ∈ S, Real.cos (ε / 2) ≤ ⟪e, s⟫) :
    (convexHull ℝ S ∩ ball 0 (Real.cos (ε / 2))).Nonempty := by
  refine exists_mem_convexHull_inter_ball
    (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith⟩) fun e he => ?_
  have := hS e he
  push Not at this
  exact this
