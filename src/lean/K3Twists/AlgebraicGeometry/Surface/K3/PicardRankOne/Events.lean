/-
Copyright (c) 2026 Chris Dare. All rights reserved.
Released under the MIT license.
-/
import K3Twists.AlgebraicGeometry.Surface.K3.PicardRankOne.Sight
import Mathlib.Analysis.Convex.Segment

/-!
# Wall lines meet a segment of the chart finitely often

In the chart `(u, t) = (Re z, |z|²)` of the rank-one period plane the locus where the charges of
two classes `v`, `w` are real-collinear is the wall line `wallLine d v w = 0`, an affine function
of the point. Along a path which follows the filtration of an object, a change of the filtration
(an event) happens over such a line for two classes of a finite set fixed by a mass bound. This
file proves the counting step from Mathlib alone:

* `wallLine_lineMap`: the wall line is affine along a segment;
* `subsingleton_setOf_wallLine_eq_zero`: a segment which is not inside a wall line meets it at most
  once;
* `finite_setOf_mem_segment_wallLine_eq_zero`: for a finite set `V` of classes, the points of a
  segment lying on a wall line of two classes of `V` which does not contain the segment are
  finitely many.

The finite set `V` itself (the classes of the stable factors of the skyscraper sheaves over a
compact set) comes from Bridgeland's bound on masses and is not here.
-/

namespace AlgebraicGeometry.K3.PicardRankOne

open MukaiVector

variable {d : ℝ}

/-- The wall line is affine along a segment. -/
theorem wallLine_lineMap (d : ℝ) (v w : MukaiVector ℝ) (p q : ℝ × ℝ) (θ : ℝ) :
    wallLine d v w (AffineMap.lineMap p q θ) =
      wallLine d v w p + θ * (wallLine d v w q - wallLine d v w p) := by
  simp only [wallLine, AffineMap.lineMap_apply_module, Prod.fst_add, Prod.snd_add,
    Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  ring

/-- **A segment not inside a wall line meets it at most once.** -/
theorem subsingleton_setOf_wallLine_eq_zero (v w : MukaiVector ℝ) {p q : ℝ × ℝ}
    (h : ¬(wallLine d v w p = 0 ∧ wallLine d v w q = 0)) :
    {x | x ∈ segment ℝ p q ∧ wallLine d v w x = 0}.Subsingleton := by
  rintro x ⟨hx, hx0⟩ y ⟨hy, hy0⟩
  rw [segment_eq_image_lineMap] at hx hy
  obtain ⟨θ, -, rfl⟩ := hx
  obtain ⟨η, -, rfl⟩ := hy
  rw [wallLine_lineMap] at hx0 hy0
  have hb : wallLine d v w q - wallLine d v w p ≠ 0 := by
    intro hb
    rw [hb, mul_zero, add_zero] at hx0
    exact h ⟨hx0, by linarith⟩
  have : θ = η := by
    have := sub_eq_zero.2 (hx0.trans hy0.symm)
    have h2 : (θ - η) * (wallLine d v w q - wallLine d v w p) = 0 := by linear_combination this
    exact sub_eq_zero.1 ((mul_eq_zero.1 h2).resolve_right hb)
  rw [this]

/-- **Finitely many events on a side.** For a finite set `V` of classes, the points of the segment
`[p, q]` which lie on the wall line of two classes of `V` not containing the segment are finitely
many. -/
theorem finite_setOf_mem_segment_wallLine_eq_zero (V : Finset (MukaiVector ℝ)) (p q : ℝ × ℝ) :
    {x | x ∈ segment ℝ p q ∧ ∃ v ∈ V, ∃ w ∈ V,
      ¬(wallLine d v w p = 0 ∧ wallLine d v w q = 0) ∧ wallLine d v w x = 0}.Finite := by
  have hfin : (⋃ vw ∈ (V ×ˢ V : Finset _),
      {x | x ∈ segment ℝ p q ∧ ¬(wallLine d vw.1 vw.2 p = 0 ∧ wallLine d vw.1 vw.2 q = 0) ∧
        wallLine d vw.1 vw.2 x = 0}).Finite := by
    refine Set.Finite.biUnion (Finset.finite_toSet _) fun vw _ => ?_
    by_cases h : wallLine d vw.1 vw.2 p = 0 ∧ wallLine d vw.1 vw.2 q = 0
    · simp [h]
    · refine ((subsingleton_setOf_wallLine_eq_zero (d := d) vw.1 vw.2 h).finite).subset ?_
      rintro x ⟨hx, -, hx0⟩
      exact ⟨hx, hx0⟩
  refine hfin.subset ?_
  rintro x ⟨hx, v, hv, w, hw, hne, hx0⟩
  simp only [Set.mem_iUnion]
  exact ⟨(v, w), Finset.mem_product.2 ⟨hv, hw⟩, hx, hne, hx0⟩

end AlgebraicGeometry.K3.PicardRankOne
