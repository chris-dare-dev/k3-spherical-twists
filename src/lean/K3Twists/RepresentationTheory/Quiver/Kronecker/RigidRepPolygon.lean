/-
Copyright (c) 2026 Chris Dare. All rights reserved.
Released under the MIT license.
-/
import K3Twists.RepresentationTheory.Quiver.Kronecker.RigidRep
import Mathlib.Analysis.Convex.Combination
import Mathlib.Basic.Real.Basic

/-!
# The polygon of the rigid representation with arrows in both directions

For a representation `M` of the doubled Kronecker quiver, the **polygon** of `M` is the convex
hull in `ℝ²` of the dimension vectors of its subrepresentations (Baumann–Kamnitzer–Tingley,
*Affine Mirković–Vilonen polytopes*, Section 3.2). For the explicit rigid representation
`rigidRep k ι` of dimension vector `(g², g)`, `g = |ι| ≥ 2`, whose arrows in both directions are
nonzero, the polygon is the quadrilateral with vertices

  `(0, 0)`, `(g² - 1, g)`, `(g², g)`, `(g² - 1, 0)`

(`Quiver.Kronecker.RigidRep.polygon_eq`). The four vertices are the dimension vectors of `0`, the
upper corner `(H', W)`, the whole representation and the lower corner `(H', 0)`; every other
dimension vector `(i, j)` has `j < g` and `g j ≤ i ≤ g² - 1` (`RigidRep.dimVec_mem`), so it lies in
the triangle on `(0, 0)`, `(g² - 1, g)` and `(g² - 1, 0)`.

## Tags

Kronecker quiver, preprojective algebra, polygon, Harder–Narasimhan polygon, convex hull
-/

namespace Quiver.Kronecker.RigidRep

open Module

variable {k : Type*} [Field k] {ι : Type*} [DecidableEq ι] [Fintype ι] [Nonempty ι]

/-- The dimension vector of a subrepresentation, as a point of `ℝ²`. -/
noncomputable def dimVecReal (N : (rigidRep k ι).subreps) : ℝ × ℝ :=
  (((DoubledRep.dimVec N).1 : ℝ), ((DoubledRep.dimVec N).2 : ℝ))

variable (k ι) in
/-- The **polygon** of `rigidRep k ι`: the convex hull of the dimension vectors of its
subrepresentations. -/
noncomputable def polygon : Set (ℝ × ℝ) :=
  convexHull ℝ (Set.range (dimVecReal (k := k) (ι := ι)))

/-- A point `(i, j)` with `0 ≤ j`, `g j ≤ i ≤ g² - 1` lies in the triangle on `(0, 0)`,
`(g² - 1, g)` and `(g² - 1, 0)`. -/
private theorem mem_convexHull_triangle {g : ℝ} (hg : 2 ≤ g) {i j : ℝ} (hj : 0 ≤ j)
    (hi : g * j ≤ i) (hi' : i ≤ g ^ 2 - 1) :
    (i, j) ∈ convexHull ℝ ({(0, 0), (g ^ 2 - 1, g), (g ^ 2, g), (g ^ 2 - 1, 0)} : Set (ℝ × ℝ)) := by
  have hg0 : 0 < g := by linarith
  have hd : 0 < g ^ 2 - 1 := by nlinarith
  set b := j / g
  set c := i / (g ^ 2 - 1) - j / g
  set a := 1 - i / (g ^ 2 - 1)
  have hb : 0 ≤ b := div_nonneg hj hg0.le
  have hc : 0 ≤ c := by
    rw [sub_nonneg, div_le_div_iff₀ hg0 hd]
    nlinarith
  have ha : 0 ≤ a := by
    rw [sub_nonneg, div_le_one hd]
    exact hi'
  have hconv := convex_convexHull ℝ
    ({(0, 0), (g ^ 2 - 1, g), (g ^ 2, g), (g ^ 2 - 1, 0)} : Set (ℝ × ℝ))
  have hO : ((0 : ℝ), (0 : ℝ)) ∈ convexHull ℝ
      ({(0, 0), (g ^ 2 - 1, g), (g ^ 2, g), (g ^ 2 - 1, 0)} : Set (ℝ × ℝ)) :=
    subset_convexHull ℝ _ (by simp)
  have hP : (g ^ 2 - 1, g) ∈ convexHull ℝ
      ({(0, 0), (g ^ 2 - 1, g), (g ^ 2, g), (g ^ 2 - 1, 0)} : Set (ℝ × ℝ)) :=
    subset_convexHull ℝ _ (by simp)
  have hQ : (g ^ 2 - 1, (0 : ℝ)) ∈ convexHull ℝ
      ({(0, 0), (g ^ 2 - 1, g), (g ^ 2, g), (g ^ 2 - 1, 0)} : Set (ℝ × ℝ)) :=
    subset_convexHull ℝ _ (by simp)
  have hsum : a + b + c = 1 := by simp only [a, b, c]; ring
  have key := hconv.sum_mem (t := Finset.univ) (w := ![a, b, c])
    (z := ![((0 : ℝ), (0 : ℝ)), (g ^ 2 - 1, g), (g ^ 2 - 1, 0)])
    (fun l _ ↦ by fin_cases l <;> simp [ha, hb, hc])
    (by simp [Fin.sum_univ_three, hsum])
    (fun l _ ↦ by fin_cases l <;> simp [hO, hP, hQ])
  convert key using 1
  simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons, Prod.smul_mk, smul_eq_mul, Prod.mk_add_mk, mul_zero,
    zero_add, add_zero]
  refine Prod.ext ?_ ?_
  · simp only [b, c]
    field_simp
    ring
  · simp only [b]
    field_simp

/-- **The polygon of `rigidRep`** is the quadrilateral with vertices `(0, 0)`, `(g² - 1, g)`,
`(g², g)` and `(g² - 1, 0)`, for `g = |ι| ≥ 2`. -/
theorem polygon_eq (hg : 2 ≤ Fintype.card ι) :
    polygon k ι = convexHull ℝ
      ({(0, 0), (((Fintype.card ι ^ 2 - 1 : ℕ) : ℝ), (Fintype.card ι : ℝ)),
        (((Fintype.card ι ^ 2 : ℕ) : ℝ), (Fintype.card ι : ℝ)),
        (((Fintype.card ι ^ 2 - 1 : ℕ) : ℝ), 0)} : Set (ℝ × ℝ)) := by
  have h1 : 1 ≤ Fintype.card ι ^ 2 := Nat.one_le_pow _ _ Fintype.card_pos
  have hcast : (((Fintype.card ι ^ 2 - 1 : ℕ) : ℝ)) = (Fintype.card ι : ℝ) ^ 2 - 1 := by
    rw [Nat.cast_sub h1]
    push_cast
    ring
  have hcast' : (((Fintype.card ι ^ 2 : ℕ) : ℝ)) = (Fintype.card ι : ℝ) ^ 2 := by push_cast; ring
  rw [hcast, hcast']
  apply le_antisymm
  · refine convexHull_min ?_ (convex_convexHull ℝ _)
    rintro _ ⟨N, rfl⟩
    have hg' : (2 : ℝ) ≤ Fintype.card ι := by exact_mod_cast hg
    rcases dimVec_mem N with h | h | ⟨hj, hi, hi'⟩
    · refine subset_convexHull ℝ _ ?_
      simp [dimVecReal, h]
    · refine subset_convexHull ℝ _ ?_
      simp [dimVecReal, h, Nat.cast_sub h1]
    · refine mem_convexHull_triangle hg' (Nat.cast_nonneg _) (by exact_mod_cast hi) ?_
      have : ((DoubledRep.dimVec N).1 : ℝ) ≤ ((Fintype.card ι ^ 2 - 1 : ℕ) : ℝ) := by
        exact_mod_cast hi'
      rwa [hcast] at this
  · refine convexHull_mono ?_
    intro p hp
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
    rcases hp with rfl | rfl | rfl | rfl
    · exact ⟨⊥, by simp [dimVecReal, DoubledRep.dimVec_bot]⟩
    · exact ⟨upperCorner, by simp [dimVecReal, dimVec_upperCorner, Nat.cast_sub h1]⟩
    · exact ⟨⊤, by rw [dimVecReal, dimVec_top]; push_cast; rfl⟩
    · exact ⟨lowerCorner, by simp [dimVecReal, dimVec_lowerCorner, Nat.cast_sub h1]⟩

end Quiver.Kronecker.RigidRep
