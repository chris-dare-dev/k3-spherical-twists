/-
Copyright (c) 2026 Chris Dare. All rights reserved.
Released under the MIT license.
-/
import K3Twists.LinearAlgebra.Lattice.Mukai.HalfTurn

/-!
# The half-turn identity for roots of either sign

Let `X` be a K3 surface with `Pic X = ℤH`, `H² = 2d > 0`. For roots `u`, `w`, `t` of positive
rank, `MukaiVector.neg_pairing_halfTurnChain` at the second class of the chain of `u` and `w` reads

  `-⟨g u - w, t⟩ = g (-⟨u, t⟩) - (-⟨w, t⟩) > 0`, `g = -⟨u, w⟩`,

and `g u - w = -s_u(w)` is the positive root of the class of the reflection. This is the
hyperbolic law of cosines for a triangle and its image under the half-turn about the hole of `u`.

The spherical objects of `D^b(X)` include shifts, whose classes are roots of negative rank. Every
root has nonzero rank (`MukaiVector.IsRoot.r_ne_zero`), so it is a root of positive rank up to sign
(`MukaiVector.IsRoot.exists_r_pos`), and in absolute values the identity holds for all roots:

  `|⟨t, s_u(w)⟩| = |⟨t, u⟩| |⟨u, w⟩| - |⟨t, w⟩|` (`MukaiVector.abs_pairing_reflect`).

For spherical objects with `χ(E, F) = -⟨v(E), v(F)⟩` this is the identity
`|χ(S₁, S₂)| = g₁ g₂ - |χ(S₁, Z)|` with `g₁ = |χ(S₁, C)|`, `g₂ = |χ(C, S₂)|` and `v(Z) = s_C(v(S₂))`
that `Int.not_concentrated_of_halfTurn` takes as its hypothesis; the categorical form is
`Triangulated.abs_euler_eq_of_halfTurn` in
`CategoryTheory/Triangulated/SerreFunctor/OneBend.lean`.

## Main results

* `MukaiVector.IsRoot.r_ne_zero`, `MukaiVector.IsRoot.exists_r_pos`: roots have nonzero rank.
* `MukaiVector.IsRoot.pairing_ne_zero`: two roots never pair to zero.
* `MukaiVector.abs_pairing_reflect`: **the half-turn identity in absolute values**.

## Tags

Mukai lattice, root, reflection, half-turn, hyperbolic law of cosines
-/

namespace MukaiVector

variable {d : ℤ}

/-- A root has nonzero rank: a class `(0, c, s)` has square `2d c² ≥ 0`. -/
theorem IsRoot.r_ne_zero (hd : 0 < d) {v : MukaiVector ℤ} (hv : IsRoot d v) : v.r ≠ 0 := by
  intro hr
  unfold IsRoot pairing at hv
  rw [hr] at hv
  nlinarith [mul_nonneg hd.le (mul_self_nonneg v.c)]

/-- A root is a root of positive rank up to sign. -/
theorem IsRoot.exists_r_pos (hd : 0 < d) {v : MukaiVector ℤ} (hv : IsRoot d v) :
    ∃ v' : MukaiVector ℤ, IsRoot d v' ∧ 0 < v'.r ∧ (v = v' ∨ v = -v') := by
  rcases lt_or_gt_of_ne (hv.r_ne_zero hd) with h | h
  · refine ⟨-v, ?_, by simpa using h, Or.inr (neg_neg v).symm⟩
    unfold IsRoot at hv ⊢
    rwa [pairing_neg_left, pairing_neg_right, neg_neg]
  · exact ⟨v, hv, h, Or.inl rfl⟩

/-- The negative of a root is a root. -/
theorem IsRoot.neg {v : MukaiVector ℤ} (hv : IsRoot d v) : IsRoot d (-v) := by
  unfold IsRoot at hv ⊢
  rwa [pairing_neg_left, pairing_neg_right, neg_neg]

/-- **Two roots never pair to zero**: up to sign they are roots of positive rank, which pair
negatively (`MukaiVector.neg_pairing_pos`). -/
theorem IsRoot.pairing_ne_zero (hd : 0 < d) {u w : MukaiVector ℤ} (hu : IsRoot d u)
    (hw : IsRoot d w) : pairing d u w ≠ 0 := by
  obtain ⟨u', hu', hur, rfl | rfl⟩ := hu.exists_r_pos hd <;>
  obtain ⟨w', hw', hwr, rfl | rfl⟩ := hw.exists_r_pos hd <;>
  · try simp only [pairing_neg_left, pairing_neg_right, neg_ne_zero, neg_neg]
    exact (neg_pairing_pos hd hu' hw' hur hwr).ne' ∘ fun h ↦ by rw [h, neg_zero]

/-- The reflection is odd in its argument. -/
theorem reflect_mukaiForm_neg_right (u w : MukaiVector ℤ) :
    BilinearForm.reflect (mukaiForm d) u (-w) = -BilinearForm.reflect (mukaiForm d) u w := by
  rw [bilinearFormReflect_apply, bilinearFormReflect_apply, pairing_neg_right, neg_smul, neg_add]

/-- The reflection of a root in a root is a root. -/
theorem isRoot_reflect {u w : MukaiVector ℤ} (hu : IsRoot d u) (hw : IsRoot d w) :
    IsRoot d (BilinearForm.reflect (mukaiForm d) u w) := by
  rw [← neg_neg (BilinearForm.reflect (mukaiForm d) u w), neg_reflect_eq_halfTurn]
  exact (isRoot_halfTurn hu hw).neg

/-- The identity for roots of positive rank. -/
private theorem abs_pairing_reflect_of_r_pos (hd : 0 < d) {t u w : MukaiVector ℤ}
    (ht : IsRoot d t) (hu : IsRoot d u) (hw : IsRoot d w) (htr : 0 < t.r) (hur : 0 < u.r)
    (hwr : 0 < w.r) :
    |pairing d t (BilinearForm.reflect (mukaiForm d) u w)| =
      |pairing d t u| * |pairing d u w| - |pairing d t w| := by
  have hpos := (neg_pairing_halfTurnChain hd hu hw ht hur hwr htr 2).2
  have hchain : halfTurnChain (-pairing d u w) u w 2 = (-pairing d u w) • u - w := by
    rw [halfTurnChain_add_two, halfTurnChain_one, halfTurnChain_zero]
  have hrefl : BilinearForm.reflect (mukaiForm d) u w = -((-pairing d u w) • u - w) := by
    rw [← neg_reflect_eq_halfTurn, neg_neg]
  have htu := neg_pairing_pos hd ht hu htr hur
  have huw := neg_pairing_pos hd hu hw hur hwr
  have htw := neg_pairing_pos hd ht hw htr hwr
  rw [hchain] at hpos
  simp only [sub_eq_add_neg, pairing_add_left, pairing_neg_left, pairing_smul_left] at hpos
  rw [hrefl, pairing_neg_right, abs_neg, sub_eq_add_neg, pairing_add_right, pairing_neg_right,
    pairing_smul_right, abs_of_neg (by linarith : pairing d t u < 0),
    abs_of_neg (by linarith : pairing d u w < 0), abs_of_neg (by linarith : pairing d t w < 0),
    pairing_comm d u t, pairing_comm d w t] at *
  rw [abs_of_neg (by nlinarith)]
  ring

/-- **The half-turn identity in absolute values.** For roots `t`, `u`, `w` of either sign,
`|⟨t, s_u(w)⟩| = |⟨t, u⟩| |⟨u, w⟩| - |⟨t, w⟩|`, where `s_u(w) = w + ⟨u, w⟩ u` is the
reflection in `u`. -/
theorem abs_pairing_reflect (hd : 0 < d) {t u w : MukaiVector ℤ} (ht : IsRoot d t)
    (hu : IsRoot d u) (hw : IsRoot d w) :
    |pairing d t (BilinearForm.reflect (mukaiForm d) u w)| =
      |pairing d t u| * |pairing d u w| - |pairing d t w| := by
  obtain ⟨t', ht', htr, rfl | rfl⟩ := ht.exists_r_pos hd <;>
  obtain ⟨u', hu', hur, rfl | rfl⟩ := hu.exists_r_pos hd <;>
  obtain ⟨w', hw', hwr, rfl | rfl⟩ := hw.exists_r_pos hd <;>
  · try simp only [BilinearForm.reflect_neg_left, reflect_mukaiForm_neg_right, pairing_neg_left,
      pairing_neg_right, abs_neg]
    exact abs_pairing_reflect_of_r_pos hd ht' hu' hw' htr hur hwr

end MukaiVector
