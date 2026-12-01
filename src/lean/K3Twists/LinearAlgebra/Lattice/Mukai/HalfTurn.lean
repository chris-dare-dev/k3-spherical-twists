/-
Copyright (c) 2026 Chris Dare. All rights reserved.
Released under the MIT license.
-/
import K3Twists.Combinatorics.Quiver.Kronecker.RealRoots
import K3Twists.LinearAlgebra.Lattice.Mukai.ProjectiveModel

/-!
# The half-turn identity and chains of roots in Picard rank one

Let `X` be a K3 surface with `Pic X = ℤH`, `H² = 2d > 0`, and let `u`, `w` be roots of positive
rank with `g = -⟨u, w⟩`. The reflection `s_u` is the action of the twist `T_U` on Mukai vectors,
and the positive root of the class `s_u(w)` is

  `g u - w = -s_u(w)` (`neg_reflect_eq_halfTurn`),

a root of positive rank again (`isRoot_halfTurn`, `r_pos_halfTurn`). Iterating gives the chain
`v₀ = w`, `v₁ = u`, `v_{m+1} = g v_m - v_{m-1}` (`halfTurnChain`), with

  `v_m = a_m u - a_{m-1} w`, `a = u_g` the Kronecker chain numbers (`halfTurnChain_eq`),

every `v_m` a root of positive rank with `⟨v_m, v_{m+1}⟩ = -g` (`halfTurnChain_isRoot`,
`pairing_halfTurnChain_succ`, `r_pos_halfTurnChain`), and for every root `t` of positive rank
`-⟨v_m, t⟩ = a_m (-⟨u, t⟩) - a_{m-1} (-⟨w, t⟩) > 0` (`neg_pairing_halfTurnChain`).

The positivity rests on one sign: a class `v` with `⟨v, v⟩ < 0` pairs with every class of
nonpositive square and positive rank with the sign `-sign(r(v))` (`sign_pairing_eq_neg_sign_r`),
since the negative cone has the two components `r > 0` and `r < 0` (Lemma 3.2 of
Bayer–Bridgeland, arXiv:1310.8266, which is `pairing_neg_of_rank_pos`). For two such classes
`u`, `u'` the products `⟨v, u⟩⟨v, u'⟩` are positive (`pairing_mul_pairing_pos`).
-/

namespace MukaiVector

/-! ### One sign for a timelike class -/

section Real

variable {d : ℝ}

/-- A class of negative square and negative rank pairs positively with every class of nonpositive
square and positive rank. -/
theorem pairing_pos_of_rank_neg (hd : 0 < d) {v u : MukaiVector ℝ} (hv : pairing d v v < 0)
    (hu : pairing d u u ≤ 0) (hvr : v.r < 0) (hur : 0 < u.r) : 0 < pairing d v u := by
  have h := pairing_neg_of_rank_pos hd (v := -v) (w := u)
    (by rw [pairing_neg_left, pairing_neg_right, neg_neg]; exact hv) hu (by simpa using hvr) hur
  rw [pairing_neg_left] at h
  linarith

/-- For a class `v` of negative square and a class `u` of nonpositive square and positive rank,
`r(v) > 0` exactly when `⟨v, u⟩ < 0`. -/
theorem r_pos_iff_pairing_neg (hd : 0 < d) {v u : MukaiVector ℝ} (hv : pairing d v v < 0)
    (hu : pairing d u u ≤ 0) (hur : 0 < u.r) : 0 < v.r ↔ pairing d v u < 0 := by
  refine ⟨fun hvr => pairing_neg_of_rank_pos hd hv hu hvr hur, fun h => ?_⟩
  rcases lt_trichotomy v.r 0 with hvr | hvr | hvr
  · linarith [pairing_pos_of_rank_neg hd hv hu hvr hur]
  · exact absurd hvr (r_ne_zero_of_pairing_self_neg hd.le hv)
  · exact hvr

/-- **One sign for a timelike class.** If `⟨v, v⟩ < 0`, then for every class `u` of nonpositive
square and positive rank (every root of positive rank, for instance) the sign of `⟨v, u⟩` is
`-sign(r(v))`. -/
theorem sign_pairing_eq_neg_sign_r (hd : 0 < d) {v u : MukaiVector ℝ} (hv : pairing d v v < 0)
    (hu : pairing d u u ≤ 0) (hur : 0 < u.r) :
    SignType.sign (pairing d v u) = -SignType.sign v.r := by
  rcases lt_trichotomy v.r 0 with hvr | hvr | hvr
  · rw [sign_pos (pairing_pos_of_rank_neg hd hv hu hvr hur), sign_neg hvr, neg_neg]
  · exact absurd hvr (r_ne_zero_of_pairing_self_neg hd.le hv)
  · rw [sign_neg (pairing_neg_of_rank_pos hd hv hu hvr hur), sign_pos hvr]

/-- For a class `v` of negative square and two classes `u`, `u'` of nonpositive square and positive
rank, `⟨v, u⟩⟨v, u'⟩ > 0`. -/
theorem pairing_mul_pairing_pos (hd : 0 < d) {v u u' : MukaiVector ℝ} (hv : pairing d v v < 0)
    (hu : pairing d u u ≤ 0) (hur : 0 < u.r) (hu' : pairing d u' u' ≤ 0) (hur' : 0 < u'.r) :
    0 < pairing d v u * pairing d v u' := by
  rcases lt_trichotomy v.r 0 with hvr | hvr | hvr
  · exact mul_pos (pairing_pos_of_rank_neg hd hv hu hvr hur)
      (pairing_pos_of_rank_neg hd hv hu' hvr hur')
  · exact absurd hvr (r_ne_zero_of_pairing_self_neg hd.le hv)
  · exact mul_pos_of_neg_of_neg (pairing_neg_of_rank_pos hd hv hu hvr hur)
      (pairing_neg_of_rank_pos hd hv hu' hvr hur')

end Real

/-! ### The half-turn identity -/

section CommRing

variable {R : Type*} [CommRing R]

/-- **The half-turn identity.** `-s_u(w) = g u - w` with `g = -⟨u, w⟩`. -/
theorem neg_reflect_eq_halfTurn (d : R) (u w : MukaiVector R) :
    -BilinearForm.reflect (mukaiForm d) u w = (-pairing d u w) • u - w := by
  rw [bilinearFormReflect_apply, neg_add, neg_smul, pairing_comm]
  abel

/-- The class `g u - w`, `g = -⟨u, w⟩`, of two roots is a root. -/
theorem isRoot_halfTurn {d : R} {u w : MukaiVector R} (hu : IsRoot d u) (hw : IsRoot d w) :
    IsRoot d ((-pairing d u w) • u - w) := by
  unfold IsRoot at hu hw ⊢
  simp only [sub_eq_add_neg, pairing_add_left, pairing_add_right, pairing_smul_left,
    pairing_smul_right, pairing_neg_left, pairing_neg_right, hu, hw, pairing_comm d w u]
  ring

/-- The chain of a pair of classes: `v₀ = w`, `v₁ = u`, `v_{m+2} = g v_{m+1} - v_m`. -/
def halfTurnChain (g : R) (u w : MukaiVector R) : ℕ → MukaiVector R
  | 0 => w
  | 1 => u
  | (m + 2) => g • halfTurnChain g u w (m + 1) - halfTurnChain g u w m

@[simp] lemma halfTurnChain_zero (g : R) (u w : MukaiVector R) : halfTurnChain g u w 0 = w := rfl

@[simp] lemma halfTurnChain_one (g : R) (u w : MukaiVector R) : halfTurnChain g u w 1 = u := rfl

lemma halfTurnChain_add_two (g : R) (u w : MukaiVector R) (m : ℕ) :
    halfTurnChain g u w (m + 2) = g • halfTurnChain g u w (m + 1) - halfTurnChain g u w m := rfl

open Quiver.Kronecker in
/-- **The class of the chain.** `v_m = a_m u - a_{m-1} w` with `a = u_g` the Kronecker chain
numbers, `a₀ = 0`, `a₁ = 1`, `a_{m+1} = g a_m - a_{m-1}`. -/
theorem halfTurnChain_eq (g : ℤ) (u w : MukaiVector R) (m : ℕ) :
    halfTurnChain (g : R) u w m = ((Quiver.Kronecker.u g m : ℤ) : R) • u -
      ((Quiver.Kronecker.u g ((m : ℤ) - 1) : ℤ) : R) • w := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    match m, ih with
    | 0, _ => ext <;> simp [show Quiver.Kronecker.u g (-1) = -1 by
        rw [u_neg, u_one]]
    | 1, _ => ext <;> simp
    | m + 2, ih =>
      rw [halfTurnChain_add_two, ih m (by omega), ih (m + 1) (by omega)]
      have h1 := u_add_one g ((m : ℤ) + 1)
      have h0 := u_add_one g (m : ℤ)
      rw [add_sub_cancel_right] at h1
      push_cast
      simp only [add_sub_cancel_right, show (m : ℤ) + 2 = m + 1 + 1 by ring, h1, h0]
      ext <;> simp <;> ring

/-- Along the chain of two roots with `⟨u, w⟩ = -g` every class is a root and consecutive classes
pair to `-g`. -/
theorem halfTurnChain_isRoot {d g : R} {u w : MukaiVector R} (hu : IsRoot d u) (hw : IsRoot d w)
    (huw : pairing d u w = -g) (m : ℕ) :
    IsRoot d (halfTurnChain g u w m) ∧ IsRoot d (halfTurnChain g u w (m + 1)) ∧
      pairing d (halfTurnChain g u w m) (halfTurnChain g u w (m + 1)) = -g := by
  induction m with
  | zero => exact ⟨hw, hu, by rw [halfTurnChain_zero, halfTurnChain_one, pairing_comm, huw]⟩
  | succ m ih =>
    obtain ⟨h0, h1, h01⟩ := ih
    refine ⟨h1, ?_, ?_⟩
    · unfold IsRoot at h0 h1 ⊢
      rw [halfTurnChain_add_two]
      have h10 : pairing d (halfTurnChain g u w (m + 1)) (halfTurnChain g u w m) = -g := by
        rw [pairing_comm]; exact h01
      simp only [sub_eq_add_neg, pairing_add_left, pairing_add_right, pairing_smul_left,
        pairing_smul_right, pairing_neg_left, pairing_neg_right, h0, h1, h01, h10]
      ring
    · rw [halfTurnChain_add_two]
      simp only [sub_eq_add_neg, pairing_add_right, pairing_smul_right, pairing_neg_right]
      rw [show pairing d (halfTurnChain g u w (m + 1)) (halfTurnChain g u w (m + 1)) = -2 from h1,
        pairing_comm, h01]
      ring

/-- Consecutive classes of the chain pair to `-g`. -/
theorem pairing_halfTurnChain_succ {d g : R} {u w : MukaiVector R} (hu : IsRoot d u)
    (hw : IsRoot d w) (huw : pairing d u w = -g) (m : ℕ) :
    pairing d (halfTurnChain g u w m) (halfTurnChain g u w (m + 1)) = -g :=
  (halfTurnChain_isRoot hu hw huw m).2.2

/-- The pairing of a class of the chain with any class `t`:
`-⟨v_m, t⟩ = a_m (-⟨u, t⟩) - a_{m-1} (-⟨w, t⟩)`. -/
theorem neg_pairing_halfTurnChain_eq (d : R) (g : ℤ) (u w t : MukaiVector R) (m : ℕ) :
    -pairing d (halfTurnChain (g : R) u w m) t =
      ((Quiver.Kronecker.u g m : ℤ) : R) * -pairing d u t -
        ((Quiver.Kronecker.u g ((m : ℤ) - 1) : ℤ) : R) * -pairing d w t := by
  rw [halfTurnChain_eq, sub_eq_add_neg, pairing_add_left, pairing_neg_left, pairing_smul_left,
    pairing_smul_left]
  ring

end CommRing

/-! ### Positivity of the rank along the chain -/

variable {d : ℤ}

/-- Two roots of positive rank pair negatively: `g = -⟨u, w⟩ > 0`. -/
theorem neg_pairing_pos (hd : 0 < d) {u w : MukaiVector ℤ} (hu : IsRoot d u) (hw : IsRoot d w)
    (hur : 0 < u.r) (hwr : 0 < w.r) : 0 < -pairing d u w := by
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have h := pairing_neg_of_rank_pos hd' (v := u.toReal) (w := w.toReal)
    (by rw [isRoot_toReal.mpr hu]; norm_num) (by rw [isRoot_toReal.mpr hw]; norm_num)
    (by simpa using hur) (by simpa using hwr)
  rw [pairing_toReal] at h
  have : pairing d u w < 0 := by exact_mod_cast h
  linarith

/-- A root `v` with `⟨u, v⟩ < 0` for a root `u` of positive rank has positive rank. -/
theorem r_pos_of_pairing_neg (hd : 0 < d) {u v : MukaiVector ℤ} (hu : IsRoot d u)
    (hv : IsRoot d v) (hur : 0 < u.r) (h : pairing d u v < 0) : 0 < v.r := by
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have key := (r_pos_iff_pairing_neg hd' (v := v.toReal) (u := u.toReal)
    (by rw [isRoot_toReal.mpr hv]; norm_num) (by rw [isRoot_toReal.mpr hu]; norm_num)
    (by simpa using hur)).mpr (by rw [pairing_toReal, pairing_comm]; exact_mod_cast h)
  simpa using key

/-- **The half-turn root has positive rank.** For roots `u`, `w` of positive rank, `g u - w`
with `g = -⟨u, w⟩` is a root of positive rank: the positive root of the class `s_u(w)`. -/
theorem r_pos_halfTurn (hd : 0 < d) {u w : MukaiVector ℤ} (hu : IsRoot d u) (hw : IsRoot d w)
    (hur : 0 < u.r) (hwr : 0 < w.r) : 0 < ((-pairing d u w) • u - w).r := by
  refine r_pos_of_pairing_neg hd hu (isRoot_halfTurn hu hw) hur ?_
  have := neg_pairing_pos hd hu hw hur hwr
  simp only [sub_eq_add_neg, pairing_add_right, pairing_smul_right, pairing_neg_right]
  rw [show pairing d u u = -2 from hu]
  nlinarith

/-- **Every class of the chain is a root of positive rank.** For roots `u`, `w` of positive rank
and `g = -⟨u, w⟩`. -/
theorem r_pos_halfTurnChain (hd : 0 < d) {u w : MukaiVector ℤ} (hu : IsRoot d u)
    (hw : IsRoot d w) (hur : 0 < u.r) (hwr : 0 < w.r) (m : ℕ) :
    0 < (halfTurnChain (-pairing d u w) u w m).r := by
  set g := -pairing d u w with hg
  have hg0 : 0 < g := neg_pairing_pos hd hu hw hur hwr
  have huw : pairing d u w = -g := by rw [hg, neg_neg]
  have key : ∀ m, 0 < (halfTurnChain g u w m).r ∧ 0 < (halfTurnChain g u w (m + 1)).r := by
    intro m
    induction m with
    | zero => exact ⟨hwr, hur⟩
    | succ m ih =>
      refine ⟨ih.2, ?_⟩
      obtain ⟨_, h1, _⟩ := halfTurnChain_isRoot hu hw huw m
      obtain ⟨_, h2, h12⟩ := halfTurnChain_isRoot hu hw huw (m + 1)
      exact r_pos_of_pairing_neg hd h1 h2 ih.2 (by rw [h12]; linarith)
  exact (key m).1

/-- **The Euler count along the chain.** For roots `u`, `w`, `t` of positive rank and
`g = -⟨u, w⟩`, `-⟨v_m, t⟩ = a_m (-⟨u, t⟩) - a_{m-1} (-⟨w, t⟩)` is positive. -/
theorem neg_pairing_halfTurnChain (hd : 0 < d) {u w t : MukaiVector ℤ} (hu : IsRoot d u)
    (hw : IsRoot d w) (ht : IsRoot d t) (hur : 0 < u.r) (hwr : 0 < w.r) (htr : 0 < t.r) (m : ℕ) :
    -pairing d (halfTurnChain (-pairing d u w) u w m) t =
        Quiver.Kronecker.u (-pairing d u w) m * -pairing d u t -
          Quiver.Kronecker.u (-pairing d u w) ((m : ℤ) - 1) * -pairing d w t ∧
      0 < -pairing d (halfTurnChain (-pairing d u w) u w m) t := by
  refine ⟨by simpa using neg_pairing_halfTurnChain_eq d (-pairing d u w) u w t m, ?_⟩
  have huw : pairing d u w = -(-pairing d u w) := by rw [neg_neg]
  exact neg_pairing_pos hd (halfTurnChain_isRoot hu hw huw m).1 ht
    (r_pos_halfTurnChain hd hu hw hur hwr m) htr

end MukaiVector
