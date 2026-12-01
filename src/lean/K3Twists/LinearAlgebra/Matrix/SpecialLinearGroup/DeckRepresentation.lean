/-
Copyright (c) 2026 Chris Dare. All rights reserved.
Released under the MIT license.
-/
import Mathlib.GroupTheory.FreeGroup.Reduce
import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The deck representation of the three twists of a double plane

Let `X → ℙ²` be a double plane, `L = 𝒪_X(1)` and `T_i` the spherical twist along `L^i`,
`i = 0, 1, 2`. With the covering involution the alternating sums `χ⁻` of the parity-graded `Ext`
groups become determinants of integer vectors; this file is the integer-matrix side of that
statement, from Mathlib alone.

Put `v_i = (1, 3i)` and `ρ(T_i) v = v - det(v_i, v) v_i`, so that
`ρ(T_i) = !![1 + 3i, -1; 9i², 1 - 3i]` (`DoublePlaneDeck.genMatrix_mulVec`), and let
`DoublePlaneDeck.rep : FreeGroup (Fin 3) →* SL(2, ℤ)` be the resulting representation. Then
`ρ(T₀T₁T₂) = !![1, 0; -9, 1]` (`DoublePlaneDeck.coe_rep_D`).

## Ping-pong

The slope of a vector `(r, d)` is `d/r`. The six open intervals

  `I₀⁺ = (-∞, 0)`, `I₀⁻ = (0, 1)`, `I₁⁺ = (1, 3)`, `I₁⁻ = (3, 5)`, `I₂⁺ = (5, 6)`, `I₂⁻ = (6, ∞)`

are disjoint; `I_a⁺` is the interval of the letter `T_a` and `I_a⁻` that of `T_a⁻¹`. Each letter
maps the complement of the closure of the interval of its inverse onto its own interval. The
letters are parabolic, and their fixed points `0, 3, 6` are endpoints of the intervals, so the
ping-pong cannot run on the whole circle. Here it runs on integer vectors through the quadratic
forms `DoublePlaneDeck.ivl`: `ivl l w < 0` says that `w` has a finite slope in the interval of `l`
(`DoublePlaneDeck.ivl_neg_iff`), and a letter changes the form of its inverse into minus its own
(`DoublePlaneDeck.ivl_letter_mulVec`). No slope is ever evaluated at a fixed point.

* `DoublePlaneDeck.slope_rep_mk_mem`: for a reduced word `g = l₁ ⋯ l_r`, `r ≥ 1`, that does not end
  at `c`, the slope of `ρ(g) v_c` lies in the interval of `l₁`.
* `DoublePlaneDeck.rep_injective`: `ρ` is faithful on the free group.
* `DoublePlaneDeck.slope_rep_mk_mem_smallInterval`: if moreover the word has no turn along `D`
  (no `T_a T_{a+1}` and no `T_{a+1}⁻¹ T_a⁻¹`), the slope lies in the smaller closed intervals
  `[-3/2, 0]`, `[0, 6/7]`, `[3/2, 3]`, `[3, 9/2]`, `[36/7, 6]`, `[6, 15/2]`.

## Other coordinates and the cusps

* `DoublePlaneDeck.deckMatrix i e = !![1 + 3ei, -3e; 3ei², 1 - 3ei]` is the matrix of `T_i^e` on
  the vectors `(r, c)` with `χ⁻(L^j, E) = 3(c - jr)`; it is `ρ(T_i^e)` conjugated by `diag(1, 3)`
  (`DoublePlaneDeck.rep_mul_diagThree`), and `DoublePlaneDeck.deckRep` is faithful too
  (`DoublePlaneDeck.deckRep_injective`). The words `T₂T₁T₀` and `T₂T₁T₀⁻¹` have traces `-106` and
  `92`.
* With `u = !![1, 0; 1, 1]` the matrix of `⊗L` and `N₀ = deckMatrix 0 1` that of `T_𝒪`,
  `N(Θ) = u N₀` has order three (`DoublePlaneDeck.theta_pow_three`),
  `u^m N₀ u^{-m} = deckMatrix m 1` (`DoublePlaneDeck.cuspU_zpow_conj`) and `N(D) = u⁻³`
  (`DoublePlaneDeck.deckRep_D`).
-/

open Matrix
open scoped MatrixGroups

namespace DoublePlaneDeck

/-- The matrix of `v ↦ v - det(v_i, v) v_i` with `v_i = (1, 3i)`. -/
def genMatrix (i : ℤ) : Matrix (Fin 2) (Fin 2) ℤ := !![1 + 3 * i, -1; 9 * i ^ 2, 1 - 3 * i]

lemma det_genMatrix (i : ℤ) : (genMatrix i).det = 1 := by
  simp [genMatrix, det_fin_two]; ring

/-- `ρ(T_i)`. -/
def gen (i : ℤ) : SL(2, ℤ) := ⟨genMatrix i, det_genMatrix i⟩

/-- The deck representation. -/
def rep : FreeGroup (Fin 3) →* SL(2, ℤ) := FreeGroup.lift fun i => gen i

/-- The matrix of a letter `(i, true) = T_i` or `(i, false) = T_i⁻¹`. -/
def letter (l : Fin 3 × Bool) : SL(2, ℤ) := cond l.2 (gen l.1) (gen l.1)⁻¹

/-- The six interval forms: `ivl l w < 0` iff `w` has a finite slope in the interval of the letter
`l = (a, true)` (for `T_a`) or `l = (a, false)` (for `T_a⁻¹`). -/
def ivl : Fin 3 × Bool → (Fin 2 → ℤ) → ℤ
  | (0, true), w => w 0 * w 1
  | (0, false), w => w 1 * (w 1 - w 0)
  | (1, true), w => (w 1 - w 0) * (w 1 - 3 * w 0)
  | (1, false), w => (w 1 - 3 * w 0) * (w 1 - 5 * w 0)
  | (2, true), w => (w 1 - 5 * w 0) * (w 1 - 6 * w 0)
  | (2, false), w => w 0 * (6 * w 0 - w 1)

/-- The inverse of `genMatrix i`. -/
def genInvMatrix (i : ℤ) : Matrix (Fin 2) (Fin 2) ℤ := !![1 - 3 * i, 1; -(9 * i ^ 2), 1 + 3 * i]

lemma coe_gen (i : ℤ) : (gen i : Matrix (Fin 2) (Fin 2) ℤ) = genMatrix i := rfl

lemma coe_gen_inv (i : ℤ) : ((gen i)⁻¹ : SL(2, ℤ)) = genInvMatrix i := by
  rw [SpecialLinearGroup.coe_inv, coe_gen, genMatrix, adjugate_fin_two_of, genInvMatrix]
  ext a b; fin_cases a <;> fin_cases b <;> simp

lemma coe_letter_true (i : Fin 3) :
    (letter (i, true) : Matrix (Fin 2) (Fin 2) ℤ) = genMatrix i := rfl

lemma coe_letter_false (i : Fin 3) :
    (letter (i, false) : Matrix (Fin 2) (Fin 2) ℤ) = genInvMatrix i := coe_gen_inv _

lemma ivl_letter_mulVec (l : Fin 3 × Bool) (w : Fin 2 → ℤ) :
    ivl l ((letter l : Matrix (Fin 2) (Fin 2) ℤ) *ᵥ w) = -ivl (l.1, !l.2) w := by
  rcases l with ⟨i, b⟩
  fin_cases i <;> cases b <;>
    simp [ivl, coe_letter_true, coe_letter_false, genMatrix, genInvMatrix, mulVec, dotProduct,
      Fin.sum_univ_two] <;> ring

lemma ivl_pos_of_neg {l l' : Fin 3 × Bool} (h : l ≠ l') {w : Fin 2 → ℤ} (hw : ivl l w < 0) :
    0 < ivl l' w := by
  rcases l with ⟨i, b⟩
  rcases l' with ⟨i', b'⟩
  fin_cases i <;> cases b <;> fin_cases i' <;> cases b' <;> simp only [ivl] at hw ⊢ <;>
    simp at h <;> rcases mul_neg_iff.1 hw with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> nlinarith


lemma ivl_letter_inv_pos_of_neg {l l' : Fin 3 × Bool} (h : l.1 = l'.1 → l.2 = l'.2)
    {w : Fin 2 → ℤ} (hw : ivl l' w < 0) : 0 < ivl (l.1, !l.2) w := by
  refine ivl_pos_of_neg (l := l') ?_ hw
  rintro rfl
  cases l with | mk i b => cases b <;> simp at h

/-- `v_c = (1, 3c)`. -/
def vc (c : ℤ) : Fin 2 → ℤ := ![1, 3 * c]

lemma ivl_vc_nonneg (l : Fin 3 × Bool) (c : Fin 3) : 0 ≤ ivl l (vc c) := by
  rcases l with ⟨i, b⟩
  fin_cases i <;> cases b <;> fin_cases c <;> simp [ivl, vc]

lemma ivl_vc_pos {l : Fin 3 × Bool} {c : Fin 3} (h : l.1 ≠ c) : 0 < ivl l (vc c) := by
  rcases l with ⟨i, b⟩
  fin_cases i <;> cases b <;> fin_cases c <;> simp_all [ivl, vc]

lemma rep_mk_cons (l : Fin 3 × Bool) (L : List (Fin 3 × Bool)) :
    rep (FreeGroup.mk (l :: L)) = letter l * rep (FreeGroup.mk L) := by
  simp only [rep, FreeGroup.lift_mk, List.map_cons, List.prod_cons, letter]

lemma rep_mk_nil : rep (FreeGroup.mk []) = 1 := by
  simp [rep, FreeGroup.lift_mk]

/-- **Ping-pong.** The form of the first letter is negative on `ρ(g) v_c` for a reduced word that
does not end at `c`. -/
theorem ivl_rep_mk_neg (c : Fin 3) :
    ∀ (L : List (Fin 3 × Bool)) (l : Fin 3 × Bool), FreeGroup.IsReduced (l :: L) →
      ((l :: L).getLast (List.cons_ne_nil _ _)).1 ≠ c →
      ivl l ((rep (FreeGroup.mk (l :: L)) : Matrix (Fin 2) (Fin 2) ℤ) *ᵥ vc c) < 0
  | [], l, _, hc => by
    rw [rep_mk_cons, rep_mk_nil, mul_one, ivl_letter_mulVec]
    exact neg_neg_of_pos (ivl_vc_pos (l := (l.1, !l.2)) (by simpa using hc))
  | l' :: L, l, hred, hc => by
    rw [FreeGroup.isReduced_cons_cons] at hred
    have ih := ivl_rep_mk_neg c L l' hred.2 (by simpa using hc)
    rw [rep_mk_cons, SpecialLinearGroup.coe_mul, ← mulVec_mulVec, ivl_letter_mulVec]
    exact neg_neg_of_pos (ivl_letter_inv_pos_of_neg hred.1 ih)

/-- **The deck representation is faithful.** -/
theorem rep_injective : Function.Injective rep := by
  rw [injective_iff_map_eq_one]
  intro g hg
  by_contra hne
  obtain ⟨l, L, hL⟩ : ∃ l L, g.toWord = l :: L := by
    rcases h : g.toWord with _ | ⟨l, L⟩
    · exact absurd (FreeGroup.toWord_eq_nil_iff.1 h) hne
    · exact ⟨l, L, rfl⟩
  set c : Fin 3 := ((l :: L).getLast (List.cons_ne_nil _ _)).1 + 1
  have hc : ((l :: L).getLast (List.cons_ne_nil _ _)).1 ≠ c := by
    intro h
    have := congrArg (· - ((l :: L).getLast (List.cons_ne_nil _ _)).1) h
    simp only [c, sub_self, add_sub_cancel_left] at this
    exact absurd this (by decide)
  have hred : FreeGroup.IsReduced (l :: L) := hL ▸ FreeGroup.isReduced_toWord
  have key := ivl_rep_mk_neg c L l hred hc
  rw [← hL, FreeGroup.mk_toWord, hg] at key
  simp only [SpecialLinearGroup.coe_one, one_mulVec] at key
  exact absurd (ivl_vc_nonneg l c) (not_le.2 key)


/-! ### Slopes -/

/-- The six open intervals of slopes. -/
def slopeInterval : Fin 3 × Bool → Set ℚ
  | (0, true) => Set.Iio 0
  | (0, false) => Set.Ioo 0 1
  | (1, true) => Set.Ioo 1 3
  | (1, false) => Set.Ioo 3 5
  | (2, true) => Set.Ioo 5 6
  | (2, false) => Set.Ioi 6

lemma ivl_nonneg_of_eq_zero (l : Fin 3 × Bool) {w : Fin 2 → ℤ} (h : w 0 = 0) : 0 ≤ ivl l w := by
  rcases l with ⟨i, b⟩
  fin_cases i <;> cases b <;> simp [ivl, h] <;> nlinarith [sq_nonneg (w 1)]

private lemma mul_sq_neg_iff {x c : ℚ} (hc : 0 < c) : x * c < 0 ↔ x < 0 :=
  ⟨fun h => by nlinarith, fun h => by nlinarith⟩

private lemma quad_neg_iff {p q μ : ℚ} (hpq : p < q) : (μ - p) * (μ - q) < 0 ↔ p < μ ∧ μ < q := by
  constructor
  · intro h
    rcases mul_neg_iff.1 h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> constructor <;> linarith
  · rintro ⟨h1, h2⟩
    exact mul_neg_of_pos_of_neg (by linarith) (by linarith)

/-- `ivl l w < 0` iff `w` has a finite slope in the interval of `l`. -/
theorem ivl_neg_iff (l : Fin 3 × Bool) (w : Fin 2 → ℤ) :
    ivl l w < 0 ↔ w 0 ≠ 0 ∧ (w 1 : ℚ) / w 0 ∈ slopeInterval l := by
  by_cases h0 : w 0 = 0
  · simp only [h0, ne_eq, not_true_eq_false, false_and, iff_false, not_lt]
    exact ivl_nonneg_of_eq_zero l h0
  have hq : (w 0 : ℚ) ≠ 0 := by exact_mod_cast h0
  have hsq : (0 : ℚ) < (w 0 : ℚ) ^ 2 := by positivity
  set μ : ℚ := (w 1 : ℚ) / w 0 with hμ
  have h1 : (w 1 : ℚ) = μ * w 0 := by rw [hμ, div_mul_cancel₀ _ hq]
  rw [← Int.cast_lt (R := ℚ), Int.cast_zero]
  simp only [h0, ne_eq, not_false_eq_true, true_and]
  rcases l with ⟨i, b⟩
  fin_cases i <;> cases b <;> simp only [ivl, slopeInterval, Int.cast_mul, Int.cast_sub,
    Int.cast_ofNat, Set.mem_Iio, Set.mem_Ioo, Set.mem_Ioi] <;> rw [h1]
  · rw [show μ * w 0 * (μ * w 0 - w 0) = (μ - 0) * (μ - 1) * (w 0) ^ 2 by ring,
      mul_sq_neg_iff hsq, quad_neg_iff (by norm_num)]
  · rw [show (w 0 : ℚ) * (μ * w 0) = μ * (w 0) ^ 2 by ring, mul_sq_neg_iff hsq]
  · rw [show (μ * w 0 - 3 * w 0) * (μ * w 0 - 5 * w 0) = (μ - 3) * (μ - 5) * (w 0) ^ 2 by ring,
      mul_sq_neg_iff hsq, quad_neg_iff (by norm_num)]
  · rw [show (μ * w 0 - w 0) * (μ * w 0 - 3 * w 0) = (μ - 1) * (μ - 3) * (w 0) ^ 2 by ring,
      mul_sq_neg_iff hsq, quad_neg_iff (by norm_num)]
  · rw [show (w 0 : ℚ) * (6 * w 0 - μ * w 0) = (6 - μ) * (w 0) ^ 2 by ring, mul_sq_neg_iff hsq]
    constructor <;> intro h <;> linarith
  · rw [show (μ * w 0 - 5 * w 0) * (μ * w 0 - 6 * w 0) = (μ - 5) * (μ - 6) * (w 0) ^ 2 by ring,
      mul_sq_neg_iff hsq, quad_neg_iff (by norm_num)]


/-- **Positions.** For a reduced word `g = l₁ ⋯ l_r`, `r ≥ 1`, that does not end at `c`, the
slope of `ρ(g) v_c` lies in the interval of `l₁`. -/
theorem slope_rep_mk_mem (c : Fin 3) (l : Fin 3 × Bool) (L : List (Fin 3 × Bool))
    (hred : FreeGroup.IsReduced (l :: L)) (hc : ((l :: L).getLast (List.cons_ne_nil _ _)).1 ≠ c) :
    let w := (rep (FreeGroup.mk (l :: L)) : Matrix (Fin 2) (Fin 2) ℤ) *ᵥ vc c
    w 0 ≠ 0 ∧ (w 1 : ℚ) / w 0 ∈ slopeInterval l :=
  (ivl_neg_iff _ _).1 (ivl_rep_mk_neg c L l hred hc)

/-! ### Words without a turn along `D` -/

/-- `l l'` is a turn along `D = T₀T₁T₂`: `T_a T_{a+1}` or `T_{a+1}⁻¹ T_a⁻¹`. -/
def IsTurn (l l' : Fin 3 × Bool) : Prop :=
  (l.2 = true ∧ l'.2 = true ∧ l'.1 = l.1 + 1) ∨ (l.2 = false ∧ l'.2 = false ∧ l.1 = l'.1 + 1)

instance : DecidableRel IsTurn := fun _ _ => by unfold IsTurn; infer_instance

/-- The six closed intervals of the second step: `smallForm l w ≤ 0` says that the slope of `w`
lies in `[-3/2, 0]`, `[0, 6/7]`, `[3/2, 3]`, `[3, 9/2]`, `[36/7, 6]` or `[6, 15/2]`. -/
def smallForm : Fin 3 × Bool → (Fin 2 → ℤ) → ℤ
  | (0, true), w => (2 * w 1 + 3 * w 0) * w 1
  | (0, false), w => w 1 * (7 * w 1 - 6 * w 0)
  | (1, true), w => (2 * w 1 - 3 * w 0) * (w 1 - 3 * w 0)
  | (1, false), w => (w 1 - 3 * w 0) * (2 * w 1 - 9 * w 0)
  | (2, true), w => (7 * w 1 - 36 * w 0) * (w 1 - 6 * w 0)
  | (2, false), w => (w 1 - 6 * w 0) * (2 * w 1 - 15 * w 0)

/-- The closed arc that a letter maps onto its closed small interval. -/
def arcForm : Fin 3 × Bool → (Fin 2 → ℤ) → ℤ
  | (0, true), w => w 1 * (3 * w 0 - w 1)
  | (0, false), w => w 1 * (w 1 - 6 * w 0)
  | (1, true), w => (w 1 - 3 * w 0) * (6 * w 0 - w 1)
  | (1, false), w => w 1 * (3 * w 0 - w 1)
  | (2, true), w => w 1 * (w 1 - 6 * w 0)
  | (2, false), w => (w 1 - 3 * w 0) * (6 * w 0 - w 1)

lemma smallForm_letter_mulVec (l : Fin 3 × Bool) (w : Fin 2 → ℤ) :
    smallForm l ((letter l : Matrix (Fin 2) (Fin 2) ℤ) *ᵥ w) = arcForm l w := by
  rcases l with ⟨i, b⟩
  fin_cases i <;> cases b <;>
    simp only [smallForm, arcForm, coe_letter_true, coe_letter_false, genMatrix, genInvMatrix,
      mulVec, dotProduct, Fin.sum_univ_two, of_apply, cons_val', cons_val_zero, cons_val_one,
      cons_val_fin_one, empty_val', Fin.isValue] <;> push_cast <;> ring

lemma arcForm_nonpos_of_ivl_neg {l l' : Fin 3 × Bool} (h : l.1 = l'.1 → l.2 = l'.2)
    (ht : ¬ IsTurn l l') {w : Fin 2 → ℤ} (hw : ivl l' w < 0) : arcForm l w ≤ 0 := by
  rcases l with ⟨i, b⟩
  rcases l' with ⟨i', b'⟩
  fin_cases i <;> cases b <;> fin_cases i' <;> cases b' <;> simp only [ivl] at hw ⊢ <;>
    simp [IsTurn] at h ht <;> simp only [arcForm] <;>
    rcases mul_neg_iff.1 hw with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> nlinarith

lemma arcForm_vc_nonpos {l : Fin 3 × Bool} {c : Fin 3} (h : l.1 ≠ c) : arcForm l (vc c) ≤ 0 := by
  rcases l with ⟨i, b⟩
  fin_cases i <;> cases b <;> fin_cases c <;> simp_all [arcForm, vc]

/-- **Positions, second step.** For a reduced word `g = l₁ ⋯ l_r`, `r ≥ 1`, without a turn
along `D`, that does not end at `c`, the slope of `ρ(g) v_c` lies in the closed small interval of
`l₁` (and in the open interval of `l₁`, by `ivl_rep_mk_neg`). -/
theorem smallForm_rep_mk_nonpos (c : Fin 3) (l : Fin 3 × Bool) (L : List (Fin 3 × Bool))
    (hred : FreeGroup.IsReduced (l :: L)) (hturn : (l :: L).IsChain fun a b => ¬ IsTurn a b)
    (hc : ((l :: L).getLast (List.cons_ne_nil _ _)).1 ≠ c) :
    smallForm l ((rep (FreeGroup.mk (l :: L)) : Matrix (Fin 2) (Fin 2) ℤ) *ᵥ vc c) ≤ 0 := by
  rw [rep_mk_cons, SpecialLinearGroup.coe_mul, ← mulVec_mulVec, smallForm_letter_mulVec]
  rcases L with _ | ⟨l', L⟩
  · simpa [rep_mk_nil] using arcForm_vc_nonpos (by simpa using hc)
  · rw [FreeGroup.isReduced_cons_cons] at hred
    rw [List.isChain_cons_cons] at hturn
    exact arcForm_nonpos_of_ivl_neg hred.1 hturn.1
      (ivl_rep_mk_neg c L l' hred.2 (by simpa using hc))

/-- The six closed small intervals. -/
def smallInterval : Fin 3 × Bool → Set ℚ
  | (0, true) => Set.Icc (-3 / 2) 0
  | (0, false) => Set.Icc 0 (6 / 7)
  | (1, true) => Set.Icc (3 / 2) 3
  | (1, false) => Set.Icc 3 (9 / 2)
  | (2, true) => Set.Icc (36 / 7) 6
  | (2, false) => Set.Icc 6 (15 / 2)

private lemma mul_sq_nonpos_iff {x c : ℚ} (hc : 0 < c) : x * c ≤ 0 ↔ x ≤ 0 :=
  ⟨fun h => by nlinarith, fun h => by nlinarith⟩

private lemma quad_nonpos_iff {p q μ : ℚ} (hpq : p ≤ q) :
    (μ - p) * (μ - q) ≤ 0 ↔ p ≤ μ ∧ μ ≤ q := by
  constructor
  · intro h
    rcases mul_nonpos_iff.1 h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> constructor <;> linarith
  · rintro ⟨h1, h2⟩
    exact mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)

theorem smallForm_nonpos_iff (l : Fin 3 × Bool) {w : Fin 2 → ℤ} (h0 : w 0 ≠ 0) :
    smallForm l w ≤ 0 ↔ (w 1 : ℚ) / w 0 ∈ smallInterval l := by
  have hq : (w 0 : ℚ) ≠ 0 := by exact_mod_cast h0
  have hsq : (0 : ℚ) < (w 0 : ℚ) ^ 2 := by positivity
  set μ : ℚ := (w 1 : ℚ) / w 0 with hμ
  have h1 : (w 1 : ℚ) = μ * w 0 := by rw [hμ, div_mul_cancel₀ _ hq]
  rw [← Int.cast_nonpos (R := ℚ)]
  rcases l with ⟨i, b⟩
  fin_cases i <;> cases b <;> simp only [smallForm, smallInterval, Int.cast_mul, Int.cast_sub,
    Int.cast_add, Int.cast_ofNat, Set.mem_Icc] <;> rw [h1]
  · rw [show μ * w 0 * (7 * (μ * w 0) - 6 * w 0) = 7 * ((μ - 0) * (μ - 6 / 7)) * (w 0) ^ 2 by
      ring, mul_sq_nonpos_iff hsq, ← quad_nonpos_iff (by norm_num)]
    constructor <;> intro h <;> linarith
  · rw [show (2 * (μ * w 0) + 3 * w 0) * (μ * w 0) = 2 * ((μ - (-3 / 2)) * (μ - 0)) * (w 0) ^ 2
      by ring, mul_sq_nonpos_iff hsq, ← quad_nonpos_iff (by norm_num)]
    constructor <;> intro h <;> linarith
  · rw [show (μ * w 0 - 3 * w 0) * (2 * (μ * w 0) - 9 * w 0) = 2 * ((μ - 3) * (μ - 9 / 2)) *
      (w 0) ^ 2 by ring, mul_sq_nonpos_iff hsq, ← quad_nonpos_iff (by norm_num)]
    constructor <;> intro h <;> linarith
  · rw [show (2 * (μ * w 0) - 3 * w 0) * (μ * w 0 - 3 * w 0) = 2 * ((μ - 3 / 2) * (μ - 3)) *
      (w 0) ^ 2 by ring, mul_sq_nonpos_iff hsq, ← quad_nonpos_iff (by norm_num)]
    constructor <;> intro h <;> linarith
  · rw [show (μ * w 0 - 6 * w 0) * (2 * (μ * w 0) - 15 * w 0) = 2 * ((μ - 6) * (μ - 15 / 2)) *
      (w 0) ^ 2 by ring, mul_sq_nonpos_iff hsq, ← quad_nonpos_iff (by norm_num)]
    constructor <;> intro h <;> linarith
  · rw [show (7 * (μ * w 0) - 36 * w 0) * (μ * w 0 - 6 * w 0) = 7 * ((μ - 36 / 7) * (μ - 6)) *
      (w 0) ^ 2 by ring, mul_sq_nonpos_iff hsq, ← quad_nonpos_iff (by norm_num)]
    constructor <;> intro h <;> linarith

/-- **Positions, second step**, with slopes: the slope of `ρ(g) v_c` lies in the small interval
of the first letter, and in its open interval. -/
theorem slope_rep_mk_mem_smallInterval (c : Fin 3) (l : Fin 3 × Bool) (L : List (Fin 3 × Bool))
    (hred : FreeGroup.IsReduced (l :: L)) (hturn : (l :: L).IsChain fun a b => ¬ IsTurn a b)
    (hc : ((l :: L).getLast (List.cons_ne_nil _ _)).1 ≠ c) :
    let w := (rep (FreeGroup.mk (l :: L)) : Matrix (Fin 2) (Fin 2) ℤ) *ᵥ vc c
    w 0 ≠ 0 ∧ (w 1 : ℚ) / w 0 ∈ slopeInterval l ∩ smallInterval l := by
  obtain ⟨h0, hI⟩ := slope_rep_mk_mem c l L hred hc
  exact ⟨h0, hI, (smallForm_nonpos_iff l h0).1 (smallForm_rep_mk_nonpos c l L hred hturn hc)⟩


/-! ### Identities -/

/-- `ρ(T_i) v = v - det(v_i, v) v_i` with `v_i = (1, 3i)`. -/
theorem genMatrix_mulVec (i : ℤ) (v : Fin 2 → ℤ) :
    genMatrix i *ᵥ v = v - (1 * v 1 - 3 * i * v 0) • ![1, 3 * i] := by
  ext a; fin_cases a <;> simp [genMatrix, mulVec, dotProduct, Fin.sum_univ_two] <;> ring

lemma rep_of (i : Fin 3) : rep (FreeGroup.of i) = gen i := FreeGroup.lift_apply_of

/-- `ρ(T₀T₁T₂) = !![1, 0; -9, 1]`. -/
theorem coe_rep_D :
    (rep (FreeGroup.of 0 * FreeGroup.of 1 * FreeGroup.of 2) : Matrix (Fin 2) (Fin 2) ℤ) =
      !![1, 0; -9, 1] := by
  simp only [map_mul, rep_of, SpecialLinearGroup.coe_mul, coe_gen, genMatrix]
  ext a b; fin_cases a <;> fin_cases b <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

/-- The matrices `!![1 + 3ei, -3e; 3ei², 1 - 3ei]` of the letters `T_i^e`, acting on the vectors
`(r, c)` with `χ_ι(L^j, E) = 3(c - jr)`. -/
def deckMatrix (i e : ℤ) : Matrix (Fin 2) (Fin 2) ℤ :=
  !![1 + 3 * e * i, -3 * e; 3 * e * i ^ 2, 1 - 3 * e * i]

lemma det_deckMatrix (i e : ℤ) : (deckMatrix i e).det = 1 := by
  simp [deckMatrix, det_fin_two]; ring

/-- The base change `diag(1, 3)` from `(r, c)` to `(r, 3c)`. -/
def diagThree : Matrix (Fin 2) (Fin 2) ℤ := !![1, 0; 0, 3]

/-- Conjugation by `diag(1, 3)` carries `ρ(T_i)` to `deckMatrix i 1`. -/
theorem genMatrix_mul_diagThree (i : ℤ) :
    genMatrix i * diagThree = diagThree * deckMatrix i 1 := by
  ext a b; fin_cases a <;> fin_cases b <;>
    simp [genMatrix, diagThree, deckMatrix, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

theorem genInvMatrix_mul_diagThree (i : ℤ) :
    genInvMatrix i * diagThree = diagThree * deckMatrix i (-1) := by
  ext a b; fin_cases a <;> fin_cases b <;>
    simp [genInvMatrix, diagThree, deckMatrix, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

/-- `N(T_i)` as an element of `SL(2, ℤ)`. -/
def deckGen (i : ℤ) : SL(2, ℤ) := ⟨deckMatrix i 1, det_deckMatrix i 1⟩

lemma coe_deckGen (i : ℤ) : (deckGen i : Matrix (Fin 2) (Fin 2) ℤ) = deckMatrix i 1 := rfl

lemma coe_deckGen_inv (i : ℤ) : ((deckGen i)⁻¹ : SL(2, ℤ)) = deckMatrix i (-1) := by
  rw [SpecialLinearGroup.coe_inv, coe_deckGen, deckMatrix, adjugate_fin_two_of, deckMatrix]
  ext a b; fin_cases a <;> fin_cases b <;> simp
  ring

/-- The deck representation in the coordinates `(r, c)`: `T_i ↦ deckMatrix i 1`. -/
def deckRep : FreeGroup (Fin 3) →* SL(2, ℤ) := FreeGroup.lift fun i => deckGen i

lemma deckRep_of (i : Fin 3) : deckRep (FreeGroup.of i) = deckGen i := FreeGroup.lift_apply_of

/-- `ρ(g) diag(1, 3) = diag(1, 3) N(g)` for every `g`. -/
theorem rep_mul_diagThree (g : FreeGroup (Fin 3)) :
    (rep g : Matrix (Fin 2) (Fin 2) ℤ) * diagThree = diagThree * deckRep g := by
  induction g using FreeGroup.induction_on with
  | one => simp
  | of i => rw [rep_of, deckRep_of, coe_gen, coe_deckGen, genMatrix_mul_diagThree]
  | inv_of i _ =>
    rw [map_inv, map_inv, rep_of, deckRep_of, coe_gen_inv, coe_deckGen_inv,
      genInvMatrix_mul_diagThree]
  | mul x y hx hy =>
    rw [map_mul, map_mul, SpecialLinearGroup.coe_mul, SpecialLinearGroup.coe_mul, Matrix.mul_assoc,
      hy, ← Matrix.mul_assoc, hx, Matrix.mul_assoc]

/-- `N` is faithful, since `ρ` is. -/
theorem deckRep_injective : Function.Injective deckRep := by
  rw [injective_iff_map_eq_one]
  intro g hg
  apply rep_injective
  rw [map_one]
  have h := rep_mul_diagThree g
  rw [hg, SpecialLinearGroup.coe_one, Matrix.mul_one] at h
  ext a b
  have h' := congrFun (congrFun h a) b
  fin_cases a <;> fin_cases b <;> simp [diagThree, Matrix.mul_apply, Fin.sum_univ_two] at h' ⊢ <;>
    omega

/-- `N(T₂T₁T₀) = !![19, -72; 33, -125]`, of trace `-106`. -/
theorem coe_deckRep_T2T1T0 :
    (deckRep (FreeGroup.of 2 * FreeGroup.of 1 * FreeGroup.of 0) : Matrix (Fin 2) (Fin 2) ℤ) =
      !![19, -72; 33, -125] := by
  simp only [map_mul, deckRep_of, SpecialLinearGroup.coe_mul, coe_deckGen, deckMatrix]
  ext a b; fin_cases a <;> fin_cases b <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

theorem trace_deckRep_T2T1T0 :
    Matrix.trace (deckRep (FreeGroup.of 2 * FreeGroup.of 1 * FreeGroup.of 0) :
      Matrix (Fin 2) (Fin 2) ℤ) = -106 := by
  rw [coe_deckRep_T2T1T0, trace_fin_two_of]; norm_num

/-- `N(T₂T₁T₀⁻¹) = !![19, 42; 33, 73]`, of trace `92`. -/
theorem coe_deckRep_T2T1T0inv :
    (deckRep (FreeGroup.of 2 * FreeGroup.of 1 * (FreeGroup.of 0)⁻¹) :
      Matrix (Fin 2) (Fin 2) ℤ) = !![19, 42; 33, 73] := by
  simp only [map_mul, map_inv, deckRep_of, SpecialLinearGroup.coe_mul, coe_deckGen,
    coe_deckGen_inv, deckMatrix]
  ext a b; fin_cases a <;> fin_cases b <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

theorem trace_deckRep_T2T1T0inv :
    Matrix.trace (deckRep (FreeGroup.of 2 * FreeGroup.of 1 * (FreeGroup.of 0)⁻¹) :
      Matrix (Fin 2) (Fin 2) ℤ) = 92 := by
  rw [coe_deckRep_T2T1T0inv, trace_fin_two_of]; norm_num

/-! ### The cusp matrices of `⊗L` and `T_𝒪` -/

/-- `N(L) = u = !![1, 0; 1, 1]`. -/
def cuspU : SL(2, ℤ) := ⟨!![1, 0; 1, 1], by simp [det_fin_two]⟩

lemma coe_cuspU : (cuspU : Matrix (Fin 2) (Fin 2) ℤ) = !![1, 0; 1, 1] := rfl

/-- `N(Θ) = u N₀ = !![1, -3; 1, -2]` with `N₀ = N(T_𝒪) = deckMatrix 0 1`. -/
def theta : SL(2, ℤ) := cuspU * deckGen 0

lemma coe_theta : (theta : Matrix (Fin 2) (Fin 2) ℤ) = !![1, -3; 1, -2] := by
  simp only [theta, SpecialLinearGroup.coe_mul, coe_cuspU, coe_deckGen, deckMatrix]
  ext a b; fin_cases a <;> fin_cases b <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

/-- `N(Θ)` has trace `-1`, so `N(Θ)³ = 1`. -/
theorem theta_pow_three : theta ^ 3 = 1 := by
  ext a b
  simp only [pow_succ, pow_zero, one_mul, SpecialLinearGroup.coe_mul, coe_theta]
  fin_cases a <;> fin_cases b <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

lemma coe_cuspU_zpow (m : ℤ) : ((cuspU ^ m : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) =
    !![1, 0; m, 1] := by
  induction m using Int.induction_on with
  | zero => ext a b; fin_cases a <;> fin_cases b <;> simp
  | succ n ih =>
    rw [zpow_add_one, SpecialLinearGroup.coe_mul, ih]
    ext a b; fin_cases a <;> fin_cases b <;> simp [coe_cuspU, Matrix.mul_apply, Fin.sum_univ_two]
  | pred n ih =>
    rw [zpow_sub_one, SpecialLinearGroup.coe_mul, ih, SpecialLinearGroup.coe_inv]
    ext a b; fin_cases a <;> fin_cases b <;>
      simp [coe_cuspU, adjugate_fin_two_of, Matrix.mul_apply, Fin.sum_univ_two]
    ring

/-- `u^m N₀ u^{-m} = !![1 + 3m, -3; 3m², 1 - 3m]`, the deck matrix of the twist along `L^m`. -/
theorem cuspU_zpow_conj (m : ℤ) :
    cuspU ^ m * deckGen 0 * cuspU ^ (-m) = deckGen m := by
  ext a b
  simp only [SpecialLinearGroup.coe_mul, coe_cuspU_zpow, coe_deckGen, deckMatrix]
  fin_cases a <;> fin_cases b <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> ring

/-- `N(D) = N(T₀T₁T₂) = u⁻³`. -/
theorem deckRep_D :
    deckRep (FreeGroup.of 0 * FreeGroup.of 1 * FreeGroup.of 2) = cuspU ^ (-3 : ℤ) := by
  ext a b
  simp only [map_mul, deckRep_of, SpecialLinearGroup.coe_mul, coe_deckGen, coe_cuspU_zpow,
    deckMatrix]
  fin_cases a <;> fin_cases b <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

end DoublePlaneDeck
