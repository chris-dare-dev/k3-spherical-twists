/-
Copyright (c) 2026 Chris Dare. All rights reserved.
Released under the MIT license.
-/
import K3Twists.Analysis.Convex.ProjectiveCocycle
import Mathlib.GroupTheory.FreeGroup.Reduce

/-!
# The cone lemma for two twists, and the faithfulness of the count representation

Let `n ≥ 3`, `U = !![1, n; 0, 1]` and `V = !![1, 0; -n, 1]`: the matrices of two spherical twists
whose centres have `n` as total `Ext` dimension, on the counts (`Matrix.twistCountRep n`). Write a
word in `U, V` as a list of syllables `U^e`, `V^f`, `e, f ≠ 0`, with alternating letters, the first
syllable of the list acting last, and `‖M‖` for the largest absolute value of an entry
(`Matrix.maxEntry`).

The cones `C₁ = {|x| ≥ 2|y|}` and `C₂ = {|y| ≥ 2|x|}` are exchanged: `U^e` maps `{|x| ≤ |y|}`, so
`C₂`, into `C₁` and at least doubles the largest coordinate, and `V^f` does the same with the
coordinates exchanged (`Matrix.syllMatrix_mulVec_cone`). So both columns of a word lie in the
cone of its last-acting syllable, and by transposition both rows lie in a cone fixed by its
first-acting syllable. This gives:

* `Matrix.cut_le_maxEntry`, `Matrix.maxEntry_mul_le`: if `A` and `B` are non-trivial words with
  different letters at the cut, `(3/4) ‖A‖ ‖B‖ ≤ ‖AB‖ ≤ 2 ‖A‖ ‖B‖`;
* `Matrix.two_pow_le_maxEntry`: `‖N‖ ≥ 2^{syl(N)}` for every non-trivial word;
* `Matrix.maxEntry_syllMatrix`: `‖U^m‖ = ‖V^m‖ = n |m|`;
* `Matrix.twistCountRep_injective`: the count representation of the free group on two twists is
  faithful for `n ≥ 3`, by a ping-pong on the reduced words of letters with sign-refined cones.
-/

open Matrix

namespace Matrix

/-- A syllable `U^e` (`letter = false`) or `V^e` (`letter = true`) with `e ≠ 0`. -/
structure Syllable where
  /-- `false` for `U`, `true` for `V`. -/
  letter : Bool
  /-- The exponent. -/
  exp : ℤ
  exp_ne : exp ≠ 0

/-- The matrix of a syllable: `U^e = !![1, ne; 0, 1]`, `V^f = !![1, 0; -nf, 1]`. -/
noncomputable def syllMatrix (n : ℝ) (s : Syllable) : Matrix (Fin 2) (Fin 2) ℝ :=
  if s.letter then !![1, 0; -(n * s.exp), 1] else !![1, n * s.exp; 0, 1]

/-- The matrix of a word, the first syllable of the list acting last. -/
noncomputable def wordMatrix (n : ℝ) (w : List Syllable) : Matrix (Fin 2) (Fin 2) ℝ :=
  (w.map (syllMatrix n)).prod

/-- Consecutive syllables have different letters. -/
def Alternating (w : List Syllable) : Prop := w.IsChain fun a b => a.letter ≠ b.letter

/-- The largest absolute value of an entry. -/
noncomputable def maxEntry (M : Matrix (Fin 2) (Fin 2) ℝ) : ℝ :=
  max (max |M 0 0| |M 0 1|) (max |M 1 0| |M 1 1|)

/-- The larger absolute value of a coordinate. -/
noncomputable def maxAbs (v : Fin 2 → ℝ) : ℝ := max |v 0| |v 1|

/-- The cone of a letter: `C₁ = {|x| ≥ 2|y|}` for `U`, `C₂ = {|y| ≥ 2|x|}` for `V`. -/
def InCone (b : Bool) (v : Fin 2 → ℝ) : Prop :=
  if b then 2 * |v 0| ≤ |v 1| else 2 * |v 1| ≤ |v 0|

variable {n : ℝ}

lemma one_le_abs_exp (s : Syllable) : (1 : ℝ) ≤ |(s.exp : ℝ)| := by
  have := Int.one_le_abs s.exp_ne
  rw [← Int.cast_abs]; exact_mod_cast this

lemma abs_n_mul_exp (hn : 0 ≤ n) (s : Syllable) : |n * s.exp| = n * |(s.exp : ℝ)| := by
  rw [abs_mul, abs_of_nonneg hn]

/-- **The cone step.** A syllable maps the cone of the other letter into its own cone and at least
doubles the largest coordinate. -/
theorem syllMatrix_mulVec_cone (hn : 3 ≤ n) (s : Syllable) {v : Fin 2 → ℝ}
    (hv : InCone (!s.letter) v) :
    InCone s.letter (syllMatrix n s *ᵥ v) ∧ 2 * maxAbs v ≤ maxAbs (syllMatrix n s *ᵥ v) := by
  have he := one_le_abs_exp s
  have hne := abs_n_mul_exp (by linarith : (0 : ℝ) ≤ n) s
  rcases s with ⟨_ | _, e, he0⟩ <;>
    simp only [InCone, syllMatrix, maxAbs, Bool.not_false, Bool.not_true, Bool.false_eq_true,
      ↓reduceIte, mulVec, dotProduct, Fin.sum_univ_two, of_apply, cons_val', cons_val_zero,
      cons_val_one, cons_val_fin_one, empty_val', Fin.isValue, one_mul, zero_mul, add_zero,
      zero_add] at hv hne he ⊢
  · -- `U^e (x, y) = (x + ney, y)` with `2|x| ≤ |y|`
    have h1 : |n * e * v 1| = n * |(e : ℝ)| * |v 1| := by rw [abs_mul, hne]
    have h2 : n * |(e : ℝ)| * |v 1| ≤ |v 0 + n * e * v 1| + |v 0| := by
      rw [← h1]
      have := abs_add_le (v 0 + n * e * v 1) (-v 0)
      rwa [abs_neg, add_neg_cancel_comm] at this
    have h3 : 3 * |v 1| ≤ n * |(e : ℝ)| * |v 1| :=
      mul_le_mul_of_nonneg_right (by nlinarith) (abs_nonneg _)
    have h4 : 2 * |v 1| ≤ |v 0 + n * e * v 1| := by linarith [abs_nonneg (v 0)]
    refine ⟨h4, ?_⟩
    rw [max_eq_right (by linarith [abs_nonneg (v 0)] : |v 0| ≤ |v 1|)]
    exact h4.trans (le_max_left _ _)
  · -- `V^f (x, y) = (x, y - nfx)` with `2|y| ≤ |x|`
    have h1 : |-(n * e) * v 0| = n * |(e : ℝ)| * |v 0| := by rw [abs_mul, abs_neg, hne]
    have h2 : n * |(e : ℝ)| * |v 0| ≤ |-(n * e) * v 0 + v 1| + |v 1| := by
      rw [← h1]
      have := abs_add_le (-(n * e) * v 0 + v 1) (-v 1)
      rwa [abs_neg, add_neg_cancel_right] at this
    have h3 : 3 * |v 0| ≤ n * |(e : ℝ)| * |v 0| :=
      mul_le_mul_of_nonneg_right (by nlinarith) (abs_nonneg _)
    have h4 : 2 * |v 0| ≤ |-(n * e) * v 0 + v 1| := by linarith [abs_nonneg (v 1)]
    refine ⟨h4, ?_⟩
    rw [max_eq_left (by linarith [abs_nonneg (v 1)] : |v 1| ≤ |v 0|)]
    exact h4.trans (le_max_right _ _)

lemma wordMatrix_cons (s : Syllable) (w : List Syllable) :
    wordMatrix n (s :: w) = syllMatrix n s * wordMatrix n w := by
  simp [wordMatrix]

lemma wordMatrix_singleton (s : Syllable) : wordMatrix n [s] = syllMatrix n s := by
  simp [wordMatrix]

lemma wordMatrix_append (A B : List Syllable) :
    wordMatrix n (A ++ B) = wordMatrix n A * wordMatrix n B := by
  simp [wordMatrix, List.prod_append]

/-- **Columns.** For an alternating word `s :: w` and a vector `v` that the first-acting syllable
maps into its cone, the word maps `v` into the cone of `s`, multiplying the largest coordinate by
at least `2^{|w|}`. -/
theorem cone_wordMatrix (hn : 3 ≤ n) :
    ∀ (w : List Syllable) (s : Syllable), Alternating (s :: w) → ∀ v : Fin 2 → ℝ,
      InCone ((s :: w).getLast (List.cons_ne_nil _ _)).letter
        (syllMatrix n ((s :: w).getLast (List.cons_ne_nil _ _)) *ᵥ v) →
      InCone s.letter (wordMatrix n (s :: w) *ᵥ v) ∧
        2 ^ w.length * maxAbs (syllMatrix n ((s :: w).getLast (List.cons_ne_nil _ _)) *ᵥ v) ≤
          maxAbs (wordMatrix n (s :: w) *ᵥ v)
  | [], s, _, v, hv => by
    simp only [List.getLast_singleton] at hv ⊢
    rw [wordMatrix_singleton]
    exact ⟨hv, by simp⟩
  | s' :: w, s, halt, v, hv => by
    rw [Alternating, List.isChain_cons_cons] at halt
    rw [List.getLast_cons_cons] at hv ⊢
    obtain ⟨hc, hb⟩ := cone_wordMatrix hn w s' halt.2 v hv
    have hs' : s'.letter = !s.letter := by
      cases h : s.letter <;> cases h' : s'.letter <;> simp_all
    rw [hs'] at hc
    obtain ⟨hc', hb'⟩ := syllMatrix_mulVec_cone hn s hc
    rw [wordMatrix_cons, ← mulVec_mulVec]
    refine ⟨hc', ?_⟩
    rw [List.length_cons, pow_succ]
    nlinarith

/-- Both columns of a syllable lie in its cone. -/
lemma syllMatrix_col_cone (hn : 3 ≤ n) (s : Syllable) (c : Fin 2) :
    InCone s.letter (syllMatrix n s *ᵥ Pi.single c 1) := by
  have he := one_le_abs_exp s
  have hne := abs_n_mul_exp (by linarith : (0 : ℝ) ≤ n) s
  have h3 : 3 ≤ n * |(s.exp : ℝ)| := by nlinarith
  have hn0 : |n| = n := abs_of_nonneg (by linarith)
  rcases s with ⟨_ | _, e, he0⟩ <;> fin_cases c <;>
    simp [InCone, syllMatrix, abs_mul, hn0] at h3 ⊢ <;> linarith

/-- `|M i j| ≤ ‖M‖`. -/
lemma abs_le_maxEntry (M : Matrix (Fin 2) (Fin 2) ℝ) (i j : Fin 2) : |M i j| ≤ maxEntry M := by
  fin_cases i <;> fin_cases j <;> simp [maxEntry]

lemma maxAbs_col_le (M : Matrix (Fin 2) (Fin 2) ℝ) (c : Fin 2) :
    maxAbs (M *ᵥ Pi.single c 1) ≤ maxEntry M := by
  simp only [maxAbs, mulVec_single_one]
  exact max_le (abs_le_maxEntry M 0 c) (abs_le_maxEntry M 1 c)

/-- **`‖N‖ ≥ 2^{syl(N)}`** for every non-trivial alternating word. -/
theorem two_pow_le_maxEntry (hn : 3 ≤ n) (s : Syllable) (w : List Syllable)
    (halt : Alternating (s :: w)) :
    (2 : ℝ) ^ (s :: w).length ≤ maxEntry (wordMatrix n (s :: w)) := by
  set t := (s :: w).getLast (List.cons_ne_nil _ _)
  set c : Fin 2 := if t.letter then 0 else 1
  have hcone : InCone t.letter (syllMatrix n t *ᵥ Pi.single c 1) := syllMatrix_col_cone hn t c
  obtain ⟨-, hb⟩ := cone_wordMatrix hn w s halt (Pi.single c 1) hcone
  have h2 : 2 ≤ maxAbs (syllMatrix n t *ᵥ Pi.single c 1) := by
    have he := one_le_abs_exp t
    have hne := abs_n_mul_exp (by linarith : (0 : ℝ) ≤ n) t
    have h3 : 3 ≤ n * |(t.exp : ℝ)| := by nlinarith
    have hn0 : |n| = n := abs_of_nonneg (by linarith)
    simp only [c]
    rcases t with ⟨_ | _, e, he0⟩ <;>
      simp [maxAbs, syllMatrix, abs_mul, hn0] at h3 ⊢ <;> linarith
  have := maxAbs_col_le (wordMatrix n (s :: w)) c
  rw [List.length_cons, pow_succ]
  nlinarith [pow_pos (two_pos : (0 : ℝ) < 2) w.length]

/-- **`‖U^m‖ = ‖V^m‖ = n|m|`.** -/
theorem maxEntry_syllMatrix (hn : 1 ≤ n) (s : Syllable) :
    maxEntry (syllMatrix n s) = n * |(s.exp : ℝ)| := by
  have he := one_le_abs_exp s
  have hne := abs_n_mul_exp (by linarith : (0 : ℝ) ≤ n) s
  have h1 : 1 ≤ n * |(s.exp : ℝ)| := by nlinarith
  have hn0 : |n| = n := abs_of_nonneg (by linarith)
  rcases s with ⟨_ | _, e, he0⟩ <;> simp only at h1 ⊢ <;>
    refine le_antisymm ?_ ?_ <;>
    simp [maxEntry, syllMatrix, abs_mul, hn0] <;> linarith

/-! ### Rows, by transposition -/

/-- The transpose of a syllable: `(U^e)ᵀ = V^{-e}`, `(V^f)ᵀ = U^{-f}`. -/
def Syllable.flip (s : Syllable) : Syllable := ⟨!s.letter, -s.exp, neg_ne_zero.2 s.exp_ne⟩

lemma transpose_syllMatrix (s : Syllable) : (syllMatrix n s)ᵀ = syllMatrix n s.flip := by
  rcases s with ⟨_ | _, e, he0⟩ <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [syllMatrix, Syllable.flip]

lemma transpose_wordMatrix (w : List Syllable) :
    (wordMatrix n w)ᵀ = wordMatrix n (w.map Syllable.flip).reverse := by
  rw [wordMatrix, transpose_list_prod, wordMatrix, List.map_map, List.map_reverse, List.map_map]
  congr 2
  exact List.map_congr_left fun s _ => transpose_syllMatrix s

lemma alternating_flip_reverse {w : List Syllable} (h : Alternating w) :
    Alternating (w.map Syllable.flip).reverse := by
  rw [Alternating, List.isChain_reverse, List.isChain_map]
  refine h.imp fun a b hab => ?_
  simp only [Syllable.flip]
  cases ha : a.letter <;> cases hb : b.letter <;> simp_all

lemma maxEntry_eq_of_col (M : Matrix (Fin 2) (Fin 2) ℝ) {i i' : Fin 2} (hii : i ≠ i')
    (h : ∀ k, |M k i'| ≤ |M k i|) : maxEntry M = max |M 0 i| |M 1 i| := by
  have h0 := h 0
  have h1 := h 1
  fin_cases i <;> fin_cases i' <;> simp at hii h0 h1 ⊢ <;> simp only [maxEntry]
  · rw [max_eq_left h0, max_eq_left h1]
  · rw [max_eq_right h0, max_eq_right h1]

lemma maxEntry_eq_of_row (M : Matrix (Fin 2) (Fin 2) ℝ) {i i' : Fin 2} (hii : i ≠ i')
    (h : ∀ c, |M i' c| ≤ |M i c|) : maxEntry M = max |M i 0| |M i 1| := by
  have h0 := h 0
  have h1 := h 1
  fin_cases i <;> fin_cases i' <;> simp at hii h0 h1 ⊢ <;> simp only [maxEntry]
  · exact max_eq_left (max_le_max h0 h1)
  · exact max_eq_right (max_le_max h0 h1)

/-- In the cone `C₁` (`b = false`) or `C₂` (`b = true`), the larger coordinate dominates. -/
private lemma cut_aux (b : Bool) (A B : Matrix (Fin 2) (Fin 2) ℝ)
    (hA : ∀ k, InCone b fun j => A k j) (hB : ∀ c, InCone b fun i => B i c) :
    3 / 4 * maxEntry A * maxEntry B ≤ maxEntry (A * B) := by
  -- the dominant index
  set i : Fin 2 := if b then 1 else 0
  set i' : Fin 2 := if b then 0 else 1
  have hA' : ∀ k, 2 * |A k i'| ≤ |A k i| := fun k => by
    have := hA k; cases b <;> simpa [InCone, i, i'] using this
  have hB' : ∀ c, 2 * |B i' c| ≤ |B i c| := fun c => by
    have := hB c; cases b <;> simpa [InCone, i, i'] using this
  have hii : i ≠ i' := by cases b <;> simp [i, i']
  -- each entry of `AB` is at least `3/4 |A k i| |B i c|`
  have hentry : ∀ k c, 3 / 4 * (|A k i| * |B i c|) ≤ |(A * B) k c| := by
    intro k c
    have hsum : (A * B) k c = A k i * B i c + A k i' * B i' c := by
      rw [Matrix.mul_apply, Fin.sum_univ_two]
      cases b <;> simp [i, i']; ring
    rw [hsum]
    have h1 := abs_sub_abs_le_abs_sub (A k i * B i c) (-(A k i' * B i' c))
    rw [sub_neg_eq_add, abs_neg, abs_mul, abs_mul] at h1
    have h2 : |A k i'| * |B i' c| ≤ |A k i| / 2 * (|B i c| / 2) :=
      mul_le_mul (by linarith [hA' k]) (by linarith [hB' c]) (abs_nonneg _) (by positivity)
    nlinarith
  -- `‖A‖ = max_k |A k i|`, `‖B‖ = max_c |B i c|`
  have hmA : maxEntry A = max |A 0 i| |A 1 i| :=
    maxEntry_eq_of_col A hii fun k => by linarith [hA' k, abs_nonneg (A k i')]
  have hmB : maxEntry B = max |B i 0| |B i 1| :=
    maxEntry_eq_of_row B hii fun c => by linarith [hB' c, abs_nonneg (B i' c)]
  have key : ∀ k c, 3 / 4 * |A k i| * |B i c| ≤ maxEntry (A * B) := fun k c => by
    have := hentry k c
    have := abs_le_maxEntry (A * B) k c
    linarith
  rw [hmA, hmB]
  rcases le_total |A 0 i| |A 1 i| with h | h <;> rcases le_total |B i 0| |B i 1| with h' | h'
  · rw [max_eq_right h, max_eq_right h']; exact key 1 1
  · rw [max_eq_right h, max_eq_left h']; exact key 1 0
  · rw [max_eq_left h, max_eq_right h']; exact key 0 1
  · rw [max_eq_left h, max_eq_left h']; exact key 0 0

/-- The upper bound `‖AB‖ ≤ 2 ‖A‖ ‖B‖` for all `2 × 2` matrices. -/
theorem maxEntry_mul_le (A B : Matrix (Fin 2) (Fin 2) ℝ) :
    maxEntry (A * B) ≤ 2 * maxEntry A * maxEntry B := by
  have hentry : ∀ k c, |(A * B) k c| ≤ 2 * maxEntry A * maxEntry B := by
    intro k c
    rw [Matrix.mul_apply, Fin.sum_univ_two]
    have h0 := abs_le_maxEntry A k 0
    have h1 := abs_le_maxEntry A k 1
    have h0' := abs_le_maxEntry B 0 c
    have h1' := abs_le_maxEntry B 1 c
    calc |A k 0 * B 0 c + A k 1 * B 1 c| ≤ |A k 0| * |B 0 c| + |A k 1| * |B 1 c| := by
          rw [← abs_mul, ← abs_mul]; exact abs_add_le _ _
      _ ≤ maxEntry A * maxEntry B + maxEntry A * maxEntry B := by
          gcongr <;> exact (abs_nonneg _).trans (abs_le_maxEntry A 0 0)
      _ = 2 * maxEntry A * maxEntry B := by ring
  simp only [maxEntry]
  exact max_le (max_le (hentry 0 0) (hentry 0 1)) (max_le (hentry 1 0) (hentry 1 1))

/-- Both columns of a non-trivial alternating word lie in the cone of its last-acting syllable. -/
lemma col_cone (hn : 3 ≤ n) (s : Syllable) (w : List Syllable) (halt : Alternating (s :: w))
    (c : Fin 2) : InCone s.letter fun i => wordMatrix n (s :: w) i c := by
  have := (cone_wordMatrix hn w s halt (Pi.single c 1) (syllMatrix_col_cone hn _ c)).1
  rwa [mulVec_single_one] at this

/-- **The cone lemma.** Let `A`, `B` be non-trivial words such that the syllable of `B` acting last
and the syllable of `A` acting first are powers of different letters. Then
`(3/4) ‖A‖ ‖B‖ ≤ ‖AB‖ ≤ 2 ‖A‖ ‖B‖`. -/
theorem cut_le_maxEntry (hn : 3 ≤ n) {A B : List Syllable} (hA : A ≠ []) (hB : B ≠ [])
    (halt : Alternating (A ++ B)) :
    3 / 4 * maxEntry (wordMatrix n A) * maxEntry (wordMatrix n B) ≤
        maxEntry (wordMatrix n (A ++ B)) ∧
      maxEntry (wordMatrix n (A ++ B)) ≤
        2 * maxEntry (wordMatrix n A) * maxEntry (wordMatrix n B) := by
  rw [wordMatrix_append]
  refine ⟨?_, maxEntry_mul_le _ _⟩
  obtain ⟨b, B, rfl⟩ := List.exists_cons_of_ne_nil hB
  obtain ⟨A, a, rfl⟩ : ∃ A' a, A = A' ++ [a] :=
    ⟨A.dropLast, A.getLast hA, (List.dropLast_append_getLast hA).symm⟩
  rw [Alternating, List.isChain_append] at halt
  obtain ⟨hAalt, hBalt, hcut⟩ := halt
  have hab : a.letter ≠ b.letter := hcut a (by simp) b (by simp)
  -- columns of `B`
  have hBc : ∀ c, InCone b.letter fun i => wordMatrix n (b :: B) i c := col_cone hn b B hBalt
  -- rows of `A`, as columns of the transpose
  have hT : (wordMatrix n (A ++ [a]))ᵀ =
      wordMatrix n (a.flip :: (A.map Syllable.flip).reverse) := by
    rw [transpose_wordMatrix]; simp
  have hTalt : Alternating (a.flip :: (A.map Syllable.flip).reverse) := by
    have := alternating_flip_reverse (w := A ++ [a]) hAalt
    simpa using this
  have hAr : ∀ k, InCone b.letter fun j => wordMatrix n (A ++ [a]) k j := by
    intro k
    have := col_cone hn a.flip _ hTalt k
    rw [← hT] at this
    have hl : a.flip.letter = b.letter := by
      simp only [Syllable.flip]
      cases h : a.letter <;> cases h' : b.letter <;> simp_all
    rw [hl] at this
    simpa using this
  exact cut_aux b.letter _ _ hAr hBc

/-! ### Faithfulness of the count representation -/

/-- The sign-refined cones of the four letters, in squares: `U^{±1}` on `{4y² ≤ x², ±xy ≥ 0}`,
`V^{±1}` on `{4x² ≤ y², ∓xy ≥ 0}`. -/
def letterCone : Fin 2 × Bool → (Fin 2 → ℝ) → Prop
  | (0, true), v => 4 * v 1 ^ 2 ≤ v 0 ^ 2 ∧ 0 ≤ v 0 * v 1
  | (0, false), v => 4 * v 1 ^ 2 ≤ v 0 ^ 2 ∧ v 0 * v 1 ≤ 0
  | (1, true), v => 4 * v 0 ^ 2 ≤ v 1 ^ 2 ∧ v 0 * v 1 ≤ 0
  | (1, false), v => 4 * v 0 ^ 2 ≤ v 1 ^ 2 ∧ 0 ≤ v 0 * v 1

/-- The square of the dominant coordinate in the cone of a letter. -/
def domSq : Fin 2 × Bool → (Fin 2 → ℝ) → ℝ
  | (0, _), v => v 0 ^ 2
  | (1, _), v => v 1 ^ 2

/-- The count matrix of a letter. -/
def twistCountLetter (g : ℝ) (l : Fin 2 × Bool) : Matrix (Fin 2) (Fin 2) ℝ :=
  (cond l.2 (twistCountRep g (FreeGroup.of l.1)) (twistCountRep g (FreeGroup.of l.1))⁻¹ :
    GL (Fin 2) ℝ)

lemma countLetter_eq (g : ℝ) (l : Fin 2 × Bool) :
    twistCountLetter g l = match l with
      | (0, true) => !![1, g; 0, 1]
      | (0, false) => !![1, -g; 0, 1]
      | (1, true) => !![1, 0; -g, 1]
      | (1, false) => !![1, 0; g, 1] := by
  rcases l with ⟨i, b⟩
  fin_cases i <;> cases b
  · show ((twistCountRep g (FreeGroup.of 0))⁻¹ : GL (Fin 2) ℝ).val = _
    rw [twistCountRep_of_zero]
    show thurstonA (-1) g = _
    simp [thurstonA]
  · exact coe_twistCountRep_of_zero g
  · show ((twistCountRep g (FreeGroup.of 1))⁻¹ : GL (Fin 2) ℝ).val = _
    rw [← map_inv]; exact coe_twistCountRep_inv_of_one g
  · exact coe_twistCountRep_of_one g

lemma letterCone_step {g : ℝ} (hg : 3 ≤ g) {l l' : Fin 2 × Bool} (h : l.1 = l'.1 → l.2 = l'.2)
    {v : Fin 2 → ℝ} (hv : letterCone l' v) :
    letterCone l (twistCountLetter g l *ᵥ v) ∧
      domSq l' v ≤ domSq l (twistCountLetter g l *ᵥ v) := by
  rw [countLetter_eq]
  rcases l with ⟨i, b⟩
  rcases l' with ⟨i', b'⟩
  fin_cases i <;> cases b <;> fin_cases i' <;> cases b' <;> simp at h <;>
    simp only [letterCone, domSq] at hv ⊢ <;>
    simp [mulVec, dotProduct, Fin.sum_univ_two] <;>
    obtain ⟨h1, h2⟩ := hv <;>
    refine ⟨⟨?_, ?_⟩, ?_⟩ <;>
    nlinarith [sq_nonneg (2 * v 0 - v 1), sq_nonneg (2 * v 0 + v 1), sq_nonneg (2 * v 1 - v 0),
      sq_nonneg (2 * v 1 + v 0), sq_nonneg (v 0), sq_nonneg (v 1),
      mul_nonneg (by linarith : (0 : ℝ) ≤ g) (sq_nonneg (v 0)),
      mul_nonneg (by linarith : (0 : ℝ) ≤ g) (sq_nonneg (v 1))]

lemma coe_twistCountRep_mk_cons (g : ℝ) (l : Fin 2 × Bool) (L : List (Fin 2 × Bool)) :
    (twistCountRep g (FreeGroup.mk (l :: L)) : Matrix (Fin 2) (Fin 2) ℝ) =
      twistCountLetter g l * (twistCountRep g (FreeGroup.mk L) : Matrix (Fin 2) (Fin 2) ℝ) := by
  rw [twistCountRep, FreeGroup.lift_mk, List.map_cons, List.prod_cons, Units.val_mul,
    ← FreeGroup.lift_mk]
  congr 1
  rcases l with ⟨i, _ | _⟩ <;> simp [twistCountLetter, twistCountRep]

/-- The basis vector that the first-acting letter does not fix. -/
def baseVec (l : Fin 2 × Bool) : Fin 2 → ℝ := if l.1 = 0 then ![0, 1] else ![1, 0]

lemma letterCone_base {g : ℝ} (hg : 3 ≤ g) (l : Fin 2 × Bool) :
    letterCone l (twistCountLetter g l *ᵥ baseVec l) ∧
      9 ≤ domSq l (twistCountLetter g l *ᵥ baseVec l) := by
  rw [countLetter_eq]
  rcases l with ⟨i, b⟩
  fin_cases i <;> cases b <;> simp [letterCone, domSq, baseVec, mulVec, dotProduct,
    Fin.sum_univ_two] <;> refine ⟨⟨?_, ?_⟩, ?_⟩ <;> nlinarith

/-- **Ping-pong for the count representation.** -/
theorem letterCone_mk {g : ℝ} (hg : 3 ≤ g) :
    ∀ (L : List (Fin 2 × Bool)) (l : Fin 2 × Bool), FreeGroup.IsReduced (l :: L) →
      letterCone l ((twistCountRep g (FreeGroup.mk (l :: L)) : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ
          baseVec ((l :: L).getLast (List.cons_ne_nil _ _))) ∧
        9 ≤ domSq l ((twistCountRep g (FreeGroup.mk (l :: L)) : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ
          baseVec ((l :: L).getLast (List.cons_ne_nil _ _)))
  | [], l, _ => by
    rw [coe_twistCountRep_mk_cons]
    simpa [twistCountRep, FreeGroup.lift_mk] using letterCone_base hg l
  | l' :: L, l, hred => by
    rw [FreeGroup.isReduced_cons_cons] at hred
    obtain ⟨hc, hd⟩ := letterCone_mk hg L l' hred.2
    rw [List.getLast_cons_cons, coe_twistCountRep_mk_cons, ← mulVec_mulVec]
    obtain ⟨hc', hd'⟩ := letterCone_step hg hred.1 hc
    exact ⟨hc', hd.trans hd'⟩

/-- **The count representation of two twists is faithful** for `n ≥ 3`. -/
theorem twistCountRep_injective {g : ℝ} (hg : 3 ≤ g) : Function.Injective (twistCountRep g) := by
  rw [injective_iff_map_eq_one]
  intro w hw
  by_contra hne
  obtain ⟨l, L, hL⟩ : ∃ l L, w.toWord = l :: L := by
    rcases h : w.toWord with _ | ⟨l, L⟩
    · exact absurd (FreeGroup.toWord_eq_nil_iff.1 h) hne
    · exact ⟨l, L, rfl⟩
  have hred : FreeGroup.IsReduced (l :: L) := hL ▸ FreeGroup.isReduced_toWord
  have key := (letterCone_mk hg L l hred).2
  have hw' : FreeGroup.mk (l :: L) = w := by rw [← hL, FreeGroup.mk_toWord]
  rw [hw', hw, Units.val_one, one_mulVec] at key
  set t := (l :: L).getLast (List.cons_ne_nil _ _)
  have : domSq l (baseVec t) ≤ 1 := by
    rcases l with ⟨i, b⟩
    rcases t with ⟨j, b'⟩
    fin_cases i <;> fin_cases j <;> simp [domSq, baseVec]
  linarith

end Matrix
