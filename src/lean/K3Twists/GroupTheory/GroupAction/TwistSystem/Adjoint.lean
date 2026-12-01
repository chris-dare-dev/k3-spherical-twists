/-
Copyright (c) 2026 Chris Dare. All rights reserved.
Released under the MIT license.
-/
import K3Twists.GroupTheory.GroupAction.TwistSystem

/-!
# Twist systems over a monoid: the exponent theorem with adjoints

The exponent theorem of `HomTwistSystem₀` uses the group only to move a word from the second
argument of the count to the first: `h(U, W V) = h(W⁻¹ U, V)`. This file states it over a
monoid in which every letter has a *left adjoint for the count*, a map `T_a^♭` with
`h(U, T_a V) = h(T_a^♭ U, V)`. The twist `T_E` along any object `E` of a Hom-finite enhanced
triangulated category has one, the dual twist `T'_E` (Seidel–Thomas, arXiv:math/0001043,
Lemma 2.8), so the letters may be twists along exceptional objects, which are not invertible.

The axioms of `AdjTwistSystem₀` are the adjunction, and the one-letter upper bound (U) with a
constant `c_U ≥ 0`. The theorem asks in addition for the one-letter lower bound (L) with a
constant `c_L ≥ ½`, positivity `h(S_i, S_i) ≥ 1` of the centres in place of sphericity, and
directed connectivity of the centres. With constants one, (U) and (L) come from the long exact
sequence of the twist triangle `Hom^•(E, V) ⊗ E → V → T_E V`, for any object `E`.

## Main definitions

* `AdjTwistSystem₀`: a monoid acting on objects, centres, letters with centres, a count `h`, an
  adjoint `adj a` for each letter, and the bound (U) with constant `cU`;
* `AdjTwistSystem₀.adjWord`: the adjoint of a word, the reversed composite of the adjoints of its
  letters; it is not an action of the monoid;
* `AdjTwistSystem₀.LowerBound`, `IsPositive`, `DirectedConnected`: the remaining hypotheses;
* `HomTwistSystem₀.toAdjTwistSystem₀`: a twist system over a group, with `T_a^♭ = T_a⁻¹` and
  `c_U = 1`;
* `HomTwistSystem₀.IsPositive`, `HomTwistSystem₀.withDualInverses`: positivity of the centres,
  and the inverse-closed alphabet built from symmetry at the centres and the bounds of the dual
  twist triangle, in place of full symmetry of `h`.

## Main results

* `AdjTwistSystem₀.exists_tendsto_log_maxCount`, `tendsto_homExponent`, `homExponent_lower`,
  `homExponent_upper`, `homExponent_nonneg`: **the exponent theorem over a monoid.** Under (L)
  with `c_L ≥ ½`, positivity and directed connectivity within `d + 1` letters, `log P_N / N`
  converges to some `η ≥ 0`, and
  `log(P_q / (2 c_L)^{d+1})/(q + d + 1) ≤ η ≤ log(1 + c_U q P_q)/q` (the upper bound for
  `q > 0`);
* `AdjTwistSystem₀.maxCount_mul_le`, `maxCount_add_le`: the gap inequality
  `P_m P_n ≤ (2 c_L)^{d+1} P_{m+n+d+1}` and the block bound `P_{q'+q} ≤ (1 + c_U q P_q) P_{q'}`;
* `HomTwistSystem₀.maxCount_toAdjTwistSystem₀`, `homExponent_toAdjTwistSystem₀`: a twist system
  over a group has the same `P_q` and `η` as its monoid form;
* `HomTwistSystem₀.exists_tendsto_log_maxCount_of_isPositive` and its corollaries: the exponent
  theorem of `HomTwistSystem₀` with `h(S_i, S_i) ≥ 1` in place of `h(S_i, S_i) = 2`;
* `HomTwistSystem₀.withDualInverses_eq_withInverses`: under full symmetry the new constructor is
  `HomTwistSystem₀.withInverses`.

## Implementation notes

`h` takes values in `ℕ`, the constants in `ℝ`, and (U) and (L) are stated in `ℝ`. The proof is
that of the group case: the adjoint of a word replaces its inverse, a factor `c_L` enters at each
edge of the connecting path (`pathWeight_le_mul`) and `c_U` at each leaf, and Fekete's lemma with
a gap (`Real.fekete_sandwich`) concludes. Positivity is used only to keep `P_q ≥ 1`.
-/

open Filter Topology Real

/-! ### The path lemma with a constant -/

section Path

variable {M Obj α : Type*} [Monoid M] [MulAction M Obj]

/-- **The path lemma with a constant.** If `p ≥ 0` satisfies the lower one-letter bound
`p(U, S_a) p(S_a, Y) ≤ k (p(U, Y) + p(U, T_a Y))`, the weight of a path through the centres of a
word of length `l` is at most `k^l` times the sum of `p(U, W' V)` over its `2^l` subwords `W'`. -/
theorem pathWeight_le_mul (p : Obj → Obj → ℝ) (S : α → Obj) (T : α → M) {k : ℝ} (hk : 0 ≤ k)
    (hp : ∀ U V, 0 ≤ p U V)
    (hL : ∀ a U Y, p U (S a) * p (S a) Y ≤ k * (p U Y + p U (T a • Y))) :
    ∀ (l : List α) (U V : Obj),
      pathWeight p S U l V ≤ k ^ l.length * ((subwords l).map fun w => p U ((w.map T).prod • V)).sum
  | [], U, V => by simp [pathWeight, subwords]
  | a :: as, U, V => by
    have ih := pathWeight_le_mul p S T hk hp hL as (S a) V
    have hkl : 0 ≤ k ^ as.length := pow_nonneg hk _
    calc pathWeight p S U (a :: as) V = p U (S a) * pathWeight p S (S a) as V := rfl
      _ ≤ p U (S a) * (k ^ as.length *
            ((subwords as).map fun w => p (S a) ((w.map T).prod • V)).sum) :=
          mul_le_mul_of_nonneg_left ih (hp _ _)
      _ = k ^ as.length *
            ((subwords as).map fun w => p U (S a) * p (S a) ((w.map T).prod • V)).sum := by
          rw [List.sum_map_mul_left]; ring
      _ ≤ k ^ as.length * ((subwords as).map fun w =>
            k * (p U ((w.map T).prod • V) + p U (T a • (w.map T).prod • V))).sum :=
          mul_le_mul_of_nonneg_left (List.sum_le_sum fun w _ => hL a U _) hkl
      _ = k ^ (a :: as).length *
            ((subwords (a :: as)).map fun w => p U ((w.map T).prod • V)).sum := by
          rw [List.sum_map_mul_left]
          simp [subwords, List.sum_map_add, Function.comp_def, mul_smul, pow_succ]
          ring

end Path

/-! ### Twist systems over a monoid -/

/-- A **twist system over a monoid**: a monoid `M` acting on objects, centres `S_i`, letters
`T_a ∈ M` with centres `S_{c(a)}`, a count `h`, for each letter a left adjoint `T_a^♭` for the
count, `h(U, T_a V) = h(T_a^♭ U, V)`, and the one-letter upper bound (U) with a constant
`c_U ≥ 0`. For twists along objects of a Hom-finite enhanced triangulated category, `T_a^♭` is
the dual twist (Seidel–Thomas, arXiv:math/0001043, Lemma 2.8) and (U) holds with `c_U = 1`, from
the twist triangle `Hom^•(E, V) ⊗ E → V → T_E V`. -/
structure AdjTwistSystem₀ (M Obj ι α : Type*) [Monoid M] [MulAction M Obj] where
  /-- The centres. -/
  S : ι → Obj
  /-- The letters. -/
  T : α → M
  /-- The centre of a letter. -/
  c : α → ι
  /-- The count, for instance the total dimension of `Hom^•(U, V)`. -/
  h : Obj → Obj → ℕ
  /-- The left adjoint of a letter for the count. -/
  adj : α → Obj → Obj
  /-- (Adj) `h(U, T_a V) = h(T_a^♭ U, V)`. -/
  h_adj : ∀ a U V, h U (T a • V) = h (adj a U) V
  /-- The constant of the upper bound. -/
  cU : ℝ
  cU_nonneg : 0 ≤ cU
  /-- (U) The one-letter upper bound with constant `c_U`. -/
  upper : ∀ a U V, (h U (T a • V) : ℝ) ≤ h U V + cU * h U (S (c a)) * h (S (c a)) V

namespace AdjTwistSystem₀

variable {M Obj ι α : Type*} [Monoid M] [MulAction M Obj] (A : AdjTwistSystem₀ M Obj ι α)

/-- The monoid element of a word; the head letter acts last. -/
def word (w : List α) : M := (w.map A.T).prod

@[simp] lemma word_nil : A.word [] = 1 := rfl

lemma word_cons (a : α) (w : List α) : A.word (a :: w) = A.T a * A.word w := rfl

lemma word_append (w w' : List α) : A.word (w ++ w') = A.word w * A.word w' := by
  simp [word]

/-- The adjoint of a word `W = T_{a_1} ⋯ T_{a_k}`: `W^♭ = T_{a_k}^♭ ⋯ T_{a_1}^♭`. -/
def adjWord : List α → Obj → Obj
  | [], U => U
  | a :: w, U => adjWord w (A.adj a U)

/-- (Adj) for words: `h(U, W V) = h(W^♭ U, V)`. -/
theorem h_word (w : List α) (U V : Obj) : A.h U (A.word w • V) = A.h (A.adjWord w U) V := by
  induction w generalizing U with
  | nil => simp [adjWord]
  | cons a w ih => rw [word_cons, mul_smul, A.h_adj, ih, adjWord]

/-- The **lower one-letter bound** (L) with constant `c_L`:
`h(U, S) h(S, V) ≤ c_L (h(U, V) + h(U, T_a V))` with `S = S_{c(a)}`. -/
def LowerBound (cL : ℝ) : Prop :=
  ∀ a U Y, (A.h U (A.S (A.c a)) : ℝ) * A.h (A.S (A.c a)) Y ≤ cL * (A.h U Y + A.h U (A.T a • Y))

/-- **Positivity** of the centres: `h(S_i, S_i) ≥ 1`. It holds for every nonzero object, in
particular for spherical and exceptional ones. -/
def IsPositive : Prop := ∀ i, 1 ≤ A.h (A.S i) (A.S i)

/-- **Directed connectivity**: for every ordered pair of centres `(i, j)` there is a chain of at
most `d + 1` letters, the first with centre `j` and the last with centre `i`, whose consecutive
centres have count at least one. -/
def DirectedConnected (d : ℕ) : Prop :=
  ∀ i j : ι, ∃ a : α, ∃ as : List α, A.c a = j ∧
    A.c ((a :: as).getLast (List.cons_ne_nil _ _)) = i ∧ as.length ≤ d ∧
    List.IsChain (fun a b => 1 ≤ A.h (A.S (A.c a)) (A.S (A.c b))) (a :: as)

/-- The **leaf count** of a word: `∑_t h(X, S_{a_t}) h(S_{a_t}, W_{>t} Y)`. -/
def leafSum (X Y : Obj) : List α → ℕ
  | [] => 0
  | a :: w => leafSum X Y w + A.h X (A.S (A.c a)) * A.h (A.S (A.c a)) (A.word w • Y)

/-- **The bound (U) iterated letter by letter**: `h(X, W Y) ≤ h(X, Y) + c_U · leafSum`. -/
theorem h_word_le (X Y : Obj) (w : List α) :
    (A.h X (A.word w • Y) : ℝ) ≤ A.h X Y + A.cU * A.leafSum X Y w := by
  induction w with
  | nil => simp [leafSum]
  | cons a w ih =>
    have h1 := A.upper a X (A.word w • Y)
    rw [word_cons, mul_smul, leafSum]
    push_cast
    nlinarith

/-! #### The maximal centre count `P_q` -/

section MaxCount

variable [Fintype ι] [Fintype α]

/-- The monoid element of a word `Fin n → α`. -/
def wordOf {n : ℕ} (w : Fin n → α) : M := A.word (List.ofFn w)

/-- `P_q = max h(S_i, W S_j)` over centres `i, j` and words `W` of length at most `q`. -/
noncomputable def maxCount (q : ℕ) : ℕ :=
  Finset.univ.sup fun x : ι × ι × (Σ n : Fin (q + 1), Fin n → α) =>
    A.h (A.S x.1) (A.wordOf x.2.2.2 • A.S x.2.1)

theorem le_maxCount {q : ℕ} (i j : ι) (w : List α) (hw : w.length ≤ q) :
    A.h (A.S i) (A.word w • A.S j) ≤ A.maxCount q := by
  have h := Finset.le_sup (f := fun x : ι × ι × (Σ n : Fin (q + 1), Fin n → α) =>
    A.h (A.S x.1) (A.wordOf x.2.2.2 • A.S x.2.1))
    (Finset.mem_univ (i, j, ⟨⟨w.length, by omega⟩, w.get⟩))
  have e : A.wordOf w.get = A.word w := by simp [wordOf, List.ofFn_get]
  simp only at h
  rw [e] at h
  exact h

theorem exists_maxCount_eq [Nonempty ι] (q : ℕ) :
    ∃ i j, ∃ w : List α, w.length ≤ q ∧ A.maxCount q = A.h (A.S i) (A.word w • A.S j) := by
  obtain ⟨⟨i, j, ⟨n, w⟩⟩, -, hx⟩ := Finset.exists_mem_eq_sup
    (Finset.univ : Finset (ι × ι × (Σ n : Fin (q + 1), Fin n → α)))
    ⟨(Classical.arbitrary ι, Classical.arbitrary ι, ⟨0, Fin.elim0⟩), Finset.mem_univ _⟩
    (fun x => A.h (A.S x.1) (A.wordOf x.2.2.2 • A.S x.2.1))
  exact ⟨i, j, List.ofFn w, by simpa using Nat.lt_succ_iff.1 n.2, hx⟩

/-- `P_q` is monotone in `q`. -/
theorem maxCount_mono : Monotone A.maxCount := fun q q' hqq' =>
  Finset.sup_le fun x _ => by
    have := A.le_maxCount (q := q') x.1 x.2.1 (List.ofFn x.2.2.2)
      (by simpa using (Nat.lt_succ_iff.1 x.2.2.1.2).trans hqq')
    simpa [wordOf] using this

/-- Positivity makes `P_q ≥ 1`. -/
theorem one_le_maxCount [Nonempty ι] (hpos : A.IsPositive) (q : ℕ) : 1 ≤ A.maxCount q := by
  obtain ⟨i⟩ := ‹Nonempty ι›
  have := A.le_maxCount (q := q) i i [] (Nat.zero_le _)
  simp only [word_nil, one_smul] at this
  exact (hpos i).trans this

/-- **The gap inequality** `P_m P_n ≤ (2 c_L)^{d+1} P_{m+n+d+1}`, from (L) and connectivity. -/
theorem maxCount_mul_le [Nonempty ι] {cL : ℝ} (hcL : 1 / 2 ≤ cL) (hL : A.LowerBound cL) {d : ℕ}
    (hconn : A.DirectedConnected d) (m n : ℕ) :
    (A.maxCount m : ℝ) * A.maxCount n ≤ (2 * cL) ^ (d + 1) * A.maxCount (m + n + (d + 1)) := by
  obtain ⟨i', j', w', hw', hm⟩ := A.exists_maxCount_eq m
  obtain ⟨i, j, w, hw, hn⟩ := A.exists_maxCount_eq n
  obtain ⟨a, as, ha, hlast, hlen, hchain⟩ := hconn i j'
  set p : Obj → Obj → ℝ := fun U V => (A.h U V : ℝ)
  set U := A.adjWord w' (A.S i')
  set V := A.word w • A.S j
  have hcL0 : 0 ≤ cL := by linarith
  have hp : ∀ U V, 0 ≤ p U V := fun _ _ => Nat.cast_nonneg _
  have e1 : (A.maxCount m : ℝ) = p U (A.S (A.c a)) := by
    rw [hm, ha]; simp only [p, U]; rw [A.h_word]
  have e2 : (A.maxCount n : ℝ) = p (A.S (A.c ((a :: as).getLast (List.cons_ne_nil _ _)))) V := by
    rw [hn, hlast]
  have hchain' : List.IsChain (fun a b => (1 : ℝ) ≤ p (A.S (A.c a)) (A.S (A.c b))) (a :: as) :=
    hchain.imp fun a b hab => by simp only [p]; exact_mod_cast hab
  have step1 := le_pathWeight p (fun a => A.S (A.c a)) hp a as U V hchain'
  have step2 := pathWeight_le_mul p (fun a => A.S (A.c a)) A.T hcL0 hp hL (a :: as) U V
  have step3 : ((subwords (a :: as)).map fun e => p U ((e.map A.T).prod • V)).sum ≤
      ((subwords (a :: as)).map fun _ => (A.maxCount (m + n + (d + 1)) : ℝ)).sum := by
    refine List.sum_le_sum fun e he => ?_
    have hle := length_le_of_mem_subwords he
    simp only [List.length_cons] at hle
    have := A.le_maxCount (q := m + n + (d + 1)) i' j (w' ++ e ++ w) (by simp; omega)
    simp only [p, U, V]
    rw [← A.h_word]
    have e' : A.word (w' ++ e ++ w) = A.word w' * ((e.map A.T).prod * A.word w) := by
      simp [word, List.map_append, List.prod_append]
    rw [e', mul_smul, mul_smul] at this
    exact_mod_cast this
  have hcount : ((subwords (a :: as)).map fun _ => (A.maxCount (m + n + (d + 1)) : ℝ)).sum =
      2 ^ (as.length + 1) * A.maxCount (m + n + (d + 1)) := by
    simp [List.sum_replicate, length_subwords]
  have h2 : (2 * cL) ^ (as.length + 1) ≤ (2 * cL) ^ (d + 1) :=
    pow_le_pow_right₀ (by linarith) (by omega)
  have hP : (0 : ℝ) ≤ A.maxCount (m + n + (d + 1)) := Nat.cast_nonneg _
  rw [e1, e2]
  calc _ ≤ _ := step1
    _ ≤ _ := step2
    _ ≤ cL ^ (a :: as).length *
          ((subwords (a :: as)).map fun _ => (A.maxCount (m + n + (d + 1)) : ℝ)).sum :=
        mul_le_mul_of_nonneg_left step3 (pow_nonneg hcL0 _)
    _ = (2 * cL) ^ (as.length + 1) * A.maxCount (m + n + (d + 1)) := by
        rw [hcount, List.length_cons, mul_pow]; ring
    _ ≤ (2 * cL) ^ (d + 1) * A.maxCount (m + n + (d + 1)) :=
        mul_le_mul_of_nonneg_right h2 hP

/-- **The block bound** `P_{q'+q} ≤ (1 + c_U q P_q) P_{q'}`, from (U) iterated letter by
letter. -/
theorem maxCount_add_le [Nonempty ι] (q q' : ℕ) :
    (A.maxCount (q' + q) : ℝ) ≤ (1 + A.cU * q * A.maxCount q) * A.maxCount q' := by
  obtain ⟨i, j, w, hw, hP⟩ := A.exists_maxCount_eq (q' + q)
  set wo := w.take q'
  set wi := w.drop q'
  have hwi : wi.length ≤ q := by simp [wi]; omega
  have hwo : wo.length ≤ q' := by simp [wo]
  have hsplit : A.word w = A.word wo * A.word wi := by
    rw [← word_append, List.take_append_drop]
  set X := A.adjWord wo (A.S i)
  have hX : ∀ Y, A.h (A.S i) (A.word wo • Y) = A.h X Y := fun Y => A.h_word wo _ Y
  have hPq' : (0 : ℝ) ≤ A.maxCount q' := Nat.cast_nonneg _
  have hPq : (0 : ℝ) ≤ A.maxCount q := Nat.cast_nonneg _
  have hleaf : ∀ v : List α, v.length ≤ q →
      (A.leafSum X (A.S j) v : ℝ) ≤ v.length * A.maxCount q * A.maxCount q' := by
    intro v
    induction v with
    | nil => simp [leafSum]
    | cons a v ih =>
      intro hv
      simp only [List.length_cons] at hv
      have ih' := ih (by omega)
      have e1 : (A.h X (A.S (A.c a)) : ℝ) ≤ A.maxCount q' := by
        rw [← hX]; exact_mod_cast A.le_maxCount i (A.c a) wo hwo
      have e2 : (A.h (A.S (A.c a)) (A.word v • A.S j) : ℝ) ≤ A.maxCount q := by
        exact_mod_cast A.le_maxCount (A.c a) j v (by omega)
      simp only [leafSum, Nat.cast_add, Nat.cast_mul, List.length_cons, Nat.cast_succ]
      have := mul_le_mul e1 e2 (Nat.cast_nonneg _) hPq'
      nlinarith
  have hbase : (A.h X (A.S j) : ℝ) ≤ A.maxCount q' := by
    rw [← hX]; exact_mod_cast A.le_maxCount (q := q') i j wo hwo |>.trans' (by simp)
  have h1 := A.h_word_le X (A.S j) wi
  have h2 := hleaf wi hwi
  have h3 : (wi.length : ℝ) * A.maxCount q * A.maxCount q' ≤
      q * A.maxCount q * A.maxCount q' := by
    have : (wi.length : ℝ) ≤ q := by exact_mod_cast hwi
    have := mul_nonneg hPq hPq'
    nlinarith
  have hcU := A.cU_nonneg
  rw [hP, hsplit, mul_smul, hX]
  have h4 := mul_le_mul_of_nonneg_left (h2.trans h3) hcU
  nlinarith

/-- The **exponent of the centre counts**, `η = lim log P_N / N` (the limit exists by
`tendsto_homExponent` under the hypotheses there; otherwise this is junk). -/
noncomputable def homExponent : ℝ :=
  limUnder atTop fun N : ℕ => log (A.maxCount N) / N

variable [Nonempty ι]

/-- **The exponent theorem over a monoid, with certificates.** Under (L) with a constant
`c_L ≥ ½`, positivity and directed connectivity within `d + 1` letters, `log P_N / N` converges
to some `η`, and `log(P_q / (2 c_L)^{d+1})/(q + d + 1) ≤ η` for every `q`,
`η ≤ log(1 + c_U q P_q)/q` for `q > 0`. -/
theorem exists_tendsto_log_maxCount {cL : ℝ} (hcL : 1 / 2 ≤ cL) (hL : A.LowerBound cL)
    (hpos : A.IsPositive) {d : ℕ} (hconn : A.DirectedConnected d) :
    ∃ η : ℝ, Tendsto (fun N : ℕ => log (A.maxCount N) / N) atTop (𝓝 η) ∧
      (∀ q : ℕ, log (A.maxCount q / (2 * cL) ^ (d + 1)) / ((q : ℝ) + (d + 1 : ℕ)) ≤ η) ∧
      (∀ q : ℕ, 0 < q → η ≤ log (1 + A.cU * q * A.maxCount q) / q) := by
  have h2cL : (0 : ℝ) < (2 * cL) ^ (d + 1) := pow_pos (by linarith) _
  have hc : (0 : ℝ) < 1 / (2 * cL) ^ (d + 1) := by positivity
  have hP : ∀ q, (0 : ℝ) < A.maxCount q := fun q => by
    have := A.one_le_maxCount hpos q
    exact_mod_cast (by omega : 0 < A.maxCount q)
  obtain ⟨η, h1, h2, h3⟩ := fekete_sandwich (P := fun q => (A.maxCount q : ℝ))
    (c := 1 / (2 * cL) ^ (d + 1)) (D := d + 1) hc hP
    (fun m n => by
      have := A.maxCount_mul_le hcL hL hconn m n
      have key : (A.maxCount m : ℝ) * A.maxCount n / (2 * cL) ^ (d + 1) ≤
          A.maxCount (m + n + (d + 1)) := by
        rw [div_le_iff₀ h2cL]; linarith
      calc 1 / (2 * cL) ^ (d + 1) * (A.maxCount m : ℝ) *
            (1 / (2 * cL) ^ (d + 1) * A.maxCount n)
          = 1 / (2 * cL) ^ (d + 1) * (A.maxCount m * A.maxCount n / (2 * cL) ^ (d + 1)) := by
            ring
        _ ≤ 1 / (2 * cL) ^ (d + 1) * A.maxCount (m + n + (d + 1)) := by gcongr)
    (fun q => 1 + A.cU * q * A.maxCount q) (fun q n => A.maxCount_add_le q n)
  refine ⟨η, h1, fun q => ?_, h3⟩
  have := h2 q (by omega)
  rwa [one_div_mul_eq_div] at this

theorem tendsto_homExponent {cL : ℝ} (hcL : 1 / 2 ≤ cL) (hL : A.LowerBound cL)
    (hpos : A.IsPositive) {d : ℕ} (hconn : A.DirectedConnected d) :
    Tendsto (fun N : ℕ => log (A.maxCount N) / N) atTop (𝓝 A.homExponent) := by
  obtain ⟨η, h1, -⟩ := A.exists_tendsto_log_maxCount hcL hL hpos hconn
  rwa [homExponent, h1.limUnder_eq]

/-- The lower certificate `log(P_q / (2 c_L)^{d+1})/(q + d + 1) ≤ η`. -/
theorem homExponent_lower {cL : ℝ} (hcL : 1 / 2 ≤ cL) (hL : A.LowerBound cL)
    (hpos : A.IsPositive) {d : ℕ} (hconn : A.DirectedConnected d) (q : ℕ) :
    log (A.maxCount q / (2 * cL) ^ (d + 1)) / ((q : ℝ) + (d + 1 : ℕ)) ≤ A.homExponent := by
  obtain ⟨η, h1, h2, -⟩ := A.exists_tendsto_log_maxCount hcL hL hpos hconn
  rw [homExponent, h1.limUnder_eq]
  exact h2 q

/-- The upper certificate `η ≤ log(1 + c_U q P_q)/q` for `q > 0`. -/
theorem homExponent_upper {cL : ℝ} (hcL : 1 / 2 ≤ cL) (hL : A.LowerBound cL)
    (hpos : A.IsPositive) {d : ℕ} (hconn : A.DirectedConnected d) {q : ℕ} (hq : 0 < q) :
    A.homExponent ≤ log (1 + A.cU * q * A.maxCount q) / q := by
  obtain ⟨η, h1, -, h3⟩ := A.exists_tendsto_log_maxCount hcL hL hpos hconn
  rw [homExponent, h1.limUnder_eq]
  exact h3 q hq

/-- `η ≥ 0`: positivity keeps `P_N ≥ 1`. -/
theorem homExponent_nonneg {cL : ℝ} (hcL : 1 / 2 ≤ cL) (hL : A.LowerBound cL)
    (hpos : A.IsPositive) {d : ℕ} (hconn : A.DirectedConnected d) : 0 ≤ A.homExponent := by
  refine ge_of_tendsto (A.tendsto_homExponent hcL hL hpos hconn)
    (Eventually.of_forall fun N => ?_)
  have h1 : (1 : ℝ) ≤ A.maxCount N := by exact_mod_cast A.one_le_maxCount hpos N
  exact div_nonneg (log_nonneg h1) (Nat.cast_nonneg _)

end MaxCount

end AdjTwistSystem₀

/-! ### Twist systems over a group as twist systems over a monoid -/

namespace HomTwistSystem₀

variable {G Obj ι α : Type*} [Group G] [MulAction G Obj] (H : HomTwistSystem₀ G Obj ι α)

/-- A twist system over a group is a twist system over a monoid, with the inverse of a letter as
its adjoint, `T_a^♭ = T_a⁻¹`, and `c_U = 1`. -/
def toAdjTwistSystem₀ : AdjTwistSystem₀ G Obj ι α where
  S := H.S
  T := H.T
  c := H.c
  h := H.h
  adj a U := (H.T a)⁻¹ • U
  h_adj a U V := (H.h_inv_smul (H.T a) U V).symm
  cU := 1
  cU_nonneg := zero_le_one
  upper a U V := by
    rw [one_mul]
    exact_mod_cast H.upper a U V

@[simp] lemma cU_toAdjTwistSystem₀ : H.toAdjTwistSystem₀.cU = 1 := rfl

lemma lowerBound_toAdjTwistSystem₀ (hL : H.LowerBound) : H.toAdjTwistSystem₀.LowerBound 1 :=
  fun a U Y => by
    rw [one_mul]
    exact_mod_cast hL a U Y

lemma directedConnected_toAdjTwistSystem₀ {d : ℕ} :
    H.toAdjTwistSystem₀.DirectedConnected d ↔ H.DirectedConnected d := Iff.rfl

/-- **Positivity** of the centres, `h(S_i, S_i) ≥ 1`: what the exponent theorem uses of
sphericity. -/
def IsPositive : Prop := ∀ i, 1 ≤ H.h (H.S i) (H.S i)

lemma IsSpherical.isPositive {H : HomTwistSystem₀ G Obj ι α} (hsph : H.IsSpherical) :
    H.IsPositive := fun i => by rw [hsph i]; norm_num

lemma isPositive_toAdjTwistSystem₀ (hpos : H.IsPositive) : H.toAdjTwistSystem₀.IsPositive :=
  hpos

section MaxCount

variable [Fintype ι] [Fintype α]

/-- A twist system over a group and its monoid form have the same `P_q`. -/
@[simp] theorem maxCount_toAdjTwistSystem₀ (q : ℕ) :
    H.toAdjTwistSystem₀.maxCount q = H.maxCount q :=
  rfl

/-- A twist system over a group and its monoid form have the same exponent. -/
@[simp] theorem homExponent_toAdjTwistSystem₀ :
    H.toAdjTwistSystem₀.homExponent = H.homExponent :=
  rfl

/-- Positivity makes `P_q ≥ 1`. -/
theorem one_le_maxCount [Nonempty ι] (hpos : H.IsPositive) (q : ℕ) : 1 ≤ H.maxCount q :=
  (H.toAdjTwistSystem₀).one_le_maxCount hpos q

variable [Nonempty ι]

/-- **The exponent of the centre counts under positivity.** The exponent theorem
`exists_tendsto_log_maxCount` with `h(S_i, S_i) ≥ 1` in place of sphericity. -/
theorem exists_tendsto_log_maxCount_of_isPositive (hL : H.LowerBound) (hpos : H.IsPositive)
    {d : ℕ} (hconn : H.DirectedConnected d) :
    ∃ η : ℝ, Tendsto (fun N : ℕ => log (H.maxCount N) / N) atTop (𝓝 η) ∧
      (∀ q : ℕ, log (H.maxCount q / 2 ^ (d + 1)) / ((q : ℝ) + (d + 1 : ℕ)) ≤ η) ∧
      (∀ q : ℕ, 0 < q → η ≤ log (1 + q * H.maxCount q) / q) := by
  obtain ⟨η, h1, h2, h3⟩ := (H.toAdjTwistSystem₀).exists_tendsto_log_maxCount (by norm_num)
    (H.lowerBound_toAdjTwistSystem₀ hL) hpos hconn
  refine ⟨η, h1, fun q => ?_, fun q hq => ?_⟩
  · simpa using h2 q
  · simpa using h3 q hq

theorem tendsto_homExponent_of_isPositive (hL : H.LowerBound) (hpos : H.IsPositive) {d : ℕ}
    (hconn : H.DirectedConnected d) :
    Tendsto (fun N : ℕ => log (H.maxCount N) / N) atTop (𝓝 H.homExponent) :=
  (H.toAdjTwistSystem₀).tendsto_homExponent (by norm_num) (H.lowerBound_toAdjTwistSystem₀ hL)
    hpos hconn

/-- The lower certificate `log(P_q / 2^{d+1})/(q + d + 1) ≤ η` under positivity. -/
theorem homExponent_lower_of_isPositive (hL : H.LowerBound) (hpos : H.IsPositive) {d : ℕ}
    (hconn : H.DirectedConnected d) (q : ℕ) :
    log (H.maxCount q / 2 ^ (d + 1)) / ((q : ℝ) + (d + 1 : ℕ)) ≤ H.homExponent := by
  simpa using (H.toAdjTwistSystem₀).homExponent_lower (by norm_num)
    (H.lowerBound_toAdjTwistSystem₀ hL) hpos hconn q

/-- The upper certificate `η ≤ log(1 + q P_q)/q` for `q > 0` under positivity. -/
theorem homExponent_upper_of_isPositive (hL : H.LowerBound) (hpos : H.IsPositive) {d : ℕ}
    (hconn : H.DirectedConnected d) {q : ℕ} (hq : 0 < q) :
    H.homExponent ≤ log (1 + q * H.maxCount q) / q := by
  simpa using (H.toAdjTwistSystem₀).homExponent_upper (by norm_num)
    (H.lowerBound_toAdjTwistSystem₀ hL) hpos hconn hq

/-- `η ≥ 0` under positivity. -/
theorem homExponent_nonneg_of_isPositive (hL : H.LowerBound) (hpos : H.IsPositive) {d : ℕ}
    (hconn : H.DirectedConnected d) : 0 ≤ H.homExponent :=
  (H.toAdjTwistSystem₀).homExponent_nonneg (by norm_num) (H.lowerBound_toAdjTwistSystem₀ hL)
    hpos hconn

/-- The leaf-count certificate `η ≤ log(1 + ∑_{t<q} P_t)/q` for `q > 0` under positivity. -/
theorem homExponent_le_log_sum_of_isPositive (hL : H.LowerBound) (hpos : H.IsPositive) {d : ℕ}
    (hconn : H.DirectedConnected d) {q : ℕ} (hq : 0 < q) :
    H.homExponent ≤ log (1 + ∑ t ∈ Finset.range q, (H.maxCount t : ℝ)) / q := by
  have hP : ∀ n, (0 : ℝ) < H.maxCount n := fun n => by
    have := H.one_le_maxCount hpos n
    exact_mod_cast (by omega : 0 < H.maxCount n)
  have hK : (0 : ℝ) < 1 + ∑ t ∈ Finset.range q, (H.maxCount t : ℝ) := by
    have := Finset.sum_nonneg fun t (_ : t ∈ Finset.range q) => (hP t).le
    linarith
  refine le_div_of_block hq (H.tendsto_homExponent_of_isPositive hL hpos hconn) fun n => ?_
  rw [← log_mul (hP n).ne' hK.ne']
  exact log_le_log (hP _) (by rw [mul_comm]; exact H.maxCount_add_le_sum q n)

end MaxCount

/-! #### Inverse letters from symmetry at the centres -/

/-- The bound (U) for the inverse of a letter in the form given by the dual twist triangle
`T_S⁻¹ V → V → Hom^•(V, S)^∨ ⊗ S`: `h(U, T_a⁻¹ V) ≤ h(U, V) + h(U, S) h(V, S)`. -/
def DualUpper : Prop :=
  ∀ a U V, H.h U ((H.T a)⁻¹ • V) ≤ H.h U V + H.h U (H.S (H.c a)) * H.h V (H.S (H.c a))

/-- The bound (L) for the inverse of a letter in the form given by the dual twist triangle:
`h(U, S) h(Y, S) ≤ h(U, Y) + h(U, T_a⁻¹ Y)`. -/
def DualLower : Prop :=
  ∀ a U Y, H.h U (H.S (H.c a)) * H.h Y (H.S (H.c a)) ≤ H.h U Y + H.h U ((H.T a)⁻¹ • Y)

/-- **The inverse-closed alphabet from symmetry at the centres.** If `h(S_i, V) = h(V, S_i)`
for every centre and every object, the bound (U) of the dual twist triangle gives (U) for the
inverse letters, and the alphabet `α × Bool` (`true` for `T_a`, `false` for `T_a⁻¹`) is a twist
system. For spherical objects of any dimension in a Hom-finite enhanced triangulated category,
the symmetry at the centres is Serre duality for spherical objects (condition (K4) of
Seidel–Thomas, arXiv:math/0001043, Definition 2.9); no Calabi–Yau property is used. -/
def withDualInverses (hcs : ∀ i V, H.h (H.S i) V = H.h V (H.S i)) (hU : H.DualUpper) :
    HomTwistSystem₀ G Obj ι (α × Bool) where
  S := H.S
  T p := if p.2 then H.T p.1 else (H.T p.1)⁻¹
  c p := H.c p.1
  h := H.h
  h_smul := H.h_smul
  upper p U V := by
    rcases p with ⟨a, _ | _⟩
    · simpa [hcs] using hU a U V
    · simpa using H.upper a U V

lemma lowerBound_withDualInverses (hcs : ∀ i V, H.h (H.S i) V = H.h V (H.S i))
    (hU : H.DualUpper) (hL : H.LowerBound) (hL' : H.DualLower) :
    (H.withDualInverses hcs hU).LowerBound := by
  rintro ⟨a, _ | _⟩ U Y
  · simpa [withDualInverses, hcs] using hL' a U Y
  · simpa [withDualInverses] using hL a U Y

/-- Under full symmetry of `h`, the bound (U) of the dual triangle holds. -/
lemma dualUpper_of_symm (hsym : ∀ U V, H.h U V = H.h V U) : H.DualUpper := fun a U V => by
  rw [hsym V (H.S (H.c a))]
  exact H.upper_inv hsym a U V

/-- Under full symmetry of `h`, the bound (L) of the dual triangle follows from (L). -/
lemma dualLower_of_symm (hsym : ∀ U V, H.h U V = H.h V U) (hL : H.LowerBound) :
    H.DualLower := fun a U Y => by
  rw [hsym Y (H.S (H.c a))]
  exact H.lower_inv hsym hL a U Y

/-- Under full symmetry of `h`, `withDualInverses` is `withInverses`. -/
theorem withDualInverses_eq_withInverses (hsym : ∀ U V, H.h U V = H.h V U) :
    H.withDualInverses (fun _ _ => hsym _ _) (H.dualUpper_of_symm hsym) =
      H.withInverses hsym :=
  rfl

end HomTwistSystem₀
