/-
Copyright (c) 2026 Chris Dare. All rights reserved.
Released under the MIT license.
-/
import Mathlib.Algebra.Polynomial.Laurent
import K3Twists.LinearAlgebra.Matrix.SpecialLinearGroup.PeriodMatrix

/-!
# The layer recursion of two twists as a model

On the wall where two spherical objects `S₁`, `S₂` with `n = dim Ext*(S₁, S₂)` have one phase,
the layers of `Φ_w(S_j)` for a word `w` in the twists form a pair of Laurent polynomials in `q`.
They are computed letter by letter by the matrices `X_h(ε)` of `Matrix.layerMatrix`, with `ε`
given by the letter `h` and the letter that acted before it (`Matrix.layerEps`). This file takes the
recursion as a model over `ℤ[T;T⁻¹]`, `q = T` (`Matrix.layerVec`), and proves:

* `Matrix.layerChain_flatten_replicate`, `Matrix.layerVec_pow`: for a cyclically reduced `u`, the
  layers of `u^{N+1}` are `M_u(q)^N` applied to the layers of `u`, with `M_u(q)` the matrix of one
  period (`Matrix.periodMatrix`);
* `Matrix.layerInv_layerVec`, `Matrix.coeff_layerVec_nonneg`: for a reduced word `w` whose first
  acting letter is not `T_j^{±1}` and `n ≥ 2`, the coefficients stay natural numbers;
* `Matrix.layerVec_extreme`: the largest exponent that occurs is `P⁺(w)`, the number of adjacent
  pairs of one class whose later letter is an inverse twist, and the least is `-P⁻(w)`, with
  `P⁻(w)` the same count for twists (`FreeGroup.wordPairSum` of `FreeGroup.cPlusSign`,
  `FreeGroup.cMinusSign`).

The proof carries an invariant along the word (`Matrix.LayerInv`): after a letter `T_i^{±1}` the
`i`-th entry dominates the other coefficientwise, and the least and largest exponents are attained
in the entries that the class of the letter prescribes. A letter of the other class subtracts, and
dominance keeps the difference nonnegative; a letter of the same class shifts one entry by `q^{∓1}`
and moves one end of the range by one.

That this recursion gives the Harder–Narasimhan layers of the images of `S₁`, `S₂` on the wall is a
statement about the category and is not used here.
-/

open LaurentPolynomial FreeGroup

namespace Matrix

/-! ### Coefficients -/

lemma coeff_T_mul (m : ℤ) (p : ℤ[T;T⁻¹]) (k : ℤ) : (T m * p).coeff k = p.coeff (k - m) := by
  rw [show k = m + (k - m) by ring, T, AddMonoidAlgebra.coeff_single_mul_apply, one_mul]
  congr 1
  ring

lemma coeff_C_mul (c : ℤ) (p : ℤ[T;T⁻¹]) (k : ℤ) : (C c * p).coeff k = c * p.coeff k := by
  rw [show k = 0 + k by ring, ← single_eq_C, AddMonoidAlgebra.coeff_single_mul_apply]
  simp

lemma coeff_neg_one_mul (p : ℤ[T;T⁻¹]) (k : ℤ) : ((-1) * p).coeff k = -p.coeff k := by
  rw [neg_one_mul, AddMonoidAlgebra.coeff_neg]
  rfl

lemma coeff_one_laurent (k : ℤ) : (1 : ℤ[T;T⁻¹]).coeff k = if k = 0 then 1 else 0 := by
  rw [← single_zero_one_eq_one, AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
  simp [eq_comm]

lemma coeff_add_apply (p p' : ℤ[T;T⁻¹]) (k : ℤ) : (p + p').coeff k = p.coeff k + p'.coeff k := by
  rw [AddMonoidAlgebra.coeff_add]
  rfl

/-! ### The model -/

/-- `q = T` as a unit of `ℤ[T;T⁻¹]`. -/
noncomputable def laurentT : (ℤ[T;T⁻¹])ˣ where
  val := T 1
  inv := T (-1)
  val_inv := by rw [← T_add]; simp
  inv_val := by rw [← T_add]; simp

@[simp] lemma coe_laurentT : (laurentT : ℤ[T;T⁻¹]) = T 1 := rfl

@[simp] lemma coe_laurentT_inv : ((laurentT⁻¹ : (ℤ[T;T⁻¹])ˣ) : ℤ[T;T⁻¹]) = T (-1) := rfl

/-- **The layers** of the image of `S_j` under a word `w` (written as `toWord` writes it, the left
letter acting later): the layer recursion applied to `e_j`. The first letter to act multiplies the
zero entry of `e_j` by its `ε` when it is not `T_j^{±1}`, so its predecessor does not matter; it is
taken to be the letter itself. -/
noncomputable def layerVec (n : ℤ) (L : List (Fin 2 × Bool)) (j : Fin 2) : Fin 2 → ℤ[T;T⁻¹] :=
  layerChain laurentT (C n) L (L.getLast?.getD (j, true)) *ᵥ Pi.single j 1

/-! ### Powers -/

/-- **The chain of a power** of a cyclic word: `M_u^N` times the chain of `u`. -/
theorem layerChain_flatten_replicate {R : Type*} [CommRing R] (q : Rˣ) (n : R)
    (x : Fin 2 × Bool) (L : List (Fin 2 × Bool)) (b : Fin 2 × Bool) (N : ℕ) :
    layerChain q n (List.replicate (N + 1) (x :: L)).flatten b =
      periodMatrix q n (x :: L) ^ N * layerChain q n (x :: L) b := by
  induction N with
  | zero => simp
  | succ N ih =>
    have e : (List.replicate (N + 1 + 1) (x :: L)).flatten =
        x :: L ++ x :: (L ++ (List.replicate N (x :: L)).flatten) := by
      simp [List.replicate_succ, List.flatten_cons]
    have e' : (List.replicate (N + 1) (x :: L)).flatten =
        x :: (L ++ (List.replicate N (x :: L)).flatten) := by
      simp [List.replicate_succ, List.flatten_cons]
    rw [e, layerChain_append, ← e', ih, pow_succ', Matrix.mul_assoc]
    rfl

/-- **The layers of a power** (the recursion over periods): for `g` with a nonempty cyclically
reduced word `u`, the layers of `g^{N+1}` are `M_u(q)^N` applied to the layers of `g`. -/
theorem layerVec_pow (n : ℤ) {g : FreeGroup (Fin 2)} {x : Fin 2 × Bool} {L : List (Fin 2 × Bool)}
    (hg : g.toWord = x :: L) (hc : IsCyclicallyReduced g.toWord) (j : Fin 2) (N : ℕ) :
    layerVec n (g ^ (N + 1)).toWord j =
      periodMatrix laurentT (C n) (x :: L) ^ N *ᵥ layerVec n g.toWord j := by
  rw [layerVec, layerVec, toWord_pow_of_isCyclicallyReduced hc, hg,
    layerChain_flatten_replicate, ← mulVec_mulVec]
  congr 3
  rw [List.replicate_succ', List.flatten_append, List.flatten_singleton,
    List.getLast?_append_of_ne_nil _ (List.cons_ne_nil x L)]

/-! ### The invariant -/

/-- **The invariant of the layers** `t` after the letter `g`, with exponents in `[lo, hi]`: the
coefficients are natural numbers; the entry of the generator of `g` dominates the other entry
coefficientwise; `lo` is attained in the first entry after `T₁` or `T₂⁻¹` and in the second after
`T₂` or `T₁⁻¹`, and `hi` in the other entry. -/
structure LayerInv (g : Fin 2 × Bool) (t : Fin 2 → ℤ[T;T⁻¹]) (lo hi : ℤ) : Prop where
  nonneg : ∀ i k, 0 ≤ (t i).coeff k
  dominant : ∀ k, (t (g.1 + 1)).coeff k ≤ (t g.1).coeff k
  support : ∀ i k, (t i).coeff k ≠ 0 → lo ≤ k ∧ k ≤ hi
  low : 0 < (t (if letterSide g then 0 else 1)).coeff lo
  high : 0 < (t (if letterSide g then 1 else 0)).coeff hi

lemma mulVec_layerMatrix_self (c ε : ℤ[T;T⁻¹]) (x : Fin 2 × Bool) (t : Fin 2 → ℤ[T;T⁻¹]) :
    (layerMatrix c ε x *ᵥ t) x.1 = ε * t x.1 + c * t (x.1 + 1) := by
  rcases x with ⟨i, b⟩
  fin_cases i
  · simp [layerMatrix, mulVec, dotProduct, Fin.sum_univ_two]
  · simp [layerMatrix, mulVec, dotProduct, Fin.sum_univ_two]
    ring

lemma mulVec_layerMatrix_other (c ε : ℤ[T;T⁻¹]) (x : Fin 2 × Bool) (t : Fin 2 → ℤ[T;T⁻¹]) :
    (layerMatrix c ε x *ᵥ t) (x.1 + 1) = t (x.1 + 1) := by
  rcases x with ⟨i, b⟩
  fin_cases i <;> simp [layerMatrix, mulVec, dotProduct, Fin.sum_univ_two]

lemma fin_two_cases (i j : Fin 2) : j = i ∨ j = i + 1 := by
  fin_cases i <;> fin_cases j <;> simp

lemma add_one_add_one (i : Fin 2) : i + 1 + 1 = i := by
  fin_cases i <;> rfl

lemma add_one_ne_self (i : Fin 2) : i + 1 ≠ i := by
  fin_cases i <;> decide

/-- The entry of the least exponent after a twist is that of its generator. -/
lemma lowIndex_of_twist {x : Fin 2 × Bool} (h : x.2 = true) :
    (if letterSide x then (0 : Fin 2) else 1) = x.1 ∧
      (if letterSide x then (1 : Fin 2) else 0) = x.1 + 1 := by
  rcases x with ⟨i, b⟩
  subst h
  fin_cases i <;> decide

/-- The entry of the largest exponent after an inverse twist is that of its generator. -/
lemma highIndex_of_inv {x : Fin 2 × Bool} (h : x.2 = false) :
    (if letterSide x then (1 : Fin 2) else 0) = x.1 ∧
      (if letterSide x then (0 : Fin 2) else 1) = x.1 + 1 := by
  rcases x with ⟨i, b⟩
  subst h
  fin_cases i <;> decide

/-- **One step of the recursion keeps the invariant**, for two letters that do not cancel. -/
theorem LayerInv.step {n : ℤ} (hn : 2 ≤ n) {x y : Fin 2 × Bool} (hxy : x.1 = y.1 → x.2 = y.2)
    {t : Fin 2 → ℤ[T;T⁻¹]} {lo hi : ℤ} (h : LayerInv y t lo hi) :
    LayerInv x (layerMatrix (C n) (layerEps laurentT x y) x *ᵥ t)
      (lo - cMinusSign x y) (hi + cPlusSign x y) := by
  set t' := layerMatrix (C n) (layerEps laurentT x y) x *ᵥ t with ht'
  have ho : t' (x.1 + 1) = t (x.1 + 1) := mulVec_layerMatrix_other _ _ x t
  have hi' : t' x.1 = layerEps laurentT x y * t x.1 + C n * t (x.1 + 1) :=
    mulVec_layerMatrix_self _ _ x t
  have hentry : ∀ j k, (t' j).coeff k =
      if j = x.1 then (t' x.1).coeff k else (t (x.1 + 1)).coeff k := by
    intro j k
    rcases fin_two_cases x.1 j with rfl | rfl
    · simp
    · simp only [add_one_ne_self, ↓reduceIte, ho]
  by_cases hs : letterSide x = letterSide y
  · cases hx2 : x.2 with
    | true =>
      have hε : layerEps laurentT x y = T (-1) := by simp [layerEps, hs, hx2]
      have hcm : cMinusSign x y = 1 := by simp [cMinusSign, hs, hx2]
      have hcp : cPlusSign x y = 0 := by simp [cPlusSign, hs, hx2]
      have hc : ∀ k, (t' x.1).coeff k = (t x.1).coeff (k + 1) + n * (t (x.1 + 1)).coeff k := by
        intro k
        rw [hi', hε, coeff_add_apply, coeff_T_mul, coeff_C_mul, sub_neg_eq_add]
      obtain ⟨hl, hh⟩ := lowIndex_of_twist hx2
      have hlow := h.low
      have hhigh := h.high
      rw [← hs, hl] at hlow
      rw [← hs, hh] at hhigh
      rw [hcm, hcp, add_zero]
      refine ⟨fun j k ↦ ?_, fun k ↦ ?_, fun j k hk ↦ ?_, ?_, ?_⟩
      · rw [hentry]
        split_ifs
        · rw [hc]; nlinarith [h.nonneg x.1 (k + 1), h.nonneg (x.1 + 1) k]
        · exact h.nonneg _ k
      · rw [ho, hc]; nlinarith [h.nonneg x.1 (k + 1), h.nonneg (x.1 + 1) k]
      · rw [hentry] at hk
        split_ifs at hk
        · rw [hc] at hk
          by_cases h1 : (t x.1).coeff (k + 1) = 0
          · rw [h1, zero_add] at hk
            have := h.support (x.1 + 1) k (by intro h0; rw [h0, mul_zero] at hk; exact hk rfl)
            constructor <;> linarith [this.1, this.2]
          · have := h.support x.1 (k + 1) h1
            by_cases h2 : (t (x.1 + 1)).coeff k = 0
            · constructor <;> linarith [this.1, this.2]
            · have := h.support (x.1 + 1) k h2
              constructor <;> linarith [this.1, this.2]
        · have := h.support _ k hk
          constructor <;> linarith [this.1, this.2]
      · rw [hl, hc, sub_add_cancel]
        nlinarith [h.nonneg (x.1 + 1) (lo - 1)]
      · rw [hh, ho]
        exact hhigh
    | false =>
      have hε : layerEps laurentT x y = T 1 := by simp [layerEps, hs, hx2]
      have hcm : cMinusSign x y = 0 := by simp [cMinusSign, hs, hx2]
      have hcp : cPlusSign x y = 1 := by simp [cPlusSign, hs, hx2]
      have hc : ∀ k, (t' x.1).coeff k = (t x.1).coeff (k - 1) + n * (t (x.1 + 1)).coeff k := by
        intro k
        rw [hi', hε, coeff_add_apply, coeff_T_mul, coeff_C_mul]
      obtain ⟨hh, hl⟩ := highIndex_of_inv hx2
      have hlow := h.low
      have hhigh := h.high
      rw [← hs, hl] at hlow
      rw [← hs, hh] at hhigh
      rw [hcm, hcp, sub_zero]
      refine ⟨fun j k ↦ ?_, fun k ↦ ?_, fun j k hk ↦ ?_, ?_, ?_⟩
      · rw [hentry]
        split_ifs
        · rw [hc]; nlinarith [h.nonneg x.1 (k - 1), h.nonneg (x.1 + 1) k]
        · exact h.nonneg _ k
      · rw [ho, hc]; nlinarith [h.nonneg x.1 (k - 1), h.nonneg (x.1 + 1) k]
      · rw [hentry] at hk
        split_ifs at hk
        · rw [hc] at hk
          by_cases h1 : (t x.1).coeff (k - 1) = 0
          · rw [h1, zero_add] at hk
            have := h.support (x.1 + 1) k (by intro h0; rw [h0, mul_zero] at hk; exact hk rfl)
            constructor <;> linarith [this.1, this.2]
          · have := h.support x.1 (k - 1) h1
            by_cases h2 : (t (x.1 + 1)).coeff k = 0
            · constructor <;> linarith [this.1, this.2]
            · have := h.support (x.1 + 1) k h2
              constructor <;> linarith [this.1, this.2]
        · have := h.support _ k hk
          constructor <;> linarith [this.1, this.2]
      · rw [hl, ho]
        exact hlow
      · rw [hh, hc, add_sub_cancel_right]
        nlinarith [h.nonneg (x.1 + 1) (hi + 1)]
  · -- two classes: `ε = -1`, and `y` is a letter of the other generator
    have hε : layerEps laurentT x y = -1 := by simp [layerEps, hs]
    have hcm : cMinusSign x y = 0 := by simp [cMinusSign, hs]
    have hcp : cPlusSign x y = 0 := by simp [cPlusSign, hs]
    have hy : y.1 = x.1 + 1 := by
      rcases fin_two_cases x.1 y.1 with h' | h'
      · exfalso
        apply hs
        rcases x with ⟨a, u⟩
        rcases y with ⟨b, v⟩
        simp only at h' hxy
        subst h'
        rw [hxy rfl]
      · exact h'
    have hdom : ∀ k, (t x.1).coeff k ≤ (t (x.1 + 1)).coeff k := by
      intro k
      have := h.dominant k
      rwa [hy, add_one_add_one] at this
    have hc : ∀ k, (t' x.1).coeff k = n * (t (x.1 + 1)).coeff k - (t x.1).coeff k := by
      intro k
      rw [hi', hε, coeff_add_apply, coeff_neg_one_mul, coeff_C_mul]
      ring
    have hpos : ∀ k, (0 < (t 0).coeff k ∨ 0 < (t 1).coeff k) → 0 < (t (x.1 + 1)).coeff k := by
      intro k hk
      have h0 := hdom k
      rcases hk with hk | hk
      · rcases fin_two_cases x.1 0 with e | e <;> rw [e] at hk <;> linarith
      · rcases fin_two_cases x.1 1 with e | e <;> rw [e] at hk <;> linarith
    have hboth : ∀ k, (0 < (t 0).coeff k ∨ 0 < (t 1).coeff k) → ∀ j, 0 < (t' j).coeff k := by
      intro k hk j
      have := hpos k hk
      rw [hentry]
      split_ifs
      · rw [hc]; nlinarith [hdom k]
      · exact this
    have hlo : 0 < (t 0).coeff lo ∨ 0 < (t 1).coeff lo := by
      have := h.low; split_ifs at this <;> simp [this]
    have hhi : 0 < (t 0).coeff hi ∨ 0 < (t 1).coeff hi := by
      have := h.high; split_ifs at this <;> simp [this]
    rw [hcm, hcp, sub_zero, add_zero]
    refine ⟨fun j k ↦ ?_, fun k ↦ ?_, fun j k hk ↦ ?_, hboth lo hlo _, hboth hi hhi _⟩
    · rw [hentry]
      split_ifs
      · rw [hc]; nlinarith [hdom k, h.nonneg x.1 k]
      · exact h.nonneg _ k
    · rw [ho, hc]; nlinarith [hdom k, h.nonneg x.1 k]
    · rw [hentry] at hk
      split_ifs at hk
      · rw [hc] at hk
        by_cases h2 : (t (x.1 + 1)).coeff k = 0
        · exact h.support x.1 k (by intro h0; rw [h0, h2] at hk; exact hk (by ring))
        · exact h.support (x.1 + 1) k h2
      · exact h.support _ k hk

/-- The first letter to act, on `e_j` with a letter that is not `T_j^{±1}`. -/
theorem layerInv_first {n : ℤ} (hn : 2 ≤ n) {x : Fin 2 × Bool} {j : Fin 2} (hj : x.1 ≠ j)
    (ε : ℤ[T;T⁻¹]) : LayerInv x (layerMatrix (C n) ε x *ᵥ Pi.single j 1) 0 0 := by
  have hj' : j = x.1 + 1 := by
    rcases fin_two_cases x.1 j with h | h
    · exact absurd h.symm hj
    · exact h
  subst hj'
  set i := x.1
  have ho := mulVec_layerMatrix_other (C n) ε x (Pi.single (i + 1) 1)
  have hs := mulVec_layerMatrix_self (C n) ε x (Pi.single (i + 1) 1)
  have hne : i ≠ i + 1 := (add_one_ne_self i).symm
  rw [Pi.single_eq_same] at ho hs
  rw [Pi.single_eq_of_ne hne, mul_zero, zero_add, mul_one] at hs
  have hentry : ∀ j' k, ((layerMatrix (C n) ε x *ᵥ Pi.single (i + 1) 1) j').coeff k =
      if k = 0 then (if j' = i then n else 1) else 0 := by
    intro j' k
    rcases fin_two_cases i j' with rfl | rfl
    · rw [hs, ← mul_one (C n), coeff_C_mul, coeff_one_laurent]
      by_cases hk : k = 0 <;> simp [hk]
    · rw [ho, coeff_one_laurent]
      simp
  refine ⟨fun j' k ↦ ?_, fun k ↦ ?_, fun j' k hk ↦ ?_, ?_, ?_⟩
  · rw [hentry]; split_ifs <;> omega
  · rw [hentry, hentry]; split_ifs <;> simp_all <;> omega
  · rw [hentry] at hk; split_ifs at hk with h1 <;> simp_all
  · rw [hentry]; split_ifs <;> omega
  · rw [hentry]; split_ifs <;> omega

/-- **The invariant along a reduced word** whose first acting letter is not `T_j^{±1}`, with
`lo = -P⁻(w)` and `hi = P⁺(w)`. -/
theorem layerInv_layerVec {n : ℤ} (hn : 2 ≤ n) {j : Fin 2} :
    ∀ (x : Fin 2 × Bool) (L : List (Fin 2 × Bool)), IsReduced (x :: L) →
      ((x :: L).getLast (by simp)).1 ≠ j →
      LayerInv x (layerVec n (x :: L) j) (-wordPairSum cMinusSign (x :: L))
        (wordPairSum cPlusSign (x :: L)) := by
  intro x L
  induction L generalizing x with
  | nil =>
    intro _ hj
    simpa [layerVec] using layerInv_first hn hj _
  | cons y L ih =>
    intro hred hj
    rw [isReduced_cons_cons] at hred
    have hy := ih y hred.2 (by simpa using hj)
    have hstep := hy.step hn hred.1
    have hv : layerVec n (x :: y :: L) j =
        layerMatrix (C n) (layerEps laurentT x y) x *ᵥ layerVec n (y :: L) j := by
      rw [layerVec, layerVec, layerChain_cons_cons, ← mulVec_mulVec]
      congr 3
    rw [hv, wordPairSum_cons_cons, wordPairSum_cons_cons,
      show -(cMinusSign x y + wordPairSum cMinusSign (y :: L)) =
        -wordPairSum cMinusSign (y :: L) - cMinusSign x y by ring,
      add_comm (cPlusSign x y)]
    exact hstep

/-- **The coefficients of the layers are natural numbers.** -/
theorem coeff_layerVec_nonneg {n : ℤ} (hn : 2 ≤ n) {j : Fin 2} {x : Fin 2 × Bool}
    {L : List (Fin 2 × Bool)} (hred : IsReduced (x :: L))
    (hj : ((x :: L).getLast (by simp)).1 ≠ j) (i : Fin 2) (k : ℤ) :
    0 ≤ (layerVec n (x :: L) j i).coeff k :=
  (layerInv_layerVec hn x L hred hj).nonneg i k

/-- **The extreme layers**: for a reduced word `w` whose first acting letter is not `T_j^{±1}`, the
exponents that occur in the layers of `Φ_w(S_j)` lie in `[-P⁻(w), P⁺(w)]`, and both ends occur. -/
theorem layerVec_extreme {n : ℤ} (hn : 2 ≤ n) {j : Fin 2} {x : Fin 2 × Bool}
    {L : List (Fin 2 × Bool)} (hred : IsReduced (x :: L))
    (hj : ((x :: L).getLast (by simp)).1 ≠ j) :
    (∀ i k, (layerVec n (x :: L) j i).coeff k ≠ 0 →
      -wordPairSum cMinusSign (x :: L) ≤ k ∧ k ≤ wordPairSum cPlusSign (x :: L)) ∧
    (∃ i, (layerVec n (x :: L) j i).coeff (wordPairSum cPlusSign (x :: L)) ≠ 0) ∧
    (∃ i, (layerVec n (x :: L) j i).coeff (-wordPairSum cMinusSign (x :: L)) ≠ 0) := by
  have h := layerInv_layerVec hn x L hred hj
  exact ⟨h.support, ⟨_, h.high.ne'⟩, ⟨_, h.low.ne'⟩⟩

end Matrix
