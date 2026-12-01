/-
Copyright (c) 2026 Chris Dare. All rights reserved.
Released under the MIT license.
-/
import Mathlib.Data.List.Rotate
import Mathlib.GroupTheory.FreeGroup.Center
import Mathlib.GroupTheory.FreeGroup.CyclicallyReduced
import Mathlib.Tactic.Group

/-!
# Conjugacy, centralizers and roots in a free group

Three facts about a free group `FreeGroup α` that a normal form for words needs:

* the elements commuting with a conjugate `w a w⁻¹` of a generator are its powers
  (`FreeGroup.commute_conj_of_iff`), from Mathlib's `FreeGroup.centralizer_of`;
* square roots are unique (`FreeGroup.eq_of_sq_eq_sq`), from Mathlib's instance
  `HasUniqueRoots (FreeGroup α)`;
* two elements are conjugate exactly when the cyclic reductions of their reduced words are
  rotations of each other (`FreeGroup.isConj_iff_isRotated_reduceCyclically`).

The third is proved by conjugating with one letter at a time: conjugation by a letter changes the
cyclic reduction by at most one rotation (`FreeGroup.isRotated_reduceCyclically_conj_mk`).

The same statements hold in any group `G` with a free basis, an isomorphism
`e : FreeGroup α ≃* G` (`FreeGroup.commute_conj_basis_iff`,
`FreeGroup.eq_of_sq_eq_sq_of_mulEquiv`).

A word all of whose letters are positive is reduced (`FreeGroup.isReduced_of_forall_snd`), so its
element has it as reduced word (`FreeGroup.toWord_mk_of_forall_snd`).
-/

open List

namespace FreeGroup

variable {α : Type*}


/-! ### Centralizers of conjugates of generators -/

/-- **The centralizer of a conjugate of a generator.** An element commutes with `w a w⁻¹` exactly
when it is a power of `w a w⁻¹`. -/
theorem commute_conj_of_iff (w : FreeGroup α) (a : α) {x : FreeGroup α} :
    Commute (w * of a * w⁻¹) x ↔ ∃ n : ℤ, x = (w * of a * w⁻¹) ^ n := by
  constructor
  · intro h
    have h' : Commute (of a) (w⁻¹ * x * w) := by
      have := (Commute.conj_iff w⁻¹).2 h
      simpa [mul_assoc] using this
    obtain ⟨n, hn⟩ := commute_of_iff.1 h'
    have hn' : of a ^ n = w⁻¹ * x * w := hn
    refine ⟨n, ?_⟩
    rw [conj_zpow, hn']
    group
  · rintro ⟨n, rfl⟩
    exact Commute.zpow_right (Commute.refl _) n

/-- The centralizer of `w a w⁻¹` is the cyclic group it generates. -/
theorem centralizer_conj_of (w : FreeGroup α) (a : α) :
    Subgroup.centralizer {w * of a * w⁻¹} = Subgroup.zpowers (w * of a * w⁻¹) := by
  ext x
  rw [Subgroup.mem_centralizer_singleton_iff, Subgroup.mem_zpowers_iff]
  change Commute x _ ↔ _
  rw [Commute.symm_iff, commute_conj_of_iff]
  exact exists_congr fun _ => eq_comm

/-- **The centralizer of a conjugate of a basis element**, in a group with a free basis
`e : FreeGroup α ≃* G`. -/
theorem commute_conj_basis_iff {G : Type*} [Group G] (e : FreeGroup α ≃* G) (w : G) (a : α)
    {x : G} : Commute (w * e (of a) * w⁻¹) x ↔ ∃ n : ℤ, x = (w * e (of a) * w⁻¹) ^ n := by
  have key := commute_conj_of_iff (e.symm w) a (x := e.symm x)
  have h1 : w * e (of a) * w⁻¹ = e (e.symm w * of a * (e.symm w)⁻¹) := by simp
  rw [h1]
  constructor
  · intro h
    obtain ⟨n, hn⟩ := key.1 (by simpa using Commute.map h e.symm.toMonoidHom)
    exact ⟨n, by rw [← map_zpow, ← hn, MulEquiv.apply_symm_apply]⟩
  · rintro ⟨n, rfl⟩
    exact Commute.zpow_right (Commute.refl _) n

/-! ### Square roots -/

/-- **Square roots are unique** in a free group. -/
theorem eq_of_sq_eq_sq {x y : FreeGroup α} (h : x ^ 2 = y ^ 2) : x = y :=
  pow_left_injective two_ne_zero h

/-- Square roots are unique in a group with a free basis. -/
theorem eq_of_sq_eq_sq_of_mulEquiv {G : Type*} [Group G] (e : FreeGroup α ≃* G) {x y : G}
    (h : x ^ 2 = y ^ 2) : x = y := by
  have : e.symm x = e.symm y := eq_of_sq_eq_sq (by rw [← map_pow, ← map_pow, h])
  simpa using congrArg e this

/-! ### Words and letters -/

/-- A word whose letters are all positive is reduced. -/
theorem isReduced_of_forall_snd {L : List (α × Bool)} (h : ∀ p ∈ L, p.2 = true) :
    IsReduced L := by
  induction L with
  | nil => exact IsReduced.nil
  | cons a L ih =>
    cases L with
    | nil => exact IsReduced.singleton
    | cons b L =>
      refine isReduced_cons_cons.2 ⟨fun _ => ?_, ih fun p hp => h p (mem_cons_of_mem _ hp)⟩
      rw [h a mem_cons_self, h b (mem_cons_of_mem _ mem_cons_self)]

/-- The two ends of a reduced word `L ++ [b]`. -/
lemma isReduced_append_singleton {L : List (α × Bool)} {b : α × Bool} (hL : IsReduced L)
    (hb : ∀ a ∈ L.getLast?, a.1 = b.1 → a.2 = b.2) : IsReduced (L ++ [b]) := by
  unfold IsReduced at *
  rw [isChain_append]
  exact ⟨hL, isChain_singleton _, fun a ha c hc => by simp at hc; subst hc; exact hb a ha⟩

/-- The inverse of a one-letter word. -/
lemma inv_mk_singleton (l : α × Bool) : (mk [l])⁻¹ = mk [(l.1, !l.2)] := by
  rw [inv_mk]; rfl

/-- A letter followed by its inverse. -/
lemma mk_singleton_eq_inv {l f : α × Bool} (h : l.1 = f.1 ∧ l.2 = !f.2) :
    mk [l] = (mk [f])⁻¹ := by
  rw [inv_mk_singleton]
  obtain ⟨l1, l2⟩ := l
  obtain ⟨h1, h2⟩ := h
  simp only at h1 h2
  subst h1 h2
  rfl

/-- Two letters that do not cancel. -/
lemma rel_of_not_inv {l f : α × Bool} (h : ¬(l.1 = f.1 ∧ l.2 = !f.2)) :
    l.1 = f.1 → l.2 = f.2 := by
  obtain ⟨l1, l2⟩ := l
  obtain ⟨f1, f2⟩ := f
  intro he
  simp only at he h ⊢
  subst he
  cases l2 <;> cases f2 <;> simp_all

/-- `w l⁻¹` is reduced when the last letter of `w` is not `l`. -/
lemma rel_inv_of_ne {e l : α × Bool} (h : l ≠ e) : e.1 = (l.1, !l.2).1 → e.2 = (l.1, !l.2).2 := by
  obtain ⟨l1, l2⟩ := l
  obtain ⟨e1, e2⟩ := e
  intro he
  simp only at he h ⊢
  subst he
  cases l2 <;> cases e2 <;> simp_all

/-- `w c⁻¹ l⁻¹` is reduced when `l c` is. -/
lemma rel_last_of_not_inv {l c : α × Bool} (h : ¬(l.1 = c.1 ∧ l.2 = !c.2)) :
    (c.1, !c.2).1 = (l.1, !l.2).1 → (c.1, !c.2).2 = (l.1, !l.2).2 := by
  obtain ⟨l1, l2⟩ := l
  obtain ⟨c1, c2⟩ := c
  intro he
  simp only at he h ⊢
  subst he
  cases l2 <;> cases c2 <;> simp_all

/-- The `n`-th power of a word is its `n`-fold concatenation. -/
theorem mk_pow (L : List (α × Bool)) (n : ℕ) : mk L ^ n = mk (replicate n L).flatten := by
  induction n with
  | zero => simp [one_eq_mk]
  | succ n ih => rw [pow_succ, ih, mul_mk, replicate_succ', flatten_concat]

/-- `C W C⁻¹` as a word. -/
lemma conj_mk (C W : List (α × Bool)) : mk C * mk W * (mk C)⁻¹ = mk (C ++ W ++ invRev C) := by
  rw [inv_mk, mul_mk, mul_mk]

/-! ### Cyclic reduction and conjugacy -/

section Conjugacy

variable [DecidableEq α]

/-- A word of positive letters is the reduced word of its element. -/
theorem toWord_mk_of_forall_snd {L : List (α × Bool)} (h : ∀ p ∈ L, p.2 = true) :
    (mk L).toWord = L := by
  rw [toWord_mk, (isReduced_of_forall_snd h).reduce_eq]

/-- The reduced word of `mk L` for a reduced word `L`. -/
lemma toWord_mk_of_isReduced {L : List (α × Bool)} (h : IsReduced L) : (mk L).toWord = L := by
  rw [toWord_mk, h.reduce_eq]

/-- A cyclically reduced word is its own cyclic reduction. -/
theorem reduceCyclically_eq_self {L : List (α × Bool)} (h : IsCyclicallyReduced L) :
    reduceCyclically L = L := by
  induction L using List.bidirectionalRec with
  | nil => simp
  | singleton => simp
  | cons_append a l b _ =>
    rw [reduceCyclically.cons_append]
    split_ifs with hc
    · exfalso
      obtain ⟨h1, h2⟩ := hc
      have := h.2 b (by rw [Option.mem_def, ← cons_append, getLast?_concat]) a (by simp) h1
      rw [this] at h2
      cases b.2 <;> simp_all
    · simp

/-- `C R C⁻¹` with `R` cyclically reduced and the whole word reduced has cyclic reduction `R`. -/
theorem reduceCyclically_append_invRev {C R : List (α × Bool)} (hR : IsCyclicallyReduced R)
    (h : IsReduced (C ++ R ++ invRev C)) : reduceCyclically (C ++ R ++ invRev C) = R := by
  induction C with
  | nil => simpa using reduceCyclically_eq_self hR
  | cons c C ih =>
    have e : c :: C ++ R ++ invRev (c :: C) = c :: ((C ++ R ++ invRev C) ++ [(c.1, !c.2)]) := by
      simp [invRev]
    rw [e, reduceCyclically.cons_append]
    split_ifs with hc
    · exact ih (h.infix ⟨[c], [(c.1, !c.2)], by rw [e]; simp⟩)
    · exact absurd ⟨rfl, by simp⟩ hc

omit [DecidableEq α] in
/-- A one-step rotation of a cyclically reduced word is cyclically reduced. -/
lemma isCyclicallyReduced_rotate_one {f : α × Bool} {R : List (α × Bool)}
    (h : IsCyclicallyReduced (f :: R)) : IsCyclicallyReduced (R ++ [f]) := by
  have hR : IsReduced R := h.1.infix ⟨[f], [], by simp⟩
  refine ⟨isReduced_append_singleton hR fun a ha => ?_, fun a ha b hb => ?_⟩
  · have : (f :: R).getLast? = some a := by
      cases R with
      | nil => simp at ha
      | cons _ _ => simpa [getLast?_cons_cons] using ha
    exact h.2 a this f (by simp)
  · rw [Option.mem_def, getLast?_concat, Option.some.injEq] at ha
    subst ha
    cases R with
    | nil =>
      simp at hb
      subst hb
      exact fun _ => rfl
    | cons r R =>
      simp at hb
      subst hb
      exact (isReduced_cons_cons.1 h.1).1

omit [DecidableEq α] in
/-- The other one-step rotation of a cyclically reduced word is cyclically reduced. -/
lemma isCyclicallyReduced_rotate_last {e : α × Bool} {R : List (α × Bool)}
    (h : IsCyclicallyReduced (R ++ [e])) : IsCyclicallyReduced (e :: R) := by
  have hR : IsReduced R := h.1.infix ⟨[], [e], by simp⟩
  have hchain := h.1
  unfold IsReduced at hchain
  rw [isChain_append] at hchain
  refine ⟨?_, fun a ha b hb => ?_⟩
  · cases R with
    | nil => exact IsReduced.singleton
    | cons r R' =>
      refine isReduced_cons_cons.2 ⟨fun h1 => ?_, hR⟩
      exact h.2 e (by rw [Option.mem_def, getLast?_concat]) r (by simp) h1
  · rw [Option.mem_def, head?_cons, Option.some.injEq] at hb
    subst hb
    cases R with
    | nil =>
      simp at ha
      subst ha
      exact fun _ => rfl
    | cons r R' =>
      have ha' : (r :: R').getLast? = some a := by simpa [getLast?_cons_cons] using ha
      exact hchain.2.2 a ha' e (by simp)

/-- **Conjugation by one letter, on words.** For `R` cyclically reduced and `C R C⁻¹` reduced, the
cyclic reduction of `l C R C⁻¹ l⁻¹` is a rotation of `R`. -/
theorem isRotated_reduceCyclically_conj_mk_append {l : α × Bool} {C R : List (α × Bool)}
    (hR : IsCyclicallyReduced R) (hW : IsReduced (C ++ R ++ invRev C)) :
    reduceCyclically (mk [l] * mk (C ++ R ++ invRev C) * (mk [l])⁻¹).toWord ~r R := by
  cases C with
  | cons c C₁ =>
    have eW : c :: C₁ ++ R ++ invRev (c :: C₁) =
        c :: ((C₁ ++ R ++ invRev C₁) ++ [(c.1, !c.2)]) := by
      simp [invRev]
    by_cases h1 : l.1 = c.1 ∧ l.2 = !c.2
    · -- `l = c⁻¹` cancels the first letter of the conjugator.
      have hV : IsReduced (C₁ ++ R ++ invRev C₁) :=
        hW.infix ⟨[c], [(c.1, !c.2)], by rw [eW]; simp⟩
      have hmk : mk (c :: C₁ ++ R ++ invRev (c :: C₁)) =
          mk [c] * mk (C₁ ++ R ++ invRev C₁) * (mk [c])⁻¹ := by
        rw [conj_mk, eW]; simp [invRev]
      rw [hmk, mk_singleton_eq_inv h1,
        show (mk [c])⁻¹ * (mk [c] * mk (C₁ ++ R ++ invRev C₁) * (mk [c])⁻¹) * (mk [c])⁻¹⁻¹ =
          mk (C₁ ++ R ++ invRev C₁) by group,
        toWord_mk_of_isReduced hV, reduceCyclically_append_invRev hR hV]
    · -- No cancellation.
      have e2 : l :: c :: C₁ ++ R ++ invRev (l :: c :: C₁) =
          l :: c :: ((C₁ ++ R ++ invRev C₁) ++ [(c.1, !c.2)]) ++ [(l.1, !l.2)] := by
        simp [invRev]
      have hV : IsReduced ((l :: c :: C₁) ++ R ++ invRev (l :: c :: C₁)) := by
        rw [e2]
        refine isReduced_append_singleton (isReduced_cons_cons.2 ⟨rel_of_not_inv h1, eW ▸ hW⟩)
          fun a ha => ?_
        rw [Option.mem_def, getLast?_cons_cons, ← cons_append, getLast?_concat,
          Option.some.injEq] at ha
        subst ha
        exact rel_last_of_not_inv h1
      have : mk [l] * mk (c :: C₁ ++ R ++ invRev (c :: C₁)) * (mk [l])⁻¹ =
          mk ((l :: c :: C₁) ++ R ++ invRev (l :: c :: C₁)) := by
        rw [conj_mk [l]]
        congr 1
        simp [invRev]
      rw [this, toWord_mk_of_isReduced hV, reduceCyclically_append_invRev hR hV]
  | nil =>
    simp only [nil_append, invRev_empty, append_nil] at hW ⊢
    cases R with
    | nil => rw [← one_eq_mk, mul_one, mul_inv_cancel, toWord_one, reduceCyclically.nil]
    | cons f R₁ =>
      obtain ⟨R₂, e, hRe⟩ : ∃ R₂ e, f :: R₁ = R₂ ++ [e] :=
        ⟨_, _, (dropLast_append_getLast (cons_ne_nil f R₁)).symm⟩
      by_cases h1 : l.1 = f.1 ∧ l.2 = !f.2
      · -- `l = f⁻¹` cancels the first letter.
        have hR' : IsCyclicallyReduced (R₁ ++ [f]) := isCyclicallyReduced_rotate_one hR
        have e1 : mk (f :: R₁) = mk [f] * mk R₁ := by rw [mul_mk]; rfl
        rw [e1, mk_singleton_eq_inv h1,
          show (mk [f])⁻¹ * (mk [f] * mk R₁) * (mk [f])⁻¹⁻¹ = mk R₁ * mk [f] by group, mul_mk,
          toWord_mk_of_isReduced hR'.1, reduceCyclically_eq_self hR']
        exact isRotated_concat f R₁
      · by_cases h2 : l = e
        · -- `l⁻¹` cancels the last letter.
          rw [hRe] at hR ⊢
          have hR' : IsCyclicallyReduced (e :: R₂) := isCyclicallyReduced_rotate_last hR
          rw [← mul_mk, h2, show mk [e] * (mk R₂ * mk [e]) * (mk [e])⁻¹ = mk [e] * mk R₂ by group,
            mul_mk, show [e] ++ R₂ = e :: R₂ from rfl, toWord_mk_of_isReduced hR'.1,
            reduceCyclically_eq_self hR']
          exact (isRotated_concat e R₂).symm
        · -- No cancellation.
          have hV : IsReduced ([l] ++ (f :: R₁) ++ invRev [l]) := by
            refine isReduced_append_singleton (isReduced_cons_cons.2 ⟨rel_of_not_inv h1, hR.1⟩)
              fun a ha => ?_
            have : (l :: f :: R₁).getLast? = some e := by
              rw [getLast?_cons_cons, hRe, getLast?_concat]
            rw [Option.mem_def] at ha
            obtain rfl : a = e := Option.some_injective _ (ha.symm.trans this)
            beta_reduce
            exact rel_inv_of_ne h2
          rw [conj_mk, toWord_mk_of_isReduced hV, reduceCyclically_append_invRev hR hV]

/-- **Conjugation by one letter.** The cyclic reduction of `l x l⁻¹` is a rotation of the cyclic
reduction of `x`. -/
theorem isRotated_reduceCyclically_conj_mk (l : α × Bool) (x : FreeGroup α) :
    reduceCyclically (mk [l] * x * (mk [l])⁻¹).toWord ~r reduceCyclically x.toWord := by
  have hW := reduceCyclically.conj_conjugator_reduceCyclically x.toWord
  have hred : IsReduced (reduceCyclically.conjugator x.toWord ++ reduceCyclically x.toWord ++
      invRev (reduceCyclically.conjugator x.toWord)) := by
    rw [hW]; exact isReduced_toWord
  have h := isRotated_reduceCyclically_conj_mk_append (l := l)
    (reduceCyclically.isCyclicallyReduced isReduced_toWord) hred
  rwa [hW, mk_toWord] at h

/-- Conjugation by any element changes the cyclic reduction by a rotation. -/
theorem isRotated_reduceCyclically_conj (g x : FreeGroup α) :
    reduceCyclically (g * x * g⁻¹).toWord ~r reduceCyclically x.toWord := by
  induction g using FreeGroup.induction_on generalizing x with
  | one => simpa using IsRotated.refl _
  | of a => exact isRotated_reduceCyclically_conj_mk (a, true) x
  | inv_of a _ =>
    have e : (of a)⁻¹ = mk [(a, false)] := inv_mk_singleton (a, true)
    rw [e]
    exact isRotated_reduceCyclically_conj_mk (a, false) x
  | mul g h ihg ihh =>
    have e : g * h * x * (g * h)⁻¹ = g * (h * x * h⁻¹) * g⁻¹ := by group
    rw [e]
    exact (ihg _).trans (ihh x)

/-- An element is conjugate to the element of its cyclic reduction. -/
theorem isConj_mk_reduceCyclically (x : FreeGroup α) :
    IsConj x (mk (reduceCyclically x.toWord)) := by
  have hx : mk (reduceCyclically.conjugator x.toWord) * mk (reduceCyclically x.toWord) *
      (mk (reduceCyclically.conjugator x.toWord))⁻¹ = x := by
    rw [conj_mk, reduceCyclically.conj_conjugator_reduceCyclically, mk_toWord]
  have : IsConj (mk (reduceCyclically.conjugator x.toWord) * mk (reduceCyclically x.toWord) *
      (mk (reduceCyclically.conjugator x.toWord))⁻¹) (mk (reduceCyclically x.toWord)) :=
    isConj_iff.2 ⟨(mk (reduceCyclically.conjugator x.toWord))⁻¹, by group⟩
  rwa [hx] at this

omit [DecidableEq α] in
/-- Two words that are rotations of each other give conjugate elements. -/
theorem isConj_mk_of_isRotated {L L' : List (α × Bool)} (h : L ~r L') :
    IsConj (mk L) (mk L') := by
  obtain ⟨n, rfl⟩ := h
  rw [rotate_eq_drop_append_take_mod]
  conv_lhs => rw [← take_append_drop (n % L.length) L]
  refine isConj_iff.2 ⟨(mk (take (n % L.length) L))⁻¹, ?_⟩
  rw [← mul_mk, ← mul_mk]
  group

/-- **Conjugacy in a free group.** Two elements are conjugate exactly when the cyclic reductions of
their reduced words are rotations of each other. -/
theorem isConj_iff_isRotated_reduceCyclically {x y : FreeGroup α} :
    IsConj x y ↔ reduceCyclically x.toWord ~r reduceCyclically y.toWord := by
  constructor
  · intro h
    obtain ⟨g, rfl⟩ := isConj_iff.1 h
    exact (isRotated_reduceCyclically_conj g x).symm
  · intro h
    exact ((isConj_mk_reduceCyclically x).trans (isConj_mk_of_isRotated h)).trans
      (isConj_mk_reduceCyclically y).symm

end Conjugacy

end FreeGroup
