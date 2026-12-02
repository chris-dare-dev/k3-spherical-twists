/-
Copyright (c) 2026 Chris Dare. All rights reserved.
Released under the MIT license.
-/
import K3Twists.GroupTheory.GroupAction.TwistSystem.GeneratorNorm

/-!
# Reduced words by syllables

A word in the letters `T_a` is written by its *syllables*, a list `[(a₁, n₁), …, (a_r, n_r)]`
standing for `T_{a₁}^{n₁} ⋯ T_{a_r}^{n_r}` (`HomTwistSystem.sylWord`; the last syllable acts first).
It is *reduced* if consecutive syllables have different letters and no exponent is zero; it
*ends at* `a_r` and *starts at* `a₁`, and the empty word ends and starts nowhere. Its syllables
are *long* (of at least `L` letters) if `|n_i| ≥ L` for all `i`.

## Main definitions

* `Syllables.IsReduced`, `Syllables.IsLong L`, `Syllables.EndsAt`, `Syllables.StartsAt`;
* `Syllables.inv`: the word of the inverse, `[(a_r, -n_r), …, (a₁, -n₁)]`.

## Main results

* `HomTwistSystem.sylWord_append`, `HomTwistSystem.sylWord_inv`: the element of a concatenation and
  of the inverse word;
* `Syllables.isLong_append_singleton`, `Syllables.isLong_cons`: a long word with one more syllable
  at the end or at the start;
* `Syllables.isLong_inv`, `Syllables.startsAt_inv`, `Syllables.endsAt_inv`: inverting a word keeps
  it reduced and long and exchanges its two ends.
-/

namespace Syllables

variable {α : Type*}

/-- A word by syllables is **reduced** if consecutive letters differ and no exponent is zero. -/
def IsReduced (w : List (α × ℤ)) : Prop :=
  w.IsChain (fun s t => s.1 ≠ t.1) ∧ ∀ s ∈ w, s.2 ≠ 0

/-- A reduced word all of whose syllables have at least `L` letters. -/
def IsLong (L : ℕ) (w : List (α × ℤ)) : Prop :=
  IsReduced w ∧ ∀ s ∈ w, L ≤ s.2.natAbs

/-- The word **ends at** `b`: its last syllable is a power of `T_b`. -/
def EndsAt (w : List (α × ℤ)) (b : α) : Prop := ∃ s ∈ w.getLast?, s.1 = b

/-- The word **starts at** `b`: its first syllable is a power of `T_b`. -/
def StartsAt (w : List (α × ℤ)) (b : α) : Prop := ∃ s ∈ w.head?, s.1 = b

/-- The word of the inverse element: the syllables in reverse order with opposite exponents. -/
def inv (w : List (α × ℤ)) : List (α × ℤ) := (w.map fun s => (s.1, -s.2)).reverse

@[simp] lemma not_endsAt_nil (b : α) : ¬ EndsAt [] b := by simp [EndsAt]

@[simp] lemma not_startsAt_nil (b : α) : ¬ StartsAt [] b := by simp [StartsAt]

@[simp] lemma endsAt_append_singleton (w : List (α × ℤ)) (s : α × ℤ) (b : α) :
    EndsAt (w ++ [s]) b ↔ s.1 = b := by
  simp [EndsAt]

@[simp] lemma startsAt_cons (w : List (α × ℤ)) (s : α × ℤ) (b : α) :
    StartsAt (s :: w) b ↔ s.1 = b := by
  simp [StartsAt]

lemma isReduced_nil : IsReduced ([] : List (α × ℤ)) := ⟨List.isChain_nil, by simp⟩

lemma isLong_nil (L : ℕ) : IsLong L ([] : List (α × ℤ)) := ⟨isReduced_nil, by simp⟩

lemma IsLong.isReduced {L : ℕ} {w : List (α × ℤ)} (h : IsLong L w) : IsReduced w := h.1

lemma IsLong.mono {L L' : ℕ} (hL : L' ≤ L) {w : List (α × ℤ)} (h : IsLong L w) : IsLong L' w :=
  ⟨h.1, fun s hs => hL.trans (h.2 s hs)⟩

lemma isReduced_append_singleton (w : List (α × ℤ)) (s : α × ℤ) :
    IsReduced (w ++ [s]) ↔ IsReduced w ∧ ¬ EndsAt w s.1 ∧ s.2 ≠ 0 := by
  unfold IsReduced EndsAt
  rw [List.isChain_append]
  simp only [List.isChain_singleton, List.head?_cons, Option.mem_def, Option.some.injEq,
    forall_eq', List.mem_append, List.mem_singleton, true_and, not_exists, not_and]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩
    exact ⟨⟨h1, fun t ht => h3 t (Or.inl ht)⟩, fun t ht => h2 t ht, h3 s (Or.inr rfl)⟩
  · rintro ⟨⟨h1, h3⟩, h2, h4⟩
    refine ⟨⟨h1, fun t ht => h2 t ht⟩, ?_⟩
    rintro t (ht | rfl)
    · exact h3 t ht
    · exact h4

lemma isLong_append_singleton (L : ℕ) (w : List (α × ℤ)) (s : α × ℤ) :
    IsLong L (w ++ [s]) ↔ IsLong L w ∧ ¬ EndsAt w s.1 ∧ s.2 ≠ 0 ∧ L ≤ s.2.natAbs := by
  unfold IsLong
  rw [isReduced_append_singleton]
  simp only [List.mem_append, List.mem_singleton]
  constructor
  · rintro ⟨⟨h1, h2, h3⟩, h4⟩
    exact ⟨⟨h1, fun t ht => h4 t (Or.inl ht)⟩, h2, h3, h4 s (Or.inr rfl)⟩
  · rintro ⟨⟨h1, h4⟩, h2, h3, h5⟩
    refine ⟨⟨h1, h2, h3⟩, ?_⟩
    rintro t (ht | rfl)
    · exact h4 t ht
    · exact h5

lemma isReduced_cons (w : List (α × ℤ)) (s : α × ℤ) :
    IsReduced (s :: w) ↔ ¬ StartsAt w s.1 ∧ s.2 ≠ 0 ∧ IsReduced w := by
  unfold IsReduced StartsAt
  rw [List.isChain_cons]
  simp only [List.mem_cons, forall_eq_or_imp, not_exists, not_and]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3, h4⟩
    exact ⟨fun t ht h => h1 t ht h.symm, h3, h2, h4⟩
  · rintro ⟨h1, h3, h2, h4⟩
    exact ⟨⟨fun t ht h => h1 t ht h.symm, h2⟩, h3, h4⟩

lemma isLong_cons (L : ℕ) (w : List (α × ℤ)) (s : α × ℤ) :
    IsLong L (s :: w) ↔ ¬ StartsAt w s.1 ∧ s.2 ≠ 0 ∧ L ≤ s.2.natAbs ∧ IsLong L w := by
  unfold IsLong
  rw [isReduced_cons]
  simp only [List.mem_cons, forall_eq_or_imp]
  tauto

@[simp] lemma inv_nil : inv ([] : List (α × ℤ)) = [] := rfl

lemma inv_cons (s : α × ℤ) (w : List (α × ℤ)) : inv (s :: w) = inv w ++ [(s.1, -s.2)] := by
  simp [inv]

lemma inv_append_singleton (w : List (α × ℤ)) (s : α × ℤ) :
    inv (w ++ [s]) = (s.1, -s.2) :: inv w := by
  simp [inv]

@[simp] lemma inv_eq_nil_iff {w : List (α × ℤ)} : inv w = [] ↔ w = [] := by simp [inv]

lemma startsAt_inv (w : List (α × ℤ)) (b : α) : StartsAt (inv w) b ↔ EndsAt w b := by
  rcases List.eq_nil_or_concat w with rfl | ⟨w', s, rfl⟩
  · simp
  · rw [List.concat_eq_append, inv_append_singleton, startsAt_cons, endsAt_append_singleton]

lemma endsAt_inv (w : List (α × ℤ)) (b : α) : EndsAt (inv w) b ↔ StartsAt w b := by
  cases w with
  | nil => simp
  | cons s w => rw [inv_cons, endsAt_append_singleton, startsAt_cons]

lemma isLong_inv (L : ℕ) (w : List (α × ℤ)) : IsLong L (inv w) ↔ IsLong L w := by
  unfold IsLong IsReduced inv
  rw [List.isChain_reverse, List.isChain_map]
  simp only [List.mem_reverse, List.mem_map, forall_exists_index, and_imp,
    forall_apply_eq_imp_iff₂, ne_eq, neg_eq_zero, Int.natAbs_neg]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩
    exact ⟨⟨h1.imp fun _ _ h e => h e.symm, h2⟩, h3⟩
  · rintro ⟨⟨h1, h2⟩, h3⟩
    exact ⟨⟨h1.imp fun _ _ h e => h e.symm, h2⟩, h3⟩

lemma isReduced_inv (w : List (α × ℤ)) : IsReduced (inv w) ↔ IsReduced w := by
  have := isLong_inv 0 w
  simpa [IsLong] using this

end Syllables

namespace HomTwistSystem

variable {G Obj ι α : Type*} [Group G] [MulAction G Obj] (H : HomTwistSystem G Obj ι α)

lemma sylWord_append (l l' : List (α × ℤ)) :
    H.sylWord (l ++ l') = H.sylWord l * H.sylWord l' := by
  induction l with
  | nil => simp
  | cons p l ih => rw [List.cons_append, sylWord_cons, sylWord_cons, ih, mul_assoc]

@[simp] lemma sylWord_singleton (p : α × ℤ) : H.sylWord [p] = H.T p.1 ^ p.2 := by
  simp [sylWord_cons]

/-- The element of the inverse word is the inverse element. -/
lemma sylWord_inv (l : List (α × ℤ)) : H.sylWord (Syllables.inv l) = (H.sylWord l)⁻¹ := by
  induction l with
  | nil => simp
  | cons p l ih =>
    rw [Syllables.inv_cons, sylWord_append, ih, sylWord_singleton, sylWord_cons, mul_inv_rev,
      zpow_neg]

end HomTwistSystem
