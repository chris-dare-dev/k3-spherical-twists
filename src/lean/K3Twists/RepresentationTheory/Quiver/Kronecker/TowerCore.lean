/-
Copyright (c) 2026 Chris Dare. All rights reserved.
Released under the MIT license.
-/
import K3Twists.RepresentationTheory.Quiver.Kronecker.ShortExact

/-!
# The core of a tower in the preprojective model

Let `M` be a representation of the doubled Kronecker quiver with the preprojective relations and
`e(M) = dim Ext¹(M, M) = 2`, and `0 = M_0 ≤ M_1 ≤ ⋯ ≤ M_n = M` a flag of subrepresentations whose
factors `A_k = M_{k+1}/M_k` are rigid and have no maps `A_a → A_b` for `a < b` (an HN filtration
is of this kind). For `a < b` write `M_{(a, b]} = M_b / M_a`, the subquotient with the factors
`A_a, …, A_{b-1}`. **The non-rigid subquotients are exactly those containing one interval**: there
are unique `lo + 1 < hi` with `M_{(a, b]}` not rigid if and only if `a ≤ lo` and `hi ≤ b`
(`DoubledRep.exists_unique_core`). The interval `(lo, hi]` is the core of the tower; it has at
least two factors, every proper subinterval of it is rigid, and its subquotient is semirigid.

Mukai's inequality makes `e` monotone on intervals, which gives the types of the cuts of `M` and an
interval `(k**, k*]` that every non-rigid interval contains. That this interval is itself not rigid
does not follow from dimensions alone (two overlapping minimal non-rigid intervals are consistent
with every count); the proof works with classes. It uses three cuts of a flag
`M_p ≤ M_k ≤ M` (`DoubledRep.ShortExact.false_of_flag`): every class of `M_k` extends to `M`
compatibly with the cut at `k`; every class of `M` vanishes on `M_p` (the cut at `p` has rigid
`M_p` and no defect); and so every class of `M_k` vanishes on `M_p`, which the cut of `M_k` at `p`
forbids when `M_p` and `M_k/M_p` are rigid and `M_k` is not.

## Main results

* `DoubledRep.exists_unique_core_of_flag`: the combinatorial core, for a monotone family of
  intervals satisfying the exclusions that the cuts give.
* `DoubledRep.ShortExact.false_of_flag`: the class-level step.
* `DoubledRep.Hom_subquotient_eq_bot`: no maps between consecutive intervals, by dévissage.
* `DoubledRep.selfExtDim_subquotient_le`: `e` is monotone on intervals.
* `DoubledRep.exists_unique_core`: **the core of a tower**.

## Tags

preprojective algebra, Kronecker quiver, semirigid, tower, Mukai's lemma, Harder–Narasimhan
-/

namespace Quiver.Kronecker.DoubledRep

open Module

/-! ### The combinatorial core -/

/-- **The combinatorial core of a tower.** Let `NR a b` ("the interval `(a, b]` is not rigid") be
a relation on intervals of `{0, …, n}` that is monotone under enlarging intervals, holds for
`(0, n]`, fails for intervals of length one, never holds for both halves of a cut of `(0, n]`, and
admits no flag `0 < p < k < n` with `(0, p]` and `(p, k]` rigid but `(0, k]` and `(p, n]` not.
Then there is a unique interval `(lo, hi]` of length at least two such that `(a, b]` is not rigid
exactly when it contains `(lo, hi]`. -/
theorem exists_unique_core_of_flag {n : ℕ} (NR : ℕ → ℕ → Prop) (lt : ∀ a b, NR a b → a < b)
    (mono : ∀ a b a' b', a' ≤ a → b ≤ b' → b' ≤ n → NR a b → NR a' b') (full : NR 0 n)
    (single : ∀ a, ¬NR a (a + 1)) (excl : ∀ k, k < n → NR 0 k → NR k n → False)
    (flag : ∀ p k, 0 < p → p < k → k < n → ¬NR 0 p → NR 0 k → NR p n → ¬NR p k → False) :
    ∃! q : ℕ × ℕ, q.1 + 1 < q.2 ∧ q.2 ≤ n ∧ ∀ a b, b ≤ n → (NR a b ↔ a ≤ q.1 ∧ q.2 ≤ b) := by
  classical
  have hn : ∃ k, NR 0 k := ⟨n, full⟩
  obtain ⟨ks, hks, hks_min⟩ : ∃ ks, NR 0 ks ∧ ∀ k, NR 0 k → ks ≤ k :=
    ⟨Nat.find hn, Nat.find_spec hn, fun _ hk ↦ Nat.find_min' hn hk⟩
  have hks_le : ks ≤ n := hks_min n full
  obtain ⟨kss, hkss, hkss_max⟩ : ∃ kss, NR kss n ∧ ∀ a, NR a n → a ≤ kss :=
    ⟨Nat.findGreatest (fun a ↦ NR a n) n,
      Nat.findGreatest_spec (P := fun a ↦ NR a n) (Nat.zero_le n) full,
      fun a ha ↦ Nat.le_findGreatest (lt a n ha).le ha⟩
  have hlt : kss < ks := by
    by_contra h
    push Not at h
    exact excl ks (h.trans_lt (lt _ _ hkss)) hks (mono kss n ks n h le_rfl le_rfl hkss)
  have hcore : NR kss ks := by
    rcases hks_le.lt_or_eq with hks_lt | hks_eq
    · by_contra hc
      obtain ⟨m, hm, hm_max⟩ : ∃ m, NR m ks ∧ ∀ a, NR a ks → a ≤ m :=
        ⟨Nat.findGreatest (fun a ↦ NR a ks) ks,
          Nat.findGreatest_spec (P := fun a ↦ NR a ks) (Nat.zero_le ks) hks,
          fun a ha ↦ Nat.le_findGreatest (lt a ks ha).le ha⟩
      have hmn : NR m n := mono m ks m n le_rfl hks_le le_rfl hm
      have hm_lt : m < kss := lt_of_le_of_ne (hkss_max m hmn) fun h ↦ hc (h ▸ hm)
      have hm1 : m + 1 < ks := by
        rcases (Nat.succ_le_of_lt (lt _ _ hm)).lt_or_eq with h | h
        · exact h
        · exact (single m (by rwa [← h] at hm)).elim
      exact flag (m + 1) ks (Nat.succ_pos m) hm1 hks_lt
        (fun h ↦ absurd (hks_min _ h) (by omega)) hks
        (mono kss n (m + 1) n hm_lt le_rfl le_rfl hkss)
        (fun h ↦ absurd (hm_max _ h) (by omega))
    · rw [hks_eq]
      exact hkss
  have hchar : ∀ a b, b ≤ n → (NR a b ↔ a ≤ kss ∧ ks ≤ b) := fun a b hb ↦
    ⟨fun h ↦ ⟨hkss_max a (mono a b a n le_rfl hb le_rfl h),
      hks_min b (mono a b 0 b (Nat.zero_le a) le_rfl hb h)⟩,
      fun ⟨ha, hb'⟩ ↦ mono kss ks a b ha hb' hb hcore⟩
  refine ⟨(kss, ks), ⟨?_, hks_le, hchar⟩, ?_⟩
  · rcases (Nat.succ_le_of_lt hlt).lt_or_eq with h | h
    · exact h
    · exact (single kss (by rwa [← h] at hcore)).elim
  · rintro ⟨q₁, q₂⟩ ⟨-, hq₂, hq⟩
    have h₁ := (hq kss ks hks_le).mp hcore
    have h₂ := (hchar q₁ q₂ hq₂).mp ((hq q₁ q₂ hq₂).mpr ⟨le_rfl, le_rfl⟩)
    simp only at h₁ h₂
    exact Prod.ext (le_antisymm h₂.1 h₁.1) (le_antisymm h₁.2 h₂.2)

/-! ### The class-level step -/

section Flag

variable {k ι : Type*} [Field k] [Fintype ι]
  {V₀ V₁ W₀ W₁ X₀ X₁ U₀ U₁ Y₀ Y₁ Z₀ Z₁ : Type*}
  [AddCommGroup V₀] [Module k V₀] [AddCommGroup V₁] [Module k V₁]
  [AddCommGroup W₀] [Module k W₀] [AddCommGroup W₁] [Module k W₁]
  [AddCommGroup X₀] [Module k X₀] [AddCommGroup X₁] [Module k X₁]
  [AddCommGroup U₀] [Module k U₀] [AddCommGroup U₁] [Module k U₁]
  [AddCommGroup Y₀] [Module k Y₀] [AddCommGroup Y₁] [Module k Y₁]
  [AddCommGroup Z₀] [Module k Z₀] [AddCommGroup Z₁] [Module k Z₁]
  [FiniteDimensional k V₀] [FiniteDimensional k V₁] [FiniteDimensional k W₀]
  [FiniteDimensional k W₁] [FiniteDimensional k X₀] [FiniteDimensional k X₁]
  [FiniteDimensional k U₀] [FiniteDimensional k U₁] [FiniteDimensional k Y₀]
  [FiniteDimensional k Y₁] [FiniteDimensional k Z₀] [FiniteDimensional k Z₁]
  {A : DoubledRep k ι V₀ V₁} {Q : DoubledRep k ι W₀ W₁} {N : DoubledRep k ι X₀ X₁}
  {B₁ : DoubledRep k ι U₀ U₁} {B₂ : DoubledRep k ι Y₀ Y₁} {B₃ : DoubledRep k ι Z₀ Z₁}

/-- **The class-level step of the core.** Let `A ≤ Q ≤ N` be a flag with cuts
`E₁ : A → N → B₁`, `E₂ : Q → N → B₂` and `E₃ : A → Q → B₃`, each with no maps from its first term
to its last, and no maps `A → B₂`. Suppose `A` is rigid, the cut `E₁` has no defect
(`e(N) = e(A) + e(B₁)`), and the cut `E₃` has a defect (`e(Q) ≠ e(A) + e(B₃)`). This is
impossible: a class `α` of `Q` with `p α i ≠ 0` for `E₃` extends to a class `θ` of `N` along `E₂`;
`θ` vanishes on `A` by `E₁`; so `α` vanishes on `A`, since `Ext¹(A, Q) → Ext¹(A, N)` is
injective. -/
theorem ShortExact.false_of_flag (E₁ : ShortExact A N B₁) (E₂ : ShortExact Q N B₂)
    (E₃ : ShortExact A Q B₃) (hcomp : (E₂.φ.1 ∘ₗ E₃.φ.1, E₂.φ.2 ∘ₗ E₃.φ.2) = E₁.φ)
    (hA : A.IsPreprojective) (hQ : Q.IsPreprojective) (hN : N.IsPreprojective)
    (hB₁ : B₁.IsPreprojective) (hB₃ : B₃.IsPreprojective) (hAB₁ : Hom A B₁ = ⊥)
    (hQB₂ : Hom Q B₂ = ⊥) (hAB₂ : Hom A B₂ = ⊥) (hAB₃ : Hom A B₃ = ⊥)
    (hrig : selfExtDim A = 0) (he₁ : selfExtDim N = selfExtDim A + selfExtDim B₁)
    (he₃ : selfExtDim Q ≠ selfExtDim A + selfExtDim B₃) : False := by
  obtain ⟨α, hα, hα'⟩ := E₃.exists_not_mem_coboundaries₁ hA hQ hB₃ hAB₃ he₃
  obtain ⟨θ, hθ, hθα⟩ := E₂.exists_cocycle_map₁_eq hQB₂ hα
  have h₁ := E₁.map₁_φ_mem_coboundaries₁ hA hN hB₁ hAB₁ hrig he₁ hθ
  have h₂ : map₁ (LinearMap.id, LinearMap.id) E₂.φ (map₁ E₃.φ (LinearMap.id, LinearMap.id) α) ∈
      coboundaries₁ A N := by
    convert h₁ using 1
    rw [← hcomp]
    refine Prod.ext (funext fun i ↦ LinearMap.ext fun x ↦ ?_)
      (funext fun i ↦ LinearMap.ext fun x ↦ ?_)
    · simpa using (LinearMap.congr_fun (congr_fun (congrArg Prod.fst hθα) i) (E₃.φ.1 x)).symm
    · simpa using (LinearMap.congr_fun (congr_fun (congrArg Prod.snd hθα) i) (E₃.φ.2 x)).symm
  have h₃ := map₁_mem_coboundaries₁ (id_mem_Hom A) E₃.ψ_mem
    (E₂.mem_coboundaries₁_of_map₁_mem hAB₂ h₂)
  refine hα' ?_
  convert h₃ using 1
  refine Prod.ext (funext fun i ↦ LinearMap.ext fun x ↦ ?_)
    (funext fun i ↦ LinearMap.ext fun x ↦ ?_) <;> rfl

end Flag

/-! ### Towers of subrepresentations -/

section Tower

variable {k ι : Type*} [Field k] [Fintype ι] {V₀ V₁ : Type*} [AddCommGroup V₀] [Module k V₀]
  [AddCommGroup V₁] [Module k V₁] {M : DoubledRep k ι V₀ V₁}

/-- The subquotient `⊤ / ⊥` of `M` is `M`. -/
def subquotientBotTopIso (M : DoubledRep k ι V₀ V₁) : Iso (M.subquotient ⊥ ⊤) M where
  e₀ := (Submodule.quotEquivOfEqBot _ (by ext x; simp [subrepOf])).trans
    (LinearEquiv.ofTop _ rfl)
  e₁ := (Submodule.quotEquivOfEqBot _ (by ext x; simp [subrepOf])).trans
    (LinearEquiv.ofTop _ rfl)
  comm_A _ x := by induction x using Submodule.Quotient.induction_on with | H x => rfl
  comm_B _ x := by induction x using Submodule.Quotient.induction_on with | H x => rfl

variable [FiniteDimensional k V₀] [FiniteDimensional k V₁]

/-- `e(⊤ / ⊥) = e(M)`. -/
theorem selfExtDim_subquotient_bot_top {P R : M.subreps} (hP : P = ⊥) (hR : R = ⊤) :
    selfExtDim (M.subquotient P R) = selfExtDim M := by
  subst hP hR
  exact (subquotientBotTopIso M).selfExtDim_eq

/-- A representation on zero spaces has `e = 0`. -/
theorem selfExtDim_eq_zero_of_finrank (hM : M.IsPreprojective) (h₀ : finrank k V₀ = 0)
    (h₁ : finrank k V₁ = 0) : selfExtDim M = 0 := by
  have he := selfExtDim_eq hM
  have hle := Submodule.finrank_le (Hom M M)
  simp only [Module.finrank_prod, Module.finrank_linearMap, h₀, h₁, mul_zero, add_zero,
    nonpos_iff_eq_zero] at hle
  rw [hle, h₀, h₁] at he
  simpa using he

variable {n : ℕ} {c : ℕ → M.subreps}

omit [Fintype ι] [FiniteDimensional k V₀] [FiniteDimensional k V₁] in
/-- **No maps from an interval to a later one**, by dévissage from the factors: if
`Hom(A_a, A_b) = 0` for `a < b`, then `Hom(M_{(a, b]}, M_{(b', d]}) = 0` for `b ≤ b'`. -/
theorem Hom_subquotient_eq_bot (hc : Monotone c)
    (hHom : ∀ a b, a < b → b < n →
      Hom (M.subquotient (c a) (c (a + 1))) (M.subquotient (c b) (c (b + 1))) = ⊥)
    {a b b' d : ℕ} (hab : a < b) (hbb' : b ≤ b') (hb'd : b' < d) (hd : d ≤ n) :
    Hom (M.subquotient (c a) (c b)) (M.subquotient (c b') (c d)) = ⊥ := by
  -- a single factor as source
  have factor : ∀ a b', a < b' → ∀ d, b' < d → d ≤ n →
      Hom (M.subquotient (c a) (c (a + 1))) (M.subquotient (c b') (c d)) = ⊥ := by
    intro a b' hab' d
    induction d with
    | zero => intro h; omega
    | succ d ih =>
      intro hd hdn
      obtain hlt | heq : b' < d ∨ b' = d := by omega
      · exact (subquotientShortExact (hc hlt.le) (hc d.le_succ)).Hom_eq_bot_of_target
          (ih hlt (by omega)) (hHom a d (by omega) (by omega))
      · subst heq
        exact hHom a b' hab' (by omega)
  have source : ∀ m, ∀ l, l < m → m ≤ b' →
      Hom (M.subquotient (c l) (c m)) (M.subquotient (c b') (c d)) = ⊥ := by
    intro m
    induction m with
    | zero => intro l h; omega
    | succ m ih =>
      intro l hlm hmb
      by_cases hlt : l < m
      · exact (subquotientShortExact (hc hlt.le) (hc m.le_succ)).Hom_eq_bot_of_source
          (ih l hlt (by omega)) (factor m b' (by omega) d hb'd hd)
      · have hl : l = m := Nat.le_antisymm (Nat.lt_succ_iff.mp hlm) (Nat.not_lt.mp hlt)
        subst hl
        exact factor l b' (Nat.lt_of_succ_le hmb) d hb'd hd
  exact source b a hab hbb'

/-- **`e` is monotone on intervals**: `e(M_{(a, b]}) ≤ e(M_{(a', b']})` for `(a, b] ⊆ (a', b']`,
from Mukai's inequality for the cuts `(a', a] ∪ (a, b']` and `(a, b] ∪ (b, b']`. -/
theorem selfExtDim_subquotient_le (hM : M.IsPreprojective) (hc : Monotone c)
    (hHom : ∀ a b, a < b → b < n →
      Hom (M.subquotient (c a) (c (a + 1))) (M.subquotient (c b) (c (b + 1))) = ⊥)
    {a b a' b' : ℕ} (ha : a' ≤ a) (hab : a < b) (hb : b ≤ b') (hb' : b' ≤ n) :
    selfExtDim (M.subquotient (c a) (c b)) ≤ selfExtDim (M.subquotient (c a') (c b')) := by
  have hsq : ∀ a b, (M.subquotient (c a) (c b)).IsPreprojective := fun a b ↦
    (hM.restrict _).quotient _
  have h₁ : selfExtDim (M.subquotient (c a) (c b)) ≤ selfExtDim (M.subquotient (c a) (c b')) := by
    rcases hb.lt_or_eq with hb | rfl
    · exact le_of_add_le_left ((subquotientShortExact (hc hab.le) (hc hb.le)).selfExtDim_add_le
        (hsq _ _) (hsq _ _) (hsq _ _) (Hom_subquotient_eq_bot hc hHom hab le_rfl hb hb'))
    · exact le_rfl
  refine h₁.trans ?_
  rcases ha.lt_or_eq with ha | rfl
  · exact le_of_add_le_right
      ((subquotientShortExact (hc ha.le) (hc (hab.trans_le hb).le)).selfExtDim_add_le
        (hsq _ _) (hsq _ _) (hsq _ _)
        (Hom_subquotient_eq_bot hc hHom ha le_rfl (hab.trans_le hb) hb'))
  · exact le_rfl

/-- **The core of a tower** (the quiver model). Let `M` satisfy the preprojective relations with
`e(M) = 2`, and `0 = M_0 ≤ ⋯ ≤ M_n = M` a flag of subrepresentations whose factors
`A_k = M_{k+1}/M_k` are rigid, with `Hom(A_a, A_b) = 0` for `a < b`. Then there are unique
`lo + 1 < hi ≤ n` such that the subquotient `M_{(a, b]} = M_b / M_a` is not rigid exactly when
`a ≤ lo` and `hi ≤ b`: the non-rigid subquotients are those that contain the core
`M_{(lo, hi]}`, which has at least two factors. -/
theorem exists_unique_core (hM : M.IsPreprojective) (he : selfExtDim M = 2) (hc : Monotone c)
    (hc0 : c 0 = ⊥) (hcn : c n = ⊤)
    (hrig : ∀ a < n, selfExtDim (M.subquotient (c a) (c (a + 1))) = 0)
    (hHom : ∀ a b, a < b → b < n →
      Hom (M.subquotient (c a) (c (a + 1))) (M.subquotient (c b) (c (b + 1))) = ⊥) :
    ∃! q : ℕ × ℕ, q.1 + 1 < q.2 ∧ q.2 ≤ n ∧ ∀ a b, a < b → b ≤ n →
      (selfExtDim (M.subquotient (c a) (c b)) ≠ 0 ↔ a ≤ q.1 ∧ q.2 ≤ b) := by
  have hsq : ∀ a b, (M.subquotient (c a) (c b)).IsPreprojective := fun a b ↦
    (hM.restrict _).quotient _
  have he0n : selfExtDim (M.subquotient (c 0) (c n)) = 2 := by
    rw [selfExtDim_subquotient_bot_top hc0 hcn, he]
  have hn : 0 < n := by
    rcases Nat.eq_zero_or_pos n with h | h
    · exfalso
      subst h
      have hbt : (⊥ : M.subreps) = ⊤ := hc0.symm.trans hcn
      have h₀ : finrank k V₀ = 0 := by
        have := congrArg (fun P : M.subreps ↦ finrank k (P : Submodule k V₀ × Submodule k V₁).1) hbt
        simpa using this.symm
      have h₁ : finrank k V₁ = 0 := by
        have := congrArg (fun P : M.subreps ↦ finrank k (P : Submodule k V₀ × Submodule k V₁).2) hbt
        simpa using this.symm
      have := selfExtDim_eq_zero_of_finrank hM h₀ h₁
      rw [he] at this
      exact two_ne_zero this
    · exact h
  have hle2 : ∀ a b, a < b → b ≤ n → selfExtDim (M.subquotient (c a) (c b)) ≤ 2 :=
    fun a b hab hb ↦ he0n ▸ selfExtDim_subquotient_le hM hc hHom (Nat.zero_le a) hab hb le_rfl
  have h02 : ∀ a b, a < b → b ≤ n → selfExtDim (M.subquotient (c a) (c b)) ≠ 0 →
      selfExtDim (M.subquotient (c a) (c b)) = 2 := by
    intro a b hab hb hne
    obtain ⟨r, hr⟩ := even_selfExtDim (hsq a b)
    have := hle2 a b hab hb
    omega
  obtain ⟨q, hq, huniq⟩ := exists_unique_core_of_flag (n := n)
    (fun a b ↦ a < b ∧ b ≤ n ∧ selfExtDim (M.subquotient (c a) (c b)) ≠ 0)
    (fun _ _ h ↦ h.1)
    (fun a b a' b' ha hb hb' ⟨hab, _, hne⟩ ↦ ⟨by omega, hb', fun h0 ↦ hne (Nat.eq_zero_of_le_zero
      (h0 ▸ selfExtDim_subquotient_le hM hc hHom ha hab hb hb'))⟩)
    ⟨hn, le_rfl, by rw [he0n]; exact two_ne_zero⟩
    (fun a ⟨_, hb, hne⟩ ↦ hne (hrig a (by omega)))
    (fun k hk ⟨h0k, _, hne₁⟩ ⟨_, _, hne₂⟩ ↦ by
      have := (subquotientShortExact (hc (Nat.zero_le k)) (hc hk.le)).selfExtDim_add_le
        (hsq _ _) (hsq _ _) (hsq _ _) (Hom_subquotient_eq_bot hc hHom h0k le_rfl hk le_rfl)
      rw [he0n, h02 0 k h0k hk.le hne₁, h02 k n hk le_rfl hne₂] at this
      omega)
    (fun p k hp hpk hkn hnp ⟨_, _, hk⟩ ⟨_, _, hpn⟩ hnpk ↦ by
      have hpn' : p < n := hpk.trans hkn
      have hA : selfExtDim (M.subquotient (c 0) (c p)) = 0 := by
        by_contra h
        exact hnp ⟨hp, hpn'.le, h⟩
      have hB₃ : selfExtDim (M.subquotient (c p) (c k)) = 0 := by
        by_contra h
        exact hnpk ⟨hpk, hkn.le, h⟩
      have hB₁ := h02 p n hpn' le_rfl hpn
      exact ShortExact.false_of_flag
        (subquotientShortExact (P := c 0) (hc (Nat.zero_le p)) (hc hpn'.le))
        (subquotientShortExact (P := c 0) (hc (Nat.zero_le k)) (hc hkn.le))
        (subquotientShortExact (P := c 0) (hc (Nat.zero_le p)) (hc hpk.le))
        (subquotientInclusion_comp (hc hpk.le) (hc hkn.le))
        (hsq _ _) (hsq _ _) (hsq _ _) (hsq _ _) (hsq _ _)
        (Hom_subquotient_eq_bot hc hHom hp le_rfl hpn' le_rfl)
        (Hom_subquotient_eq_bot hc hHom (hp.trans hpk) le_rfl hkn le_rfl)
        (Hom_subquotient_eq_bot hc hHom hp hpk.le hkn le_rfl)
        (Hom_subquotient_eq_bot hc hHom hp le_rfl hpk hkn.le) hA
        (by rw [hA, hB₁, he0n]) (by rw [hA, hB₃]; exact hk))
  refine ⟨q, ⟨hq.1, hq.2.1, fun a b hab hb ↦ ?_⟩, fun q' hq' ↦ huniq q' ⟨hq'.1, hq'.2.1, ?_⟩⟩
  · exact ⟨fun h ↦ (hq.2.2 a b hb).mp ⟨hab, hb, h⟩, fun h ↦ ((hq.2.2 a b hb).mpr h).2.2⟩
  · intro a b hb
    by_cases hab : a < b
    · exact ⟨fun h ↦ (hq'.2.2 a b hab hb).mp h.2.2, fun h ↦ ⟨hab, hb, (hq'.2.2 a b hab hb).mpr h⟩⟩
    · exact ⟨fun h ↦ absurd h.1 hab, fun h ↦ absurd (by omega) hab⟩

end Tower

end Quiver.Kronecker.DoubledRep
