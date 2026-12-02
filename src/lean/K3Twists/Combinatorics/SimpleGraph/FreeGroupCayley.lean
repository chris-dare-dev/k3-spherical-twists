/-
Copyright (c) 2026 Chris Dare. All rights reserved.
Released under the MIT license.
-/
import K3Twists.Combinatorics.SimpleGraph.TreeMetric
import Mathlib.Combinatorics.SimpleGraph.Cayley
import Mathlib.GroupTheory.FreeGroup.Reduce
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The Cayley tree of a free group and its two kinds of lines

The Cayley graph of the free group on `α` with respect to its letters
(`FreeGroup.cayleyGraph`, the graph `SimpleGraph.mulCayley` of the letters) is a tree
(`FreeGroup.isTree_cayleyGraph`): every edge `x — x tᵢ` is a bridge, because the vertices whose
reduced word starts with that of the longer end are cut off by it.

A bi-infinite sequence `f : ℤ → V` of adjacent vertices traces a subgraph
(`SimpleGraph.seqSubgraph`), which is a line when `f` is injective. On the Cayley tree there are
two kinds of such lines:

* the **axes of the letters**, `g tᵢⁿ` (`FreeGroup.letterAxis`), for any `α`;
* for `α = Fin k`, the **axes of `D = t₀ t₁ ⋯ t_{k-1}`** (`FreeGroup.prodAxis`), through the
  vertices `g Dᵠ t₀ ⋯ t_{r-1}`, `0 ≤ r < k`.

Every edge lies on exactly one axis of a letter (`FreeGroup.existsUnique_letterAxis`) and on exactly
one axis of `D` (`FreeGroup.existsUnique_prodAxis`). For `k ≥ 2` two different lines of these two
kinds share at most one edge (`FreeGroup.axisLines_inter_subsingleton`): this is the hypothesis (L)
of Theorem C (`SimpleGraph.TreeLinesHypotheses`) for the free group of the twists `T₀, …, T_{k-1}`
with the lines of the source. Two axes of the same kind share no edge unless they are equal; an axis
of a letter `c` and an axis of `D` sharing two edges would give `cⁿ = u⁻¹ Dᵠ u`, impossible by
counting the exponents of a letter other than `c`.
-/

open Function

namespace SimpleGraph

variable {V : Type*} {G : SimpleGraph V}

/-- The subgraph traced by a bi-infinite sequence `f` of adjacent vertices: its vertices are the
`f n` and its edges the `f n — f (n + 1)`. -/
def seqSubgraph (f : ℤ → V) (hf : ∀ n, G.Adj (f n) (f (n + 1))) : G.Subgraph where
  verts := Set.range f
  Adj x y := ∃ n, (x = f n ∧ y = f (n + 1)) ∨ (x = f (n + 1) ∧ y = f n)
  adj_sub := by
    rintro x y ⟨n, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
    · exact hf n
    · exact (hf n).symm
  edge_vert := by
    rintro x y ⟨n, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
    · exact ⟨n, rfl⟩
    · exact ⟨n + 1, rfl⟩
  symm := ⟨by
    rintro x y ⟨n, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
    · exact ⟨n, Or.inr ⟨h2, h1⟩⟩
    · exact ⟨n, Or.inl ⟨h2, h1⟩⟩⟩

namespace seqSubgraph

variable {f : ℤ → V} {hf : ∀ n, G.Adj (f n) (f (n + 1))}

lemma adj_iff {x y : V} :
    (seqSubgraph f hf).Adj x y ↔ ∃ n, (x = f n ∧ y = f (n + 1)) ∨ (x = f (n + 1) ∧ y = f n) :=
  Iff.rfl

lemma congr {f' : ℤ → V} {hf' : ∀ n, G.Adj (f' n) (f' (n + 1))} (h : f = f') :
    seqSubgraph f hf = seqSubgraph f' hf' := by
  subst h; rfl

/-- Shifting the index does not change the subgraph. -/
lemma shift (c : ℤ) (hf' : ∀ n, G.Adj (f (n + c)) (f (n + 1 + c))) :
    seqSubgraph (fun n => f (n + c)) hf' = seqSubgraph f hf := by
  ext x y
  · constructor
    · rintro ⟨n, rfl⟩; exact ⟨n + c, rfl⟩
    · rintro ⟨n, rfl⟩; exact ⟨n - c, by simp⟩
  · simp only [adj_iff]
    constructor
    · rintro ⟨n, h⟩
      refine ⟨n + c, ?_⟩
      rwa [show n + c + 1 = n + 1 + c by ring]
    · rintro ⟨n, h⟩
      refine ⟨n - c, ?_⟩
      rwa [show n - c + c = n by ring, show n - c + 1 + c = n + 1 by ring]

/-- An injective sequence of adjacent vertices traces a line. -/
theorem isLine (hinj : Injective f) : (seqSubgraph f hf).IsLine where
  connected := by
    rw [Subgraph.connected_iff, Subgraph.preconnected_iff]
    refine ⟨?_, ⟨f 0, 0, rfl⟩⟩
    have h0 : ∀ n : ℤ, (seqSubgraph f hf).coe.Reachable ⟨f 0, 0, rfl⟩ ⟨f n, n, rfl⟩ := by
      intro n
      induction n using Int.induction_on with
      | zero => rfl
      | succ n ih =>
        refine ih.trans (Adj.reachable ?_)
        exact ⟨n, Or.inl ⟨rfl, rfl⟩⟩
      | pred n ih =>
        refine ih.trans (Adj.reachable ?_)
        exact ⟨-(n : ℤ) - 1, Or.inr ⟨by rw [sub_add_cancel], rfl⟩⟩
    rintro ⟨_, m, rfl⟩ ⟨_, n, rfl⟩
    exact (h0 m).symm.trans (h0 n)
  edgeSet_nonempty := ⟨s(f 0, f (0 + 1)), ⟨0, Or.inl ⟨rfl, rfl⟩⟩⟩
  encard_neighborSet_le v := by
    have hsub : ∃ a b, (seqSubgraph f hf).neighborSet v ⊆ {a, b} := by
      by_cases hv : v ∈ Set.range f
      · obtain ⟨n, rfl⟩ := hv
        refine ⟨f (n + 1), f (n - 1), ?_⟩
        rintro x ⟨m, ⟨h1, rfl⟩ | ⟨h1, rfl⟩⟩
        · rw [hinj h1]; exact Or.inl rfl
        · have : n = m + 1 := hinj h1
          rw [show m = n - 1 by omega]; exact Or.inr rfl
      · refine ⟨v, v, fun x hx => absurd ((seqSubgraph f hf).edge_vert hx) hv⟩
    obtain ⟨a, b, h⟩ := hsub
    refine (Set.encard_le_encard h).trans ?_
    refine (Set.encard_insert_le _ _).trans ?_
    rw [Set.encard_singleton]; rfl

end seqSubgraph

end SimpleGraph

namespace FreeGroup

open SimpleGraph

variable {α : Type*}

/-- The Cayley graph of the free group with respect to its letters. -/
abbrev cayleyGraph (α : Type*) : SimpleGraph (FreeGroup α) := mulCayley (Set.range of)

lemma cayleyGraph_adj {x y : FreeGroup α} :
    (cayleyGraph α).Adj x y ↔ ∃ i, y = x * of i ∨ x = y * of i := by
  rw [mulCayley_adj']
  constructor
  · rintro ⟨-, _, ⟨i, rfl⟩, h | h⟩
    · exact ⟨i, Or.inl h.symm⟩
    · exact ⟨i, Or.inr h⟩
  · rintro ⟨i, h | h⟩
    · refine ⟨fun he => of_ne_one i ?_, of i, ⟨i, rfl⟩, Or.inl h.symm⟩
      rw [he] at h
      exact (mul_eq_left.1 h.symm)
    · refine ⟨fun he => of_ne_one i ?_, of i, ⟨i, rfl⟩, Or.inr h⟩
      rw [he] at h
      exact (mul_eq_left.1 h.symm)

lemma cayleyGraph_adj_mul_of (x : FreeGroup α) (i : α) : (cayleyGraph α).Adj x (x * of i) :=
  cayleyGraph_adj.2 ⟨i, Or.inl rfl⟩

/-- Left multiplication is an automorphism of the Cayley graph. -/
def leftMulHom (g : FreeGroup α) : cayleyGraph α →g cayleyGraph α where
  toFun x := g * x
  map_rel' h := mulCayley_adj_mul_iff_right.2 h

/-- The sum of all exponents. -/
def totalExp : FreeGroup α →* Multiplicative ℤ := FreeGroup.lift fun _ => Multiplicative.ofAdd 1

@[simp] lemma totalExp_of (i : α) : totalExp (of i) = Multiplicative.ofAdd 1 := lift_apply_of

lemma of_mul_of_ne_one (i j : α) : of i * of j ≠ 1 := by
  intro h
  have := congrArg (fun x => Multiplicative.toAdd (totalExp x)) h
  simp at this

lemma of_zpow_injective (i : α) : Injective fun n : ℤ => (of i ^ n : FreeGroup α) := by
  intro m n h
  have := congrArg (fun x => Multiplicative.toAdd (totalExp x)) h
  simpa using this

/-! ### The Cayley graph is a tree -/

section Tree

variable [DecidableEq α]

lemma toWord_mul_of_cases (x : FreeGroup α) (i : α) :
    (x * of i).toWord = x.toWord ++ [(i, true)] ∨
      ∃ l, x.toWord = (x * of i).toWord ++ [l] := by
  have h := toWord_mul_mk_eq i true x
  rw [show mk [(i, true)] = of i from rfl] at h
  split_ifs at h with hl
  · exact Or.inr ⟨_, by rw [h, List.dropLast_append_getLast? _ hl]⟩
  · exact Or.inl (by rw [h, List.concat_eq_append])

/-- Of two adjacent vertices, the reduced word of one extends that of the other by a letter. -/
lemma toWord_of_adj {x y : FreeGroup α} (h : (cayleyGraph α).Adj x y) :
    (∃ l, y.toWord = x.toWord ++ [l]) ∨ (∃ l, x.toWord = y.toWord ++ [l]) := by
  obtain ⟨i, rfl | rfl⟩ := cayleyGraph_adj.1 h
  · rcases toWord_mul_of_cases x i with h | h
    · exact Or.inl ⟨_, h⟩
    · exact Or.inr h
  · rcases toWord_mul_of_cases y i with h | h
    · exact Or.inr ⟨_, h⟩
    · exact Or.inl h

lemma isBridge_of_toWord {v w : FreeGroup α} {l : α × Bool}
    (h : w.toWord = v.toWord ++ [l]) : (cayleyGraph α).IsBridge s(v, w) := by
  rw [isBridge_iff_forall_walk_mem_edges]
  intro p
  obtain ⟨d, hd, hd1, hd2⟩ := p.reverse.exists_boundary_dart {x | w.toWord <+: x.toWord}
    (List.prefix_refl _) (by
      intro hv
      have := hv.length_le
      rw [h, List.length_append] at this
      simp at this)
  rcases toWord_of_adj d.adj with ⟨l', hl'⟩ | ⟨l', hl'⟩
  · exact absurd (by rw [Set.mem_ofPred_eq, hl']; exact hd1.trans (List.prefix_append _ _)) hd2
  · rcases List.prefix_concat_iff.1 (hl' ▸ hd1 : w.toWord <+: d.snd.toWord ++ [l']) with h1 | h1
    · have hfst : d.fst = w := toWord_injective (hl'.trans h1.symm)
      have hsnd : d.snd = v := by
        apply toWord_injective
        have := congrArg List.dropLast (h.symm.trans h1)
        rwa [List.dropLast_concat, List.dropLast_concat, eq_comm] at this
      have hmem : d.edge ∈ p.reverse.edges := List.mem_map_of_mem hd
      rw [Walk.edges_reverse, List.mem_reverse, Dart.edge, hfst, hsnd, Sym2.eq_swap] at hmem
      exact hmem
    · exact absurd h1 hd2

/-- **The Cayley graph of a free group is a tree.** -/
theorem isTree_cayleyGraph : (cayleyGraph α).IsTree where
  connected := by
    rw [connected_iff]
    refine ⟨fun x y => ?_, ⟨1⟩⟩
    suffices h : ∀ x : FreeGroup α, (cayleyGraph α).Reachable 1 x from (h x).symm.trans (h y)
    intro x
    induction x using FreeGroup.induction_on with
    | one => rfl
    | of i => simpa using (cayleyGraph_adj_mul_of (1 : FreeGroup α) i).reachable
    | inv_of i _ =>
      have := (cayleyGraph_adj_mul_of (of i)⁻¹ i).reachable
      rw [inv_mul_cancel] at this
      exact this.symm
    | mul x y hx hy =>
      refine hx.trans ?_
      have h := hy.map (leftMulHom x)
      rw [show (leftMulHom x) 1 = x from mul_one x, show (leftMulHom x) y = x * y from rfl] at h
      exact h
  isAcyclic := by
    rw [isAcyclic_iff_forall_adj_isBridge]
    intro v w hvw
    rcases toWord_of_adj hvw with ⟨l, hl⟩ | ⟨l, hl⟩
    · exact isBridge_of_toWord hl
    · rw [Sym2.eq_swap]; exact isBridge_of_toWord hl

end Tree

lemma exists_edge_eq {e : Sym2 (FreeGroup α)} (he : e ∈ (cayleyGraph α).edgeSet) :
    ∃ x i, e = s(x, x * of i) := by
  induction e using Sym2.ind with
  | _ x y =>
  rw [mem_edgeSet] at he
  obtain ⟨i, rfl | rfl⟩ := cayleyGraph_adj.1 he
  · exact ⟨x, i, rfl⟩
  · exact ⟨y, i, Sym2.eq_swap⟩

/-! ### The axes of the letters -/

/-- The axis of the letter `i` through `g`: the vertices `g iⁿ`, `n ∈ ℤ`. -/
def letterAxis (g : FreeGroup α) (i : α) : (cayleyGraph α).Subgraph :=
  seqSubgraph (fun n : ℤ => g * of i ^ n) fun n => by
    rw [zpow_add_one, ← mul_assoc]; exact cayleyGraph_adj_mul_of _ _

lemma letterAxis_isLine (g : FreeGroup α) (i : α) : (letterAxis g i).IsLine :=
  seqSubgraph.isLine fun _ _ h => of_zpow_injective i (mul_left_cancel h)

lemma mem_edgeSet_letterAxis {g x : FreeGroup α} {i j : α} :
    s(x, x * of j) ∈ (letterAxis g i).edgeSet ↔ j = i ∧ ∃ n : ℤ, x = g * of i ^ n := by
  simp only [letterAxis, Subgraph.mem_edgeSet, seqSubgraph.adj_iff]
  constructor
  · rintro ⟨n, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
    · refine ⟨of_injective ?_, n, h1⟩
      rw [zpow_add_one, ← mul_assoc, ← h1] at h2
      exact mul_left_cancel h2
    · exfalso
      rw [zpow_add_one, ← mul_assoc] at h1
      rw [h1, mul_assoc] at h2
      exact of_mul_of_ne_one i j (mul_eq_left.1 h2)
  · rintro ⟨rfl, n, rfl⟩
    exact ⟨n, Or.inl ⟨rfl, by rw [zpow_add_one, mul_assoc]⟩⟩

lemma letterAxis_eq {g x : FreeGroup α} {i : α} {n : ℤ} (h : x = g * of i ^ n) :
    letterAxis x i = letterAxis g i := by
  subst h
  have hf2 : ∀ m : ℤ, (cayleyGraph α).Adj (g * of i ^ (m + n)) (g * of i ^ (m + 1 + n)) := by
    intro m
    rw [show m + 1 + n = m + n + 1 by ring, zpow_add_one, ← mul_assoc]
    exact cayleyGraph_adj_mul_of _ _
  exact (seqSubgraph.congr (hf' := hf2) (funext fun m => by
    rw [mul_assoc, ← zpow_add, add_comm])).trans
    (seqSubgraph.shift (f := fun m : ℤ => g * of i ^ m) n hf2)

/-- **Every edge of the Cayley tree lies on exactly one axis of a letter.** -/
theorem existsUnique_letterAxis {e : Sym2 (FreeGroup α)} (he : e ∈ (cayleyGraph α).edgeSet) :
    ∃! ℓ, (∃ g i, ℓ = letterAxis g i) ∧ e ∈ ℓ.edgeSet := by
  obtain ⟨x, i, rfl⟩ := exists_edge_eq he
  refine ⟨letterAxis x i, ⟨⟨x, i, rfl⟩, mem_edgeSet_letterAxis.2 ⟨rfl, 0, by simp⟩⟩, ?_⟩
  rintro ℓ ⟨⟨g, j, rfl⟩, hm⟩
  obtain ⟨rfl, n, hn⟩ := mem_edgeSet_letterAxis.1 hm
  exact (letterAxis_eq hn).symm

/-! ### The axes of `D = t₀ ⋯ t_{k-1}` -/

section ProdAxis

open Fin.NatCast

variable {k : ℕ} [NeZero k]

/-- The product `t₀ t₁ ⋯ t_{j-1}` of the first `j` letters. -/
def prefixProd (k j : ℕ) [NeZero k] : FreeGroup (Fin k) :=
  ((List.range j).map fun i : ℕ => of (i : Fin k)).prod

lemma prefixProd_congr {j j' : ℕ} (h : j = j') : prefixProd k j = prefixProd k j' := by rw [h]

lemma prefixProd_succ (j : ℕ) : prefixProd k (j + 1) = prefixProd k j * of (j : Fin k) := by
  rw [prefixProd, List.range_succ, List.map_append, List.prod_append, List.map_singleton,
    List.prod_singleton]; rfl

/-- The vertex at position `m` of the axis of `D = t₀ ⋯ t_{k-1}` through `1`:
`D^q t₀ ⋯ t_{r-1}` for `m = qk + r`, `0 ≤ r < k`. -/
def axisWord (k : ℕ) [NeZero k] (m : ℤ) : FreeGroup (Fin k) :=
  prefixProd k k ^ (m / k) * prefixProd k (m % k).toNat

lemma k_pos : (0 : ℤ) < k := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne k)

lemma axisWord_succ (m : ℤ) :
    axisWord k (m + 1) = axisWord k m * of (((m % k).toNat : ℕ) : Fin k) := by
  have hk := k_pos (k := k)
  have h0 := Int.emod_nonneg m hk.ne'
  have h1 := Int.emod_lt_of_pos m hk
  have hm := Int.emod_add_mul_ediv m k
  unfold axisWord
  by_cases hr : m % k + 1 < k
  · obtain ⟨e1, e2⟩ := (Int.ediv_emod_unique (a := m + 1) (q := m / k) (r := m % k + 1) hk).2
      ⟨by omega, by omega, hr⟩
    rw [e1, e2, show (m % k + 1).toNat = (m % k).toNat + 1 by omega, prefixProd_succ, mul_assoc]
  · obtain ⟨e1, e2⟩ := (Int.ediv_emod_unique (a := m + 1) (q := m / k + 1) (r := 0) hk).2
      ⟨by rw [mul_add]; omega, le_rfl, hk⟩
    rw [e1, e2, zpow_add_one, mul_assoc, mul_assoc]
    congr 1
    have hk' : k = (m % k).toNat + 1 := by omega
    rw [show (0 : ℤ).toNat = 0 from rfl, show prefixProd k 0 = 1 from rfl, mul_one,
      prefixProd_congr hk', prefixProd_succ]

lemma axisWord_add_mul (m q : ℤ) : axisWord k (m + k * q) = prefixProd k k ^ q * axisWord k m := by
  have hk := k_pos (k := k)
  unfold axisWord
  rw [Int.add_mul_ediv_left _ _ hk.ne', Int.add_mul_emod_self_left, zpow_add, ← mul_assoc,
    ← zpow_add, ← zpow_add, add_comm]

lemma totalExp_prefixProd (j : ℕ) : totalExp (prefixProd k j) = Multiplicative.ofAdd (j : ℤ) := by
  induction j with
  | zero => rfl
  | succ j ih => rw [prefixProd_succ, _root_.map_mul, ih, totalExp_of, ← ofAdd_add]; push_cast; rfl

lemma totalExp_axisWord (m : ℤ) : totalExp (axisWord k m) = Multiplicative.ofAdd m := by
  have hk := k_pos (k := k)
  rw [axisWord, _root_.map_mul, _root_.map_zpow, totalExp_prefixProd, totalExp_prefixProd,
    ← ofAdd_zsmul, ← ofAdd_add, Int.toNat_of_nonneg (Int.emod_nonneg m hk.ne'), smul_eq_mul]
  congr 1
  have := Int.emod_add_mul_ediv m k
  linarith [mul_comm (m / k) (k : ℤ)]

/-- The axis of `D = t₀ ⋯ t_{k-1}` through `g`. -/
def prodAxis (g : FreeGroup (Fin k)) : (cayleyGraph (Fin k)).Subgraph :=
  seqSubgraph (fun m : ℤ => g * axisWord k m) fun m => by
    rw [axisWord_succ, ← mul_assoc]; exact cayleyGraph_adj_mul_of _ _

lemma prodAxis_isLine (g : FreeGroup (Fin k)) : (prodAxis g).IsLine :=
  seqSubgraph.isLine fun m n h => by
    have := congrArg (fun x => Multiplicative.toAdd (totalExp x)) (mul_left_cancel h)
    simpa [totalExp_axisWord] using this

/-- The letter on the edge at position `m` of an axis of `D`. -/
abbrev axisLetter (k : ℕ) [NeZero k] (m : ℤ) : Fin k := (((m % k).toNat : ℕ) : Fin k)

lemma mem_edgeSet_prodAxis {g x : FreeGroup (Fin k)} {i : Fin k} :
    s(x, x * of i) ∈ (prodAxis g).edgeSet ↔ ∃ m : ℤ, x = g * axisWord k m ∧ i = axisLetter k m := by
  simp only [prodAxis, Subgraph.mem_edgeSet, seqSubgraph.adj_iff]
  constructor
  · rintro ⟨m, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
    · refine ⟨m, h1, of_injective ?_⟩
      rw [axisWord_succ, ← mul_assoc, ← h1] at h2
      exact (mul_left_cancel h2)
    · exfalso
      rw [axisWord_succ, ← mul_assoc] at h1
      rw [h1, mul_assoc] at h2
      exact of_mul_of_ne_one _ i (mul_eq_left.1 h2)
  · rintro ⟨m, rfl, rfl⟩
    exact ⟨m, Or.inl ⟨rfl, by rw [axisWord_succ, mul_assoc]⟩⟩

lemma prodAxis_mul_pow (g : FreeGroup (Fin k)) (q : ℤ) :
    prodAxis (g * prefixProd k k ^ q) = prodAxis g := by
  have hf2 : ∀ m : ℤ, (cayleyGraph (Fin k)).Adj (g * axisWord k (m + k * q))
      (g * axisWord k (m + 1 + k * q)) := by
    intro m
    rw [show m + 1 + k * q = m + k * q + 1 by ring, axisWord_succ, ← mul_assoc]
    exact cayleyGraph_adj_mul_of _ _
  exact (seqSubgraph.congr (hf' := hf2) (funext fun m => by
    rw [axisWord_add_mul, mul_assoc])).trans
    (seqSubgraph.shift (f := fun m : ℤ => g * axisWord k m) (k * q) hf2)

lemma axisLetter_eq_iff {m : ℤ} {i : Fin k} : i = axisLetter k m ↔ m % k = (i : ℕ) := by
  have hk := k_pos (k := k)
  have h0 := Int.emod_nonneg m hk.ne'
  have h1 := Int.emod_lt_of_pos m hk
  constructor
  · rintro rfl
    simp only [Fin.val_natCast]
    rw [Nat.mod_eq_of_lt (by omega), Int.toNat_of_nonneg h0]
  · intro h
    apply Fin.ext
    simp only [Fin.val_natCast, h, Int.toNat_natCast]
    exact (Nat.mod_eq_of_lt i.2).symm

/-- **Every edge of the Cayley tree lies on exactly one axis of `t₀ ⋯ t_{k-1}`.** -/
theorem existsUnique_prodAxis {e : Sym2 (FreeGroup (Fin k))}
    (he : e ∈ (cayleyGraph (Fin k)).edgeSet) :
    ∃! ℓ, (∃ g, ℓ = prodAxis g) ∧ e ∈ ℓ.edgeSet := by
  obtain ⟨x, i, rfl⟩ := exists_edge_eq he
  have hk := k_pos (k := k)
  have hi : ((i : ℕ) : ℤ) % k = (i : ℕ) := Int.emod_eq_of_lt (by omega) (by exact_mod_cast i.2)
  refine ⟨prodAxis (x * (axisWord k (i : ℕ))⁻¹), ⟨⟨_, rfl⟩, mem_edgeSet_prodAxis.2
    ⟨(i : ℕ), by simp, axisLetter_eq_iff.2 hi⟩⟩, ?_⟩
  rintro ℓ ⟨⟨g, rfl⟩, hm⟩
  obtain ⟨m, rfl, hmi⟩ := mem_edgeSet_prodAxis.1 hm
  have hmk := axisLetter_eq_iff.1 hmi
  have hq : m = (i : ℕ) + k * (m / k) := by have := Int.emod_add_mul_ediv m k; omega
  conv_rhs => rw [hq, axisWord_add_mul]
  rw [mul_assoc, mul_assoc, mul_inv_cancel, mul_one, prodAxis_mul_pow]

/-- The exponent of the letter `d`. -/
def letterExp (d : Fin k) : FreeGroup (Fin k) →* Multiplicative ℤ :=
  FreeGroup.lift fun j => if j = d then Multiplicative.ofAdd 1 else 1

omit [NeZero k] in
lemma letterExp_of_ne {d j : Fin k} (h : j ≠ d) : letterExp d (of j) = 1 := by
  simp [letterExp, h]

lemma letterExp_prefixProd (d : Fin k) (j : ℕ) (hj : j ≤ k) :
    letterExp d (prefixProd k j) = Multiplicative.ofAdd (if (d : ℕ) < j then 1 else 0) := by
  induction j with
  | zero => simp [prefixProd]
  | succ j ih =>
    rw [prefixProd_succ, _root_.map_mul, ih (by omega)]
    have hj' : ((j : Fin k) : ℕ) = j := by simp [Nat.mod_eq_of_lt (by omega : j < k)]
    by_cases hdj : (d : ℕ) = j
    · have : (j : Fin k) = d := Fin.ext (hj'.trans hdj.symm)
      simp [letterExp, this, hdj]
    · have : (j : Fin k) ≠ d := fun h => hdj (by rw [← h, hj'])
      simp only [letterExp, lift_apply_of, this, ↓reduceIte, mul_one]
      congr 1
      split_ifs <;> omega

/-- **(L) for the axes of a letter and of `D`.** For `k ≥ 2`, an axis of a letter and an axis of
`D = t₀ ⋯ t_{k-1}` share at most one edge. -/
theorem letterAxis_prodAxis_subsingleton (hk : 2 ≤ k) (g h : FreeGroup (Fin k)) (c : Fin k) :
    ((letterAxis g c).edgeSet ∩ (prodAxis h).edgeSet).Subsingleton := by
  have hk0 := k_pos (k := k)
  -- a letter `d ≠ c`
  obtain ⟨d, hdc⟩ : ∃ d : Fin k, d ≠ c := by
    by_cases hc : (c : ℕ) = 0
    · exact ⟨⟨1, by omega⟩, fun h => by rw [← h] at hc; simp at hc⟩
    · exact ⟨⟨0, by omega⟩, fun h => hc (by rw [← h])⟩
  have hD : Multiplicative.toAdd (letterExp d (prefixProd k k)) = 1 := by
    rw [letterExp_prefixProd d k le_rfl]; simp [d.2]
  have key : ∀ e, e ∈ (letterAxis g c).edgeSet → e ∈ (prodAxis h).edgeSet →
      ∃ n m : ℤ, e = s(h * axisWord k m, h * axisWord k m * of c) ∧
        h * axisWord k m = g * of c ^ n ∧ m % k = (c : ℕ) := by
    intro e h1 h2
    obtain ⟨x, i, rfl⟩ := exists_edge_eq ((letterAxis g c).edgeSet_subset h1)
    obtain ⟨rfl, n, hn⟩ := mem_edgeSet_letterAxis.1 h1
    obtain ⟨m, hm, hmi⟩ := mem_edgeSet_prodAxis.1 h2
    exact ⟨n, m, by rw [← hm], hm ▸ hn, axisLetter_eq_iff.1 hmi⟩
  rintro e₁ ⟨h1, h1'⟩ e₂ ⟨h2, h2'⟩
  obtain ⟨n₁, m₁, rfl, hx1, hr1⟩ := key e₁ h1 h1'
  obtain ⟨n₂, m₂, rfl, hx2, hr2⟩ := key e₂ h2 h2'
  suffices hm : m₁ = m₂ by rw [hm]
  -- compare the exponents of `d` in `c^{n₂ - n₁} = W(m₁)⁻¹ W(m₂)`
  have heq : (axisWord k m₁)⁻¹ * axisWord k m₂ = of c ^ (n₂ - n₁) := by
    have : (h * axisWord k m₁)⁻¹ * (h * axisWord k m₂) = (g * of c ^ n₁)⁻¹ * (g * of c ^ n₂) := by
      rw [hx1, hx2]
    rw [mul_inv_rev, mul_inv_rev, mul_assoc, mul_assoc, inv_mul_cancel_left, inv_mul_cancel_left,
      ← zpow_neg, ← zpow_add, neg_add_eq_sub] at this
    exact this
  have := congrArg (fun x => Multiplicative.toAdd (letterExp d x)) heq
  simp only [_root_.map_mul, _root_.map_inv, _root_.map_zpow, letterExp_of_ne hdc.symm, one_zpow,
    toAdd_one] at this
  simp only [axisWord, _root_.map_mul, _root_.map_zpow, toAdd_mul, toAdd_inv, toAdd_zpow, hD,
    smul_eq_mul, mul_one, hr1, hr2] at this
  have e1 := Int.emod_add_mul_ediv m₁ k
  have e2 := Int.emod_add_mul_ediv m₂ k
  have : m₁ / k = m₂ / k := by linarith
  rw [hr1] at e1; rw [hr2] at e2
  rw [← e1, ← e2, this]

/-- The lines of the Cayley tree of the free group on `k` letters: the axes of the letters and of
`t₀ ⋯ t_{k-1}`. -/
def axisLines (k : ℕ) [NeZero k] : Set (cayleyGraph (Fin k)).Subgraph :=
  {ℓ | ∃ g i, ℓ = letterAxis g i} ∪ {ℓ | ∃ g, ℓ = prodAxis g}

lemma isLine_of_mem_axisLines {ℓ : (cayleyGraph (Fin k)).Subgraph} (h : ℓ ∈ axisLines k) :
    ℓ.IsLine := by
  rcases h with ⟨g, i, rfl⟩ | ⟨g, rfl⟩
  · exact letterAxis_isLine g i
  · exact prodAxis_isLine g

/-- **Hypothesis (L) of Theorem C** for the axes of the letters and of `t₀ ⋯ t_{k-1}` in the
Cayley tree of the free group on `k ≥ 2` letters: two different ones share at most one edge. -/
theorem axisLines_inter_subsingleton (hk : 2 ≤ k) :
    ∀ ℓ ∈ axisLines k, ∀ ℓ' ∈ axisLines k, ℓ ≠ ℓ' → (ℓ.edgeSet ∩ ℓ'.edgeSet).Subsingleton := by
  rintro ℓ (⟨g, i, rfl⟩ | ⟨g, rfl⟩) ℓ' (⟨g', i', rfl⟩ | ⟨g', rfl⟩) hne
  · rintro e ⟨h1, h1'⟩
    exact absurd ((existsUnique_letterAxis ((letterAxis g i).edgeSet_subset h1)).unique
      ⟨⟨g, i, rfl⟩, h1⟩ ⟨⟨g', i', rfl⟩, h1'⟩) hne
  · exact letterAxis_prodAxis_subsingleton hk g g' i
  · rw [Set.inter_comm]; exact letterAxis_prodAxis_subsingleton hk g' g i'
  · rintro e ⟨h1, h1'⟩
    exact absurd ((existsUnique_prodAxis ((prodAxis g).edgeSet_subset h1)).unique
      ⟨⟨g, rfl⟩, h1⟩ ⟨⟨g', rfl⟩, h1'⟩) hne

end ProdAxis

end FreeGroup
