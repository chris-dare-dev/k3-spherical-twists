/-
Copyright (c) 2026 Chris Dare. All rights reserved.
Released under the MIT license.
-/
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Subgraph
import Mathlib.Data.Set.Card

/-!
# Geodesics, lines and projections in a tree

For a tree `G` with graph distance `d = G.dist`, write `OnPath x z m` for
`d x m + d m z = d x z`: the vertex `m` lies on the path from `x` to `z`. Every edge of a tree is a
bridge, and this one fact gives the geometry used for trees with lines:

* `SimpleGraph.IsTree.dist_adj`: the two ends of an edge are at distances differing by exactly one
  from every vertex;
* `SimpleGraph.IsTree.dist_cross`: if `v` is on the side of `a` and `w` on the side of `b` of an
  edge `ab`, then `d v w = d v a + 1 + d b w`;
* `SimpleGraph.IsTree.onPath_concat`: paths concatenate at two different points;
* `SimpleGraph.IsTree.onPath_unique`: a path has one vertex at each distance from its start, and
  `SimpleGraph.IsTree.exists_onPath` that it has one;
* `SimpleGraph.IsTree.exists_median`: three vertices have a common point of their three paths.

A **line** (`SimpleGraph.Subgraph.IsLine`) is a connected subgraph with an edge in which every
vertex has at most two neighbours. In a tree a line is convex: it contains every vertex and every
edge of the path between two of its vertices (`SimpleGraph.IsTree.mem_verts_of_onPath`,
`SimpleGraph.IsTree.adj_of_onPath`). A nearest vertex of a line to `x` (`SimpleGraph.IsProj`) lies
on the path from `x` to every vertex of the line (`SimpleGraph.IsTree.isProj_onPath`).
-/

namespace SimpleGraph

variable {V : Type*} {G : SimpleGraph V}

/-- The vertex `m` lies on the path from `x` to `z`: `d x m + d m z = d x z`. -/
def OnPath (G : SimpleGraph V) (x z m : V) : Prop := G.dist x m + G.dist m z = G.dist x z

lemma onPath_left (x z : V) : G.OnPath x z x := by simp [OnPath]

lemma onPath_right (x z : V) : G.OnPath x z z := by simp [OnPath]

lemma OnPath.symm {x z m : V} (h : G.OnPath x z m) : G.OnPath z x m := by
  unfold OnPath at *; rw [G.dist_comm (u := z), G.dist_comm (u := m) (v := x), G.dist_comm (u := z)]
  omega

lemma onPath_comm {x z m : V} : G.OnPath x z m ↔ G.OnPath z x m := ⟨OnPath.symm, OnPath.symm⟩

/-- Along a walk, `d v m + d m w` is at most the length. -/
lemma add_dist_le_length {v w m : V} (p : G.Walk v w) (hm : m ∈ p.support) :
    G.dist v m + G.dist m w ≤ p.length := by
  classical
  have h := congrArg Walk.length (p.take_spec hm)
  rw [Walk.length_append] at h
  have h1 := dist_le (p.takeUntil m hm)
  have h2 := dist_le (p.dropUntil m hm)
  omega

namespace IsTree

variable (hT : G.IsTree)
include hT

lemma dist_triangle (x y z : V) : G.dist x z ≤ G.dist x y + G.dist y z :=
  hT.connected.dist_triangle

lemma dist_eq_zero_iff {x y : V} : G.dist x y = 0 ↔ x = y := hT.connected.dist_eq_zero_iff

lemma dist_pos {x y : V} (h : x ≠ y) : 0 < G.dist x y :=
  Nat.pos_of_ne_zero fun h0 => h ((hT.dist_eq_zero_iff).1 h0)

/-- Every vertex `x ≠ z` has a neighbour one step closer to `z`. -/
lemma exists_adj_dist {x z : V} (hxz : x ≠ z) : ∃ s, G.Adj x s ∧ G.dist s z + 1 = G.dist x z := by
  obtain ⟨p, hp⟩ := hT.connected.exists_walk_length_eq_dist x z
  cases p with
  | nil => exact absurd rfl hxz
  | @cons _ s _ h q =>
    refine ⟨s, h, ?_⟩
    have h1 := dist_le q
    have h2 := hT.dist_triangle x s z
    rw [dist_eq_one_iff_adj.2 h] at h2
    rw [Walk.length_cons] at hp
    omega

/-- If `v` is nearer to `a` and `w` nearer to `b` than to the other end of the edge `ab`, every
walk from `v` to `w` uses the edge. -/
lemma mem_edges_of_sides {a b v w : V} (hab : G.Adj a b) (hv : G.dist v a < G.dist v b)
    (hw : G.dist w b < G.dist w a) (p : G.Walk v w) : s(a, b) ∈ p.edges := by
  by_contra hp
  have hbr := isAcyclic_iff_forall_adj_isBridge.1 hT.isAcyclic hab
  obtain ⟨qa, hqa⟩ := hT.connected.exists_walk_length_eq_dist a v
  obtain ⟨qb, hqb⟩ := hT.connected.exists_walk_length_eq_dist w b
  have hab1 : G.dist a b = 1 := dist_eq_one_iff_adj.2 hab
  have hba1 : G.dist b a = 1 := dist_eq_one_iff_adj.2 hab.symm
  have ha : s(a, b) ∉ qa.edges := fun h => by
    have := add_dist_le_length qa (qa.snd_mem_support_of_mem_edges h)
    rw [G.dist_comm (u := a) (v := v), G.dist_comm (u := b) (v := v)] at *
    omega
  have hb : s(a, b) ∉ qb.edges := fun h => by
    have := add_dist_le_length qb (qb.fst_mem_support_of_mem_edges h)
    omega
  have := isBridge_iff_forall_walk_mem_edges.1 hbr ((qa.append p).append qb)
  simp only [Walk.edges_append, List.mem_append] at this
  tauto

/-- The two ends of an edge are at distances differing by exactly one from every vertex. -/
lemma dist_adj {a b : V} (hab : G.Adj a b) (v : V) :
    G.dist v b = G.dist v a + 1 ∨ G.dist v a = G.dist v b + 1 := by
  have := hT.dist_ne_of_adj v hab
  rcases hab.diff_dist_adj (u := v) with h | h | h <;> omega

/-- **Crossing an edge.** If `v` is on the side of `a` and `w` on the side of `b`, then
`d v w = d v a + 1 + d b w`. -/
lemma dist_cross {a b v w : V} (hab : G.Adj a b) (hv : G.dist v a < G.dist v b)
    (hw : G.dist w b < G.dist w a) : G.dist v w = G.dist v a + 1 + G.dist b w := by
  obtain ⟨p, hp⟩ := hT.connected.exists_walk_length_eq_dist v w
  have he := hT.mem_edges_of_sides hab hv hw p
  have h1 := add_dist_le_length p (p.fst_mem_support_of_mem_edges he)
  have h2 := add_dist_le_length p (p.snd_mem_support_of_mem_edges he)
  have h3 := hT.dist_triangle v a w
  have h4 := hT.dist_triangle a b w
  have hab1 : G.dist a b = 1 := dist_eq_one_iff_adj.2 hab
  have h5 := hT.dist_adj hab v
  have h6 := hT.dist_adj hab w
  rw [G.dist_comm (u := a) (v := w), G.dist_comm (u := b) (v := w)] at *
  omega

/-- **Concatenation.** If `u ≠ w`, `u` lies on the path from `a` to `w` and `w` on the path from
`u` to `b`, then `u` and `w` lie on the path from `a` to `b`. -/
lemma onPath_concat {a b u w : V} (huw : u ≠ w) (h1 : G.OnPath a w u) (h2 : G.OnPath u b w) :
    G.dist a b = G.dist a u + G.dist u w + G.dist w b := by
  unfold OnPath at h1 h2
  obtain ⟨s, hs, hsd⟩ := hT.exists_adj_dist huw
  have t1 := hT.dist_triangle a s w
  have t2 := hT.dist_triangle b w s
  have t3 := hT.dist_triangle u s b
  have t4 := hT.dist_triangle s w b
  have hus : G.dist u s = 1 := dist_eq_one_iff_adj.2 hs
  have c1 := G.dist_comm (u := w) (v := s)
  have c2 := G.dist_comm (u := b) (v := u)
  have c3 := G.dist_comm (u := s) (v := b)
  have c4 := G.dist_comm (u := w) (v := b)
  have ha : G.dist a u < G.dist a s := by omega
  have hb : G.dist b s < G.dist b u := by omega
  have := hT.dist_cross hs ha hb
  omega

/-- **Unique geodesic points.** Two vertices on the path from `x` to `z` at the same distance from
`x` are equal. -/
lemma onPath_unique {x z m m' : V} (h1 : G.OnPath x z m) (h2 : G.OnPath x z m')
    (h : G.dist x m = G.dist x m') : m = m' := by
  unfold OnPath at h1 h2
  by_contra hne
  obtain ⟨s, hs, hsd⟩ := hT.exists_adj_dist hne
  have c1 := G.dist_comm (u := m') (v := s)
  have c2 := G.dist_comm (u := m') (v := m)
  have c3 := G.dist_comm (u := z) (v := m)
  have c4 := G.dist_comm (u := z) (v := m')
  have c5 := G.dist_comm (u := s) (v := z)
  rcases hT.dist_adj hs x with hx | hx
  · have := hT.dist_cross hs (by omega : G.dist x m < G.dist x s)
      (by omega : G.dist m' s < G.dist m' m)
    omega
  · rcases hT.dist_adj hs z with hz | hz
    · have := hT.dist_cross hs (by omega : G.dist z m < G.dist z s)
        (by omega : G.dist m' s < G.dist m' m)
      omega
    · have := hT.dist_triangle x s z
      omega

/-- The path from `x` to `z` has a vertex at each distance `j ≤ d x z` from `x`. -/
lemma exists_onPath {x z : V} {j : ℕ} (hj : j ≤ G.dist x z) :
    ∃ m, G.OnPath x z m ∧ G.dist x m = j := by
  induction j with
  | zero => exact ⟨x, onPath_left x z, by simp⟩
  | succ j ih =>
    obtain ⟨m, hm, hmj⟩ := ih (by omega)
    unfold OnPath at hm
    have hmz : m ≠ z := by
      rintro rfl; simp at hm; omega
    obtain ⟨s, hs, hsd⟩ := hT.exists_adj_dist hmz
    have t1 := hT.dist_triangle x m s
    have t2 := hT.dist_triangle x s z
    have hms : G.dist m s = 1 := dist_eq_one_iff_adj.2 hs
    exact ⟨s, by unfold OnPath; omega, by omega⟩

/-- **Medians.** Any three vertices have a common vertex of their three paths. -/
lemma exists_median (x y z : V) :
    ∃ m, G.OnPath x y m ∧ G.OnPath y z m ∧ G.OnPath x z m := by
  suffices h : ∀ (k : ℕ) (x : V), G.dist x y = k →
      ∃ m, G.OnPath x y m ∧ G.OnPath y z m ∧ G.OnPath x z m from h _ x rfl
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  intro x hk
  by_cases hx : G.OnPath y z x
  · exact ⟨x, onPath_left x y, hx, onPath_left x z⟩
  have hxy : x ≠ y := by rintro rfl; exact hx (onPath_left x z)
  obtain ⟨s, hs, hsd⟩ := hT.exists_adj_dist hxy
  have hxs : G.dist x s = 1 := dist_eq_one_iff_adj.2 hs
  have c1 := G.dist_comm (u := x) (v := y)
  have c2 := G.dist_comm (u := s) (v := z)
  have c3 := G.dist_comm (u := x) (v := z)
  have c4 := G.dist_comm (u := s) (v := y)
  have hsz : G.dist z s + 1 = G.dist z x := by
    rcases hT.dist_adj hs z with h | h
    · exfalso
      have := hT.dist_cross hs (by omega : G.dist z x < G.dist z s)
        (by omega : G.dist y s < G.dist y x)
      apply hx; unfold OnPath
      rw [G.dist_comm (u := y) (v := z)]; omega
    · omega
  obtain ⟨m, h1, h2, h3⟩ := ih (G.dist s y) (by omega) s rfl
  unfold OnPath at h1 h2 h3
  have t1 := hT.dist_triangle x s m
  have t2 := hT.dist_triangle x m y
  have t3 := hT.dist_triangle x m z
  refine ⟨m, ?_, h2, ?_⟩ <;> unfold OnPath <;> omega

end IsTree

/-! ### Lines -/

/-- A **line**: a connected subgraph with at least one edge in which every vertex has at most two
neighbours. -/
structure Subgraph.IsLine (ℓ : G.Subgraph) : Prop where
  connected : ℓ.Connected
  edgeSet_nonempty : ℓ.edgeSet.Nonempty
  encard_neighborSet_le : ∀ v, (ℓ.neighborSet v).encard ≤ 2

/-- A vertex of a line has no three different neighbours in it. -/
lemma Subgraph.IsLine.eq_or_eq_or_eq {ℓ : G.Subgraph} (hℓ : ℓ.IsLine) {v a b c : V}
    (ha : ℓ.Adj v a) (hb : ℓ.Adj v b) (hc : ℓ.Adj v c) : a = b ∨ a = c ∨ b = c := by
  by_contra! h
  obtain ⟨hab, hac, hbc⟩ := h
  have hsub : ({a, b, c} : Set V) ⊆ ℓ.neighborSet v := by
    rintro x (rfl | rfl | rfl) <;> assumption
  have h3 : ({a, b, c} : Set V).encard = 3 := by
    rw [Set.encard_insert_of_notMem (by simp [hab, hac]), Set.encard_pair hbc]; rfl
  have := (Set.encard_le_encard hsub).trans (hℓ.encard_neighborSet_le v)
  rw [h3] at this
  exact absurd this (by decide)

/-- Two vertices of a connected subgraph are joined by a walk along its edges. -/
lemma Subgraph.Connected.exists_walk {ℓ : G.Subgraph} (hℓ : ℓ.Connected) {p q : V}
    (hp : p ∈ ℓ.verts) (hq : q ∈ ℓ.verts) : ∃ w : G.Walk p q, ∀ e ∈ w.edges, e ∈ ℓ.edgeSet := by
  suffices h : ∀ (a b : ℓ.verts) (w : ℓ.coe.Walk a b),
      ∃ w' : G.Walk a b, ∀ e ∈ w'.edges, e ∈ ℓ.edgeSet from
    h ⟨p, hp⟩ ⟨q, hq⟩ (hℓ.coe ⟨p, hp⟩ ⟨q, hq⟩).some
  intro a b w
  induction w with
  | nil => exact ⟨Walk.nil, by simp⟩
  | cons h w ih =>
    obtain ⟨w', hw'⟩ := ih
    refine ⟨Walk.cons (ℓ.adj_sub h) w', ?_⟩
    simp only [Walk.edges_cons, List.mem_cons]
    rintro e (rfl | he)
    · exact h
    · exact hw' e he

namespace IsTree

variable (hT : G.IsTree)
include hT

/-- **Lines are convex.** An edge on the path between two vertices of a connected subgraph is an
edge of the subgraph. -/
lemma adj_of_onPath {ℓ : G.Subgraph} (hℓ : ℓ.Connected) {p q a b : V} (hp : p ∈ ℓ.verts)
    (hq : q ∈ ℓ.verts) (hab : G.Adj a b) (ha : G.OnPath p q a) (hb : G.OnPath p q b) :
    ℓ.Adj a b := by
  obtain ⟨w, hw⟩ := hℓ.exists_walk hp hq
  unfold OnPath at ha hb
  rcases hT.dist_adj hab p with h | h
  · have := hT.mem_edges_of_sides hab (by omega) (by
      rw [G.dist_comm (u := q), G.dist_comm (u := q)]; omega) w
    exact hw _ this
  · have := hT.mem_edges_of_sides hab.symm (by omega) (by
      rw [G.dist_comm (u := q), G.dist_comm (u := q)]; omega) w
    exact (hw _ this).symm

/-- A vertex on the path between two vertices of a connected subgraph is a vertex of it. -/
lemma mem_verts_of_onPath {ℓ : G.Subgraph} (hℓ : ℓ.Connected) {p q m : V} (hp : p ∈ ℓ.verts)
    (hq : q ∈ ℓ.verts) (hm : G.OnPath p q m) : m ∈ ℓ.verts := by
  by_cases hmp : m = p
  · rwa [hmp]
  obtain ⟨s, hs, hsd⟩ := hT.exists_adj_dist hmp
  have hms : G.dist m s = 1 := dist_eq_one_iff_adj.2 hs
  have t := hT.dist_triangle s m q
  have c1 := G.dist_comm (u := m) (v := p)
  have c2 := G.dist_comm (u := s) (v := p)
  have c3 := G.dist_comm (u := s) (v := m)
  unfold OnPath at hm
  have hsp : G.OnPath p q s := by
    have := hT.dist_triangle p s q
    unfold OnPath; omega
  exact (hT.adj_of_onPath hℓ hp hq hs hm hsp).fst_mem

end IsTree

/-! ### Projections to a line -/

/-- `p` is a nearest vertex of `ℓ` to `x`. -/
def IsProj (ℓ : G.Subgraph) (x p : V) : Prop :=
  p ∈ ℓ.verts ∧ ∀ q ∈ ℓ.verts, G.dist x p ≤ G.dist x q

lemma exists_isProj {ℓ : G.Subgraph} (hne : ℓ.verts.Nonempty) (x : V) : ∃ p, IsProj ℓ x p := by
  classical
  have h : ∃ n, ∃ q ∈ ℓ.verts, G.dist x q = n := ⟨_, hne.some, hne.some_mem, rfl⟩
  obtain ⟨p, hp, hpn⟩ := Nat.find_spec h
  refine ⟨p, hp, fun q hq => ?_⟩
  rw [hpn]
  exact Nat.find_min' h ⟨q, hq, rfl⟩

namespace IsTree

variable (hT : G.IsTree)
include hT

/-- A nearest vertex of a line to `x` lies on the path from `x` to every vertex of the line. -/
lemma isProj_onPath {ℓ : G.Subgraph} (hℓ : ℓ.Connected) {x p q : V} (hp : IsProj ℓ x p)
    (hq : q ∈ ℓ.verts) : G.OnPath x q p := by
  obtain ⟨m, h1, h2, h3⟩ := hT.exists_median x p q
  have hm : m ∈ ℓ.verts := hT.mem_verts_of_onPath hℓ hp.1 hq h2
  have := hp.2 m hm
  unfold OnPath at h1
  have hmp : m = p := (hT.dist_eq_zero_iff).1 (by omega)
  rwa [hmp] at h3

/-- The nearest vertex is unique. -/
lemma isProj_unique {ℓ : G.Subgraph} (hℓ : ℓ.Connected) {x p p' : V} (hp : IsProj ℓ x p)
    (hp' : IsProj ℓ x p') : p = p' := by
  have h := hT.isProj_onPath hℓ hp hp'.1
  have := hp'.2 p hp.1
  unfold OnPath at h
  exact (hT.dist_eq_zero_iff).1 (by omega)

end IsTree

end SimpleGraph
