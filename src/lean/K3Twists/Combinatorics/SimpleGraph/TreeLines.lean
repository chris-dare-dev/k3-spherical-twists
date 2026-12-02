/-
Copyright (c) 2026 Chris Dare. All rights reserved.
Released under the MIT license.
-/
import K3Twists.Combinatorics.SimpleGraph.TreeMetric
import Mathlib.Basic.Real.Basic
import Mathlib.Order.Lattice
import Mathlib.Tactic.Linarith

/-!
# The four-point inequality on a tree with lines

Let `G` be a tree and `L` a set of lines in it (connected subgraphs with an edge in which every
vertex has at most two neighbours) of which two different ones share at most one edge. Let `y` be
an inner vertex of the path `[x, z]`. It is a **deep** point of `[x, z]` (`SimpleGraph.IsDeep`) if
one line of `L` contains the last two edges of `[x, y]` and the first two edges of `[y, z]`, and a
**shallow** point otherwise (`SimpleGraph.IsShallow`). A **cut vertex** of the pair `(x, z)`
(`SimpleGraph.IsCut`) is `x`, `z` or a shallow point of `[x, z]`.

Let `ρ : V → V → ℝ` be symmetric and `κ, C, δ₀ ≥ 0`, `ε₀ ≥ -κ` with

* (H0) `ρ x z ≤ ρ x y + ρ y z + κ` for pairwise different `x, y, z`;
* (H1) `ρ x z ≥ ρ x y + ρ y z - C` when `y` is a shallow point of `[x, z]`;
* (H2) on four different vertices of one line, the two largest of the three sums
  `ρ p₁ p₂ + ρ p₃ p₄`, `ρ p₁ p₃ + ρ p₂ p₄`, `ρ p₁ p₄ + ρ p₂ p₃` differ by at most `2 δ₀`;
* (H3) `ρ x y ≤ ε₀` for the two ends of an edge of a line.

These are the fields of `SimpleGraph.TreeLinesHypotheses`.

**Theorem C** (`SimpleGraph.TreeLinesHypotheses.fourPointAt`). For any four different vertices the
two largest of the three sums differ by at most `2 δ₀ + 8 max(C, κ) + 2 (ε₀ + κ)`.

The proof is that of the source. Number the points so that `d x₁ x₂ + d x₃ x₄` is the least of
the three sums of tree distances; then `[x₁, x₂]` and `[x₃, x₄]` are joined by a bridge `[u, u']`
through which the four crossing paths pass (`SimpleGraph.TreeLines.exists_bridge`). With
`ρ*(x, y) = ρ x y` for `x ≠ y` and `ρ*(x, x) = 0`:

* (a) if a vertex `m` of the bridge is a cut vertex of the four crossing pairs, all sums are within
  `2 max(C, κ)` of `T ρ*(x_i, m)`;
* (b) if `u = u'`, two deep pairs at `u` are disjoint (two lines would share two edges), so two
  of the three pairings consist of pairs cut at `u`;
* (c) otherwise `u` is a deep point of a crossing path on a line `ℓ`; `ℓ` contains the bridge and
  one first edge at `u'`, and splitting the six distances at the nearest vertices of `ℓ` reduces
  the inequality to (H2) on four vertices of `ℓ`, with (H3) for two lines crossing in one edge.

This is a statement about trees alone; no group or category appears.
-/

namespace Gromov

/-- The two largest of `S₁, S₂, S₃` differ by at most `c`. -/
def TwoLargestLE (S₁ S₂ S₃ c : ℝ) : Prop :=
  S₁ ≤ max S₂ S₃ + c ∧ S₂ ≤ max S₁ S₃ + c ∧ S₃ ≤ max S₁ S₂ + c

/-- For four points, the two largest of the three sums `ρ x₁ x₂ + ρ x₃ x₄`,
`ρ x₁ x₃ + ρ x₂ x₄` and `ρ x₁ x₄ + ρ x₂ x₃` differ by at most `c`: the four-point inequality
with `c = 2δ` at one quadruple. -/
def FourPointAt {X : Type*} (ρ : X → X → ℝ) (c : ℝ) (x₁ x₂ x₃ x₄ : X) : Prop :=
  TwoLargestLE (ρ x₁ x₂ + ρ x₃ x₄) (ρ x₁ x₃ + ρ x₂ x₄) (ρ x₁ x₄ + ρ x₂ x₃) c

namespace TwoLargestLE

variable {S₁ S₂ S₃ c : ℝ}

lemma swap12 (h : TwoLargestLE S₁ S₂ S₃ c) : TwoLargestLE S₂ S₁ S₃ c := by
  obtain ⟨h1, h2, h3⟩ := h
  exact ⟨h2, h1, by rwa [max_comm]⟩

lemma swap23 (h : TwoLargestLE S₁ S₂ S₃ c) : TwoLargestLE S₁ S₃ S₂ c := by
  obtain ⟨h1, h2, h3⟩ := h
  exact ⟨by rwa [max_comm], h3, h2⟩

lemma mono (h : TwoLargestLE S₁ S₂ S₃ c) {c' : ℝ} (hc : c ≤ c') : TwoLargestLE S₁ S₂ S₃ c' := by
  obtain ⟨h1, h2, h3⟩ := h
  exact ⟨by linarith, by linarith, by linarith⟩

lemma max_le_max_add {a b a' b' e : ℝ} (ha : a ≤ a' + e) (hb : b ≤ b' + e) :
    max a b ≤ max a' b' + e := by
  rcases le_total a b with h | h
  · rw [max_eq_right h]; linarith [le_max_right a' b']
  · rw [max_eq_left h]; linarith [le_max_left a' b']

/-- Within `a` below and `b` above of three numbers whose two largest differ by at most `c`, the
two largest differ by at most `c + a + b`. -/
lemma of_approx {T₁ T₂ T₃ a b : ℝ} (hT : TwoLargestLE T₁ T₂ T₃ c) (h1 : T₁ - a ≤ S₁)
    (h1' : S₁ ≤ T₁ + b) (h2 : T₂ - a ≤ S₂) (h2' : S₂ ≤ T₂ + b) (h3 : T₃ - a ≤ S₃)
    (h3' : S₃ ≤ T₃ + b) : TwoLargestLE S₁ S₂ S₃ (c + a + b) := by
  obtain ⟨k1, k2, k3⟩ := hT
  refine ⟨?_, ?_, ?_⟩
  · have := max_le_max_add (e := a) (a := T₂) (b := T₃) (a' := S₂) (b' := S₃) (by linarith)
      (by linarith)
    linarith
  · have := max_le_max_add (e := a) (a := T₁) (b := T₃) (a' := S₁) (b' := S₃) (by linarith)
      (by linarith)
    linarith
  · have := max_le_max_add (e := a) (a := T₁) (b := T₂) (a' := S₁) (b' := S₂) (by linarith)
      (by linarith)
    linarith

/-- The variant of `of_approx` with only an upper bound for `S₂`, and `T₁`, `T₃` close. -/
lemma of_approx_of_close {T₁ T₂ T₃ a b ε : ℝ} (hT : TwoLargestLE T₁ T₂ T₃ c) (h1 : T₁ - a ≤ S₁)
    (h1' : S₁ ≤ T₁ + b) (h2' : S₂ ≤ T₂ + b) (h3 : T₃ - a ≤ S₃) (h3' : S₃ ≤ T₃ + b)
    (h13 : T₁ ≤ T₃ + ε) (h31 : T₃ ≤ T₁ + ε) (hc : 0 ≤ c) :
    TwoLargestLE S₁ S₂ S₃ (c + a + b + ε) := by
  obtain ⟨-, k2, -⟩ := hT
  refine ⟨?_, ?_, ?_⟩
  · have := le_max_right S₂ S₃; linarith
  · have := max_le_max_add (e := a) (a := T₁) (b := T₃) (a' := S₁) (b' := S₃) (by linarith)
      (by linarith)
    have : 0 ≤ ε := by linarith
    linarith
  · have := le_max_left S₁ S₂; linarith

lemma add_const {R : ℝ} (h : TwoLargestLE S₁ S₂ S₃ c) :
    TwoLargestLE (R + S₁) (R + S₂) (R + S₃) c := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨?_, ?_, ?_⟩ <;> rw [max_add_add_left] <;> linarith

end TwoLargestLE

namespace FourPointAt

variable {X : Type*} {ρ : X → X → ℝ} {c : ℝ} {x₁ x₂ x₃ x₄ : X}

/-- The four-point inequality at the quadruple, in the form of `Gromov.FourPoint`. -/
lemma le (h : FourPointAt ρ c x₁ x₂ x₃ x₄) :
    ρ x₁ x₂ + ρ x₃ x₄ ≤ max (ρ x₁ x₃ + ρ x₂ x₄) (ρ x₁ x₄ + ρ x₂ x₃) + c := h.1

lemma swap12 (hs : ∀ x y, ρ x y = ρ y x) (h : FourPointAt ρ c x₂ x₁ x₃ x₄) :
    FourPointAt ρ c x₁ x₂ x₃ x₄ := by
  unfold FourPointAt at *
  rw [hs x₂ x₁, add_comm (ρ x₂ x₃), add_comm (ρ x₂ x₄)] at h
  exact h.swap23

lemma swap34 (hs : ∀ x y, ρ x y = ρ y x) (h : FourPointAt ρ c x₁ x₂ x₄ x₃) :
    FourPointAt ρ c x₁ x₂ x₃ x₄ := by
  unfold FourPointAt at *
  rw [hs x₄ x₃] at h
  exact h.swap23

lemma swap23 (hs : ∀ x y, ρ x y = ρ y x) (h : FourPointAt ρ c x₁ x₃ x₂ x₄) :
    FourPointAt ρ c x₁ x₂ x₃ x₄ := by
  unfold FourPointAt at *
  rw [hs x₃ x₂] at h
  exact h.swap12

lemma swap24 (hs : ∀ x y, ρ x y = ρ y x) (h : FourPointAt ρ c x₁ x₄ x₃ x₂) :
    FourPointAt ρ c x₁ x₂ x₃ x₄ :=
  swap23 hs (swap34 hs (swap23 hs h))

end FourPointAt

end Gromov

namespace SimpleGraph

open Gromov

variable {V : Type*} {G : SimpleGraph V}

section Defs

variable (G) (L : Set G.Subgraph)

/-- `y` is a **deep** point of the path `[x, z]`: an inner vertex such that one line of `L`
contains the last two edges `y a₁`, `a₁ a₂` of `[x, y]` and the first two edges `y b₁`, `b₁ b₂`
of `[y, z]`. -/
def IsDeep (x z y : V) : Prop :=
  y ≠ x ∧ y ≠ z ∧ G.OnPath x z y ∧ ∃ ℓ ∈ L, ∃ a₁ a₂ b₁ b₂ : V,
    ℓ.Adj y a₁ ∧ ℓ.Adj a₁ a₂ ∧ ℓ.Adj y b₁ ∧ ℓ.Adj b₁ b₂ ∧
    G.dist x a₁ + 1 = G.dist x y ∧ G.dist x a₂ + 2 = G.dist x y ∧
    G.dist z b₁ + 1 = G.dist z y ∧ G.dist z b₂ + 2 = G.dist z y

/-- `y` is a **shallow** point of `[x, z]`: an inner vertex that is not deep. -/
def IsShallow (x z y : V) : Prop :=
  y ≠ x ∧ y ≠ z ∧ G.OnPath x z y ∧ ¬ G.IsDeep L x z y

/-- `m` is a **cut vertex** of the pair `(x, z)`: an end of the path, or a shallow point of it. -/
def IsCut (x z m : V) : Prop := m = x ∨ m = z ∨ G.IsShallow L x z m

end Defs

/-- The hypotheses of Theorem C: a tree, a set `L` of lines of which two share at most one edge,
and a symmetric `ρ` with (H0)–(H3). -/
structure TreeLinesHypotheses (G : SimpleGraph V) (L : Set G.Subgraph) (ρ : V → V → ℝ)
    (κ C δ₀ ε₀ : ℝ) : Prop where
  isTree : G.IsTree
  isLine : ∀ ℓ ∈ L, ℓ.IsLine
  /-- (L) Two different lines share at most one edge. -/
  inter_subsingleton : ∀ ℓ ∈ L, ∀ ℓ' ∈ L, ℓ ≠ ℓ' → (ℓ.edgeSet ∩ ℓ'.edgeSet).Subsingleton
  symm : ∀ x y, ρ x y = ρ y x
  κ_nonneg : 0 ≤ κ
  C_nonneg : 0 ≤ C
  δ₀_nonneg : 0 ≤ δ₀
  neg_κ_le_ε₀ : -κ ≤ ε₀
  /-- (H0) The triangle inequality up to `κ`. -/
  triangle : ∀ x y z, x ≠ y → y ≠ z → x ≠ z → ρ x z ≤ ρ x y + ρ y z + κ
  /-- (H1) Additivity up to `C` at shallow points. -/
  shallow : ∀ x y z, G.IsShallow L x z y → ρ x y + ρ y z - C ≤ ρ x z
  /-- (H2) The four-point inequality along each line. -/
  fourPoint_line : ∀ ℓ ∈ L, ∀ p₁ p₂ p₃ p₄, p₁ ∈ ℓ.verts → p₂ ∈ ℓ.verts → p₃ ∈ ℓ.verts →
    p₄ ∈ ℓ.verts → p₁ ≠ p₂ → p₁ ≠ p₃ → p₁ ≠ p₄ → p₂ ≠ p₃ → p₂ ≠ p₄ → p₃ ≠ p₄ →
    FourPointAt ρ (2 * δ₀) p₁ p₂ p₃ p₄
  /-- (H3) The bound on the edges of the lines. -/
  edge_le : ∀ ℓ ∈ L, ∀ x y, ℓ.Adj x y → ρ x y ≤ ε₀

namespace TreeLines

/-- `ρ*(x, y) = ρ x y` for `x ≠ y`, and `ρ*(x, x) = 0`. -/
noncomputable def rhoStar (ρ : V → V → ℝ) (x y : V) : ℝ :=
  open Classical in if x = y then 0 else ρ x y

lemma rhoStar_of_ne {ρ : V → V → ℝ} {x y : V} (h : x ≠ y) : rhoStar ρ x y = ρ x y := by
  simp [rhoStar, h]

@[simp] lemma rhoStar_self (ρ : V → V → ℝ) (x : V) : rhoStar ρ x x = 0 := by simp [rhoStar]

lemma rhoStar_comm {ρ : V → V → ℝ} (hs : ∀ x y, ρ x y = ρ y x) (x y : V) :
    rhoStar ρ x y = rhoStar ρ y x := by
  by_cases h : x = y
  · subst h; rfl
  · rw [rhoStar_of_ne h, rhoStar_of_ne (Ne.symm h), hs]

/-- The bridge between `[x₁, x₂]` and `[x₃, x₄]`: the four crossing paths run through `u` and
`u'`. -/
structure Bridge (G : SimpleGraph V) (x₁ x₂ x₃ x₄ u u' : V) : Prop where
  d12 : G.dist x₁ x₂ = G.dist x₁ u + G.dist u x₂
  d34 : G.dist x₃ x₄ = G.dist x₃ u' + G.dist u' x₄
  d13 : G.dist x₁ x₃ = G.dist x₁ u + G.dist u u' + G.dist u' x₃
  d14 : G.dist x₁ x₄ = G.dist x₁ u + G.dist u u' + G.dist u' x₄
  d23 : G.dist x₂ x₃ = G.dist x₂ u + G.dist u u' + G.dist u' x₃
  d24 : G.dist x₂ x₄ = G.dist x₂ u + G.dist u u' + G.dist u' x₄

namespace Bridge

variable {x₁ x₂ x₃ x₄ u u' : V}

lemma swap12 (h : Bridge G x₁ x₂ x₃ x₄ u u') : Bridge G x₂ x₁ x₃ x₄ u u' where
  d12 := by rw [G.dist_comm, h.d12, add_comm, G.dist_comm (u := u), G.dist_comm (u := x₁)]
  d34 := h.d34
  d13 := h.d23
  d14 := h.d24
  d23 := h.d13
  d24 := h.d14

lemma swap34 (h : Bridge G x₁ x₂ x₃ x₄ u u') : Bridge G x₁ x₂ x₄ x₃ u u' where
  d12 := h.d12
  d34 := by rw [G.dist_comm, h.d34, add_comm, G.dist_comm (u := u'), G.dist_comm (u := x₃)]
  d13 := h.d14
  d14 := h.d13
  d23 := h.d24
  d24 := h.d23

end Bridge

/-- `m` is a cut vertex of the four crossing pairs. -/
def CutAll (G : SimpleGraph V) (L : Set G.Subgraph) (x₁ x₂ x₃ x₄ m : V) : Prop :=
  G.IsCut L x₁ x₃ m ∧ G.IsCut L x₁ x₄ m ∧ G.IsCut L x₂ x₃ m ∧ G.IsCut L x₂ x₄ m

lemma cutAll_swap12 {L : Set G.Subgraph} {x₁ x₂ x₃ x₄ m : V} :
    CutAll G L x₂ x₁ x₃ x₄ m ↔ CutAll G L x₁ x₂ x₃ x₄ m := by
  unfold CutAll; tauto

lemma cutAll_swap34 {L : Set G.Subgraph} {x₁ x₂ x₃ x₄ m : V} :
    CutAll G L x₁ x₂ x₄ x₃ m ↔ CutAll G L x₁ x₂ x₃ x₄ m := by
  unfold CutAll; tauto

end TreeLines

open TreeLines

lemma IsDeep.symm {L : Set G.Subgraph} {x z y : V} (h : G.IsDeep L x z y) : G.IsDeep L z x y := by
  obtain ⟨h1, h2, h3, ℓ, hℓ, a₁, a₂, b₁, b₂, e1, e2, e3, e4, d1, d2, d3, d4⟩ := h
  exact ⟨h2, h1, h3.symm, ℓ, hℓ, b₁, b₂, a₁, a₂, e3, e4, e1, e2, d3, d4, d1, d2⟩

lemma isCut_comm {L : Set G.Subgraph} {x z m : V} : G.IsCut L x z m ↔ G.IsCut L z x m := by
  unfold IsCut IsShallow
  constructor <;> rintro (h | h | ⟨h1, h2, h3, h4⟩)
  · exact Or.inr (Or.inl h)
  · exact Or.inl h
  · exact Or.inr (Or.inr ⟨h2, h1, h3.symm, fun hD => h4 hD.symm⟩)
  · exact Or.inr (Or.inl h)
  · exact Or.inl h
  · exact Or.inr (Or.inr ⟨h2, h1, h3.symm, fun hD => h4 hD.symm⟩)

lemma isCut_of_not_deep {L : Set G.Subgraph} {x z m : V} (h : G.OnPath x z m)
    (hD : ¬ G.IsDeep L x z m) : G.IsCut L x z m := by
  by_cases hx : m = x
  · exact Or.inl hx
  by_cases hz : m = z
  · exact Or.inr (Or.inl hz)
  exact Or.inr (Or.inr ⟨hx, hz, h, hD⟩)

lemma isDeep_of_not_isCut {L : Set G.Subgraph} {x z m : V} (h : G.OnPath x z m)
    (hC : ¬ G.IsCut L x z m) : G.IsDeep L x z m := by
  by_contra hD; exact hC (isCut_of_not_deep h hD)

namespace IsTree

variable (hT : G.IsTree)
include hT

/-- Two neighbours of `y` one step closer to `x` are equal. -/
lemma adj_toward_unique {x y s s' : V} (hs : G.Adj y s) (hs' : G.Adj y s')
    (h : G.dist x s + 1 = G.dist x y) (h' : G.dist x s' + 1 = G.dist x y) : s = s' := by
  have e := dist_eq_one_iff_adj.2 hs
  have e' := dist_eq_one_iff_adj.2 hs'
  refine hT.onPath_unique (x := y) (z := x) ?_ ?_ (by rw [e, e'])
  · unfold OnPath; rw [e, G.dist_comm (u := s), G.dist_comm (u := y)]; omega
  · unfold OnPath; rw [e', G.dist_comm (u := s'), G.dist_comm (u := y)]; omega

/-- The first steps from a point of `[a, b]` towards `a` and towards `b` differ. -/
lemma step_ne {a b m s t : V} (h : G.OnPath a b m) (hs : G.dist a s + 1 = G.dist a m)
    (ht : G.dist b t + 1 = G.dist b m) : s ≠ t := by
  rintro rfl
  have := hT.dist_triangle a s b
  unfold OnPath at h
  rw [G.dist_comm (u := s) (v := b), G.dist_comm (u := m) (v := b)] at *
  omega

/-- A vertex on `[x, z]` nearer to `x` than another lies on the path from `x` to it. -/
lemma onPath_of_le {x z m m' : V} (h : G.OnPath x z m) (h' : G.OnPath x z m')
    (hle : G.dist x m ≤ G.dist x m') : G.OnPath x m' m := by
  obtain ⟨m'', h1, h2⟩ := hT.exists_onPath (x := x) (z := m') hle
  have h3 : G.OnPath x z m'' := by
    unfold OnPath at *
    have := hT.dist_triangle m'' m' z
    have := hT.dist_triangle x m'' z
    omega
  rwa [hT.onPath_unique h3 h h2] at h1

end IsTree

namespace TreeLinesHypotheses

variable {L : Set G.Subgraph} {ρ : V → V → ℝ} {κ C δ₀ ε₀ : ℝ}
  (H : TreeLinesHypotheses G L ρ κ C δ₀ ε₀)
include H

lemma line_eq_of_edges {ℓ ℓ' : G.Subgraph} (hℓ : ℓ ∈ L) (hℓ' : ℓ' ∈ L) {a b c e : V}
    (h1 : ℓ.Adj a b) (h2 : ℓ.Adj c e) (h1' : ℓ'.Adj a b) (h2' : ℓ'.Adj c e)
    (hne : s(a, b) ≠ s(c, e)) : ℓ = ℓ' := by
  by_contra h
  exact hne (H.inter_subsingleton ℓ hℓ ℓ' hℓ' h ⟨h1, h1'⟩ ⟨h2, h2'⟩)

/-- Two lines through the two edges `y b`, `b c` of a path are equal. -/
lemma line_eq {ℓ ℓ' : G.Subgraph} (hℓ : ℓ ∈ L) (hℓ' : ℓ' ∈ L) {y b c : V} (h1 : ℓ.Adj y b)
    (h2 : ℓ.Adj b c) (h1' : ℓ'.Adj y b) (h2' : ℓ'.Adj b c) (hyc : y ≠ c) : ℓ = ℓ' := by
  refine H.line_eq_of_edges hℓ hℓ' h1 h2 h1' h2' fun h => ?_
  rcases Sym2.eq_iff.1 h with ⟨h3, -⟩ | ⟨h3, -⟩
  · exact G.ne_of_adj (ℓ.adj_sub h1) h3
  · exact hyc h3

lemma rhoStar_comm' (x y : V) : rhoStar ρ x y = rhoStar ρ y x := rhoStar_comm H.symm x y

/-- The upper half of the cut estimate, for any `m`. -/
lemma le_rhoStar_add {x z : V} (hxz : x ≠ z) (m : V) :
    ρ x z ≤ rhoStar ρ x m + rhoStar ρ m z + κ := by
  have := H.κ_nonneg
  by_cases hx : x = m
  · subst hx; rw [rhoStar_self, rhoStar_of_ne hxz]; linarith
  by_cases hz : m = z
  · subst hz; rw [rhoStar_self, rhoStar_of_ne hx]; linarith
  rw [rhoStar_of_ne hx, rhoStar_of_ne hz]
  exact H.triangle x m z hx hz hxz

/-- The cut estimate: at a cut vertex, `ρ` is additive up to `-C` and `κ`. -/
lemma cut_bounds {x z m : V} (hxz : x ≠ z) (hm : G.IsCut L x z m) :
    rhoStar ρ x m + rhoStar ρ m z - C ≤ ρ x z := by
  have := H.C_nonneg
  rcases hm with rfl | rfl | ⟨h1, h2, h3, h4⟩
  · rw [rhoStar_self, rhoStar_of_ne hxz]; linarith
  · rw [rhoStar_self, rhoStar_of_ne hxz]; linarith
  · rw [rhoStar_of_ne (Ne.symm h1), rhoStar_of_ne h2]
    exact H.shallow x m z ⟨h1, h2, h3, h4⟩

/-- **Entering a line.** The nearest vertex `p` of a line to `x` is a cut vertex of
`(x, q)` for every vertex `q` of the line. -/
lemma isCut_of_isProj {ℓ : G.Subgraph} (hℓ : ℓ ∈ L) {x p q : V} (hp : IsProj ℓ x p)
    (hq : q ∈ ℓ.verts) : G.IsCut L x q p := by
  have hT := H.isTree
  have conn := (H.isLine ℓ hℓ).connected
  by_cases hxp : p = x
  · exact Or.inl hxp
  refine isCut_of_not_deep (hT.isProj_onPath conn hp hq) fun hD => ?_
  obtain ⟨-, -, -, ℓ', hℓ', a₁, a₂, b₁, b₂, e1, e2, e3, e4, d1, d2, d3, d4⟩ := hD
  have f3 := dist_eq_one_iff_adj.2 (ℓ'.adj_sub e3)
  have f4 := dist_eq_one_iff_adj.2 (ℓ'.adj_sub e4)
  have t1 := hT.dist_triangle p b₁ b₂
  have t2 := hT.dist_triangle p b₂ q
  have c1 := G.dist_comm (u := b₁) (v := q)
  have c2 := G.dist_comm (u := b₂) (v := q)
  have c3 := G.dist_comm (u := p) (v := q)
  have hb1 : G.OnPath p q b₁ := by unfold OnPath; omega
  have hb2 : G.OnPath p q b₂ := by
    have := hT.dist_triangle p b₂ q
    unfold OnPath; omega
  have g1 := hT.adj_of_onPath conn hp.1 hq (ℓ'.adj_sub e3) (onPath_left p q) hb1
  have g2 := hT.adj_of_onPath conn hp.1 hq (ℓ'.adj_sub e4) hb1 hb2
  have hpb2 : p ≠ b₂ := by rintro rfl; omega
  have := H.line_eq hℓ hℓ' g1 g2 e3 e4 hpb2
  subst this
  have := hp.2 a₁ e1.snd_mem
  omega

/-- **Crossing a line.** For the nearest vertices `p ≠ q` of a line to `x` and `z`,
if they are at distance at least two or one of them is a cut vertex of `(x, z)`, then
`ρ x z = ρ*(x, p) + ρ p q + ρ*(q, z)` up to `-2C` and `2κ`. -/
lemma proj_bounds {ℓ : G.Subgraph} (hℓ : ℓ ∈ L) {x z p q : V} (hp : IsProj ℓ x p)
    (hq : IsProj ℓ z q) (hpq : p ≠ q) (hxz : x ≠ z)
    (hcond : 2 ≤ G.dist p q ∨ G.IsCut L x z p ∨ G.IsCut L x z q) :
    rhoStar ρ x p + ρ p q + rhoStar ρ q z - 2 * C ≤ ρ x z ∧
      ρ x z ≤ rhoStar ρ x p + ρ p q + rhoStar ρ q z + 2 * κ := by
  have hT := H.isTree
  have conn := (H.isLine ℓ hℓ).connected
  have hxq : G.OnPath x q p := hT.isProj_onPath conn hp hq.1
  have hzp : G.OnPath z p q := hT.isProj_onPath conn hq hp.1
  have hpath := hT.onPath_concat hpq hxq hzp.symm
  have hpz : p ≠ z := by
    intro h
    have := hq.2 z (h ▸ hp.1)
    simp only [dist_self, nonpos_iff_eq_zero] at this
    exact hpq (h.trans ((hT.dist_eq_zero_iff).1 this))
  have hxq' : x ≠ q := by
    intro h
    have := hp.2 x (h ▸ hq.1)
    simp only [dist_self, nonpos_iff_eq_zero] at this
    exact hpq (((hT.dist_eq_zero_iff).1 this).symm.trans h)
  have hxzp : G.OnPath x z p := by
    have := hT.dist_triangle x p z; have := hT.dist_triangle p q z; unfold OnPath; omega
  have hxzq : G.OnPath x z q := by
    have := hT.dist_triangle x q z; have := hT.dist_triangle x p q; unfold OnPath; omega
  -- if `p` and `q` are at distance at least two, `p` is a cut vertex of `(x, z)`
  have hcut2 : 2 ≤ G.dist p q → G.IsCut L x z p := by
    intro h2
    by_cases hxp : p = x
    · exact Or.inl hxp
    refine isCut_of_not_deep hxzp fun hD => ?_
    obtain ⟨-, -, -, ℓ', hℓ', a₁, a₂, b₁, b₂, e1, e2, e3, e4, d1, d2, d3, d4⟩ := hD
    have f3 := dist_eq_one_iff_adj.2 (ℓ'.adj_sub e3)
    have f4 := dist_eq_one_iff_adj.2 (ℓ'.adj_sub e4)
    have c1 := G.dist_comm (u := b₁) (v := z)
    have c2 := G.dist_comm (u := b₂) (v := z)
    have c3 := G.dist_comm (u := p) (v := z)
    have hb1 : G.OnPath p z b₁ := by
      have := hT.dist_triangle p b₁ z; unfold OnPath; omega
    have hb2 : G.OnPath p z b₂ := by
      have := hT.dist_triangle p b₁ b₂; have := hT.dist_triangle p b₂ z; unfold OnPath; omega
    have hqz : G.OnPath p z q := by
      unfold OnPath at hpath ⊢
      have := hT.dist_triangle p q z; have := hT.dist_triangle x p z; omega
    have hb1q := hT.onPath_of_le hb1 hqz (by omega)
    have hb2q := hT.onPath_of_le hb2 hqz (by have := hT.dist_triangle p b₁ b₂; omega)
    have g1 := hT.adj_of_onPath conn hp.1 hq.1 (ℓ'.adj_sub e3) (onPath_left p q) hb1q
    have g2 := hT.adj_of_onPath conn hp.1 hq.1 (ℓ'.adj_sub e4) hb1q hb2q
    have hpb2 : p ≠ b₂ := by rintro rfl; omega
    have := H.line_eq hℓ hℓ' g1 g2 e3 e4 hpb2
    subst this
    have := hp.2 a₁ e1.snd_mem
    omega
  have hs := H.symm
  have hκ := H.κ_nonneg
  have hC := H.C_nonneg
  have hpcase : G.IsCut L x z p → rhoStar ρ x p + ρ p q + rhoStar ρ q z - 2 * C ≤ ρ x z ∧
      ρ x z ≤ rhoStar ρ x p + ρ p q + rhoStar ρ q z + 2 * κ := by
    intro hcp
    have k1 := H.cut_bounds hxz hcp
    have k2 := H.le_rhoStar_add hxz p
    have hcq : G.IsCut L z p q := H.isCut_of_isProj hℓ hq hp.1
    have k3 := H.cut_bounds (Ne.symm hpz) hcq
    have k4 := H.le_rhoStar_add (Ne.symm hpz) q
    rw [rhoStar_of_ne hpz] at k1 k2
    rw [rhoStar_of_ne (Ne.symm hpq)] at k3 k4
    rw [hs z p, H.rhoStar_comm' z q, hs q p] at k3 k4
    constructor <;> linarith
  rcases hcond with h2 | hcp | hcq
  · exact hpcase (hcut2 h2)
  · exact hpcase hcp
  · have k1 := H.cut_bounds hxz hcq
    have k2 := H.le_rhoStar_add hxz q
    have hcp : G.IsCut L x q p := H.isCut_of_isProj hℓ hp hq.1
    have k3 := H.cut_bounds hxq' hcp
    have k4 := H.le_rhoStar_add hxq' p
    rw [rhoStar_of_ne hxq'] at k1 k2
    rw [rhoStar_of_ne hpq] at k3 k4
    constructor <;> linarith

/-- **Deep pairs at a vertex.** Two deep pairs at `m` with a common point do not
exist, when `m` lies on the three paths between the points. -/
lemma not_isDeep_isDeep {a b c m : V} (hab : G.OnPath a b m) (hac : G.OnPath a c m)
    (hbc : G.OnPath b c m) (h1 : G.IsDeep L a b m) (h2 : G.IsDeep L a c m) : False := by
  have hT := H.isTree
  obtain ⟨-, -, -, ℓ, hℓ, a₁, a₂, b₁, b₂, e1, e2, e3, e4, d1, d2, d3, d4⟩ := h1
  obtain ⟨-, -, -, ℓ', hℓ', a₁', a₂', c₁, c₂, e1', e2', e3', e4', d1', d2', d3', d4'⟩ := h2
  have ha1 : a₁' = a₁ := hT.adj_toward_unique (ℓ'.adj_sub e1') (ℓ.adj_sub e1) d1' d1
  subst ha1
  have ha2 : a₂' = a₂ :=
    hT.adj_toward_unique (x := a) (ℓ'.adj_sub e2') (ℓ.adj_sub e2) (by omega) (by omega)
  subst ha2
  have hma2 : m ≠ a₂' := by rintro rfl; omega
  have := H.line_eq hℓ hℓ' e1 e2 e1' e2' hma2
  subst this
  have n1 := hT.step_ne hab d1 d3
  have n2 := hT.step_ne hac d1 d3'
  have n3 := hT.step_ne hbc d3 d3'
  rcases (H.isLine ℓ hℓ).eq_or_eq_or_eq e1 e3 e3' with h | h | h
  · exact n1 h
  · exact n2 h
  · exact n3 h

end TreeLinesHypotheses

namespace TreeLines

variable (hT : G.IsTree)
include hT

/-- If the median of `x₁, x₂, x₃` comes before that of `x₁, x₂, x₄` on `[x₁, x₂]`, the pairing
`{13, 24}` has a smaller sum of distances than `{12, 34}`. -/
lemma bridge_aux {x₁ x₂ x₃ x₄ m₃ m₄ : V} (a1 : G.OnPath x₁ x₂ m₃) (a2 : G.OnPath x₂ x₃ m₃)
    (a3 : G.OnPath x₁ x₃ m₃) (b1 : G.OnPath x₁ x₂ m₄) (b2 : G.OnPath x₂ x₄ m₄)
    (b3 : G.OnPath x₁ x₄ m₄) (hlt : G.dist x₁ m₃ < G.dist x₁ m₄) :
    G.dist x₁ x₃ + G.dist x₂ x₄ < G.dist x₁ x₂ + G.dist x₃ x₄ := by
  have hne : m₃ ≠ m₄ := by rintro rfl; omega
  have o1 := hT.onPath_of_le a1 b1 hlt.le
  unfold OnPath at *
  have c1 := G.dist_comm (u := m₃) (v := x₂)
  have c2 := G.dist_comm (u := m₄) (v := x₂)
  have c3 := G.dist_comm (u := m₃) (v := m₄)
  have c4 := G.dist_comm (u := m₃) (v := x₃)
  have c5 := G.dist_comm (u := m₄) (v := x₃)
  have t1 := hT.dist_triangle x₃ m₃ m₄
  have t2 := hT.dist_triangle x₂ m₄ x₃
  have t3 := hT.dist_triangle m₃ m₄ x₄
  have t4 := hT.dist_triangle x₁ m₃ x₄
  have o2 : G.OnPath x₃ m₄ m₃ := by unfold OnPath; omega
  have o3 : G.OnPath m₃ x₄ m₄ := by unfold OnPath; omega
  have h := hT.onPath_concat hne o2 o3
  have hpos := hT.dist_pos hne
  omega

/-- **The bridge.** If `{12, 34}` has the least sum of tree distances among the three pairings,
there are `u ∈ [x₁, x₂]` and `u' ∈ [x₃, x₄]` through which the four crossing paths run. -/
lemma exists_bridge {x₁ x₂ x₃ x₄ : V}
    (h2 : G.dist x₁ x₂ + G.dist x₃ x₄ ≤ G.dist x₁ x₃ + G.dist x₂ x₄)
    (h3 : G.dist x₁ x₂ + G.dist x₃ x₄ ≤ G.dist x₁ x₄ + G.dist x₂ x₃) :
    ∃ u u', Bridge G x₁ x₂ x₃ x₄ u u' := by
  obtain ⟨m₃, a1, a2, a3⟩ := hT.exists_median x₁ x₂ x₃
  obtain ⟨m₄, b1, b2, b3⟩ := hT.exists_median x₁ x₂ x₄
  have heq : G.dist x₁ m₃ = G.dist x₁ m₄ := by
    rcases lt_trichotomy (G.dist x₁ m₃) (G.dist x₁ m₄) with h | h | h
    · have := bridge_aux hT a1 a2 a3 b1 b2 b3 h; omega
    · exact h
    · have := bridge_aux hT b1 b2 b3 a1 a2 a3 h
      rw [G.dist_comm (u := x₄) (v := x₃)] at this; omega
  have hm := hT.onPath_unique a1 b1 heq
  subst hm
  obtain ⟨u', c1, c2, c3⟩ := hT.exists_median x₃ x₄ m₃
  unfold OnPath at a1 a2 a3 b2 b3 c1 c2 c3
  have k1 := G.dist_comm (u := m₃) (v := x₃)
  have k2 := G.dist_comm (u := m₃) (v := x₄)
  have k3 := G.dist_comm (u := u') (v := m₃)
  have k4 := G.dist_comm (u := x₃) (v := u')
  have k5 := G.dist_comm (u := x₄) (v := u')
  exact ⟨m₃, u', by omega, by omega, by omega, by omega, by omega, by omega⟩

variable {x₁ x₂ x₃ x₄ u u' : V} (hB : Bridge G x₁ x₂ x₃ x₄ u u')
include hB

lemma Bridge.dist_left₁ {m : V} (hm : G.OnPath u u' m) :
    G.dist x₁ m = G.dist x₁ u + G.dist u m := by
  have := hB.d13; have := hT.dist_triangle x₁ u m; have := hT.dist_triangle x₁ m x₃
  have := hT.dist_triangle m u' x₃; unfold OnPath at hm; omega

lemma Bridge.dist_left₂ {m : V} (hm : G.OnPath u u' m) :
    G.dist x₂ m = G.dist x₂ u + G.dist u m := by
  have := hB.d23; have := hT.dist_triangle x₂ u m; have := hT.dist_triangle x₂ m x₃
  have := hT.dist_triangle m u' x₃; unfold OnPath at hm; omega

lemma Bridge.dist_right₃ {m : V} (hm : G.OnPath u u' m) :
    G.dist x₃ m = G.dist x₃ u' + G.dist u' m := by
  have := hB.d13; have := hT.dist_triangle x₃ u' m; have := hT.dist_triangle x₁ m x₃
  have := hT.dist_triangle x₁ u m; unfold OnPath at hm
  rw [G.dist_comm (u := x₃) (v := u'), G.dist_comm (u := x₃) (v := m),
    G.dist_comm (u := u') (v := m)] at *
  omega

lemma Bridge.dist_right₄ {m : V} (hm : G.OnPath u u' m) :
    G.dist x₄ m = G.dist x₄ u' + G.dist u' m := by
  have := hB.d14; have := hT.dist_triangle x₄ u' m; have := hT.dist_triangle x₁ m x₄
  have := hT.dist_triangle x₁ u m; unfold OnPath at hm
  rw [G.dist_comm (u := x₄) (v := u'), G.dist_comm (u := x₄) (v := m),
    G.dist_comm (u := u') (v := m)] at *
  omega

/-- The vertices of the bridge lie on the four crossing paths. -/
lemma Bridge.onPath_cross {m : V} (hm : G.OnPath u u' m) :
    G.OnPath x₁ x₃ m ∧ G.OnPath x₁ x₄ m ∧ G.OnPath x₂ x₃ m ∧ G.OnPath x₂ x₄ m := by
  have l1 := hB.dist_left₁ hT hm; have l2 := hB.dist_left₂ hT hm
  have r3 := hB.dist_right₃ hT hm; have r4 := hB.dist_right₄ hT hm
  have := hB.d13; have := hB.d14; have := hB.d23; have := hB.d24
  have c3 := G.dist_comm (u := x₃) (v := m); have c4 := G.dist_comm (u := x₄) (v := m)
  have c3' := G.dist_comm (u := x₃) (v := u'); have c4' := G.dist_comm (u := x₄) (v := u')
  have c5 := G.dist_comm (u := u') (v := m)
  unfold OnPath at *
  omega

end TreeLines

namespace TreeLinesHypotheses

variable {L : Set G.Subgraph} {ρ : V → V → ℝ} {κ C δ₀ ε₀ : ℝ}
  (H : TreeLinesHypotheses G L ρ κ C δ₀ ε₀)
include H

lemma bound_nonneg_aux : 2 * C + 2 * κ ≤ 2 * δ₀ + 8 * max C κ + 2 * (ε₀ + κ) := by
  have := H.δ₀_nonneg; have := H.neg_κ_le_ε₀; have := H.C_nonneg; have := H.κ_nonneg
  have := le_max_left C κ; have := le_max_right C κ
  linarith

/-- Cases (a) and (b) of the proof: all three sums are at most `T + 2κ`, and two of them are at
least `T - 2C`. -/
lemma twoLargestLE_of_center {S₁ S₂ S₃ T : ℝ} (h1 : S₁ ≤ T + 2 * κ) (h2 : S₂ ≤ T + 2 * κ)
    (h3 : S₃ ≤ T + 2 * κ) (l2 : T - 2 * C ≤ S₂) (l3 : T - 2 * C ≤ S₃) :
    TwoLargestLE S₁ S₂ S₃ (2 * δ₀ + 8 * max C κ + 2 * (ε₀ + κ)) := by
  refine TwoLargestLE.mono ?_ H.bound_nonneg_aux
  refine ⟨?_, ?_, ?_⟩
  · have := le_max_left S₂ S₃; linarith
  · have := le_max_right S₁ S₃; linarith
  · have := le_max_right S₁ S₂; linarith

/-- The sums at four points, all paths through `m`. -/
lemma sum_bounds {x₁ x₂ x₃ x₄ m : V} (h12 : x₁ ≠ x₂) (h34 : x₃ ≠ x₄) :
    ρ x₁ x₂ + ρ x₃ x₄ ≤ (rhoStar ρ x₁ m + rhoStar ρ x₂ m + rhoStar ρ x₃ m + rhoStar ρ x₄ m) +
      2 * κ := by
  have k1 := H.le_rhoStar_add h12 m
  have k2 := H.le_rhoStar_add h34 m
  rw [H.rhoStar_comm' m x₂] at k1
  rw [H.rhoStar_comm' m x₄] at k2
  linarith

lemma sum_lower {x₁ x₂ x₃ x₄ m : V} (h12 : x₁ ≠ x₂) (h34 : x₃ ≠ x₄)
    (c12 : G.IsCut L x₁ x₂ m) (c34 : G.IsCut L x₃ x₄ m) :
    (rhoStar ρ x₁ m + rhoStar ρ x₂ m + rhoStar ρ x₃ m + rhoStar ρ x₄ m) - 2 * C ≤
      ρ x₁ x₂ + ρ x₃ x₄ := by
  have k1 := H.cut_bounds h12 c12
  have k2 := H.cut_bounds h34 c34
  rw [H.rhoStar_comm' m x₂] at k1
  rw [H.rhoStar_comm' m x₄] at k2
  linarith

/-- **Case (a).** A vertex of the bridge is a cut vertex of the four crossing pairs. -/
lemma caseA {x₁ x₂ x₃ x₄ m : V} (h12 : x₁ ≠ x₂) (h13 : x₁ ≠ x₃) (h14 : x₁ ≠ x₄)
    (h23 : x₂ ≠ x₃) (h24 : x₂ ≠ x₄) (h34 : x₃ ≠ x₄) (hcut : CutAll G L x₁ x₂ x₃ x₄ m) :
    FourPointAt ρ (2 * δ₀ + 8 * max C κ + 2 * (ε₀ + κ)) x₁ x₂ x₃ x₄ := by
  obtain ⟨c13, c14, c23, c24⟩ := hcut
  have u1 := H.sum_bounds (m := m) h12 h34
  have u2 := H.sum_bounds (m := m) h13 h24
  have u3 := H.sum_bounds (m := m) h14 h23
  have l2 := H.sum_lower h13 h24 c13 c24
  have l3 := H.sum_lower h14 h23 c14 c23
  exact H.twoLargestLE_of_center (T := rhoStar ρ x₁ m + rhoStar ρ x₂ m + rhoStar ρ x₃ m +
    rhoStar ρ x₄ m) u1 (by linarith) (by linarith) (by linarith) (by linarith)

/-- **Case (b).** The two paths `[x₁, x₂]` and `[x₃, x₄]` meet in `m`. -/
lemma caseB {x₁ x₂ x₃ x₄ m : V} (h12 : x₁ ≠ x₂) (h13 : x₁ ≠ x₃) (h14 : x₁ ≠ x₄)
    (h23 : x₂ ≠ x₃) (h24 : x₂ ≠ x₄) (h34 : x₃ ≠ x₄) (o12 : G.OnPath x₁ x₂ m)
    (o34 : G.OnPath x₃ x₄ m) (o13 : G.OnPath x₁ x₃ m) (o14 : G.OnPath x₁ x₄ m)
    (o23 : G.OnPath x₂ x₃ m) (o24 : G.OnPath x₂ x₄ m) :
    FourPointAt ρ (2 * δ₀ + 8 * max C κ + 2 * (ε₀ + κ)) x₁ x₂ x₃ x₄ := by
  have ex : ∀ {a b c : V}, G.OnPath a b m → G.OnPath a c m → G.OnPath b c m →
      G.IsDeep L a b m → ¬ G.IsDeep L a c m := fun h1 h2 h3 d1 d2 =>
    H.not_isDeep_isDeep h1 h2 h3 d1 d2
  have u1 := H.sum_bounds (m := m) h12 h34
  have u2 := H.sum_bounds (m := m) h13 h24
  have u3 := H.sum_bounds (m := m) h14 h23
  have cut : ∀ {a b : V}, G.OnPath a b m → ¬ G.IsDeep L a b m → G.IsCut L a b m :=
    fun h hD => isCut_of_not_deep h hD
  unfold FourPointAt
  by_cases hA : G.IsDeep L x₁ x₃ m ∨ G.IsDeep L x₂ x₄ m
  · have n12 : ¬ G.IsDeep L x₁ x₂ m := by
      rcases hA with d | d
      · exact ex o13 o12 o23.symm d
      · exact fun d' => ex o24 o12.symm o14.symm d d'.symm
    have n34 : ¬ G.IsDeep L x₃ x₄ m := by
      rcases hA with d | d
      · exact ex o13.symm o34 o14 d.symm
      · exact fun d' => ex o24.symm o34.symm o23 d.symm d'.symm
    have n14 : ¬ G.IsDeep L x₁ x₄ m := by
      rcases hA with d | d
      · exact ex o13 o14 o34 d
      · exact fun d' => ex o24.symm o14.symm o12.symm d.symm d'.symm
    have n23 : ¬ G.IsDeep L x₂ x₃ m := by
      rcases hA with d | d
      · exact fun d' => ex o13.symm o23.symm o12 d.symm d'.symm
      · exact ex o24 o23 o34.symm d
    have l1 := H.sum_lower h12 h34 (cut o12 n12) (cut o34 n34)
    have l3 := H.sum_lower h14 h23 (cut o14 n14) (cut o23 n23)
    exact (H.twoLargestLE_of_center (S₁ := ρ x₁ x₃ + ρ x₂ x₄) (S₂ := ρ x₁ x₂ + ρ x₃ x₄)
      (S₃ := ρ x₁ x₄ + ρ x₂ x₃) (T := rhoStar ρ x₁ m + rhoStar ρ x₂ m + rhoStar ρ x₃ m +
        rhoStar ρ x₄ m) (by linarith) (by linarith) (by linarith) (by linarith)
        (by linarith)).swap12
  by_cases hB : G.IsDeep L x₁ x₄ m ∨ G.IsDeep L x₂ x₃ m
  · have n12 : ¬ G.IsDeep L x₁ x₂ m := by
      rcases hB with d | d
      · exact ex o14 o12 o24.symm d
      · exact fun d' => ex o23 o12.symm o13.symm d d'.symm
    have n34 : ¬ G.IsDeep L x₃ x₄ m := by
      rcases hB with d | d
      · exact fun d' => ex o14.symm o34.symm o13 d.symm d'.symm
      · exact ex o23.symm o34 o24 d.symm
    have n13 : ¬ G.IsDeep L x₁ x₃ m := by
      rcases hB with d | d
      · exact ex o14 o13 o34.symm d
      · exact fun d' => ex o23.symm o13.symm o12.symm d.symm d'.symm
    have n24 : ¬ G.IsDeep L x₂ x₄ m := by
      rcases hB with d | d
      · exact fun d' => ex o14.symm o24.symm o12 d.symm d'.symm
      · exact ex o23 o24 o34 d
    have l1 := H.sum_lower h12 h34 (cut o12 n12) (cut o34 n34)
    have l2 := H.sum_lower h13 h24 (cut o13 n13) (cut o24 n24)
    exact (H.twoLargestLE_of_center (S₁ := ρ x₁ x₄ + ρ x₂ x₃) (S₂ := ρ x₁ x₂ + ρ x₃ x₄)
      (S₃ := ρ x₁ x₃ + ρ x₂ x₄) (T := rhoStar ρ x₁ m + rhoStar ρ x₂ m + rhoStar ρ x₃ m +
        rhoStar ρ x₄ m) (by linarith) (by linarith) (by linarith) (by linarith)
        (by linarith)).swap12.swap23
  · push Not at hA hB
    have l2 := H.sum_lower h13 h24 (cut o13 hA.1) (cut o24 hA.2)
    have l3 := H.sum_lower h14 h23 (cut o14 hB.1) (cut o23 hB.2)
    exact H.twoLargestLE_of_center (T := rhoStar ρ x₁ m + rhoStar ρ x₂ m + rhoStar ρ x₃ m +
      rhoStar ρ x₄ m) u1 (by linarith) (by linarith) (by linarith) (by linarith)

/-- **Case (c), with the line found.** The line `ℓ` contains the last two edges of `[x₁, u]`, the
first and last edges of the bridge and the first edge of `[u', x₃]`. -/
lemma caseC₂ {x₁ x₂ x₃ x₄ u u' a₁ a₂ c₁ e s₃ : V} {ℓ : G.Subgraph} (h12 : x₁ ≠ x₂)
    (h13 : x₁ ≠ x₃) (h14 : x₁ ≠ x₄) (h23 : x₂ ≠ x₃) (h24 : x₂ ≠ x₄) (h34 : x₃ ≠ x₄)
    (hB : Bridge G x₁ x₂ x₃ x₄ u u') (huu : u ≠ u')
    (hA : ∀ m, G.OnPath u u' m → ¬ CutAll G L x₁ x₂ x₃ x₄ m) (hℓ : ℓ ∈ L)
    (ha1 : ℓ.Adj u a₁) (ha2 : ℓ.Adj a₁ a₂) (da1 : G.dist x₁ a₁ + 1 = G.dist x₁ u)
    (da2 : G.dist x₁ a₂ + 2 = G.dist x₁ u) (hc1 : ℓ.Adj u c₁)
    (dc1 : G.dist u' c₁ + 1 = G.dist u' u) (he : ℓ.Adj e u') (de : G.dist u e + 1 = G.dist u u')
    (hx3 : x₃ ≠ u') (hs3 : ℓ.Adj u' s₃) (ds3 : G.dist x₃ s₃ + 1 = G.dist x₃ u') :
    FourPointAt ρ (2 * δ₀ + 8 * max C κ + 2 * (ε₀ + κ)) x₁ x₂ x₃ x₄ := by
  have hT := H.isTree
  have line := H.isLine ℓ hℓ
  have conn := line.connected
  have hu : u ∈ ℓ.verts := ha1.fst_mem
  have hu' : u' ∈ ℓ.verts := hs3.fst_mem
  have hne : ℓ.verts.Nonempty := ⟨u, hu⟩
  -- the bridge
  have hn := hT.dist_pos huu
  have F1 := hB.dist_left₁ hT (onPath_right u u')
  have F2 := hB.dist_left₂ hT (onPath_right u u')
  have F3 := hB.dist_right₃ hT (onPath_left u u')
  have F4 := hB.dist_right₄ hT (onPath_left u u')
  have O12 : G.OnPath x₁ x₂ u := hB.d12.symm
  have O34 : G.OnPath x₃ x₄ u' := hB.d34.symm
  have cuu := G.dist_comm (u := u) (v := u')
  have O1 : G.OnPath x₁ u' u := F1.symm
  have O2 : G.OnPath x₂ u' u := F2.symm
  have O3 : G.OnPath u x₃ u' := by
    unfold OnPath; rw [G.dist_comm (u := u) (v := x₃), G.dist_comm (u := u') (v := x₃), F3]; omega
  have O4 : G.OnPath u x₄ u' := by
    unfold OnPath; rw [G.dist_comm (u := u) (v := x₄), G.dist_comm (u := u') (v := x₄), F4]; omega
  -- the nearest vertex `p₁` to `x₁`
  obtain ⟨p₁, hp₁⟩ := exists_isProj hne x₁
  have Op1 : G.OnPath x₁ u p₁ := hT.isProj_onPath conn hp₁ hu
  have hp1u : 2 ≤ G.dist p₁ u := by
    have := hp₁.2 a₂ ha2.snd_mem; unfold OnPath at Op1; omega
  -- the nearest vertex to `x₂` is `u`
  have hp₂ : IsProj ℓ x₂ u := by
    obtain ⟨p₂, hp₂⟩ := exists_isProj hne x₂
    suffices h : p₂ = u by rwa [h] at hp₂
    by_contra hpne
    have Op2 : G.OnPath x₂ u p₂ := hT.isProj_onPath conn hp₂ hu
    have hx2u : u ≠ x₂ := by
      intro h
      have := hp₂.2 u hu
      rw [← h, dist_self, nonpos_iff_eq_zero] at this
      exact hpne ((hT.dist_eq_zero_iff).1 this).symm
    obtain ⟨s, hs, ds⟩ := hT.exists_adj_dist hx2u
    have hus := dist_eq_one_iff_adj.2 hs
    have Ous : G.OnPath u x₂ s := by
      unfold OnPath; rw [hus, G.dist_comm (u := s)] at *; omega
    have Os := hT.onPath_of_le Ous Op2.symm (by rw [hus]; exact hT.dist_pos (Ne.symm hpne))
    have hadj := hT.adj_of_onPath conn hu hp₂.1 hs (onPath_left u p₂) Os
    have ds' : G.dist x₂ s + 1 = G.dist x₂ u := by
      rw [G.dist_comm (u := x₂), G.dist_comm (u := x₂)]; exact ds
    have n1 := hT.step_ne O1 da1 dc1
    have n2 := hT.step_ne O12 da1 ds'
    have n3 := hT.step_ne O2.symm dc1 ds'
    rcases line.eq_or_eq_or_eq ha1 hc1 hadj with h | h | h
    · exact n1 h
    · exact n2 h
    · exact n3 h
  -- the nearest vertex to `x₄` is `u'`
  have hp₄ : IsProj ℓ x₄ u' := by
    obtain ⟨p₄, hp₄⟩ := exists_isProj hne x₄
    suffices h : p₄ = u' by rwa [h] at hp₄
    by_contra hpne
    have Op4 : G.OnPath x₄ u' p₄ := hT.isProj_onPath conn hp₄ hu'
    have hx4u : u' ≠ x₄ := by
      intro h
      have := hp₄.2 u' hu'
      rw [← h, dist_self, nonpos_iff_eq_zero] at this
      exact hpne ((hT.dist_eq_zero_iff).1 this).symm
    obtain ⟨s, hs, ds⟩ := hT.exists_adj_dist hx4u
    have hus := dist_eq_one_iff_adj.2 hs
    have Ous : G.OnPath u' x₄ s := by
      unfold OnPath; rw [hus, G.dist_comm (u := s)] at *; omega
    have Os := hT.onPath_of_le Ous Op4.symm (by rw [hus]; exact hT.dist_pos (Ne.symm hpne))
    have hadj := hT.adj_of_onPath conn hu' hp₄.1 hs (onPath_left u' p₄) Os
    have ds' : G.dist x₄ s + 1 = G.dist x₄ u' := by
      rw [G.dist_comm (u := x₄), G.dist_comm (u := x₄)]; exact ds
    have n1 := hT.step_ne O3 de ds3
    have n2 := hT.step_ne O4 de ds'
    have n3 := hT.step_ne O34 ds3 ds'
    rcases line.eq_or_eq_or_eq he.symm hs3 hadj with h | h | h
    · exact n1 h
    · exact n2 h
    · exact n3 h
  -- the nearest vertex `p₃` to `x₃`
  obtain ⟨p₃, hp₃⟩ := exists_isProj hne x₃
  have Op3 : G.OnPath x₃ u' p₃ := hT.isProj_onPath conn hp₃ hu'
  have hp3s : G.dist x₃ p₃ < G.dist x₃ u' := by
    have := hp₃.2 s₃ hs3.snd_mem; omega
  have hp3u' : 1 ≤ G.dist p₃ u' := by unfold OnPath at Op3; omega
  -- the distances between `p₁, u, u', p₃`
  have D1 : G.dist p₁ u' = G.dist p₁ u + G.dist u u' := by
    have := hT.dist_triangle p₁ u u'; have := hT.dist_triangle x₁ p₁ u'
    unfold OnPath at Op1; omega
  have D2 : G.dist u p₃ = G.dist u u' + G.dist u' p₃ := by
    have := hT.dist_triangle u u' p₃; have := hT.dist_triangle x₃ p₃ u
    have := G.dist_comm (u := u) (v := p₃); have := G.dist_comm (u := u') (v := p₃)
    have := G.dist_comm (u := x₃) (v := u)
    unfold OnPath at Op3; omega
  have D3 : G.dist p₁ p₃ = G.dist p₁ u + G.dist u u' + G.dist u' p₃ :=
    hT.onPath_concat huu D1.symm D2.symm
  have cp := G.dist_comm (u := p₃) (v := u')
  have np1u : p₁ ≠ u := by rintro rfl; simp at hp1u
  have np1u' : p₁ ≠ u' := by rintro rfl; simp at D1; omega
  have np1p3 : p₁ ≠ p₃ := by rintro rfl; simp at D3; omega
  have nup3 : u ≠ p₃ := by rintro rfl; simp at D2; omega
  have nu'p3 : u' ≠ p₃ := by rintro rfl; simp at hp3u'
  -- (H2) on `p₁, u, p₃, u'`
  have hH2 := H.fourPoint_line ℓ hℓ p₁ u p₃ u' hp₁.1 hu hp₃.1 hu' np1u np1p3 np1u' nup3 huu
    (Ne.symm nu'p3)
  -- five of the six distances
  have B12 := H.proj_bounds hℓ hp₁ hp₂ np1u h12 (Or.inl hp1u)
  have B13 := H.proj_bounds hℓ hp₁ hp₃ np1p3 h13 (Or.inl (by omega))
  have B14 := H.proj_bounds hℓ hp₁ hp₄ np1u' h14 (Or.inl (by omega))
  have B23 := H.proj_bounds hℓ hp₂ hp₃ nup3 h23 (Or.inl (by omega))
  -- the pair `{3, 4}`
  have Oe : G.OnPath u u' e := by
    have := dist_eq_one_iff_adj.2 (ℓ.adj_sub he); unfold OnPath; omega
  have de1 : G.dist x₁ e + 1 = G.dist x₁ u' := by
    have := hB.dist_left₁ hT Oe; omega
  have de2 : G.dist x₂ e + 1 = G.dist x₂ u' := by
    have := hB.dist_left₂ hT Oe; omega
  have nes3 : e ≠ s₃ := hT.step_ne O3 de ds3
  have cond34 : 2 ≤ G.dist p₃ u' ∨ G.IsCut L x₃ x₄ p₃ ∨ G.IsCut L x₃ x₄ u' := by
    by_cases h2 : 2 ≤ G.dist p₃ u'
    · exact Or.inl h2
    refine Or.inr (Or.inr ?_)
    have h1 : G.dist p₃ u' = 1 := by omega
    have hp3s3 : p₃ = s₃ := hT.adj_toward_unique (y := u') (x := x₃)
      (dist_eq_one_iff_adj.1 (by rw [G.dist_comm]; exact h1)) (ℓ.adj_sub hs3)
      (by unfold OnPath at Op3; omega) ds3
    subst hp3s3
    -- `u'` is a cut vertex of `(x₁, x₃)` and of `(x₂, x₃)`
    have cutx3 : ∀ x, x ≠ u' → G.OnPath x x₃ u' → G.dist x e + 1 = G.dist x u' →
        G.IsCut L x x₃ u' := by
      intro x hxu O hxe
      refine isCut_of_not_deep O fun hD => ?_
      obtain ⟨-, -, -, ℓ', hℓ', a, a', b, b', f1, f2, f3, f4, g1, g2, g3, g4⟩ := hD
      have ha : a = e := hT.adj_toward_unique (ℓ'.adj_sub f1) (ℓ.adj_sub he.symm) g1 hxe
      have hb : b = p₃ := hT.adj_toward_unique (ℓ'.adj_sub f3) (ℓ.adj_sub hs3) g3 ds3
      subst ha hb
      have := H.line_eq_of_edges hℓ' hℓ f1 f3 he.symm hs3 (by
        intro h; rcases Sym2.eq_iff.1 h with ⟨-, h⟩ | ⟨h, -⟩
        · exact nes3 h
        · exact (G.ne_of_adj (ℓ.adj_sub hs3)) h)
      subst this
      have := hp₃.2 b' f4.snd_mem
      omega
    have nx1 : x₁ ≠ u' := by rintro rfl; simp at F1; omega
    have nx2 : x₂ ≠ u' := by rintro rfl; simp at F2; omega
    have c13 := cutx3 x₁ nx1 (hB.onPath_cross hT (onPath_right u u')).1 de1
    have c23 := cutx3 x₂ nx2 (hB.onPath_cross hT (onPath_right u u')).2.2.1 de2
    have hnot := hA u' (onPath_right u u')
    -- the crossing pair through `x₄` that is deep at `u'` gives a line `ℓ₄`
    have key : ∀ x, G.OnPath x x₄ u' → G.dist x e + 1 = G.dist x u' →
        ¬ G.IsCut L x x₄ u' → G.IsCut L x₃ x₄ u' := by
      intro x O hxe hnc
      obtain ⟨-, -, -, ℓ₄, hℓ₄, a, a', b, b', f1, f2, f3, f4, g1, g2, g3, g4⟩ :=
        isDeep_of_not_isCut O hnc
      have ha : a = e := hT.adj_toward_unique (ℓ₄.adj_sub f1) (ℓ.adj_sub he.symm) g1 hxe
      subst ha
      refine isCut_of_not_deep O34 fun hD => ?_
      obtain ⟨-, -, -, ℓ'', hℓ'', c, c', b₂, b₂', k1, k2, k3, k4, j1, j2, j3, j4⟩ := hD
      have hb : b₂ = b := hT.adj_toward_unique (ℓ''.adj_sub k3) (ℓ₄.adj_sub f3) j3 g3
      subst hb
      have hb' : b₂' = b' := hT.adj_toward_unique (x := x₄) (ℓ''.adj_sub k4) (ℓ₄.adj_sub f4)
        (by omega) (by omega)
      subst hb'
      have hu'b' : u' ≠ b₂' := by rintro rfl; omega
      have := H.line_eq hℓ'' hℓ₄ k3 k4 f3 f4 hu'b'
      subst this
      have hc : c = p₃ := hT.adj_toward_unique (ℓ''.adj_sub k1) (ℓ.adj_sub hs3) j1 ds3
      subst hc
      have n1 := hT.step_ne O4 de j3
      have n2 := hT.step_ne O34 ds3 j3
      rcases (H.isLine ℓ'' hℓ'').eq_or_eq_or_eq f1 k1 k3 with h | h | h
      · exact nes3 h
      · exact n1 h
      · exact n2 h
    by_cases c14 : G.IsCut L x₁ x₄ u'
    · by_cases c24 : G.IsCut L x₂ x₄ u'
      · exact absurd ⟨c13, c14, c23, c24⟩ hnot
      · exact key x₂ (hB.onPath_cross hT (onPath_right u u')).2.2.2 de2 c24
    · exact key x₁ (hB.onPath_cross hT (onPath_right u u')).2.1 de1 c14
  have B34 := H.proj_bounds hℓ hp₃ hp₄ (Ne.symm nu'p3) h34 cond34
  -- the rest is arithmetic
  have hs := H.symm
  have r2 := H.rhoStar_comm' u x₂
  have r3 := H.rhoStar_comm' p₃ x₃
  have r4 := H.rhoStar_comm' u' x₄
  have hκ := H.κ_nonneg
  have hC := H.C_nonneg
  have hδ := H.δ₀_nonneg
  have hε := H.neg_κ_le_ε₀
  have hmC := le_max_left C κ
  have hmκ := le_max_right C κ
  unfold FourPointAt at hH2 ⊢
  set R := rhoStar ρ x₁ p₁ + rhoStar ρ x₂ u + rhoStar ρ x₃ p₃ + rhoStar ρ x₄ u'
  have hH2' := TwoLargestLE.add_const (R := R) hH2
  by_cases c24 : 2 ≤ G.dist u u' ∨ G.IsCut L x₂ x₄ u ∨ G.IsCut L x₂ x₄ u'
  · have B24 := H.proj_bounds hℓ hp₂ hp₄ huu h24 c24
    refine (TwoLargestLE.of_approx hH2' (a := 4 * C) (b := 4 * κ) ?_ ?_ ?_ ?_ ?_ ?_).mono ?_
    all_goals linarith [B12.1, B12.2, B34.1, B34.2, B13.1, B13.2, B24.1, B24.2, B14.1, B14.2,
      B23.1, B23.2]
  · -- two lines crossing in one edge
    push Not at c24
    have hn1 : G.dist u u' = 1 := by omega
    have hc1u' : c₁ = u' := by
      have : G.dist u' c₁ = 0 := by omega
      exact ((hT.dist_eq_zero_iff).1 this).symm
    subst hc1u'
    have hε₀ := H.edge_le ℓ hℓ u c₁ hc1
    have nux4 : u ≠ x₄ := by rintro rfl; simp at F4; omega
    have k1 := H.le_rhoStar_add h24 u
    have k2 := H.le_rhoStar_add nux4 c₁
    rw [rhoStar_of_ne nux4] at k1
    rw [rhoStar_of_ne huu] at k2
    have t1 := H.triangle p₁ u c₁ np1u huu np1u'
    have t2 := H.triangle p₁ c₁ u np1u' (Ne.symm huu) np1u
    have t3 := H.triangle u c₁ p₃ huu nu'p3 nup3
    have t4 := H.triangle c₁ u p₃ (Ne.symm huu) nup3 nu'p3
    rw [hs c₁ u] at t2 t4
    have t5 := hs p₃ c₁
    refine (TwoLargestLE.of_approx_of_close hH2' (a := 4 * C) (b := 4 * κ)
      (ε := 2 * (ε₀ + κ)) ?_ ?_ ?_ ?_ ?_ ?_ ?_ (by linarith)).mono ?_
    all_goals linarith [B12.1, B12.2, B34.1, B34.2, B13.1, B13.2, B14.1, B14.2, B23.1, B23.2]

/-- **Case (c).** `u ≠ u'`, no vertex of the bridge is a cut vertex of the four crossing pairs,
and `u` is a deep point of `[x₁, x₃]`. The line through the deep point contains the bridge and a
first edge at `u'`. -/
lemma caseC₁ {x₁ x₂ x₃ x₄ u u' : V} (h12 : x₁ ≠ x₂) (h13 : x₁ ≠ x₃) (h14 : x₁ ≠ x₄)
    (h23 : x₂ ≠ x₃) (h24 : x₂ ≠ x₄) (h34 : x₃ ≠ x₄) (hB : Bridge G x₁ x₂ x₃ x₄ u u')
    (huu : u ≠ u') (hA : ∀ m, G.OnPath u u' m → ¬ CutAll G L x₁ x₂ x₃ x₄ m)
    (hD : G.IsDeep L x₁ x₃ u) :
    FourPointAt ρ (2 * δ₀ + 8 * max C κ + 2 * (ε₀ + κ)) x₁ x₂ x₃ x₄ := by
  classical
  have hT := H.isTree
  obtain ⟨-, -, -, ℓ, hℓ, a₁, a₂, b₁, b₂, ha1, ha2, hb1, hb2, da1, da2, db1, db2⟩ := hD
  obtain ⟨n, hn⟩ : ∃ n, G.dist u u' = n := ⟨_, rfl⟩
  have hn1 : 1 ≤ n := hn ▸ hT.dist_pos huu
  -- the vertices `γ r` of the bridge
  have hγ : ∀ r : ℕ, ∃ m, r ≤ n → G.OnPath u u' m ∧ G.dist u m = r := by
    intro r
    by_cases hr : r ≤ n
    · obtain ⟨m, h1, h2⟩ := hT.exists_onPath (x := u) (z := u') (hn ▸ hr)
      exact ⟨m, fun _ => ⟨h1, h2⟩⟩
    · exact ⟨u, fun h => absurd h hr⟩
  choose γ hγ using hγ
  have γuniq : ∀ r m, G.OnPath u u' m → G.dist u m = r → m = γ r := by
    intro r m hm hr
    have hrn : r ≤ n := by unfold OnPath at hm; omega
    exact hT.onPath_unique hm (hγ r hrn).1 (by rw [hr, (hγ r hrn).2])
  have γ0 : γ 0 = u := (γuniq 0 u (onPath_left u u') (by simp)).symm
  have γn : γ n = u' := (γuniq n u' (onPath_right u u') (by simp [hn])).symm
  have γx1 : ∀ r ≤ n, G.dist x₁ (γ r) = G.dist x₁ u + r := fun r hr => by
    rw [hB.dist_left₁ hT (hγ r hr).1, (hγ r hr).2]
  have γx2 : ∀ r ≤ n, G.dist x₂ (γ r) = G.dist x₂ u + r := fun r hr => by
    rw [hB.dist_left₂ hT (hγ r hr).1, (hγ r hr).2]
  have γu' : ∀ r ≤ n, G.dist u' (γ r) + r = n := fun r hr => by
    have h1 := (hγ r hr).1
    have h2 := (hγ r hr).2
    have := G.dist_comm (u := u') (v := γ r)
    unfold OnPath at h1; omega
  have γx3 : ∀ r ≤ n, G.dist x₃ (γ r) + r = G.dist x₃ u' + n := fun r hr => by
    rw [hB.dist_right₃ hT (hγ r hr).1]; have := γu' r hr; omega
  have γx4 : ∀ r ≤ n, G.dist x₄ (γ r) + r = G.dist x₄ u' + n := fun r hr => by
    rw [hB.dist_right₄ hT (hγ r hr).1]; have := γu' r hr; omega
  have γadj : ∀ r < n, G.Adj (γ r) (γ (r + 1)) := by
    intro r hr
    have h := hT.onPath_of_le (hγ r hr.le).1 (hγ (r + 1) hr).1
      (by rw [(hγ r hr.le).2, (hγ (r + 1) hr).2]; omega)
    unfold OnPath at h
    rw [(hγ r hr.le).2, (hγ (r + 1) hr).2] at h
    exact dist_eq_one_iff_adj.1 (by omega)
  -- the edges of the bridge that lie on `ℓ`
  let P : ℕ → Prop := fun s => ∀ r < s, ℓ.Adj (γ r) (γ (r + 1))
  have hγ1 : γ 1 = b₁ := by
    have h := γadj 0 hn1
    rw [γ0] at h
    refine hT.adj_toward_unique (x := x₃) h (ℓ.adj_sub hb1) ?_ db1
    have := γx3 1 hn1; have := γx3 0 (by omega); rw [γ0] at this; omega
  have hP1 : P 1 := by
    intro r hr
    obtain rfl : r = 0 := by omega
    rw [γ0, zero_add, hγ1]; exact hb1
  have hP2 : 2 ≤ n → P 2 := by
    intro h2 r hr
    rcases Nat.lt_succ_iff_lt_or_eq.1 hr with hr | rfl
    · exact hP1 r hr
    · have h := γadj 1 h2
      rw [hγ1] at h
      have hγ2 : γ 2 = b₂ := by
        refine hT.adj_toward_unique (x := x₃) h (ℓ.adj_sub hb2) ?_ (by omega)
        have := γx3 2 h2; have := γx3 1 hn1; rw [hγ1] at this; omega
      rw [hγ1, hγ2]; exact hb2
  -- the line contains the bridge and a first edge at `u'`
  have claim : P n ∧ ((x₃ ≠ u' ∧ ∃ s, ℓ.Adj u' s ∧ G.dist x₃ s + 1 = G.dist x₃ u') ∨
      (x₄ ≠ u' ∧ ∃ s, ℓ.Adj u' s ∧ G.dist x₄ s + 1 = G.dist x₄ u')) := by
    by_contra hcl
    rcases Nat.lt_or_ge n 2 with hn2 | hn2
    · obtain rfl : n = 1 := by omega
      apply hcl
      have hx3u : G.dist x₃ u = G.dist x₃ u' + 1 := by
        have := γx3 0 (by omega); rw [γ0] at this; omega
      refine ⟨hP1, Or.inl ⟨?_, b₂, ?_, by omega⟩⟩
      · rintro rfl; rw [dist_self] at hx3u; omega
      · rw [← γn, hγ1]; exact hb2
    set t := Nat.findGreatest P n with ht_def
    have ht : t ≤ n := Nat.findGreatest_le n
    have hPt : P t := Nat.findGreatest_spec (P := P) hn1 hP1
    have ht2 : 2 ≤ t := Nat.le_findGreatest hn2 (hP2 hn2)
    have hwO := (hγ t ht).1
    have key : ∀ x y, (∀ r ≤ n, G.dist x (γ r) = G.dist x u + r) →
        (∀ r ≤ n, G.dist y (γ r) + r = G.dist y u' + n) → (y = x₃ ∨ y = x₄) →
        G.OnPath x y (γ t) → G.IsCut L x y (γ t) := by
      intro x y hx hy hyy O
      by_cases hwx : γ t = x
      · exact Or.inl hwx
      by_cases hwy : γ t = y
      · exact Or.inr (Or.inl hwy)
      refine isCut_of_not_deep O fun hD' => ?_
      obtain ⟨-, -, -, ℓ', hℓ', a, a', b, b', f1, f2, f3, f4, g1, g2, g3, g4⟩ := hD'
      have e1 : t - 1 + 1 = t := by omega
      have e2 : t - 2 + 1 = t - 1 := by omega
      have adj1 := γadj (t - 1) (by omega)
      rw [e1] at adj1
      have adj2 := γadj (t - 2) (by omega)
      rw [e2] at adj2
      have ha : a = γ (t - 1) := by
        refine hT.adj_toward_unique (x := x) (ℓ'.adj_sub f1) adj1.symm g1 ?_
        have := hx t ht; have := hx (t - 1) (by omega); omega
      subst ha
      have ha' : a' = γ (t - 2) := by
        refine hT.adj_toward_unique (x := x) (ℓ'.adj_sub f2) adj2.symm (by omega) ?_
        have := hx (t - 1) (by omega); have := hx (t - 2) (by omega); omega
      subst ha'
      have l1 := hPt (t - 1) (by omega)
      rw [e1] at l1
      have l2 := hPt (t - 2) (by omega)
      rw [e2] at l2
      have hne : γ t ≠ γ (t - 2) := by
        intro h; have := (hγ t ht).2; rw [h, (hγ (t - 2) (by omega)).2] at this; omega
      have := H.line_eq hℓ' hℓ f1 f2 l1.symm l2.symm hne
      subst this
      rcases Nat.lt_or_ge t n with htn | htn
      · have hb : b = γ (t + 1) := by
          refine hT.adj_toward_unique (x := y) (ℓ'.adj_sub f3) (γadj t htn) g3 ?_
          have := hy t ht; have := hy (t + 1) htn; omega
        subst hb
        have hP : P (t + 1) := by
          intro r hr
          rcases Nat.lt_succ_iff_lt_or_eq.1 hr with hr | rfl
          · exact hPt r hr
          · exact f3
        exact Nat.findGreatest_is_greatest (lt_add_one t) htn hP
      · have htn' : t = n := le_antisymm ht htn
        apply hcl
        rw [htn', γn] at f3 g3 hwy
        refine ⟨htn' ▸ hPt, ?_⟩
        rcases hyy with rfl | rfl
        · exact Or.inl ⟨Ne.symm hwy, b, f3, g3⟩
        · exact Or.inr ⟨Ne.symm hwy, b, f3, g3⟩
    obtain ⟨o13, o14, o23, o24⟩ := hB.onPath_cross hT hwO
    exact hA _ hwO ⟨key x₁ x₃ γx1 γx3 (Or.inl rfl) o13, key x₁ x₄ γx1 γx4 (Or.inr rfl) o14,
      key x₂ x₃ γx2 γx3 (Or.inl rfl) o23, key x₂ x₄ γx2 γx4 (Or.inr rfl) o24⟩
  obtain ⟨hPn, hg⟩ := claim
  -- the first and the last edge of the bridge
  have hc1 : ℓ.Adj u (γ 1) := by have := hPn 0 hn1; rwa [γ0] at this
  have dc1 : G.dist u' (γ 1) + 1 = G.dist u' u := by
    have := γu' 1 hn1; rw [G.dist_comm (u := u') (v := u), hn]; omega
  have he : ℓ.Adj (γ (n - 1)) u' := by
    have := hPn (n - 1) (by omega); rwa [show n - 1 + 1 = n by omega, γn] at this
  have de : G.dist u (γ (n - 1)) + 1 = G.dist u u' := by
    rw [(hγ (n - 1) (by omega)).2, hn]; omega
  rcases hg with ⟨hx3, s₃, hs3, ds3⟩ | ⟨hx4, s₄, hs4, ds4⟩
  · exact H.caseC₂ h12 h13 h14 h23 h24 h34 hB huu hA hℓ ha1 ha2 da1 da2 hc1 dc1 he de hx3 hs3
      ds3
  · refine FourPointAt.swap34 H.symm (H.caseC₂ h12 h14 h13 h24 h23 (Ne.symm h34) hB.swap34 huu
      (fun m hm hc => hA m hm (cutAll_swap34.1 hc)) hℓ ha1 ha2 da1 da2 hc1 dc1 he de hx4 hs4 ds4)

/-- Theorem C when `{12, 34}` is the pairing with the least sum of tree distances. -/
lemma fourPointAt_of_le {x₁ x₂ x₃ x₄ : V} (h12 : x₁ ≠ x₂) (h13 : x₁ ≠ x₃) (h14 : x₁ ≠ x₄)
    (h23 : x₂ ≠ x₃) (h24 : x₂ ≠ x₄) (h34 : x₃ ≠ x₄)
    (h2 : G.dist x₁ x₂ + G.dist x₃ x₄ ≤ G.dist x₁ x₃ + G.dist x₂ x₄)
    (h3 : G.dist x₁ x₂ + G.dist x₃ x₄ ≤ G.dist x₁ x₄ + G.dist x₂ x₃) :
    FourPointAt ρ (2 * δ₀ + 8 * max C κ + 2 * (ε₀ + κ)) x₁ x₂ x₃ x₄ := by
  have hT := H.isTree
  have hs := H.symm
  obtain ⟨u, u', hB⟩ := exists_bridge hT h2 h3
  by_cases hA : ∃ m, G.OnPath u u' m ∧ CutAll G L x₁ x₂ x₃ x₄ m
  · obtain ⟨m, -, hm⟩ := hA
    exact H.caseA h12 h13 h14 h23 h24 h34 hm
  push Not at hA
  by_cases huu : u = u'
  · subst huu
    obtain ⟨o13, o14, o23, o24⟩ := hB.onPath_cross hT (onPath_left u u)
    exact H.caseB h12 h13 h14 h23 h24 h34 hB.d12.symm hB.d34.symm o13 o14 o23 o24
  have hcu := hA u (onPath_left u u')
  obtain ⟨o13, o14, o23, o24⟩ := hB.onPath_cross hT (onPath_left u u')
  by_cases c13 : G.IsCut L x₁ x₃ u
  · by_cases c14 : G.IsCut L x₁ x₄ u
    · by_cases c23 : G.IsCut L x₂ x₃ u
      · by_cases c24 : G.IsCut L x₂ x₄ u
        · exact absurd ⟨c13, c14, c23, c24⟩ hcu
        · exact FourPointAt.swap12 hs (FourPointAt.swap34 hs (H.caseC₁ (Ne.symm h12) h24 h23
            h14 h13 (Ne.symm h34) hB.swap12.swap34 huu
            (fun m hm hc => hA m hm (cutAll_swap12.1 (cutAll_swap34.1 hc)))
            (isDeep_of_not_isCut o24 c24)))
      · exact FourPointAt.swap12 hs (H.caseC₁ (Ne.symm h12) h23 h24 h13 h14 h34 hB.swap12 huu
          (fun m hm hc => hA m hm (cutAll_swap12.1 hc)) (isDeep_of_not_isCut o23 c23))
    · exact FourPointAt.swap34 hs (H.caseC₁ h12 h14 h13 h24 h23 (Ne.symm h34) hB.swap34 huu
        (fun m hm hc => hA m hm (cutAll_swap34.1 hc)) (isDeep_of_not_isCut o14 c14))
  · exact H.caseC₁ h12 h13 h14 h23 h24 h34 hB huu hA (isDeep_of_not_isCut o13 c13)

/-- **Theorem C.** On a tree with lines, for any four different vertices the two largest of the
three sums `ρ x₁ x₂ + ρ x₃ x₄`, `ρ x₁ x₃ + ρ x₂ x₄`, `ρ x₁ x₄ + ρ x₂ x₃` differ by at most
`2 δ₀ + 8 max(C, κ) + 2 (ε₀ + κ)`. -/
theorem fourPointAt {x₁ x₂ x₃ x₄ : V} (h12 : x₁ ≠ x₂) (h13 : x₁ ≠ x₃) (h14 : x₁ ≠ x₄)
    (h23 : x₂ ≠ x₃) (h24 : x₂ ≠ x₄) (h34 : x₃ ≠ x₄) :
    FourPointAt ρ (2 * δ₀ + 8 * max C κ + 2 * (ε₀ + κ)) x₁ x₂ x₃ x₄ := by
  have hs := H.symm
  have c1 := G.dist_comm (u := x₃) (v := x₂)
  have c2 := G.dist_comm (u := x₄) (v := x₂)
  have c3 := G.dist_comm (u := x₄) (v := x₃)
  by_cases hA : G.dist x₁ x₂ + G.dist x₃ x₄ ≤ G.dist x₁ x₃ + G.dist x₂ x₄ ∧
      G.dist x₁ x₂ + G.dist x₃ x₄ ≤ G.dist x₁ x₄ + G.dist x₂ x₃
  · exact H.fourPointAt_of_le h12 h13 h14 h23 h24 h34 hA.1 hA.2
  by_cases hB : G.dist x₁ x₃ + G.dist x₂ x₄ ≤ G.dist x₁ x₄ + G.dist x₂ x₃
  · exact FourPointAt.swap23 hs (H.fourPointAt_of_le h13 h12 h14 (Ne.symm h23) h34 h24
      (by omega) (by omega))
  · exact FourPointAt.swap24 hs (H.fourPointAt_of_le h14 h13 h12 (Ne.symm h34) (Ne.symm h24)
      (Ne.symm h23) (by omega) (by omega))

/-- Theorem C in the form of `Gromov.FourPoint`, for four different vertices. -/
theorem add_le_max {x₁ x₂ x₃ x₄ : V} (h12 : x₁ ≠ x₂) (h13 : x₁ ≠ x₃) (h14 : x₁ ≠ x₄)
    (h23 : x₂ ≠ x₃) (h24 : x₂ ≠ x₄) (h34 : x₃ ≠ x₄) :
    ρ x₁ x₂ + ρ x₃ x₄ ≤ max (ρ x₁ x₃ + ρ x₂ x₄) (ρ x₁ x₄ + ρ x₂ x₃) +
      (2 * δ₀ + 8 * max C κ + 2 * (ε₀ + κ)) :=
  (H.fourPointAt h12 h13 h14 h23 h24 h34).le

end TreeLinesHypotheses

end SimpleGraph
