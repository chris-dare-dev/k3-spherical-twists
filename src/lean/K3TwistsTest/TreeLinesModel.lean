/-
Copyright (c) 2026 Chris Dare. All rights reserved.
Released under the MIT license.
-/
import K3Twists.Combinatorics.SimpleGraph.FreeGroupCayley
import K3Twists.Combinatorics.SimpleGraph.TreeLines
import K3Twists.GroupTheory.PresentedGroup.CyclicFreeProductKernel
import K3Twists.LinearAlgebra.Matrix.SpecialLinearGroup.DeckImage

/-!
# Models of Theorem C on a tree with lines

* The graph distance of a tree, with no lines, satisfies the hypotheses of Theorem C with all
  constants zero; Theorem C then says that a tree metric satisfies the four-point inequality with
  constant zero.
* On the Cayley tree of the free group on four letters, the axes of the letters and of
  `t₀ t₁ t₂ t₃` with the graph distance satisfy the hypotheses with `κ = C = δ₀ = 0` and `ε₀ = 1`:
  a consistency model of `SimpleGraph.TreeLinesHypotheses` with the lines of the quartic surface.
* The free basis of the kernel for `k = 4`, and the image of the deck matrices.
-/

open SimpleGraph Gromov

namespace TreeLinesModel

variable {V : Type*} {G : SimpleGraph V}

/-- The graph distance of a tree with a set of lines satisfies (H0), (H1) and (H3) with
`κ = C = 0`, `ε₀ = 1`, given (H2) with `δ₀ = 0`. -/
theorem distHypotheses (hT : G.IsTree) (L : Set G.Subgraph) (hL : ∀ ℓ ∈ L, ℓ.IsLine)
    (hinter : ∀ ℓ ∈ L, ∀ ℓ' ∈ L, ℓ ≠ ℓ' → (ℓ.edgeSet ∩ ℓ'.edgeSet).Subsingleton)
    (h2 : ∀ x₁ x₂ x₃ x₄ : V, x₁ ≠ x₂ → x₁ ≠ x₃ → x₁ ≠ x₄ → x₂ ≠ x₃ → x₂ ≠ x₄ → x₃ ≠ x₄ →
      FourPointAt (fun x y => (G.dist x y : ℝ)) 0 x₁ x₂ x₃ x₄) (ε₀ : ℝ) (hε₀ : 1 ≤ ε₀) :
    TreeLinesHypotheses G L (fun x y => (G.dist x y : ℝ)) 0 0 0 ε₀ where
  isTree := hT
  isLine := hL
  inter_subsingleton := hinter
  symm x y := by rw [G.dist_comm]
  κ_nonneg := le_rfl
  C_nonneg := le_rfl
  δ₀_nonneg := le_rfl
  neg_κ_le_ε₀ := by linarith
  triangle x y z _ _ _ := by
    have := hT.dist_triangle x y z
    have : ((G.dist x z : ℕ) : ℝ) ≤ (G.dist x y : ℝ) + (G.dist y z : ℝ) := by exact_mod_cast this
    linarith
  shallow x y z h := by
    have h' : G.dist x y + G.dist y z = G.dist x z := h.2.2.1
    have : ((G.dist x y : ℕ) : ℝ) + (G.dist y z : ℝ) = (G.dist x z : ℝ) := by exact_mod_cast h'
    linarith
  fourPoint_line ℓ _ p₁ p₂ p₃ p₄ _ _ _ _ h12 h13 h14 h23 h24 h34 := by
    simpa using h2 p₁ p₂ p₃ p₄ h12 h13 h14 h23 h24 h34
  edge_le ℓ _ x y h := by
    rw [dist_eq_one_iff_adj.2 (ℓ.adj_sub h)]; exact_mod_cast hε₀

/-- With no lines, the graph distance of a tree satisfies the hypotheses with all constants
zero. -/
theorem distHypotheses_empty (hT : G.IsTree) :
    TreeLinesHypotheses G ∅ (fun x y => (G.dist x y : ℝ)) 0 0 0 0 where
  isTree := hT
  isLine := by simp
  inter_subsingleton := by simp
  symm x y := by rw [G.dist_comm]
  κ_nonneg := le_rfl
  C_nonneg := le_rfl
  δ₀_nonneg := le_rfl
  neg_κ_le_ε₀ := by norm_num
  triangle x y z _ _ _ := by
    have := hT.dist_triangle x y z
    have : ((G.dist x z : ℕ) : ℝ) ≤ (G.dist x y : ℝ) + (G.dist y z : ℝ) := by exact_mod_cast this
    linarith
  shallow x y z h := by
    have h' : G.dist x y + G.dist y z = G.dist x z := h.2.2.1
    have : ((G.dist x y : ℕ) : ℝ) + (G.dist y z : ℝ) = (G.dist x z : ℝ) := by exact_mod_cast h'
    linarith
  fourPoint_line := by simp
  edge_le := by simp

/-- Theorem C with no lines: a tree metric satisfies the four-point inequality with constant
zero. -/
theorem fourPointAt_dist (hT : G.IsTree) {x₁ x₂ x₃ x₄ : V} (h12 : x₁ ≠ x₂) (h13 : x₁ ≠ x₃)
    (h14 : x₁ ≠ x₄) (h23 : x₂ ≠ x₃) (h24 : x₂ ≠ x₄) (h34 : x₃ ≠ x₄) :
    FourPointAt (fun x y => (G.dist x y : ℝ)) 0 x₁ x₂ x₃ x₄ := by
  simpa using (distHypotheses_empty hT).fourPointAt h12 h13 h14 h23 h24 h34

/-- The Cayley tree of the free group on four letters with the axes of the letters and of
`t₀ t₁ t₂ t₃`: a model of the hypotheses of Theorem C. -/
theorem cayleyHypotheses :
    TreeLinesHypotheses (FreeGroup.cayleyGraph (Fin 4)) (FreeGroup.axisLines 4)
      (fun x y => ((FreeGroup.cayleyGraph (Fin 4)).dist x y : ℝ)) 0 0 0 1 :=
  distHypotheses FreeGroup.isTree_cayleyGraph _ (fun _ h => FreeGroup.isLine_of_mem_axisLines h)
    (FreeGroup.axisLines_inter_subsingleton (by norm_num))
    (fun _ _ _ _ h12 h13 h14 h23 h24 h34 =>
      fourPointAt_dist FreeGroup.isTree_cayleyGraph h12 h13 h14 h23 h24 h34) 1 le_rfl

example {x₁ x₂ x₃ x₄ : FreeGroup (Fin 4)} (h12 : x₁ ≠ x₂) (h13 : x₁ ≠ x₃) (h14 : x₁ ≠ x₄)
    (h23 : x₂ ≠ x₃) (h24 : x₂ ≠ x₄) (h34 : x₃ ≠ x₄) :
    FourPointAt (fun x y => ((FreeGroup.cayleyGraph (Fin 4)).dist x y : ℝ)) 2 x₁ x₂ x₃ x₄ := by
  simpa using cayleyHypotheses.fourPointAt h12 h13 h14 h23 h24 h34

/-- Every edge of the Cayley tree lies on one axis of a letter and one axis of `t₀ t₁ t₂ t₃`. -/
example {e : Sym2 (FreeGroup (Fin 4))} (he : e ∈ (FreeGroup.cayleyGraph (Fin 4)).edgeSet) :
    (∃! ℓ, (∃ g i, ℓ = FreeGroup.letterAxis g i) ∧ e ∈ ℓ.edgeSet) ∧
      ∃! ℓ, (∃ g, ℓ = FreeGroup.prodAxis g) ∧ e ∈ ℓ.edgeSet :=
  ⟨FreeGroup.existsUnique_letterAxis he, FreeGroup.existsUnique_prodAxis he⟩

/-- The twists `T₀, …, T₃` of a quartic surface freely generate the kernel of `ℤ/4 * ℤ → ℤ/4`. -/
example : Function.Injective (CyclicFreeProduct.kernelBasis 4) :=
  CyclicFreeProduct.kernelBasis_injective_four

example : CyclicFreeProduct.deckHom.range = DoublePlaneDeck.upperGammaOne 3 :=
  CyclicFreeProduct.range_deckHom

end TreeLinesModel
