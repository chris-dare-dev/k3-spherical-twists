/-
Copyright (c) 2026 Chris Dare. All rights reserved.
Released under the MIT license.
-/
import K3Twists.CategoryTheory.Triangulated.HomSplitting
import K3Twists.Combinatorics.Quiver.Kronecker.RealRoots
import K3Twists.LinearAlgebra.Lattice.Mukai.PicardRankOne

/-!
# Liu's Example 9.3: the lattice arithmetic and the count

Liu (*The cohomology of spherical vector bundles on K3 surfaces*, arXiv:2210.11030, §9) computes
the cohomology of spherical bundles on a K3 surface `X` with `Pic X = ℤH`, `H² = 2`, by following
a bundle down through walls. Example 9.3 takes the spherical bundle `E` of Mukai vector
`(1340641, 1733695H, 2241986)` and prints `h¹(E) = 809,223` and `h⁰(E) = 4,391,850`. This file
checks the lattice arithmetic of the example and proves, from the example's first two filtrations
and published vanishing statements, that `h¹(E) = 809,229`, hence `h⁰(E) = 4,391,856`.

## The arithmetic (`d = 1`)

* the classes of the example are roots: `v(E)`, `S₀ = (58, 75H, 97)`, `T₁ = (-29, 70H, -169)`,
  `𝒪(H) = (1, H, 2)`, `T₁^S = (-5, 12H, -29)`, `S₀^T = (5, 2H, 1)`, `𝒪[1] = (-1, 0, -1)`;
* the wall pairings `⟨S₀, T₁⟩ = 23115`, `⟨𝒪(H), T₁^S⟩ = 63`, `⟨S₀^T, 𝒪[1]⟩ = 6`;
* the class identities of the three filtrations: `v(E) = 23115 v(S₀) + v(T₁)`,
  `v(S₀) = 63 v(𝒪(H)) + v(T₁^S)`, `v(T₁^S) = 6 v(S₀^T) + 35 v(𝒪[1])`,
  `v(T₁) = 35 v(S₀^T) + 204 v(𝒪[1])`, the coefficients `1, 6, 35, 204` being the chain
  `u_m` of the `6`-Kronecker quiver (`Quiver.Kronecker.u`);
* `χ(𝒪, E) = 3582627`, so `h⁰(E) = 3582627 + h¹(E)` when `h²(E) = 0`;
* Example 9.7: the printed class `(12, 5H, 29)` is not a root, `(5, 12H, 29)` is, and
  `⟨(5, 12H, 29), (-29, 17H, -10)⟩ = 1299`.

## The count

`liu_example_h1`: for distinguished triangles `S₀^{⊕23115} → E → T₁ → ⋯` (the filtration at the
first wall) and `𝒪(H)^{⊕63} → S₀ → T₁^S → ⋯` (the filtration of `S₀` at the next wall), with
`Hom(S₀, 𝒪) = 0`, `Hom(𝒪(H), 𝒪) = 0`, `Hom(𝒪(H), 𝒪[1]) = H¹(𝒪(-H)) = 0`,
`Ext¹(T₁, T₁^S) = 0`, `dim Hom(T₁, 𝒪[1]) = 204` and `dim Hom(T₁^S, 𝒪[1]) = 35`, one has
`dim Hom(E, 𝒪[1]) = 204 + 23115 · 35 = 809229`. The proof is
`Pretriangulated.Triangle.finrank_hom_obj₂_eq_add_mul_of_biproduct`: every map `S₀ → 𝒪[1]`
factors through `S₀ → T₁^S`, and `Ext¹(T₁, T₁^S) = 0`, so the connecting map that the printed
value subtracts is zero. By Serre duality `h¹(E) = dim Hom(E, 𝒪[1])`.

The inputs are published: the two filtrations are Liu's (§9, Example 9.3); `Ext¹(T₁, T₁^S) = 0` is
`Ext¹(T₄, T₃) = 0` for neighbours of the chain at the third wall, stated in the proof of Liu's
Proposition 4.3, with `T₁ = T₄^T` and `T₁^S = T₃^T`; the two dimensions are `a₃ = 204` and
`a₂ = 35` of Liu's Theorem 4.10 at that wall; the vanishing statements are standard (a stable
bundle of positive slope has no map to `𝒪`, and `H¹(𝒪(-H)) = 0` for `H` ample on a K3 surface).

## Tags

K3 surface, spherical bundle, Mukai vector, cohomology, wall crossing
-/

namespace AlgebraicGeometry.K3.PicardRankOne.LiuExample

open MukaiVector

/-! ### The classes of Example 9.3, `d = 1` -/

/-- `v(E) = (1340641, 1733695H, 2241986)`. -/
def vE : MukaiVector ℤ := ⟨1340641, 1733695, 2241986⟩

/-- `S₀ = (58, 75H, 97)`, stable at the first wall. -/
def vS₀ : MukaiVector ℤ := ⟨58, 75, 97⟩

/-- `T₁ = (-29, 70H, -169)`, stable at the first wall. -/
def vT₁ : MukaiVector ℤ := ⟨-29, 70, -169⟩

/-- `𝒪(H) = (1, H, 2)`. -/
def vOH : MukaiVector ℤ := ⟨1, 1, 2⟩

/-- `T₁^S = (-5, 12H, -29)`, stable at the wall of `S₀`. -/
def vT₁S : MukaiVector ℤ := ⟨-5, 12, -29⟩

/-- `S₀^T = (5, 2H, 1)`, stable at the third wall. -/
def vS₀T : MukaiVector ℤ := ⟨5, 2, 1⟩

/-- `𝒪[1] = (-1, 0, -1)`. -/
def vO₁ : MukaiVector ℤ := ⟨-1, 0, -1⟩

theorem vOH_eq : vOH = lineBundle 1 1 := by
  simp [vOH, lineBundle]

theorem vO₁_eq : vO₁ = -lineBundle 1 0 := by
  ext <;> simp [vO₁, lineBundle]

/-- The classes of the example are roots. -/
theorem isRoot_classes :
    IsRoot 1 vE ∧ IsRoot 1 vS₀ ∧ IsRoot 1 vT₁ ∧ IsRoot 1 vOH ∧ IsRoot 1 vT₁S ∧ IsRoot 1 vS₀T ∧
      IsRoot 1 vO₁ := by
  simp only [IsRoot, pairing, vE, vS₀, vT₁, vOH, vT₁S, vS₀T, vO₁]
  norm_num

/-- **The wall pairings** `g(W) = 23115`, `g(W^S) = 63`, `g(W^T) = 6`. -/
theorem pairings :
    pairing 1 vS₀ vT₁ = 23115 ∧ pairing 1 vOH vT₁S = 63 ∧ pairing 1 vS₀T vO₁ = 6 := by
  simp only [pairing, vS₀, vT₁, vOH, vT₁S, vS₀T, vO₁]
  norm_num

/-- **The class identities of the three filtrations.** -/
theorem class_identities :
    vE = (23115 : ℤ) • vS₀ + vT₁ ∧ vS₀ = (63 : ℤ) • vOH + vT₁S ∧
      vT₁S = (6 : ℤ) • vS₀T + (35 : ℤ) • vO₁ ∧ vT₁ = (35 : ℤ) • vS₀T + (204 : ℤ) • vO₁ := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    ext <;> simp [vE, vS₀, vT₁, vOH, vT₁S, vS₀T, vO₁]

/-- **The chain of the `6`-Kronecker quiver**: `u₁, u₂, u₃, u₄ = 1, 6, 35, 204`. -/
theorem chain :
    Quiver.Kronecker.u 6 1 = 1 ∧ Quiver.Kronecker.u 6 2 = 6 ∧ Quiver.Kronecker.u 6 3 = 35 ∧
      Quiver.Kronecker.u 6 4 = 204 := by
  have h3 : Quiver.Kronecker.u 6 3 = 35 := by
    rw [show (3 : ℤ) = 2 + 1 by norm_num, Quiver.Kronecker.u_add_one]
    norm_num
  have h4 : Quiver.Kronecker.u 6 4 = 204 := by
    rw [show (4 : ℤ) = 3 + 1 by norm_num, Quiver.Kronecker.u_add_one, h3]
    norm_num
  exact ⟨Quiver.Kronecker.u_one 6, Quiver.Kronecker.u_two 6, h3, h4⟩

/-- `χ(𝒪, E) = -⟨v(𝒪), v(E)⟩ = r + s = 3582627`. -/
theorem euler_O_E : -pairing 1 (lineBundle 1 0) vE = 3582627 := by
  simp only [pairing, lineBundle, vE]
  norm_num

/-- **The corrected values**: `h¹(E) = 204 + 23115 · 35 = 809229`, and with `h²(E) = 0`,
`h⁰(E) = χ(𝒪, E) + h¹(E) = 4391856`. The printed values are `809223` and `4391850`. -/
theorem corrected_values :
    (204 + 23115 * 35 : ℤ) = 809229 ∧ (3582627 + 809229 : ℤ) = 4391856 := by
  norm_num

/-! ### Example 9.7 -/

/-- The class `(12, 5H, 29)` printed for `S₀` in Example 9.7 is not a root: its square is `-646`. -/
theorem not_isRoot_printed : ¬IsRoot 1 (⟨12, 5, 29⟩ : MukaiVector ℤ) := by
  simp only [IsRoot, pairing]
  norm_num

/-- The class `(5, 12H, 29)` forced by the sequence of Example 9.7 is a root, it pairs to `1299`
with `T₁ = (-29, 17H, -10)`, and `v(E) = v(S₀) + 1299 v(T₁)` is `-(37666, -22095H, 12961)`. -/
theorem example_nine_seven :
    IsRoot 1 (⟨5, 12, 29⟩ : MukaiVector ℤ) ∧ IsRoot 1 (⟨-29, 17, -10⟩ : MukaiVector ℤ) ∧
      pairing 1 ⟨5, 12, 29⟩ ⟨-29, 17, -10⟩ = 1299 ∧
      (⟨5, 12, 29⟩ : MukaiVector ℤ) + (1299 : ℤ) • ⟨-29, 17, -10⟩ = -⟨37666, -22095, 12961⟩ ∧
      (35 + 1299 * 6 : ℤ) = 7829 := by
  refine ⟨?_, ?_, ?_, ?_, by norm_num⟩
  · simp only [IsRoot, pairing]
    norm_num
  · simp only [IsRoot, pairing]
    norm_num
  · simp only [pairing]
    norm_num
  · ext <;> simp

/-! ### The count -/

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated Module
open scoped ZeroObject

variable {k : Type*} [Field k] {C : Type*} [Category C] [HasZeroObject C] [HasShift C ℤ]
  [Preadditive C] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] [Linear k C]
  [SerreFunctor.HomFinite k C]

variable (k) in
/-- **`h¹(E) = 809229` in Liu's Example 9.3.** Let `S₀^{⊕23115} → E → T₁ → ⋯` and
`𝒪(H)^{⊕63} → S₀ → T₁^S → ⋯` be distinguished (the example's filtrations at its first two
walls). Let `Hom(S₀, 𝒪) = 0`, `Hom(𝒪(H), 𝒪) = 0` and `Hom(𝒪(H), 𝒪[1]) = 0`, let
`Ext¹(T₁, T₁^S) = 0` (proof of Liu's Proposition 4.3), and let `dim Hom(T₁, 𝒪[1]) = a₃ = 204` and
`dim Hom(T₁^S, 𝒪[1]) = a₂ = 35` (Liu's Theorem 4.10). Then `dim Hom(E, 𝒪[1]) = 809229`. -/
theorem liu_example_h1 {E S₀ T₁ T₁S O OH : C}
    {u : (⨁ fun _ : Fin 23115 ↦ S₀) ⟶ E} {v : E ⟶ T₁}
    {w : T₁ ⟶ (⨁ fun _ : Fin 23115 ↦ S₀)⟦(1 : ℤ)⟧} (hW : Triangle.mk u v w ∈ distTriang C)
    {u' : (⨁ fun _ : Fin 63 ↦ OH) ⟶ S₀} {v' : S₀ ⟶ T₁S}
    {w' : T₁S ⟶ (⨁ fun _ : Fin 63 ↦ OH)⟦(1 : ℤ)⟧} (hWS : Triangle.mk u' v' w' ∈ distTriang C)
    (hS₀O : ∀ h : S₀ ⟶ O, h = 0) (hOHO : ∀ h : OH ⟶ O, h = 0)
    (hOHO₁ : ∀ h : OH ⟶ O⟦(1 : ℤ)⟧, h = 0) (hext : ∀ h : T₁ ⟶ T₁S⟦(1 : ℤ)⟧, h = 0)
    (hT₁ : finrank k (T₁ ⟶ O⟦(1 : ℤ)⟧) = 204) (hT₁S : finrank k (T₁S ⟶ O⟦(1 : ℤ)⟧) = 35) :
    finrank k (E ⟶ O⟦(1 : ℤ)⟧) = 809229 := by
  -- every map `S₀ → 𝒪[1]` factors through `S₀ → T₁^S`
  have hfac : ∀ f : S₀ ⟶ O⟦(1 : ℤ)⟧, ∃ f' : T₁S ⟶ O⟦(1 : ℤ)⟧, f = v' ≫ f' := fun f ↦
    Triangle.yoneda_exact₂ _ hWS f
      (biproduct.hom_ext' _ _ fun j ↦ by rw [comp_zero]; exact hOHO₁ _)
  -- `dim Hom(S₀, 𝒪[1]) = dim Hom(T₁^S, 𝒪[1]) = 35`
  have hS₀ : finrank k (S₀ ⟶ O⟦(1 : ℤ)⟧) = 35 := by
    rw [Triangle.finrank_hom_obj₂_eq_add_mul_of_biproduct k hWS hOHO (0 : OH ⟶ 0)
      (fun f ↦ ⟨0, by rw [hOHO₁ f, comp_zero]⟩)
      (fun h ↦ ((shiftFunctor C (1 : ℤ)).map_isZero (isZero_zero C)).eq_of_tgt _ _), hT₁S]
    have : Subsingleton (OH ⟶ O⟦(1 : ℤ)⟧) := ⟨fun a b ↦ by rw [hOHO₁ a, hOHO₁ b]⟩
    rw [Module.finrank_zero_of_subsingleton, mul_zero, add_zero]
  rw [Triangle.finrank_hom_obj₂_eq_add_mul_of_biproduct k hW hS₀O v' hfac hext, hT₁, hS₀]

end AlgebraicGeometry.K3.PicardRankOne.LiuExample
