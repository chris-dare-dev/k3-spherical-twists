/-
Copyright (c) 2026 Chris Dare. All rights reserved.
Released under the MIT license.
-/
import K3Twists.AlgebraicGeometry.ProjectivePlane.ExceptionalTower
import K3Twists.CategoryTheory.Triangulated.TwistTower

/-!
# Hom bounds along a tower of exceptional bundles

For an exceptional bundle `V` on the projective plane and a fixed object `S` of `D^b(P²)` (the
push-forward `π_* E` of an object `E` of the local projective plane), put
`a_V = dim Hom^•(S, V) / rk V`. Along a tower of exceptional bundles `(A, V_{j+1}, V_j)` the left
mutation of the collection at its first term gives a short exact sequence

  `0 → K_j → A^{⊕ 3 r_j} → V_{j+1} → 0`

with `K_j` exceptional of rank `r_{j-1}`
(`AlgebraicGeometry.ProjectivePlane.ExceptionalTower.rank_kernel`; Bayer–Macrì,
arXiv:0912.0043, Remark 6.2). This file proves the bound

  `|r_{j+1} a_{V_{j+1}} - 3 R r_j a_A| ≤ r_{j-1} a_{K_j}`

from the long exact sequence of `Hom^•(S, -)` on the triangle of that sequence: the total
dimension of each term is at most the sum of the other two
(`CategoryTheory.Pretriangulated.Triangle.abs_poincareOne_homDim_sub_le`). The additivity
`dim Hom^•(S, A^{⊕ n}) = n dim Hom^•(S, A)` is taken as a hypothesis.

## Main results

* `CategoryTheory.Pretriangulated.Triangle.abs_poincareOne_homDim_sub_le`: in a distinguished
  triangle `K → A' → V → K⟦1⟧`, `|h(V) - h(A')| ≤ h(K)` for the total dimension `h` of
  `Hom^•(S, -)`.
* `AlgebraicGeometry.ProjectivePlane.ExceptionalTower.abs_homBound_sub_le`: the bound along a
  tower.

## Tags

exceptional bundle, projective plane, total Hom dimension, mutation
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits Module

namespace CategoryTheory.Pretriangulated.Triangle

variable (k : Type*) [Field k] {C : Type*} [Category C] [Preadditive C] [HasShift C ℤ]
  [Linear k C] [HasZeroObject C] [∀ n : ℤ, (CategoryTheory.shiftFunctor C n).Additive]
  [Pretriangulated C] {T : Triangle C} (S : C)
  [∀ j : ℤ, FiniteDimensional k (ShiftedHom S T.obj₁ j)]
  [∀ j : ℤ, FiniteDimensional k (ShiftedHom S T.obj₂ j)]
  [∀ j : ℤ, FiniteDimensional k (ShiftedHom S T.obj₃ j)]
  (h₁ : (Function.support fun j : ℤ ↦ finrank k (ShiftedHom S T.obj₁ j)).Finite)
  (h₂ : (Function.support fun j : ℤ ↦ finrank k (ShiftedHom S T.obj₂ j)).Finite)
  (h₃ : (Function.support fun j : ℤ ↦ finrank k (ShiftedHom S T.obj₃ j)).Finite)

/-- **The third term against the second.** In a distinguished triangle `T₁ → T₂ → T₃ → T₁⟦1⟧`,
the total dimensions `h` of `Hom^•(S, -)` satisfy `|h(T₃) - h(T₂)| ≤ h(T₁)`: by the long exact
sequence `h(T₂) + 2ρ = h(T₁) + h(T₃)` with `ρ` the total rank of the connecting maps, and
`ρ ≤ h(T₁)`. -/
theorem abs_poincareOne_homDim_sub_le (hT : T ∈ distTriang C) :
    |((homDim k S T.obj₃ h₃).poincareOne : ℤ) - (homDim k S T.obj₂ h₂).poincareOne| ≤
      (homDim k S T.obj₁ h₁).poincareOne := by
  have e := poincareOne_homDim_add_two_mul k S h₁ h₂ h₃ hT
  have c := connectingTotal_le_obj₁ k S h₁ h₃ hT
  rw [abs_le]
  constructor <;> omega

end CategoryTheory.Pretriangulated.Triangle


open CategoryTheory.Pretriangulated

namespace AlgebraicGeometry.ProjectivePlane.ExceptionalTower

variable (V : ExceptionalTower)

/-- **The Hom bound along a tower.** Let `hV`, `hA` and `hK` be the total dimensions of
`Hom^•(S, -)` at `V_{j+1}`, `A` and the kernel `K_j`, with `|hV - 3 r_j hA| ≤ hK` (the triangle
of `0 → K_j → A^{⊕ 3 r_j} → V_{j+1} → 0`, `abs_poincareOne_homDim_sub_le`). Then the normalized
dimensions `a = h / rk` satisfy `|r_{j+1} a_{V_{j+1}} - 3 R r_j a_A| ≤ r_{j-1} a_{K_j}`. Here
`j = n + 1`, so that `r_{j-1}`, `r_j`, `r_{j+1}` are `V.r n`, `V.r (n + 1)`, `V.r (n + 2)`. -/
theorem abs_homBound_sub_le (n : ℕ) {hV hA hK : ℝ}
    (h : |hV - 3 * V.r (n + 1) * hA| ≤ hK) :
    |V.r (n + 2) * (hV / V.r (n + 2)) - 3 * V.R * V.r (n + 1) * (hA / V.R)| ≤
      V.r n * (hK / V.r n) := by
  have h0 : (V.r n : ℝ) ≠ 0 := by exact_mod_cast (V.r_pos n).ne'
  have h2 : (V.r (n + 2) : ℝ) ≠ 0 := by exact_mod_cast (V.r_pos (n + 2)).ne'
  have hR : (V.R : ℝ) ≠ 0 := by exact_mod_cast (Nat.one_le_iff_ne_zero.mp V.one_le_R)
  rw [mul_div_cancel₀ _ h2, mul_div_cancel₀ _ h0,
    show 3 * (V.R : ℝ) * V.r (n + 1) * (hA / V.R) = 3 * V.r (n + 1) * hA by field_simp]
  exact h

/-- The same bound from a distinguished triangle `K → A' → W → K⟦1⟧` in a `k`-linear
pretriangulated category (for `D^b(P²)`, the triangle of the mutation sequence), with
`dim Hom^•(S, A') = 3 r_j dim Hom^•(S, A)`. -/
theorem abs_homBound_sub_le_of_triangle (k : Type*) [Field k] {C : Type*} [Category C]
    [Preadditive C] [HasShift C ℤ] [Linear k C] [HasZeroObject C]
    [∀ n : ℤ, (CategoryTheory.shiftFunctor C n).Additive] [Pretriangulated C]
    {T : Pretriangulated.Triangle C} (S A : C)
    [∀ j : ℤ, FiniteDimensional k (ShiftedHom S T.obj₁ j)]
    [∀ j : ℤ, FiniteDimensional k (ShiftedHom S T.obj₂ j)]
    [∀ j : ℤ, FiniteDimensional k (ShiftedHom S T.obj₃ j)]
    (h₁ : (Function.support fun j : ℤ ↦ finrank k (ShiftedHom S T.obj₁ j)).Finite)
    (h₂ : (Function.support fun j : ℤ ↦ finrank k (ShiftedHom S T.obj₂ j)).Finite)
    (h₃ : (Function.support fun j : ℤ ↦ finrank k (ShiftedHom S T.obj₃ j)).Finite)
    (hA : (Function.support fun j : ℤ ↦ finrank k (ShiftedHom S A j)).Finite)
    (hT : T ∈ distTriang C) (n : ℕ)
    (hsum : (homDim k S T.obj₂ h₂).poincareOne =
      3 * V.r (n + 1) * (homDim k S A hA).poincareOne) :
    |V.r (n + 2) * ((homDim k S T.obj₃ h₃).poincareOne / V.r (n + 2) : ℝ) -
        3 * V.R * V.r (n + 1) * ((homDim k S A hA).poincareOne / V.R : ℝ)| ≤
      V.r n * ((homDim k S T.obj₁ h₁).poincareOne / V.r n : ℝ) := by
  refine V.abs_homBound_sub_le n ?_
  have := Pretriangulated.Triangle.abs_poincareOne_homDim_sub_le k S h₁ h₂ h₃ hT
  rw [hsum] at this
  exact_mod_cast this

end AlgebraicGeometry.ProjectivePlane.ExceptionalTower
