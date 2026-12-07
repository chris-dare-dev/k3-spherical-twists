/-
Copyright (c) 2026 Chris Dare. All rights reserved.
Released under the MIT license.
-/
import K3Twists.Algebra.BigOperators.RealCornersGrid
import K3Twists.CategoryTheory.Triangulated.StabilityCondition.Mass.RankZero

/-!
# The mass at every power of a spherical twist

Let `A` be a spherical object of mass `a = m_σ(A) > 0`, `F` an object with no nonzero summand in
the thick subcategory of `A`, `h = dim Hom^•(A, F)`, and `X_j = T_A^j F`. The twist triangles at
`X_j` are

  `B_j →f_j X_j → X_{j+1}` and `X_{j-1} → X_j →g_j B'_j`,

with `B_j = Hom^•(A, X_j) ⊗ A` and `B'_j = Hom^•(X_j, A)^∨ ⊗ A` sums of `h` shifts of `A`, so of
mass `h a` (Seidel–Thomas, *Braid group actions on derived categories of coherent sheaves*,
arXiv:math/0001043, Proposition 2.10). Their ranks are `r(f_j) = a (h - s_j)/2` and
`r(g_j) = a (h + s_{j-1})/2`, with `s_j = (m(X_{j+1}) - m(X_j))/a`
(`PreStabilityCondition.WithClassMap.rank_twist_triangle`). Suppose that

* the ranks are bounded by integers: `r(f_j) ≤ a d⁺_j` and `r(g_j) ≤ a d⁻_j` with
  `d⁺_j + d⁻_j ≤ h` (the *rank count*), and
* `|m(X_{i+j}) - |j| h a| ≤ m(X_i)` for all `i, j` (the twist estimate,
  `TwistConeHypotheses.abs_mass_twist_sub_le_of_string`).

Then (`PreStabilityCondition.WithClassMap.exists_mass_twist_eq_add_sum_abs`):

* `m(X_{j+1}) = m(X_j) + h a` and `m(X_{-j-1}) = m(X_{-j}) + h a` for every integer `j > m(F)/a`;
* `m(T_A^k F) = b + a ∑_{i<h} |k - ξ_i|` for all `k ∈ ℤ`, with `b ≥ 0` and `a ∑_i |ξ_i| ≤ m(F)`.

The rank count is what Lemmas on maps of rank zero give for the evaluation maps: choose homogeneous
bases of `Hom^•(A, X_j)` and `Hom^•(X_j, A)` containing bases of the maps of rank zero; the
components of rank zero do not contribute to the rank
(`rank_le_mass_of_rank_inl_comp_eq_zero`), and by the opposite-arrows bound
(`finrank_quotient_rankZero_add_le`) the remaining components number at most `h`. That passage
from bases to the evaluation maps is not formalized here, so the rank count is a hypothesis.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated

universe u v u'

namespace CategoryTheory.Triangulated

variable {C : Type u} [Category.{v} C] [HasZeroObject C] [HasShift C ℤ]
  [Preadditive C] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] [IsTriangulated C]

namespace PreStabilityCondition.WithClassMap

variable {Λ : Type u'} [AddCommGroup Λ] {v : K₀ C →+ Λ} (σ : WithClassMap C v)

omit [IsTriangulated C] in
/-- **The ranks of the twist triangles.** For distinguished triangles `B →f X → X'` and
`X'' → X →g B'` with `m(B) = m(B') = h a`: `2 r(f) = h a - (m(X') - m(X))` and
`2 r(g) = h a + (m(X) - m(X''))`. -/
theorem rank_twist_triangle {B X X' X'' B' : C} {f : B ⟶ X} {p : X ⟶ X'}
    {δ : X' ⟶ B⟦(1 : ℤ)⟧} (hf : Triangle.mk f p δ ∈ distTriang C) {i : X'' ⟶ X} {g : X ⟶ B'}
    {δ' : B' ⟶ X''⟦(1 : ℤ)⟧} (hg : Triangle.mk i g δ' ∈ distTriang C) :
    2 * σ.rank f = σ.mass B - (σ.mass X' - σ.mass X) ∧
      2 * σ.rank g = σ.mass B' + (σ.mass X - σ.mass X'') := by
  have hg' : Triangle.mk g δ' (-i⟦(1 : ℤ)⟧') ∈ distTriang C := rot_of_distTriang _ hg
  rw [σ.rank_mk hf, σ.rank_mk hg', σ.mass_shift]
  constructor <;> ring

/-- **The mass at every power of a twist.** Let `X : ℤ → C` (the powers `T_A^j F`) and
`a = m(A) > 0`, with distinguished triangles `B_j →f_j X_j → X_{j+1}` and
`X_{j-1} → X_j →g_j B'_j` whose terms `B_j`, `B'_j` have mass `h a`. Suppose the rank count
`r(f_j) ≤ a d⁺`, `r(g_j) ≤ a d⁻` with `d⁺ + d⁻ ≤ h`, and the twist estimate
`|m(X_{i+j}) - |j| h a| ≤ m(X_i)`. Then the mass grows by exactly `h a` per twist beyond
`±m(X_0)/a`, and `m(X_k) = b + a ∑_{i<h} |k - ξ_i|` with `b ≥ 0` and `a ∑_i |ξ_i| ≤ m(X_0)`. -/
theorem exists_mass_twist_eq_add_sum_abs {A : C} (ha : 0 < σ.mass A) (h : ℕ) (X B B' : ℤ → C)
    (hB : ∀ j, σ.mass (B j) = h * σ.mass A) (hB' : ∀ j, σ.mass (B' j) = h * σ.mass A)
    (f : ∀ j, B j ⟶ X j)
    (hf : ∀ j, ∃ (p : X j ⟶ X (j + 1)) (δ : X (j + 1) ⟶ (B j)⟦(1 : ℤ)⟧),
      Triangle.mk (f j) p δ ∈ distTriang C)
    (g : ∀ j, X j ⟶ B' j)
    (hg : ∀ j, ∃ (i : X (j - 1) ⟶ X j) (δ : B' j ⟶ (X (j - 1))⟦(1 : ℤ)⟧),
      Triangle.mk i (g j) δ ∈ distTriang C)
    (hcount : ∀ j, ∃ d₁ d₂ : ℕ, d₁ + d₂ ≤ h ∧ σ.rank (f j) ≤ d₁ * σ.mass A ∧
      σ.rank (g j) ≤ d₂ * σ.mass A)
    (hest : ∀ i j : ℤ, |σ.mass (X (i + j)) - |(j : ℝ)| * h * σ.mass A| ≤ σ.mass (X i)) :
    (∀ j : ℕ, σ.mass (X 0) / σ.mass A < j → σ.mass (X (j + 1)) = σ.mass (X j) + h * σ.mass A) ∧
      (∀ j : ℕ, σ.mass (X 0) / σ.mass A < j →
        σ.mass (X (-j - 1)) = σ.mass (X (-j)) + h * σ.mass A) ∧
      ∃ (ξ : ℕ → ℝ) (b : ℝ), 0 ≤ b ∧
        (∀ k : ℤ, σ.mass (X k) = b + σ.mass A * ∑ i ∈ Finset.range h, |(k : ℝ) - ξ i|) ∧
        σ.mass A * ∑ i ∈ Finset.range h, |ξ i| ≤ σ.mass (X 0) := by
  set a := σ.mass A
  have hranks : ∀ j, 2 * σ.rank (f j) = h * a - (σ.mass (X (j + 1)) - σ.mass (X j)) ∧
      2 * σ.rank (g j) = h * a + (σ.mass (X j) - σ.mass (X (j - 1))) := by
    intro j
    obtain ⟨p, δ, h₁⟩ := hf j
    obtain ⟨i, δ', h₂⟩ := hg j
    have := σ.rank_twist_triangle h₁ h₂
    rwa [hB j, hB' j] at this
  refine RealCorners.exists_eq_add_sum_abs_of_grid (fun k => σ.mass (X k)) ha h ?_ ?_ hest
  · intro j
    obtain ⟨d₁, d₂, hd, h₁, h₂⟩ := hcount j
    obtain ⟨e₁, -⟩ := hranks j
    obtain ⟨-, e₂⟩ := hranks j
    refine ⟨h - d₁, ?_, ?_⟩
    · have : (d₂ : ℝ) ≤ h - d₁ := by
        have : d₂ ≤ h - d₁ := by omega
        exact_mod_cast (Nat.cast_le.2 this).trans_eq (Nat.cast_sub (by omega))
      push_cast
      nlinarith
    · push_cast
      nlinarith
  · intro j
    obtain ⟨e₁, -⟩ := hranks j
    obtain ⟨-, e₂⟩ := hranks (j + 1)
    simp only [add_sub_cancel_right] at e₂
    have r₁ := σ.rank_nonneg (f j)
    have r₂ := σ.rank_nonneg (g (j + 1))
    rw [abs_le]
    constructor <;> linarith

end PreStabilityCondition.WithClassMap

end CategoryTheory.Triangulated
