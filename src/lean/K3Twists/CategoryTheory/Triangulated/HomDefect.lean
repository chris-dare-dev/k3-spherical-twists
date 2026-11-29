/-
Copyright (c) 2026 Chris Dare. All rights reserved.
Released under the MIT license.
-/
import K3Twists.CategoryTheory.Triangulated.ExtComparison
import K3Twists.LinearAlgebra.Dimension.ExactSequenceDefect
import Mathlib.CategoryTheory.Linear.Basic

/-!
# The defect identity for `Hom(S, -)` on a distinguished triangle

Let `k` be a field, `C` a `k`-linear pretriangulated category, `S` an object of `C` and
`K → E → Q → K⟦1⟧` a distinguished triangle. Applying `Hom(S, -)` to the shifts of the triangle
gives the long exact sequence of shifted morphisms (Mathlib's `ShiftedHom`)

  `⋯ → Hom(S, K⟦j⟧) → Hom(S, E⟦j⟧) → Hom(S, Q⟦j⟧) →δ_j Hom(S, K⟦j + 1⟧) → ⋯`,

whose connecting map `δ_j` is composition with the third morphism of the triangle
(`Pretriangulated.Triangle.homConnecting`). Suppose every `Hom(S, X⟦j⟧)`, `X = K, E, Q`, is
finite-dimensional, and nonzero for only finitely many `j`. Put `P_X(t) = Σ_j dim Hom(S, X⟦j⟧) tʲ`
and `R(t) = Σ_j rk(δ_j) tʲ`. The defect identity for long exact sequences
(`LinearMap.poincare_eq_of_exact`) then reads

  `P_E = P_K + P_Q - (1 + t) R`
  (`Pretriangulated.Triangle.poincare_homDim_eq`),

and `R` is the only finitely supported family with this property
(`Pretriangulated.Triangle.poincare_homDim_eq_iff`). At `t = -1` Euler characteristics are
additive (`Pretriangulated.Triangle.poincareNegOne_homDim_eq_add`); at `t = 1` total Hom
dimension is subadditive, and its defect is exactly `2 R(1)`
(`Pretriangulated.Triangle.poincareOne_homDim_add_two_mul`,
`Pretriangulated.Triangle.poincareOne_homDim_le`).

The connecting maps are compositions with a fixed morphism, so they are `k`-linear for any
`k`-linear structure on `C`; the shift functors need not be `k`-linear.

## Main definitions

* `Pretriangulated.Triangle.homMor₁`, `Pretriangulated.Triangle.homMor₂`,
  `Pretriangulated.Triangle.homConnecting`: the three maps of the long exact sequence.
* `Pretriangulated.homDim`: the finitely supported family `j ↦ dim Hom(S, X⟦j⟧)`.
* `Pretriangulated.Triangle.connectingRank`: the family `j ↦ rk(δ_j)`.

## Main results

* `Pretriangulated.Triangle.range_homMor₁`, `Pretriangulated.Triangle.range_homMor₂`,
  `Pretriangulated.Triangle.range_homConnecting`: exactness at each term.
* `Pretriangulated.Triangle.poincare_homDim_eq`: the defect identity.
* `Pretriangulated.Triangle.poincare_homDim_eq_iff`: uniqueness of `R`.
* `Pretriangulated.Triangle.poincareNegOne_homDim_eq_add`,
  `Pretriangulated.Triangle.poincareOne_homDim_add_two_mul`,
  `Pretriangulated.Triangle.poincareOne_homDim_le`: the corollaries at `t = ∓1`.

## Tags

defect identity, long exact sequence, shifted morphisms, Poincaré polynomial, distinguished
triangle
-/

noncomputable section

open CategoryTheory Limits Module

namespace CategoryTheory.Pretriangulated

variable (k : Type*) [Field k] {C : Type*} [Category C] [Preadditive C] [HasShift C ℤ]
  [Linear k C]

/-- The dimension family `j ↦ dim Hom(S, X⟦j⟧)`, finitely supported by hypothesis. -/
def homDim (S X : C)
    (hX : (Function.support fun j : ℤ ↦ finrank k (ShiftedHom S X j)).Finite) : ℤ →₀ ℕ :=
  Finsupp.ofSupportFinite _ hX

@[simp]
lemma homDim_apply (S X : C)
    (hX : (Function.support fun j : ℤ ↦ finrank k (ShiftedHom S X j)).Finite) (j : ℤ) :
    homDim k S X hX j = finrank k (ShiftedHom S X j) :=
  rfl

namespace Triangle

variable (T : Triangle C) (S : C)

/-- The map `Hom(S, T₁⟦j⟧) → Hom(S, T₂⟦j⟧)`, composition with `T.mor₁⟦j⟧`. -/
def homMor₁ (j : ℤ) : ShiftedHom S T.obj₁ j →ₗ[k] ShiftedHom S T.obj₂ j :=
  Linear.rightComp k S (T.mor₁⟦j⟧')

/-- The map `Hom(S, T₂⟦j⟧) → Hom(S, T₃⟦j⟧)`, composition with `T.mor₂⟦j⟧`. -/
def homMor₂ (j : ℤ) : ShiftedHom S T.obj₂ j →ₗ[k] ShiftedHom S T.obj₃ j :=
  Linear.rightComp k S (T.mor₂⟦j⟧')

/-- The connecting map `δ_j : Hom(S, T₃⟦j⟧) → Hom(S, T₁⟦j + 1⟧)`: composition, as shifted
morphisms, with the third morphism `T.mor₃ : T₃ ⟶ T₁⟦1⟧`. -/
def homConnecting (j : ℤ) : ShiftedHom S T.obj₃ j →ₗ[k] ShiftedHom S T.obj₁ (j + 1) :=
  Linear.rightComp k S
    (T.mor₃⟦j⟧' ≫ (CategoryTheory.shiftFunctorAdd' C 1 j (j + 1) (add_comm 1 j)).inv.app T.obj₁)

@[simp]
lemma homMor₁_apply (j : ℤ) (u : ShiftedHom S T.obj₁ j) : T.homMor₁ k S j u = u ≫ T.mor₁⟦j⟧' :=
  rfl

@[simp]
lemma homMor₂_apply (j : ℤ) (u : ShiftedHom S T.obj₂ j) : T.homMor₂ k S j u = u ≫ T.mor₂⟦j⟧' :=
  rfl

/-- The connecting map is the composition `u ↦ u · T.mor₃` of shifted morphisms. -/
lemma homConnecting_apply (j : ℤ) (u : ShiftedHom S T.obj₃ j) :
    T.homConnecting k S j u =
      u.comp (show ShiftedHom T.obj₃ T.obj₁ (1 : ℤ) from T.mor₃) (add_comm 1 j) :=
  rfl

lemma support_finrank_range_homConnecting_subset
    [∀ j : ℤ, FiniteDimensional k (ShiftedHom S T.obj₃ j)] :
    (Function.support fun j : ℤ ↦ finrank k (LinearMap.range (T.homConnecting k S j))) ⊆
      Function.support fun j : ℤ ↦ finrank k (ShiftedHom S T.obj₃ j) := fun j hj ↦ by
  simp only [Function.mem_support, ne_eq] at hj ⊢
  intro h0
  exact hj (Nat.eq_zero_of_le_zero ((LinearMap.finrank_range_le _).trans h0.le))

/-- The rank family `R = (j ↦ rk δ_j)` of the connecting maps, finitely supported because the
sources are. -/
def connectingRank [∀ j : ℤ, FiniteDimensional k (ShiftedHom S T.obj₃ j)]
    (h₃ : (Function.support fun j : ℤ ↦ finrank k (ShiftedHom S T.obj₃ j)).Finite) :
    ℤ →₀ ℕ :=
  Finsupp.ofSupportFinite _ (h₃.subset (T.support_finrank_range_homConnecting_subset k S))

@[simp]
lemma connectingRank_apply [∀ j : ℤ, FiniteDimensional k (ShiftedHom S T.obj₃ j)]
    (h₃ : (Function.support fun j : ℤ ↦ finrank k (ShiftedHom S T.obj₃ j)).Finite) (j : ℤ) :
    T.connectingRank k S h₃ j = finrank k (LinearMap.range (T.homConnecting k S j)) :=
  rfl

variable {T} [HasZeroObject C] [∀ n : ℤ, (CategoryTheory.shiftFunctor C n).Additive]
  [Pretriangulated C]

/-- Exactness at `Hom(S, T₂⟦j⟧)`. -/
theorem range_homMor₁ (hT : T ∈ distTriang C) (j : ℤ) :
    LinearMap.range (T.homMor₁ k S j) = LinearMap.ker (T.homMor₂ k S j) :=
  ((LinearMap.exact_iff (f := T.homMor₁ k S j) (g := T.homMor₂ k S j)).mp
    (exact_rightComp_shift_mor₁ T hT S j)).symm

/-- Exactness at `Hom(S, T₃⟦j⟧)`. -/
theorem range_homMor₂ (hT : T ∈ distTriang C) (j : ℤ) :
    LinearMap.range (T.homMor₂ k S j) = LinearMap.ker (T.homConnecting k S j) :=
  ((LinearMap.exact_iff (f := T.homMor₂ k S j) (g := T.homConnecting k S j)).mp
    (exact_rightComp_shift_mor₂ T hT S j (j + 1) (add_comm 1 j))).symm

/-- Exactness at `Hom(S, T₁⟦j + 1⟧)`. -/
theorem range_homConnecting (hT : T ∈ distTriang C) (j : ℤ) :
    LinearMap.range (T.homConnecting k S j) = LinearMap.ker (T.homMor₁ k S (j + 1)) :=
  ((LinearMap.exact_iff (f := T.homConnecting k S j) (g := T.homMor₁ k S (j + 1))).mp
    (exact_rightComp_shift_mor₃ T hT S j (j + 1) (add_comm 1 j))).symm

variable [∀ j : ℤ, FiniteDimensional k (ShiftedHom S T.obj₁ j)]
  [∀ j : ℤ, FiniteDimensional k (ShiftedHom S T.obj₂ j)]
  [∀ j : ℤ, FiniteDimensional k (ShiftedHom S T.obj₃ j)]
  (h₁ : (Function.support fun j : ℤ ↦ finrank k (ShiftedHom S T.obj₁ j)).Finite)
  (h₂ : (Function.support fun j : ℤ ↦ finrank k (ShiftedHom S T.obj₂ j)).Finite)
  (h₃ : (Function.support fun j : ℤ ↦ finrank k (ShiftedHom S T.obj₃ j)).Finite)

/-- The per-degree defect: `dim Hom(S, E⟦j⟧) + rk δ_{j-1} + rk δ_j = dim Hom(S, K⟦j⟧) +
dim Hom(S, Q⟦j⟧)`. -/
theorem homDim_add_connectingRank (hT : T ∈ distTriang C) (j : ℤ) :
    homDim k S T.obj₂ h₂ j + T.connectingRank k S h₃ (j - 1) + T.connectingRank k S h₃ j =
      homDim k S T.obj₁ h₁ j + homDim k S T.obj₃ h₃ j := by
  obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by ring⟩
  simp only [homDim_apply, connectingRank_apply, add_sub_cancel_right]
  exact LinearMap.finrank_add_finrank_range_connecting (K := fun j ↦ ShiftedHom S T.obj₁ j)
    (E := fun j ↦ ShiftedHom S T.obj₂ j) (Q := fun j ↦ ShiftedHom S T.obj₃ j)
    (range_homMor₁ k S hT) (range_homMor₂ k S hT) (range_homConnecting k S hT) i

/-- **The defect identity for `Hom(S, -)` on a distinguished triangle.** Under the
finite-support hypothesis, `P_E = P_K + P_Q - (1 + t) R` with `R = Σ_j rk(δ_j) tʲ`. -/
theorem poincare_homDim_eq (hT : T ∈ distTriang C) :
    LaurentPolynomial.poincare (homDim k S T.obj₂ h₂) =
      LaurentPolynomial.poincare (homDim k S T.obj₁ h₁) +
        LaurentPolynomial.poincare (homDim k S T.obj₃ h₃) -
          (1 + LaurentPolynomial.T 1) * LaurentPolynomial.poincare (T.connectingRank k S h₃) :=
  LaurentPolynomial.poincare_eq_sub_mul (homDim_add_connectingRank k S h₁ h₂ h₃ hT)

/-- **The defect `R` is unique**: a finitely supported family `r` satisfies
`P_E = P_K + P_Q - (1 + t) Σ_j r_j tʲ` exactly when it is the rank family of the connecting
maps. -/
theorem poincare_homDim_eq_iff (hT : T ∈ distTriang C) (r : ℤ →₀ ℕ) :
    LaurentPolynomial.poincare (homDim k S T.obj₂ h₂) =
        LaurentPolynomial.poincare (homDim k S T.obj₁ h₁) +
          LaurentPolynomial.poincare (homDim k S T.obj₃ h₃) -
            (1 + LaurentPolynomial.T 1) * LaurentPolynomial.poincare r ↔
      r = T.connectingRank k S h₃ := by
  constructor
  · intro h
    rw [poincare_homDim_eq k S h₁ h₂ h₃ hT, sub_right_inj] at h
    exact (LaurentPolynomial.poincare_injective
      (mul_left_cancel₀ LaurentPolynomial.one_add_T_ne_zero h)).symm
  · rintro rfl
    exact poincare_homDim_eq k S h₁ h₂ h₃ hT

/-- **At `t = -1`: Euler characteristics are additive**,
`χ(S, E) = χ(S, K) + χ(S, Q)` with `χ(S, X) = Σ_j (-1)ʲ dim Hom(S, X⟦j⟧)`. -/
theorem poincareNegOne_homDim_eq_add (hT : T ∈ distTriang C) :
    (homDim k S T.obj₂ h₂).poincareNegOne =
      (homDim k S T.obj₁ h₁).poincareNegOne + (homDim k S T.obj₃ h₃).poincareNegOne :=
  LaurentPolynomial.poincareNegOne_eq_add (homDim_add_connectingRank k S h₁ h₂ h₃ hT)

/-- **At `t = 1`: the defect of total Hom dimension is exactly `2 R(1)`**,
`Σ_j dim Hom(S, E⟦j⟧) + 2 Σ_j rk δ_j = Σ_j dim Hom(S, K⟦j⟧) + Σ_j dim Hom(S, Q⟦j⟧)`. -/
theorem poincareOne_homDim_add_two_mul (hT : T ∈ distTriang C) :
    (homDim k S T.obj₂ h₂).poincareOne + 2 * (T.connectingRank k S h₃).poincareOne =
      (homDim k S T.obj₁ h₁).poincareOne + (homDim k S T.obj₃ h₃).poincareOne :=
  LaurentPolynomial.poincareOne_add_two_mul (homDim_add_connectingRank k S h₁ h₂ h₃ hT)

/-- **At `t = 1`: total Hom dimension is subadditive** on distinguished triangles. -/
theorem poincareOne_homDim_le (hT : T ∈ distTriang C) :
    (homDim k S T.obj₂ h₂).poincareOne ≤
      (homDim k S T.obj₁ h₁).poincareOne + (homDim k S T.obj₃ h₃).poincareOne := by
  have := poincareOne_homDim_add_two_mul k S h₁ h₂ h₃ hT
  omega

end Triangle

end CategoryTheory.Pretriangulated
