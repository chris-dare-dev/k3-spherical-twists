/-
Copyright (c) 2026 Chris Dare. All rights reserved.
Released under the MIT license.
-/
import Mathlib.LinearAlgebra.BilinearForm.Basic
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.LinearAlgebra.FreeModule.StrongRankCondition
import Mathlib.Algebra.Order.Archimedean.Real.Basic

/-!
# Obtuse families on a side of a hyperplane are linearly independent

Let `χ` be a bilinear form on an abelian group `Λ` with `χ(w, w) > 0` for `w ≠ 0`, and let `rⱼ`
be vectors with `χ(rᵢ, rⱼ) ≤ 0` for `i ≠ j` on which a linear form `h` is positive. Then the `rⱼ`
are linearly independent over `ℤ`. If `Σ aⱼ rⱼ = 0`, put `w = Σ_{aⱼ > 0} aⱼ rⱼ
= Σ_{aⱼ ≤ 0} (-aⱼ) rⱼ`; then `χ(w, w)` is a sum of terms `aᵢ (-aⱼ) χ(rᵢ, rⱼ) ≤ 0` with `i ≠ j`,
so `w = 0`, and `h(w) = 0` forces every coefficient to vanish.

This is the classical argument for simple roots. Its use here: the classes of pairwise
nonisomorphic stable objects of one phase in a `2`-Calabi–Yau category with a positive definite
Euler form, where `χ(rᵢ, rⱼ) = -dim Hom¹(Rᵢ, Rⱼ)` and `h = Re(e^{-iπφ} Z)`.

## Main results

* `LinearMap.BilinForm.linearIndependent_of_nonpos`: the family is linearly independent.
* `LinearMap.BilinForm.finite_of_nonpos`: in a finitely generated `Λ` it is finite.
* `LinearMap.BilinForm.sum_nsmul_injective_of_nonpos`: natural combinations of it with the same
  value have the same coefficients.

## Tags

root, obtuse, linear independence, positive definite, Euler form
-/

open Finset

namespace LinearMap.BilinForm

variable {Λ : Type*} [AddCommGroup Λ] {ι : Type*}

/-- **An obtuse family on one side of a hyperplane is linearly independent.** If `χ` is positive
definite, `χ(rᵢ, rⱼ) ≤ 0` for `i ≠ j`, and a linear form `h` is positive on every `rⱼ`, the `rⱼ`
are linearly independent over `ℤ`. -/
theorem linearIndependent_of_nonpos (χ : LinearMap.BilinForm ℤ Λ)
    (hχ : ∀ w, w ≠ 0 → 0 < χ w w) (h : Λ →+ ℝ) {r : ι → Λ}
    (hr : ∀ i j, i ≠ j → χ (r i) (r j) ≤ 0) (hh : ∀ i, 0 < h (r i)) :
    LinearIndependent ℤ r := by
  classical
  rw [linearIndependent_iff']
  intro s g hg
  set P := s.filter fun j => 0 < g j
  set N := s.filter fun j => ¬0 < g j
  set w := ∑ j ∈ P, g j • r j
  have hsplit : ∑ j ∈ P, g j • r j + ∑ j ∈ N, g j • r j = 0 := by
    rw [sum_filter_add_sum_filter_not]; exact hg
  have hwN : w = ∑ j ∈ N, (-g j) • r j := by
    simp only [neg_smul, sum_neg_distrib]
    exact eq_neg_of_add_eq_zero_left hsplit
  -- `χ(w, w) ≤ 0`, hence `w = 0`
  have hw : w = 0 := by
    by_contra hne
    have hpos := hχ w hne
    have hle : χ w w ≤ 0 := by
      conv_lhs => rw [show χ w w = χ (∑ i ∈ P, g i • r i) (∑ j ∈ N, (-g j) • r j) by
        rw [← hwN]]
      rw [map_sum]
      refine sum_nonpos fun j hj => ?_
      rw [map_zsmul, map_sum, LinearMap.sum_apply, smul_eq_mul, mul_sum]
      refine sum_nonpos fun i hi => ?_
      rw [map_zsmul, LinearMap.smul_apply, smul_eq_mul]
      have hi' := (mem_filter.1 hi).2
      have hj' := (mem_filter.1 hj).2
      have hij : i ≠ j := fun e => hj' (e ▸ hi')
      have := hr i j hij
      have : 0 ≤ g i * -g j := mul_nonneg hi'.le (by omega)
      nlinarith
    exact absurd hpos (not_lt.2 hle)
  have hhP : ∑ j ∈ P, (g j : ℝ) * h (r j) = 0 := by
    have := congrArg h hw
    simpa [w, map_sum, map_zsmul, zsmul_eq_mul] using this
  have hhN : ∑ j ∈ N, (-g j : ℝ) * h (r j) = 0 := by
    have := congrArg h (hwN.symm.trans hw)
    simpa [map_sum, map_zsmul, zsmul_eq_mul] using this
  intro i hi
  by_cases hgi : 0 < g i
  · have hiP : i ∈ P := mem_filter.2 ⟨hi, hgi⟩
    have := (sum_eq_zero_iff_of_nonneg fun j hj =>
      mul_nonneg (by exact_mod_cast (mem_filter.1 hj).2.le) (hh j).le).1 hhP i hiP
    rcases mul_eq_zero.1 this with h0 | h0
    · exact_mod_cast h0
    · exact absurd h0 (hh i).ne'
  · have hiN : i ∈ N := mem_filter.2 ⟨hi, hgi⟩
    have hN0 : ∀ j ∈ N, 0 ≤ (-g j : ℝ) * h (r j) := fun j hj => by
      have hj' := not_lt.1 (mem_filter.1 hj).2
      have : (0 : ℝ) ≤ -g j := by exact_mod_cast neg_nonneg.2 hj'
      exact mul_nonneg this (hh j).le
    have := (sum_eq_zero_iff_of_nonneg hN0).1 hhN i hiN
    rcases mul_eq_zero.1 this with h0 | h0
    · have : (g i : ℝ) = 0 := by linarith
      exact_mod_cast this
    · exact absurd h0 (hh i).ne'

/-- **Finitely many.** In a finitely generated abelian group, an obtuse family on one side of a
hyperplane, for a positive definite form, is finite. -/
theorem finite_of_nonpos [Module.Finite ℤ Λ] (χ : LinearMap.BilinForm ℤ Λ)
    (hχ : ∀ w, w ≠ 0 → 0 < χ w w) (h : Λ →+ ℝ) {r : ι → Λ}
    (hr : ∀ i j, i ≠ j → χ (r i) (r j) ≤ 0) (hh : ∀ i, 0 < h (r i)) : Finite ι :=
  (linearIndependent_of_nonpos χ hχ h hr hh).finite

/-- **The coefficients are determined.** Two natural combinations of an obtuse family on one side
of a hyperplane with the same value have the same coefficients. -/
theorem sum_nsmul_injective_of_nonpos [Fintype ι] (χ : LinearMap.BilinForm ℤ Λ)
    (hχ : ∀ w, w ≠ 0 → 0 < χ w w) (h : Λ →+ ℝ) {r : ι → Λ}
    (hr : ∀ i j, i ≠ j → χ (r i) (r j) ≤ 0) (hh : ∀ i, 0 < h (r i)) {m m' : ι → ℕ}
    (hm : ∑ i, m i • r i = ∑ i, m' i • r i) : m = m' := by
  have h0 := Fintype.linearIndependent_iff.1 (linearIndependent_of_nonpos χ hχ h hr hh)
    (fun i => (m i : ℤ) - m' i) (by
      simp only [sub_smul, sum_sub_distrib, natCast_zsmul, hm, sub_self])
  funext i
  have := h0 i
  omega

end LinearMap.BilinForm
