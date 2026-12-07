/-
Copyright (c) 2026 Chris Dare. All rights reserved.
Released under the MIT license.
-/
import K3Twists.Combinatorics.DT.RootIndicator

/-!
# A positive root of finite type that is not simple is a sum of two positive roots

Let `e` be a symmetric loopless quiver whose root form `rootForm e` (Gram matrix `-2` on the
diagonal, `e` off it) is negative definite: a Dynkin diagram of type ADE. Every positive vector
`v` of norm `-2` that is not a simple root has a vertex `i` such that `v - eᵢ` is again a positive
vector of norm `-2` (`Quiver.exists_sub_stdRoot_of_isFiniteType`). So `v = (v - eᵢ) + eᵢ` is the
sum of two positive roots.

The proof: from `∑ vᵢ ⟨v, eᵢ⟩ = ⟨v, v⟩ = -2` some vertex has `vᵢ > 0` and `⟨v, eᵢ⟩ < 0`. As
`v - eᵢ ≠ 0`, negative definiteness gives `⟨v - eᵢ, v - eᵢ⟩ = -4 - 2⟨v, eᵢ⟩ < 0`, so
`⟨v, eᵢ⟩ = -1` and `v - eᵢ` has norm `-2`. Sign coherence of the root form, and the fact that `v`
is not a multiple of `eᵢ`, make `v - eᵢ` positive.
-/

open CoxeterMatrix

namespace Quiver

variable {σ : Type*} [Fintype σ] [DecidableEq σ] {e : σ → σ → ℕ}

/-- **A non-simple positive root of finite type is a sum of two positive roots.** In finite type,
a positive vector `v` of norm `-2` that is not a simple root has a vertex `i` with `v - eᵢ` a
positive vector of norm `-2`. -/
theorem exists_sub_stdRoot_of_isFiniteType (he : ∀ i j, e i j = e j i) (hfin : IsFiniteType e)
    {v : σ → ℤ} (hv : IsPositiveVector v) (hnorm : rootForm e v v = -2)
    (hns : ∀ i, v ≠ stdRoot i) :
    ∃ i, IsPositiveVector (v - stdRoot i) ∧
      rootForm e (v - stdRoot i) (v - stdRoot i) = -2 := by
  obtain ⟨i, -, hi⟩ : ∃ i ∈ Finset.univ, v i * rootForm e v (stdRoot i) < 0 := by
    by_contra! h
    have hv' : ∑ i, v i • (stdRoot i : σ → ℤ) = v := by
      ext k
      simp [Finset.sum_apply, Pi.single_apply]
    have hsum : rootForm e v v = ∑ i, v i * rootForm e v (stdRoot i) := by
      conv_lhs => arg 2; rw [← hv']
      simp only [map_sum, map_zsmul, smul_eq_mul]
    have := Finset.sum_nonneg h
    rw [← hsum, hnorm] at this
    norm_num at this
  have ht : rootForm e v (stdRoot i) < 0 := by
    by_contra h
    exact absurd hi (not_lt.mpr (mul_nonneg (hv.1 i) (not_lt.mp h)))
  have hexp : rootForm e (v - stdRoot i) (v - stdRoot i) =
      rootForm e v v - 2 * rootForm e v (stdRoot i) + rootForm e (stdRoot i) (stdRoot i) := by
    simp only [map_sub, LinearMap.sub_apply]
    rw [rootForm_symm e he (stdRoot i) v]
    ring
  have hne : v - stdRoot i ≠ 0 := sub_ne_zero.2 (hns i)
  have hlt := hfin _ hne
  rw [hexp, hnorm, rootForm_stdRoot_self] at hlt
  have hnorm' : rootForm e (v - stdRoot i) (v - stdRoot i) = -2 := by
    rw [hexp, hnorm, rootForm_stdRoot_self]
    omega
  refine ⟨i, ?_, hnorm'⟩
  rcases hfin.isSignCoherent he _ hnorm' with h | h
  · exact ⟨h, hne⟩
  · exfalso
    have hv0 : ∀ k, k ≠ i → v k = 0 := fun k hk => by
      have := h k
      simp only [Pi.sub_apply, Pi.single_apply, hk, ↓reduceIte, sub_zero] at this
      exact le_antisymm this (hv.1 k)
    have hvc : v = v i • (stdRoot i : σ → ℤ) := by
      ext k
      by_cases hk : k = i
      · subst hk; simp
      · simp [hk, hv0 k hk]
    have hcc : v i * (v i * -2) = -2 := by
      have := hnorm
      rw [hvc] at this
      simpa only [map_zsmul, LinearMap.smul_apply, rootForm_stdRoot_self, smul_eq_mul] using this
    have hvi : 0 < v i := lt_of_le_of_ne (hv.1 i) fun h0 => by
      rw [← h0] at hcc; norm_num at hcc
    have h1 : v i = 1 := by nlinarith
    exact hns i (by rw [hvc, h1, one_smul])

end Quiver
