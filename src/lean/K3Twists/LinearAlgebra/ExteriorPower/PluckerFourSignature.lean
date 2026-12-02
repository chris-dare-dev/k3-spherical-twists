/-
Copyright (c) 2026 Chris Dare. All rights reserved.
Released under the MIT license.
-/
import K3Twists.LinearAlgebra.ExteriorPower.PluckerFour
import K3Twists.LinearAlgebra.Lattice.Mukai.Support

/-!
# The wedge form on `Λ² ℝ⁴` has signature `(3, 3)`

The wedge form `c · c' = c₁₂ c'₃₄ - c₁₃ c'₂₄ + c₁₄ c'₂₃ + c₂₃ c'₁₄ - c₂₄ c'₁₃ + c₃₄ c'₁₂` of
`LinearAlgebra/ExteriorPower/PluckerFour.lean`, as a bilinear form (`Plucker.pairingBilin`), is the
sum of three hyperbolic planes `⟨e₁₂, e₃₄⟩`, `⟨e₁₃, e₂₄⟩`, `⟨e₁₄, e₂₃⟩`. Over `ℝ`:

* `sigPos_pairingBilin`: `sigPos = 3`, on the span of `e₁₂ + e₃₄`, `e₁₃ - e₂₄`, `e₁₄ + e₂₃`;
* `sigNeg_pairingBilin`: `sigNeg = 3`, on the span of `e₁₂ - e₃₄`, `e₁₃ + e₂₄`, `e₁₄ - e₂₃`.

For the flat four-torus this is the signature `(3, 3)` of the cup product on `H²(T, ℝ)`.
-/

open QuadraticForm

namespace Plucker

variable {R : Type*} [CommRing R]

/-- The wedge form as a bilinear form on `R⁶`. -/
def pairingBilin : LinearMap.BilinForm R (Fin 6 → R) :=
  LinearMap.mk₂ R pairing
    (fun _ _ _ => by simp only [pairing, Pi.add_apply]; ring)
    (fun _ _ _ => by simp only [pairing, Pi.smul_apply, smul_eq_mul]; ring)
    (fun _ _ _ => by simp only [pairing, Pi.add_apply]; ring)
    (fun _ _ _ => by simp only [pairing, Pi.smul_apply, smul_eq_mul]; ring)

@[simp]
theorem pairingBilin_apply (c c' : Fin 6 → R) : pairingBilin c c' = pairing c c' :=
  rfl

/-- A nonzero vector of `ℝ³` has a nonzero coordinate. -/
private lemma exists_ne_zero_of_ne_zero {g : Fin 3 → ℝ} (hg : g ≠ 0) :
    g 0 ≠ 0 ∨ g 1 ≠ 0 ∨ g 2 ≠ 0 := by
  by_contra h
  push Not at h
  exact hg (funext fun i => by fin_cases i <;> simp [h.1, h.2.1, h.2.2])

/-- `e₁₂ + e₃₄`, `e₁₃ - e₂₄`, `e₁₄ + e₂₃` span a positive definite subspace. -/
theorem three_le_sigPos_pairingBilin : 3 ≤ sigPos (pairingBilin (R := ℝ)).toQuadraticMap := by
  refine Mukai.le_sigPos_of_forall_pos _
    ![![1, 0, 0, 0, 0, 1], ![0, 1, 0, 0, -1, 0], ![0, 0, 1, 1, 0, 0]] fun g hg => ?_
  simp only [pairingBilin_apply, pairing, Fin.sum_univ_three, Pi.add_apply, Pi.smul_apply,
    smul_eq_mul]
  simp
  rcases exists_ne_zero_of_ne_zero hg with h | h | h <;>
    nlinarith [sq_pos_of_ne_zero h, sq_nonneg (g 0), sq_nonneg (g 1), sq_nonneg (g 2)]

/-- `e₁₂ - e₃₄`, `e₁₃ + e₂₄`, `e₁₄ - e₂₃` span a negative definite subspace. -/
theorem three_le_sigNeg_pairingBilin : 3 ≤ sigNeg (pairingBilin (R := ℝ)).toQuadraticMap := by
  rw [← sigPos_neg, ← LinearMap.BilinMap.toQuadraticMap_neg]
  refine Mukai.le_sigPos_of_forall_pos _
    ![![1, 0, 0, 0, 0, -1], ![0, 1, 0, 0, 1, 0], ![0, 0, 1, -1, 0, 0]] fun g hg => ?_
  simp only [LinearMap.neg_apply, pairingBilin_apply, pairing, Fin.sum_univ_three, Pi.add_apply,
    Pi.smul_apply, smul_eq_mul]
  simp
  rcases exists_ne_zero_of_ne_zero hg with h | h | h <;>
    nlinarith [sq_pos_of_ne_zero h, sq_nonneg (g 0), sq_nonneg (g 1), sq_nonneg (g 2)]

/-- **The wedge form has positive index three.** -/
theorem sigPos_pairingBilin : sigPos (pairingBilin (R := ℝ)).toQuadraticMap = 3 := by
  have h := sigPos_add_sigNeg_add_radical (Q := (pairingBilin (R := ℝ)).toQuadraticMap)
  rw [Module.finrank_fin_fun] at h
  have := three_le_sigPos_pairingBilin
  have := three_le_sigNeg_pairingBilin
  omega

/-- **The wedge form has negative index three.** -/
theorem sigNeg_pairingBilin : sigNeg (pairingBilin (R := ℝ)).toQuadraticMap = 3 := by
  have h := sigPos_add_sigNeg_add_radical (Q := (pairingBilin (R := ℝ)).toQuadraticMap)
  rw [Module.finrank_fin_fun] at h
  have := three_le_sigPos_pairingBilin
  have := three_le_sigNeg_pairingBilin
  omega

end Plucker
