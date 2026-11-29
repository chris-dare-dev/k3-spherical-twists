/-
Copyright (c) 2026 Chris Dare. All rights reserved.
Released under the MIT license.
-/
import K3Twists.GroupTheory.GroupAction.CountCocycle
import K3Twists.LinearAlgebra.Matrix.SingularReduction
import K3Twists.LinearAlgebra.Matrix.UnitSpectrum

/-!
# The unit test for count cocycles

A count cocycle (`CountCocycleHypotheses`) whose signed letters are integer matrices of
determinant `±1` has, on every tight seed under sign coherence, a rate `x` whose inverse is an
algebraic integer: the rate is `ρ(E_W)` (`CountCocycleHypotheses.tendsto_tight`), the modulus of an
eigenvalue of the integer matrix `E_W` of determinant `±1`, and such moduli are algebraic units
(`Matrix.norm_ne_of_not_isIntegral_inv`). The same holds for any sequence comparable with the
counts along the word, for instance the masses of a generator.

So no count cocycle of this kind, of any rank, realizes a word whose multiplier `λ` has `λ⁻¹` not
an algebraic integer.

## Main results

* `CountCocycleHypotheses.isIntegral_inv_of_tendsto_tight`: the tight rate of a unimodular integer
  cocycle has an integral inverse;
* `CountCocycleHypotheses.isIntegral_inv_of_comparison`: the same for the rate of a sequence
  comparable with the tight counts.
-/

open Filter Topology Matrix
open scoped Matrix.Norms.Operator

namespace CountCocycleHypotheses

variable {M Obj ι α : Type*} [Monoid M] [MulAction M Obj] [Fintype ι] [DecidableEq ι]
variable (C : CountCocycleHypotheses M Obj ι α)

/-- The signed matrix of a word of integer letters is the integer product, read in `ℝ`. -/
lemma signedWord_eq_map (A : α → Matrix ι ι ℤ) (hA : ∀ a, C.E a = (A a).map (Int.cast : ℤ → ℝ))
    (w : List α) : C.signedWord w = ((w.map A).prod).map (Int.cast : ℤ → ℝ) := by
  have h := map_list_prod (Int.castRingHom ℝ).mapMatrix (w.map A)
  rw [List.map_map] at h
  change C.signedWord w = (Int.castRingHom ℝ).mapMatrix (w.map A).prod
  rw [h, signedWord]
  congr 1
  exact List.map_congr_left fun a _ => hA a

/-- **The unit test for count cocycles.** If the signed letters are integer matrices of
determinant `±1`, the signs are sign-coherent and the seed is tight with counts bounded below,
the rate `x = lim ‖c(Wⁿ Y)‖^{1/n}` of every word has `x⁻¹` an algebraic integer. -/
theorem isIntegral_inv_of_tendsto_tight (A : α → Matrix ι ι ℤ)
    (hA : ∀ a, C.E a = (A a).map (Int.cast : ℤ → ℝ)) (hdet : ∀ a, IsUnit (A a).det)
    {d : ι → ℝ} (hd : C.SignCoherent d) {Y : Obj} (hY : C.IsTight d Y) {m : ℝ} (hm : 0 < m)
    (hc : ∀ i, m ≤ C.count Y i) (w : List α) {x : ℝ}
    (hx : Tendsto (fun n : ℕ => ‖C.count (C.word w ^ n • Y)‖ ^ (n : ℝ)⁻¹) atTop (𝓝 x)) :
    IsIntegral ℤ ((x : ℂ))⁻¹ := by
  obtain ⟨h1, h2, -⟩ := C.tendsto_tight hd hY hm hc w
  have hx' : x = gelfandRadius (C.signedWord w) := by
    rw [h2]; exact tendsto_nhds_unique hx h1
  have hx0 : 0 ≤ x := ge_of_tendsto' hx fun n => Real.rpow_nonneg (norm_nonneg _) _
  rcases hx0.eq_or_lt with h0 | hpos
  · rw [← h0]; simpa using isIntegral_zero
  set MZ := (w.map A).prod with hMZ
  have hMZu : IsUnit MZ.det := by
    rw [← isUnit_iff_isUnit_det]
    refine List.prod_isUnit fun B hB => ?_
    obtain ⟨a, -, rfl⟩ := List.mem_map.1 hB
    exact (isUnit_iff_isUnit_det _).2 (hdet a)
  have hmap : (C.signedWord w).map Complex.ofReal = MZ.map (Int.cast : ℤ → ℂ) := by
    rw [C.signedWord_eq_map A hA w, Matrix.map_map]
    congr 1
  have hrad : spectralRadius ℂ (MZ.map (Int.cast : ℤ → ℂ)) = ENNReal.ofReal x := by
    rw [← hmap, spectralRadius_map_ofReal, ← hx']
  obtain ⟨z, hz, hzx⟩ := Matrix.exists_mem_spectrum_norm_eq _ hpos hrad
  by_contra hnot
  exact Matrix.norm_ne_of_not_isIntegral_inv hMZu hnot hz hzx

/-- **No unimodular cocycle realizes a non-unit.** Under the hypotheses of
`isIntegral_inv_of_tendsto_tight`, a sequence `μ` comparable with the tight counts along `W`,
`c μ_n ≤ ‖c(Wⁿ Y)‖ ≤ C μ_n` with `c, C > 0` (for instance the masses `m(Wⁿ G)` of a generator), has
a rate `λ = lim μ_n^{1/n}` with `λ⁻¹` an algebraic integer. So if `λ⁻¹` is not an algebraic integer,
no such cocycle, of any rank, realizes `W`. -/
theorem isIntegral_inv_of_comparison (A : α → Matrix ι ι ℤ)
    (hA : ∀ a, C.E a = (A a).map (Int.cast : ℤ → ℝ)) (hdet : ∀ a, IsUnit (A a).det)
    {d : ι → ℝ} (hd : C.SignCoherent d) {Y : Obj} (hY : C.IsTight d Y) {m : ℝ} (hm : 0 < m)
    (hc : ∀ i, m ≤ C.count Y i) (w : List α) {μ : ℕ → ℝ} (hμ : ∀ n, 0 ≤ μ n) {c₁ c₂ : ℝ}
    (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (hlow : ∀ n, c₁ * μ n ≤ ‖C.count (C.word w ^ n • Y)‖)
    (hup : ∀ n, ‖C.count (C.word w ^ n • Y)‖ ≤ c₂ * μ n) {lam : ℝ}
    (hlam : Tendsto (fun n : ℕ => μ n ^ (n : ℝ)⁻¹) atTop (𝓝 lam)) :
    IsIntegral ℤ ((lam : ℂ))⁻¹ :=
  C.isIntegral_inv_of_tendsto_tight A hA hdet hd hY hm hc w
    (Real.tendsto_rpow_inv_of_bounds hc₁ hc₂ hμ (Eventually.of_forall hlow)
      (Eventually.of_forall hup) hlam)

end CountCocycleHypotheses
