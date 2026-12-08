/-
Copyright (c) 2026 Chris Dare. All rights reserved.
Released under the MIT license.
-/
import K3Twists.LinearAlgebra.Lattice.Mukai.NullDirections

/-!
# Comparing periods on the Mukai lattice

An inequality between the moduli of two periods on the roots extends to every real class of
nonnegative square, provided the kernel of the bounding period contains a negative direction.
Root accumulation first gives the inequality on the null cone. On a line parallel to the
negative direction, a positive class lies between two null classes with the same bounding period.
-/

open Filter Topology Set

namespace LinearMap.BilinForm

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- From a positive vector, any ray in a negative direction meets the null cone. -/
private theorem exists_pos_isotropic_add_smul (B : LinearMap.BilinForm ℝ V) {v u : V}
    (hv : 0 < B v v) (hu : B u u < 0) : ∃ t : ℝ, 0 < t ∧ B (v + t • u) (v + t • u) = 0 := by
  let a := -(B u u)
  let b := B v u + B u v
  have ha : 0 < a := neg_pos.mpr hu
  let s := Real.sqrt (b ^ 2 + 4 * a * B v v)
  have hs : s ^ 2 = b ^ 2 + 4 * a * B v v := Real.sq_sqrt (by positivity)
  have hs₀ : 0 ≤ s := Real.sqrt_nonneg _
  have hdisc : 0 < 4 * a * B v v := by positivity
  have hbs : |b| < s := (sq_lt_sq₀ (abs_nonneg b) hs₀).mp (by rw [sq_abs, hs]; linarith)
  have hsb : 0 < s + b := by linarith [neg_abs_le b]
  refine ⟨(s + b) / (2 * a), by positivity, ?_⟩
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
  have huu : B u u = -a := neg_neg _ |>.symm
  rw [huu]
  field_simp
  dsimp [b] at hs ⊢
  nlinarith

/-- A norm inequality on the null cone extends to the nonnegative cone if the kernel of
the bounding map contains a negative vector. The two maps may take values in different spaces. -/
theorem norm_le_on_nonneg_of_norm_le_on_null {F G : Type*}
    [SeminormedAddCommGroup F] [NormedSpace ℝ F] [SeminormedAddCommGroup G] [NormedSpace ℝ G]
    (B : LinearMap.BilinForm ℝ V) (W : V →ₗ[ℝ] F) (Z : V →ₗ[ℝ] G)
    (hker : ∃ u, B u u < 0 ∧ Z u = 0)
    (hnull : ∀ v, B v v = 0 → ‖W v‖ ≤ ‖Z v‖) (v : V) (hv : 0 ≤ B v v) : ‖W v‖ ≤ ‖Z v‖ := by
  rcases hv.eq_or_lt with hv | hv
  · exact hnull v hv.symm
  obtain ⟨u, hu, hZu⟩ := hker
  obtain ⟨s, hs, hplus⟩ := exists_pos_isotropic_add_smul B hv hu
  obtain ⟨t, ht, hminus⟩ := exists_pos_isotropic_add_smul B hv
    (show B (-u) (-u) < 0 by simpa using hu)
  have hp := hnull _ hplus
  have hm := hnull _ hminus
  simp only [map_add, map_smul, map_neg, hZu, neg_zero, smul_zero, add_zero] at hp hm
  have hsum : 0 < t + s := by positivity
  have he : (t + s) • W v = t • (W v + s • W u) + s • (W v + t • -W u) := by module
  have hbound := calc
    ‖(t + s) • W v‖ = ‖t • (W v + s • W u) + s • (W v + t • -W u)‖ := congrArg norm he
    _ ≤ ‖t • (W v + s • W u)‖ + ‖s • (W v + t • -W u)‖ := norm_add_le _ _
    _ ≤ (t + s) * ‖Z v‖ := by
      rw [norm_smul, norm_smul, Real.norm_of_nonneg hs.le, Real.norm_of_nonneg ht.le, add_mul]
      exact add_le_add (mul_le_mul_of_nonneg_left hp ht.le) (mul_le_mul_of_nonneg_left hm hs.le)
  rwa [norm_smul, Real.norm_of_nonneg hsum.le, mul_le_mul_iff_right₀ hsum] at hbound

end LinearMap.BilinForm

namespace Mukai

variable {N E : Type*} [AddCommGroup N] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {b : N →ₗ[ℤ] N →ₗ[ℤ] ℤ} {bE : LinearMap.BilinForm ℝ E} {f : N →+ E}

/-- A bound on root periods bounds the period at every real class of nonnegative square. -/
theorem norm_le_of_norm_le_on_roots (hb : ∀ x y, b x y = b y x)
    (heven : ∀ x, Even (b x x)) (hf : ∀ x y, bE (f x) (f y) = b x y)
    (hspan : Submodule.span ℝ (range f) = ⊤) {u : N} (hu : b u u ≠ 0)
    (W Z : MukaiLattice ℝ E →L[ℝ] ℂ) (hker : ∃ z, selfPairing bE z < 0 ∧ Z z = 0)
    (hroot : ∀ δ, IsSpherical b δ → ‖W (realModel f δ)‖ ≤ ‖Z (realModel f δ)‖)
    (v : MukaiLattice ℝ E) (hv : 0 ≤ selfPairing bE v) : ‖W v‖ ≤ ‖Z v‖ := by
  apply (mukaiForm bE).norm_le_on_nonneg_of_norm_le_on_null W.toLinearMap Z.toLinearMap hker _ v hv
  intro n hn
  obtain ⟨δ, c, hδ, -, -, hlim⟩ := exists_tendsto_smul_root_of_isIsotropic hb heven hf hspan hu hn
  refine le_of_tendsto_of_tendsto ((W.continuous.tendsto n).comp hlim).norm
    ((Z.continuous.tendsto n).comp hlim).norm (Eventually.of_forall fun j => ?_)
  simpa only [Function.comp_apply, map_smul, norm_smul] using
    mul_le_mul_of_nonneg_left (hroot _ (hδ j)) (norm_nonneg (c j))

end Mukai
