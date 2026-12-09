/-
Copyright (c) 2026 Chris Dare. All rights reserved.
Released under the MIT license.
-/
import K3Twists.LinearAlgebra.Lattice.Mukai.NullDirections
import K3Twists.LinearAlgebra.Lattice.Mukai.Systole

/-!
# The systole vanishes at a degenerate charge

The root systole `s(Z) = inf_{d ∈ Δ} |Z(d)|/‖d‖` of a real-linear charge on the real Mukai
lattice is zero when `Z` kills a root (`Mukai.systole_eq_zero_of_apply_eq_zero`) or a nonzero null
vector (`Mukai.systole_eq_zero_of_isotropic`): in the second case the directions of roots
accumulate on the null vector (`Mukai.exists_tendsto_inv_norm_smul_root`), so
`|Z(δ_j)|/‖δ_j‖ → 0`.

A limiting period along a sequence of stability conditions which leaves every compact set while
the masses return kills a root or a nonzero null vector
(`OrdinaryMassMapData.exists_vanishing_class_of_escape`), so the systole vanishes there.
-/

open Filter Topology Set

namespace Mukai

section General

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {Δ : Set V}

/-- A charge which kills a vector of `Δ` has systole zero. -/
theorem systole_eq_zero_of_apply_eq_zero {Z : V →L[ℝ] ℂ} {d : V} (hd : d ∈ Δ) (hZ : Z d = 0) :
    systole Δ Z = 0 :=
  le_antisymm (by simpa [hZ] using systole_le Z hd) (systole_nonneg Z)

end General

variable {N E : Type*} [AddCommGroup N] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  {b : N →ₗ[ℤ] N →ₗ[ℤ] ℤ} {bE : LinearMap.BilinForm ℝ E} {f : N →+ E}

/-- **A charge killing a nonzero null vector has systole zero**, when `Δ` contains the images of
the integral roots. -/
theorem systole_eq_zero_of_isotropic (hb : ∀ x y, b x y = b y x)
    (heven : ∀ x, Even (b x x)) (hf : ∀ x y, bE (f x) (f y) = b x y)
    (hspan : Submodule.span ℝ (Set.range f) = ⊤) {u : N} (hu : b u u ≠ 0)
    {Δ : Set (MukaiLattice ℝ E)} (hΔ : ∀ δ, IsSpherical b δ → realModel f δ ∈ Δ)
    {Z : MukaiLattice ℝ E →L[ℝ] ℂ} {n : MukaiLattice ℝ E} (hn : selfPairing bE n = 0)
    (hn0 : n ≠ 0) (hZ : Z n = 0) : systole Δ Z = 0 := by
  obtain ⟨v, hv, hnorm, hdir⟩ := exists_tendsto_inv_norm_smul_root
    (ContinuousLinearMap.id ℝ (MukaiLattice ℝ E)) hb heven hf hspan hu hn hn0
  simp only [ContinuousLinearMap.id_apply] at hnorm hdir
  have hlim : Tendsto (fun j => ‖Z (realModel f (v j))‖ / ‖realModel f (v j)‖) atTop (𝓝 0) := by
    have := ((Z.continuous.tendsto _).comp hdir).norm
    simp only [map_smul, hZ, smul_zero, norm_zero] at this
    refine this.congr' ?_
    filter_upwards [hnorm.eventually_gt_atTop 0] with j hj
    simp only [Function.comp_apply, map_smul, norm_smul, norm_inv, norm_norm]
    rw [div_eq_inv_mul]
  refine le_antisymm (ge_of_tendsto hlim (Eventually.of_forall fun j => ?_)) (systole_nonneg Z)
  exact systole_le Z (hΔ _ (hv j))

end Mukai
