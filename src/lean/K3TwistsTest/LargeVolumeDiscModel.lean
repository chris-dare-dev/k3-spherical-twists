/-
Copyright (c) 2026 Chris Dare. All rights reserved.
Released under the MIT license.
-/
import K3Twists.AlgebraicGeometry.Surface.K3.PicardRankOne.LargeVolumeDisc

/-!
# The large-volume disc on the classes of Picard rank one

`LargeVolumeDiscHypotheses` and `StabilizedFiltrationHypotheses` have instances on the classes of a
K3 surface of Picard rank one (`AlgebraicGeometry.K3.PicardRankOne.largeVolumeDisc`,
`AlgebraicGeometry.K3.PicardRankOne.stabilizedFiltration`). Here they run at `d = 1`:

* along `b = 0`, `τ = i`, `t → ∞` the parameters are `P = a`, `Q = 2ai`, so `τ_eff = i` and its
  Cayley coordinate is `z = 0`; the normalized masses converge to the disc profile at `0`, the
  polygon lengths at `τ = i`;
* the large-volume limit `m_{σ_t}(U)/t² → Σ |r|` on classes follows from the stabilized filtration.

Built by `lake test`.
-/

namespace AlgebraicGeometry.K3.PicardRankOne.LargeVolumeDiscModel

open Filter Topology Complex

/-- The instance at `d = 1` along `b = 0`, `τ = i`, `t → ∞`. -/
noncomputable abbrev H :=
  largeVolumeDisc 1 one_pos (fun _ : ℝ ↦ 0) id (fun _ ↦ I) (fun _ ↦ by simp) tendsto_id

/-- At `b = 0`, `τ = i` the Cayley coordinate of `τ_eff` is `0` for every `t`. -/
theorem discPoint_eq_zero (t : ℝ) : H.discPoint t = 0 := by
  rw [LargeVolumeDiscHypotheses.discPoint_def]
  change (cuspQ 1 (1 * t ^ 2) 0 I - 2 * I * cuspP 1 (1 * t ^ 2) 0 I) / _ = 0
  simp only [cuspP, cuspQ]
  push_cast
  ring_nf

/-- The normalized masses converge to the disc profile at `z = 0`. -/
example : Tendsto H.normalized atTop (𝓝 (H.discProfile 0)) :=
  (H.tendsto_iff (by simp)).2 (by
    rw [show H.discPoint = fun _ ↦ 0 from funext discPoint_eq_zero]
    exact tendsto_const_nhds)

/-- The limit, from the stabilized filtration along `z = it`. -/
example (U : ClassSum) :
    Tendsto (fun t ↦ (t ^ 2 / (1 / (1 : ℤ) : ℝ))⁻¹ * (sumMass (rayCharge 1 t) U : ℝ)) atTop
      (𝓝 (U.toMultiset.map fun x ↦ |(x.r : ℝ)|).sum) :=
  (stabilizedFiltration 1 one_pos).tendsto_mass U

end AlgebraicGeometry.K3.PicardRankOne.LargeVolumeDiscModel
