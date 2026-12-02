/-
Copyright (c) 2026 Chris Dare. All rights reserved.
Released under the MIT license.
-/
import K3Twists.CategoryTheory.MassProfile.LargeVolumeDisc

/-!
# The cusp law with a growing error

`LargeVolumeDiscHypotheses` asks that the mass of each object of `𝒮` stay within a constant of its
HN sum `Σ_{(ρ, θ) ∈ HN(E)} ‖ρP_n + θQ_n/(2d)‖`. When `β` is moved off the line of the polarization
by a shift that grows with the volume, the constant becomes an error `ε_n(E)` that grows too, but
more slowly than `N_n = ‖P_n‖ + ‖Q_n‖`. This file states the cusp law under that weaker hypothesis:

  `|m_n(E) - Σ_{HN(E)} ‖ρP_n + θQ_n/(2d)‖| ≤ ε_n(E)` eventually, with `ε_n(E)/N_n → 0`

(`LargeVolumeDiscErrorHypotheses.abs_mass_sub_le`). Since `N_n/8 ≤ M_n ≤ N_n/2` for the
normalization `M_n = ‖Q_n + 2iP_n‖/4`, the condition on the error is the same as `ε_n(E)/M_n → 0`
(`LargeVolumeDiscErrorHypotheses.tendsto_error_div_scale`).

The parameters, the disc points `z_n`, the scale `M_n` and the disc profiles `ℓ̃_z` are those of
the HN sums alone. They form an instance of `LargeVolumeDiscHypotheses` with the HN sums as masses
and error zero (`LargeVolumeDiscErrorHypotheses.mainTerm`), and the analytic statements are taken
from there. The conclusions are those of `LargeVolumeDiscHypotheses`:

* `LargeVolumeDiscErrorHypotheses.tendsto_normalized_sub`: `m_n(E)/M_n - ℓ̃_{z_n}(HN(E)) → 0`;
* `LargeVolumeDiscErrorHypotheses.mapClusterPt_iff`: the cluster points of the normalized profiles
  are the disc profiles at the cluster points of `z_n`;
* `LargeVolumeDiscErrorHypotheses.tendsto_iff`, `LargeVolumeDiscErrorHypotheses.exists_tendsto_iff`:
  the normalized profiles converge iff `τ_eff = Q_n/(2P_n)` converges in the closed disc;
* `LargeVolumeDiscErrorHypotheses.tendsto_of_tendsto_cuspTau_zero`: if `τ_eff → 0`, the limit is
  twice the rank functional on `𝒮`.

`LargeVolumeDiscHypotheses.toErrorHypotheses` shows that the constant error is a special case.
`AlgebraicGeometry/Surface/K3/ShiftedCusp.lean` builds instances from a shifted cusp law.

## The field

`abs_mass_sub_le` has no published proof and no human review. With a shift `γ_n` of `β`
orthogonal to the polarization, the error is at most `B_E(1 + |γ_n|)` above a height
`A_E(1 + |γ_n|)⁴`; see `AlgebraicGeometry/Surface/K3/ShiftedCusp.lean`.
-/

open Filter Topology Metric Complex ComplexConjugate
open scoped NNReal

/-- **The large-volume disc interface with a growing error.** As `LargeVolumeDiscHypotheses`, with
the constant `C_E` of `abs_mass_sub_le` replaced by an error `ε_n(E)` with `ε_n(E)/N_n → 0`. -/
structure LargeVolumeDiscErrorHypotheses (Obj α : Type*) (l : Filter α) where
  /-- Half the square of the polarization, `ω² = 2d`. -/
  d : ℝ
  d_pos : 0 < d
  /-- The coefficient `P_n` of the rank. -/
  P : α → ℂ
  /-- The coefficient `Q_n` of the degree. -/
  Q : α → ℂ
  /-- `Im(P̄_n Q_n) ≥ 0`: the parameters lie over the closed upper half-plane. -/
  im_conj_mul_nonneg : ∀ n, 0 ≤ (conj (P n) * Q n).im
  /-- `N_n = ‖P_n‖ + ‖Q_n‖ → ∞`. -/
  tendsto_norm_add_norm : Tendsto (fun n ↦ ‖P n‖ + ‖Q n‖) l atTop
  /-- The mass profiles `m_n`. -/
  mass : α → Profile Obj
  /-- The objects on which the law holds (the spherical objects). -/
  𝒮 : Set Obj
  /-- The HN vectors `(ρ, θ)` (rank and reduced degree) of the cohomology sheaves of an object. -/
  hn : Obj → Multiset (ℝ × ℝ)
  /-- **Masses up to a small error.** For `E ∈ 𝒮` there is an error `ε_n` with `ε_n/N_n → 0` and
  `|m_n(E) - Σ_{HN(E)} ‖ρP_n + θQ_n/(2d)‖| ≤ ε_n` eventually. No published proof and no human
  review. -/
  abs_mass_sub_le : ∀ E ∈ 𝒮, ∃ ε : α → ℝ, Tendsto (fun n ↦ ε n / (‖P n‖ + ‖Q n‖)) l (𝓝 0) ∧
    ∀ᶠ n in l,
      |(mass n E : ℝ) - ((hn E).map fun v ↦ ‖(v.1 : ℂ) * P n + v.2 * Q n / (2 * d)‖).sum| ≤ ε n
  /-- Three test objects. -/
  E : Fin 3 → Obj
  E_mem : ∀ k, E k ∈ 𝒮
  /-- Their HN vectors `(1, x_k)`. -/
  x : Fin 3 → ℝ
  hn_E : ∀ k, hn (E k) = {(1, x k)}
  x_injective : Function.Injective x

namespace LargeVolumeDiscErrorHypotheses

variable {Obj α : Type*} {l : Filter α} (H : LargeVolumeDiscErrorHypotheses Obj α l)

/-- The HN sum `Σ_{HN(E)} ‖ρP_n + θQ_n/(2d)‖`. -/
noncomputable def hnSum (n : α) (E : Obj) : ℝ :=
  ((H.hn E).map fun v ↦ ‖(v.1 : ℂ) * H.P n + v.2 * H.Q n / (2 * H.d)‖).sum

lemma hnSum_nonneg (n : α) (E : Obj) : 0 ≤ H.hnSum n E :=
  Multiset.sum_nonneg fun _ hx ↦ by
    obtain ⟨v, -, rfl⟩ := Multiset.mem_map.1 hx
    exact norm_nonneg _

/-- **The main term.** The HN sums are themselves masses of a `LargeVolumeDiscHypotheses`, with
error zero. Its parameters, disc points, scale and disc profiles are those of `H`. -/
noncomputable def mainTerm : LargeVolumeDiscHypotheses Obj α l where
  d := H.d
  d_pos := H.d_pos
  P := H.P
  Q := H.Q
  im_conj_mul_nonneg := H.im_conj_mul_nonneg
  tendsto_norm_add_norm := H.tendsto_norm_add_norm
  mass n E := (H.hnSum n E).toNNReal
  𝒮 := H.𝒮
  hn := H.hn
  abs_mass_sub_le _ _ := ⟨0, Eventually.of_forall fun n ↦ by
    rw [Real.coe_toNNReal _ (H.hnSum_nonneg n _)]
    simp [hnSum]⟩
  E := H.E
  E_mem := H.E_mem
  x := H.x
  hn_E := H.hn_E
  x_injective := H.x_injective

/-- The Cayley coordinate `z_n = (Q_n - 2iP_n)/(Q_n + 2iP_n)` of `τ_eff = Q_n/(2P_n)`. -/
noncomputable def discPoint (n : α) : ℂ := H.mainTerm.discPoint n

/-- The normalization `M_n = ‖Q_n + 2iP_n‖/4`. -/
noncomputable def scale (n : α) : ℝ := H.mainTerm.scale n

/-- The disc profile `E ↦ ℓ̃_z(HN(E))` on `𝒮`, for `κ = 1/d`. -/
noncomputable def discProfile (z : ℂ) : H.𝒮 → ℝ := H.mainTerm.discProfile z

/-- The normalized masses `E ↦ m_n(E)/M_n` on `𝒮`. -/
noncomputable def normalized (n : α) : H.𝒮 → ℝ := fun E ↦ (H.mass n E : ℝ) / H.scale n

lemma discPoint_def (n : α) :
    H.discPoint n = (H.Q n - 2 * Complex.I * H.P n) / (H.Q n + 2 * Complex.I * H.P n) := rfl

lemma scale_def (n : α) : H.scale n = ‖H.Q n + 2 * Complex.I * H.P n‖ / 4 := rfl

/-- **`M_n ≤ N_n/2`.** -/
theorem scale_le (n : α) : H.scale n ≤ (‖H.P n‖ + ‖H.Q n‖) / 2 := by
  rw [scale_def, div_le_div_iff₀ (by norm_num) (by norm_num)]
  have := norm_add_le (H.Q n) (2 * Complex.I * H.P n)
  rw [norm_mul, norm_mul, norm_I, Complex.norm_ofNat, mul_one] at this
  nlinarith [norm_nonneg (H.P n), norm_nonneg (H.Q n)]

/-- **`M_n ≥ N_n/8`.** -/
theorem norm_add_norm_div_le_scale (n : α) : (‖H.P n‖ + ‖H.Q n‖) / 8 ≤ H.scale n :=
  H.mainTerm.norm_add_norm_div_le_scale n

/-- **`M_n → ∞`.** -/
theorem tendsto_scale : Tendsto H.scale l atTop := H.mainTerm.tendsto_scale

/-- An error that is small against `N_n` is small against `M_n`. -/
theorem tendsto_error_div_scale {ε : α → ℝ}
    (hε : Tendsto (fun n ↦ ε n / (‖H.P n‖ + ‖H.Q n‖)) l (𝓝 0)) :
    Tendsto (fun n ↦ ε n / H.scale n) l (𝓝 0) := by
  have h8 : Tendsto (fun n ↦ 8 * (ε n / (‖H.P n‖ + ‖H.Q n‖))) l (𝓝 0) := by
    simpa using hε.const_mul 8
  refine squeeze_zero_norm' ?_ h8.norm
  filter_upwards [H.tendsto_scale.eventually_gt_atTop 0,
    H.tendsto_norm_add_norm.eventually_gt_atTop 0] with n hM hN
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_div, abs_of_pos hM, abs_mul, abs_div,
    abs_of_pos hN, abs_of_pos (by norm_num : (0 : ℝ) < 8), div_le_iff₀ hM]
  have h := H.norm_add_norm_div_le_scale n
  calc |ε n| = 8 * (|ε n| / (‖H.P n‖ + ‖H.Q n‖)) * ((‖H.P n‖ + ‖H.Q n‖) / 8) := by
        field_simp
    _ ≤ 8 * (|ε n| / (‖H.P n‖ + ‖H.Q n‖)) * H.scale n := by gcongr

theorem norm_discPoint_le_one (n : α) : ‖H.discPoint n‖ ≤ 1 :=
  H.mainTerm.norm_discPoint_le_one n

lemma discPoint_mem (n : α) : H.discPoint n ∈ closedBall (0 : ℂ) 1 :=
  H.mainTerm.discPoint_mem n

/-- **The normalized masses approach the disc profiles**: `m_n(E)/M_n - ℓ̃_{z_n}(HN(E)) → 0` on
every `E ∈ 𝒮`. Uses `abs_mass_sub_le`. -/
theorem tendsto_normalized_sub :
    Tendsto (fun n ↦ H.normalized n - H.discProfile (H.discPoint n)) l (𝓝 0) := by
  rw [tendsto_pi_nhds]
  rintro ⟨E, hE⟩
  obtain ⟨ε, hε, hbound⟩ := H.abs_mass_sub_le E hE
  have hsmall := H.tendsto_error_div_scale hε
  refine squeeze_zero_norm' ?_ hsmall
  filter_upwards [hbound, H.mainTerm.eventually_ne_zero, H.tendsto_scale.eventually_gt_atTop 0] with
    n hn hne hpos
  rw [Real.norm_eq_abs]
  show |(H.mass n E : ℝ) / H.scale n - discLength (1 / H.d) (H.discPoint n) (H.hn E)| ≤ _
  have hsum := H.mainTerm.sum_norm_eq_scale_mul_discLength hne (H.hn E)
  change H.hnSum n E = H.scale n * discLength (1 / H.d) (H.discPoint n) (H.hn E) at hsum
  change |(H.mass n E : ℝ) - H.hnSum n E| ≤ ε n at hn
  rw [hsum] at hn
  calc |(H.mass n E : ℝ) / H.scale n - discLength (1 / H.d) (H.discPoint n) (H.hn E)|
      = |(H.mass n E : ℝ) - H.scale n * discLength (1 / H.d) (H.discPoint n) (H.hn E)| /
          H.scale n := by
        rw [← abs_of_pos hpos, ← abs_div, abs_of_pos hpos]
        congr 1
        field_simp
    _ ≤ ε n / H.scale n := div_le_div_of_nonneg_right hn hpos.le

theorem continuous_discProfile : Continuous H.discProfile := H.mainTerm.continuous_discProfile

/-- The disc profiles are injective in `z`, because of the three test objects. -/
theorem discProfile_injective : Function.Injective H.discProfile :=
  H.mainTerm.discProfile_injective

/-- **The cluster points.** The cluster points of the normalized mass profiles along `l` are the
disc profiles `ℓ̃_z` at the cluster points `z` of `z_n` in the closed disc. -/
theorem mapClusterPt_iff {ν : H.𝒮 → ℝ} :
    MapClusterPt ν l H.normalized ↔
      ∃ z ∈ closedBall (0 : ℂ) 1, MapClusterPt z l H.discPoint ∧ H.discProfile z = ν :=
  (isCompact_closedBall _ _).mapClusterPt_iff_of_tendsto_sub H.continuous_discProfile.continuousOn
    (Eventually.of_forall H.discPoint_mem) H.tendsto_normalized_sub

/-- **The cusp law.** For `z` in the closed disc, the normalized mass profiles converge to `ℓ̃_z`
iff `z_n → z`. -/
theorem tendsto_iff {z : ℂ} (hz : z ∈ closedBall (0 : ℂ) 1) :
    Tendsto H.normalized l (𝓝 (H.discProfile z)) ↔ Tendsto H.discPoint l (𝓝 z) :=
  (isCompact_closedBall _ _).tendsto_nhds_iff_of_tendsto_sub H.continuous_discProfile.continuousOn
    H.discProfile_injective.injOn (Eventually.of_forall H.discPoint_mem) H.tendsto_normalized_sub
    hz

/-- **The profiles converge iff `τ_eff` converges in the closed disc.** -/
theorem exists_tendsto_iff [l.NeBot] :
    (∃ ν, Tendsto H.normalized l (𝓝 ν)) ↔
      ∃ z ∈ closedBall (0 : ℂ) 1, Tendsto H.discPoint l (𝓝 z) :=
  (isCompact_closedBall _ _).exists_tendsto_iff_of_tendsto_sub
    H.continuous_discProfile.continuousOn H.discProfile_injective.injOn
    (Eventually.of_forall H.discPoint_mem) H.tendsto_normalized_sub

/-- `z_n` is the Cayley coordinate of `τ_eff = Q_n/(2P_n)` when `P_n ≠ 0`. -/
theorem discPoint_eq_cayley {n : α} (hP : H.P n ≠ 0) :
    H.discPoint n = cayley (H.Q n / (2 * H.P n)) :=
  H.mainTerm.discPoint_eq_cayley hP

/-- **The cusp point.** If `P_n ≠ 0` eventually and `τ_eff → 0`, the normalized masses converge to
`E ↦ 2 Σ_{HN(E)} |ρ|`, twice the rank functional. -/
theorem tendsto_of_tendsto_cuspTau_zero (hP : ∀ᶠ n in l, H.P n ≠ 0)
    (hτ : Tendsto (fun n ↦ H.Q n / (2 * H.P n)) l (𝓝 0)) :
    Tendsto H.normalized l (𝓝 fun E ↦ 2 * ((H.hn E).map fun v ↦ |v.1|).sum) := by
  have hz : Tendsto H.discPoint l (𝓝 (-1)) := by
    have h := ((continuousAt_cayley (le_refl _)).tendsto.comp hτ)
    rw [cayley_zero] at h
    refine h.congr' ?_
    filter_upwards [hP] with n hn
    exact (H.discPoint_eq_cayley hn).symm
  have hmem : (-1 : ℂ) ∈ closedBall (0 : ℂ) 1 := by simp
  have := (H.tendsto_iff hmem).2 hz
  convert this using 2
  funext E
  show _ = discLength (1 / H.d) (-1) (H.hn E)
  rw [discLength_neg_one]

end LargeVolumeDiscErrorHypotheses

namespace LargeVolumeDiscHypotheses

variable {Obj α : Type*} {l : Filter α} (H : LargeVolumeDiscHypotheses Obj α l)

/-- **A constant error is small.** Every `LargeVolumeDiscHypotheses` is a
`LargeVolumeDiscErrorHypotheses`, with the constant `C_E` as the error. -/
noncomputable def toErrorHypotheses : LargeVolumeDiscErrorHypotheses Obj α l where
  d := H.d
  d_pos := H.d_pos
  P := H.P
  Q := H.Q
  im_conj_mul_nonneg := H.im_conj_mul_nonneg
  tendsto_norm_add_norm := H.tendsto_norm_add_norm
  mass := H.mass
  𝒮 := H.𝒮
  hn := H.hn
  abs_mass_sub_le E hE := by
    obtain ⟨C, hC⟩ := H.abs_mass_sub_le E hE
    exact ⟨fun _ ↦ C, by
      simpa [div_eq_mul_inv] using H.tendsto_norm_add_norm.inv_tendsto_atTop.const_mul C, hC⟩
  E := H.E
  E_mem := H.E_mem
  x := H.x
  hn_E := H.hn_E
  x_injective := H.x_injective

@[simp]
lemma toErrorHypotheses_normalized : H.toErrorHypotheses.normalized = H.normalized := rfl

@[simp]
lemma toErrorHypotheses_discPoint : H.toErrorHypotheses.discPoint = H.discPoint := rfl

end LargeVolumeDiscHypotheses
