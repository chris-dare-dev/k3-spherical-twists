/-
Copyright (c) 2026 Chris Dare. All rights reserved.
Released under the MIT license.
-/
import K3Twists.Analysis.Complex.ClosedDisc
import K3Twists.Analysis.Convex.ProjectiveJoin
import K3Twists.CategoryTheory.MassProfile.Basic

/-!
# The cusp law: every limit at the large-volume cusp

Let `X` be a K3 surface, `ω` an ample class with `ω² = 2d`, and let `σ_n = g_n · σ_{b_n ω, t_n ω}`
run along a filter with `t_n → ∞`, the real matrices `g_n` of positive determinant arbitrary.
Modulo `ℂ`, the charge of `σ_n` on a class of rank `r`, degree `c` and third coordinate `s` is
`rP_n + cQ_n - s` for two complex numbers with `Im(P̄_n Q_n) > 0` and `‖P_n‖ + ‖Q_n‖ → ∞`
(`AlgebraicGeometry/Surface/K3/PicardRankOne/CuspParameters.lean` computes them). Above a height
`a_E`, an object `E` of a set `𝒮` (the spherical objects) has mass within a constant `C_E` of the
sum `Σ_{(ρ, θ) ∈ HN(E)} ‖ρP_n + θQ_n/(2d)‖` over its HN vectors (`abs_mass_sub_le`). Put

  `τ_eff = Q/(2P)`,  `z_n = (Q_n - 2iP_n)/(Q_n + 2iP_n)`,  `M_n = ‖Q_n + 2iP_n‖/4`,

so that `z_n` is the Cayley coordinate of `τ_eff` in the closed unit disc (`discPoint_eq_cayley`)
and `M_n → ∞` (`tendsto_scale`). Then the HN sum is exactly `M_n ℓ̃_{z_n}(HN(E))`, with `ℓ̃` the
disc lengths of `Analysis/Complex/ClosedDisc.lean` for `κ = 1/d`, and the normalized masses
`m_n(E)/M_n` differ from the disc profile `ℓ̃_{z_n}` by at most `C_E/M_n`
(`tendsto_normalized_sub`). This is the setting of the cluster-set lemma
`IsCompact.mapClusterPt_iff_of_tendsto_sub` with the compact parameter set the closed disc and the
parameter map `z ↦ ℓ̃_z`, which is injective because of three objects with HN vectors `(1, x_k)`,
`x_k` distinct (`Complex.discTriple_injective`):

* `LargeVolumeDiscHypotheses.mapClusterPt_iff`: the cluster points of the normalized profiles are
  exactly the disc profiles at the cluster points of `z_n`;
* `LargeVolumeDiscHypotheses.tendsto_iff` and `LargeVolumeDiscHypotheses.exists_tendsto_iff`: the
  normalized profiles converge iff `z_n` converges, that is iff `τ_eff` converges in the closed disc
  `ℍ ∪ ℝ ∪ {∞}`, and then the limit is the disc profile at the limit;
* `LargeVolumeDiscHypotheses.tendsto_of_tendsto_cuspTau_zero`: if `τ_eff → 0` the normalized
  masses converge to `2 Σ |ρ|`, twice the rank functional `R`: the limit of
  `LargeVolumeHypotheses.tendsto_mass`, on `𝒮` and along every such filter.

The statements are on a filter, not on sequences: spaces of profiles are not first countable.

## The field

`abs_mass_sub_le` has no published proof and no human review. In Picard rank one, above a height
the HN factors of a spherical object are the stable spherical bundles of its HN filtrations and the
constant is the sum of the `|s_j|`; on every K3 surface the bound is a consequence of an analysis of
the semistable objects of large volume. Every theorem of this file except the purely analytic ones
(`tendsto_scale`, `norm_discPoint_le_one`, `sum_norm_eq_scale_mul_discLength`) uses it.

## Main definitions

* `LargeVolumeDiscHypotheses Obj α l`: the parameters `P, Q`, the masses, the HN vectors of the
  objects of `𝒮` with the field `abs_mass_sub_le`, and three test objects.
* `LargeVolumeDiscHypotheses.discPoint`, `scale`, `discProfile`, `normalized`.
-/

open Filter Topology Metric Complex ComplexConjugate
open scoped NNReal

/-- **The large-volume disc interface.** Along a filter `l`, the charges `rP_n + cQ_n - s` of the
moved stability conditions, the mass profiles `m_n`, a set `𝒮` of objects with their HN vectors,
the bound `abs_mass_sub_le`, and three objects of `𝒮` with single HN vectors `(1, x_k)`, `x_k`
distinct (in Picard rank one the line bundles `𝒪, 𝒪(H), 𝒪(2H)`). -/
structure LargeVolumeDiscHypotheses (Obj α : Type*) (l : Filter α) where
  /-- Half the square of the polarization, `ω² = 2d`. -/
  d : ℝ
  d_pos : 0 < d
  /-- The coefficient `P_n` of the rank. -/
  P : α → ℂ
  /-- The coefficient `Q_n` of the degree. -/
  Q : α → ℂ
  /-- `Im(P̄_n Q_n) ≥ 0`: the parameters lie over the closed upper half-plane. -/
  im_conj_mul_nonneg : ∀ n, 0 ≤ (conj (P n) * Q n).im
  /-- `‖P_n‖ + ‖Q_n‖ → ∞`. -/
  tendsto_norm_add_norm : Tendsto (fun n ↦ ‖P n‖ + ‖Q n‖) l atTop
  /-- The mass profiles `m_n`. -/
  mass : α → Profile Obj
  /-- The objects on which the law holds (the spherical objects). -/
  𝒮 : Set Obj
  /-- The HN vectors `(ρ, θ)` (rank and reduced degree) of the cohomology sheaves of an object. -/
  hn : Obj → Multiset (ℝ × ℝ)
  /-- **Masses above a height.** For `E ∈ 𝒮` there is `C_E` with
  `|m_n(E) - Σ_{HN(E)} ‖ρP_n + θQ_n/(2d)‖| ≤ C_E` eventually (once `dt_n² > a_E`). No published
  proof and no human review. -/
  abs_mass_sub_le : ∀ E ∈ 𝒮, ∃ C : ℝ, ∀ᶠ n in l,
    |(mass n E : ℝ) - ((hn E).map fun v ↦ ‖(v.1 : ℂ) * P n + v.2 * Q n / (2 * d)‖).sum| ≤ C
  /-- Three test objects. -/
  E : Fin 3 → Obj
  E_mem : ∀ k, E k ∈ 𝒮
  /-- Their HN vectors `(1, x_k)`. -/
  x : Fin 3 → ℝ
  hn_E : ∀ k, hn (E k) = {(1, x k)}
  x_injective : Function.Injective x

namespace LargeVolumeDiscHypotheses

variable {Obj α : Type*} {l : Filter α} (H : LargeVolumeDiscHypotheses Obj α l)

/-- The Cayley coordinate `z_n = (Q_n - 2iP_n)/(Q_n + 2iP_n)` of `τ_eff = Q_n/(2P_n)`. -/
noncomputable def discPoint (n : α) : ℂ :=
  (H.Q n - 2 * Complex.I * H.P n) / (H.Q n + 2 * Complex.I * H.P n)

/-- The normalization `M_n = ‖Q_n + 2iP_n‖/4`. -/
noncomputable def scale (n : α) : ℝ := ‖H.Q n + 2 * Complex.I * H.P n‖ / 4

/-- The disc profile `E ↦ ℓ̃_z(HN(E))` on `𝒮`, for `κ = 1/d`. -/
noncomputable def discProfile (z : ℂ) : H.𝒮 → ℝ := fun E ↦ discLength (1 / H.d) z (H.hn E)

/-- The normalized masses `E ↦ m_n(E)/M_n` on `𝒮`. -/
noncomputable def normalized (n : α) : H.𝒮 → ℝ := fun E ↦ (H.mass n E : ℝ) / H.scale n

lemma discPoint_def (n : α) :
    H.discPoint n = (H.Q n - 2 * Complex.I * H.P n) / (H.Q n + 2 * Complex.I * H.P n) := rfl

/-- `‖Q ± 2iP‖² = ‖Q‖² + 4‖P‖² ± 4 Im(P̄Q)`. -/
lemma normSq_add_two_I_mul (P Q : ℂ) :
    normSq (Q + 2 * Complex.I * P) = normSq Q + 4 * normSq P + 4 * (conj P * Q).im := by
  simp only [normSq_apply, add_re, add_im, mul_re, mul_im, conj_re, conj_im, I_re, I_im,
    re_ofNat, im_ofNat]
  ring

lemma normSq_sub_two_I_mul (P Q : ℂ) :
    normSq (Q - 2 * Complex.I * P) = normSq Q + 4 * normSq P - 4 * (conj P * Q).im := by
  simp only [normSq_apply, sub_re, sub_im, mul_re, mul_im, conj_re, conj_im, I_re, I_im,
    re_ofNat, im_ofNat]
  ring

/-- `z_n` lies in the closed unit disc. -/
theorem norm_discPoint_le_one (n : α) : ‖H.discPoint n‖ ≤ 1 := by
  rw [discPoint_def, norm_div]
  by_cases h0 : H.Q n + 2 * Complex.I * H.P n = 0
  · simp [h0]
  refine (div_le_one (norm_pos_iff.2 h0)).2 ?_
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), ← normSq_eq_norm_sq, ← normSq_eq_norm_sq,
    normSq_add_two_I_mul, normSq_sub_two_I_mul]
  linarith [H.im_conj_mul_nonneg n]

lemma discPoint_mem (n : α) : H.discPoint n ∈ closedBall (0 : ℂ) 1 := by
  simpa using H.norm_discPoint_le_one n

/-- `M_n ≥ (‖P_n‖ + ‖Q_n‖)/8`. -/
theorem norm_add_norm_div_le_scale (n : α) : (‖H.P n‖ + ‖H.Q n‖) / 8 ≤ H.scale n := by
  rw [scale, div_le_div_iff₀ (by norm_num) (by norm_num)]
  have h : (‖H.P n‖ + ‖H.Q n‖) ^ 2 ≤ 4 * ‖H.Q n + 2 * Complex.I * H.P n‖ ^ 2 := by
    rw [← normSq_eq_norm_sq, normSq_add_two_I_mul, normSq_eq_norm_sq, normSq_eq_norm_sq]
    nlinarith [H.im_conj_mul_nonneg n, sq_nonneg (‖H.P n‖ - ‖H.Q n‖), norm_nonneg (H.P n),
      norm_nonneg (H.Q n)]
  have h2 : ‖H.P n‖ + ‖H.Q n‖ ≤ 2 * ‖H.Q n + 2 * Complex.I * H.P n‖ :=
    (pow_le_pow_iff_left₀ (by positivity) (by positivity) two_ne_zero).1 (by rw [mul_pow]; linarith)
  linarith

/-- **`M_n → ∞`.** -/
theorem tendsto_scale : Tendsto H.scale l atTop :=
  tendsto_atTop_mono H.norm_add_norm_div_le_scale
    (H.tendsto_norm_add_norm.atTop_div_const (by norm_num))

/-- **The HN sum on the disc.** If `Q + 2iP ≠ 0`, then
`‖ρP + θQ/(2d)‖ = M ‖ρ(1 - z) + i(θ/d)(1 + z)‖` and summing,
`Σ_{HN(E)} ‖ρP_n + θQ_n/(2d)‖ = M_n ℓ̃_{z_n}(HN(E))`. -/
theorem sum_norm_eq_scale_mul_discLength {n : α} (hn : H.Q n + 2 * Complex.I * H.P n ≠ 0)
    (V : Multiset (ℝ × ℝ)) :
    (V.map fun v ↦ ‖(v.1 : ℂ) * H.P n + v.2 * H.Q n / (2 * H.d)‖).sum =
      H.scale n * discLength (1 / H.d) (H.discPoint n) V := by
  rw [discLength, ← Multiset.sum_map_mul_left]
  congr 1
  refine Multiset.map_congr rfl fun v _ ↦ ?_
  have hd : (H.d : ℂ) ≠ 0 := by exact_mod_cast H.d_pos.ne'
  have key : (v.1 : ℂ) * (1 - H.discPoint n) + Complex.I * ((1 / H.d : ℝ) * v.2) *
      (1 + H.discPoint n) =
      4 * Complex.I * ((v.1 : ℂ) * H.P n + v.2 * H.Q n / (2 * H.d)) /
        (H.Q n + 2 * Complex.I * H.P n) := by
    rw [discPoint_def]
    push_cast
    field_simp
    ring
  have hn' : ‖H.Q n + 2 * Complex.I * H.P n‖ ≠ 0 := norm_ne_zero_iff.2 hn
  rw [key, scale, norm_div, norm_mul, norm_mul, norm_I, Complex.norm_ofNat, mul_one]
  generalize ‖H.Q n + 2 * Complex.I * H.P n‖ = N at hn' ⊢
  field_simp

/-- Eventually `Q_n + 2iP_n ≠ 0`. -/
lemma eventually_ne_zero : ∀ᶠ n in l, H.Q n + 2 * Complex.I * H.P n ≠ 0 := by
  filter_upwards [H.tendsto_scale.eventually_gt_atTop 0] with n hn h
  rw [scale, h, norm_zero, zero_div] at hn
  exact lt_irrefl _ hn

/-- **The normalized masses approach the disc profiles**: `m_n(E)/M_n - ℓ̃_{z_n}(HN(E)) → 0` on
every `E ∈ 𝒮`. Uses `abs_mass_sub_le`. -/
theorem tendsto_normalized_sub :
    Tendsto (fun n ↦ H.normalized n - H.discProfile (H.discPoint n)) l (𝓝 0) := by
  rw [tendsto_pi_nhds]
  rintro ⟨E, hE⟩
  obtain ⟨C, hC⟩ := H.abs_mass_sub_le E hE
  have hinv := H.tendsto_scale.inv_tendsto_atTop
  have hbound : Tendsto (fun n ↦ C * (H.scale n)⁻¹) l (𝓝 0) := by
    simpa using hinv.const_mul C
  refine squeeze_zero_norm' ?_ hbound
  filter_upwards [hC, H.eventually_ne_zero, H.tendsto_scale.eventually_gt_atTop 0] with
    n hn hne hpos
  simp only [Pi.sub_apply, normalized, discProfile, Real.norm_eq_abs]
  rw [H.sum_norm_eq_scale_mul_discLength hne] at hn
  calc |(H.mass n E : ℝ) / H.scale n - discLength (1 / H.d) (H.discPoint n) (H.hn E)|
      = |(H.mass n E : ℝ) - H.scale n * discLength (1 / H.d) (H.discPoint n) (H.hn E)| /
          H.scale n := by
        rw [← abs_of_pos hpos, ← abs_div, abs_of_pos hpos]
        congr 1
        field_simp
    _ ≤ C / H.scale n := div_le_div_of_nonneg_right hn hpos.le
    _ = C * (H.scale n)⁻¹ := div_eq_mul_inv _ _

theorem continuous_discProfile : Continuous H.discProfile :=
  continuous_pi fun _ ↦ continuous_discLength _ _

/-- On the three test objects the disc profile is the triple of `Complex.discTriple`. -/
lemma discProfile_E (z : ℂ) (k : Fin 3) :
    H.discProfile z ⟨H.E k, H.E_mem k⟩ = discTriple (1 / H.d) H.x z k := by
  simp only [discProfile, discTriple, H.hn_E k]

/-- **The disc profiles are injective in `z`**, because of the three test objects. -/
theorem discProfile_injective : Function.Injective H.discProfile := by
  intro z z' h
  refine discTriple_injective (one_div_ne_zero H.d_pos.ne') H.x_injective (funext fun k ↦ ?_)
  rw [← H.discProfile_E, ← H.discProfile_E, h]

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
    H.discPoint n = cayley (H.Q n / (2 * H.P n)) := by
  rw [discPoint_def, cayley]
  have h2P : 2 * H.P n ≠ 0 := mul_ne_zero two_ne_zero hP
  rw [div_sub' h2P, div_add' _ _ _ h2P, div_div_div_cancel_right₀ h2P]
  ring_nf

/-- `τ_eff` lies in the closed upper half-plane. -/
lemma im_cuspTau_nonneg (n : α) : 0 ≤ (H.Q n / (2 * H.P n)).im := by
  by_cases hP : H.P n = 0
  · simp [hP]
  have h : H.Q n / (2 * H.P n) = conj (H.P n) * H.Q n / ((2 * normSq (H.P n) : ℝ) : ℂ) := by
    rw [ofReal_mul, ofReal_ofNat, ← mul_conj, mul_comm (H.P n), ← mul_assoc,
      mul_comm 2 (conj _), mul_assoc, mul_div_mul_left _ _ ((map_ne_zero conj).2 hP)]
  rw [h, div_ofReal_im]
  exact div_nonneg (H.im_conj_mul_nonneg n) (mul_nonneg zero_le_two (normSq_nonneg _))

/-- **The cusp point.** If `P_n ≠ 0` eventually and `τ_eff → 0`, then `z_n → -1` and the
normalized masses converge to `E ↦ 2 Σ_{HN(E)} |ρ|`, twice the rank functional. -/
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
  rw [discProfile, discLength_neg_one]

end LargeVolumeDiscHypotheses
