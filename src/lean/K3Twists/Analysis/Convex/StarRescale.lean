/-
Copyright (c) 2026 Chris Dare. All rights reserved.
Released under the MIT license.
-/
import Mathlib.Analysis.Convex.GaugeRescale
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Topology.Semicontinuity.Basic

/-!
# Strictly star-shaped compact sets are closed balls

Mathlib's `gaugeRescaleHomeomorph` straightens a convex body to the unit ball. Convexity is used
only for the continuity of the gauge. This file replaces it by the hypothesis that `K` is
compact and **strictly star-shaped** about the origin: `s • K ⊆ interior K` for `0 ≤ s < 1`.

For such a `K` the gauge `g(x) = inf {r > 0 | x ∈ r • K}` has `{g ≤ r} = r • K`, closed, and
`{g < r} = r • interior K`, open, for `r > 0` (`gauge_le_iff_mem_smul`,
`gauge_lt_iff_mem_smul_interior`). So `g` is lower and upper semicontinuous, hence continuous
(`continuous_gauge_of_smul_subset_interior`), and the gauge rescaling to the closed unit ball is a
homeomorphism of the ambient space carrying `K` onto the closed ball and `interior K` onto the
open ball:

* `exists_homeomorph_image_eq_closedBall_of_smul_subset_interior`, in a real normed space;
* `exists_homeomorph_euclidean_of_smul_subset_interior`, in a finite-dimensional one, onto the
  balls of `EuclideanSpace ℝ (Fin n)` with `n` the dimension.

This is the topology of the closed-ball theorem for the mass closure of an abelian surface: in an
affine chart of the projective space of central charges the closure is star-shaped in this strict
sense, but not convex.
-/

open Metric Set Filter Topology Bornology Module Pointwise

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {K : Set E}

section StarShaped

variable (hK : ∀ s ∈ Ico (0 : ℝ) 1, s • K ⊆ interior K)
include hK

/-- A nonempty strictly star-shaped set has the origin in its interior. -/
theorem zero_mem_interior_of_smul_subset_interior (hne : K.Nonempty) : (0 : E) ∈ interior K := by
  obtain ⟨x, hx⟩ := hne
  simpa using hK 0 ⟨le_rfl, zero_lt_one⟩ (smul_mem_smul_set hx)

/-- A strictly star-shaped set is star-shaped about the origin. -/
theorem smul_mem_of_smul_subset_interior {x : E} (hx : x ∈ K) {s : ℝ} (hs₀ : 0 ≤ s)
    (hs₁ : s ≤ 1) : s • x ∈ K := by
  rcases hs₁.lt_or_eq with hs | rfl
  · exact interior_subset (hK s ⟨hs₀, hs⟩ (smul_mem_smul_set hx))
  · simpa using hx

variable (hKc : IsCompact K) (hne : K.Nonempty)
include hKc hne

omit hKc in
private lemma absorbent_of_smul_subset_interior : Absorbent ℝ K :=
  absorbent_nhds_zero (mem_interior_iff_mem_nhds.1
    (zero_mem_interior_of_smul_subset_interior hK hne))

/-- **Closed sublevel sets.** For `r > 0`, `gauge K x ≤ r` iff `x ∈ r • K`. -/
theorem gauge_le_iff_mem_smul {r : ℝ} (hr : 0 < r) (x : E) : gauge K x ≤ r ↔ x ∈ r • K := by
  refine ⟨fun h => ?_, gauge_le_of_mem hr.le⟩
  have hab := absorbent_of_smul_subset_interior hK hne
  -- `x ∈ r' • K` for every `r' > r`
  have hmem : ∀ r' : ℝ, r < r' → r'⁻¹ • x ∈ K := by
    intro r' hr'
    obtain ⟨b, hb, hbr, hxb⟩ := exists_lt_of_gauge_lt hab (h.trans_lt hr')
    rw [mem_smul_set_iff_inv_smul_mem₀ hb.ne'] at hxb
    have hr'0 : 0 < r' := hr.trans hr'
    have := smul_mem_of_smul_subset_interior hK hxb (s := b / r') (by positivity)
      ((div_le_one hr'0).2 hbr.le)
    rwa [smul_smul, show b / r' * b⁻¹ = r'⁻¹ by field_simp] at this
  rw [mem_smul_set_iff_inv_smul_mem₀ hr.ne']
  have ht : Tendsto (fun r' : ℝ => r'⁻¹ • x) (𝓝[>] r) (𝓝 (r⁻¹ • x)) :=
    ((continuousAt_inv₀ hr.ne').tendsto.smul_const x).mono_left nhdsWithin_le_nhds
  exact hKc.isClosed.mem_of_tendsto ht (eventually_nhdsWithin_of_forall fun r' hr' => hmem r' hr')

omit hKc in
/-- **Open sublevel sets.** For `r > 0`, `gauge K x < r` iff `x ∈ r • interior K`. -/
theorem gauge_lt_iff_mem_smul_interior {r : ℝ} (hr : 0 < r) (x : E) :
    gauge K x < r ↔ x ∈ r • interior K := by
  have hab := absorbent_of_smul_subset_interior hK hne
  rw [mem_smul_set_iff_inv_smul_mem₀ hr.ne']
  constructor
  · intro h
    obtain ⟨b, hb, hbr, hxb⟩ := exists_lt_of_gauge_lt hab h
    rw [mem_smul_set_iff_inv_smul_mem₀ hb.ne'] at hxb
    have hs : b / r ∈ Ico (0 : ℝ) 1 := ⟨by positivity, (div_lt_one hr).2 hbr⟩
    have := hK _ hs (smul_mem_smul_set hxb)
    rwa [smul_smul, show b / r * b⁻¹ = r⁻¹ by field_simp] at this
  · intro h
    have h1 := interior_subset_gauge_lt_one K h
    rw [mem_ofPred_eq, gauge_smul_of_nonneg (inv_nonneg.2 hr.le), smul_eq_mul,
      inv_mul_lt_iff₀ hr, mul_one] at h1
    exact h1

/-- **The gauge of a strictly star-shaped compact set is continuous.** -/
theorem continuous_gauge_of_smul_subset_interior : Continuous (gauge K) := by
  have hab := absorbent_of_smul_subset_interior hK hne
  have hb : IsVonNBounded ℝ K := NormedSpace.isVonNBounded_of_isBounded _ hKc.isBounded
  rw [continuous_iff_lower_upperSemicontinuous, lowerSemicontinuous_iff_isClosed_preimage,
    upperSemicontinuous_iff_isOpen_preimage]
  constructor
  · intro r
    rcases lt_trichotomy r 0 with hr | rfl | hr
    · convert isClosed_empty
      ext x
      simp only [mem_preimage, mem_Iic, mem_empty_iff_false, iff_false, not_le]
      exact hr.trans_le (gauge_nonneg x)
    · convert isClosed_singleton (x := (0 : E))
      ext x
      simp only [mem_preimage, mem_Iic, mem_singleton_iff]
      rw [← not_lt, gauge_pos hab hb, not_not]
    · convert hKc.isClosed.smul₀ r
      ext x
      exact gauge_le_iff_mem_smul hK hKc hne hr x
  · intro r
    rcases le_or_gt r 0 with hr | hr
    · convert isOpen_empty
      ext x
      simp only [mem_preimage, mem_Iio, mem_empty_iff_false, iff_false, not_lt]
      exact hr.trans (gauge_nonneg x)
    · convert (isOpen_interior (s := K)).smul₀ hr.ne'
      ext x
      exact gauge_lt_iff_mem_smul_interior hK hne hr x

end StarShaped

/-- The gauge rescaling between two sets with continuous gauges is continuous. -/
private lemma continuous_gaugeRescale_of_continuous {s t : Set E} (hs : Continuous (gauge s))
    (hs₀ : s ∈ 𝓝 0) (ht : Continuous (gauge t)) (ht₀ : t ∈ 𝓝 0) (htb : IsVonNBounded ℝ t) :
    Continuous (gaugeRescale s t) := by
  have hta : Absorbent ℝ t := absorbent_nhds_zero ht₀
  refine continuous_iff_continuousAt.2 fun x ↦ ?_
  rcases eq_or_ne x 0 with rfl | hx
  · rw [ContinuousAt, gaugeRescale_zero]
    nth_rewrite 2 [← comap_gauge_nhds_zero htb ht₀]
    simp only [tendsto_comap_iff, Function.comp_def, gauge_gaugeRescale _ hta htb]
    exact tendsto_gauge_nhds_zero hs₀
  · exact (hs.continuousAt.div ht.continuousAt ((gauge_pos hta htb).2 hx).ne').smul
      continuousAt_id

/-- **A strictly star-shaped compact set is a closed ball.** If `K` is compact and nonempty and
`s • K ⊆ interior K` for `0 ≤ s < 1`, a homeomorphism of the space carries `K` onto the closed
unit ball and `interior K` onto the open unit ball. -/
theorem exists_homeomorph_image_eq_closedBall_of_smul_subset_interior (hKc : IsCompact K)
    (hK : ∀ s ∈ Ico (0 : ℝ) 1, s • K ⊆ interior K) (hne : K.Nonempty) :
    ∃ h : E ≃ₜ E, h '' K = closedBall 0 1 ∧ h '' interior K = ball 0 1 := by
  have hK₀ : K ∈ 𝓝 0 :=
    mem_interior_iff_mem_nhds.1 (zero_mem_interior_of_smul_subset_interior hK hne)
  have hKb : IsVonNBounded ℝ K := NormedSpace.isVonNBounded_of_isBounded _ hKc.isBounded
  have hB₀ : closedBall (0 : E) 1 ∈ 𝓝 0 := closedBall_mem_nhds _ one_pos
  have hBb : IsVonNBounded ℝ (closedBall (0 : E) 1) :=
    NormedSpace.isVonNBounded_closedBall _ _ _
  have hgK := continuous_gauge_of_smul_subset_interior hK hKc hne
  have hgB := continuous_gauge (convex_closedBall (0 : E) 1) hB₀
  let h : E ≃ₜ E :=
    { toEquiv := gaugeRescaleEquiv K (closedBall 0 1) (absorbent_nhds_zero hK₀) hKb
        (absorbent_nhds_zero hB₀) hBb
      continuous_toFun := continuous_gaugeRescale_of_continuous hgK hK₀ hgB hB₀ hBb
      continuous_invFun := continuous_gaugeRescale_of_continuous hgB hB₀ hgK hK₀ hKb }
  have hgauge : ∀ y, gauge K (h.symm y) = ‖y‖ := fun y => by
    change gauge K (gaugeRescale (closedBall 0 1) K y) = ‖y‖
    rw [gauge_gaugeRescale _ (absorbent_nhds_zero hK₀) hKb, gauge_closedBall zero_le_one, div_one]
  refine ⟨h, ?_, ?_⟩
  · ext y
    rw [← h.preimage_symm, mem_preimage, mem_closedBall_zero_iff, ← hgauge,
      gauge_le_iff_mem_smul hK hKc hne one_pos, one_smul]
  · ext y
    rw [← h.preimage_symm, mem_preimage, mem_ball_zero_iff, ← hgauge,
      gauge_lt_iff_mem_smul_interior hK hne one_pos, one_smul]

/-- **A strictly star-shaped compact set is a closed ball of the dimension of the space.** In a
real normed space of finite dimension `n`, a compact nonempty `K` with
`s • K ⊆ interior K` for `0 ≤ s < 1` is carried onto the closed unit ball of
`EuclideanSpace ℝ (Fin n)` by a homeomorphism, and `interior K` onto the open unit ball. -/
theorem exists_homeomorph_euclidean_of_smul_subset_interior [FiniteDimensional ℝ E] {n : ℕ}
    (hn : finrank ℝ E = n) (hKc : IsCompact K) (hK : ∀ s ∈ Ico (0 : ℝ) 1, s • K ⊆ interior K)
    (hne : K.Nonempty) :
    ∃ h : E ≃ₜ EuclideanSpace ℝ (Fin n), h '' K = closedBall 0 1 ∧ h '' interior K = ball 0 1 := by
  let e : E ≃L[ℝ] EuclideanSpace ℝ (Fin n) := ContinuousLinearEquiv.ofFinrankEq (by simp [hn])
  have hint : interior (e '' K) = e '' interior K := (e.toHomeomorph.image_interior K).symm
  obtain ⟨h, h1, h2⟩ := exists_homeomorph_image_eq_closedBall_of_smul_subset_interior
    (hKc.image e.continuous) (fun s hs => by
      rw [hint, ← image_smul_set e]
      exact image_mono (hK s hs)) (hne.image e)
  refine ⟨e.toHomeomorph.trans h, ?_, ?_⟩
  · change (fun x => h (e x)) '' K = _
    rw [← image_image]; exact h1
  · change (fun x => h (e x)) '' interior K = _
    rw [← image_image, ← hint]; exact h2
