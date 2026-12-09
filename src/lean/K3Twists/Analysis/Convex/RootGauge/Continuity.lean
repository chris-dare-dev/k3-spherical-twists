/-
Copyright (c) 2026 Chris Dare. All rights reserved.
Released under the MIT license.
-/
import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
import Mathlib.Order.Filter.Basic
import Mathlib.Topology.Order.Basic
import K3Twists.Analysis.Convex.RootGauge

/-!
# Continuity of the root gauge in the charge for an infinite set of roots

Let `Φ` be a set of vectors of a real normed space `U` and `W : U → E` a continuous real linear
map to a normed space. The root gauge `N_W(v) = inf ∑ |a_w| ‖W w‖` over the decompositions
`v = ∑ a_w w` into elements of `Φ` (`RootGauge.rootGauge`) is an infimum of functions continuous
in `W`, so it is upper semicontinuous in `W`. For finite `Φ` it is continuous everywhere
(`RootGauge.continuous_rootGauge_norm`). For infinite `Φ` it need not be: for the affine root
system `Â₂` it jumps where the charge of the null root vanishes (`RootGauge.AffineA2`).

The criterion here: if `W` is bounded below on `Φ` away from its zeros, that is,
`c ‖w‖ ≤ ‖W w‖` for some `c > 0` and every `w ∈ Φ` with `W w ≠ 0`, then `W' ↦ N_{W'}(v)` is
continuous at `W`. For `‖W' - W‖ ≤ c η` every term of every decomposition satisfies
`|a| ‖W' w‖ ≥ (1 - η) |a| ‖W w‖`, so `N_{W'}(v) ≥ (1 - η) N_W(v)`
(`RootGauge.one_sub_mul_rootGauge_le`).

The criterion holds for the roots of an affine root system at a charge which does not vanish on
the null root `δ`: every root is `α + k δ` with `α` in a finite set and `k ∈ ℤ`, and
`‖W(α + k δ)‖ ≥ |k| ‖W δ‖ - ‖W α‖` grows like `‖α + k δ‖`
(`RootGauge.isBoundedBelowOn_of_subset_translates`). So `W ↦ N_W(v)` is continuous at every `W`
with `W(δ) ≠ 0` (`RootGauge.continuousAt_rootGauge_of_subset_translates`), also where `W`
vanishes on real roots.

## Main results

* `RootGauge.IsBoundedBelowOn`: `‖W w‖ = 0` or `c ‖w‖ ≤ ‖W w‖` on `Φ`, for some `c > 0`;
* `RootGauge.continuousAt_rootGauge_norm`: continuity of `W ↦ N_W(v)` at such a `W`;
* `RootGauge.rootGauge_eq_norm_of_mem`: `N_W(w) = ‖W w‖` for `w ∈ Φ`;
* `RootGauge.continuousAt_rootGauge_of_subset_translates`: continuity at `W` with `W δ ≠ 0`
  when `Φ ⊆ {α + k δ : α ∈ Φ₀, k ∈ ℤ}` for a finite set `Φ₀`.
-/

open Finsupp Filter Topology

namespace RootGauge

variable {U : Type*} [SeminormedAddCommGroup U] [NormedSpace ℝ U]
  {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E] {Φ : Set U}

/-- **The root gauge on the roots is the norm of the charge.** For `w ∈ Φ`,
`N_W(w) = ‖W w‖`: the decomposition `w = 1 · w` bounds it above, and `‖W ·‖` below. -/
theorem rootGauge_eq_norm_of_mem (W : U →ₗ[ℝ] E) {w : U} (hw : w ∈ Φ) :
    rootGauge Φ (fun x => ‖W x‖) w = ‖W w‖ :=
  le_antisymm (rootGauge_le_weight (fun _ _ => norm_nonneg _) hw)
    (norm_le_rootGauge W (Submodule.subset_span hw))

/-- `W` is bounded below on `Φ` away from its zeros: for some `c > 0`, every `w ∈ Φ` has
`‖W w‖ = 0` or `c ‖w‖ ≤ ‖W w‖`. -/
def IsBoundedBelowOn (Φ : Set U) (W : U →L[ℝ] E) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ w ∈ Φ, ‖W w‖ = 0 ∨ c * ‖w‖ ≤ ‖W w‖

/-- Outside the span of `Φ` there are no decompositions, and the root gauge is `0`. -/
theorem rootGauge_of_notMem_span {f : U → ℝ} {v : U} (hv : v ∉ Submodule.span ℝ Φ) :
    rootGauge Φ f v = 0 := by
  have : costs Φ f v = ∅ := Set.eq_empty_of_forall_notMem fun _ ⟨l, hl, _⟩ =>
    hv ((mem_span_iff_linearCombination ℝ Φ v).2 ⟨l, hl⟩)
  rw [rootGauge, this, Real.sInf_empty]

/-- **The lower bound near a charge bounded below on `Φ`.** If `c ‖w‖ ≤ ‖W w‖` on the elements
of `Φ` where `W` does not vanish, and `‖W' - W‖ ≤ c η` with `η ≥ 0`, then
`(1 - η) N_W(v) ≤ N_{W'}(v)`. -/
theorem one_sub_mul_rootGauge_le {W W' : U →L[ℝ] E} {c η : ℝ} (hη : 0 ≤ η)
    (hW : ∀ w ∈ Φ, ‖W w‖ = 0 ∨ c * ‖w‖ ≤ ‖W w‖) (hWW' : ‖W' - W‖ ≤ c * η) (v : U) :
    (1 - η) * rootGauge Φ (fun w => ‖W w‖) v ≤ rootGauge Φ (fun w => ‖W' w‖) v := by
  have hf : ∀ (T : U →L[ℝ] E), ∀ w ∈ Φ, 0 ≤ ‖T w‖ := fun _ _ _ => norm_nonneg _
  by_cases hv : v ∉ Submodule.span ℝ Φ
  · rw [rootGauge_of_notMem_span hv, rootGauge_of_notMem_span hv, mul_zero]
  rw [not_not] at hv
  rcases le_or_gt η 1 with h1 | h1
  swap
  · exact (mul_nonpos_of_nonpos_of_nonneg (by linarith) (rootGauge_nonneg (hf W) v)).trans
      (rootGauge_nonneg (hf W') v)
  -- termwise: `(1 - η) ‖W w‖ ≤ ‖W' w‖` on `Φ`
  have hterm : ∀ w ∈ Φ, (1 - η) * ‖W w‖ ≤ ‖W' w‖ := by
    intro w hw
    rcases hW w hw with h0 | hc
    · rw [h0, mul_zero]; exact norm_nonneg _
    · have h1' : ‖(W' - W) w‖ ≤ c * η * ‖w‖ :=
        ((W' - W).le_opNorm w).trans (mul_le_mul_of_nonneg_right hWW' (norm_nonneg _))
      have h2 : ‖W w‖ - ‖(W' - W) w‖ ≤ ‖W' w‖ := by
        have := norm_sub_norm_le (W w) ((W - W') w)
        rw [show W w - (W - W') w = W' w by simp] at this
        rw [show (W' - W) w = -((W - W') w) by simp, norm_neg]
        linarith
      nlinarith [mul_le_mul_of_nonneg_left hc hη]
  refine le_rootGauge hv fun l hl => ?_
  refine (mul_le_mul_of_nonneg_left (rootGauge_le_cost (hf W) l hl) (by linarith)).trans ?_
  unfold cost
  rw [Finsupp.sum, Finsupp.sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun w _ => ?_
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (hterm w w.2) (abs_nonneg _)

/-- **Continuity in the charge.** If `W` is bounded below on `Φ` away from its zeros, then
`W' ↦ N_{W'}(v)` is continuous at `W`. It is upper semicontinuous, as an infimum of costs each
continuous in `W'`, and `(1 - η) N_W(v) ≤ N_{W'}(v)` once `‖W' - W‖ ≤ c η`. -/
theorem continuousAt_rootGauge_norm {W : U →L[ℝ] E} (hW : IsBoundedBelowOn Φ W) (v : U) :
    ContinuousAt (fun W' : U →L[ℝ] E => rootGauge Φ (fun w => ‖W' w‖) v) W := by
  have hf : ∀ (T : U →L[ℝ] E), ∀ w ∈ Φ, 0 ≤ ‖T w‖ := fun _ _ _ => norm_nonneg _
  by_cases hv : v ∉ Submodule.span ℝ Φ
  · simp only [rootGauge_of_notMem_span hv]
    exact continuousAt_const
  rw [not_not] at hv
  obtain ⟨c, hc, hcW⟩ := hW
  set N := rootGauge Φ (fun w => ‖W w‖) v
  refine tendsto_order.2 ⟨fun a ha => ?_, fun a ha => ?_⟩
  · -- the lower bound
    have hN : 0 ≤ N := rootGauge_nonneg (hf W) v
    set η := (N - a) / (2 * (N + 1)) with hη
    have hη0 : 0 < η := div_pos (by linarith) (by positivity)
    have hηN : η * N < N - a := by
      rw [hη, div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
      nlinarith
    filter_upwards [Metric.ball_mem_nhds W (mul_pos hc hη0)] with W' hW'
    rw [Metric.mem_ball, dist_eq_norm] at hW'
    have := one_sub_mul_rootGauge_le hη0.le hcW hW'.le v
    change a < rootGauge Φ (fun w => ‖W' w‖) v
    nlinarith
  · -- the upper bound, from one decomposition
    obtain ⟨_, ⟨l, hl, rfl⟩, hlt⟩ := exists_lt_of_csInf_lt (costs_nonempty hv) ha
    have hcont : Continuous fun W' : U →L[ℝ] E => cost Φ (fun w => ‖W' w‖) l := by
      unfold cost
      simp only [Finsupp.sum]
      exact continuous_finsetSum _ fun w _ =>
        continuous_const.mul ((continuous_id.clm_apply continuous_const).norm :
          Continuous fun W' : U →L[ℝ] E => ‖W' w‖)
    filter_upwards [hcont.continuousAt.eventually_lt continuousAt_const hlt] with W' hW'
    exact (rootGauge_le_cost (hf W') l hl).trans_lt hW'

/-- A finite set of vectors on which `W` does not vanish has a positive lower bound for
`‖W w‖ / ‖w‖`. -/
theorem exists_pos_forall_mul_norm_le_of_finite {T : Set U} (hT : T.Finite) (W : U →L[ℝ] E) :
    ∃ c : ℝ, 0 < c ∧ ∀ w ∈ T, ‖W w‖ = 0 ∨ c * ‖w‖ ≤ ‖W w‖ := by
  classical
  set T' := hT.toFinset.filter fun w => ‖W w‖ ≠ 0 ∧ ‖w‖ ≠ 0
  rcases T'.eq_empty_or_nonempty with h0 | hne
  · refine ⟨1, one_pos, fun w hw => ?_⟩
    by_cases hWw : ‖W w‖ = 0
    · exact Or.inl hWw
    by_cases hw0 : ‖w‖ = 0
    · exact Or.inr (by rw [hw0, mul_zero]; exact norm_nonneg _)
    exact absurd (Finset.mem_filter.2 ⟨hT.mem_toFinset.2 hw, hWw, hw0⟩) (h0 ▸ Finset.notMem_empty w)
  refine ⟨T'.inf' hne fun w => ‖W w‖ / ‖w‖, (Finset.lt_inf'_iff hne).2 fun w hw => ?_,
    fun w hw => ?_⟩
  · obtain ⟨-, h1, h2⟩ := Finset.mem_filter.1 hw
    exact div_pos ((norm_nonneg _).lt_of_ne' h1) ((norm_nonneg _).lt_of_ne' h2)
  by_cases hWw : ‖W w‖ = 0
  · exact Or.inl hWw
  by_cases hw0 : ‖w‖ = 0
  · exact Or.inr (by rw [hw0, mul_zero]; exact norm_nonneg _)
  refine Or.inr ?_
  have hmem : w ∈ T' := Finset.mem_filter.2 ⟨hT.mem_toFinset.2 hw, hWw, hw0⟩
  have := T'.inf'_le (fun w => ‖W w‖ / ‖w‖) hmem
  rwa [le_div_iff₀ ((norm_nonneg _).lt_of_ne' hw0)] at this

/-- **Translates of a finite set by the multiples of a vector.** If every element of `Φ` is
`α + k δ` with `α` in a finite set `Φ₀` and `k ∈ ℤ`, and `W δ ≠ 0`, then `W` is bounded below on
`Φ` away from its zeros: `‖W(α + k δ)‖ ≥ |k| ‖W δ‖ - ‖W α‖` grows like `‖α + k δ‖`, and the
`α + k δ` with `|k|` bounded form a finite set. -/
theorem isBoundedBelowOn_of_subset_translates {Φ₀ : Set U} (hΦ₀ : Φ₀.Finite) {δ : U}
    (hΦ : Φ ⊆ {w | ∃ α ∈ Φ₀, ∃ k : ℤ, w = α + (k : ℝ) • δ}) {W : U →L[ℝ] E}
    (hδ : ‖W δ‖ ≠ 0) : IsBoundedBelowOn Φ W := by
  set d := ‖W δ‖
  have hd : 0 < d := (norm_nonneg _).lt_of_ne' hδ
  have hD : 0 < ‖δ‖ := by
    refine (norm_nonneg _).lt_of_ne' fun h0 => hδ ?_
    exact le_antisymm ((W.le_opNorm δ).trans (by rw [h0, mul_zero])) (norm_nonneg _)
  obtain ⟨A, hA⟩ := (hΦ₀.image fun α => ‖α‖).bddAbove
  obtain ⟨B, hB⟩ := (hΦ₀.image fun α => ‖W α‖).bddAbove
  have hA' : ∀ α ∈ Φ₀, ‖α‖ ≤ A := fun α hα => hA ⟨α, hα, rfl⟩
  have hB' : ∀ α ∈ Φ₀, ‖W α‖ ≤ B := fun α hα => hB ⟨α, hα, rfl⟩
  set A' := max A 0
  set K : ℕ := ⌈2 * B / d⌉₊ + 1
  set c₁ := d / (2 * (A' + ‖δ‖))
  have hc₁ : 0 < c₁ := div_pos hd (by positivity)
  set T := (fun p : U × ℤ => p.1 + (p.2 : ℝ) • δ) '' (Φ₀ ×ˢ Set.Ioo (-(K : ℤ)) K)
  have hT : T.Finite := (hΦ₀.prod (Set.finite_Ioo _ _)).image _
  obtain ⟨c₂, hc₂, hc₂T⟩ := exists_pos_forall_mul_norm_le_of_finite hT W
  refine ⟨min c₁ c₂, lt_min hc₁ hc₂, fun w hw => ?_⟩
  obtain ⟨α, hα, k, rfl⟩ := hΦ hw
  by_cases hk : |k| < K
  · rcases hc₂T _ ⟨(α, k), ⟨hα, by rw [Set.mem_Ioo]; constructor <;> cases abs_lt.1 hk <;>
      assumption⟩, rfl⟩ with h | h
    · exact Or.inl h
    · exact Or.inr ((mul_le_mul_of_nonneg_right (min_le_right _ _) (norm_nonneg _)).trans h)
  refine Or.inr ((mul_le_mul_of_nonneg_right (min_le_left _ _) (norm_nonneg _)).trans ?_)
  push Not at hk
  have hkK : (K : ℝ) ≤ |(k : ℝ)| := by rw [← Int.cast_abs]; exact_mod_cast hk
  have hK1 : (1 : ℝ) ≤ |(k : ℝ)| := le_trans (by simp [K]) hkK
  have hKB : 2 * B / d ≤ |(k : ℝ)| := le_trans ((Nat.le_ceil _).trans (by simp [K])) hkK
  have hkB : 2 * B ≤ |(k : ℝ)| * d := by rwa [div_le_iff₀ hd] at hKB
  have hWk : ‖W ((k : ℝ) • δ)‖ = |(k : ℝ)| * d := by
    rw [map_smul, norm_smul, Real.norm_eq_abs]
  have hlow : |(k : ℝ)| * d / 2 ≤ ‖W (α + (k : ℝ) • δ)‖ := by
    have := norm_sub_norm_le (W ((k : ℝ) • δ)) (-W α)
    rw [sub_neg_eq_add, add_comm, ← map_add, norm_neg] at this
    linarith [hB' α hα]
  have hup : ‖α + (k : ℝ) • δ‖ ≤ |(k : ℝ)| * (A' + ‖δ‖) := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, Real.norm_eq_abs]
    have : ‖α‖ ≤ A' := (hA' α hα).trans (le_max_left _ _)
    nlinarith [le_max_right A 0]
  calc c₁ * ‖α + (k : ℝ) • δ‖ ≤ c₁ * (|(k : ℝ)| * (A' + ‖δ‖)) :=
        mul_le_mul_of_nonneg_left hup hc₁.le
    _ = |(k : ℝ)| * d / 2 := by
        have : 0 < A' + ‖δ‖ := by positivity
        simp only [c₁]; field_simp
    _ ≤ _ := hlow

/-- **Continuity at a charge not vanishing on the null vector.** If every element of `Φ` is
`α + k δ` with `α` in a finite set and `k ∈ ℤ`, then `W ↦ N_W(v)` is continuous at every `W`
with `W δ ≠ 0`. For the roots of an affine root system and the null root `δ`, this is the
continuity of the largest seminorm bounded by `|W|` on the roots, wherever `W(δ) ≠ 0`. -/
theorem continuousAt_rootGauge_of_subset_translates {Φ₀ : Set U} (hΦ₀ : Φ₀.Finite) {δ : U}
    (hΦ : Φ ⊆ {w | ∃ α ∈ Φ₀, ∃ k : ℤ, w = α + (k : ℝ) • δ}) {W : U →L[ℝ] E}
    (hδ : ‖W δ‖ ≠ 0) (v : U) :
    ContinuousAt (fun W' : U →L[ℝ] E => rootGauge Φ (fun w => ‖W' w‖) v) W :=
  continuousAt_rootGauge_norm (isBoundedBelowOn_of_subset_translates hΦ₀ hΦ hδ) v

end RootGauge
