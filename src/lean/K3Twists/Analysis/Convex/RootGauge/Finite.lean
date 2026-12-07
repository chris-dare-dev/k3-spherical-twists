/-
Copyright (c) 2026 Chris Dare. All rights reserved.
Released under the MIT license.
-/
import Mathlib.Data.Set.Finite.Lemmas
import Mathlib.LinearAlgebra.LinearIndependent.Defs
import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
import Mathlib.Topology.Order.Lattice
import K3Twists.Analysis.Convex.RootGauge

/-!
# The root gauge of a finite set: the minimum is attained and depends continuously on the weights

Let `Φ` be a set of vectors of a real vector space and `f ≥ 0` a weight on `Φ`. The root gauge
`N(v) = inf { ∑ |a_w| f(w) : v = ∑ a_w w }` of `Analysis/Convex/RootGauge.lean` is an infimum over
all decompositions of `v`. This file shows that the decompositions with linearly independent
support suffice, and draws the consequences for a finite set `Φ`.

* `RootGauge.exists_linearIndepOn_cost_le`: every decomposition can be replaced by one with
  linearly independent support inside the old support and with cost at most the old cost. The
  proof moves along a linear relation among the vectors of the support, in the direction in
  which the cost does not increase, until a coefficient vanishes. The cost is linear along that
  segment because no coefficient changes sign on it.
* `RootGauge.finite_indepDecomps`: for finite `Φ` there are finitely many decompositions with
  linearly independent support, one at most for each subset of `Φ`.
* `RootGauge.exists_mem_indepDecomps_cost_eq`: for finite `Φ` and `v` in the span of `Φ` the
  infimum is a minimum, attained at a decomposition with linearly independent support.
* `RootGauge.continuous_rootGauge`: for finite `Φ` the root gauge of `v` is continuous in the
  weights. In particular `W ↦ N_W(v)` with the weights `‖W ·‖` is continuous on the whole space of
  continuous linear maps `W` (`RootGauge.continuous_rootGauge_norm`), also where `W` vanishes on
  elements of `Φ`: the decompositions with linearly independent support do not depend on `W`,
  and `N_W(v)` is the least of finitely many costs, each continuous in `W`.

For the positive roots of a finite root system and `W` the central charge, this is the polytope
norm of the roots, a minimum continuous in the charge.
-/

open Finsupp

namespace RootGauge

variable {V : Type*} [AddCommGroup V] [Module ℝ V] {Φ : Set V} {f : V → ℝ}

/-- `1` for a positive real number and `-1` otherwise: the sign of a nonzero coefficient. -/
noncomputable def coeffSign (a : ℝ) : ℝ := if 0 < a then 1 else -1

theorem coeffSign_mul_self (a : ℝ) : coeffSign a * a = |a| := by
  unfold coeffSign
  split_ifs with h
  · rw [one_mul, abs_of_pos h]
  · rw [abs_of_nonpos (not_lt.1 h)]; ring

theorem abs_coeffSign (a : ℝ) : |coeffSign a| = 1 := by
  unfold coeffSign; split_ifs <;> simp

/-- Along a segment on which `a - t b` keeps the sign of `a`, its absolute value is linear. -/
theorem abs_sub_mul_eq {a b t : ℝ} (ht : 0 ≤ t)
    (h : 0 < coeffSign a * b → t * (coeffSign a * b) ≤ |a|) :
    |a - t * b| = |a| - t * (coeffSign a * b) := by
  have hnn : 0 ≤ coeffSign a * (a - t * b) := by
    rw [mul_sub, coeffSign_mul_self, mul_left_comm]
    rcases le_or_gt (coeffSign a * b) 0 with hb | hb
    · nlinarith [abs_nonneg a]
    · linarith [h hb]
  rw [← one_mul |a - t * b|, ← abs_coeffSign a, ← abs_mul, abs_of_nonneg hnn, mul_sub,
    coeffSign_mul_self, mul_left_comm]

omit [AddCommGroup V] [Module ℝ V] in
/-- The cost of a decomposition, as a sum over a finite set containing its support. -/
theorem cost_eq_sum {l : Φ →₀ ℝ} {s : Finset Φ} (hs : l.support ⊆ s) :
    cost Φ f l = ∑ w ∈ s, |l w| * f w :=
  sum_of_support_subset l hs _ fun _ _ => by simp

/-- **One step of the reduction.** Let `ν` be a linear relation among the vectors of the support
of `l`, oriented so that the cost does not increase along `l - t ν` and so that some coefficient
of `l` moves towards `0`. Then for the first `t ≥ 0` at which a coefficient vanishes, `l - t ν`
is a decomposition of the same vector with smaller support and cost at most that of `l`. -/
theorem exists_step (l ν : Φ →₀ ℝ)
    (hν : linearCombination ℝ ((↑) : Φ → V) ν = 0) (hsupp : ν.support ⊆ l.support)
    (hslope : 0 ≤ ∑ w ∈ l.support, coeffSign (l w) * ν w * f w)
    (hpos : ∃ w ∈ l.support, 0 < coeffSign (l w) * ν w) :
    ∃ l' : Φ →₀ ℝ, linearCombination ℝ ((↑) : Φ → V) l' = linearCombination ℝ (↑) l ∧
      l'.support ⊂ l.support ∧ cost Φ f l' ≤ cost Φ f l := by
  classical
  set A := l.support.filter fun w => 0 < coeffSign (l w) * ν w
  have hA : A.Nonempty := by
    obtain ⟨w, hw, hw'⟩ := hpos
    exact ⟨w, Finset.mem_filter.2 ⟨hw, hw'⟩⟩
  obtain ⟨w₀, hw₀, hmin⟩ := A.exists_min_image (fun w => |l w| / (coeffSign (l w) * ν w)) hA
  set t := |l w₀| / (coeffSign (l w₀) * ν w₀)
  have hw₀' := (Finset.mem_filter.1 hw₀).2
  have ht : 0 ≤ t := div_nonneg (abs_nonneg _) hw₀'.le
  have hseg : ∀ w ∈ l.support, |l w - t * ν w| = |l w| - t * (coeffSign (l w) * ν w) :=
    fun w hw => abs_sub_mul_eq ht fun hpos' => by
      have := hmin w (Finset.mem_filter.2 ⟨hw, hpos'⟩)
      rwa [le_div_iff₀ hpos'] at this
  have hsub : (l - t • ν).support ⊆ l.support := by
    refine support_sub.trans (Finset.union_subset le_rfl ((support_smul).trans hsupp))
  refine ⟨l - t • ν, by rw [map_sub, map_smul, hν, smul_zero, sub_zero], ?_, ?_⟩
  · refine (Finset.ssubset_iff_of_subset hsub).2 ⟨w₀, (Finset.mem_filter.1 hw₀).1, ?_⟩
    rw [mem_support_iff, not_not, Finsupp.sub_apply, Finsupp.smul_apply, smul_eq_mul]
    have h0 := hseg w₀ (Finset.mem_filter.1 hw₀).1
    rw [div_mul_cancel₀ _ hw₀'.ne', sub_self, abs_eq_zero] at h0
    exact h0
  · rw [cost_eq_sum hsub, cost_eq_sum le_rfl]
    have : ∑ w ∈ l.support, |(l - t • ν) w| * f w =
        ∑ w ∈ l.support, |l w| * f w - t * ∑ w ∈ l.support, coeffSign (l w) * ν w * f w := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun w hw => ?_
      rw [Finsupp.sub_apply, Finsupp.smul_apply, smul_eq_mul, hseg w hw]
      ring
    rw [this]
    linarith [mul_nonneg ht hslope]

omit [AddCommGroup V] [Module ℝ V] in
/-- If the slope `∑ sign(l_w) ν_w f(w)` is positive, some coefficient of `l` moves towards `0`
along `l - t ν`. -/
theorem exists_pos_of_slope_pos (hf : ∀ w ∈ Φ, 0 ≤ f w) {l ν : Φ →₀ ℝ}
    (h : 0 < ∑ w ∈ l.support, coeffSign (l w) * ν w * f w) :
    ∃ w ∈ l.support, 0 < coeffSign (l w) * ν w := by
  by_contra hne
  push Not at hne
  exact h.not_ge (Finset.sum_nonpos fun w hw =>
    mul_nonpos_of_nonpos_of_nonneg (hne w hw) (hf w w.2))

/-- **Reduction to linearly independent support.** Every decomposition of a vector into
elements of `Φ` can be replaced by one whose support is linearly independent, contained in the
old support, and whose cost is at most the old cost. -/
theorem exists_linearIndepOn_cost_le (hf : ∀ w ∈ Φ, 0 ≤ f w) (l : Φ →₀ ℝ) :
    ∃ l' : Φ →₀ ℝ, linearCombination ℝ ((↑) : Φ → V) l' = linearCombination ℝ (↑) l ∧
      l'.support ⊆ l.support ∧ LinearIndepOn ℝ ((↑) : Φ → V) (l'.support : Set Φ) ∧
      cost Φ f l' ≤ cost Φ f l := by
  classical
  induction hn : l.support.card using Nat.strong_induction_on generalizing l with
  | _ n ih =>
  by_cases hind : LinearIndepOn ℝ ((↑) : Φ → V) (l.support : Set Φ)
  · exact ⟨l, rfl, le_rfl, hind, le_rfl⟩
  rw [linearIndepOn_iff] at hind
  push Not at hind
  obtain ⟨μ, hμs, hμ, hμ0⟩ := hind
  have hμsupp : μ.support ⊆ l.support := fun w hw => (mem_supported _ _).1 hμs hw
  set S : (Φ →₀ ℝ) → ℝ := fun ν => ∑ w ∈ l.support, coeffSign (l w) * ν w * f w
  have hSneg : S (-μ) = -S μ := by
    simp only [S, ← Finset.sum_neg_distrib, Finsupp.neg_apply]
    exact Finset.sum_congr rfl fun _ _ => by ring
  obtain ⟨ν, hν, hνsupp, hslope, hpos⟩ : ∃ ν : Φ →₀ ℝ,
      linearCombination ℝ ((↑) : Φ → V) ν = 0 ∧ ν.support ⊆ l.support ∧ 0 ≤ S ν ∧
        ∃ w ∈ l.support, 0 < coeffSign (l w) * ν w := by
    have hnegμ : linearCombination ℝ ((↑) : Φ → V) (-μ) = 0 := by rw [map_neg, hμ, neg_zero]
    rcases lt_trichotomy (S μ) 0 with h | h | h
    · refine ⟨-μ, hnegμ, by rwa [support_neg], by rw [hSneg]; linarith, ?_⟩
      exact exists_pos_of_slope_pos hf (show 0 < S (-μ) by rw [hSneg]; linarith)
    · obtain ⟨w, hw⟩ := Finsupp.ne_iff.1 hμ0
      have hwl : w ∈ l.support := hμsupp (mem_support_iff.2 hw)
      have hne : coeffSign (l w) * μ w ≠ 0 :=
        mul_ne_zero (fun h0 => by simpa [h0] using abs_coeffSign (l w)) hw
      rcases hne.lt_or_gt with hlt | hgt
      · refine ⟨-μ, hnegμ, by rwa [support_neg], by rw [hSneg, h, neg_zero], w, hwl, ?_⟩
        rw [Finsupp.neg_apply, mul_neg]; linarith
      · exact ⟨μ, hμ, hμsupp, h.ge, w, hwl, hgt⟩
    · exact ⟨μ, hμ, hμsupp, h.le, exists_pos_of_slope_pos hf h⟩
  obtain ⟨l₁, hl₁, hss, hc₁⟩ := exists_step l ν hν hνsupp hslope hpos
  obtain ⟨l₂, hl₂, hs₂, hind₂, hc₂⟩ :=
    ih _ (hn ▸ Finset.card_lt_card hss) l₁ rfl
  exact ⟨l₂, hl₂.trans hl₁, hs₂.trans hss.subset, hind₂, hc₂.trans hc₁⟩

/-- The decompositions of `v` into elements of `Φ` with linearly independent support. -/
def indepDecomps (Φ : Set V) (v : V) : Set (Φ →₀ ℝ) :=
  {l | linearCombination ℝ ((↑) : Φ → V) l = v ∧
    LinearIndepOn ℝ ((↑) : Φ → V) (l.support : Set Φ)}

/-- A decomposition with linearly independent support is determined by its support. -/
theorem eq_of_mem_indepDecomps {v : V} {l l' : Φ →₀ ℝ} (hl : l ∈ indepDecomps Φ v)
    (hl' : l' ∈ indepDecomps Φ v) (h : l.support = l'.support) : l = l' := by
  classical
  have hsub : l - l' ∈ supported ℝ ℝ (l.support : Set Φ) := by
    rw [mem_supported]
    refine fun w hw => ?_
    have := support_sub hw
    rw [← h, Finset.union_self] at this
    exact this
  refine sub_eq_zero.1 (linearIndepOn_iff.1 hl.2 _ hsub ?_)
  rw [map_sub, hl.1, hl'.1, sub_self]

/-- **Finitely many decompositions with linearly independent support.** -/
theorem finite_indepDecomps [Finite Φ] (v : V) : (indepDecomps Φ v).Finite := by
  have hinj : Set.InjOn Finsupp.support (indepDecomps Φ v) :=
    fun _ hl _ hl' h => eq_of_mem_indepDecomps hl hl' h
  have := Fintype.ofFinite Φ
  exact Set.Finite.of_finite_image (Set.toFinite _) hinj

theorem indepDecomps_nonempty (hf : ∀ w ∈ Φ, 0 ≤ f w) {v : V} (hv : v ∈ Submodule.span ℝ Φ) :
    (indepDecomps Φ v).Nonempty := by
  obtain ⟨c, l, hl, -⟩ := costs_nonempty (f := f) hv
  obtain ⟨l', hl', -, hind, -⟩ := exists_linearIndepOn_cost_le hf l
  exact ⟨l', hl'.trans hl, hind⟩

/-- **The minimum is attained.** For finite `Φ` and `v` in the span of `Φ`, the root gauge of `v`
is the cost of a decomposition of `v` with linearly independent support. -/
theorem exists_mem_indepDecomps_cost_eq [Finite Φ] (hf : ∀ w ∈ Φ, 0 ≤ f w) {v : V}
    (hv : v ∈ Submodule.span ℝ Φ) :
    ∃ l ∈ indepDecomps Φ v, cost Φ f l = rootGauge Φ f v := by
  obtain ⟨l₀, hl₀, hmin⟩ := Set.exists_min_image _ (cost Φ f) (finite_indepDecomps v)
    (indepDecomps_nonempty hf hv)
  refine ⟨l₀, hl₀, le_antisymm ?_ (rootGauge_le_cost hf l₀ hl₀.1)⟩
  refine le_rootGauge hv fun l hl => ?_
  obtain ⟨l', hl', -, hind, hc⟩ := exists_linearIndepOn_cost_le hf l
  exact (hmin l' ⟨hl'.trans hl, hind⟩).trans hc

/-- For finite `Φ`, the root gauge of `v` is the least cost of the finitely many decompositions
of `v` with linearly independent support. -/
theorem rootGauge_eq_inf' [Finite Φ] (hf : ∀ w ∈ Φ, 0 ≤ f w) {v : V}
    (hv : v ∈ Submodule.span ℝ Φ) :
    rootGauge Φ f v = (finite_indepDecomps v).toFinset.inf'
      (by simpa using indepDecomps_nonempty hf hv) (cost Φ f) := by
  obtain ⟨l₀, hl₀, hc⟩ := exists_mem_indepDecomps_cost_eq hf hv
  refine le_antisymm (Finset.le_inf' _ _ fun l hl => ?_) ?_
  · exact rootGauge_le_cost hf l ((Set.Finite.mem_toFinset _).1 hl).1
  · exact hc ▸ Finset.inf'_le _ ((Set.Finite.mem_toFinset _).2 hl₀)

/-- **Continuity in the weights.** For finite `Φ`, a vector `v` in the span of `Φ` and weights
`f x` depending on a parameter `x`, nonnegative on `Φ` and continuous in `x` at each element of
`Φ`, the root gauge `x ↦ N_{f x}(v)` is continuous. -/
theorem continuous_rootGauge [Finite Φ] {X : Type*} [TopologicalSpace X] {f : X → V → ℝ}
    (hf : ∀ x, ∀ w ∈ Φ, 0 ≤ f x w) (hc : ∀ w ∈ Φ, Continuous fun x => f x w) {v : V}
    (hv : v ∈ Submodule.span ℝ Φ) : Continuous fun x => rootGauge Φ (f x) v := by
  have hne : (finite_indepDecomps (Φ := Φ) v).toFinset.Nonempty := by
    obtain ⟨l, hl⟩ := indepDecomps_nonempty (f := fun _ => (0 : ℝ)) (fun _ _ => le_rfl) hv
    exact ⟨l, (Set.Finite.mem_toFinset _).2 hl⟩
  have : (fun x => rootGauge Φ (f x) v) =
      fun x => (finite_indepDecomps v).toFinset.inf' hne fun l => cost Φ (f x) l := by
    funext x
    exact rootGauge_eq_inf' (hf x) hv
  rw [this]
  refine Continuous.finset_inf'_apply hne fun l _ => ?_
  simp only [cost, Finsupp.sum]
  exact continuous_finsetSum _ fun w _ => continuous_const.mul (hc w w.2)

/-- **The polytope norm is continuous in the charge.** For a finite set `Φ` of vectors of a real
vector space `V`, a normed space `E` and `v` in the span of `Φ`, the map `W ↦ N_W(v)` from the
continuous real linear maps `V → E`, with the weights `‖W ·‖`, is continuous everywhere, also at
maps vanishing on elements of `Φ`. -/
theorem continuous_rootGauge_norm {U : Type*} [SeminormedAddCommGroup U] [NormedSpace ℝ U]
    {Ψ : Set U} [Finite Ψ] {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E] {v : U}
    (hv : v ∈ Submodule.span ℝ Ψ) :
    Continuous fun W : U →L[ℝ] E => rootGauge Ψ (fun w => ‖W w‖) v :=
  continuous_rootGauge (fun _ _ _ => norm_nonneg _)
    (fun _ _ => (continuous_id.clm_apply continuous_const).norm) hv

end RootGauge
