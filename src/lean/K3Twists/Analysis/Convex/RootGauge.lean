/-
Copyright (c) 2026 Chris Dare. All rights reserved.
Released under the MIT license.
-/
import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Analysis.Normed.Module.Seminorm.Basic
import Mathlib.LinearAlgebra.Finsupp.LinearCombination

/-!
# The gauge of a weighted set of vectors

Let `V` be a real vector space, `Φ ⊆ V` a set of vectors (the roots of a root system, say) and
`f : V → ℝ` a weight which is nonnegative on `Φ` (for instance `f = ‖W ·‖` for a real linear map
`W` to a normed space). The *root gauge*

`N(v) = inf { ∑ |a_w| f(w) : v = ∑ a_w w, w ∈ Φ }`,

the infimum over the finite decompositions of `v` into elements of `Φ` with real coefficients, is
a seminorm on the span of `Φ`, it is bounded by `f` on `Φ`, and it is the largest such seminorm.
For a finite root system and `f = |W|` it is the polytope norm of the positive roots; for an
affine root system it is the largest seminorm bounded by `|W|` on the real roots and the imaginary
root.

Outside the span of `Φ` there are no decompositions and the infimum of the empty set of reals is
`0` by convention; every statement below that needs a decomposition says `v ∈ span ℝ Φ`.

## Main results

* `RootGauge.rootGauge`: the definition, with `RootGauge.cost` the cost of one decomposition;
* `RootGauge.rootGauge_le_cost`, `RootGauge.rootGauge_le_two`: upper bounds from
  decompositions;
* `RootGauge.le_rootGauge_of_linear`: a real linear form bounded by `f` on `Φ` in absolute
  value is a lower bound; `RootGauge.norm_le_rootGauge`: so is `‖W v‖` when `f = ‖W ·‖`;
* `RootGauge.rootGauge_add_le`, `RootGauge.rootGauge_smul`, `RootGauge.rootGauge_le_weight`:
  the seminorm properties;
* `RootGauge.rootSeminorm`, `RootGauge.isGreatest_rootSeminorm`: when `Φ` spans `V`, the root
  gauge is a seminorm on `V`, and the largest seminorm bounded by `f` on `Φ`.
-/

open Finsupp

namespace RootGauge

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- The cost `∑ |a_w| f(w)` of a decomposition `l` of a vector into the elements of `Φ`. -/
noncomputable def cost (Φ : Set V) (f : V → ℝ) (l : Φ →₀ ℝ) : ℝ :=
  l.sum fun w a => |a| * f w

/-- The costs of the decompositions of `v` into elements of `Φ`. -/
def costs (Φ : Set V) (f : V → ℝ) (v : V) : Set ℝ :=
  {c | ∃ l : Φ →₀ ℝ, linearCombination ℝ ((↑) : Φ → V) l = v ∧ cost Φ f l = c}

/-- The root gauge: the infimum of the costs of the decompositions of `v` into elements of
`Φ`, each element `w` weighted by `f w`. -/
noncomputable def rootGauge (Φ : Set V) (f : V → ℝ) (v : V) : ℝ :=
  sInf (costs Φ f v)

variable {Φ : Set V} {f : V → ℝ}

omit [AddCommGroup V] [Module ℝ V] in

theorem cost_nonneg (hf : ∀ w ∈ Φ, 0 ≤ f w) (l : Φ →₀ ℝ) : 0 ≤ cost Φ f l :=
  Finset.sum_nonneg fun w _ => mul_nonneg (abs_nonneg _) (hf w w.2)

theorem bddBelow_costs (hf : ∀ w ∈ Φ, 0 ≤ f w) (v : V) : BddBelow (costs Φ f v) :=
  ⟨0, by rintro c ⟨l, -, rfl⟩; exact cost_nonneg hf l⟩

theorem costs_nonempty {v : V} (hv : v ∈ Submodule.span ℝ Φ) : (costs Φ f v).Nonempty := by
  obtain ⟨l, hl⟩ := (mem_span_iff_linearCombination ℝ Φ v).1 hv
  exact ⟨_, l, hl, rfl⟩

theorem rootGauge_nonneg (hf : ∀ w ∈ Φ, 0 ≤ f w) (v : V) : 0 ≤ rootGauge Φ f v := by
  rcases (costs Φ f v).eq_empty_or_nonempty with h | h
  · simp [rootGauge, h]
  · exact le_csInf h fun c ⟨l, _, hc⟩ => hc ▸ cost_nonneg hf l

/-- A decomposition bounds the root gauge above by its cost. -/
theorem rootGauge_le_cost (hf : ∀ w ∈ Φ, 0 ≤ f w) {v : V} (l : Φ →₀ ℝ)
    (hl : linearCombination ℝ ((↑) : Φ → V) l = v) : rootGauge Φ f v ≤ cost Φ f l :=
  csInf_le (bddBelow_costs hf v) ⟨l, hl, rfl⟩

/-- A lower bound for the costs of all decompositions bounds the root gauge below. -/
theorem le_rootGauge {v : V} (hv : v ∈ Submodule.span ℝ Φ) {b : ℝ}
    (h : ∀ l : Φ →₀ ℝ, linearCombination ℝ ((↑) : Φ → V) l = v → b ≤ cost Φ f l) :
    b ≤ rootGauge Φ f v :=
  le_csInf (costs_nonempty hv) fun _ ⟨l, hl, hc⟩ => hc ▸ h l hl

omit [AddCommGroup V] [Module ℝ V] in
theorem cost_single (w : Φ) (a : ℝ) : cost Φ f (single w a) = |a| * f w := by
  simp [cost, sum_single_index]

omit [AddCommGroup V] [Module ℝ V] in
theorem cost_add_le (hf : ∀ w ∈ Φ, 0 ≤ f w) (l₁ l₂ : Φ →₀ ℝ) :
    cost Φ f (l₁ + l₂) ≤ cost Φ f l₁ + cost Φ f l₂ := by
  classical
  have hz : ∀ w ∈ l₁.support ∪ l₂.support, |(0 : ℝ)| * f w = 0 := by simp
  unfold cost
  rw [sum_of_support_subset _ support_add _ hz,
    sum_of_support_subset _ Finset.subset_union_left _ hz,
    sum_of_support_subset _ Finset.subset_union_right _ hz, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun w _ => ?_
  rw [Finsupp.add_apply, ← add_mul]
  exact mul_le_mul_of_nonneg_right (abs_add_le _ _) (hf w w.2)

omit [AddCommGroup V] [Module ℝ V] in
theorem cost_smul (c : ℝ) (l : Φ →₀ ℝ) : cost Φ f (c • l) = |c| * cost Φ f l := by
  unfold cost
  rw [sum_smul_index' (fun w => by simp), Finsupp.sum, Finsupp.sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [smul_eq_mul, abs_mul, mul_assoc]

/-- The upper bound from a decomposition into two elements of `Φ`. -/
theorem rootGauge_le_two (hf : ∀ w ∈ Φ, 0 ≤ f w) {w₁ w₂ : V} (h₁ : w₁ ∈ Φ) (h₂ : w₂ ∈ Φ)
    (a₁ a₂ : ℝ) : rootGauge Φ f (a₁ • w₁ + a₂ • w₂) ≤ |a₁| * f w₁ + |a₂| * f w₂ := by
  refine (rootGauge_le_cost hf (single ⟨w₁, h₁⟩ a₁ + single ⟨w₂, h₂⟩ a₂) ?_).trans ?_
  · simp [linearCombination_single]
  · refine (cost_add_le hf _ _).trans ?_
    rw [cost_single, cost_single]

/-- The root gauge is bounded by the weight on `Φ`. -/
theorem rootGauge_le_weight (hf : ∀ w ∈ Φ, 0 ≤ f w) {w : V} (hw : w ∈ Φ) :
    rootGauge Φ f w ≤ f w := by
  refine (rootGauge_le_cost hf (single ⟨w, hw⟩ 1) (by simp)).trans ?_
  rw [cost_single, abs_one, one_mul]

/-- A real linear form whose absolute value is bounded by `f` on `Φ` bounds the root gauge
below on the span of `Φ`. -/
theorem le_rootGauge_of_linear {v : V} (hv : v ∈ Submodule.span ℝ Φ) (ξ : V →ₗ[ℝ] ℝ)
    (hξ : ∀ w ∈ Φ, |ξ w| ≤ f w) : ξ v ≤ rootGauge Φ f v := by
  refine le_rootGauge hv fun l hl => ?_
  rw [← hl, linearCombination_apply, Finsupp.sum, map_sum]
  refine Finset.sum_le_sum fun w _ => ?_
  rw [map_smul, smul_eq_mul]
  exact (le_abs_self _).trans ((abs_mul _ _).le.trans
    (mul_le_mul_of_nonneg_left (hξ w w.2) (abs_nonneg _)))

/-- A seminorm bounded by `f` on `Φ` is bounded by the root gauge on the span of `Φ`. -/
theorem le_rootGauge_of_seminorm {v : V} (hv : v ∈ Submodule.span ℝ Φ) (p : Seminorm ℝ V)
    (hp : ∀ w ∈ Φ, p w ≤ f w) : p v ≤ rootGauge Φ f v := by
  refine le_rootGauge hv fun l hl => ?_
  rw [← hl, linearCombination_apply]
  rw [Finsupp.sum]
  refine (Finset.le_sum_of_subadditive p (map_zero p).le (map_add_le_add p) _ _).trans
    (Finset.sum_le_sum fun w _ => ?_)
  rw [map_smul_eq_mul, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (hp w w.2) (abs_nonneg _)

/-- For the weight `‖W ·‖` of a real linear map to a normed space, `‖W v‖` bounds the root gauge
below on the span of `Φ`. -/
theorem norm_le_rootGauge {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    (W : V →ₗ[ℝ] E) {v : V} (hv : v ∈ Submodule.span ℝ Φ) :
    ‖W v‖ ≤ rootGauge Φ (fun w => ‖W w‖) v := by
  refine le_rootGauge hv fun l hl => ?_
  rw [← hl, linearCombination_apply, Finsupp.sum, map_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun w _ => ?_)
  rw [map_smul, norm_smul, Real.norm_eq_abs]

theorem rootGauge_add_le (hf : ∀ w ∈ Φ, 0 ≤ f w) {u v : V} (hu : u ∈ Submodule.span ℝ Φ)
    (hv : v ∈ Submodule.span ℝ Φ) :
    rootGauge Φ f (u + v) ≤ rootGauge Φ f u + rootGauge Φ f v := by
  have key : ∀ l₁ l₂ : Φ →₀ ℝ, linearCombination ℝ ((↑) : Φ → V) l₁ = u →
      linearCombination ℝ ((↑) : Φ → V) l₂ = v →
      rootGauge Φ f (u + v) ≤ cost Φ f l₁ + cost Φ f l₂ := fun l₁ l₂ h₁ h₂ =>
    (rootGauge_le_cost hf (l₁ + l₂) (by rw [map_add, h₁, h₂])).trans (cost_add_le hf l₁ l₂)
  have : rootGauge Φ f (u + v) - rootGauge Φ f v ≤ rootGauge Φ f u :=
    le_rootGauge hu fun l₁ h₁ => by
      have : rootGauge Φ f (u + v) - cost Φ f l₁ ≤ rootGauge Φ f v :=
        le_rootGauge hv fun l₂ h₂ => by linarith [key l₁ l₂ h₁ h₂]
      linarith
  linarith

theorem rootGauge_smul_le (hf : ∀ w ∈ Φ, 0 ≤ f w) (c : ℝ) {v : V}
    (hv : v ∈ Submodule.span ℝ Φ) : rootGauge Φ f (c • v) ≤ |c| * rootGauge Φ f v := by
  rcases eq_or_ne c 0 with rfl | hc
  · refine (rootGauge_le_cost hf 0 (by simp)).trans ?_
    simp [cost]
  have hc' : 0 < |c| := abs_pos.2 hc
  have : rootGauge Φ f (c • v) / |c| ≤ rootGauge Φ f v :=
    le_rootGauge hv fun l hl => by
      rw [div_le_iff₀ hc', mul_comm, ← cost_smul]
      exact rootGauge_le_cost hf (c • l) (by rw [map_smul, hl])
  rwa [div_le_iff₀ hc', mul_comm] at this

/-- The root gauge is absolutely homogeneous on the span of `Φ`. -/
theorem rootGauge_smul (hf : ∀ w ∈ Φ, 0 ≤ f w) (c : ℝ) {v : V}
    (hv : v ∈ Submodule.span ℝ Φ) : rootGauge Φ f (c • v) = |c| * rootGauge Φ f v := by
  rcases eq_or_ne c 0 with rfl | hc
  · have h := rootGauge_smul_le hf 0 hv
    rw [zero_smul, abs_zero, zero_mul] at h
    rw [zero_smul, abs_zero, zero_mul]
    exact le_antisymm h (rootGauge_nonneg hf 0)
  refine le_antisymm (rootGauge_smul_le hf c hv) ?_
  have h := rootGauge_smul_le hf c⁻¹ (Submodule.smul_mem _ c hv)
  rw [smul_smul, inv_mul_cancel₀ hc, one_smul, abs_inv] at h
  rwa [le_inv_mul_iff₀ (abs_pos.2 hc)] at h

theorem rootGauge_neg (hf : ∀ w ∈ Φ, 0 ≤ f w) {v : V} (hv : v ∈ Submodule.span ℝ Φ) :
    rootGauge Φ f (-v) = rootGauge Φ f v := by
  simpa using rootGauge_smul hf (-1) hv

/-- When `Φ` spans `V`, the root gauge is a seminorm on `V`. -/
noncomputable def rootSeminorm (hf : ∀ w ∈ Φ, 0 ≤ f w) (hΦ : Submodule.span ℝ Φ = ⊤) :
    Seminorm ℝ V where
  toFun := rootGauge Φ f
  map_zero' := by
    simpa using le_antisymm (rootGauge_le_cost hf 0 (by simp) |>.trans (by simp [cost]))
      (rootGauge_nonneg hf (0 : V))
  add_le' u v := rootGauge_add_le hf (hΦ ▸ Submodule.mem_top) (hΦ ▸ Submodule.mem_top)
  neg' v := rootGauge_neg hf (hΦ ▸ Submodule.mem_top)
  smul' c v := by
    rw [rootGauge_smul hf c (hΦ ▸ Submodule.mem_top), Real.norm_eq_abs]

@[simp]
theorem rootSeminorm_apply (hf : ∀ w ∈ Φ, 0 ≤ f w) (hΦ : Submodule.span ℝ Φ = ⊤) (v : V) :
    rootSeminorm hf hΦ v = rootGauge Φ f v := rfl

/-- When `Φ` spans `V`, the root gauge is the largest seminorm on `V` bounded by `f` on `Φ`. -/
theorem isGreatest_rootSeminorm (hf : ∀ w ∈ Φ, 0 ≤ f w) (hΦ : Submodule.span ℝ Φ = ⊤) :
    IsGreatest {p : Seminorm ℝ V | ∀ w ∈ Φ, p w ≤ f w} (rootSeminorm hf hΦ) :=
  ⟨fun _ hw => rootGauge_le_weight hf hw,
    fun p hp _ => le_rootGauge_of_seminorm (hΦ ▸ Submodule.mem_top) p hp⟩

end RootGauge
