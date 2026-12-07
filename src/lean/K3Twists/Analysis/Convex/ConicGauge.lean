/-
Copyright (c) 2026 Chris Dare. All rights reserved.
Released under the MIT license.
-/
import Mathlib.Analysis.Normed.Module.Seminorm.Basic
import Mathlib.Order.ConditionallyCompleteLattice.Basic

/-!
# The largest seminorm bounded by a weight on a generating set

Let `V` be a real vector space, `S ⊆ V` a symmetric set (`-S = S`) and `f : V → ℝ` a
non-negative weight with `f (-w) = f w` on `S`, such that every vector is a non-negative
combination of elements of `S`. Put

`N(v) = inf { ∑ᵢ aᵢ f(wᵢ) : v = ∑ᵢ aᵢ wᵢ, aᵢ ≥ 0, wᵢ ∈ S }`,

the infimum over finite decompositions. Then `N` is a seminorm (`ConicGauge.Data.gauge`),
it satisfies `N ≤ f` on `S`, and it is the largest seminorm with this property
(`ConicGauge.Data.le_gauge`).

A decomposition is a list of pairs `(aᵢ, wᵢ)`; concatenating, rescaling and negating lists give
the triangle inequality and homogeneity.

## Main definitions

* `ConicGauge.IsDecomp S v l`: the list `l` is a decomposition of `v` over `S`.
* `ConicGauge.cost f l`: the cost `∑ aᵢ f(wᵢ)` of a decomposition.
* `ConicGauge.Data V`: a symmetric generating set with a weight.
* `ConicGauge.Data.gauge`: the seminorm `N`.

## Main statements

* `ConicGauge.Data.gauge_le_weight`: `N(w) ≤ f(w)` for `w ∈ S`.
* `ConicGauge.Data.le_gauge`: every seminorm bounded by `f` on `S` is bounded by `N`.
* `ConicGauge.Data.gauge_le_cost`: `N(v)` is at most the cost of any decomposition of `v`.
-/

open Set

noncomputable section

namespace ConicGauge

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- `l` is a **decomposition** of `v` over `S`: non-negative coefficients, vectors in `S`, and
`∑ aᵢ • wᵢ = v`. -/
def IsDecomp (S : Set V) (v : V) (l : List (ℝ × V)) : Prop :=
  (∀ p ∈ l, 0 ≤ p.1 ∧ p.2 ∈ S) ∧ (l.map fun p => p.1 • p.2).sum = v

/-- The **cost** `∑ aᵢ f(wᵢ)` of a decomposition. -/
def cost (f : V → ℝ) (l : List (ℝ × V)) : ℝ :=
  (l.map fun p => p.1 * f p.2).sum

variable {S : Set V} {f : V → ℝ}

omit [AddCommGroup V] [Module ℝ V] in
theorem cost_nil : cost f ([] : List (ℝ × V)) = 0 := rfl

omit [AddCommGroup V] [Module ℝ V] in
theorem cost_append (l₁ l₂ : List (ℝ × V)) : cost f (l₁ ++ l₂) = cost f l₁ + cost f l₂ := by
  simp [cost, List.map_append, List.sum_append]

theorem cost_nonneg (hf : ∀ w ∈ S, 0 ≤ f w) {v : V} {l : List (ℝ × V)} (hl : IsDecomp S v l) :
    0 ≤ cost f l := by
  unfold cost
  refine List.sum_nonneg fun x hx => ?_
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hx
  exact mul_nonneg (hl.1 p hp).1 (hf _ (hl.1 p hp).2)

theorem isDecomp_nil : IsDecomp S 0 [] := ⟨by simp, by simp⟩

theorem isDecomp_singleton {w : V} (hw : w ∈ S) : IsDecomp S w [(1, w)] :=
  ⟨by simp [hw], by simp⟩

theorem IsDecomp.append {v w : V} {l₁ l₂ : List (ℝ × V)} (h₁ : IsDecomp S v l₁)
    (h₂ : IsDecomp S w l₂) : IsDecomp S (v + w) (l₁ ++ l₂) := by
  refine ⟨fun p hp => ?_, by simp [List.map_append, List.sum_append, h₁.2, h₂.2]⟩
  rcases List.mem_append.mp hp with hp | hp
  · exact h₁.1 p hp
  · exact h₂.1 p hp

/-- Rescaling a decomposition by `t ≥ 0`. -/
def scale (t : ℝ) (l : List (ℝ × V)) : List (ℝ × V) := l.map fun p => (t * p.1, p.2)

theorem IsDecomp.scale {v : V} {l : List (ℝ × V)} (h : IsDecomp S v l) {t : ℝ} (ht : 0 ≤ t) :
    IsDecomp S (t • v) (ConicGauge.scale t l) := by
  refine ⟨fun p hp => ?_, ?_⟩
  · obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
    exact ⟨mul_nonneg ht (h.1 q hq).1, (h.1 q hq).2⟩
  · rw [← h.2, ConicGauge.scale, List.map_map, List.smul_sum, List.map_map]
    congr 1
    refine List.map_congr_left fun p _ => ?_
    simp [mul_smul]

omit [AddCommGroup V] [Module ℝ V] in
theorem cost_scale (t : ℝ) (l : List (ℝ × V)) : cost f (scale t l) = t * cost f l := by
  unfold cost scale
  rw [List.map_map, ← List.sum_map_mul_left]
  congr 1
  refine List.map_congr_left fun p _ => ?_
  simp [mul_assoc]

/-- Negating the vectors of a decomposition. -/
def negate (l : List (ℝ × V)) : List (ℝ × V) := l.map fun p => (p.1, -p.2)

theorem IsDecomp.negate (hS : ∀ w ∈ S, -w ∈ S) {v : V} {l : List (ℝ × V)}
    (h : IsDecomp S v l) : IsDecomp S (-v) (ConicGauge.negate l) := by
  refine ⟨fun p hp => ?_, ?_⟩
  · obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
    exact ⟨(h.1 q hq).1, hS _ (h.1 q hq).2⟩
  · rw [← h.2, ← neg_one_smul ℝ, ConicGauge.negate, List.map_map, List.smul_sum, List.map_map]
    congr 1
    refine List.map_congr_left fun p _ => ?_
    simp

theorem cost_negate (hf : ∀ w ∈ S, f (-w) = f w) {v : V} {l : List (ℝ × V)}
    (h : IsDecomp S v l) : cost f (negate l) = cost f l := by
  unfold cost negate
  rw [List.map_map]
  congr 1
  refine List.map_congr_left fun p hp => ?_
  simp [hf _ (h.1 p hp).2]

/-- A seminorm is bounded on a list with non-negative coefficients by its cost. -/
theorem seminorm_sum_le_cost (p : Seminorm ℝ V) (l : List (ℝ × V)) (hl : ∀ q ∈ l, 0 ≤ q.1) :
    p (l.map fun q => q.1 • q.2).sum ≤ cost p l := by
  induction l with
  | nil => simp [cost]
  | cons q l ih =>
    have hq : 0 ≤ q.1 := hl q (List.mem_cons_self ..)
    have ih' := ih fun r hr => hl r (List.mem_cons_of_mem _ hr)
    simp only [List.map_cons, List.sum_cons, cost] at ih' ⊢
    calc p (q.1 • q.2 + (l.map fun q => q.1 • q.2).sum)
        ≤ p (q.1 • q.2) + p (l.map fun q => q.1 • q.2).sum := map_add_le_add p _ _
      _ ≤ q.1 * p q.2 + (l.map fun q' => q'.1 * p q'.2).sum := by
          rw [map_smul_eq_mul, Real.norm_eq_abs, abs_of_nonneg hq]; exact add_le_add le_rfl ih'

/-- A seminorm is bounded on a decomposition by the sum of its values on the pieces. -/
theorem seminorm_le_cost (p : Seminorm ℝ V) {v : V} {l : List (ℝ × V)} (h : IsDecomp S v l) :
    p v ≤ cost p l := by
  rw [← h.2]; exact seminorm_sum_le_cost p l fun q hq => (h.1 q hq).1

omit [AddCommGroup V] [Module ℝ V] in
theorem cost_const_mul (c : ℝ) (l : List (ℝ × V)) :
    cost (fun w => c * f w) l = c * cost f l := by
  unfold cost
  rw [← List.sum_map_mul_left]
  congr 1
  refine List.map_congr_left fun p _ => ?_
  ring

theorem cost_mono {f g : V → ℝ} (hfg : ∀ w ∈ S, f w ≤ g w) {v : V} {l : List (ℝ × V)}
    (h : IsDecomp S v l) : cost f l ≤ cost g l := by
  unfold cost
  refine List.sum_le_sum ?_
  intro x hx
  exact mul_le_mul_of_nonneg_left (hfg _ (h.1 x hx).2) (h.1 x hx).1

/-- **A symmetric generating set with a weight.** Every vector is a non-negative combination of
elements of `S`, `S` is symmetric and the weight `f` is non-negative and even on `S`. -/
structure Data (V : Type*) [AddCommGroup V] [Module ℝ V] where
  /-- The generating set. -/
  S : Set V
  /-- The weight. -/
  f : V → ℝ
  neg_mem : ∀ w ∈ S, -w ∈ S
  weight_neg : ∀ w ∈ S, f (-w) = f w
  weight_nonneg : ∀ w ∈ S, 0 ≤ f w
  exists_decomp : ∀ v : V, ∃ l, IsDecomp S v l

namespace Data

variable (D : Data V)

/-- The costs of the decompositions of `v`. -/
def costs (v : V) : Set ℝ := cost D.f '' {l | IsDecomp D.S v l}

theorem costs_nonempty (v : V) : (D.costs v).Nonempty := by
  obtain ⟨l, hl⟩ := D.exists_decomp v
  exact ⟨_, l, hl, rfl⟩

theorem costs_bddBelow (v : V) : BddBelow (D.costs v) :=
  ⟨0, by rintro _ ⟨l, hl, rfl⟩; exact cost_nonneg D.weight_nonneg hl⟩

/-- The infimum of the costs, as a function. -/
def gaugeFun (v : V) : ℝ := sInf (D.costs v)

theorem gaugeFun_le_cost {v : V} {l : List (ℝ × V)} (hl : IsDecomp D.S v l) :
    D.gaugeFun v ≤ cost D.f l :=
  csInf_le (D.costs_bddBelow v) ⟨l, hl, rfl⟩

theorem le_gaugeFun {v : V} {c : ℝ} (h : ∀ l, IsDecomp D.S v l → c ≤ cost D.f l) :
    c ≤ D.gaugeFun v :=
  le_csInf (D.costs_nonempty v) (by rintro _ ⟨l, hl, rfl⟩; exact h l hl)

theorem gaugeFun_nonneg (v : V) : 0 ≤ D.gaugeFun v :=
  D.le_gaugeFun fun _ hl => cost_nonneg D.weight_nonneg hl

theorem gaugeFun_zero : D.gaugeFun 0 = 0 :=
  le_antisymm (by simpa [cost_nil] using D.gaugeFun_le_cost isDecomp_nil) (D.gaugeFun_nonneg 0)

theorem gaugeFun_add_le (v w : V) : D.gaugeFun (v + w) ≤ D.gaugeFun v + D.gaugeFun w := by
  have h : ∀ l₁, IsDecomp D.S v l₁ → ∀ l₂, IsDecomp D.S w l₂ →
      D.gaugeFun (v + w) ≤ cost D.f l₁ + cost D.f l₂ := fun l₁ h₁ l₂ h₂ =>
    (cost_append (f := D.f) l₁ l₂) ▸ D.gaugeFun_le_cost (h₁.append h₂)
  have h' : ∀ l₁, IsDecomp D.S v l₁ → D.gaugeFun (v + w) - cost D.f l₁ ≤ D.gaugeFun w :=
    fun l₁ h₁ => D.le_gaugeFun fun l₂ h₂ => by linarith [h l₁ h₁ l₂ h₂]
  have h'' : D.gaugeFun (v + w) - D.gaugeFun w ≤ D.gaugeFun v :=
    D.le_gaugeFun fun l₁ h₁ => by linarith [h' l₁ h₁]
  linarith

theorem gaugeFun_smul_le_of_nonneg {t : ℝ} (ht : 0 ≤ t) (v : V) :
    D.gaugeFun (t • v) ≤ t * D.gaugeFun v := by
  rcases ht.eq_or_lt with rfl | ht
  · simp [D.gaugeFun_zero]
  have h : D.gaugeFun (t • v) / t ≤ D.gaugeFun v := D.le_gaugeFun fun l hl => by
    rw [div_le_iff₀ ht, mul_comm, ← cost_scale]
    exact D.gaugeFun_le_cost (hl.scale ht.le)
  rwa [div_le_iff₀ ht, mul_comm] at h

theorem gaugeFun_neg_le (v : V) : D.gaugeFun (-v) ≤ D.gaugeFun v :=
  D.le_gaugeFun fun _ hl => (cost_negate D.weight_neg hl) ▸ D.gaugeFun_le_cost
    (hl.negate D.neg_mem)

theorem gaugeFun_smul_le (r : ℝ) (v : V) : D.gaugeFun (r • v) ≤ ‖r‖ * D.gaugeFun v := by
  rw [Real.norm_eq_abs]
  rcases le_or_gt 0 r with hr | hr
  · rw [abs_of_nonneg hr]; exact D.gaugeFun_smul_le_of_nonneg hr v
  · have : r • v = |r| • (-v) := by rw [abs_of_neg hr, smul_neg, neg_smul, neg_neg]
    rw [this]
    calc D.gaugeFun (|r| • -v) ≤ |r| * D.gaugeFun (-v) :=
          D.gaugeFun_smul_le_of_nonneg (abs_nonneg r) _
      _ ≤ |r| * D.gaugeFun v := mul_le_mul_of_nonneg_left (D.gaugeFun_neg_le v) (abs_nonneg r)

/-- **The gauge** `N(v) = inf ∑ aᵢ f(wᵢ)` over decompositions `v = ∑ aᵢ wᵢ` over `S`, as a
seminorm. -/
def gauge : Seminorm ℝ V :=
  Seminorm.ofSMulLE D.gaugeFun D.gaugeFun_zero D.gaugeFun_add_le D.gaugeFun_smul_le

theorem gauge_apply (v : V) : D.gauge v = D.gaugeFun v := rfl

/-- `N(v)` is at most the cost of any decomposition of `v`. -/
theorem gauge_le_cost {v : V} {l : List (ℝ × V)} (hl : IsDecomp D.S v l) :
    D.gauge v ≤ cost D.f l :=
  D.gaugeFun_le_cost hl

/-- Some decomposition of `v` costs less than `N(v) + ε`. -/
theorem exists_cost_lt (v : V) {ε : ℝ} (hε : 0 < ε) :
    ∃ l, IsDecomp D.S v l ∧ cost D.f l < D.gauge v + ε := by
  obtain ⟨_, ⟨l, hl, rfl⟩, h⟩ :=
    exists_lt_of_csInf_lt (D.costs_nonempty v) (lt_add_of_pos_right (D.gaugeFun v) hε)
  exact ⟨l, hl, h⟩

/-- A lower bound for the cost of every decomposition of `v` bounds `N(v)`. -/
theorem le_gauge_of_le_cost {v : V} {c : ℝ} (h : ∀ l, IsDecomp D.S v l → c ≤ cost D.f l) :
    c ≤ D.gauge v :=
  D.le_gaugeFun h

/-- `N ≤ f` on `S`. -/
theorem gauge_le_weight {w : V} (hw : w ∈ D.S) : D.gauge w ≤ D.f w := by
  simpa [cost] using D.gauge_le_cost (isDecomp_singleton hw)

/-- **Maximality.** A seminorm bounded by `f` on `S` is bounded by `N`. -/
theorem le_gauge (p : Seminorm ℝ V) (hp : ∀ w ∈ D.S, p w ≤ D.f w) : p ≤ D.gauge := by
  intro v
  refine D.le_gaugeFun fun l hl => (seminorm_le_cost p hl).trans ?_
  exact cost_mono hp hl

/-- `N` is the greatest seminorm bounded by `f` on `S`. -/
theorem isGreatest_gauge :
    IsGreatest {p : Seminorm ℝ V | ∀ w ∈ D.S, p w ≤ D.f w} D.gauge :=
  ⟨fun _ hw => D.gauge_le_weight hw, fun p hp => D.le_gauge p hp⟩

end Data

end ConicGauge

end
