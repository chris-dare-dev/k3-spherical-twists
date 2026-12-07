/-
Copyright (c) 2026 Chris Dare. All rights reserved.
Released under the MIT license.
-/
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Algebra.Order.Group

/-!
# Monotonicity from a local one-sided bound

A continuous real function `f` on an interval `s` such that every point `t` has a left
neighbourhood on which `f ≤ f(t)` is monotone on `s`
(`monotoneOn_of_continuousOn_of_eventually_le`). Given `x < y`, the points `t ∈ [x, y]` with
`f ≤ f(y)` on `[t, y]` form a closed interval `[a, y]`, and the hypothesis at `a` shows `a = x`.
Continuity is needed: the indicator function of `(-∞, 1]` has the local property and is not
monotone.

The mirror statement (`antitoneOn_of_continuousOn_of_eventually_le`) uses right neighbourhoods,
and the two together turn a local bound `f(u) ≤ f(t) + L |u - t|` for `u` near `t` into the same
bound for all `u, t ∈ s` (`le_add_mul_abs_of_continuousOn_of_eventually_le`), and a two-sided
local bound into a global Lipschitz bound (`abs_sub_le_mul_abs_of_continuousOn_of_eventually_le`).

These are the real-analysis steps of the variation estimates for the mass and the extremal phases
of an object along a path of stability conditions, where the local bound comes from the stable
factors of the object at one point of the path.

## Main results

* `monotoneOn_of_continuousOn_of_eventually_le`, `antitoneOn_of_continuousOn_of_eventually_le`.
* `le_add_mul_abs_of_continuousOn_of_eventually_le`: the local bound with a rate `L` is global.
-/

open Set Filter Topology

/-- **A local maximum on the left everywhere gives monotonicity.** If `f` is continuous on the
interval `s` and every `t ∈ s` has a left neighbourhood on which `f ≤ f(t)` (within `s`), then `f`
is monotone on `s`. -/
theorem monotoneOn_of_continuousOn_of_eventually_le {s : Set ℝ} (hs : s.OrdConnected) {f : ℝ → ℝ}
    (hf : ContinuousOn f s) (h : ∀ t ∈ s, ∀ᶠ u in 𝓝[<] t, u ∈ s → f u ≤ f t) :
    MonotoneOn f s := by
  intro x hx y hy hxy
  have hIcc : Icc x y ⊆ s := hs.out hx hy
  set A : Set ℝ := {t | t ∈ Icc x y ∧ ∀ u ∈ Icc t y, f u ≤ f y} with hA
  have hyA : y ∈ A := ⟨⟨hxy, le_rfl⟩, fun u hu ↦ by rw [le_antisymm hu.2 hu.1]⟩
  have hbdd : BddBelow A := ⟨x, fun t ht ↦ ht.1.1⟩
  set a := sInf A with ha
  have hxa : x ≤ a := le_csInf ⟨y, hyA⟩ fun t ht ↦ ht.1.1
  have hay : a ≤ y := csInf_le hbdd hyA
  have hright : ∀ u ∈ Ioc a y, f u ≤ f y := by
    intro u hu
    obtain ⟨t, htA, htu⟩ := exists_lt_of_csInf_lt ⟨y, hyA⟩ hu.1
    exact htA.2 u ⟨htu.le, hu.2⟩
  have hfa : f a ≤ f y := by
    rcases hay.lt_or_eq with hlt | heq
    · have hc : ContinuousWithinAt f (Ioc a y) a :=
        (hf a (hIcc ⟨hxa, hay⟩)).mono fun u hu ↦ hIcc ⟨hxa.trans hu.1.le, hu.2⟩
      rw [continuousWithinAt_Ioc_iff_Ioi hlt] at hc
      refine le_of_tendsto hc ?_
      filter_upwards [Ioc_mem_nhdsGT hlt] with u hu using hright u hu
    · rw [heq]
  have haA : a ∈ A := ⟨⟨hxa, hay⟩, fun u hu ↦ by
    rcases hu.1.lt_or_eq with h1 | h1
    · exact hright u ⟨h1, hu.2⟩
    · rw [← h1]; exact hfa⟩
  rcases hxa.lt_or_eq with hlt | heq
  · exfalso
    obtain ⟨l, hl, hsub⟩ := mem_nhdsLT_iff_exists_Ioo_subset.1 (h a (hIcc ⟨hxa, hay⟩))
    set u := max ((l + a) / 2) x with hu
    have hl' : l < a := hl
    have hla : l < (l + a) / 2 := by linarith
    have hua : u < a := max_lt (by linarith) hlt
    have huA : u ∈ A := ⟨⟨le_max_right _ _, hua.le.trans hay⟩, fun w hw ↦ by
      rcases lt_or_ge w a with hwa | hwa
      · have hwl : l < w := hla.trans_le ((le_max_left _ _).trans hw.1)
        have hws : w ∈ s := hIcc ⟨(le_max_right _ _).trans hw.1, hw.2⟩
        exact (hsub ⟨hwl, hwa⟩ hws).trans hfa
      · exact haA.2 w ⟨hwa, hw.2⟩⟩
    exact absurd (csInf_le hbdd huA) (not_le.2 hua)
  · rw [heq]; exact haA.2 a ⟨le_rfl, hay⟩

/-- **A local maximum on the right everywhere gives antitonicity.** If `f` is continuous on the
interval `s` and every `t ∈ s` has a right neighbourhood on which `f ≤ f(t)` (within `s`), then `f`
is antitone on `s`. -/
theorem antitoneOn_of_continuousOn_of_eventually_le {s : Set ℝ} (hs : s.OrdConnected)
    {f : ℝ → ℝ} (hf : ContinuousOn f s) (h : ∀ t ∈ s, ∀ᶠ u in 𝓝[>] t, u ∈ s → f u ≤ f t) :
    AntitoneOn f s := by
  -- reflect: `g x = f (-x)` on `-s` has the left-hand property
  have hs' : (Neg.neg ⁻¹' s : Set ℝ).OrdConnected := by
    refine ⟨fun x hx y hy z hz ↦ ?_⟩
    exact hs.out hy hx ⟨neg_le_neg hz.2, neg_le_neg hz.1⟩
  have hg : ContinuousOn (fun x ↦ f (-x)) (Neg.neg ⁻¹' s) :=
    hf.comp continuous_neg.continuousOn fun x hx ↦ hx
  have hmono : MonotoneOn (fun x ↦ f (-x)) (Neg.neg ⁻¹' s) := by
    refine monotoneOn_of_continuousOn_of_eventually_le hs' hg fun t ht ↦ ?_
    have hT : Tendsto Neg.neg (𝓝[<] t) (𝓝[>] (-t)) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        ((continuous_neg.tendsto t).mono_left nhdsWithin_le_nhds) ?_
      filter_upwards [self_mem_nhdsWithin] with u hu
      exact neg_lt_neg (show u < t from hu)
    have := hT.eventually (h (-t) ht)
    filter_upwards [this] with u hu hus using hu hus
  intro x hx y hy hxy
  have := hmono (show -y ∈ Neg.neg ⁻¹' s by simpa using hy) (show -x ∈ Neg.neg ⁻¹' s by simpa)
    (neg_le_neg hxy)
  simpa using this

/-- **A local bound with a rate is global.** If `f` is continuous on the interval `s` and every
`t ∈ s` has a neighbourhood on which `f(u) ≤ f(t) + L |u - t|` (within `s`), then
`f(u) ≤ f(t) + L |u - t|` for all `u, t ∈ s`. -/
theorem le_add_mul_abs_of_continuousOn_of_eventually_le {s : Set ℝ} (hs : s.OrdConnected)
    {f : ℝ → ℝ} (hf : ContinuousOn f s) {L : ℝ}
    (h : ∀ t ∈ s, ∀ᶠ u in 𝓝 t, u ∈ s → f u ≤ f t + L * |u - t|) :
    ∀ u ∈ s, ∀ t ∈ s, f u ≤ f t + L * |u - t| := by
  -- `f + L·id` is monotone and `f - L·id` antitone
  have hm : MonotoneOn (fun x ↦ f x + L * x) s := by
    refine monotoneOn_of_continuousOn_of_eventually_le hs
      (hf.add (continuous_const.mul continuous_id).continuousOn) fun t ht ↦ ?_
    filter_upwards [nhdsWithin_le_nhds (h t ht), self_mem_nhdsWithin] with u hu hlt hus
    have h1 := hu hus
    rw [abs_of_neg (sub_neg.2 hlt)] at h1
    linarith
  have ha : AntitoneOn (fun x ↦ f x - L * x) s := by
    refine antitoneOn_of_continuousOn_of_eventually_le hs
      (hf.sub (continuous_const.mul continuous_id).continuousOn) fun t ht ↦ ?_
    filter_upwards [nhdsWithin_le_nhds (h t ht), self_mem_nhdsWithin] with u hu hlt hus
    have h1 := hu hus
    rw [abs_of_pos (sub_pos.2 hlt)] at h1
    linarith
  intro u hu t ht
  rcases le_total u t with hut | htu
  · have := hm hu ht hut
    rw [abs_of_nonpos (sub_nonpos.2 hut)]
    simp only at this
    linarith
  · have := ha ht hu htu
    rw [abs_of_nonneg (sub_nonneg.2 htu)]
    simp only at this
    linarith

/-- **A two-sided local Lipschitz bound is global.** If `f` is continuous on the interval `s` and
every `t ∈ s` has a neighbourhood on which `f(u) ≤ f(t) + L |u - t|`, then `|f u - f t| ≤ L |u - t|`
for all `u, t ∈ s`. -/
theorem abs_sub_le_mul_abs_of_continuousOn_of_eventually_le {s : Set ℝ} (hs : s.OrdConnected)
    {f : ℝ → ℝ} (hf : ContinuousOn f s) {L : ℝ}
    (h : ∀ t ∈ s, ∀ᶠ u in 𝓝 t, u ∈ s → f u ≤ f t + L * |u - t|) :
    ∀ u ∈ s, ∀ t ∈ s, |f u - f t| ≤ L * |u - t| := by
  intro u hu t ht
  have h1 := le_add_mul_abs_of_continuousOn_of_eventually_le hs hf h u hu t ht
  have h2 := le_add_mul_abs_of_continuousOn_of_eventually_le hs hf h t ht u hu
  rw [abs_sub_comm t u] at h2
  rw [abs_le]
  constructor <;> linarith
