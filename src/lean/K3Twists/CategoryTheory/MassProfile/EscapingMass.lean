/-
Copyright (c) 2026 Chris Dare. All rights reserved.
Released under the MIT license.
-/
import K3Twists.CategoryTheory.MassProfile.OrdinaryInverse

/-!
# Root periods and masses along an escaping sequence

Suppose the normalized masses return to those of a point `q`, while the periods converge
to `w`. On each root class the period modulus at `w` is bounded by its value at `q`.
If the sequence leaves every compact set, the inequality is strict on at least one of the
three roots which detect convergence. On any class with strict inequality, the masses at
`q` of moving semistable representatives tend to infinity.

The modulus on a root class is read from the period by a continuous function. Its value
on the component is the class infimum of the normalized mass (Kikuta–Koseki–Ouchi,
arXiv:2504.12253, Lemma 3.4 and Corollary 3.5).
-/

open Filter Topology Set
open scoped NNReal

namespace OrdinaryMassMapData

variable {X Obj Λ P : Type*} [TopologicalSpace X] [TopologicalSpace P]
  {D : OrdinaryMassMapData X Obj Λ P} {x : ℕ → X} {q : X} {w : P}

/-- A limiting root modulus is at most the modulus at the return point. -/
theorem periodModulus_le_of_tendsto_graph {δ : Λ} {modulus : P → ℝ≥0}
    (hgraph : Tendsto (D.graph ∘ x) atTop (𝓝 (D.p q, w)))
    (hcont : ContinuousAt modulus w)
    (hmod : ∀ y, modulus (D.W y) = Profile.classInf D.𝒮 D.cl (D.p y) δ)
    (hne : (Profile.classFibre D.𝒮 D.cl δ).Nonempty) :
    modulus w ≤ modulus (D.W q) := by
  rw [hmod]
  refine Profile.le_classInf hne fun S hS ↦ ?_
  have hperiod := hcont.tendsto.comp hgraph.snd_nhds
  have hmass := Profile.tendsto_nhds_iff.1 hgraph.fst_nhds S
  exact le_of_tendsto_of_tendsto hperiod hmass (Eventually.of_forall fun n ↦ by
    change modulus (D.W (x n)) ≤ D.p (x n) S
    rw [hmod]
    exact Profile.classInf_le_of_mem hS)

/-- If the masses return and the points escape, one of the three root periods has
strictly smaller modulus at the limit. -/
theorem exists_periodModulus_lt_of_escape {modulus : Fin 3 → P → ℝ≥0}
    (hgraph : Tendsto (D.graph ∘ x) atTop (𝓝 (D.p q, w)))
    (hescape : Tendsto x atTop (cocompact X))
    (hcont : ∀ i, ContinuousAt (modulus i) w)
    (hmod : ∀ i y, modulus i (D.W y) = Profile.classInf D.𝒮 D.cl (D.p y) (D.b i)) :
    ∃ i, modulus i w < modulus i (D.W q) := by
  by_contra! hall
  have hx : Tendsto x atTop (𝓝 q) := by
    refine D.tendsto_of_tendsto_classInf x q hgraph.fst_nhds fun i ↦ ?_
    obtain ⟨S, hS, -⟩ := D.exists_semistable q i
    have heq := le_antisymm (periodModulus_le_of_tendsto_graph hgraph (hcont i) (hmod i)
      ⟨S, hS⟩) (hall i)
    simpa only [Function.comp_def, graph, heq, hmod] using
      (hcont i).tendsto.comp hgraph.snd_nhds
  have hout : ∀ᶠ n in atTop, x n ∉ insert q (range x) :=
    hescape hx.isCompact_insert_range.compl_mem_cocompact
  obtain ⟨n, hn⟩ := hout.exists
  exact hn (Or.inr (mem_range_self n))

/-- For a class with strictly smaller limiting modulus, the masses at the return point
of any moving semistable representatives of that class tend to infinity. -/
theorem tendsto_mass_atTop_of_periodModulus_lt {δ : Λ} {modulus : P → ℝ≥0} {S : ℕ → Obj}
    (hgraph : Tendsto (D.graph ∘ x) atTop (𝓝 (D.p q, w)))
    (hcont : ContinuousAt modulus w)
    (hmod : ∀ y, modulus (D.W y) = Profile.classInf D.𝒮 D.cl (D.p y) δ)
    (hlt : modulus w < modulus (D.W q))
    (hS : ∀ n, S n ∈ Profile.classFibre D.𝒮 D.cl δ ∧ D.semistable (x n) (S n)) :
    Tendsto (fun n ↦ D.p q (S n)) atTop atTop := by
  obtain ⟨a, hwa, haq⟩ := exists_between hlt
  have hsmall : ∀ᶠ n in atTop, modulus (D.W (x n)) < a :=
    (hcont.tendsto.comp hgraph.snd_nhds).eventually (eventually_lt_nhds hwa)
  refine tendsto_atTop.2 fun c ↦ ?_
  let B := {T | T ∈ Profile.classFibre D.𝒮 D.cl δ ∧ D.p q T ≤ c}
  have hfin : B.Finite := (D.finite_setOf_le q c).subset fun T hT ↦ ⟨hT.1.1, hT.2⟩
  have hlarge : ∀ T ∈ B, ∀ᶠ n in atTop, a < D.p (x n) T := by
    intro T hT
    have hqT : modulus (D.W q) ≤ D.p q T := by
      rw [hmod]
      exact Profile.classInf_le_of_mem hT.1
    exact (Profile.tendsto_nhds_iff.1 hgraph.fst_nhds T).eventually
      (eventually_gt_nhds (haq.trans_le hqT))
  filter_upwards [hfin.eventually_all.2 hlarge, hsmall] with n hB hn
  by_contra! hbound
  have hm := D.classInf_eq_of_semistable (x n) (S n) (hS n).1.1 (hS n).2
  rw [(hS n).1.2] at hm
  rw [hmod, hm] at hn
  exact hn.asymm (hB (S n) ⟨(hS n).1, hbound.le⟩)

end OrdinaryMassMapData
