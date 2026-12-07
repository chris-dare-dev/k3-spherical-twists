/-
Copyright (c) 2026 Chris Dare. All rights reserved.
Released under the MIT license.
-/
import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.Normed.Module.FiniteDimension
import K3Twists.Analysis.Convex.RootGauge

/-!
# The largest seminorm bounded by a weight on a set of classes

The stable norm of a stability condition is the largest seminorm bounded by `|Z|` on the classes
of its semistable objects. This file identifies that largest seminorm in two situations, for an
arbitrary set `S` of vectors of a real vector space and a weight `f` (in the application `S` is
the set of semistable classes and `f = |Z|`).

* **Roots.** If `S` contains a spanning set `Φ` and every element of `S` costs at most its weight
  in decompositions into `Φ`, the largest seminorm bounded by `f` on `S` is the root gauge of `Φ`
  (`RootGauge.isGreatest_rootSeminorm_of_subset`). A nonnegative combination of elements of `Φ`
  whose charges lie on one ray has cost equal to the norm of its charge
  (`RootGauge.rootGauge_le_norm_of_sameRay`); so when the semistable classes of a given phase are
  the nonnegative combinations of the roots of that phase, the stable norm is the root gauge of
  the roots with the weights `|Z|` (`RootGauge.isGreatest_rootSeminorm_of_sameRay`).
* **Dense phases.** In finite dimension, if the rays through `S` are dense, the largest seminorm
  bounded on `S` by a continuous seminorm `g` is `g` itself (`RootGauge.isGreatest_of_dense`).
  For an injective charge `W` with dense phases of the semistable classes this gives the stable
  norm `|W|` (`RootGauge.isGreatest_norm_comp_of_dense`); the density of the rays in `V` follows
  from that of the charges (`RootGauge.dense_cone_of_dense_charges`).
-/

open Set

namespace RootGauge

section Roots

variable {V : Type*} [AddCommGroup V] [Module ℝ V] {Φ S : Set V} {f : V → ℝ}

/-- **The largest seminorm bounded on a larger set.** Let `Φ ⊆ S` span `V`, with `f ≥ 0` on `Φ`,
and suppose every element of `S` has root gauge at most its weight. Then the root gauge of `Φ` is
the largest seminorm bounded by `f` on `S`. -/
theorem isGreatest_rootSeminorm_of_subset (hf : ∀ w ∈ Φ, 0 ≤ f w)
    (hΦ : Submodule.span ℝ Φ = ⊤) (hΦS : Φ ⊆ S) (hS : ∀ s ∈ S, rootGauge Φ f s ≤ f s) :
    IsGreatest {p : Seminorm ℝ V | ∀ s ∈ S, p s ≤ f s} (rootSeminorm hf hΦ) :=
  ⟨fun s hs => hS s hs, fun _ hp => (isGreatest_rootSeminorm hf hΦ).2 fun w hw => hp w (hΦS hw)⟩

/-- **Combinations of roots of one phase.** If `s` is a combination with nonnegative coefficients
of elements of `Φ` whose images under `W` lie on one ray `ℝ≥0 · u`, then the root gauge of `s`
with the weights `‖W ·‖` is at most `‖W s‖`. -/
theorem rootGauge_le_norm_of_sameRay {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    (W : V →ₗ[ℝ] E) (l : Φ →₀ ℝ) (hl : ∀ w, 0 ≤ l w) (u : E)
    (hW : ∀ w ∈ l.support, ∃ c : ℝ, 0 ≤ c ∧ W w = c • u) :
    rootGauge Φ (fun w => ‖W w‖) (Finsupp.linearCombination ℝ ((↑) : Φ → V) l) ≤
      ‖W (Finsupp.linearCombination ℝ ((↑) : Φ → V) l)‖ := by
  choose! c hc hWc using hW
  refine (rootGauge_le_cost (fun _ _ => norm_nonneg _) l rfl).trans (le_of_eq ?_)
  have hsum : W (Finsupp.linearCombination ℝ ((↑) : Φ → V) l) =
      (∑ w ∈ l.support, l w * c w) • u := by
    rw [Finsupp.linearCombination_apply, Finsupp.sum, map_sum, Finset.sum_smul]
    refine Finset.sum_congr rfl fun w hw => ?_
    rw [map_smul, hWc w hw, smul_smul]
  have hnn : 0 ≤ ∑ w ∈ l.support, l w * c w :=
    Finset.sum_nonneg fun w hw => mul_nonneg (hl w) (hc w hw)
  rw [hsum, norm_smul, Real.norm_eq_abs, abs_of_nonneg hnn, Finset.sum_mul, cost, Finsupp.sum]
  refine Finset.sum_congr rfl fun w hw => ?_
  rw [hWc w hw, norm_smul, Real.norm_eq_abs, abs_of_nonneg (hl w),
    abs_of_nonneg (hc w hw)]
  ring

/-- **The stable norm is the polytope norm of the roots.** Let `Φ ⊆ S` span `V` and let every
element of `S` be a combination with nonnegative coefficients of elements of `Φ` whose charges
under `W` lie on one ray. Then the largest seminorm bounded by `‖W ·‖` on `S` is the root gauge
of `Φ` with the weights `‖W ·‖`. With `S` the semistable classes, `Φ` the classes of the stable
spherical objects and `W` the charge, this is the stable norm. -/
theorem isGreatest_rootSeminorm_of_sameRay {E : Type*} [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] (W : V →ₗ[ℝ] E) (hΦ : Submodule.span ℝ Φ = ⊤) (hΦS : Φ ⊆ S)
    (hS : ∀ s ∈ S, ∃ l : Φ →₀ ℝ, (∀ w, 0 ≤ l w) ∧
      Finsupp.linearCombination ℝ ((↑) : Φ → V) l = s ∧
      ∃ u : E, ∀ w ∈ l.support, ∃ c : ℝ, 0 ≤ c ∧ W w = c • u) :
    IsGreatest {p : Seminorm ℝ V | ∀ s ∈ S, p s ≤ ‖W s‖}
      (rootSeminorm (f := fun w => ‖W w‖) (fun _ _ => norm_nonneg _) hΦ) :=
  isGreatest_rootSeminorm_of_subset _ hΦ hΦS fun s hs => by
    obtain ⟨l, hl, rfl, u, hu⟩ := hS s hs
    exact rootGauge_le_norm_of_sameRay W l hl u hu

end Roots

section Dense

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

/-- The open cone `{t • s : t > 0, s ∈ S}` spanned by a set of vectors. -/
def cone (S : Set V) : Set V := {x | ∃ t : ℝ, 0 < t ∧ ∃ s ∈ S, x = t • s}

/-- In finite dimension every seminorm is continuous. -/
theorem continuous_seminorm (p : Seminorm ℝ V) : Continuous p := by
  have := p.convexOn.continuousOn_interior
  rwa [interior_univ, continuousOn_univ] at this

/-- **Dense rays.** In finite dimension, a seminorm bounded by a seminorm `g` on a set whose rays
are dense is bounded by `g` everywhere. -/
theorem seminorm_le_of_dense {S : Set V} (hS : Dense (cone S)) {p g : Seminorm ℝ V}
    (hp : ∀ s ∈ S, p s ≤ g s) (x : V) : p x ≤ g x := by
  have hcl : IsClosed {x | p x ≤ g x} :=
    isClosed_le (continuous_seminorm p) (continuous_seminorm g)
  have hsub : cone S ⊆ {x | p x ≤ g x} := by
    rintro _ ⟨t, ht, s, hs, rfl⟩
    show p (t • s) ≤ g (t • s)
    simp only [map_smul_eq_mul, Real.norm_eq_abs, abs_of_pos ht]
    exact mul_le_mul_of_nonneg_left (hp s hs) ht.le
  have := closure_minimal hsub hcl
  rw [hS.closure_eq] at this
  exact this (mem_univ x)

/-- **The largest seminorm bounded on a set with dense rays** is the bound itself. -/
theorem isGreatest_of_dense {S : Set V} (hS : Dense (cone S)) (g : Seminorm ℝ V) :
    IsGreatest {p : Seminorm ℝ V | ∀ s ∈ S, p s ≤ g s} g :=
  ⟨fun _ _ => le_rfl, fun _ hp x => seminorm_le_of_dense hS hp x⟩

/-- **The stable norm of a charge with dense phases.** For a real linear map `W` to a normed space
and a set `S` with dense rays, the largest seminorm bounded by `‖W ·‖` on `S` is `‖W ·‖`. -/
theorem isGreatest_norm_comp_of_dense {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    (W : V →ₗ[ℝ] E) {S : Set V} (hS : Dense (cone S)) :
    IsGreatest {p : Seminorm ℝ V | ∀ s ∈ S, p s ≤ ‖W s‖} ((normSeminorm ℝ E).comp W) :=
  isGreatest_of_dense hS _

/-- **Dense rays from dense charges.** For a real linear isomorphism `W : V ≃ E`, if the rays
through the charges `W(S)` are dense in `E`, the rays through `S` are dense in `V`. For `V = Λ_ℝ`
of rank two and `E = ℂ`, this is the density of the phases of the semistable classes. -/
theorem dense_cone_of_dense_charges {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (W : V ≃ₗ[ℝ] E) {S : Set V} (hS : Dense (cone (W '' S))) :
    Dense (cone S) := by
  let We := W.toContinuousLinearEquiv
  have himage : We.symm '' cone (W '' S) = cone S := by
    ext x
    constructor
    · rintro ⟨_, ⟨t, ht, _, ⟨s, hs, rfl⟩, rfl⟩, rfl⟩
      exact ⟨t, ht, s, hs, by simp [We]⟩
    · rintro ⟨t, ht, s, hs, rfl⟩
      exact ⟨t • W s, ⟨t, ht, W s, ⟨s, hs, rfl⟩, rfl⟩, by simp [We]⟩
  rw [← himage]
  exact We.symm.surjective.denseRange.dense_image We.symm.continuous hS

end Dense

end RootGauge
