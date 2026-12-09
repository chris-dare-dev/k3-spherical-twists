/-
Copyright (c) 2026 Chris Dare. All rights reserved.
Released under the MIT license.
-/
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# An obstruction to a closed ball with a given interior

Let `Y` be a space and `I ⊆ Y`. If a continuous map `F`, injective on an open subset `U` of
`ℝ^m`, sends a point of `U` outside `I`, then there is no homeomorphism of `Y` onto the closed
unit ball of `ℝ^m` taking `I` onto the open ball
(`not_exists_homeomorph_closedBall_of_injOn`). Indeed, by Brouwer's invariance of domain the
image of `U` in the closed ball would be open in `ℝ^m`, hence inside the open ball, so `F(U)`
would lie in `I`.

Invariance of domain is not in Mathlib; it enters as the hypothesis `hdomain` (Brouwer, *Beweis
der Invarianz des n-dimensionalen Gebiets*, Math. Ann. 71 (1912)).

For the closure `M_X` of the normalized spherical masses of a projective K3 surface, with `I` the
image of the component `M` of real dimension `m = 2ρ + 2`, such a map `F` is built from a meridian
about a root hyperplane and the two directions of winding; that construction is not here.
-/

open Set Metric

variable {m : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin m)

/-- **No closed ball with `I` as its interior.** Assume invariance of domain in `ℝ^m`. If
`F : ℝ^m → Y` is continuous and injective on an open set `U` and sends some point of `U` outside
`I`, then no homeomorphism `Y ≃ₜ closedBall 0 1` maps `I` onto the open ball. -/
theorem not_exists_homeomorph_closedBall_of_injOn
    (hdomain : ∀ (U : Set E) (f : E → E), IsOpen U → ContinuousOn f U → InjOn f U →
      IsOpen (f '' U))
    {Y : Type*} [TopologicalSpace Y] {I : Set Y} {F : E → Y} {U : Set E} (hU : IsOpen U)
    (hF : ContinuousOn F U) (hinj : InjOn F U) (hout : ∃ u ∈ U, F u ∉ I) :
    ¬∃ e : Y ≃ₜ closedBall (0 : E) 1, ∀ y, y ∈ I ↔ (e y : E) ∈ ball (0 : E) 1 := by
  rintro ⟨e, he⟩
  obtain ⟨u, hu, hFu⟩ := hout
  set f : E → E := fun v => (e (F v) : E)
  have hf : ContinuousOn f U :=
    continuous_subtype_val.comp_continuousOn (e.continuous.comp_continuousOn hF)
  have hfinj : InjOn f U := fun a ha b hb h =>
    hinj ha hb (e.injective (Subtype.ext h))
  have hopen := hdomain U f hU hf hfinj
  have hsub : f '' U ⊆ closedBall (0 : E) 1 := by
    rintro _ ⟨v, -, rfl⟩
    exact (e (F v)).2
  have hint : f '' U ⊆ ball (0 : E) 1 := by
    rw [← interior_closedBall (0 : E) one_ne_zero]
    exact interior_maximal hsub hopen
  exact hFu ((he _).2 (hint ⟨u, hu, rfl⟩))
