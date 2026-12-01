/-
Copyright (c) 2026 Chris Dare. All rights reserved.
Released under the MIT license.
-/
import K3Twists.LinearAlgebra.Lattice.Arrangement.AbelianChart

/-!
# The mass closure of a surface without spherical objects is a closed ball

Let `A` be an abelian surface of Picard number `ρ ≥ 1`, with numerical lattice `N(A)` of
signature `(2, ρ)`. Its derived category is a 2-Calabi–Yau category with no spherical objects,
and its semirigid objects (`hom = 1`, `ext¹ = 2`), the skyscraper sheaves, the line bundles and
their images under autoequivalences, are the natural coordinates of the mass map. Two published
theorems reduce the mass map on them to linear algebra:

* every semirigid object is stable at every stability condition, so its mass is the modulus of
  its central charge (Huybrechts–Macrì–Stellari, *Stability conditions for generic K3
  categories*, arXiv:math/0608430, Corollary 2.10, stated for K3 categories without spherical
  objects; abelian surfaces are such categories);
* the central charge identifies the distinguished component of the stability space modulo `ℂ`
  with the open set `U⁺ = 𝒫⁺/ℂ*` of the projective space of charges (Bridgeland, *Stability
  conditions on K3 surfaces*, arXiv:math/0307164, Theorem 15.2).

`AbelianMassClosureHypotheses` takes them as its two fields, in the chart of
`LinearAlgebra/Lattice/Arrangement/AbelianChart.lean`: the classes of the objects in the model
`N_ℝ ≅ ℂ × ℝ^ρ`, the chart point and the scale `w₂` of the central charge of each stability
condition, the field `mass_eq` (the masses are `scale · ‖charge (chart σ) v‖`) and the field
`range_chart` (the chart points are exactly the chart domain `U`). No field is taken from an
unreviewed source.

The statement is general: the derived category of an abelian surface is not available in
Lean, so the stability conditions and the objects are types and the two theorems are fields. The
same structure applies to any 2-Calabi–Yau category of this kind, a surface being an instance.

## Main results

Fix a finite set `F` of objects whose classes span `N_ℝ` (for an abelian surface, a skyscraper
and line bundles), and normalize masses by their sum over `F` (`normalizedMass`).

* `normalizedMass_eq`: the normalized mass profile of `σ` is the chart profile of its charge.
* `range_normalizedMass`, `closure_range_normalizedMass`: the normalized profiles form the image
  of `U` and their closure is the image of the chart closure `M`.
* `normalizedMass_eq_iff`, `isEmbedding_profile_chartDomain`: if the classes determine the form
  (`Mukai.DeterminesForm`), two stability conditions have the same normalized profile iff their
  charges agree modulo `ℂ*`, and the profile is an embedding of the period domain.
* `exists_homeomorph_closure_range_normalizedMass`: **the mass closure is a closed ball of
  dimension `2ρ + 2`**, homeomorphic to the closed unit ball of `EuclideanSpace ℝ (Fin (2ρ + 2))`
  by a homeomorphism carrying the normalized profiles onto the open ball.

The hypothesis that the classes determine the form holds when they contain the null cone
(`Mukai.determinesForm_of_subset`). For an abelian surface the classes of the semirigid objects
are the primitive isotropic vectors, and that they determine the form is an argument about
polynomials vanishing on a lattice: the theorems here take it as a hypothesis, and
`CategoryTheory/MassProfile/AbelianClosure/LineBundles.lean` discharges it for coordinates
containing one skyscraper and all line bundles.
`model` is the consistency model: the stability conditions are the points of `U` themselves.
-/

open Metric Set Filter Topology Module Mukai Mukai.AbelianChart

/-- **The mass closure interface of a 2-Calabi–Yau surface without spherical objects.** Types of
stability conditions `Stab` and of semirigid objects `Obj`, the classes of the objects in the
model of signature `(2, ρ)`, the masses, and the central charge of each stability condition
through its chart point and scale. -/
structure AbelianMassClosureHypotheses (ρ : ℕ) (Stab Obj : Type*) where
  /-- The class (Mukai vector) of an object, in the model `N_ℝ ≅ ℂ × ℝ^ρ`. -/
  cls : Obj → ℂ × (Fin ρ → ℝ)
  /-- The mass `m_σ(E)` of an object at a stability condition. -/
  mass : Stab → Obj → ℝ
  /-- The chart point `(w₁/w₂, η/w₂)` of the central charge `Ω_σ`. -/
  chart : Stab → ℂ × (Fin ρ → ℂ)
  /-- The modulus `‖w₂‖` of the chart coordinate `w₂` of `Ω_σ`. -/
  scale : Stab → ℝ
  scale_pos : ∀ σ, 0 < scale σ
  /-- **Semirigid objects are stable everywhere** (Huybrechts–Macrì–Stellari,
  arXiv:math/0608430, Corollary 2.10): the mass of a semirigid object is the modulus of its
  central charge, `m_σ(E) = ‖⟨Ω_σ, v(E)⟩‖ = ‖w₂‖ · ‖charge (chart σ) (v E)‖`. -/
  mass_eq : ∀ σ E, mass σ E = scale σ * ‖charge (chart σ) (cls E)‖
  /-- **The stability space of an abelian surface** (Bridgeland, arXiv:math/0307164,
  Theorem 15.2): the central charge identifies the stability conditions modulo `ℂ` with
  `U⁺ = 𝒫⁺/ℂ*`, whose chart image is `chartDomain ρ`. -/
  range_chart : range chart = chartDomain ρ

namespace AbelianMassClosureHypotheses

variable {ρ : ℕ} {Stab Obj : Type*} (H : AbelianMassClosureHypotheses ρ Stab Obj) (F : Finset Obj)

/-- The masses normalized by their sum over `F`. -/
noncomputable def normalizedMass (σ : Stab) : Obj → ℝ :=
  fun E => H.mass σ E / ∑ E' ∈ F, H.mass σ E'

/-- **The normalized mass profile is the chart profile of the charge.** -/
theorem normalizedMass_eq (σ : Stab) : H.normalizedMass F σ = profile H.cls F (H.chart σ) := by
  funext E
  simp only [normalizedMass, profile, profileDenom, H.mass_eq, ← Finset.mul_sum]
  rw [mul_div_mul_left _ _ (H.scale_pos σ).ne']

theorem range_normalizedMass :
    range (H.normalizedMass F) = profile H.cls F '' chartDomain ρ := by
  rw [← H.range_chart, ← range_comp]
  exact congrArg range (funext (H.normalizedMass_eq F))

theorem chart_mem_chartDomain (σ : Stab) : H.chart σ ∈ chartDomain ρ := by
  rw [← H.range_chart]; exact mem_range_self σ

theorem chart_mem_chartClosure (σ : Stab) : H.chart σ ∈ chartClosure ρ :=
  chartDomain_subset (H.chart_mem_chartDomain σ)

variable {F}

/-- **The closure of the normalized mass profiles is the image of the chart closure.** -/
theorem closure_range_normalizedMass (hF : Submodule.span ℝ (H.cls '' F) = ⊤) :
    closure (range (H.normalizedMass F)) = profile H.cls F '' chartClosure ρ := by
  rw [range_normalizedMass, image_profile_chartClosure hF]

/-- **Normalized masses separate charges modulo `ℂ*`.** If the classes determine the form, two
stability conditions have the same normalized mass profile iff their charges have the same chart
point. -/
theorem normalizedMass_eq_iff (hρ : 0 < ρ) (hI : DeterminesForm (form ρ) (range H.cls))
    (hF : Submodule.span ℝ (H.cls '' F) = ⊤) (σ σ' : Stab) :
    H.normalizedMass F σ = H.normalizedMass F σ' ↔ H.chart σ = H.chart σ' := by
  rw [H.normalizedMass_eq, H.normalizedMass_eq]
  exact ⟨fun h => injOn_profile hρ hI hF (H.chart_mem_chartClosure σ)
    (H.chart_mem_chartClosure σ') h, fun h => by rw [h]⟩

/-- **The mass map is an embedding of the period domain.** -/
theorem isEmbedding_profile_chartDomain (hρ : 0 < ρ) (hI : DeterminesForm (form ρ) (range H.cls))
    (hF : Submodule.span ℝ (H.cls '' F) = ⊤) :
    IsEmbedding ((chartDomain ρ).domRestrict (profile H.cls F)) := by
  have e : (chartDomain ρ).domRestrict (profile H.cls F) =
      (chartClosure ρ).domRestrict (profile H.cls F) ∘ inclusion chartDomain_subset := by
    funext x; simp only [Function.comp_apply, domRestrict_apply]
  rw [e]
  exact (isClosedEmbedding_profile hρ hI hF).isEmbedding.comp
    (IsEmbedding.inclusion chartDomain_subset)

/-- **The mass closure is a closed ball of dimension `2ρ + 2`.** If the classes determine the
form and the classes of `F` span, the closure of the normalized mass profiles is homeomorphic to
the closed unit ball of `EuclideanSpace ℝ (Fin (2ρ + 2))`, by a homeomorphism carrying the
normalized mass profiles themselves onto the open unit ball. -/
theorem exists_homeomorph_closure_range_normalizedMass (hρ : 0 < ρ)
    (hI : DeterminesForm (form ρ) (range H.cls)) (hF : Submodule.span ℝ (H.cls '' F) = ⊤) :
    ∃ e : closure (range (H.normalizedMass F)) ≃ₜ
        closedBall (0 : EuclideanSpace ℝ (Fin (2 * ρ + 2))) 1,
      ∀ x, ((e x : EuclideanSpace ℝ (Fin (2 * ρ + 2))) ∈ ball 0 1 ↔
        (x : Obj → ℝ) ∈ range (H.normalizedMass F)) := by
  obtain ⟨h, hM, hU⟩ := exists_homeomorph_chartClosure (ρ := ρ)
  have hemb := (isClosedEmbedding_profile hρ hI hF).isEmbedding
  -- `M ≃ₜ closure`, through the profile
  let e₁ : chartClosure ρ ≃ₜ closure (range (H.normalizedMass F)) :=
    hemb.toHomeomorph.trans (Homeomorph.setCongr (by
      rw [range_domRestrict, H.closure_range_normalizedMass hF]))
  -- `M ≃ₜ closedBall`, through `h`
  let e₂ : chartClosure ρ ≃ₜ closedBall (0 : EuclideanSpace ℝ (Fin (2 * ρ + 2))) 1 :=
    (h.image _).trans (Homeomorph.setCongr hM)
  refine ⟨e₁.symm.trans e₂, fun x => ?_⟩
  obtain ⟨p, rfl⟩ := e₁.surjective x
  simp only [Homeomorph.trans_apply, Homeomorph.symm_apply_apply]
  change h p ∈ ball 0 1 ↔ profile H.cls F p ∈ range (H.normalizedMass F)
  rw [← hU, H.range_normalizedMass F, h.injective.mem_set_image]
  exact ⟨fun hp => ⟨p, hp, rfl⟩, fun ⟨q, hq, hqp⟩ =>
    (injOn_profile hρ hI hF (chartDomain_subset hq) p.2 hqp) ▸ hq⟩

/-- **The consistency model**: the stability conditions are the points of the chart domain, the
objects are the classes themselves, and the mass is the modulus of the charge. -/
noncomputable def model (ρ : ℕ) :
    AbelianMassClosureHypotheses ρ (chartDomain ρ) (ℂ × (Fin ρ → ℝ)) where
  cls := id
  mass σ v := ‖charge (σ : ℂ × (Fin ρ → ℂ)) v‖
  chart σ := σ
  scale _ := 1
  scale_pos _ := one_pos
  mass_eq _ _ := (one_mul _).symm
  range_chart := Subtype.range_coe

end AbelianMassClosureHypotheses
