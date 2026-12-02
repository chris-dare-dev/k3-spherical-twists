/-
Copyright (c) 2026 Chris Dare. All rights reserved.
Released under the MIT license.
-/
import K3Twists.CategoryTheory.MassProfile.AbelianClosure
import K3Twists.LinearAlgebra.Lattice.Arrangement.AbelianChart.LineBundles

/-!
# The mass closure with a skyscraper and the line bundles as coordinates

The closed-ball theorem
`AbelianMassClosureHypotheses.exists_homeomorph_closure_range_normalizedMass` takes as a
hypothesis that the classes of the objects determine the form of the model
(`Mukai.DeterminesForm`). For an abelian surface this holds as soon as the objects include one
skyscraper sheaf and all line bundles: their classes `(0, 0, 1)` and `(1, D, D²/2)`, `D ∈ NS(A)`,
determine the Mukai form (`Mukai.determinesForm_abelianClasses`). Here the identification of the
Mukai space `ℝ × NS × ℝ` with the model `ℂ × ℝ^ρ` of the chart is an isometry `e`, given as
data.

* `AbelianMassClosureHypotheses.determinesForm_of_lineBundles`: the hypothesis holds when the
  classes contain the images of the point class and of the line bundle classes;
* `AbelianMassClosureHypotheses.exists_homeomorph_closure_range_normalizedMass_of_lineBundles`:
  **the mass closure of an abelian surface, with coordinates containing one skyscraper sheaf and
  all line bundles, is a closed ball of dimension `2ρ + 2`**, with the normalized mass profiles
  as its interior.
-/

open Metric Set Mukai Mukai.AbelianChart

namespace AbelianMassClosureHypotheses

variable {ρ : ℕ} {Stab Obj : Type*} (H : AbelianMassClosureHypotheses ρ Stab Obj)
  {NS : Type*} [AddCommGroup NS] [Module ℝ NS] {b : LinearMap.BilinForm ℝ NS}
  {Λ : AddSubgroup NS}

/-- **The classes of a skyscraper and of the line bundles determine the form.** If an isometry
`e` of the Mukai space `ℝ × NS × ℝ` with the model carries the point class and the classes
`(1, D, D²/2)`, `D ∈ Λ`, of the line bundles into the classes of the objects, and `Λ` spans `NS`,
the classes of the objects determine the model form. -/
theorem determinesForm_of_lineBundles (hb : ∀ x y, b x y = b y x)
    (e : MukaiLattice ℝ NS ≃ₗ[ℝ] ℂ × (Fin ρ → ℝ)) (he : ∀ x y, form ρ (e x) (e y) = mukaiForm b x y)
    (hΛ : Submodule.span ℝ (Λ : Set NS) = ⊤) (hpt : e corankUnit ∈ range H.cls)
    (hL : ∀ D ∈ Λ, e (abelianLineBundle b D) ∈ range H.cls) :
    DeterminesForm (form ρ) (range H.cls) := by
  refine determinesForm_of_isometry hb e he hΛ ?_
  rintro _ ⟨v, hv, rfl⟩
  rcases hv with rfl | ⟨D, hD, rfl⟩
  · exact hpt
  · exact hL D hD

/-- **The mass closure of an abelian surface is a closed ball of dimension `2ρ + 2`**, for any
coordinates containing one skyscraper sheaf and all line bundles: the hypothesis that the classes
determine the form is discharged by `determinesForm_of_lineBundles`. -/
theorem exists_homeomorph_closure_range_normalizedMass_of_lineBundles (hρ : 0 < ρ)
    (hb : ∀ x y, b x y = b y x) (e : MukaiLattice ℝ NS ≃ₗ[ℝ] ℂ × (Fin ρ → ℝ))
    (he : ∀ x y, form ρ (e x) (e y) = mukaiForm b x y) (hΛ : Submodule.span ℝ (Λ : Set NS) = ⊤)
    (hpt : e corankUnit ∈ range H.cls) (hL : ∀ D ∈ Λ, e (abelianLineBundle b D) ∈ range H.cls)
    {F : Finset Obj} (hF : Submodule.span ℝ (H.cls '' F) = ⊤) :
    ∃ h : closure (range (H.normalizedMass F)) ≃ₜ
        closedBall (0 : EuclideanSpace ℝ (Fin (2 * ρ + 2))) 1,
      ∀ x, ((h x : EuclideanSpace ℝ (Fin (2 * ρ + 2))) ∈ ball 0 1 ↔
        (x : Obj → ℝ) ∈ range (H.normalizedMass F)) :=
  H.exists_homeomorph_closure_range_normalizedMass hρ
    (H.determinesForm_of_lineBundles hb e he hΛ hpt hL) hF

end AbelianMassClosureHypotheses
