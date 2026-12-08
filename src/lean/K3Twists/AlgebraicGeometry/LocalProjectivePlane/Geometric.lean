/-
Copyright (c) 2026 Chris Dare. All rights reserved.
Released under the MIT license.
-/
import K3Twists.AlgebraicGeometry.LocalProjectivePlane.Hypotheses
import K3Twists.CategoryTheory.Triangulated.StabilityCondition.Symmetry.Autoequivalence.Slicing.Stable

/-!
# Geometric stability conditions on the local projective plane

A stability condition on `D₀` is *geometric* when all skyscraper sheaves `k(z)` are stable of one
phase; `LocalPlaneHypotheses.U` is the set of them. This file adds to `LocalPlaneHypotheses` what
is used of the automorphisms of the plane and of the stable objects of the class of a point, as
the fields of `GeometricHypotheses`, and proves:

* `GeometricHypotheses.isStable_skyscraper`, `GeometricHypotheses.mem_U_of_isStable`: if one
  skyscraper sheaf is stable at a point `σ` of the component, all of them are stable of the same
  phase there, so `σ` is geometric. An automorphism `g` of the plane fixes `σ`
  (`LocalPlaneHypotheses.autSmul_eq`) and carries `k(z)` to `k(gz)`, and the automorphisms are
  transitive on the points of the plane.
* `GeometricHypotheses.smul_U_eq_of_mem`, `GeometricHypotheses.smul_U_eq_or_disjoint`: two
  translates `Φ U`, `Ψ U` of the geometric chamber under `Γ₁(3)` are equal or disjoint. If `σ` and
  `Φ σ` are geometric, `Φ k(z₀)` is a stable object of the class of a point at `Φ σ`, hence an
  even shift of a skyscraper sheaf, so `Φ` carries every geometric stability condition to one at
  which a skyscraper sheaf is stable.

## Sources

The fields are quoted from Bayer and Macrì, *The space of stability conditions on the local
projective plane*, Duke Math. J. 160 (2011), arXiv:0912.0043 ([BM]): an automorphism of the plane
lifts to the total space of `ω_{P²}` and so acts on `D₀` by an exact autoequivalence which carries
`k(z)` to `k(gz)`, and its action on the component is the transport of slicings; `PGL₃(ℂ)` is
transitive on the points of the plane; and at a geometric stability condition the stable objects
of the class of a point are the even shifts of the skyscraper sheaves ([BM], Theorem 2.5 and its
proof; Definition 2.1).

## Real objects

No field has an instance from geometry, for the reason recorded for `LocalPlaneHypotheses`: Mathlib
has no derived category of the local projective plane with its stability conditions.

## Tags

local projective plane, geometric stability condition, skyscraper sheaf
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open CategoryTheory.Triangulated
open CategoryTheory.Triangulated.WeakStabilityCondition.StabilityCondition.GroupAction
open scoped Pointwise
open LocalProjectivePlane.PlaneClass

namespace LocalProjectivePlane

variable {C : Type*} [Category C] [HasZeroObject C] [HasShift C ℤ]
  [Preadditive C] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]
  {v : K₀ C →+ PlaneClass} {Stab : Type*} [TopologicalSpace Stab] {Γ : Type*} [Group Γ]
  [MulAction Γ Stab] {Aut : Type*}

/-- **Automorphisms of the plane and stable objects of the class of a point.** The data and
facts about `D₀` beyond `LocalPlaneHypotheses` which recognize a geometric stability condition
from one skyscraper sheaf; see the module docstring for the sources. -/
structure GeometricHypotheses (H : LocalPlaneHypotheses C v Stab Γ Aut) where
  /-- The action of an automorphism of the plane on its points. -/
  autPt : Aut → H.Pt → H.Pt
  /-- `PGL₃(ℂ)` is transitive on the points of the plane. -/
  autPt_transitive : ∀ z w : H.Pt, ∃ g : Aut, autPt g z = w
  /-- The exact autoequivalence `g_*` of `D₀` induced by an automorphism `g` of the plane. -/
  autTri : Aut → TriEquiv C
  /-- `g` acts on the component by transport of slicings. -/
  slicing_autSmul : ∀ (g : Aut) (σ : Stab),
    (H.cond (H.autSmul g σ)).slicing = (autTri g).act (H.cond σ).slicing
  /-- `g_* k(z) = k(gz)`. -/
  autTri_skyscraper : ∀ (g : Aut) (z : H.Pt),
    Nonempty ((autTri g).e.functor.obj (H.skyscraper z) ≅ H.skyscraper (autPt g z))
  /-- At a geometric stability condition the stable objects of the class of a point are the
  even shifts of the skyscraper sheaves ([BM], Theorem 2.5). -/
  stable_point : ∀ σ ∈ H.U, ∀ (φ : ℝ) (E : C), (H.cond σ).slicing.IsStable φ E →
    classOf C v E = point → ∃ (z : H.Pt) (n : ℤ), Nonempty (E ≅ (H.skyscraper z)⟦2 * n⟧)

namespace GeometricHypotheses

variable {H : LocalPlaneHypotheses C v Stab Γ Aut} (P : GeometricHypotheses H)
include P

/-- **One stable skyscraper sheaf makes all of them stable.** If `k(z₀)` is stable of phase `φ`
at `σ`, so is every `k(z)`: an automorphism `g` with `g z₀ = z` fixes `σ` and carries `k(z₀)` to
`k(z)`. -/
theorem isStable_skyscraper {σ : Stab} {φ : ℝ} {z₀ : H.Pt}
    (h : (H.cond σ).slicing.IsStable φ (H.skyscraper z₀)) (z : H.Pt) :
    (H.cond σ).slicing.IsStable φ (H.skyscraper z) := by
  obtain ⟨g, rfl⟩ := P.autPt_transitive z₀ z
  have h' := h.act (P.autTri g)
  rw [← P.slicing_autSmul, H.autSmul_eq] at h'
  exact h'.of_iso (P.autTri_skyscraper g z₀).some

/-- **Recognizing a geometric stability condition**: if one skyscraper sheaf is stable at `σ`,
then `σ` is geometric. -/
theorem mem_U_of_isStable {σ : Stab} {φ : ℝ} {z₀ : H.Pt}
    (h : (H.cond σ).slicing.IsStable φ (H.skyscraper z₀)) : σ ∈ H.U :=
  (H.mem_U_iff σ).2 ⟨φ, P.isStable_skyscraper h⟩

/-- If `σ` and `Φ σ` are geometric, `Φ` carries every geometric stability condition to a geometric
one. -/
theorem smul_U_subset {g : Γ} {σ : Stab} (hσ : σ ∈ H.U) (hgσ : g • σ ∈ H.U) :
    g • H.U ⊆ H.U := by
  rintro _ ⟨τ, hτ, rfl⟩
  by_cases hPt : IsEmpty H.Pt
  · exact (H.mem_U_iff _).2 ⟨0, fun z => isEmptyElim z⟩
  obtain ⟨z₀⟩ := not_isEmpty_iff.mp hPt
  obtain ⟨φ, hφ⟩ := (H.mem_U_iff σ).1 hσ
  have h₁ := (hφ z₀).act (H.tri g)
  rw [← H.slicing_smul] at h₁
  obtain ⟨z, n, ⟨e⟩⟩ := P.stable_point _ hgσ φ _ h₁ (H.classOf_tri_skyscraper g z₀)
  obtain ⟨χ, hχ⟩ := (H.mem_U_iff τ).1 hτ
  have h₂ := (hχ z₀).act (H.tri g)
  rw [← H.slicing_smul] at h₂
  exact P.mem_U_of_isStable (h₂.of_iso e).of_shift

/-- If `σ` and `Φ σ` are geometric, then `Φ U = U`. -/
theorem smul_U_eq_of_mem {g : Γ} {σ : Stab} (hσ : σ ∈ H.U) (hgσ : g • σ ∈ H.U) :
    g • H.U = H.U := by
  refine (P.smul_U_subset hσ hgσ).antisymm fun τ hτ => ?_
  have hsub := P.smul_U_subset (g := g⁻¹) hgσ (by rwa [inv_smul_smul])
  rw [← smul_inv_smul g τ]
  exact Set.smul_mem_smul_set (hsub (Set.smul_mem_smul_set hτ))

/-- **Two translates of the geometric chamber are equal or disjoint.** -/
theorem smul_U_eq_or_disjoint (g g' : Γ) :
    g • H.U = g' • H.U ∨ Disjoint (g • H.U) (g' • H.U) := by
  by_cases hd : Disjoint (g • H.U) (g' • H.U)
  · exact Or.inr hd
  left
  obtain ⟨_, ⟨σ, hσ, rfl⟩, hx⟩ := Set.not_disjoint_iff.mp hd
  obtain ⟨τ, hτ, hστ⟩ := hx
  have hστ' : g' • τ = g • σ := hστ
  have hτ' : (g'⁻¹ * g) • σ ∈ H.U := by
    rw [mul_smul, ← hστ', inv_smul_smul]
    exact hτ
  have h := P.smul_U_eq_of_mem hσ hτ'
  calc g • H.U = (g' * (g'⁻¹ * g)) • H.U := by rw [mul_inv_cancel_left]
    _ = g' • H.U := by rw [mul_smul, h]

end GeometricHypotheses

end LocalProjectivePlane
