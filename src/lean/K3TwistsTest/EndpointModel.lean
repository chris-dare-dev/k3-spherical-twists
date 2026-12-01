/-
Copyright (c) 2026 Chris Dare. All rights reserved.
Released under the MIT license.
-/
import K3Twists.CategoryTheory.Triangulated.StabilityCondition.Endpoint

/-!
# The endpoint lemma in the cases with a known answer

Mathlib has no triangulated category with a stability condition yet, so the prestability
condition is a variable here, as in `ConeCutModel`. The examples apply the endpoint lemma where
the answer is known independently:

* a high generator `S` itself, in the triangle `S → S → 0 → S⟦1⟧`: its phase-`h` block is all of
  `S`, and the quotient `0` has no phases;
* a split triangle `S → S ⊞ L → L` with `S` a high generator and `L` a low generator: the block of
  phase `h` is `S`, provided `L` receives no nonzero map from a high generator, which the
  phase gap gives when `L` has phases below `h`.

Built by `lake test`.
-/

namespace CategoryTheory.Triangulated.EndpointModel

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open scoped ZeroObject

variable {C : Type*} [Category C] [HasZeroObject C] [HasShift C ℤ]
  [Preadditive C] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] [IsTriangulated C]
  {Λ : Type*} [AddCommGroup Λ] {v : K₀ C →+ Λ}

/-- A stable object of phase `h` is its own block of phase `h`, with every stable object of
phase `h` as a high generator and no low generator. -/
example (σ : PreStabilityCondition.WithClassMap C v) {h : ℝ}
    (hJH : σ.slicing.P h ≤ ObjectProperty.extensionClosure (σ.slicing.IsStable h)) {S : C}
    (hS : σ.slicing.IsStable h S) :
    (σ.slicing.geProp C h).IsCoreflection (𝟙 S) := by
  refine (σ.isCoreflection_endpoint (H := σ.slicing.IsStable h) (L := ⊥) le_rfl
    (fun _ h ↦ h.elim) hJH (contractible_distinguished S) (.of_prop hS)
    (.of_isZero (isZero_zero C)) fun _ _ f ↦ (isZero_zero C).eq_of_tgt _ _).1

/-- The block of phase `h` of `S ⊞ L`, for `S` stable of phase `h` and `L` of phases below `h`,
is the inclusion of `S`. -/
example (σ : PreStabilityCondition.WithClassMap C v) {h : ℝ}
    (hJH : σ.slicing.P h ≤ ObjectProperty.extensionClosure (σ.slicing.IsStable h)) {S L : C}
    (hS : σ.slicing.IsStable h S) (hL : σ.slicing.ltProp C h L) :
    (σ.slicing.geProp C h).IsCoreflection (biprod.inl : S ⟶ S ⊞ L) := by
  refine (σ.isCoreflection_endpoint (H := σ.slicing.IsStable h)
    (L := fun X ↦ σ.slicing.ltProp C h X) le_rfl (fun _ h ↦ h) hJH
    (binaryBiproductTriangle_distinguished S L) (.of_prop hS) (.of_prop (Or.inr hL))
    fun _ hG f ↦ σ.slicing.hom_eq_zero_of_geProp_ltProp
      (σ.slicing.geProp_of_semistable C hG.1) hL f).1

end CategoryTheory.Triangulated.EndpointModel
