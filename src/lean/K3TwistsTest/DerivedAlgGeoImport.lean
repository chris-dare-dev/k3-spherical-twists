/-
Copyright (c) 2026 Chris Dare. All rights reserved.
Released under the MIT license.
-/
import DerivedAlgGeo.CategoryTheory.Triangulated.StabilityCondition.Foundation.Deformation.LocalHomeomorphism
import K3Twists.CategoryTheory.Triangulated.SerreFunctor.PhaseGap
import K3Twists.CategoryTheory.Triangulated.StabilityCondition.Weak.Foundation.Slicing.Heart
import K3Twists.CategoryTheory.Triangulated.StabilityCondition.Weak.Foundation.Slicing.ShortStep
import K3Twists.CategoryTheory.Triangulated.TStructure.HeartAbelian

/-!
# `K3Twists` and `DerivedAlgGeo` in one file

`K3Twists` imports `DerivedAlgGeo` instead of copying its foundations. This file must keep
compiling: it imports Bridgeland's deformation theorem from `DerivedAlgGeo` together with modules of
`K3Twists` that build on the same slicings, which fails with "already declared" as soon as the two
libraries declare a common name in this import closure. The examples apply a theorem of each
library to the same stability condition.
-/

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated

namespace K3TwistsTest.DerivedAlgGeoImport

open CategoryTheory.Triangulated

variable {k : Type*} [Field k] {C : Type*} [Category C] [HasZeroObject C] [HasShift C ℤ]
  [Preadditive C] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] [IsTriangulated C]
  [Linear k C]

/-- Bridgeland's theorem, from `DerivedAlgGeo`: on each connected component the central charge
is a local homeomorphism to a normed linear subspace of `Hom(Λ, ℂ)`. -/
example {Λ : Type*} [AddCommGroup Λ] (v : K₀ C →+ Λ) [Fact (Function.Surjective v)] :
    StabilityCondition.WithClassMap.CentralChargeIsLocalHomeomorphOnConnectedComponents
      (C := C) (v := v) :=
  centralChargeIsLocalHomeomorphOnConnectedComponents C

/-- A theorem of `K3Twists` (no phase gap above one in an indecomposable object of a
2-Calabi–Yau category) applied to the slicing of a stability condition of `DerivedAlgGeo`. -/
example {Λ : Type*} [AddCommGroup Λ] {v : K₀ C →+ Λ} (σ : StabilityCondition.WithClassMap C v)
    (D : SerreFunctor.SerreFunctorData k C) (eS : D.S ≅ shiftFunctor C (2 : ℤ)) {E : C}
    (F : HNFiltration C σ.slicing.P E)
    (hE : ∀ X Y : C, Nonempty (E ≅ X ⊞ Y) → IsZero X ∨ IsZero Y)
    (hfirst : ∀ hn : 0 < F.n, ¬IsZero (F.factor ⟨0, hn⟩))
    (hlast : ∀ hn : 0 < F.n, ¬IsZero (F.factor ⟨F.n - 1, by omega⟩))
    (j : ℕ) (hj : j + 1 < F.n) : F.φ ⟨j, by omega⟩ - F.φ ⟨j + 1, hj⟩ ≤ 1 :=
  sub_phase_le_one_of_indecomposable D eS σ.slicing F hE hfirst hlast j hj

/-- The phase cut of `DerivedAlgGeo` and its primed copy in `K3Twists`, which differs only in
whether the category is explicit, state the same thing. -/
example (s : Slicing C) {E : C} (hE : ¬IsZero E) {t : ℝ} (h : s.leProp C t E) :
    s.phiPlus C E hE ≤ t :=
  s.phiPlus_le_of_leProp C hE h

example (s : Slicing C) {E : C} (hE : ¬IsZero E) {t : ℝ} (h : s.leProp C t E) :
    s.phiPlus C E hE ≤ t :=
  s.phiPlus_le_of_leProp' hE h

end K3TwistsTest.DerivedAlgGeoImport
