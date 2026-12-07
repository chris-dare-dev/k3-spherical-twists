/-
Copyright (c) 2026 Chris Dare. All rights reserved.
Released under the MIT license.
-/
import K3Twists.CategoryTheory.Triangulated.DiscreteValuation.Saturation

/-!
# A consistency model for `DVRFibreHypotheses`

On a pretriangulated category all of whose objects are zero, the three functors `Li^*`, `i_*` and
the generic fibre are the identity, `ϖ = 0`, every object is a family, and the mass is zero
(`zeroFibre`). The fields hold because every morphism and every triangle is trivial. There is no
instance from the derived category of a family over a discrete valuation ring, which Lean does not
have.

Built by `lake test`.
-/

noncomputable section

namespace CategoryTheory.Triangulated.DVRFibreModel

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open scoped ZeroObject

universe v u

variable {D : Type u} [Category.{v} D] [HasZeroObject D] [HasShift D ℤ] [Preadditive D]
  [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D]

/-- In a category whose objects are zero, every triangle is distinguished. -/
theorem distTriang_of_isZero (hD : ∀ X : D, IsZero X) (T : Triangle D) : T ∈ distTriang D :=
  isomorphic_distinguished _ (contractible_distinguished (0 : D)) _
    (Triangle.isoMk _ _ ((hD _).iso (hD _)) ((hD _).iso (hD _)) ((hD _).iso (hD _))
      ((hD _).eq_of_src _ _) ((hD _).eq_of_src _ _) ((hD _).eq_of_src _ _))

/-- In a category whose objects are zero, `⊤` is an abelian subcategory. -/
theorem isAbelianSubcategory_top (hD : ∀ X : D, IsZero X) :
    (⊤ : ObjectProperty D).IsAbelianSubcategory where
  toIsClosedUnderIsomorphisms := inferInstance
  toContainsZero := inferInstance
  toIsTriangulatedClosed₂ := ObjectProperty.IsTriangulatedClosed₂.mk' fun _ _ _ _ => trivial
  hom_shift_eq_zero _ _ _ _ _ := (hD _).eq_of_src _ _
  admissible := by
    ext X₁ X₂ f
    simp only [MorphismProperty.top_apply, iff_true]
    intro X₃ _ _ _
    exact ⟨⟨X₃, trivial⟩, ⟨X₃, trivial⟩, 0, 0, 0, distTriang_of_isZero hD _⟩

variable [IsTriangulated D]

/-- The zero model of `DVRFibreHypotheses`, on a pretriangulated category whose objects are
zero. -/
def zeroFibre (hD : ∀ X : D, IsZero X) : DVRFibreHypotheses D D D where
  iStar := 𝟭 D
  ϖ := 0
  PR := ⊤
  Pκ := ⊤
  ϖ_app_iStar _ := rfl
  hom_iStar_shift_eq_zero _ _ _ _ _ _ _ := (hD _).eq_of_src _ _
  iPull := 𝟭 D
  gen := 𝟭 D
  adj := Adjunction.id
  Pκ_isAbelianSubcategory := isAbelianSubcategory_top hD
  PR_iff _ := Iff.rfl
  exists_counit_distTriang _ _ := ⟨0, 0, distTriang_of_isZero hD _⟩
  exists_ϖ_distTriang _ := ⟨0, distTriang_of_isZero hD _⟩
  iPull_map_ϖ _ := rfl
  ϖK := 0
  isIso_ϖK_app X := ⟨0, (hD X).eq_of_src _ _, (hD X).eq_of_src _ _⟩
  shift_map_ϖK _ := (hD _).eq_of_src _ _
  gen_map_ϖ _ := rfl
  isZero_gen_iStar _ := hD _
  eq_zero_of_ϖ_comp _ _ _ _ _ _ := (hD _).eq_of_src _ _
  gen_map_injective _ _ _ _ _ _ _ := (hD _).eq_of_src _ _
  exists_gen_map_eq _ _ _ _ _ := ⟨0, 0, (hD _).eq_of_src _ _⟩
  exists_gen_map_shift_eq _ _ _ _ _ := ⟨0, 0, (hD _).eq_of_src _ _⟩
  massκ _ := 0
  mass_add _ _ _ _ _ _ _ _ _ _ := by simp
  mass_pos _ _ h := absurd (hD _) h

end CategoryTheory.Triangulated.DVRFibreModel
