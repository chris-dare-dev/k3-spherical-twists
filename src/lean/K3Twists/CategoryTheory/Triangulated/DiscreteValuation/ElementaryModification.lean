/-
Copyright (c) 2026 Chris Dare. All rights reserved.
Released under the MIT license.
-/
import Mathlib.CategoryTheory.Triangulated.Pretriangulated

/-!
# Elementary modifications over a discrete valuation ring

Let `R` be a discrete valuation ring with uniformizer `ϖ` and residue field `κ`, let `X_R` be a
family over `Spec R` with closed fibre `X_κ`, and let `i : X_κ → X_R` be the inclusion. For a
family `E` of objects of one phase over `R` and a quotient `q : E_κ → Q` of its closed fibre, the
**elementary modification** of `E` along `q` is the cocone `E'` of the morphism `p : E → i_* Q`
adjoint to `q`:

  `E' --s--> E --p--> i_* Q --δ--> E'[1]`.

This file works in an abstract setting (`DVRFamilyHypotheses`): a pretriangulated category `D`
(the derived category of `X_R`), a functor `i_*` from a category `D_κ` (the derived category of
`X_κ`), the multiplication `ϖ` as an endomorphism of the identity functor of `D`, a class of
families `𝒫_R ⊆ D` and a class of closed fibres `𝒫_κ ⊆ D_κ`, with two of the standard facts on
these: `ϖ` is zero on `i_* Q`, and `Hom(E, i_* Q[n]) = 0` for `n < 0`, `E ∈ 𝒫_R` and `Q ∈ 𝒫_κ`
(adjunction `Li^* ⊣ i_*` and the vanishing of negative morphisms in `𝒫_κ`).

## Main results

When the elementary modification `E'` lies in `𝒫_R`:

* `DVRFamilyHypotheses.existsUnique_comp_eq_ϖ`: there is a unique `t : E → E'` with `t ≫ s = ϖ`,
  and it satisfies `s ≫ t = ϖ` (`DVRFamilyHypotheses.comp_eq_ϖ_of_comp_eq_ϖ`).
* `DVRFamilyHypotheses.existsUnique_iso_of_cocone`: two elementary modifications of `E` along the
  same `p` are isomorphic by a unique isomorphism over `E`.

## What is not here

That `E'` lies in `𝒫_R`, the short exact sequence `0 → Q → E'_κ → V → 0` of the closed fibre, the
cone of `t` and the image of `t_κ` need the fibre functor `Li^*`, the counit triangle of
`Li^* i_*`, the octahedral axiom and the abelian structure of `𝒫_κ`, which this setting does not
contain.

## Tags

discrete valuation ring, elementary modification, Hecke modification, Langton, triangulated
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated

universe v₁ v₂ u₁ u₂

namespace CategoryTheory.Pretriangulated

variable {D : Type u₁} [Category.{v₁} D] [HasZeroObject D] [HasShift D ℤ] [Preadditive D]
  [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D]

/-- Two morphisms into the first vertex of a distinguished triangle `T` which agree after `T.mor₁`
are equal, if every morphism from their source to `T.obj₃[-1]` vanishes. -/
theorem eq_of_comp_mor₁_eq_of_distTriang {T : Triangle D} (hT : T ∈ distTriang D) {X : D}
    (h0 : ∀ y : X ⟶ T.obj₃⟦(-1 : ℤ)⟧, y = 0) {f g : X ⟶ T.obj₁}
    (hfg : f ≫ T.mor₁ = g ≫ T.mor₁) : f = g := by
  obtain ⟨y, hy⟩ := Triangle.coyoneda_exact₂ _ (inv_rot_of_distTriang _ hT) (f - g)
    (by
      change (f - g) ≫ T.mor₁ = 0
      rw [Preadditive.sub_comp]; exact sub_eq_zero.mpr hfg)
  have hy' : f - g = 0 := by rw [hy, h0 y]; exact zero_comp
  exact sub_eq_zero.mp hy'

end CategoryTheory.Pretriangulated

namespace CategoryTheory.Triangulated

variable (D : Type u₁) [Category.{v₁} D] [HasZeroObject D] [HasShift D ℤ] [Preadditive D]
  [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D]
  (Dκ : Type u₂) [Category.{v₂} Dκ]

/-- **Families over a discrete valuation ring**, in the abstract: `D` stands for the derived
category of `X_R`, `Dκ` for that of the closed fibre `X_κ`, `iStar` for the pushforward `i_*`,
`ϖ` for the multiplication by a uniformizer, `PR` for the families of one phase and `Pκ` for the
semistable objects of that phase over `κ`. -/
structure DVRFamilyHypotheses where
  /-- The pushforward along the inclusion of the closed fibre. -/
  iStar : Dκ ⥤ D
  /-- Multiplication by the uniformizer. -/
  ϖ : 𝟭 D ⟶ 𝟭 D
  /-- The families of one phase over `R`. -/
  PR : ObjectProperty D
  /-- The objects of that phase over the residue field. -/
  Pκ : ObjectProperty Dκ
  /-- The uniformizer kills objects supported on the closed fibre. -/
  ϖ_app_iStar : ∀ Q : Dκ, ϖ.app (iStar.obj Q) = 0
  /-- `Hom(E, i_* Q[n]) = Hom(E_κ, Q[n]) = 0` for `n < 0`, by the adjunction `Li^* ⊣ i_*` and the
  vanishing of negative morphisms between objects of one phase. -/
  hom_iStar_shift_eq_zero : ∀ ⦃E : D⦄ ⦃Q : Dκ⦄, PR E → Pκ Q → ∀ n : ℤ, n < 0 →
    ∀ f : E ⟶ (iStar.obj Q)⟦n⟧, f = 0

namespace DVRFamilyHypotheses

variable {D Dκ} (H : DVRFamilyHypotheses D Dκ)

section Modification

variable {E E' : D} {Q : Dκ} {s : E' ⟶ E} {p : E ⟶ H.iStar.obj Q}
  {δ : H.iStar.obj Q ⟶ E'⟦(1 : ℤ)⟧}

/-- Morphisms from a family into `E'` are determined by their composite with `s`. -/
theorem eq_of_comp_eq (hT : Triangle.mk s p δ ∈ distTriang D) (hQ : H.Pκ Q) {X : D}
    (hX : H.PR X) {f g : X ⟶ E'} (hfg : f ≫ s = g ≫ s) : f = g :=
  eq_of_comp_mor₁_eq_of_distTriang hT (fun y => H.hom_iStar_shift_eq_zero hX hQ (-1) (by norm_num) y)
    hfg

/-- **The morphism `t`.** For `E ∈ 𝒫_R` and its elementary modification `E' --s--> E` along `p`,
there is a unique `t : E → E'` with `t ≫ s = ϖ`. -/
theorem existsUnique_comp_eq_ϖ (hT : Triangle.mk s p δ ∈ distTriang D) (hE : H.PR E)
    (hQ : H.Pκ Q) : ∃! t : E ⟶ E', t ≫ s = H.ϖ.app E := by
  have hp : H.ϖ.app E ≫ p = 0 := by
    have := H.ϖ.naturality p
    simp only [Functor.id_map, Functor.id_obj] at this
    rw [← this, H.ϖ_app_iStar, comp_zero]
  obtain ⟨t, ht⟩ := Triangle.coyoneda_exact₂ _ hT (H.ϖ.app E) hp
  exact ⟨t, ht.symm, fun t' ht' => H.eq_of_comp_eq hT hQ hE (ht'.trans ht)⟩

/-- **`s ≫ t = ϖ` as well**, when the elementary modification `E'` is a family. -/
theorem comp_eq_ϖ_of_comp_eq_ϖ (hT : Triangle.mk s p δ ∈ distTriang D) (hE' : H.PR E')
    (hQ : H.Pκ Q) {t : E ⟶ E'} (ht : t ≫ s = H.ϖ.app E) : s ≫ t = H.ϖ.app E' := by
  refine H.eq_of_comp_eq hT hQ hE' ?_
  rw [Category.assoc, ht]
  simpa using H.ϖ.naturality s

end Modification

/-- **The elementary modification is unique.** Two cocones `E'₁ --s₁--> E` and `E'₂ --s₂--> E` of
the same morphism `p : E → i_* Q`, both families, are isomorphic by a unique isomorphism `e` with
`e ≫ s₂ = s₁`. -/
theorem existsUnique_iso_of_cocone {E E'₁ E'₂ : D} {Q : Dκ} {p : E ⟶ H.iStar.obj Q}
    {s₁ : E'₁ ⟶ E} {δ₁ : H.iStar.obj Q ⟶ E'₁⟦(1 : ℤ)⟧} {s₂ : E'₂ ⟶ E}
    {δ₂ : H.iStar.obj Q ⟶ E'₂⟦(1 : ℤ)⟧} (hT₁ : Triangle.mk s₁ p δ₁ ∈ distTriang D)
    (hT₂ : Triangle.mk s₂ p δ₂ ∈ distTriang D) (hE₁ : H.PR E'₁) (hE₂ : H.PR E'₂) (hQ : H.Pκ Q) :
    ∃ e : E'₁ ≅ E'₂, e.hom ≫ s₂ = s₁ ∧ ∀ f : E'₁ ⟶ E'₂, f ≫ s₂ = s₁ → f = e.hom := by
  obtain ⟨a, ha, -⟩ := complete_distinguished_triangle_morphism₁ _ _ hT₁ hT₂ (𝟙 E)
    (𝟙 _) (by simp)
  obtain ⟨b, hb, -⟩ := complete_distinguished_triangle_morphism₁ _ _ hT₂ hT₁ (𝟙 E)
    (𝟙 _) (by simp)
  replace ha : a ≫ s₂ = s₁ := by simpa using ha.symm
  replace hb : b ≫ s₁ = s₂ := by simpa using hb.symm
  have hab : a ≫ b = 𝟙 E'₁ :=
    H.eq_of_comp_eq hT₁ hQ hE₁ (by rw [Category.assoc, hb, ha, Category.id_comp])
  have hba : b ≫ a = 𝟙 E'₂ :=
    H.eq_of_comp_eq hT₂ hQ hE₂ (by rw [Category.assoc, ha, hb, Category.id_comp])
  exact ⟨⟨a, b, hab, hba⟩, ha, fun f hf =>
    H.eq_of_comp_eq hT₂ hQ hE₁ (hf.trans ha.symm)⟩

end DVRFamilyHypotheses

end CategoryTheory.Triangulated
