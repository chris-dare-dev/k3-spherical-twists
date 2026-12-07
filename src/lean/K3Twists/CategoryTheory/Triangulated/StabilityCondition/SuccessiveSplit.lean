/-
Copyright (c) 2026 Chris Dare. All rights reserved.
Released under the MIT license.
-/
import DerivedAlgGeo.CategoryTheory.Triangulated.StabilityCondition.Weak.Foundation.Slicing.FiltrationOperations
import K3Twists.CategoryTheory.Triangulated.StabilityCondition.Persistence

/-!
# The factors of a filtration do not determine its image under an autoequivalence

Let `A → E → B → A⟦1⟧` be a distinguished triangle with `A` semistable of a larger phase than
`B`. Then `E` and `A ⊞ B` have Harder–Narasimhan filtrations with the same factors `A`, `B` and the
same phases. An exact autoequivalence `Φ` can nevertheless send them to non-isomorphic objects: if
`Φ E` has only zero and invertible endomorphisms (for instance `Φ E` stable), while `Φ A` and
`Φ B` are nonzero, then `Φ E` is not isomorphic to `Φ (A ⊞ B) ≅ Φ A ⊞ Φ B`.

On a K3 surface take `S = 𝒪_X`, `P = 𝒪_x`, `Φ = T_S` and a geometric stability condition
`σ_{-H, tH}` with `t` large. The triangle `S[1] → T_S⁻¹(P) → P → S[2]` and the split one
`S[1] → S[1] ⊕ P → P` give `T_S⁻¹(P)` and `S[1] ⊕ P` the same semistable factors `S[1]`, `P`, but
`T_S` sends them to `P`, which is stable, and to `S ⊕ I_x[1]`. So the image of an object under a
further twist depends on the extension classes of its filtration and not only on its factors.
The identification of the objects of `D^b(X)` (the twist triangles, `T_S(S[1]) ≅ S`,
`T_S(P) ≅ I_x[1]`, and the stability of `P` and semistability of `S`) are the inputs of this
example; the statement below is what remains once they are known.

## Main definitions

* `CategoryTheory.Triangulated.HNFiltration.ofTriangle`: the two-step HN filtration of the middle
  term of a triangle whose outer terms are semistable with decreasing phases.

## Main results

* `CategoryTheory.Triangulated.not_nonempty_iso_biprod`: an object whose endomorphisms are zero or
  invertible is not a sum of two nonzero objects.
* `CategoryTheory.Triangulated.successive_split`: **the example.** `E` and `A ⊞ B` have HN
  filtrations with factors `A`, `B` and phases `φ₁ > φ₂`, but `Φ E` and `Φ (A ⊞ B)` are not
  isomorphic.

## Tags

Harder–Narasimhan filtration, spherical twist, extension class, autoequivalence
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated

universe u v

namespace CategoryTheory.Triangulated

variable {C : Type u} [Category.{v} C] [HasZeroObject C] [HasShift C ℤ]
  [Preadditive C] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]

/-- **The two-step filtration of an extension.** For a distinguished triangle `A → E → B → A⟦1⟧`
with `A` semistable of phase `φ₁`, `B` semistable of phase `φ₂` and `φ₂ < φ₁`, the
Harder–Narasimhan filtration `0 ⊂ A ⊂ E` with factors `A`, `B`. -/
def HNFiltration.ofTriangle (P : ℝ → ObjectProperty C) (T : Triangle C) (hT : T ∈ distTriang C)
    {φ₁ φ₂ : ℝ} (h₁ : P φ₁ T.obj₁) (h₂ : P φ₂ T.obj₃) (hφ : φ₂ < φ₁) :
    HNFiltration C P T.obj₂ :=
  (HNFiltration.single C T.obj₁ φ₁ h₁).appendFactor C T hT (.refl _) (.refl _) φ₂ h₂
    fun _ ↦ hφ

lemma HNFiltration.ofTriangle_n (P : ℝ → ObjectProperty C) (T : Triangle C)
    (hT : T ∈ distTriang C) {φ₁ φ₂ : ℝ} (h₁ : P φ₁ T.obj₁) (h₂ : P φ₂ T.obj₃) (hφ : φ₂ < φ₁) :
    (HNFiltration.ofTriangle P T hT h₁ h₂ hφ).n = 2 :=
  rfl

lemma HNFiltration.ofTriangle_factor_zero (P : ℝ → ObjectProperty C) (T : Triangle C)
    (hT : T ∈ distTriang C) {φ₁ φ₂ : ℝ} (h₁ : P φ₁ T.obj₁) (h₂ : P φ₂ T.obj₃) (hφ : φ₂ < φ₁) :
    (HNFiltration.ofTriangle P T hT h₁ h₂ hφ).factor ⟨0, by show 0 < 2; norm_num⟩ = T.obj₁ :=
  rfl

lemma HNFiltration.ofTriangle_factor_one (P : ℝ → ObjectProperty C) (T : Triangle C)
    (hT : T ∈ distTriang C) {φ₁ φ₂ : ℝ} (h₁ : P φ₁ T.obj₁) (h₂ : P φ₂ T.obj₃) (hφ : φ₂ < φ₁) :
    (HNFiltration.ofTriangle P T hT h₁ h₂ hφ).factor ⟨1, by show 1 < 2; norm_num⟩ = T.obj₃ :=
  rfl

lemma HNFiltration.ofTriangle_φ_zero (P : ℝ → ObjectProperty C) (T : Triangle C)
    (hT : T ∈ distTriang C) {φ₁ φ₂ : ℝ} (h₁ : P φ₁ T.obj₁) (h₂ : P φ₂ T.obj₃) (hφ : φ₂ < φ₁) :
    (HNFiltration.ofTriangle P T hT h₁ h₂ hφ).φ ⟨0, by show 0 < 2; norm_num⟩ = φ₁ :=
  rfl

lemma HNFiltration.ofTriangle_φ_one (P : ℝ → ObjectProperty C) (T : Triangle C)
    (hT : T ∈ distTriang C) {φ₁ φ₂ : ℝ} (h₁ : P φ₁ T.obj₁) (h₂ : P φ₂ T.obj₃) (hφ : φ₂ < φ₁) :
    (HNFiltration.ofTriangle P T hT h₁ h₂ hφ).φ ⟨1, by show 1 < 2; norm_num⟩ = φ₂ :=
  rfl

/-- **A brick is not a sum of two nonzero objects.** If every endomorphism of `P` is zero or an
isomorphism, `P` is not isomorphic to `X ⊞ Y` with `X` and `Y` nonzero. -/
theorem not_nonempty_iso_biprod {P X Y : C} (hP : ∀ f : P ⟶ P, f = 0 ∨ IsIso f)
    (hX : ¬IsZero X) (hY : ¬IsZero Y) : ¬Nonempty (P ≅ X ⊞ Y) := by
  rintro ⟨e⟩
  rcases hP (e.hom ≫ biprod.fst ≫ biprod.inl ≫ e.inv) with h | h
  · apply hX
    rw [IsZero.iff_id_eq_zero]
    have h' : (biprod.fst ≫ biprod.inl : X ⊞ Y ⟶ X ⊞ Y) = 0 := by
      simpa using e.inv ≫= h =≫ e.hom
    simpa using biprod.inl ≫= h' =≫ biprod.fst
  · apply hY
    rw [IsZero.iff_id_eq_zero]
    have : IsIso ((biprod.fst ≫ biprod.inl : X ⊞ Y ⟶ X ⊞ Y)) := by
      have : (biprod.fst ≫ biprod.inl : X ⊞ Y ⟶ X ⊞ Y) =
          e.inv ≫ (e.hom ≫ biprod.fst ≫ biprod.inl ≫ e.inv) ≫ e.hom := by simp
      rw [this]
      infer_instance
    have hinr : (biprod.inr : Y ⟶ X ⊞ Y) = 0 := by
      rw [← cancel_mono ((biprod.fst ≫ biprod.inl : X ⊞ Y ⟶ X ⊞ Y))]
      simp
    rw [← biprod.inr_snd, hinr, zero_comp]

/-- **The factors of a filtration do not determine its image.** Let `A → E → B → A⟦1⟧` be
distinguished with `A` semistable of phase `φ₁`, `B` semistable of phase `φ₂ < φ₁`, and let
`Φ` be an additive autoequivalence such that `Φ E` has only zero and invertible endomorphisms
while `Φ A` and `Φ B` are nonzero. Then `E` and `A ⊞ B` have HN filtrations with factors `A`, `B`
of phases `φ₁`, `φ₂`, but `Φ E` is not isomorphic to `Φ (A ⊞ B)`. -/
theorem successive_split (P : ℝ → ObjectProperty C) (T : Triangle C) (hT : T ∈ distTriang C)
    {φ₁ φ₂ : ℝ} (h₁ : P φ₁ T.obj₁) (h₂ : P φ₂ T.obj₃) (hφ : φ₂ < φ₁)
    (Φ : C ⥤ C) [Φ.IsEquivalence] [Φ.Additive]
    (hE : ∀ f : Φ.obj T.obj₂ ⟶ Φ.obj T.obj₂, f = 0 ∨ IsIso f)
    (hA : ¬IsZero (Φ.obj T.obj₁)) (hB : ¬IsZero (Φ.obj T.obj₃)) :
    (∃ F₁ : HNFiltration C P T.obj₂, ∃ F₂ : HNFiltration C P (T.obj₁ ⊞ T.obj₃),
      ∃ h : F₁.n = F₂.n, ∀ i, F₁.φ i = F₂.φ (Fin.cast h i) ∧
        Nonempty (F₁.factor i ≅ F₂.factor (Fin.cast h i))) ∧
      ¬Nonempty (Φ.obj T.obj₂ ≅ Φ.obj (T.obj₁ ⊞ T.obj₃)) := by
  refine ⟨⟨HNFiltration.ofTriangle P T hT h₁ h₂ hφ,
    HNFiltration.ofTriangle P _ (binaryBiproductTriangle_distinguished T.obj₁ T.obj₃) h₁ h₂ hφ,
    rfl, fun i ↦ ?_⟩, ?_⟩
  · fin_cases i
    · exact ⟨rfl, ⟨.refl _⟩⟩
    · exact ⟨rfl, ⟨.refl _⟩⟩
  · rintro ⟨e⟩
    have := preservesBinaryBiproduct_of_preservesBinaryProduct (F := Φ) (X := T.obj₁)
      (Y := T.obj₃)
    exact not_nonempty_iso_biprod hE hA hB ⟨e ≪≫ Φ.mapBiprod _ _⟩

end CategoryTheory.Triangulated
