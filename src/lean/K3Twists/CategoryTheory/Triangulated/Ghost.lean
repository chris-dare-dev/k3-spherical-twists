/-
Copyright (c) 2026 Chris Dare. All rights reserved.
Released under the MIT license.
-/
import Mathlib.CategoryTheory.ObjectProperty.Retract
import Mathlib.CategoryTheory.Triangulated.Subcategory

/-!
# The ghost lemma

Let `C` be a pretriangulated category and `P` a property of objects. A morphism `f : X ⟶ Y` is a
`P`-*ghost* if `g ≫ f = 0` for every morphism `g : W ⟶ X` from an object `W` of `P`
(`ObjectProperty.IsGhost`). The objects reached from `P` by `n` extensions are
`P.extensionProductIter n` (Mathlib): `n + 1` layers of `P`. The **ghost lemma**
(Christensen, *Ideals in triangulated categories*, Adv. Math. 136 (1998), Theorem 8.3; Kelly's
form) says that a composite of `n + 1` ghosts kills every morphism from such an object:

  `g ≫ f_{n+1} ≫ ⋯ ≫ f₁ = 0` for `g : W ⟶ X`, `W ∈ P^{*(n+1)}`
  (`ObjectProperty.comp_eq_zero_of_isGhostComp`),

and the same for retracts of such objects (`ObjectProperty.comp_eq_zero_of_retractClosure`). The
proof is the induction on the extensions: in a triangle `A → W → B → A⟦1⟧` with `A ∈ P`, the map
`g ≫ f₁` vanishes on `A`, so it factors through `B`, which has one layer fewer.

For an object `S`, the objects built from the shifts of `S` by finite direct sums and isomorphisms
(`ObjectProperty.shiftSum S`) are the first level of `thick(S)`. A morphism that induces zero on
`Hom(S⟦i⟧, -)` for every `i` is a ghost for them (`ObjectProperty.isGhost_shiftSum`), so a
composite of `ℓ` such morphisms kills `Hom(W, -)` for `W` in the `ℓ`-th level of `thick(S)`, up to
retracts (`ObjectProperty.comp_eq_zero_of_thickLevel`).
-/

namespace CategoryTheory

open Limits Pretriangulated

variable {C : Type*} [Category C] [HasZeroObject C] [HasShift C ℤ] [Preadditive C]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]

namespace ObjectProperty

variable (P : ObjectProperty C)

/-- A `P`-ghost: a morphism `f` with `g ≫ f = 0` for every morphism `g` from an object of
`P`. -/
def IsGhost {X Y : C} (f : X ⟶ Y) : Prop :=
  ∀ ⦃W : C⦄, P W → ∀ g : W ⟶ X, g ≫ f = 0

/-- Composites of `n + 1` `P`-ghosts. -/
def IsGhostComp : ℕ → ∀ {X Y : C}, (X ⟶ Y) → Prop
  | 0, _, _, f => P.IsGhost f
  | n + 1, X, Y, f => ∃ (Z : C) (f₁ : X ⟶ Z) (f₂ : Z ⟶ Y),
      P.IsGhost f₁ ∧ IsGhostComp n f₂ ∧ f = f₁ ≫ f₂

omit [HasZeroObject C] [HasShift C ℤ] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] in
lemma isGhostComp_zero {X Y : C} {f : X ⟶ Y} (hf : P.IsGhost f) : P.IsGhostComp 0 f := hf

omit [HasZeroObject C] [HasShift C ℤ] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] in
lemma isGhostComp_succ {X Y Z : C} {f₁ : X ⟶ Y} {f₂ : Y ⟶ Z} {n : ℕ} (h₁ : P.IsGhost f₁)
    (h₂ : P.IsGhostComp n f₂) : P.IsGhostComp (n + 1) (f₁ ≫ f₂) :=
  ⟨Y, f₁, f₂, h₁, h₂, rfl⟩

/-- **The ghost lemma.** A composite of `n + 1` `P`-ghosts kills every morphism from an object
reached from `P` by `n` extensions. -/
theorem comp_eq_zero_of_isGhostComp (n : ℕ) {W : C} (hW : P.extensionProductIter n W) {X Y : C}
    {f : X ⟶ Y} (hf : P.IsGhostComp n f) (g : W ⟶ X) : g ≫ f = 0 := by
  induction n generalizing W X Y f g with
  | zero => exact hf hW g
  | succ n ih =>
    rw [extensionProductIter_succ] at hW
    obtain ⟨A, B, u, v, w, hT, hA, hB⟩ := hW
    obtain ⟨Z, f₁, f₂, h₁, h₂, rfl⟩ := hf
    -- `u ≫ g ≫ f₁ = 0` because `A ∈ P`, so `g ≫ f₁` factors through `v : W ⟶ B`
    obtain ⟨k, hk⟩ := Triangle.yoneda_exact₂ _ hT (g ≫ f₁) (by
      simpa only [Triangle.mk_mor₁, Category.assoc] using h₁ hA (u ≫ g))
    simp only [Triangle.mk_obj₂, Triangle.mk_obj₃, Triangle.mk_mor₂] at k hk
    rw [← Category.assoc, hk, Category.assoc, ih hB h₂ k, comp_zero]

/-- The ghost lemma for retracts of objects reached from `P` by `n` extensions. -/
theorem comp_eq_zero_of_retractClosure (n : ℕ) {W : C}
    (hW : (P.extensionProductIter n).retractClosure W) {X Y : C} {f : X ⟶ Y}
    (hf : P.IsGhostComp n f) (g : W ⟶ X) : g ≫ f = 0 := by
  obtain ⟨W', hW', ⟨e⟩⟩ := hW
  have h := P.comp_eq_zero_of_isGhostComp n hW' hf (e.r ≫ g)
  calc g ≫ f = (e.i ≫ e.r) ≫ g ≫ f := by rw [e.retract, Category.id_comp]
    _ = e.i ≫ (e.r ≫ g) ≫ f := by simp only [Category.assoc]
    _ = 0 := by rw [h, comp_zero]

/-! ### The first level of `thick(S)` -/

/-- The first level of `thick(S)`: the objects built from the shifts `S⟦i⟧` by zero objects,
binary direct sums and isomorphisms. -/
inductive IsShiftSum (S : C) : C → Prop
  | zero {X : C} : IsZero X → IsShiftSum S X
  | shift (i : ℤ) : IsShiftSum S (S⟦i⟧)
  | biprod {X Y : C} : IsShiftSum S X → IsShiftSum S Y → IsShiftSum S (X ⊞ Y)
  | ofIso {X Y : C} : (X ≅ Y) → IsShiftSum S X → IsShiftSum S Y

/-- `IsShiftSum S` as a property of objects. -/
def shiftSum (S : C) : ObjectProperty C := IsShiftSum S

/-- A morphism inducing zero on `Hom(S⟦i⟧, -)` for every `i` is a ghost for the first level of
`thick(S)`. -/
theorem isGhost_shiftSum {S X Y : C} {f : X ⟶ Y}
    (hf : ∀ (i : ℤ) (g : S⟦i⟧ ⟶ X), g ≫ f = 0) : (shiftSum S).IsGhost f := by
  intro W hW
  change IsShiftSum S W at hW
  induction hW with
  | zero hZ => intro g; rw [hZ.eq_of_src g 0, zero_comp]
  | shift i => exact hf i
  | biprod _ _ ihX ihY =>
    intro g
    have h1 := ihX (biprod.inl ≫ g)
    have h2 := ihY (biprod.inr ≫ g)
    simp only [Category.assoc] at h1 h2
    rw [← Category.id_comp g, ← biprod.total, Preadditive.add_comp, Preadditive.add_comp]
    simp only [Category.assoc, h1, h2, comp_zero, add_zero]
  | ofIso e _ ih =>
    intro g
    have h := ih (e.hom ≫ g)
    simp only [Category.assoc] at h
    rw [← Category.id_comp g, ← e.inv_hom_id]
    simp only [Category.assoc, h, comp_zero]

/-- The `(n + 1)`-th level of `thick(S)`: retracts of objects built from `n + 1` layers of
`shiftSum S`. -/
def thickLevel (S : C) (n : ℕ) : ObjectProperty C :=
  ((shiftSum S).extensionProductIter n).retractClosure

/-- **The ghost lemma for `thick(S)`.** If `W` lies in the `(n + 1)`-th level of `thick(S)` and
`f` is a composite of `n + 1` morphisms each inducing zero on `Hom(S⟦i⟧, -)` for every `i`, then
`Hom(W, -)` kills `f`. -/
theorem comp_eq_zero_of_thickLevel {S : C} (n : ℕ) {W : C} (hW : thickLevel S n W) {X Y : C}
    {f : X ⟶ Y} (hf : (shiftSum S).IsGhostComp n f) (g : W ⟶ X) : g ≫ f = 0 :=
  (shiftSum S).comp_eq_zero_of_retractClosure n hW hf g

/-- A composite `f₁ ≫ ⋯ ≫ f_{n+1}` of morphisms each inducing zero on every `Hom(S⟦i⟧, -)` is a
composite of `n + 1` ghosts for the first level of `thick(S)`. -/
theorem isGhostComp_shiftSum_comp {S : C} {n : ℕ} {X Y Z : C} {f₁ : X ⟶ Y} {f : Y ⟶ Z}
    (h₁ : ∀ (i : ℤ) (g : S⟦i⟧ ⟶ X), g ≫ f₁ = 0) (hf : (shiftSum S).IsGhostComp n f) :
    (shiftSum S).IsGhostComp (n + 1) (f₁ ≫ f) :=
  isGhostComp_succ _ (isGhost_shiftSum h₁) hf

end ObjectProperty

end CategoryTheory
