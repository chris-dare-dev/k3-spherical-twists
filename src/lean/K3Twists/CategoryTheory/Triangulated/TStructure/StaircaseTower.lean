/-
Copyright (c) 2026 Chris Dare. All rights reserved.
Released under the MIT license.
-/
import K3Twists.CategoryTheory.Triangulated.TStructure.PrefixTower

/-!
# The cohomology of a staircase tower

Let `F : C ⥤ A` be a homological functor from a pretriangulated category to an abelian category,
with cohomology `H^j = F.shift j`. A **staircase tower** is a tower `X₀ → X₁ → X₂ → ⋯` of
distinguished triangles `X_i → X_{i+1} → N_i → X_i⟦1⟧` in which `X₀` lives in degrees `≤ 0` and
the cone `N_i` lives in the two degrees `i, i + 1`. This is the shape of the prefixes of a twist
word on a point when each active letter adds a cone in the two degrees just above the old ones.
The prefix-tower lemma (`CategoryTheory.Functor.tower_iso_of_lt`,
`CategoryTheory.Functor.tower_isIso_of_gt`, `CategoryTheory.Functor.shortExact_shift`) reads the
cohomology of `X_n`:

* `H^j X_n = 0` for `j > n` (`Functor.staircase_isZero_of_gt`);
* `H^j X_n ≅ H^j X₀` for `j < 0` (`Functor.staircase_iso_of_neg`);
* `H^n X_n ≅ H^n N_{n-1}` (`Functor.staircase_iso_top`);
* in each degree `0 ≤ j < n`, `H^j X_n` is an extension of `H^j N_j` by `H^j X_j`, which is
  `H^0 X₀` for `j = 0` and `H^j N_{j-1}` for `j ≥ 1` (`Functor.staircase_shortExact`); it
  **splits** when `Ext¹` vanishes between the two (`Functor.staircase_isSplitExtension`).

`Ext¹(X₃, X₁) = 0` is stated in the Yoneda form `CategoryTheory.ExtOneVanishing X₃ X₁`: every
short exact sequence `0 → X₁ → Y → X₃ → 0` splits. In the heart of a t-structure it follows from
`Hom(X₃, X₁⟦1⟧) = 0` in the triangulated category
(`CategoryTheory.Triangulated.TStructure.extOneVanishing_of_hom_eq_zero`). A split extension is
recorded by `CategoryTheory.IsSplitExtension P Y Q`, and then `Y ≅ P ⊞ Q`
(`CategoryTheory.IsSplitExtension.nonempty_iso_biprod`).
-/

universe v u v' u'

open CategoryTheory Category Limits Pretriangulated

namespace CategoryTheory

section Splitting

variable {A : Type u'} [Category.{v'} A] [Preadditive A]

/-- **`Ext¹(X₃, X₁)` vanishes** in the Yoneda sense: every short exact sequence
`0 → X₁ → Y → X₃ → 0`, with ends isomorphic to `X₁` and `X₃`, splits. -/
def ExtOneVanishing (X₃ X₁ : A) : Prop :=
  ∀ S : ShortComplex A, S.ShortExact → Nonempty (S.X₁ ≅ X₁) → Nonempty (S.X₃ ≅ X₃) →
    Nonempty S.Splitting

/-- **`Y` is a split extension of `Q` by `P`**: there is a split short exact sequence
`0 → P → Y → Q → 0`. -/
def IsSplitExtension (P Y Q : A) : Prop :=
  ∃ (i : P ⟶ Y) (q : Y ⟶ Q) (w : i ≫ q = 0), Nonempty (ShortComplex.mk i q w).Splitting

/-- A split short complex makes its middle term a split extension of any objects isomorphic to its
ends. -/
theorem isSplitExtension_of_splitting {S : ShortComplex A} (s : S.Splitting) {P Y Q : A}
    (e₁ : S.X₁ ≅ P) (e₂ : S.X₂ ≅ Y) (e₃ : S.X₃ ≅ Q) : IsSplitExtension P Y Q := by
  refine ⟨e₁.inv ≫ S.f ≫ e₂.hom, e₂.inv ≫ S.g ≫ e₃.hom, by simp, ⟨s.ofIso ?_⟩⟩
  exact ShortComplex.isoMk e₁ e₂ e₃ (by simp) (by simp)

/-- A split extension is a biproduct: `Y ≅ P ⊞ Q`. -/
theorem IsSplitExtension.nonempty_iso_biprod {P Y Q : A} (h : IsSplitExtension P Y Q)
    [HasBinaryBiproduct P Q] : Nonempty (Y ≅ P ⊞ Q) := by
  obtain ⟨i, q, w, ⟨s⟩⟩ := h
  exact ⟨s.isoBinaryBiproduct⟩

theorem IsSplitExtension.of_iso {P Y Y' Q : A} (h : IsSplitExtension P Y Q) (e : Y ≅ Y') :
    IsSplitExtension P Y' Q := by
  obtain ⟨i, q, w, ⟨s⟩⟩ := h
  exact isSplitExtension_of_splitting s (Iso.refl _) e (Iso.refl _)

end Splitting

namespace Functor

variable {C : Type u} [Category.{v} C] [HasZeroObject C] [HasShift C ℤ] [Preadditive C]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]
  {A : Type u'} [Category.{v'} A] [Abelian A] (F : C ⥤ A) [F.IsHomological] [F.ShiftSequence ℤ]
  {X N : ℕ → C} (f : ∀ i, X i ⟶ X (i + 1)) (p : ∀ i, X (i + 1) ⟶ N i)
  (δ : ∀ i, N i ⟶ (X i)⟦(1 : ℤ)⟧) (hT : ∀ i, Triangle.mk (f i) (p i) (δ i) ∈ distTriang C)

include hT

/-- **The top degree of a staircase tower**: `H^j X_n = 0` for `j > n`. -/
theorem staircase_isZero_of_gt (h₀ : ∀ j > (0 : ℤ), IsZero ((F.shift j).obj (X 0)))
    (hhi : ∀ i : ℕ, ∀ j > (i : ℤ) + 1, IsZero ((F.shift j).obj (N i))) (n : ℕ) {j : ℤ}
    (hj : (n : ℤ) < j) : IsZero ((F.shift j).obj (X n)) :=
  F.tower_isZero_of_gt f p δ hT (g := fun i => (i : ℤ)) Nat.mono_cast (by simpa using h₀)
    (fun i j hj => hhi i j (by push_cast at hj; omega)) n j hj

/-- **The negative degrees of a staircase tower** are those of `X₀`: `H^j X_n ≅ H^j X₀` for
`j < 0`. -/
theorem staircase_iso_of_neg (hlo : ∀ i : ℕ, ∀ j < (i : ℤ), IsZero ((F.shift j).obj (N i)))
    {j : ℤ} (hj : j < 0) (n : ℕ) : Nonempty ((F.shift j).obj (X n) ≅ (F.shift j).obj (X 0)) :=
  (F.tower_iso_of_lt f p δ hT (g := fun i => (i : ℤ)) Nat.mono_cast hlo (i := 0)
    (by simpa using hj) n (Nat.zero_le n)).map Iso.symm

/-- **The top row of a staircase tower**: `H^{n+1} X_{n+1} ≅ H^{n+1} N_n`. -/
theorem staircase_iso_top (h₀ : ∀ j > (0 : ℤ), IsZero ((F.shift j).obj (X 0)))
    (hhi : ∀ i : ℕ, ∀ j > (i : ℤ) + 1, IsZero ((F.shift j).obj (N i))) (n : ℕ) :
    IsIso ((F.shift ((n : ℤ) + 1)).map (p n)) :=
  F.isIso_shift_map_mor₂_of_gt (hT n) (fun j hj => F.staircase_isZero_of_gt f p δ hT h₀ hhi n hj)
    (by omega)

/-- **The rows of a staircase tower are stationary**: `H^j X_{j+1} ≅ H^j X_n` for `j < n`. -/
theorem staircase_iso_of_lt (hlo : ∀ i : ℕ, ∀ j < (i : ℤ), IsZero ((F.shift j).obj (N i)))
    {j n : ℕ} (hj : j < n) :
    Nonempty ((F.shift (j : ℤ)).obj (X (j + 1)) ≅ (F.shift (j : ℤ)).obj (X n)) :=
  F.tower_iso_of_lt f p δ hT (g := fun i => (i : ℤ)) Nat.mono_cast hlo (i := j + 1)
    (by push_cast; omega) n hj

/-- **The shared degree**: `0 → H^j X_j → H^j X_{j+1} → H^j N_j → 0` is short exact. -/
theorem staircase_shortExact (h₀ : ∀ j > (0 : ℤ), IsZero ((F.shift j).obj (X 0)))
    (hlo : ∀ i : ℕ, ∀ j < (i : ℤ), IsZero ((F.shift j).obj (N i)))
    (hhi : ∀ i : ℕ, ∀ j > (i : ℤ) + 1, IsZero ((F.shift j).obj (N i))) (j : ℕ) :
    (ShortComplex.mk _ _ (F.homologySequence_comp _ (hT j) (j : ℤ))).ShortExact :=
  F.shortExact_shift (hT j) (hlo j) (fun _ hj' => F.staircase_isZero_of_gt f p δ hT h₀ hhi j hj')

/-- **The rows of a staircase tower split** when `Ext¹` vanishes: for `j < n`, if
`H^j X_j ≅ P`, `H^j N_j ≅ Q` and `Ext¹(Q, P) = 0`, then `H^j X_n` is a split extension of `Q` by
`P`. -/
theorem staircase_isSplitExtension (h₀ : ∀ j > (0 : ℤ), IsZero ((F.shift j).obj (X 0)))
    (hlo : ∀ i : ℕ, ∀ j < (i : ℤ), IsZero ((F.shift j).obj (N i)))
    (hhi : ∀ i : ℕ, ∀ j > (i : ℤ) + 1, IsZero ((F.shift j).obj (N i))) {j n : ℕ} (hj : j < n)
    {P Q : A} (eP : Nonempty ((F.shift (j : ℤ)).obj (X j) ≅ P))
    (eQ : Nonempty ((F.shift (j : ℤ)).obj (N j) ≅ Q)) (hExt : ExtOneVanishing Q P) :
    IsSplitExtension P ((F.shift (j : ℤ)).obj (X n)) Q := by
  obtain ⟨s⟩ := hExt _ (F.staircase_shortExact f p δ hT h₀ hlo hhi j) eP eQ
  obtain ⟨e₁⟩ := eP
  obtain ⟨e₃⟩ := eQ
  obtain ⟨e₂⟩ := F.staircase_iso_of_lt f p δ hT hlo hj
  exact isSplitExtension_of_splitting s e₁ e₂ e₃

/-- The term `H^{j+1} X_{j+1}` of the next row is the top of the cone `N_j`. -/
theorem staircase_nonempty_iso_top (h₀ : ∀ j > (0 : ℤ), IsZero ((F.shift j).obj (X 0)))
    (hhi : ∀ i : ℕ, ∀ j > (i : ℤ) + 1, IsZero ((F.shift j).obj (N i))) (j : ℕ) :
    Nonempty ((F.shift (((j + 1 : ℕ)) : ℤ)).obj (X (j + 1)) ≅
      (F.shift (((j + 1 : ℕ)) : ℤ)).obj (N j)) := by
  have := F.staircase_iso_top f p δ hT h₀ hhi j
  push_cast
  exact ⟨asIso ((F.shift ((j : ℤ) + 1)).map (p j))⟩

end Functor

namespace Triangulated.TStructure

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasZeroObject C] [HasShift C ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] [IsTriangulated C]
  (t : TStructure C) (H : Type u') [Category.{v'} H] [Preadditive H] [t.Heart H]

/-- **In a heart, `Ext¹` vanishes when `Hom(X₃, X₁⟦1⟧)` does**: if every morphism
`X₃ → X₁⟦1⟧` in `C` is zero, every short exact sequence `0 → X₁ → Y → X₃ → 0` of the heart
splits. -/
theorem extOneVanishing_of_hom_eq_zero {X₃ X₁ : H}
    (hExt : ∀ φ : t.ιHeart.obj X₃ ⟶ (t.ιHeart.obj X₁)⟦(1 : ℤ)⟧, φ = 0) :
    letI := t.heartAbelian' H
    ExtOneVanishing X₃ X₁ := by
  letI := t.heartAbelian' H
  intro S hS ⟨e₁⟩ ⟨e₃⟩
  refine t.nonempty_splitting_of_shortExact H hS fun φ => ?_
  have h := hExt ((t.ιHeart.map e₃.inv) ≫ φ ≫ (t.ιHeart.map e₁.hom)⟦(1 : ℤ)⟧')
  have : φ = t.ιHeart.map e₃.hom ≫ (t.ιHeart.map e₃.inv ≫ φ ≫
      (t.ιHeart.map e₁.hom)⟦(1 : ℤ)⟧') ≫ (t.ιHeart.map e₁.inv)⟦(1 : ℤ)⟧' := by
    simp only [assoc, ← Functor.map_comp, ← Functor.map_comp_assoc, Iso.hom_inv_id,
      Functor.map_id, comp_id, id_comp]
  rw [this, h, zero_comp, comp_zero]

end Triangulated.TStructure

end CategoryTheory
