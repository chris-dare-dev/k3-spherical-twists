/-
Copyright (c) 2026 Chris Dare. All rights reserved.
Released under the MIT license.
-/
import K3Twists.CategoryTheory.ObjectProperty.Coreflection
import K3Twists.CategoryTheory.Triangulated.TStructure.Tilting
import Mathlib.CategoryTheory.ObjectProperty.Orthogonal

/-!
# A bounded heart between `A` and `A[1]`: aisles from hearts, and torsion triangles

Let `t` and `t'` be t-structures on a triangulated category, in Mathlib's cohomological
convention (`t.le 0` is the aisle `D^{≤0}`), with hearts `A` and `A'`. The converse of the
tilting theorem (`TStructure.exists_distTriang_heart_of_le`) asks for the inclusion of aisles
`D_t^{≤ -1} ⊆ D_{t'}^{≤ 0} ⊆ D_t^{≤ 0}`. For a bounded `t'` this follows from the inclusion of
hearts `A' ⊆ D_t^{[-1, 0]}`:

* `TStructure.le_le_of_heart_le`: if `t'` is bounded and `A' ⊆ D_t^{≤ 0}`, then
  `D_{t'}^{≤ 0} ⊆ D_t^{≤ 0}`;
* `TStructure.ge_le_of_heart_le`: if `t'` is bounded and `A' ⊆ D_t^{≥ -1}`, then
  `D_{t'}^{≥ 0} ⊆ D_t^{≥ -1}`, so `D_t^{≤ -1} ⊆ D_{t'}^{≤ 0}`
  (`TStructure.le_neg_one_le_of_heart_le`);
* `TStructure.heart_eq_of_heart_le`: if `t'` is bounded and `A' ⊆ A`, then `A' = A`.

Both are inductions on the bounds of an object along its `t'`-truncation triangles. So every
object of `A` has a torsion triangle `X₁ → X → X₃ → X₁⟦1⟧` with `X₁ ∈ A ∩ A'` and
`X₃ ∈ A ∩ D_{t'}^{≥ 1}` (`TStructure.exists_distTriang_heart_of_heart_le`).

A torsion triangle is a coreflection (`TStructure.isCoreflection_of_distTriang`): if
`X₁ → X → X₃ → X₁⟦1⟧` is distinguished, `X₁` lies in a class `T` of objects of `D_t^{≤ 0}`, and
`X₃` lies in `D_t^{≥ 0}` and receives no nonzero morphism from `T`, then `X₁ → X` is a
coreflection of `X` into `T`. This is the triangulated form of
`ObjectProperty.isCoreflection_of_shortExact`.

## Tags

t-structure, heart, bounded, aisle, tilting, torsion triangle, coreflection
-/

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated

universe v u

namespace CategoryTheory.Triangulated.TStructure

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasZeroObject C] [HasShift C ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]

/-! ### Aisles from hearts -/

section Aisles

variable [IsTriangulated C] {t t' : TStructure C}

/-- **Aisles from hearts.** If `t'` is bounded and its heart lies in `D_t^{≤ 0}`, then
`D_{t'}^{≤ 0} ⊆ D_t^{≤ 0}`: an object of `D_{t'}^{≤ 0} ∩ D_{t'}^{≥ -n}` is an extension of
an object of the heart of `t'` by an object of `D_{t'}^{≤ -1} ∩ D_{t'}^{≥ -n}`, by induction
on `n`. -/
theorem le_le_of_heart_le (hb : ∀ X, t'.bounded X) (h : t'.heart ≤ t.le 0) :
    t'.le 0 ≤ t.le 0 := by
  have key : ∀ n : ℕ, ∀ X, t'.le 0 X → t'.ge (-(n : ℤ)) X → t.le 0 X := by
    intro n
    induction n with
    | zero => exact fun X hX hX' => h X ⟨hX, by simpa using hX'⟩
    | succ n ih =>
      intro X hX hX'
      have : t'.IsLE X 0 := ⟨hX⟩
      have : t'.IsGE X (-((n + 1 : ℕ) : ℤ)) := ⟨hX'⟩
      have hT := t'.triangleLTGE_distinguished 0 X
      have h₁ : t'.IsLE ((t'.truncLT 0).obj X) (-1) := t'.isLE_truncLT_obj ..
      have h₁' : t'.IsLE (((t'.truncLT 0).obj X)⟦(-1 : ℤ)⟧) 0 :=
        t'.isLE_shift _ (-1) (-1) 0
      have h₁'' : t'.IsGE (((t'.truncLT 0).obj X)⟦(-1 : ℤ)⟧) (-(n : ℤ)) :=
        t'.isGE_shift _ (-((n + 1 : ℕ) : ℤ)) (-1) (-(n : ℤ)) (by omega)
      have h₂ : t.IsLE (((t'.truncLT 0).obj X)⟦(-1 : ℤ)⟧) 0 := ⟨ih _ h₁'.le h₁''.ge⟩
      have h₃ : t.IsLE ((t'.truncLT 0).obj X) (-1) := t.isLE_of_shift _ (-1) (-1) 0
      have h₄ : t.IsLE ((t'.truncGE 0).obj X) 0 :=
        ⟨h _ ⟨(inferInstance : t'.IsLE ((t'.truncGE 0).obj X) 0).le,
          (inferInstance : t'.IsGE ((t'.truncGE 0).obj X) 0).ge⟩⟩
      exact (t.isLE₂ _ hT 0 (t.isLE_of_le ((t'.truncLT 0).obj X) (-1) 0) h₄).le
  intro X hX
  obtain ⟨⟨m, hm⟩, -⟩ := hb X
  exact key (-m).toNat X hX (t'.ge_antitone (by omega) _ hm.ge)

/-- **Coaisles from hearts.** If `t'` is bounded and its heart lies in `D_t^{≥ -1}`, then
`D_{t'}^{≥ 0} ⊆ D_t^{≥ -1}`: an object of `D_{t'}^{≥ 0} ∩ D_{t'}^{≤ n}` is an extension of an
object of `D_{t'}^{≥ 1} ∩ D_{t'}^{≤ n}` by an object of the heart of `t'`, by induction on
`n`. -/
theorem ge_le_of_heart_le (hb : ∀ X, t'.bounded X) (h : t'.heart ≤ t.ge (-1)) :
    t'.ge 0 ≤ t.ge (-1) := by
  have key : ∀ n : ℕ, ∀ X, t'.ge 0 X → t'.le (n : ℤ) X → t.ge (-1) X := by
    intro n
    induction n with
    | zero => exact fun X hX hX' => h X ⟨by simpa using hX', hX⟩
    | succ n ih =>
      intro X hX hX'
      have : t'.IsGE X 0 := ⟨hX⟩
      have : t'.IsLE X ((n + 1 : ℕ) : ℤ) := ⟨hX'⟩
      have hT := t'.triangleLTGE_distinguished 1 X
      have h₁ : t'.IsLE ((t'.truncLT 1).obj X) 0 := t'.isLE_truncLT_obj ..
      have h₁' : t.IsGE ((t'.truncLT 1).obj X) (-1) :=
        ⟨h _ ⟨h₁.le, (inferInstance : t'.IsGE ((t'.truncLT 1).obj X) 0).ge⟩⟩
      have h₃ : t'.IsGE ((t'.truncGE 1).obj X) 1 := t'.isGE_truncGE_obj ..
      have h₃' : t'.IsGE (((t'.truncGE 1).obj X)⟦(1 : ℤ)⟧) 0 := t'.isGE_shift _ 1 1 0
      have h₃'' : t'.IsLE (((t'.truncGE 1).obj X)⟦(1 : ℤ)⟧) (n : ℤ) :=
        t'.isLE_shift _ ((n + 1 : ℕ) : ℤ) 1 (n : ℤ) (by omega)
      have h₄ : t.IsGE (((t'.truncGE 1).obj X)⟦(1 : ℤ)⟧) (-1) := ⟨ih _ h₃'.ge h₃''.le⟩
      have h₅ : t.IsGE ((t'.truncGE 1).obj X) 0 := t.isGE_of_shift _ 0 1 (-1)
      exact (t.isGE₂ _ hT (-1) h₁' (t.isGE_of_ge ((t'.truncGE 1).obj X) (-1) 0)).ge
  intro X hX
  obtain ⟨-, ⟨m, hm⟩⟩ := hb X
  exact key m.toNat X hX (t'.le_monotone (by omega) _ hm.le)

/-- If `t'` is bounded and its heart lies in `D_t^{≥ -1}`, then `D_t^{≤ -1} ⊆ D_{t'}^{≤ 0}`: by
`ge_le_of_heart_le`, `D_{t'}^{≥ 1} ⊆ D_t^{≥ 0}`, which is orthogonal to `D_t^{≤ -1}`. -/
theorem le_neg_one_le_of_heart_le (hb : ∀ X, t'.bounded X) (h : t'.heart ≤ t.ge (-1)) :
    t.le (-1) ≤ t'.le 0 := by
  intro X hX
  have : t.IsLE X (-1) := ⟨hX⟩
  refine ((t'.isLE_iff_orthogonal 0 1 rfl X).2 fun Y f hY => ?_).le
  have : t'.IsGE (Y⟦(1 : ℤ)⟧) 0 := t'.isGE_shift Y 1 1 0
  have : t.IsGE (Y⟦(1 : ℤ)⟧) (-1) := ⟨ge_le_of_heart_le hb h _ this.ge⟩
  have : t.IsGE Y 0 := t.isGE_of_shift Y 0 1 (-1)
  exact t.zero f (-1) 0

/-- **The torsion triangle of a bounded heart between `A` and `A[1]`.** If `t'` is bounded and
its heart `A'` lies in `D_t^{≤ 0} ∩ D_t^{≥ -1}`, every object `X` of the heart `A` of `t` sits in
a distinguished triangle `X₁ → X → X₃ → X₁⟦1⟧` with `X₁` in `A ∩ A'` and `X₃` in `A` and in
`D_{t'}^{≥ 1}`. This is `exists_distTriang_heart_of_le` with the inclusions of aisles from
`le_le_of_heart_le` and `le_neg_one_le_of_heart_le`. -/
theorem exists_distTriang_heart_of_heart_le (hb : ∀ X, t'.bounded X)
    (h : t'.heart ≤ t.le 0 ⊓ t.ge (-1)) {X : C} (hX : t.heart X) :
    ∃ (X₁ X₃ : C) (f : X₁ ⟶ X) (g : X ⟶ X₃) (h : X₃ ⟶ X₁⟦(1 : ℤ)⟧),
      Triangle.mk f g h ∈ distTriang C ∧ t.heart X₁ ∧ t'.heart X₁ ∧ t.heart X₃ ∧
        t'.ge 1 X₃ := by
  have h₁ : t.le (-1) ≤ t'.le 0 := le_neg_one_le_of_heart_le hb fun Y hY => (h Y hY).2
  have h₂ : t'.le 0 ≤ t.le 0 := le_le_of_heart_le hb fun Y hY => (h Y hY).1
  have hge₀ : t.ge 0 ≤ t'.ge 0 := by
    simpa using ge_le_ge_of_le (le_add_le_add h₂ (-1))
  obtain ⟨X₁, X₃, f, g, k, hT, hX₁, hX₁', hX₃, hX₃'⟩ := exists_distTriang_heart_of_le h₁ h₂ hX
  exact ⟨X₁, X₃, f, g, k, hT, hX₁, ⟨hX₁', hge₀ _ hX₁.2⟩, hX₃, hX₃'⟩

/-- **Coaisles from hearts, without a shift.** If `t'` is bounded and its heart lies in
`D_t^{≥ 0}`, then `D_{t'}^{≥ 0} ⊆ D_t^{≥ 0}`, by the induction of `ge_le_of_heart_le`. -/
theorem ge_ge_of_heart_le (hb : ∀ X, t'.bounded X) (h : t'.heart ≤ t.ge 0) :
    t'.ge 0 ≤ t.ge 0 := by
  have key : ∀ n : ℕ, ∀ X, t'.ge 0 X → t'.le (n : ℤ) X → t.ge 0 X := by
    intro n
    induction n with
    | zero => exact fun X hX hX' => h X ⟨by simpa using hX', hX⟩
    | succ n ih =>
      intro X hX hX'
      have : t'.IsGE X 0 := ⟨hX⟩
      have : t'.IsLE X ((n + 1 : ℕ) : ℤ) := ⟨hX'⟩
      have hT := t'.triangleLTGE_distinguished 1 X
      have h₁ : t'.IsLE ((t'.truncLT 1).obj X) 0 := t'.isLE_truncLT_obj ..
      have h₁' : t.IsGE ((t'.truncLT 1).obj X) 0 :=
        ⟨h _ ⟨h₁.le, (inferInstance : t'.IsGE ((t'.truncLT 1).obj X) 0).ge⟩⟩
      have h₃ : t'.IsGE ((t'.truncGE 1).obj X) 1 := t'.isGE_truncGE_obj ..
      have h₃' : t'.IsGE (((t'.truncGE 1).obj X)⟦(1 : ℤ)⟧) 0 := t'.isGE_shift _ 1 1 0
      have h₃'' : t'.IsLE (((t'.truncGE 1).obj X)⟦(1 : ℤ)⟧) (n : ℤ) :=
        t'.isLE_shift _ ((n + 1 : ℕ) : ℤ) 1 (n : ℤ) (by omega)
      have h₄ : t.IsGE (((t'.truncGE 1).obj X)⟦(1 : ℤ)⟧) 0 := ⟨ih _ h₃'.ge h₃''.le⟩
      have h₅ : t.IsGE ((t'.truncGE 1).obj X) 1 := t.isGE_of_shift _ 1 1 0
      exact (t.isGE₂ _ hT 0 h₁' (t.isGE_of_ge ((t'.truncGE 1).obj X) 0 1)).ge
  intro X hX
  obtain ⟨-, ⟨m, hm⟩⟩ := hb X
  exact key m.toNat X hX (t'.le_monotone (by omega) _ hm.le)

/-- **A bounded heart inside a heart is that heart.** If `t'` is bounded and its heart lies in the
heart of `t`, the two hearts are equal: the aisles and coaisles of `t'` lie in those of `t`
(`le_le_of_heart_le`, `ge_ge_of_heart_le`), and an object of the heart of `t` is then orthogonal
to `D_{t'}^{≥ 1}` and to `D_{t'}^{≤ -1}`. -/
theorem heart_eq_of_heart_le (hb : ∀ X, t'.bounded X) (h : t'.heart ≤ t.heart) :
    t'.heart = t.heart := by
  refine le_antisymm h fun X hX => ?_
  have hle : t'.le 0 ≤ t.le 0 := le_le_of_heart_le hb fun Y hY => (h Y hY).1
  have hge : t'.ge 0 ≤ t.ge 0 := ge_ge_of_heart_le hb fun Y hY => (h Y hY).2
  have : t.IsLE X 0 := ⟨hX.1⟩
  have : t.IsGE X 0 := ⟨hX.2⟩
  refine ⟨((t'.isLE_iff_orthogonal 0 1 rfl X).2 fun Y f hY => ?_).le,
    ((t'.isGE_iff_orthogonal (-1) 0 (by omega) X).2 fun Y f hY => ?_).ge⟩
  · have : t'.IsGE (Y⟦(1 : ℤ)⟧) 0 := t'.isGE_shift Y 1 1 0
    have : t.IsGE (Y⟦(1 : ℤ)⟧) 0 := ⟨hge _ this.ge⟩
    have : t.IsGE Y 1 := t.isGE_of_shift Y 1 1 0
    exact t.zero f 0 1
  · have : t'.IsLE (Y⟦(-1 : ℤ)⟧) 0 := t'.isLE_shift Y (-1) (-1) 0
    have : t.IsLE (Y⟦(-1 : ℤ)⟧) 0 := ⟨hle _ this.le⟩
    have : t.IsLE Y (-1) := t.isLE_of_shift Y (-1) (-1) 0
    exact t.zero f (-1) 0

end Aisles

/-! ### Torsion triangles are coreflections -/

/-- **A torsion triangle is a coreflection.** Let `X₁ → X → X₃ → X₁⟦1⟧` be distinguished, `T` a
class of objects of `D_t^{≤ 0}` containing `X₁`, and let `X₃` lie in `D_t^{≥ 0}` and receive no
nonzero morphism from `T`. Then `X₁ → X` is a coreflection of `X` into `T`: a morphism `A → X`
from an object of `T` vanishes on `X₃`, so factors through `X₁`, and uniquely, since
`Hom(A, X₃⟦-1⟧) = 0`. -/
theorem isCoreflection_of_distTriang (t : TStructure C) {T : ObjectProperty C}
    (hT : T ≤ t.le 0) {X₁ X X₃ : C} {f : X₁ ⟶ X} {g : X ⟶ X₃} {h : X₃ ⟶ X₁⟦(1 : ℤ)⟧}
    (hTr : Triangle.mk f g h ∈ distTriang C) (h₁ : T X₁) (h₃ : T.rightOrthogonal X₃)
    (h₃' : t.ge 0 X₃) : T.IsCoreflection f := by
  refine ⟨h₁, fun A hA => ⟨fun a b hab => ?_, fun φ => ?_⟩⟩
  · have : t.IsLE A 0 := ⟨hT _ hA⟩
    have : t.IsGE X₃ 0 := ⟨h₃'⟩
    have : t.IsGE (Triangle.mk f g h).invRotate.obj₁ 1 :=
      (t.isGE_shift X₃ 0 (-1) 1 : t.IsGE (X₃⟦(-1 : ℤ)⟧) 1)
    have hab' : (a - b) ≫ f = 0 := by
      rw [Preadditive.sub_comp, sub_eq_zero]
      exact hab
    obtain ⟨u, hu⟩ := Triangle.coyoneda_exact₂ _ (inv_rot_of_distTriang _ hTr) (a - b) hab'
    have hu' : a - b = 0 := by
      refine hu.trans ?_
      rw [t.zero u 0 1, zero_comp]
      rfl
    exact sub_eq_zero.1 hu'
  · obtain ⟨u, hu⟩ := Triangle.coyoneda_exact₂ _ hTr φ (h₃ (φ ≫ g) hA)
    exact ⟨u, hu.symm⟩

end CategoryTheory.Triangulated.TStructure
