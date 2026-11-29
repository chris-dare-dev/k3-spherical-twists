/-
Copyright (c) 2026 Chris Dare. All rights reserved.
Released under the MIT license.
-/
import Mathlib.CategoryTheory.Triangulated.Functor
import Mathlib.CategoryTheory.Triangulated.TStructure.Heart

/-!
# Reindexing a t-structure, and its image under a triangulated equivalence

Two ways of making a new t-structure from a t-structure `t` on a pretriangulated category `C`,
in the cohomological convention of Mathlib's `Triangulated.TStructure` (`t.le 0` is the aisle
`D^{≤0}`):

* `TStructure.reindex t k`: the aisle `≤ n` is `t.le (n + k)` and the coaisle `≥ n` is
  `t.ge (n + k)`. Its heart is `t.heart.shift k`, the objects `X` with `X⟦k⟧` in the heart of `t`
  (`TStructure.heart_reindex`); for `k = -1` this is the heart `A[1]`.
* `TStructure.image t e` for an equivalence `e : C ≌ D` of pretriangulated categories whose
  functor is triangulated and whose functor and inverse commute with the shift: `X` is `≤ n` when
  `e⁻¹ X` is `≤ n` for `t`, and `≥ n` when `e⁻¹ X` is `≥ n`. Its heart is the image of the heart
  (`TStructure.heart_image`): for an exact autoequivalence `Φ`, the t-structure `Φ(t)` with heart
  `Φ(A)`.

Both preserve boundedness (`TStructure.bounded_reindex`, `TStructure.bounded_image`).

Mathlib has t-structures induced on full subcategories
(`Mathlib/CategoryTheory/Triangulated/TStructure/Induced.lean`), but no
transport along a triangulated equivalence and no reindexing.

## Tags

t-structure, heart, shift, triangulated equivalence
-/

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated

universe v v' u u'

namespace CategoryTheory.Triangulated.TStructure

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasZeroObject C] [HasShift C ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] (t : TStructure C)

/-! ### Reindexing -/

/-- **Reindexing.** The t-structure whose aisle `≤ n` is `t.le (n + k)` and whose coaisle `≥ n`
is `t.ge (n + k)`. Its heart is `t.heart.shift k` (`heart_reindex`). -/
def reindex (k : ℤ) : TStructure C where
  le n := t.le (n + k)
  ge n := t.ge (n + k)
  le_shift n a n' h X hX := t.le_shift (n + k) a (n' + k) (by omega) X hX
  ge_shift n a n' h X hX := t.ge_shift (n + k) a (n' + k) (by omega) X hX
  zero' X Y f hX hY := by
    have : t.IsLE X k := ⟨by simpa using hX⟩
    have : t.IsGE Y (k + 1) := ⟨by simpa [add_comm] using hY⟩
    exact t.zero f k (k + 1) (by omega)
  le_zero_le := t.le_monotone (by omega)
  ge_one_le := t.ge_antitone (by omega)
  exists_triangle_zero_one A := t.exists_triangle A (0 + k) (1 + k) (by omega)

theorem reindex_le (k n : ℤ) : (t.reindex k).le n = t.le (n + k) := rfl

theorem reindex_ge (k n : ℤ) : (t.reindex k).ge n = t.ge (n + k) := rfl

/-- The heart of `t.reindex k` is `t.heart.shift k`: the objects `X` with `X⟦k⟧` in the heart of
`t`. For `k = -1` it is the heart of `t` shifted by one, `A[1]`. -/
theorem heart_reindex (k : ℤ) : (t.reindex k).heart = t.heart.shift k := by
  ext X
  change t.le (0 + k) X ∧ t.ge (0 + k) X ↔ t.le 0 (X⟦k⟧) ∧ t.ge 0 (X⟦k⟧)
  rw [zero_add, ← t.shift_le k 0 k (add_zero k), ← t.shift_ge k 0 k (add_zero k)]
  rfl

/-- Reindexing preserves boundedness. -/
theorem bounded_reindex (hb : ∀ X, t.bounded X) (k : ℤ) (X : C) : (t.reindex k).bounded X := by
  obtain ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ := hb X
  refine ⟨⟨a - k, ⟨?_⟩⟩, ⟨b - k, ⟨?_⟩⟩⟩
  · change t.ge (a - k + k) X
    rw [sub_add_cancel]
    exact ha.ge
  · change t.le (b - k + k) X
    rw [sub_add_cancel]
    exact hb.le

/-! ### The image under a triangulated equivalence -/

section Image

variable {D : Type u'} [Category.{v'} D] [Preadditive D] [HasZeroObject D] [HasShift D ℤ]
  [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D] (e : C ≌ D)
  [e.functor.CommShift ℤ] [e.inverse.CommShift ℤ] [e.functor.IsTriangulated]

/-- **The image of a t-structure under a triangulated equivalence** `e : C ≌ D`: an object `X` of
`D` is `≤ n` when `e⁻¹ X` is `≤ n` for `t`, and `≥ n` when `e⁻¹ X` is `≥ n` for `t`. Its heart is
the image of the heart of `t` (`heart_image`). -/
def image : TStructure D where
  le n := (t.le n).inverseImage e.inverse
  ge n := (t.ge n).inverseImage e.inverse
  le_isClosedUnderIsomorphisms n :=
    ⟨fun f hX => (t.le n).prop_of_iso (e.inverse.mapIso f) hX⟩
  ge_isClosedUnderIsomorphisms n :=
    ⟨fun f hX => (t.ge n).prop_of_iso (e.inverse.mapIso f) hX⟩
  le_shift n a n' h X hX :=
    (t.le n').prop_of_iso ((e.inverse.commShiftIso a).app X).symm (t.le_shift n a n' h _ hX)
  ge_shift n a n' h X hX :=
    (t.ge n').prop_of_iso ((e.inverse.commShiftIso a).app X).symm (t.ge_shift n a n' h _ hX)
  zero' X Y f hX hY := e.inverse.map_injective (by rw [Functor.map_zero]; exact t.zero' _ hX hY)
  le_zero_le _ h := t.le_zero_le _ h
  ge_one_le _ h := t.ge_one_le _ h
  exists_triangle_zero_one A := by
    obtain ⟨X, Y, hX, hY, f, g, h, hT⟩ := t.exists_triangle_zero_one (e.inverse.obj A)
    refine ⟨e.functor.obj X, e.functor.obj Y, (t.le 0).prop_of_iso (e.unitIso.app X) hX,
      (t.ge 1).prop_of_iso (e.unitIso.app Y) hY, e.functor.map f ≫ e.counit.app A,
      e.counitInv.app A ≫ e.functor.map g, e.functor.map h ≫ (e.functor.commShiftIso 1).hom.app X,
      isomorphic_distinguished _ (e.functor.map_distinguished _ hT) _ ?_⟩
    exact Triangle.isoMk _ _ (Iso.refl _) (e.counitIso.app A).symm (Iso.refl _) (by simp)
      (by simp) (by simp)

theorem image_le (n : ℤ) : (t.image e).le n = (t.le n).inverseImage e.inverse := rfl

theorem image_ge (n : ℤ) : (t.image e).ge n = (t.ge n).inverseImage e.inverse := rfl

/-- The heart of the image is the image of the heart: `X` lies in it when `e⁻¹ X` lies in the
heart of `t`. -/
theorem heart_image : (t.image e).heart = t.heart.inverseImage e.inverse := rfl

/-- The image of a bounded t-structure is bounded. -/
theorem bounded_image (hb : ∀ X, t.bounded X) (X : D) : (t.image e).bounded X := by
  obtain ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ := hb (e.inverse.obj X)
  exact ⟨⟨a, ⟨ha.ge⟩⟩, ⟨b, ⟨hb.le⟩⟩⟩

end Image

end CategoryTheory.Triangulated.TStructure
