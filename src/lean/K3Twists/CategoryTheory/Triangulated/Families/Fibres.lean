/-
Copyright (c) 2026 Chris Dare. All rights reserved.
Released under the MIT license.
-/
import Mathlib.CategoryTheory.ObjectProperty.Retract
import Mathlib.CategoryTheory.Triangulated.Functor
import Mathlib.CategoryTheory.Triangulated.Subcategory

/-!
# Properties of families defined by their fibres

Let `D` be the derived category of a family `X × T → T`, and for each point `t` of `T` let
`F t : D ⥤ D t` be the derived restriction to the fibre over the residue field of `t`. Given a
property `P t` of objects of each fibre, the families **all of whose fibres have the property**
form a property `ObjectProperty.ofFibres F P` of objects of `D`. For the families of
semistable objects of one phase, `P t` is "zero or semistable of that phase" over the residue
field of `t`.

The restrictions to the fibres are triangulated functors, so the formal properties pass from
the fibres to the families:

* `ObjectProperty.ofFibres.isTriangulatedClosed₂`: if each `P t` is closed under extensions (and
  isomorphisms), so is `ofFibres F P`;
* `ObjectProperty.ofFibres.isStableUnderRetracts`: if each `P t` is closed under direct summands,
  so is `ofFibres F P`;
* `ObjectProperty.ofFibres.hom_shift_eq_zero`: if there are no negative morphisms between objects
  of `P t`, then for families `E`, `E'` with fibres in `P` every morphism `E_t → E'_t[n]`,
  `n < 0`, vanishes.

What is left of the statement about families of semistable objects is the input that each
`P t`, over an arbitrary residue field containing `ℂ`, has these properties; over `ℂ` they are
properties of the slice of a stability condition, and over a larger field they are obtained by
spreading out over a scheme of finite type.

## Tags

family, fibre, extension-closed, direct summand, triangulated functor
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated

universe w v₁ v₂ u₁ u₂

namespace CategoryTheory.ObjectProperty

variable {D : Type u₁} [Category.{v₁} D] {ι : Type w} {Dt : ι → Type u₂}
  [∀ t, Category.{v₂} (Dt t)]

/-- The objects of `D` whose image under every `F t` has the property `P t`: **the families all
of whose fibres have the property.** -/
def ofFibres (F : ∀ t, D ⥤ Dt t) (P : ∀ t, ObjectProperty (Dt t)) : ObjectProperty D :=
  fun E => ∀ t, P t ((F t).obj E)

variable (F : ∀ t, D ⥤ Dt t) (P : ∀ t, ObjectProperty (Dt t))

@[simp]
theorem ofFibres_iff (E : D) : ofFibres F P E ↔ ∀ t, P t ((F t).obj E) := Iff.rfl

namespace ofFibres

/-- **Direct summands of families.** If each `P t` is closed under direct summands, so is the
property of having all fibres in `P`. -/
instance isStableUnderRetracts [∀ t, (P t).IsStableUnderRetracts] :
    (ofFibres F P).IsStableUnderRetracts where
  of_retract r hY t := (P t).prop_of_retract (r.map (F t)) (hY t)

/-- **No negative morphisms between fibres.** If there are no negative morphisms between objects
of `P t`, then for families `E`, `E'` whose fibres lie in `P`, every morphism `E_t → E'_t[n]`
with `n < 0` vanishes. -/
theorem hom_shift_eq_zero [∀ t, HasZeroMorphisms (Dt t)] [∀ t, HasShift (Dt t) ℤ]
    (hP : ∀ t ⦃X Y : Dt t⦄ ⦃n : ℤ⦄, P t X → P t Y → ∀ f : X ⟶ Y⟦n⟧, n < 0 → f = 0)
    {E E' : D} (hE : ofFibres F P E) (hE' : ofFibres F P E') (t : ι) {n : ℤ}
    (f : (F t).obj E ⟶ ((F t).obj E')⟦n⟧) (hn : n < 0) : f = 0 :=
  hP t (hE t) (hE' t) f hn

section Triangulated

variable [HasZeroObject D] [HasShift D ℤ] [Preadditive D] [∀ n : ℤ, (shiftFunctor D n).Additive]
  [Pretriangulated D] [∀ t, HasZeroObject (Dt t)] [∀ t, HasShift (Dt t) ℤ]
  [∀ t, Preadditive (Dt t)] [∀ t, ∀ n : ℤ, (shiftFunctor (Dt t) n).Additive]
  [∀ t, Pretriangulated (Dt t)] [∀ t, (F t).CommShift ℤ] [∀ t, (F t).IsTriangulated]

/-- **Extensions of families.** If each `P t` is closed under isomorphisms and extensions, so is
the property of having all fibres in `P`. -/
instance isTriangulatedClosed₂ [∀ t, (P t).IsClosedUnderIsomorphisms]
    [∀ t, (P t).IsTriangulatedClosed₂] : (ofFibres F P).IsTriangulatedClosed₂ where
  ext₂' T hT h₁ h₃ := (ofFibres F P).le_isoClosure _ fun t =>
    (P t).ext_of_isTriangulatedClosed₂ _ ((F t).map_distinguished T hT) (h₁ t) (h₃ t)

end Triangulated

end ofFibres

end CategoryTheory.ObjectProperty
