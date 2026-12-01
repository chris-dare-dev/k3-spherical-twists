/-
Copyright (c) 2026 Chris Dare. All rights reserved.
Released under the MIT license.
-/
import K3Twists.CategoryTheory.Abelian.TorsionTheory.Saturation
import K3Twists.Order.IntervalClass.Splitting

/-!
# The splitting law for the radical, on subobjects

Let `P` be a class of objects of an abelian category, containing zero and closed under
subobjects, quotients and extensions, and `0 → A → R → B → 0` an extension, `A` a subobject of
`R`. Subobjects `J` of `B` are the subobjects `j ≥ A` of `R`, with `J = j / A`.

* `Subobject.mono_infQuotToSupQuot`: the map `x / (x ⊓ k) → (k ⊔ x) / k` is a monomorphism (one
  half of the second isomorphism theorem, by pseudo-elements and the pullback square of `x ⊓ k`);
* `ObjectProperty.intervalClass_diamond`: so the interval class of `P` on `Subobject R` has the
  diamond property `Q k (k ⊔ x) → Q (x ⊓ k) x`;
* `ObjectProperty.isGreatest_splitting`: **the splitting law.** On a Noetherian `R` whose
  subobjects form a modular lattice, the image `A ⊔ t(R)` of the radical `t(R)` in `B` is the
  greatest `j ≥ A` with `j / A` in `P` that has a subobject `X ≤ R` with `X ⊓ A = A ⊓ t(R) = t(A)`
  and `X ⊔ A = j`, that is (by the flag-lifting law, `Submodule.flagLift_eq_of_forall_eq_zero` for
  modules) over which the extension pushed out to `A / t(A)` and restricted to `J` splits; and
  such an `X` is unique, `X = t(R) ⊓ j` (`ObjectProperty.flagLift_eq_inf`).

Subobject lattices are modular in every abelian category; the library proves it from an additive
function that vanishes only on zero objects (`Subobject.isModularLattice_of_additive`), for
instance for the hearts of prestability conditions, and takes it as an instance argument here.

## Tags

torsion theory, radical, extension, splitting, second isomorphism theorem
-/

open CategoryTheory CategoryTheory.Limits

universe v u

namespace CategoryTheory

variable {C : Type u} [Category.{v} C] [Abelian C]

namespace Subobject

/-- The map `x / (x ⊓ k) → (k ⊔ x) / k` induced by `x ≤ k ⊔ x`. -/
noncomputable def infQuotToSupQuot {R : C} (x k : Subobject R) :
    cokernel (ofLE (x ⊓ k) x _root_.inf_le_left) ⟶ cokernel (ofLE k (k ⊔ x) _root_.le_sup_left) :=
  cokernel.desc (ofLE (x ⊓ k) x _root_.inf_le_left)
    (ofLE x (k ⊔ x) _root_.le_sup_right ≫ cokernel.π (ofLE k (k ⊔ x) _root_.le_sup_left)) (by
      rw [← Category.assoc, ofLE_comp_ofLE,
        ← ofLE_comp_ofLE (x ⊓ k) k (k ⊔ x) _root_.inf_le_right _root_.le_sup_left,
        Category.assoc, cokernel.condition, Limits.comp_zero])

open CategoryTheory.Abelian.Pseudoelement in
attribute [local instance] CategoryTheory.Abelian.Pseudoelement.objectToSort
  CategoryTheory.Abelian.Pseudoelement.homToFun in
/-- **The second isomorphism theorem, injectivity**: `x / (x ⊓ k) → (k ⊔ x) / k` is a
monomorphism. -/
theorem mono_infQuotToSupQuot {R : C} (x k : Subobject R) : Mono (infQuotToSupQuot x k) := by
  apply mono_of_zero_of_map_zero
  intro a ha
  obtain ⟨y, rfl⟩ := pseudo_surjective_of_epi (cokernel.π (ofLE (x ⊓ k) x _root_.inf_le_left)) a
  rw [← Abelian.Pseudoelement.comp_apply, infQuotToSupQuot, cokernel.π_desc,
    Abelian.Pseudoelement.comp_apply] at ha
  obtain ⟨z, hz⟩ :=
    pseudo_exact_of_exact (ShortComplex.exact_cokernel (ofLE k (k ⊔ x) _root_.le_sup_left)) _ ha
  change (ofLE k (k ⊔ x) _root_.le_sup_left) z = (ofLE x (k ⊔ x) _root_.le_sup_right) y at hz
  have hzy : x.arrow y = k.arrow z := by
    rw [← ofLE_arrow (h := (_root_.le_sup_right : x ≤ k ⊔ x)),
      ← ofLE_arrow (h := (_root_.le_sup_left : k ≤ k ⊔ x)), Abelian.Pseudoelement.comp_apply,
      Abelian.Pseudoelement.comp_apply, hz]
  obtain ⟨s, hs, -⟩ := pseudo_pullback hzy
  let e := (inf_isPullback x k).isoPullback
  have hw : (ofLE (x ⊓ k) x _root_.inf_le_left) (e.inv s) = y := by
    rw [← Abelian.Pseudoelement.comp_apply, ← (inf_isPullback x k).isoPullback_hom_fst,
      ← Category.assoc, Iso.inv_hom_id, Category.id_comp, hs]
  rw [← hw, ← Abelian.Pseudoelement.comp_apply, cokernel.condition,
    Abelian.Pseudoelement.zero_apply]

end Subobject

namespace ObjectProperty

variable {P : ObjectProperty C}

/-- **The diamond property** of the interval class of a class closed under subobjects:
`(k ⊔ x) / k` in `P` gives `x / (x ⊓ k)` in `P`. -/
theorem intervalClass_diamond [P.ContainsZero] [P.IsClosedUnderQuotients]
    [P.IsClosedUnderExtensions] [P.IsClosedUnderSubobjects] (R : C) :
    (P.intervalClass R).Diamond := fun x k ⟨_, hP⟩ =>
  have := Subobject.mono_infQuotToSupQuot x k
  ⟨_root_.inf_le_left, P.prop_of_mono (Subobject.infQuotToSupQuot x k) hP⟩

variable [P.ContainsZero] [P.IsClosedUnderQuotients] [P.IsClosedUnderExtensions]
  [P.IsClosedUnderSubobjects] {R : C} [IsNoetherianObject R] [IsModularLattice (Subobject R)]

/-- **The lift of `t(A)` with image `J` is `t(R) ⊓ j`.** For `j ≥ A` with `j / A` in `P`, a
subobject `X` with `X ⊓ A = A ⊓ t(R)` and `X ⊔ A = j` is `t(R) ⊓ j`, and `j ≤ A ⊔ t(R)`. -/
theorem flagLift_eq_inf {A j X : Subobject R} (hj : P.SubQ A j)
    (hX : IsFlagLift A (A ⊓ (P.intervalClass R).rad) j X) :
    X = (P.intervalClass R).rad ⊓ j ∧ j ≤ A ⊔ (P.intervalClass R).rad :=
  IntervalClass.eq_inf_of_isFlagLift (intervalClass_hereditary R)
    (intervalClass_diamond R) (P.intervalClass R).isGreatest_rad hj hX

/-- **The splitting law for the radical.** The image `A ⊔ t(R)` of `t(R)` in `B = R / A` is the
greatest `j ≥ A` with `j / A` in `P` over which the extension, pushed out to `A / t(A)` and
restricted to `j / A`, splits: that has a subobject `X` with `X ⊓ A = t(A)` and `X ⊔ A = j`. -/
theorem isGreatest_splitting (A : Subobject R) :
    IsGreatest {j | A ≤ j ∧ P.SubQ A j ∧
      ∃ X, IsFlagLift A (A ⊓ (P.intervalClass R).rad) j X} (A ⊔ (P.intervalClass R).rad) :=
  IntervalClass.isGreatest_splitting (intervalClass_hereditary R)
    (intervalClass_diamond R) (P.intervalClass R).isGreatest_rad A

end ObjectProperty

end CategoryTheory
