/-
Copyright (c) 2026 Chris Dare. All rights reserved.
Released under the MIT license.
-/
import K3Twists.Order.IntervalClass
import Mathlib.Order.ModularLattice

/-!
# The splitting law for the radical in an extension

Let `I` be an interval class on a modular lattice `α` (on the subobjects of an object `R` of an
abelian category: `Q a b` says that `b / a` lies in a class `𝒯` closed under quotients and
extensions). Fix `k : α`, the subobject `A` of an extension `0 → A → R → B → 0`, so that elements
`j ≥ k` stand for subobjects `J = j / k` of `B`. A **lift** of the flag `(d, j)`, `d ≤ k ≤ j`, is
an `X` with `X ⊓ k = d` and `X ⊔ k = j` (`IsFlagLift`): a subobject of `R` meeting `A` in `d` with
image `J` in `B`. By the flag-lifting law (for modules,
`Submodule.flagLift_eq_of_forall_eq_zero` in `Algebra/Module/Submodule/FlagLift.lean`) the lifts
of `(d, j)` are the splittings of the extension `0 → A/d → j/d → J → 0`, pushed out along
`A → A/d` and restricted to `J`.

For a hereditary class (closed under subobjects too) with the **diamond property**
(`IntervalClass.Diamond`: `Q k (k ⊔ x)` gives `Q (x ⊓ k) x`, the second isomorphism theorem
`x / (x ⊓ k) ≅ (k ⊔ x) / k` read in the class), and `r` the radical `t(R)`:

* `IntervalClass.Q_sup_rad`: the image of `t(R)` in `B` lies in the class, `Q k (k ⊔ r)`;
* `IntervalClass.isFlagLift_rad`: `t(R)` is a lift of `(k ⊓ r, k ⊔ r)`, where `k ⊓ r = t(A)`
  (`IntervalClass.isGreatest_inf_rad`);
* `IntervalClass.eq_inf_of_isFlagLift`: **every lift of `(t(A), j)` with `J` in the class is
  `r ⊓ j`, and `J` lies below the image of `t(R)`**; so the lift is unique when it exists;
* `IntervalClass.isGreatest_splitting`: **the image of `t(R)` in `B` is the greatest `J` in the
  class over which the extension, pushed out to `A / t(A)` and restricted to `J`, splits.**

This is the splitting law for the radical in an extension. The uniqueness of the splitting, which
the notes deduce from `Hom(J, A / t(A)) = 0`, is here a consequence of the modular law: two lifts
below `r` with the same join with `k` and the same meet with `k` coincide.

## Tags

torsion theory, radical, extension, splitting, modular lattice, interval class
-/

variable {α : Type*} [Lattice α]

/-- **A lift of the flag `(d, j)` across `k`**: `X ⊓ k = d` and `X ⊔ k = j`. For subobjects of an
extension `0 → A → R → B → 0` with `k = A`, a subobject of `R` meeting `A` in `d` whose image in
`B` is `j / k`. -/
def IsFlagLift (k d j X : α) : Prop :=
  X ⊓ k = d ∧ X ⊔ k = j

namespace IntervalClass

variable (I : IntervalClass α)

/-- **The diamond property**: `Q k (k ⊔ x)` gives `Q (x ⊓ k) x`. For subobjects of an object of an
abelian category this is the second isomorphism theorem `x / (x ⊓ k) ≅ (k ⊔ x) / k`; `push`
gives the converse. -/
def Diamond : Prop :=
  ∀ ⦃x k : α⦄, I.Q k (k ⊔ x) → I.Q (x ⊓ k) x

variable {I} [OrderBot α]

/-- **The image of the radical lies in the class**: `Q k (k ⊔ r)` when `Q ⊥ r`. -/
theorem Q_sup_rad {r : α} (hr : I.Q ⊥ r) (k : α) : I.Q k (k ⊔ r) :=
  I.push bot_le bot_le hr

omit [OrderBot α] in
/-- `r` is a lift of `(k ⊓ r, k ⊔ r)`. -/
theorem isFlagLift_rad (k r : α) : IsFlagLift k (k ⊓ r) (k ⊔ r) r :=
  ⟨inf_comm r k, sup_comm r k⟩

variable [IsModularLattice α]

/-- **The lift of `(t(A), j)` is `t(R) ⊓ j`, and `J` lies below the image of `t(R)`.** For a
hereditary interval class with the diamond property and `r` the greatest element with `Q ⊥ r`:
if `Q k j` and `X ⊓ k = k ⊓ r`, `X ⊔ k = j`, then `X = r ⊓ j` and `j ≤ k ⊔ r`. -/
theorem eq_inf_of_isFlagLift (hI : I.Hereditary) (hD : I.Diamond) {r : α}
    (hr : IsGreatest {b | I.Q ⊥ b} r) {k j X : α} (hj : I.Q k j)
    (hX : IsFlagLift k (k ⊓ r) j X) : X = r ⊓ j ∧ j ≤ k ⊔ r := by
  obtain ⟨hXk, hXj⟩ := hX
  have h₁ : I.Q ⊥ (X ⊓ k) := by
    rw [hXk]
    exact hI bot_le inf_le_right hr.1
  have h₂ : I.Q (X ⊓ k) X := hD (by rwa [sup_comm, hXj])
  have hXr : X ≤ r := hr.2 (I.trans bot_le inf_le_left h₁ h₂)
  refine ⟨?_, ?_⟩
  · rw [← hXj, inf_comm, sup_inf_assoc_of_le k hXr, ← hXk, sup_inf_self]
  · rw [← hXj, sup_comm k r]
    exact sup_le_sup_right hXr k

/-- **Uniqueness of the splitting**: two lifts of `(t(A), j)` with `Q k j` coincide. -/
theorem isFlagLift_unique (hI : I.Hereditary) (hD : I.Diamond) {r : α}
    (hr : IsGreatest {b | I.Q ⊥ b} r) {k j X X' : α} (hj : I.Q k j)
    (hX : IsFlagLift k (k ⊓ r) j X) (hX' : IsFlagLift k (k ⊓ r) j X') : X = X' :=
  (eq_inf_of_isFlagLift hI hD hr hj hX).1.trans (eq_inf_of_isFlagLift hI hD hr hj hX').1.symm

/-- **The splitting law.** The image `k ⊔ r` of `t(R)` is the greatest `j ≥ k` with `j / k` in
the class over which the extension, pushed out to `A / t(A)` and restricted, splits: the
greatest `j` with `Q k j` admitting a lift of `(t(A), j)`. -/
theorem isGreatest_splitting (hI : I.Hereditary) (hD : I.Diamond) {r : α}
    (hr : IsGreatest {b | I.Q ⊥ b} r) (k : α) :
    IsGreatest {j | k ≤ j ∧ I.Q k j ∧ ∃ X, IsFlagLift k (k ⊓ r) j X} (k ⊔ r) :=
  ⟨⟨le_sup_left, Q_sup_rad hr.1 k, r, isFlagLift_rad k r⟩,
    fun _ ⟨_, hj, _, hX⟩ => (eq_inf_of_isFlagLift hI hD hr hj hX).2⟩

end IntervalClass
