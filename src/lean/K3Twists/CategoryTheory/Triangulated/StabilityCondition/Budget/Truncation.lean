/-
Copyright (c) 2026 Chris Dare. All rights reserved.
Released under the MIT license.
-/
import K3Twists.CategoryTheory.Triangulated.StabilityCondition.Budget
import K3Twists.CategoryTheory.Triangulated.StabilityCondition.Weak.Foundation.Slicing.TStructure
import K3Twists.CategoryTheory.Triangulated.TStructure.Homology

/-!
# The Mukai budget along the truncations of a t-structure

Let `b` be a Mukai budget, `e(E) = dim Ext¹(E, E)` on a 2-Calabi–Yau category, and `t` a
t-structure. The truncation triangle `τ_{<n} X → X → τ_{≥n} X` has no maps from its first to its
third term (`TStructure.zero`), so Mukai's lemma gives

  `e(τ_{<n} X) + e(τ_{≥n} X) ≤ e(X)` (`MukaiBudget.e_truncLT_add_e_truncGE_le`),

and, applied once more to a truncation, `e(τ_{≥a} τ_{≤b} X) ≤ e(X)`
(`MukaiBudget.e_truncGELE_le`, `MukaiBudget.e_truncLEGE_le`). **A rigid object has only rigid
cohomology objects**: if `e(X) = 0`, then `e(τ_{≥n} τ_{≤n} X) = 0` for every `n`
(`MukaiBudget.e_truncLEGE_eq_zero`), and `e(H⁰ X) = 0` for the cohomology functor into a heart
(`MukaiBudget.e_homology₀_eq_zero`). At a slicing `s` and a real `a`, with the t-structure
`s.toTStructure' a` whose heart is `P((a, a + 1])`, the slices of a rigid object are rigid
(`MukaiBudget.e_slice_eq_zero`).

This is the first half of the rigidity lemma for the slices of a spherical object read at a
stability condition: every slice `Λ` of a spherical `E` has `Ext¹(Λ, Λ) = 0`. The truncation towers
of a t-structure are instances of the tower form `MukaiBudget.tower_sum_le`; here two steps
suffice.

## References

* A. Bayer, T. Bridgeland, *Derived automorphism groups of K3 surfaces of Picard rank 1*,
  arXiv:1310.8266, Lemma 2.5.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated

universe v u

namespace CategoryTheory.Triangulated.MukaiBudget

variable {C : Type u} [Category.{v} C] [HasZeroObject C] [HasShift C ℤ]
  [Preadditive C] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]
  (b : MukaiBudget C) (t : TStructure C)

/-- **Mukai's lemma on a truncation triangle**: `e(τ_{<n} X) + e(τ_{≥n} X) ≤ e(X)`. -/
theorem e_truncLT_add_e_truncGE_le (n : ℤ) (X : C) :
    b.e ((t.truncLT n).obj X) + b.e ((t.truncGE n).obj X) ≤ b.e X :=
  b.mukai _ (t.triangleLTGE_distinguished n X) fun f =>
    t.zero (X := (t.truncLT n).obj X) (Y := (t.truncGE n).obj X) f (n - 1) n

theorem e_truncLT_le (n : ℤ) (X : C) : b.e ((t.truncLT n).obj X) ≤ b.e X :=
  (Nat.le_add_right _ _).trans (b.e_truncLT_add_e_truncGE_le t n X)

theorem e_truncGE_le (n : ℤ) (X : C) : b.e ((t.truncGE n).obj X) ≤ b.e X :=
  (Nat.le_add_left _ _).trans (b.e_truncLT_add_e_truncGE_le t n X)

theorem e_truncLE_le (n : ℤ) (X : C) : b.e ((t.truncLE n).obj X) ≤ b.e X :=
  b.e_truncLT_le t (n + 1) X

theorem e_truncGT_le (n : ℤ) (X : C) : b.e ((t.truncGT n).obj X) ≤ b.e X :=
  b.e_truncGE_le t (n + 1) X

/-- `e(τ_{≥a} τ_{≤b} X) ≤ e(X)`. -/
theorem e_truncGELE_le (a b' : ℤ) (X : C) : b.e ((t.truncGELE a b').obj X) ≤ b.e X :=
  (b.e_truncGE_le t a _).trans (b.e_truncLE_le t b' X)

/-- `e(τ_{≤b} τ_{≥a} X) ≤ e(X)`. -/
theorem e_truncLEGE_le (a b' : ℤ) (X : C) : b.e ((t.truncLEGE a b').obj X) ≤ b.e X :=
  (b.e_truncLE_le t b' _).trans (b.e_truncGE_le t a X)

/-- **A rigid object has only rigid truncations.** -/
theorem e_truncGELE_eq_zero {X : C} (hX : b.e X = 0) (a b' : ℤ) :
    b.e ((t.truncGELE a b').obj X) = 0 :=
  Nat.eq_zero_of_le_zero ((b.e_truncGELE_le t a b' X).trans hX.le)

/-- **A rigid object has only rigid cohomology objects**: `e(τ_{≤n} τ_{≥n} X) = 0` for every `n`
when `e(X) = 0`. -/
theorem e_truncLEGE_eq_zero {X : C} (hX : b.e X = 0) (a b' : ℤ) :
    b.e ((t.truncLEGE a b').obj X) = 0 :=
  Nat.eq_zero_of_le_zero ((b.e_truncLEGE_le t a b' X).trans hX.le)

/-- **The cohomology object in degree zero of a rigid object is rigid**, read in a heart `H` of
`t` through `H⁰ X ≅ τ_{≤0} τ_{≥0} X`. -/
theorem e_homology₀_eq_zero (H : Type*) [Category H] [Preadditive H] [t.Heart H]
    [IsTriangulated C] {X : C} (hX : b.e X = 0) :
    b.e (t.ιHeart.obj ((t.homology₀ H).obj X)) = 0 :=
  (b.e_iso ((t.homology₀CompιHeartIso H).app X)).trans (b.e_truncLEGE_eq_zero t hX 0 0)

/-- **The slices of a rigid object are rigid.** For a slicing `s`, a real `a` and `e(E) = 0`,
every cohomology object `τ_{≤n} τ_{≥n} E` of `E` for the t-structure `s.toTStructure' a`, whose
heart is `P((a, a + 1])`, has `e = 0`. -/
theorem e_slice_eq_zero [IsTriangulated C] (s : Slicing C) (a : ℝ) {E : C} (hE : b.e E = 0)
    (n : ℤ) : b.e (((s.toTStructure' C a).truncLEGE n n).obj E) = 0 :=
  b.e_truncLEGE_eq_zero _ hE n n

end CategoryTheory.Triangulated.MukaiBudget
