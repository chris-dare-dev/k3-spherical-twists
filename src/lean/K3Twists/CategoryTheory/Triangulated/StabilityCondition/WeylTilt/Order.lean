/-
Copyright (c) 2026 Chris Dare. All rights reserved.
Released under the MIT license.
-/
import K3Twists.CategoryTheory.Triangulated.StabilityCondition.WeylTilt

/-!
# The gallery order on torsion classes

Let `H : WeylGalleryHypotheses C M Λ` be the Weyl-gallery hypotheses on a heart `A` with
spherical objects `S_i`, and for a root-positive word `ω = [i₁, …, i_k]` let
`T_ω = A ∩ F_ω A[1]` be its torsion class (`WeylGalleryHypotheses.torsionOf`). By the gallery
theorem `T_ω` is built by adding one object at a time, the **bricks**
`B_j = F_{[i₁, …, i_{j-1}]} S_{i_j}`, whose classes are the prefix roots
`β_j = s_{i₁} ⋯ s_{i_{j-1}} α_{i_j}` of `ω`: the inversion set of `ω⁻¹`. This file proves, from
the fields of `WeylGalleryHypotheses` alone:

* `WeylGalleryHypotheses.torsionOf_le_append`: **`T_ω` grows along prefixes**: `T_u ≤ T_{u v}`
  for a root-positive word `u v`;
* `WeylGalleryHypotheses.brick_mem_torsionOf`, `WeylGalleryHypotheses.cl_brick`: the brick of a
  letter lies in `T_ω` and has the corresponding prefix root as class;
* `WeylGalleryHypotheses.neg_reflectWord_reverse_mem_cone`: an object `Y` of `T_w` has
  `F_w⁻¹(Y[-1]) ∈ A`, so **`w⁻¹` sends its class to the negative cone**:
  `-(w⁻¹ cl Y) ∈ cone`, with `w⁻¹` acting by the reversed word
  (`WeylGalleryHypotheses.cl_inverse_F`);
* `WeylGalleryHypotheses.prefixRoots_inversion_of_torsionOf_le`: **the embedding half**: if
  `T_u ≤ T_w`, every prefix root `β` of `u` satisfies `-(w⁻¹ β) ∈ cone`, that is `β` lies in
  the inversion set `{β > 0 : w⁻¹ β < 0}` of `w⁻¹`; for `u = w` these are the prefix roots of
  `w` (`WeylGalleryHypotheses.prefixRoots_inversion`);
* `WeylGalleryHypotheses.torsionOf_le_of_artin_eq`: conversely, if `w` has the image in the
  Artin group of a root-positive word that begins with `u`, then `T_u ≤ T_w` (path independence
  and growth along prefixes).

## Scope

The statement `T_u ≤ T_w ↔ N(u⁻¹) ⊆ N(w⁻¹)` with `N` the set of prefix roots needs two facts of
Weyl-group combinatorics that the library does not have: that the prefix roots of a reduced word
of `w` are exactly the positive roots `β` with `w⁻¹ β < 0` (with Tits' positivity theorem,
`CoxeterMatrix.CoxeterPositivity`, open here), and that `N(u⁻¹) ⊆ N(w⁻¹)` makes `u` a prefix of
`w` in the right weak order (Björner–Brenti, *Combinatorics of Coxeter groups*, §3.1). Given the
first, `prefixRoots_inversion_of_torsionOf_le` is the forward direction; given the second,
`torsionOf_le_of_artin_eq` is the backward one. That every torsion class of the Serre
subcategory `Filt(S_i)` is some `T_w` (Mizuno, arXiv:1304.0667, Theorem 0.1 and Corollary 0.4)
is not stated.

## Tags

Weyl group, gallery, torsion class, inversion set, weak order, brick
-/

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open CategoryTheory.Triangulated.WeakStabilityCondition.StabilityCondition.GroupAction

universe v u

namespace CategoryTheory.Triangulated

variable {C : Type u} [Category.{v} C] [HasZeroObject C] [HasShift C ℤ] [Preadditive C]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]

namespace WeylGalleryHypotheses

open WeylGallery BilinearForm

variable {B : Type*} {M : CoxeterMatrix B} {Λ : Type*} [AddCommGroup Λ]
  (H : WeylGalleryHypotheses C M Λ)

/-! ### Words -/

omit [HasZeroObject C] [HasShift C ℤ] [Preadditive C] [∀ n : ℤ, (shiftFunctor C n).Additive]
  [Pretriangulated C] in
/-- A prefix of a root-positive word is root-positive. -/
theorem isRootPositive_of_append {b : LinearMap.BilinForm ℤ Λ} {α : B → Λ} {u v : List B}
    (h : IsRootPositive b α (u ++ v)) : IsRootPositive b α u := by
  induction v using List.reverseRecOn with
  | nil => simpa using h
  | append_singleton v j ih =>
    rw [← List.append_assoc] at h
    exact ih ((isRootPositive_append_singleton _ _).1 h).1

omit [HasZeroObject C] [HasShift C ℤ] [Preadditive C] [∀ n : ℤ, (shiftFunctor C n).Additive]
  [Pretriangulated C] in
/-- Every prefix root of `u` is `ρ_{u'}(α_i)` for a splitting `u = u' ++ [i] ++ v`. -/
theorem exists_eq_of_mem_prefixRoots {b : LinearMap.BilinForm ℤ Λ} {α : B → Λ} {u : List B}
    {β : Λ} (hβ : β ∈ prefixRoots b α u) :
    ∃ u' i v, u = u' ++ [i] ++ v ∧ β = reflectWord b α u' (α i) := by
  induction u generalizing β with
  | nil => simp at hβ
  | cons i ω ih =>
    rw [prefixRoots_cons, List.mem_cons, List.mem_map] at hβ
    rcases hβ with rfl | ⟨β', hβ', rfl⟩
    · exact ⟨[], i, ω, rfl, rfl⟩
    · obtain ⟨u', j, v, rfl, rfl⟩ := ih hβ'
      exact ⟨i :: u', j, v, rfl, by rw [reflectWord_cons_apply]⟩

/-- The reversed word undoes the word on classes: reflections in roots are involutions. -/
theorem reflectWord_reverse_apply (w : List B) (x : Λ) :
    reflectWord H.form H.root w.reverse (reflectWord H.form H.root w x) = x := by
  induction w generalizing x with
  | nil => rfl
  | cons i ω ih =>
    rw [List.reverse_cons, reflectWord_append_apply, reflectWord_cons_apply,
      reflectWord_cons_apply, reflectWord_nil, one_apply_eq_self,
      reflect_reflect _ _ (H.form_root_self i), ih]

/-! ### Classes under the inverse and the shift -/

/-- `F_w⁻¹` acts on classes by the reversed word. -/
theorem cl_inverse_F (w : List B) (X : C) :
    H.cl ((H.F w).e.inverse.obj X) = reflectWord H.form H.root w.reverse (H.cl X) := by
  have h := H.cl_F w ((H.F w).e.inverse.obj X)
  have hc : H.cl ((H.F w).e.functor.obj ((H.F w).e.inverse.obj X)) = H.cl X :=
    H.cl_iso ((H.F w).e.counitIso.app X)
  rw [hc] at h
  rw [h, H.reflectWord_reverse_apply]

/-- `cl(X[-1]) = -cl(X)`. -/
theorem cl_shift_neg_one (X : C) : H.cl (X⟦(-1 : ℤ)⟧) = -H.cl X := by
  have h := H.cl_shift_one (X⟦(-1 : ℤ)⟧)
  have hc : H.cl (X⟦(-1 : ℤ)⟧⟦(1 : ℤ)⟧) = H.cl X :=
    H.cl_iso ((shiftFunctorCompIsoId C (-1 : ℤ) 1 (by norm_num)).app X)
  rw [hc] at h
  rw [h, neg_neg]

/-! ### Growth along prefixes and the bricks -/

/-- **`T_ω` grows along prefixes**: `T_u ≤ T_{u v}` for a root-positive word `u v`. -/
theorem torsionOf_le_append {u v : List B} (h : IsRootPositive H.form H.root (u ++ v)) :
    H.torsionOf u ≤ H.torsionOf (u ++ v) := by
  induction v using List.reverseRecOn with
  | nil => simp
  | append_singleton v j ih =>
    rw [← List.append_assoc] at h ⊢
    rw [H.torsionOf_append_singleton h]
    exact (ih (isRootPositive_of_append h)).trans
      (le_sup_left.trans (le_filtration _))

/-- **The brick of a letter lies in `T_ω`**: for a root-positive word `u ++ [i] ++ v`, the
object `F_u S_i` lies in `T_{u i v}`. -/
theorem brick_mem_torsionOf {u v : List B} {i : B}
    (h : IsRootPositive H.form H.root (u ++ [i] ++ v)) :
    H.torsionOf (u ++ [i] ++ v) ((H.F u).e.functor.obj (H.conf.obj i)) := by
  refine H.torsionOf_le_append h _ ?_
  rw [H.torsionOf_append_singleton (isRootPositive_of_append h)]
  exact le_filtration _ _ (Or.inr (isoClass_self _))

/-- **The class of a brick is a prefix root**: `cl(F_u S_i) = ρ_u(α_i)`. -/
theorem cl_brick (u : List B) (i : B) :
    H.cl ((H.F u).e.functor.obj (H.conf.obj i)) = reflectWord H.form H.root u (H.root i) :=
  H.cl_F u _

/-- A brick of a root-positive word is nonzero: it is simple in `F_u A`. -/
theorem brick_nonzero (u : List B) (i : B) :
    ¬IsZero ((H.F u).e.functor.obj (H.conf.obj i)) :=
  (H.isSimpleIn_heartOf u i).2.1

/-! ### The embedding half of the gallery order -/

/-- **`w⁻¹` sends the classes of `T_w` to the negative cone**: a nonzero `Y ∈ T_w` has
`F_w⁻¹(Y[-1]) ∈ A`, nonzero, of class `-(w⁻¹ cl Y)`. -/
theorem neg_reflectWord_reverse_mem_cone (w : List B) {Y : C} (hY : H.torsionOf w Y)
    (hY0 : ¬IsZero Y) : -reflectWord H.form H.root w.reverse (H.cl Y) ∈ H.cone := by
  have hA : H.t.heart ((H.F w).e.inverse.obj (Y⟦(-1 : ℤ)⟧)) := hY.2
  have hZ : ¬IsZero ((H.F w).e.inverse.obj (Y⟦(-1 : ℤ)⟧)) := fun h =>
    hY0 ((isZero_shift_iff (-1 : ℤ)).1 ((congrFun (image_isZero (H.F w)) _).mp h))
  have := H.cl_mem_cone _ hA hZ
  rwa [H.cl_inverse_F, H.cl_shift_neg_one, map_neg] at this

/-- **The embedding half of the gallery order**: if `T_u ≤ T_w`, every prefix root `β` of `u`
satisfies `-(w⁻¹ β) ∈ cone`: `β` lies in the inversion set of `w⁻¹`. -/
theorem prefixRoots_inversion_of_torsionOf_le {u w : List B}
    (hu : IsRootPositive H.form H.root u) (hle : H.torsionOf u ≤ H.torsionOf w) {β : Λ}
    (hβ : β ∈ prefixRoots H.form H.root u) :
    -reflectWord H.form H.root w.reverse β ∈ H.cone := by
  obtain ⟨u', i, v, rfl, rfl⟩ := exists_eq_of_mem_prefixRoots hβ
  rw [← H.cl_brick]
  exact H.neg_reflectWord_reverse_mem_cone w (hle _ (H.brick_mem_torsionOf hu))
    (H.brick_nonzero u' i)

/-- **The prefix roots of `w` lie in the inversion set of `w⁻¹`**: `-(w⁻¹ β) ∈ cone` for every
prefix root `β` of a root-positive `w`. -/
theorem prefixRoots_inversion {w : List B} (hw : IsRootPositive H.form H.root w) {β : Λ}
    (hβ : β ∈ prefixRoots H.form H.root w) :
    -reflectWord H.form H.root w.reverse β ∈ H.cone :=
  H.prefixRoots_inversion_of_torsionOf_le hw le_rfl hβ

/-- **The backward half, given the weak order**: if `w` has the image in the Artin group of a
root-positive word `u ++ v`, then `T_u ≤ T_w`. -/
theorem torsionOf_le_of_artin_eq {u v w : List B} (h : IsRootPositive H.form H.root (u ++ v))
    (hart : CoxeterMatrix.ArtinGroup.ofSignedWord M ((u ++ v).map fun i => (i, true)) =
      CoxeterMatrix.ArtinGroup.ofSignedWord M (w.map fun i => (i, true))) :
    H.torsionOf u ≤ H.torsionOf w := by
  have heq : H.torsionOf (u ++ v) = H.torsionOf w := by
    rw [torsionOf, torsionOf, H.heartOf_eq_of_eq hart]
  exact heq ▸ H.torsionOf_le_append h

end WeylGalleryHypotheses

end CategoryTheory.Triangulated
