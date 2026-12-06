/-
Copyright (c) 2026 Chris Dare. All rights reserved.
Released under the MIT license.
-/
import K3Twists.CategoryTheory.Triangulated.SerreFunctor.CompositionTrace
import K3Twists.CategoryTheory.Triangulated.StabilityCondition.Weak.Foundation.Slicing.Schur

/-!
# A stable spherical object is determined by its phase and its class

Let `σ` be a prestability condition on a Hom-finite `k`-linear triangulated category with a Serre
functor, and let the Euler form `χ(E, F) = ∑ (-1)^i dim Hom(E, F⟦i⟧)` descend along the class map
`v : K₀(C) → Λ`. Then two stable objects of one phase and one class, one of which is
`2`-spherical, are isomorphic (`nonempty_iso_of_isSphericalObject`).

The proof: if `S` is `2`-spherical then `χ(S, S) = 2`. If `S` and `S'` were not isomorphic,
Schur's lemma (`PreStabilityCondition.WithClassMap.hom_eq_zero_of_isStable`) would make
`Hom(S, S') = 0 = Hom(S', S)`; with no negative extensions between objects of one phase, the
orthogonality lemma (`SerreFunctorData.finrank_ext_one_eq_neg_euler`) gives
`dim Ext¹(S, S') = -χ(S, S') = -χ(S, S) = -2 < 0`.

Only the pointwise isomorphism `S S ≅ S⟦2⟧`, part of the definition of a `2`-spherical object, is
used: the other object need not be spherical, and no structure of hypotheses enters.

## Main results

* `SerreFunctor.IsSphericalObject.euler_self`: `χ(S, S) = 2` for a `2`-spherical object.
* `PreStabilityCondition.WithClassMap.nonempty_iso_of_isSphericalObject`: the statement above,
  with `χ(S, S') = χ(S, S)` as hypothesis.
* `PreStabilityCondition.WithClassMap.nonempty_iso_of_classOf_eq`: the same when the Euler form
  descends to `Λ` and the classes agree.

## Tags

spherical object, stable object, Schur's lemma, Euler form, Serre duality
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated Module

universe w w' v u

namespace CategoryTheory

namespace SerreFunctor.IsSphericalObject

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [HasShift C ℤ] {D : SerreFunctorData k C} {E : C}

/-- **The Euler pairing of a `2`-spherical object with itself is `2`**: its self-Homs are
one-dimensional in degrees `0` and `2` and vanish elsewhere. -/
theorem euler_self (h : IsSphericalObject D 2 E) : Triangulated.euler k E E = 2 := by
  rw [Triangulated.euler, finsum_eq_sum_of_support_subset (s := {0, 2}) _ ?_]
  · have h0 : finrank k (E ⟶ E⟦(0 : ℤ)⟧) = 1 := by
      rw [(Linear.homCongr k (Iso.refl E) ((shiftFunctorZero C ℤ).app E)).finrank_eq]
      exact h.finrank_end
    have h2 : finrank k (E ⟶ E⟦(2 : ℤ)⟧) = 1 := by
      simpa using h.finrank_top
    rw [Finset.sum_pair (by norm_num), h0, h2]
    simp [Int.negOnePow_even _ (even_two : Even (2 : ℤ))]
  · intro i hi
    by_contra hmem
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff, not_or] at hmem
    apply hi
    simp only [h.finrank_hom_eq_zero i hmem.1 (by exact_mod_cast hmem.2), Nat.cast_zero, mul_zero]

end SerreFunctor.IsSphericalObject

namespace Triangulated.PreStabilityCondition.WithClassMap

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [HasZeroObject C] [HasShift C ℤ]
  [Preadditive C] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] [IsTriangulated C]
  [Linear k C] [∀ n : ℤ, (shiftFunctor C n).Linear k] [SerreFunctor.HomFinite k C]
  {Λ : Type w'} [AddCommGroup Λ] {v : K₀ C →+ Λ} (σ : WithClassMap C v)

omit [IsTriangulated C] [Linear k C] [∀ n : ℤ, (shiftFunctor C n).Linear k]
  [SerreFunctor.HomFinite k C] in
/-- Between two semistable objects of one phase there are no maps of negative degree. -/
theorem hom_shift_eq_zero_of_neg {φ : ℝ} {X Y : C} (hX : σ.slicing.P φ X)
    (hY : σ.slicing.P φ Y) (n : ℤ) (hn : n < 0) (f : X ⟶ Y⟦n⟧) : f = 0 :=
  σ.slicing.hom_vanishing φ (φ + n) X (Y⟦n⟧)
    (by have : (n : ℝ) < 0 := by exact_mod_cast hn
        linarith)
    hX ((σ.slicing.shift_int C φ Y n).mp hY) f

/-- **A stable spherical object is determined by its phase and its Euler pairing.** Let `S` be
`2`-spherical and `S'` arbitrary, both stable of phase `φ`, with `χ(S, S') = χ(S, S)`. Then
`S ≅ S'`. -/
theorem nonempty_iso_of_isSphericalObject {D : SerreFunctor.SerreFunctorData k C} {φ : ℝ}
    {S S' : C} (hS : σ.slicing.IsStable φ S) (hS' : σ.slicing.IsStable φ S')
    (hsph : SerreFunctor.IsSphericalObject D 2 S)
    (hχ : Triangulated.euler k S S' = Triangulated.euler k S S) : Nonempty (S ≅ S') := by
  by_contra hne
  have h₁ : IsEmpty (S ≅ S') := not_nonempty_iff.mp hne
  have h₂ : IsEmpty (S' ≅ S) := ⟨fun e => h₁.false e.symm⟩
  have eS : D.S.obj S ≅ S⟦(2 : ℤ)⟧ := by
    simpa using hsph.serre_shift.some
  have hext := SerreFunctor.SerreFunctorData.finrank_ext_one_eq_neg_euler (k := k) eS
    (fun n hn f => σ.hom_shift_eq_zero_of_neg hS.1 hS'.1 n hn f)
    (fun n hn f => σ.hom_shift_eq_zero_of_neg hS'.1 hS.1 n hn f)
    (σ.hom_eq_zero_of_isStable hS hS' h₁) (σ.hom_eq_zero_of_isStable hS' hS h₂)
  rw [hχ, hsph.euler_self] at hext
  omega

/-- **Two stable objects of one phase and one class, one of them `2`-spherical, are
isomorphic**, when the Euler form descends along the class map to a function `χΛ` on `Λ`. -/
theorem nonempty_iso_of_classOf_eq {D : SerreFunctor.SerreFunctorData k C} (χΛ : Λ → Λ → ℤ)
    (hdesc : ∀ X Y : C, Triangulated.euler k X Y = χΛ (classOf C v X) (classOf C v Y))
    {φ : ℝ} {S S' : C} (hS : σ.slicing.IsStable φ S) (hS' : σ.slicing.IsStable φ S')
    (hsph : SerreFunctor.IsSphericalObject D 2 S) (hcl : classOf C v S' = classOf C v S) :
    Nonempty (S ≅ S') :=
  σ.nonempty_iso_of_isSphericalObject hS hS' hsph (by rw [hdesc, hdesc, hcl])

end Triangulated.PreStabilityCondition.WithClassMap

end CategoryTheory
