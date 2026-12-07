/-
Copyright (c) 2026 Chris Dare. All rights reserved.
Released under the MIT license.
-/
import K3Twists.CategoryTheory.Triangulated.StabilityCondition.Rigid.StableSpherical

/-!
# A wall of a spherical object and a semirigid object: the numerics

Let `σ` be a prestability condition on a Hom-finite `k`-linear triangulated category with a Serre
functor, and let `S` and `U` be stable objects of one phase `φ`, not isomorphic, with `S`
`2`-spherical. This file proves, in the triangulated category, the numerical part of the
description of the objects of `P(φ)` whose stable factors are `U` once and `S` several times and
which have two self-extensions.

* `SerreFunctor.SerreFunctorData.euler_self_eq_two_mul_finrank_sub`: if `S P ≅ P⟦2⟧` and `P` has
  no maps of negative degree to itself, `χ(P, P) = 2 dim Hom(P, P) - dim Ext¹(P, P)`.
* `PreStabilityCondition.WithClassMap.selfExtDim_eq_of_semistable`: the same for a semistable
  object, written `dim Ext¹(P, P) = 2 dim Hom(P, P) - χ(P, P)`.
* `PreStabilityCondition.WithClassMap.finrank_ext_one_eq_neg_euler_of_isStable`: for two
  non-isomorphic stable objects of one phase, `dim Ext¹(S, U) = -χ(S, U)`;
  `finrank_ext_one_comm`: `dim Ext¹(S, U) = dim Ext¹(U, S)`. This common dimension is `g`.
* `PreStabilityCondition.WithClassMap.selfExtDim_eq_of_class`: if the Euler form descends to a
  biadditive form on `Λ` and `v(N) = q v(S) + v(U)` with `χ(U, U) = 0`, then
  `dim Ext¹(N, N) = 2 dim Hom(N, N) + 2q(g - q)` for every semistable `N`.
* `PreStabilityCondition.WithClassMap.twoExtensions_numerics`: if moreover `dim Ext¹(N, N) ≤ 2`,
  `dim Hom(N, N) ≥ 1 + ab` and `q = a + b ≤ g`, then `ab = 0` and `q ∈ {0, g}`.
* `PreStabilityCondition.WithClassMap.euler_sphere_of_class_eq_add`: an extension `T` of `U` and
  `S^{⊕ g}`, in either order, has `χ(S, T) = g`; with `χ(S, U) = -g` these are the identities
  `m₂ = m₁ + χ(S, F₁)` and `m₁ = m₂ + χ(S, F₂)` read off on the two sides of the wall
  (`crossing_counts`).

The two inputs `dim Hom(N, N) ≥ 1 + ab` (nilpotent endomorphisms through the two layers) and
`a + b ≤ g` (orthogonality of the two sets of extension classes under the Serre pairing), the
splitting of the summands isomorphic to `S`, and the identification of the two extensions with
`T_S(U)` and `T_S⁻¹(U)` are not proved here.

## Tags

spherical object, semirigid object, wall, Euler form, Serre duality, universal extension
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated Module

universe w w' v u

namespace CategoryTheory

namespace SerreFunctor.SerreFunctorData

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [HasShift C ℤ] [∀ n : ℤ, (shiftFunctor C n).Additive] [∀ n : ℤ, (shiftFunctor C n).Linear k]
  [HomFinite k C] {D : SerreFunctorData k C}

/-- **The Euler form of an object with itself**: if `S P ≅ P⟦2⟧` and `P` has no maps of negative
degree to itself, then `χ(P, P) = 2 dim Hom(P, P) - dim Ext¹(P, P)`. -/
theorem euler_self_eq_two_mul_finrank_sub {P : C} (eP : D.S.obj P ≅ P⟦(2 : ℤ)⟧)
    (hPP : ∀ i : ℤ, i < 0 → ∀ f : P ⟶ P⟦i⟧, f = 0) :
    Triangulated.euler k P P = 2 * (finrank k (P ⟶ P) : ℤ) - Triangulated.selfExtDim k P := by
  have hz : ∀ i : ℤ, i < 0 → finrank k (P ⟶ P⟦i⟧) = 0 := fun i hi =>
    Module.finrank_zero_iff.2 ⟨fun f g => (hPP i hi f).trans (hPP i hi g).symm⟩
  have h0 : finrank k (P ⟶ P⟦(0 : ℤ)⟧) = finrank k (P ⟶ P) :=
    (Linear.homCongr k (Iso.refl P) ((shiftFunctorZero C ℤ).app P)).finrank_eq
  have h2 : finrank k (P ⟶ P⟦(2 : ℤ)⟧) = finrank k (P ⟶ P) := by
    rw [D.finrank_hom_shift_eq eP P 2, show (2 : ℤ) - 2 = 0 by norm_num, h0]
  rw [Triangulated.euler, finsum_eq_sum_of_support_subset (s := {0, 1, 2}) _ ?_]
  · rw [Finset.sum_insert (by decide), Finset.sum_pair (by norm_num), h0, h2]
    simp [Int.negOnePow_one, Int.negOnePow_even _ (even_two : Even (2 : ℤ))]
    ring
  · intro i hi
    by_contra hmem
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff, not_or] at hmem
    apply hi
    have : finrank k (P ⟶ P⟦i⟧) = 0 := by
      rcases lt_or_gt_of_ne hmem.1 with hneg | hpos
      · exact hz i hneg
      · rw [D.finrank_hom_shift_eq eP P i]
        exact hz _ (by omega)
    simp only [this, Nat.cast_zero, mul_zero]

end SerreFunctor.SerreFunctorData

namespace Triangulated.PreStabilityCondition.WithClassMap

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [HasZeroObject C] [HasShift C ℤ]
  [Preadditive C] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] [IsTriangulated C]
  [Linear k C] [∀ n : ℤ, (shiftFunctor C n).Linear k] [SerreFunctor.HomFinite k C]
  {Λ : Type w'} [AddCommGroup Λ] {v : K₀ C →+ Λ} (σ : WithClassMap C v)
  {D : SerreFunctor.SerreFunctorData k C}

omit [IsTriangulated C] in
/-- **The self-extensions of a semistable object**: if `S P ≅ P⟦2⟧`,
`dim Ext¹(P, P) = 2 dim Hom(P, P) - χ(P, P)`. -/
theorem selfExtDim_eq_of_semistable {φ : ℝ} {P : C} (hP : σ.slicing.P φ P)
    (eP : D.S.obj P ≅ P⟦(2 : ℤ)⟧) :
    (selfExtDim k P : ℤ) = 2 * (finrank k (P ⟶ P) : ℤ) - Triangulated.euler k P P := by
  have := SerreFunctor.SerreFunctorData.euler_self_eq_two_mul_finrank_sub eP
    (fun i hi f => σ.hom_shift_eq_zero_of_neg hP hP i hi f)
  linarith

/-- **`dim Ext¹(S, U) = -χ(S, U)`** for two stable objects of one phase which are not isomorphic,
when `S S ≅ S⟦2⟧`. -/
theorem finrank_ext_one_eq_neg_euler_of_isStable {φ : ℝ} {S U : C}
    (hS : σ.slicing.IsStable φ S) (hU : σ.slicing.IsStable φ U) (hSU : IsEmpty (S ≅ U))
    (eS : D.S.obj S ≅ S⟦(2 : ℤ)⟧) :
    (finrank k (S ⟶ U⟦(1 : ℤ)⟧) : ℤ) = -Triangulated.euler k S U :=
  SerreFunctor.SerreFunctorData.finrank_ext_one_eq_neg_euler (k := k) eS
    (fun n hn f => σ.hom_shift_eq_zero_of_neg hS.1 hU.1 n hn f)
    (fun n hn f => σ.hom_shift_eq_zero_of_neg hU.1 hS.1 n hn f)
    (σ.hom_eq_zero_of_isStable hS hU hSU)
    (σ.hom_eq_zero_of_isStable hU hS ⟨fun e => hSU.false e.symm⟩)

omit [HasZeroObject C] [Pretriangulated C] [IsTriangulated C] in
/-- **The two spaces of extensions have one dimension**: `dim Ext¹(S, U) = dim Ext¹(U, S)` when
`S S ≅ S⟦2⟧`. -/
theorem finrank_ext_one_comm {S : C} (eS : D.S.obj S ≅ S⟦(2 : ℤ)⟧) (U : C) :
    finrank k (S ⟶ U⟦(1 : ℤ)⟧) = finrank k (U ⟶ S⟦(1 : ℤ)⟧) := by
  rw [D.finrank_hom_shift_eq eS U 1, show (2 : ℤ) - 1 = 1 by norm_num]

section Lattice

variable (χΛ : Λ →+ Λ →+ ℤ)
  (hdesc : ∀ X Y : C, Triangulated.euler k X Y = χΛ (classOf C v X) (classOf C v Y))
  {φ : ℝ} {S U : C} (hS : σ.slicing.IsStable φ S) (hU : σ.slicing.IsStable φ U)
  (hSU : IsEmpty (S ≅ U)) (hsph : SerreFunctor.IsSphericalObject D 2 S)
  (eU : D.S.obj U ≅ U⟦(2 : ℤ)⟧)

include hdesc hS hU hSU hsph eU

/-- The Euler pairings of the wall: `χ(S, S) = 2` and `χ(S, U) = χ(U, S) = -g` with
`g = dim Ext¹(S, U)`. -/
theorem euler_wall :
    χΛ (classOf C v S) (classOf C v S) = 2 ∧
    χΛ (classOf C v S) (classOf C v U) = -(finrank k (S ⟶ U⟦(1 : ℤ)⟧) : ℤ) ∧
    χΛ (classOf C v U) (classOf C v S) = -(finrank k (S ⟶ U⟦(1 : ℤ)⟧) : ℤ) := by
  have eS : D.S.obj S ≅ S⟦(2 : ℤ)⟧ := by simpa using hsph.serre_shift.some
  refine ⟨by rw [← hdesc]; exact hsph.euler_self, ?_, ?_⟩
  · rw [← hdesc, σ.finrank_ext_one_eq_neg_euler_of_isStable hS hU hSU eS, neg_neg]
  · rw [← hdesc, finrank_ext_one_comm eS U,
      σ.finrank_ext_one_eq_neg_euler_of_isStable hU hS ⟨fun e => hSU.false e.symm⟩ eU, neg_neg]

/-- **The self-extensions of an object of class `q v(S) + v(U)`**: if `U` is semirigid in the
sense `χ(U, U) = 0`, every semistable `N` with `S N ≅ N⟦2⟧` and `v(N) = q v(S) + v(U)` has
`dim Ext¹(N, N) = 2 dim Hom(N, N) + 2q(g - q)`, where `g = dim Ext¹(S, U)`. -/
theorem selfExtDim_eq_of_class (hUU : χΛ (classOf C v U) (classOf C v U) = 0) {ψ : ℝ} {N : C}
    (hN : σ.slicing.P ψ N) (eN : D.S.obj N ≅ N⟦(2 : ℤ)⟧) (q : ℕ)
    (hcl : classOf C v N = q • classOf C v S + classOf C v U) :
    (selfExtDim k N : ℤ) = 2 * (finrank k (N ⟶ N) : ℤ) +
      2 * q * ((finrank k (S ⟶ U⟦(1 : ℤ)⟧) : ℤ) - q) := by
  obtain ⟨hSS, hSU', hUS⟩ := σ.euler_wall χΛ hdesc hS hU hSU hsph eU
  rw [σ.selfExtDim_eq_of_semistable hN eN, hdesc, hcl]
  simp only [map_add, map_nsmul, AddMonoidHom.add_apply, AddMonoidHom.nsmul_apply, hSS, hSU',
    hUS, hUU, nsmul_eq_mul]
  ring

/-- **The numerics of an object with two self-extensions at the wall.** Let `N` be semistable
with `S N ≅ N⟦2⟧`, of class `(a + b) v(S) + v(U)`, with `dim Ext¹(N, N) ≤ 2`,
`dim Hom(N, N) ≥ 1 + ab` and `a + b ≤ g`. Then `ab = 0` and `a + b` is `0` or `g`. -/
theorem twoExtensions_numerics (hUU : χΛ (classOf C v U) (classOf C v U) = 0) {ψ : ℝ} {N : C}
    (hN : σ.slicing.P ψ N) (eN : D.S.obj N ≅ N⟦(2 : ℤ)⟧) (a b : ℕ)
    (hcl : classOf C v N = (a + b) • classOf C v S + classOf C v U)
    (hext : selfExtDim k N ≤ 2) (hend : 1 + a * b ≤ finrank k (N ⟶ N))
    (hqg : a + b ≤ finrank k (S ⟶ U⟦(1 : ℤ)⟧)) :
    a * b = 0 ∧ (a + b = 0 ∨ a + b = finrank k (S ⟶ U⟦(1 : ℤ)⟧)) := by
  have he := σ.selfExtDim_eq_of_class χΛ hdesc hS hU hSU hsph eU hUU hN eN (a + b) hcl
  set g := finrank k (S ⟶ U⟦(1 : ℤ)⟧)
  have hext' : (selfExtDim k N : ℤ) ≤ 2 := by exact_mod_cast hext
  have hend' : 1 + (a : ℤ) * b ≤ (finrank k (N ⟶ N) : ℤ) := by exact_mod_cast hend
  have hqg' : (a : ℤ) + b ≤ g := by exact_mod_cast hqg
  have hab : 0 ≤ (a : ℤ) * b := by positivity
  have hq : 0 ≤ ((a : ℤ) + b) * (g - (a + b)) := mul_nonneg (by positivity) (by linarith)
  push_cast at he
  have hab0 : (a : ℤ) * b = 0 := by nlinarith
  have hq0 : ((a : ℤ) + b) * (g - (a + b)) = 0 := by nlinarith
  refine ⟨by exact_mod_cast hab0, ?_⟩
  rcases mul_eq_zero.mp hq0 with h | h
  · exact Or.inl (by omega)
  · exact Or.inr (by omega)

/-- **The universal extensions pair with `S` to `g`**: an object `T` of class
`v(U) + g v(S)`, such as an extension of `U` by `S^{⊕ g}` or of `S^{⊕ g}` by `U`, has
`χ(S, T) = g`. -/
theorem euler_sphere_of_class_eq_add {T : C}
    (hcl : classOf C v T = classOf C v U + finrank k (S ⟶ U⟦(1 : ℤ)⟧) • classOf C v S) :
    Triangulated.euler k S T = finrank k (S ⟶ U⟦(1 : ℤ)⟧) := by
  obtain ⟨hSS, hSU', -⟩ := σ.euler_wall χΛ hdesc hS hU hSU hsph eU
  rw [hdesc, hcl, map_add, map_nsmul, hSS, hSU', nsmul_eq_mul]
  ring

/-- **The counts on the two sides of the wall.** Let `T` have class `v(U) + g v(S)`. If on one side
the factors of an object are `F₁ = U` and `m₁` copies of `S`, and on the other `F₂ = T` and
`m₂ = m₁ - g` copies, then `m₂ = m₁ + χ(S, F₁)` and `m₁ = m₂ + χ(S, F₂)`; symmetrically with the
roles of the two sides exchanged. -/
theorem crossing_counts {T : C}
    (hcl : classOf C v T = classOf C v U + finrank k (S ⟶ U⟦(1 : ℤ)⟧) • classOf C v S)
    (m₁ m₂ : ℤ) (hm : m₁ = m₂ + finrank k (S ⟶ U⟦(1 : ℤ)⟧)) :
    (m₂ = m₁ + Triangulated.euler k S U ∧ m₁ = m₂ + Triangulated.euler k S T) ∧
    (m₁ = m₂ + Triangulated.euler k S T ∧ m₂ = m₁ + Triangulated.euler k S U) := by
  have h1 := σ.euler_sphere_of_class_eq_add χΛ hdesc hS hU hSU hsph eU hcl
  obtain ⟨-, hSU', -⟩ := σ.euler_wall χΛ hdesc hS hU hSU hsph eU
  rw [hdesc S U, hSU']
  rw [h1]
  refine ⟨⟨by linarith, hm⟩, ⟨hm, by linarith⟩⟩

end Lattice

end Triangulated.PreStabilityCondition.WithClassMap

end CategoryTheory
