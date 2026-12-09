/-
Copyright (c) 2026 Chris Dare. All rights reserved.
Released under the MIT license.
-/
import DerivedAlgGeo.CategoryTheory.Triangulated.GrothendieckGroup.EulerForm
import K3Twists.CategoryTheory.Triangulated.DegreeSeparation
import K3Twists.CategoryTheory.Triangulated.StabilityCondition.Rigid.StableSpherical
import K3Twists.CategoryTheory.Triangulated.StabilityCondition.Wall.PointWall
import K3Twists.CategoryTheory.Triangulated.StabilityCondition.Weak.Foundation.Slicing.ExtensionClosure

/-!
# Isotypic objects of one phase and their self-extensions

Let `C` be a Hom-finite `k`-linear triangulated category with a Serre functor naturally
isomorphic to `⟦2⟧`, and `σ` a prestability condition on it. A semistable object `A` of phase `φ`
is **isotypic** (`Slicing.IsIsotypic`) if it has a Postnikov tower all of whose factors are
isomorphic to one stable object `U` of phase `φ`.

* `euler_add_right_of_finite`: the Euler form `χ(X, -)` is additive on a distinguished triangle
  whose three terms have only finitely many nonzero `Hom(X, -⟦i⟧)`.
* `SerreFunctor.SerreFunctorData.euler_comm`: `χ(P, Q) = χ(Q, P)` when `S P ≅ P⟦2⟧`.
* `PreStabilityCondition.WithClassMap.euler_eq_mul_of_tower`: if `A` has a tower with `ℓ` factors
  isomorphic to `U`, all of phase `φ`, then `χ(A, A) = ℓ² χ(U, U)`.
* `PreStabilityCondition.WithClassMap.selfExtDim_eq_of_isotypic`: over an algebraically closed
  field, **`dim Ext¹(A, A) = 2 dim Hom(A, A) + ℓ² (dim Ext¹(U, U) - 2)`**.
* `PreStabilityCondition.WithClassMap.two_add_le_selfExtDim_of_isotypic` and
  `PreStabilityCondition.WithClassMap.selfExtDim_lt_two_of_isotypic_of_rigid`: for `A ≠ 0`,
  `dim Ext¹(A, A) ≥ 2 + ℓ² (dim Ext¹(U, U) - 2)`; so if `A` is rigid then `dim Ext¹(U, U) < 2`,
  and `U` is rigid when `dim Ext¹` takes even values.

Over `ℂ`, a stable object has `Hom(U, U) = ℂ` by Schur's lemma; this is where the field enters.

## Tags

isotypic object, Euler form, Serre functor, stable factor, rigid object
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated Module

universe w w' v u

namespace CategoryTheory

namespace Triangulated

section Euler

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [HasZeroObject C] [HasShift C ℤ]
  [Preadditive C] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] [Linear k C]
  [SerreFunctor.HomFinite k C]

omit [HasZeroObject C] [Pretriangulated C] [∀ n : ℤ, (shiftFunctor C n).Additive]
  [SerreFunctor.HomFinite k C] in
/-- The Euler form is invariant under isomorphism in its second variable. -/
theorem euler_congr_right (X : C) {Y Y' : C} (e : Y ≅ Y') : euler k X Y = euler k X Y' := by
  unfold euler
  congr 1
  funext i
  rw [(Linear.homCongr k (Iso.refl X) ((shiftFunctor C i).mapIso e)).finrank_eq]

omit [HasZeroObject C] [Pretriangulated C] [∀ n : ℤ, (shiftFunctor C n).Additive]
  [SerreFunctor.HomFinite k C] in
/-- The Euler form is invariant under isomorphism in its first variable. -/
theorem euler_congr_left {X X' : C} (e : X ≅ X') (Y : C) : euler k X Y = euler k X' Y := by
  unfold euler
  congr 1
  funext i
  rw [(Linear.homCongr k e (Iso.refl (Y⟦i⟧))).finrank_eq]

/-- **Additivity of the Euler form in the second variable**, for a distinguished triangle whose
terms have only finitely many nonzero `Hom(X, -⟦i⟧)`. -/
theorem euler_add_right_of_finite (X : C) (T : Triangle C) (hT : T ∈ distTriang C)
    (h₁ : (Function.support fun i : ℤ => (finrank k (X ⟶ T.obj₁⟦i⟧) : ℤ)).Finite)
    (h₂ : (Function.support fun i : ℤ => (finrank k (X ⟶ T.obj₂⟦i⟧) : ℤ)).Finite)
    (h₃ : (Function.support fun i : ℤ => (finrank k (X ⟶ T.obj₃⟦i⟧) : ℤ)).Finite) :
    euler k X T.obj₂ = euler k X T.obj₁ + euler k X T.obj₃ := by
  set F := (linearCoyoneda k C).obj (Opposite.op X)
  exact GradedObject.eulerChar_eq_add_of_exact (k := k)
    (A := fun i => X ⟶ T.obj₁⟦i⟧) (B := fun i => X ⟶ T.obj₂⟦i⟧)
    (C := fun i => X ⟶ T.obj₃⟦i⟧)
    (fun i => ((F.shift i).map T.mor₁).hom)
    (fun i => ((F.shift i).map T.mor₂).hom)
    (fun i => (F.homologySequenceδ T i (i + 1) rfl).hom)
    (fun i => exact_hom_of_shortComplex_exact
      (linearCoyoneda_homologySequence_exact₂ (Opposite.op X) T hT i))
    (fun i => exact_hom_of_shortComplex_exact
      (linearCoyoneda_homologySequence_exact₃ (Opposite.op X) T hT i (i + 1) rfl))
    (fun i => exact_hom_of_shortComplex_exact
      (linearCoyoneda_homologySequence_exact₁ (Opposite.op X) T hT i (i + 1) rfl))
    h₁ h₂ h₃

end Euler

end Triangulated

namespace SerreFunctor.SerreFunctorData

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [HasShift C ℤ] [∀ n : ℤ, (shiftFunctor C n).Additive] [∀ n : ℤ, (shiftFunctor C n).Linear k]
  [HomFinite k C] {D : SerreFunctorData k C}

/-- **The Euler form is symmetric** on an object `P` with `S P ≅ P⟦2⟧`: `χ(P, Q) = χ(Q, P)`. -/
theorem euler_comm {P : C} (eP : D.S.obj P ≅ P⟦(2 : ℤ)⟧) (Q : C) :
    Triangulated.euler k P Q = Triangulated.euler k Q P := by
  have h : ∀ i : ℤ, (i.negOnePow : ℤ) * (finrank k (P ⟶ Q⟦i⟧) : ℤ) =
      ((Equiv.subLeft (2 : ℤ) i).negOnePow : ℤ) *
        (finrank k (Q ⟶ P⟦Equiv.subLeft (2 : ℤ) i⟧) : ℤ) := by
    intro i
    rw [D.finrank_hom_shift_eq eP Q i, Equiv.subLeft_apply]
    simp [Int.negOnePow_sub, Int.negOnePow_even _ even_two]
  unfold Triangulated.euler
  rw [funext h]
  exact finsum_comp_equiv (Equiv.subLeft (2 : ℤ))
    (f := fun j : ℤ => (j.negOnePow : ℤ) * (finrank k (Q ⟶ P⟦j⟧) : ℤ))

end SerreFunctor.SerreFunctorData

namespace Triangulated

namespace Slicing

variable {C : Type u} [Category.{v} C] [HasZeroObject C] [HasShift C ℤ] [Preadditive C]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] [IsTriangulated C]

/-- **`P(φ)` is closed under extensions.** -/
theorem P_ext₂ (s : Slicing C) {φ : ℝ} (T : Triangle C) (hT : T ∈ distTriang C)
    (h₁ : s.P φ T.obj₁) (h₃ : s.P φ T.obj₃) : s.P φ T.obj₂ :=
  s.semistable_of_geProp_of_leProp
    (s.geProp_ext₂ (f := T.mor₁) (g := T.mor₂) (h := T.mor₃) hT
      (s.geProp_of_semistable C h₁) (s.geProp_of_semistable C h₃))
    (s.leProp_ext₂ (f := T.mor₁) (g := T.mor₂) (h := T.mor₃) hT
      (s.leProp_of_semistable C h₁ le_rfl) (s.leProp_of_semistable C h₃ le_rfl))

/-- **An object with a tower whose factors are semistable of one phase is semistable of that
phase.** -/
theorem P_of_tower (s : Slicing C) {φ : ℝ} {A : C} (T : PostnikovTower C A)
    (hT : ∀ i, s.P φ (T.factor i)) : s.P φ A :=
  T.induction_top (s.P φ) (fun e h => (s.P φ).prop_of_iso e h)
    (fun h => s.zero_mem_of_isZero C φ _ h)
    (fun i h₁ => s.P_ext₂ _ (T.triangle_dist i) h₁ (hT i))

/-- The chain objects of such a tower are semistable of that phase. -/
theorem P_chain_of_tower (s : Slicing C) {φ : ℝ} {A : C} (T : PostnikovTower C A)
    (hT : ∀ i, s.P φ (T.factor i)) (j : ℕ) (hj : j ≤ T.n) : s.P φ (T.chain.obj' j hj) :=
  T.induction_chain (s.P φ) (fun e h => (s.P φ).prop_of_iso e h)
    (fun h => s.zero_mem_of_isZero C φ _ h) j hj
    (fun i _ h₁ => s.P_ext₂ _ (T.triangle_dist i) h₁ (hT i))

/-- **Isotypic objects**: `A` has a Postnikov tower all of whose factors are isomorphic to one
stable object of phase `φ`. -/
def IsIsotypic (s : Slicing C) (φ : ℝ) (A : C) : Prop :=
  ∃ U : C, s.IsStable φ U ∧ ∃ T : PostnikovTower C A, ∀ i, Nonempty (T.factor i ≅ U)

end Slicing

namespace PreStabilityCondition.WithClassMap

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [HasZeroObject C] [HasShift C ℤ]
  [Preadditive C] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] [IsTriangulated C]
  [Linear k C] [∀ n : ℤ, (shiftFunctor C n).Linear k] [SerreFunctor.HomFinite k C]
  {Λ : Type w'} [AddCommGroup Λ] {v : K₀ C →+ Λ} (σ : WithClassMap C v)
  {D : SerreFunctor.SerreFunctorData k C} (e : D.S ≅ shiftFunctor C (2 : ℤ))

omit [IsTriangulated C] in
include e in
/-- Between two semistable objects of one phase only `Hom(X, Y⟦i⟧)` with `i ∈ {0, 1, 2}` can be
nonzero. -/
theorem finite_support_finrank_hom_shift {φ : ℝ} {X Y : C} (hX : σ.slicing.P φ X)
    (hY : σ.slicing.P φ Y) :
    (Function.support fun i : ℤ => (finrank k (X ⟶ Y⟦i⟧) : ℤ)).Finite := by
  refine (Set.finite_Icc (0 : ℤ) 2).subset fun i hi => ?_
  simp only [Function.mem_support, ne_eq, Nat.cast_eq_zero] at hi
  by_contra hmem
  simp only [Set.mem_Icc, not_and_or, not_le] at hmem
  apply hi
  rcases hmem with hneg | hpos
  · exact finrank_zero_iff.2 ⟨fun f g =>
      (σ.hom_shift_eq_zero_of_neg hX hY i hneg f).trans
        (σ.hom_shift_eq_zero_of_neg hX hY i hneg g).symm⟩
  · rw [D.finrank_hom_shift_eq (e.app X) Y i]
    exact finrank_zero_iff.2 ⟨fun f g =>
      (σ.hom_shift_eq_zero_of_neg hY hX (2 - i) (by lia) f).trans
        (σ.hom_shift_eq_zero_of_neg hY hX (2 - i) (by lia) g).symm⟩

include e in
/-- `χ(Y, A) = ℓ · χ(Y, U)` along a tower of `A` with `ℓ` factors isomorphic to `U`, all of
phase `φ`, for `Y` of phase `φ`. -/
theorem euler_eq_mul_right_of_tower {φ : ℝ} {Y U A : C} (hY : σ.slicing.P φ Y)
    (hU : σ.slicing.P φ U) (T : PostnikovTower C A) (hT : ∀ i, Nonempty (T.factor i ≅ U)) :
    euler k Y A = T.n * euler k Y U := by
  have hP : ∀ i, σ.slicing.P φ (T.factor i) := fun i =>
    (σ.slicing.P φ).prop_of_iso (hT i).some.symm hU
  have key : ∀ j (hj : j ≤ T.n), euler k Y (T.chain.obj' j hj) = j * euler k Y U := by
    intro j
    induction j with
    | zero =>
      intro hj
      have h0 : IsZero (T.chain.obj' 0 hj) := T.base_isZero
      have hz : euler k Y (T.chain.obj' 0 hj) = 0 := by
        rw [euler, finsum_eq_zero_of_forall_eq_zero]
        intro i
        have : finrank k (Y ⟶ (T.chain.obj' 0 hj)⟦i⟧) = 0 :=
          finrank_zero_iff.2 ⟨fun f g =>
            ((shiftFunctor C i).map_isZero h0).eq_of_tgt f g⟩
        rw [this]
        simp
      rw [hz]
      simp
    | succ j ih =>
      intro hj
      let i : Fin T.n := ⟨j, by lia⟩
      have h₁ : σ.slicing.P φ (T.triangle i).obj₁ :=
        (σ.slicing.P φ).prop_of_iso (T.triangle_obj₁ i).some.symm
          (σ.slicing.P_chain_of_tower T hP j (by lia))
      have h₂ : σ.slicing.P φ (T.triangle i).obj₂ :=
        (σ.slicing.P φ).prop_of_iso (T.triangle_obj₂ i).some.symm
          (σ.slicing.P_chain_of_tower T hP (j + 1) hj)
      have hadd := euler_add_right_of_finite k Y (T.triangle i) (T.triangle_dist i)
        (σ.finite_support_finrank_hom_shift e hY h₁) (σ.finite_support_finrank_hom_shift e hY h₂)
        (σ.finite_support_finrank_hom_shift e hY (hP i))
      rw [euler_congr_right k Y (T.triangle_obj₂ i).some,
        euler_congr_right k Y (T.triangle_obj₁ i).some, ih (by lia),
        show euler k Y (T.triangle i).obj₃ = euler k Y U from
          euler_congr_right k Y (hT i).some] at hadd
      change euler k Y (T.chain.obj' (j + 1) hj) = _ at hadd
      rw [hadd]
      push_cast
      ring
  rw [← euler_congr_right k Y T.top_iso.some]
  exact key T.n le_rfl

include e in
/-- **`χ(A, A) = ℓ² χ(U, U)`** for a tower of `A` with `ℓ` factors isomorphic to `U`, all of
phase `φ`. -/
theorem euler_eq_mul_of_tower {φ : ℝ} {U A : C} (hU : σ.slicing.P φ U) (T : PostnikovTower C A)
    (hT : ∀ i, Nonempty (T.factor i ≅ U)) :
    euler k A A = (T.n : ℤ) ^ 2 * euler k U U := by
  have hA : σ.slicing.P φ A := σ.slicing.P_of_tower T fun i =>
    (σ.slicing.P φ).prop_of_iso (hT i).some.symm hU
  rw [σ.euler_eq_mul_right_of_tower e hA hU T hT, SerreFunctor.SerreFunctorData.euler_comm
    (e.app A) U, σ.euler_eq_mul_right_of_tower e hU hU T hT]
  ring

include e in
/-- **The self-extensions of an isotypic object**: over an algebraically closed field, if `A` has
a tower with `ℓ` factors isomorphic to a stable object `U` of phase `φ`, then
`dim Ext¹(A, A) = 2 dim Hom(A, A) + ℓ² (dim Ext¹(U, U) - 2)`. -/
theorem selfExtDim_eq_of_isotypic [IsAlgClosed k] {φ : ℝ} {U A : C}
    (hU : σ.slicing.IsStable φ U) (T : PostnikovTower C A)
    (hT : ∀ i, Nonempty (T.factor i ≅ U)) :
    (selfExtDim k A : ℤ) =
      2 * finrank k (A ⟶ A) + (T.n : ℤ) ^ 2 * ((selfExtDim k U : ℤ) - 2) := by
  have hA : σ.slicing.P φ A := σ.slicing.P_of_tower T fun i =>
    (σ.slicing.P φ).prop_of_iso (hT i).some.symm hU.1
  have hχA := D.euler_self_eq_two_mul_finrank_sub (e.app A)
    (fun i hi f => σ.hom_shift_eq_zero_of_neg hA hA i hi f)
  have hχU := D.euler_self_eq_two_mul_finrank_sub (e.app U)
    (fun i hi f => σ.hom_shift_eq_zero_of_neg hU.1 hU.1 i hi f)
  rw [σ.finrank_end_of_isStable k hU] at hχU
  have h := σ.euler_eq_mul_of_tower e hU.1 T hT
  rw [hχA, hχU] at h
  linear_combination -h

include e in
/-- **The lower bound for a nonzero isotypic object**:
`dim Ext¹(A, A) ≥ 2 + ℓ² (dim Ext¹(U, U) - 2)`. -/
theorem two_add_le_selfExtDim_of_isotypic [IsAlgClosed k] {φ : ℝ} {U A : C}
    (hU : σ.slicing.IsStable φ U) (T : PostnikovTower C A)
    (hT : ∀ i, Nonempty (T.factor i ≅ U)) (hA : ¬IsZero A) :
    2 + (T.n : ℤ) ^ 2 * ((selfExtDim k U : ℤ) - 2) ≤ selfExtDim k A := by
  have hend : 1 ≤ finrank k (A ⟶ A) := by
    refine finrank_pos_iff_exists_ne_zero.2 ⟨𝟙 A, fun h => hA ?_⟩
    exact (IsZero.iff_id_eq_zero A).2 h
  rw [σ.selfExtDim_eq_of_isotypic e hU T hT]
  have : (1 : ℤ) ≤ finrank k (A ⟶ A) := by exact_mod_cast hend
  linarith

include e in
/-- **The stable factor of a rigid isotypic object has fewer than two self-extensions.** -/
theorem selfExtDim_lt_two_of_isotypic_of_rigid [IsAlgClosed k] {φ : ℝ} {U A : C}
    (hU : σ.slicing.IsStable φ U) (T : PostnikovTower C A)
    (hT : ∀ i, Nonempty (T.factor i ≅ U)) (hA : ¬IsZero A) (hrig : selfExtDim k A = 0) :
    selfExtDim k U < 2 := by
  have h := σ.two_add_le_selfExtDim_of_isotypic e hU T hT hA
  rw [hrig] at h
  have hn : 1 ≤ T.n := Nat.pos_of_ne_zero fun h0 => hA (T.isZero_of_length_zero h0)
  have hn2 : (1 : ℤ) ≤ (T.n : ℤ) ^ 2 := by
    have : (1 : ℤ) ≤ T.n := by exact_mod_cast hn
    nlinarith
  by_contra hge
  push Not at hge
  have : (0 : ℤ) ≤ (selfExtDim k U : ℤ) - 2 := by
    have : (2 : ℤ) ≤ selfExtDim k U := by exact_mod_cast hge
    linarith
  have hprod := mul_nonneg (by positivity : (0 : ℤ) ≤ (T.n : ℤ) ^ 2) this
  push_cast at h
  linarith

include e in
/-- **The stable factor of a rigid isotypic object is rigid** when `dim Ext¹` takes even values. -/
theorem selfExtDim_eq_zero_of_isotypic_of_rigid [IsAlgClosed k]
    (heven : ∀ X : C, Even (selfExtDim k X)) {φ : ℝ} {U A : C}
    (hU : σ.slicing.IsStable φ U) (T : PostnikovTower C A)
    (hT : ∀ i, Nonempty (T.factor i ≅ U)) (hA : ¬IsZero A) (hrig : selfExtDim k A = 0) :
    selfExtDim k U = 0 := by
  have h := σ.selfExtDim_lt_two_of_isotypic_of_rigid e hU T hT hA hrig
  obtain ⟨m, hm⟩ := heven U
  lia

end PreStabilityCondition.WithClassMap

end Triangulated

end CategoryTheory
