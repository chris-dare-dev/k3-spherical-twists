/-
Copyright (c) 2026 Chris Dare. All rights reserved.
Released under the MIT license.
-/
import K3Twists.CategoryTheory.Triangulated.ExtComparison
import DerivedAlgGeo.CategoryTheory.Triangulated.PostnikovTower
/-!
# Degree separation along a filtration

Let `C` be a pretriangulated category with objects `C₀`, `D` and `E`. Let `E` carry a finite
filtration `0 = E₀ → E₁ → ⋯ → E_m = E` with triangles `E_{l-1} → E_l → G_l → E_{l-1}⟦1⟧`
(a `PostnikovTower`), and let `P` carry a finite filtration whose factors are shifts `C₀⟦-i⟧`
with `i ≥ 1`. **Degree separation** says: if for every `l` and every integer `k` either

* the map `Hom(D, E_l⟦k⟧) → Hom(D, G_l⟦k⟧)` is zero, or
* `Hom(C₀, G_{l'}⟦k + i⟧) = 0` for all `l' ≤ l` and all `i ≥ 1`,

then every map `f : P ⟶ D` induces zero on `Hom(D, E⟦k⟧) → Hom(P, E⟦k⟧)`, for every `k`
(`Triangulated.comp_eq_zero_of_degreeSeparation`). The proof is an induction along the
filtration of `E`: in the first case a map `D ⟶ E_l⟦k⟧` lifts to `E_{l-1}⟦k⟧`; in the second,
`Hom(C₀⟦-i⟧, E_l⟦k⟧) = 0` because `E_l` is built from the `G_{l'}` with `l' ≤ l`, and then
`Hom(P, E_l⟦k⟧) = 0`.

The first alternative holds in particular when `Hom(D, G_l⟦k⟧) = 0`
(`Triangulated.comp_eq_zero_of_hom_factor`). With factors `G_l` whose `Hom` from `C₀` sits in
the single degree `1 - s_l`, shifts `s_l` not increasing along the filtration, and
`Hom(D, G_l⟦j⟧) = 0` for `j ≤ -s_l`, both alternatives are decided by degrees
(`Triangulated.comp_eq_zero_of_shifts_antitone`). In the application `P` is the first term `P_n`
of the triangle `P_n → D → T_{C₀}ⁿD` of a spherical twist; the consequence for the twist count is
in `CategoryTheory/Triangulated/SphericalTwistData/DegreeSeparation.lean`.

## Main results

* `Triangulated.PostnikovTower.induction_top`: induction along a Postnikov tower for a property
  closed under isomorphism and true on zero objects.
* `Triangulated.PostnikovTower.hom_shift_eq_zero`,
  `Triangulated.PostnikovTower.hom_eq_zero_of_factor`:
  `Hom(X, E⟦k⟧)` and `Hom(E, Y)` vanish when they vanish on every factor.
* `Triangulated.comp_eq_zero_of_degreeSeparation`: **degree separation**, with the first
  alternative on maps.
* `Triangulated.comp_eq_zero_of_hom_factor`: the form with the first alternative on objects.
* `Triangulated.comp_eq_zero_of_shifts_antitone`: the alternative decided by degrees, for
  factors with `Hom` from `C₀` in one degree and shifts not increasing.

## Tags

Postnikov tower, filtration, spherical twist, degree separation
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated

universe v u

namespace CategoryTheory.Triangulated

variable {C : Type u} [Category.{v} C] [HasZeroObject C] [HasShift C ℤ] [Preadditive C]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]

/-! ### Shifts -/

omit [HasZeroObject C] [Pretriangulated C] in
/-- `Hom(X⟦-m⟧, Y⟦k⟧) = 0` when `Hom(X, Y⟦k + m⟧) = 0`. -/
theorem hom_shift_neg_eq_zero {X Y : C} {k m : ℤ} (h : ∀ g : X ⟶ Y⟦k + m⟧, g = 0)
    (f : X⟦-m⟧ ⟶ Y⟦k⟧) : f = 0 := by
  apply (shiftFunctor C m).map_injective
  rw [Functor.map_zero]
  have h0 := h ((shiftFunctorCompIsoId C (-m) m (by lia)).inv.app X ≫
    (shiftFunctor C m).map f ≫ (shiftFunctorAdd' C k m (k + m) rfl).inv.app Y)
  have e : (shiftFunctor C m).map f = (shiftFunctorCompIsoId C (-m) m (by lia)).hom.app X ≫
      ((shiftFunctorCompIsoId C (-m) m (by lia)).inv.app X ≫ (shiftFunctor C m).map f ≫
        (shiftFunctorAdd' C k m (k + m) rfl).inv.app Y) ≫
        (shiftFunctorAdd' C k m (k + m) rfl).hom.app Y := by
    simp
  rw [e, h0, zero_comp, comp_zero]

omit [HasZeroObject C] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] in
/-- `Hom(X, Y⟦a⟧⟦b⟧) = 0` when `Hom(X, Y⟦a + b⟧) = 0`. -/
theorem hom_shift_shift_eq_zero {X Y : C} {a b : ℤ} (h : ∀ g : X ⟶ Y⟦a + b⟧, g = 0)
    (f : X ⟶ Y⟦a⟧⟦b⟧) : f = 0 := by
  have h0 := h (f ≫ (shiftFunctorAdd' C a b (a + b) rfl).inv.app Y)
  calc f = (f ≫ (shiftFunctorAdd' C a b (a + b) rfl).inv.app Y) ≫
        (shiftFunctorAdd' C a b (a + b) rfl).hom.app Y := by simp
    _ = 0 := by rw [h0, zero_comp]

omit [HasZeroObject C] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] in
/-- Vanishing of `Hom(X, Y⟦k⟧)` passes along an isomorphism `Y ≅ Y'`. -/
theorem hom_shift_eq_zero_of_iso {X Y Y' : C} (e : Y ≅ Y') {k : ℤ}
    (h : ∀ g : X ⟶ Y⟦k⟧, g = 0) (f : X ⟶ Y'⟦k⟧) : f = 0 := by
  have h0 := h (f ≫ (shiftFunctor C k).map e.inv)
  calc f = (f ≫ (shiftFunctor C k).map e.inv) ≫ (shiftFunctor C k).map e.hom := by simp
    _ = 0 := by rw [h0, zero_comp]

omit [HasZeroObject C] [Pretriangulated C] in
/-- If `p ≫ w = 0` for every `w : D ⟶ E⟦k⟧` and every `k`, then `p⟦j⟧ ≫ v = 0` for every
`v : D⟦j⟧ ⟶ E⟦a⟧`. -/
theorem shift_comp_eq_zero {E P D : C} (p : P ⟶ D)
    (hres : ∀ (k : ℤ) (w : D ⟶ E⟦k⟧), p ≫ w = 0) (j a : ℤ) (v : D⟦j⟧ ⟶ E⟦a⟧) :
    p⟦j⟧' ≫ v = 0 := by
  apply (shiftFunctor C (-j)).map_injective
  rw [Functor.map_zero]
  let u := shiftFunctorCompIsoId C j (-j) (by lia)
  have hw := hres (a + -j)
    (u.inv.app D ≫ v⟦-j⟧' ≫ (shiftFunctorAdd' C a (-j) (a + -j) rfl).inv.app E)
  have nat := u.inv.naturality p
  dsimp at nat
  have e : (shiftFunctor C (-j)).map (p⟦j⟧' ≫ v) = u.hom.app P ≫
      (p ≫ u.inv.app D ≫ v⟦-j⟧' ≫ (shiftFunctorAdd' C a (-j) (a + -j) rfl).inv.app E) ≫
        (shiftFunctorAdd' C a (-j) (a + -j) rfl).hom.app E := by
    rw [reassoc_of% nat]
    simp
  rw [e, hw, zero_comp, comp_zero]

namespace PostnikovTower

/-! ### Induction along a tower -/

/-- **Induction along a tower, up to a chain object.** A property closed under isomorphism, true
on zero objects, and passed from the first to the second object of each triangle below `j`, holds
on the chain object `A_j`. -/
theorem induction_chain {E : C} (P : PostnikovTower C E) (Q : C → Prop)
    (hiso : ∀ {X Y : C}, (X ≅ Y) → Q X → Q Y) (hzero : ∀ {X : C}, IsZero X → Q X)
    (j : ℕ) (hj : j ≤ P.n)
    (hstep : ∀ i : Fin P.n, i.val < j → Q (P.triangle i).obj₁ → Q (P.triangle i).obj₂) :
    Q (P.chain.obj' j hj) := by
  induction j with
  | zero => exact hzero P.base_isZero
  | succ j ih =>
    have h₁ := hiso (P.triangle_obj₁ ⟨j, by lia⟩).some.symm
      (ih (by lia) fun i hi => hstep i (by lia))
    exact hiso (P.triangle_obj₂ ⟨j, by lia⟩).some (hstep ⟨j, by lia⟩ (by simp) h₁)

/-- **Induction along a tower.** A property closed under isomorphism, true on zero objects, and
passed from the first to the second object of every triangle, holds on the filtered object. -/
theorem induction_top {E : C} (P : PostnikovTower C E) (Q : C → Prop)
    (hiso : ∀ {X Y : C}, (X ≅ Y) → Q X → Q Y) (hzero : ∀ {X : C}, IsZero X → Q X)
    (hstep : ∀ i : Fin P.n, Q (P.triangle i).obj₁ → Q (P.triangle i).obj₂) : Q E :=
  hiso P.top_iso.some (P.induction_chain Q hiso hzero P.n le_rfl fun i _ => hstep i)

/-! ### Vanishing along a tower -/

/-- `Hom(X, A_j⟦k⟧) = 0` for the chain object `A_j` when `Hom(X, G_i⟦k⟧) = 0` for the factors
`G_i` with `i < j`. -/
theorem hom_chain_shift_eq_zero {E : C} (P : PostnikovTower C E) (X : C) (k : ℤ) (j : ℕ)
    (hj : j ≤ P.n) (h : ∀ i : Fin P.n, i.val < j → ∀ f : X ⟶ (P.factor i)⟦k⟧, f = 0) :
    ∀ f : X ⟶ (P.chain.obj' j hj)⟦k⟧, f = 0 := by
  refine P.induction_chain (fun Y => ∀ f : X ⟶ Y⟦k⟧, f = 0) (fun e hY => ?_)
    (fun hY f => ?_) j hj (fun i hi h₁ f => ?_)
  · exact hom_shift_eq_zero_of_iso e hY
  · exact ((shiftFunctor C k).map_isZero hY).eq_of_tgt f 0
  · obtain ⟨g, rfl⟩ := coyoneda_exact₂_shift _ (P.triangle_dist i) k f (h i hi _)
    rw [h₁ g, zero_comp]

/-- `Hom(X, E_l⟦k⟧) = 0` for the second object `E_l` of the `l`-th triangle when
`Hom(X, G_{l'}⟦k⟧) = 0` for the factors with `l' ≤ l`. -/
theorem hom_triangle_obj₂_shift_eq_zero {E : C} (P : PostnikovTower C E) (X : C) (k : ℤ)
    (l : Fin P.n) (h : ∀ l' : Fin P.n, l' ≤ l → ∀ f : X ⟶ (P.factor l')⟦k⟧, f = 0) :
    ∀ f : X ⟶ (P.triangle l).obj₂⟦k⟧, f = 0 :=
  hom_shift_eq_zero_of_iso (P.triangle_obj₂ l).some.symm
    (P.hom_chain_shift_eq_zero X k (l.val + 1) (by lia) fun i hi => h i (by
      rw [Fin.le_def]; lia))

/-- `Hom(X, E⟦k⟧) = 0` when `Hom(X, G⟦k⟧) = 0` for every factor `G` of a tower of `E`. -/
theorem hom_shift_eq_zero {E : C} (P : PostnikovTower C E) (X : C) (k : ℤ)
    (h : ∀ i : Fin P.n, ∀ f : X ⟶ (P.factor i)⟦k⟧, f = 0) : ∀ f : X ⟶ E⟦k⟧, f = 0 :=
  hom_shift_eq_zero_of_iso P.top_iso.some
    (P.hom_chain_shift_eq_zero X k P.n le_rfl fun i _ => h i)

/-- `Hom(E, Y) = 0` when `Hom(G, Y) = 0` for every factor `G` of a tower of `E`. -/
theorem hom_eq_zero_of_factor {E : C} (P : PostnikovTower C E) (Y : C)
    (h : ∀ i : Fin P.n, ∀ f : P.factor i ⟶ Y, f = 0) : ∀ f : E ⟶ Y, f = 0 := by
  refine P.induction_top (fun X => ∀ f : X ⟶ Y, f = 0) (fun e hX f => ?_)
    (fun hX f => hX.eq_of_src f 0) (fun i h₁ f => ?_)
  · have h0 := hX (e.hom ≫ f)
    calc f = e.inv ≫ e.hom ≫ f := by simp
      _ = 0 := by rw [h0, comp_zero]
  · obtain ⟨g, rfl⟩ := Triangle.yoneda_exact₂ _ (P.triangle_dist i) f (h₁ _)
    rw [show g = 0 from h i g, comp_zero]

end PostnikovTower

/-! ### Degree separation -/

/-- `Hom(P, Y) = 0` for an object `P` filtered by shifts `C₀⟦-m⟧`, `m ≥ 1`, when
`Hom(C₀, Y⟦m⟧) = 0` for all `m ≥ 1`. -/
theorem hom_eq_zero_of_negShifts {C₀ P : C} (FP : PostnikovTower C P)
    (hP : ∀ i, ∃ m : ℤ, 1 ≤ m ∧ Nonempty (FP.factor i ≅ C₀⟦-m⟧)) {Y : C} {k : ℤ}
    (hY : ∀ m : ℤ, 1 ≤ m → ∀ g : C₀ ⟶ Y⟦k + m⟧, g = 0) : ∀ g : P ⟶ Y⟦k⟧, g = 0 :=
  FP.hom_eq_zero_of_factor _ fun i g => by
    obtain ⟨m, hm, ⟨e⟩⟩ := hP i
    have h0 := hom_shift_neg_eq_zero (hY m hm) (e.inv ≫ g)
    calc g = e.hom ≫ e.inv ≫ g := by simp
      _ = 0 := by rw [h0, comp_zero]

/-- **Degree separation along a filtration.** Let `E` have a tower with triangles
`E_{l-1} → E_l → G_l`, and `P` a tower whose factors are shifts `C₀⟦-m⟧` with `m ≥ 1`. Suppose
that for every `l` and `k`, either `Hom(D, E_l⟦k⟧) → Hom(D, G_l⟦k⟧)` is zero, or
`Hom(C₀, G_{l'}⟦k + m⟧) = 0` for all `l' ≤ l` and `m ≥ 1`. Then for every `p : P ⟶ D` the
restriction `Hom(D, E⟦k⟧) → Hom(P, E⟦k⟧)` is zero. -/
theorem comp_eq_zero_of_degreeSeparation {C₀ D E P : C} (FE : PostnikovTower C E)
    (FP : PostnikovTower C P) (hP : ∀ i, ∃ m : ℤ, 1 ≤ m ∧ Nonempty (FP.factor i ≅ C₀⟦-m⟧))
    (hsep : ∀ (l : Fin FE.n) (k : ℤ),
      (∀ f : D ⟶ (FE.triangle l).obj₂⟦k⟧, f ≫ (FE.triangle l).mor₂⟦k⟧' = 0) ∨
        ∀ l' : Fin FE.n, l' ≤ l → ∀ m : ℤ, 1 ≤ m →
          ∀ g : C₀ ⟶ (FE.factor l')⟦k + m⟧, g = 0)
    (p : P ⟶ D) (k : ℤ) (f : D ⟶ E⟦k⟧) : p ≫ f = 0 := by
  refine FE.induction_top (fun Y => ∀ (k : ℤ) (f : D ⟶ Y⟦k⟧), p ≫ f = 0)
    (fun e hY k f => ?_) (fun hY k f => ?_) (fun l h₁ k f => ?_) k f
  · have h0 := hY k (f ≫ (shiftFunctor C k).map e.inv)
    calc p ≫ f = (p ≫ f ≫ (shiftFunctor C k).map e.inv) ≫ (shiftFunctor C k).map e.hom := by
          simp
      _ = 0 := by rw [h0, zero_comp]
  · rw [((shiftFunctor C k).map_isZero hY).eq_of_tgt f 0, comp_zero]
  · rcases hsep l k with hA | hB
    · obtain ⟨g, rfl⟩ := coyoneda_exact₂_shift _ (FE.triangle_dist l) k f (hA f)
      rw [← Category.assoc, h₁ k g, zero_comp]
    · exact hom_eq_zero_of_negShifts FP hP (fun m hm =>
        FE.hom_triangle_obj₂_shift_eq_zero C₀ (k + m) l fun l' hl' => hB l' hl' m hm) _

/-- **Degree separation, with the alternative on objects.** As
`comp_eq_zero_of_degreeSeparation`, with the first alternative `Hom(D, G_l⟦k⟧) = 0`. -/
theorem comp_eq_zero_of_hom_factor {C₀ D E P : C} (FE : PostnikovTower C E)
    (FP : PostnikovTower C P) (hP : ∀ i, ∃ m : ℤ, 1 ≤ m ∧ Nonempty (FP.factor i ≅ C₀⟦-m⟧))
    (hsep : ∀ (l : Fin FE.n) (k : ℤ),
      (∀ f : D ⟶ (FE.factor l)⟦k⟧, f = 0) ∨
        ∀ l' : Fin FE.n, l' ≤ l → ∀ m : ℤ, 1 ≤ m →
          ∀ g : C₀ ⟶ (FE.factor l')⟦k + m⟧, g = 0)
    (p : P ⟶ D) (k : ℤ) (f : D ⟶ E⟦k⟧) : p ≫ f = 0 :=
  comp_eq_zero_of_degreeSeparation FE FP hP
    (fun l k => (hsep l k).imp_left fun h f => h (f ≫ (FE.triangle l).mor₂⟦k⟧')) p k f

/-- **Degree separation decided by degrees.** Let the factors `G_l` of a tower of `E` have
`Hom(C₀, G_l⟦j⟧) = 0` for `j ≠ 1 - s_l` (so `G_l = F_l⟦s_l⟧` with `Hom^*(C₀, F_l)` in degree
one), with `s` not increasing along the tower, and `Hom(D, G_l⟦j⟧) = 0` for `j ≤ -s_l`
(`Hom^{≤ 0}(D, F_l) = 0`). Then `Hom(D, E⟦k⟧) → Hom(P, E⟦k⟧)` is zero for every `P` filtered by
shifts `C₀⟦-m⟧`, `m ≥ 1`, and every `p : P ⟶ D`. -/
theorem comp_eq_zero_of_shifts_antitone {C₀ D E P : C} (FE : PostnikovTower C E)
    (FP : PostnikovTower C P) (hP : ∀ i, ∃ m : ℤ, 1 ≤ m ∧ Nonempty (FP.factor i ≅ C₀⟦-m⟧))
    (s : Fin FE.n → ℤ) (hs : Antitone s)
    (hC : ∀ l (j : ℤ), j ≠ 1 - s l → ∀ g : C₀ ⟶ (FE.factor l)⟦j⟧, g = 0)
    (hD : ∀ l (j : ℤ), j ≤ -s l → ∀ g : D ⟶ (FE.factor l)⟦j⟧, g = 0)
    (p : P ⟶ D) (k : ℤ) (f : D ⟶ E⟦k⟧) : p ≫ f = 0 := by
  refine comp_eq_zero_of_hom_factor FE FP hP (fun l k => ?_) p k f
  by_cases hk : k ≤ -s l
  · exact Or.inl (hD l k hk)
  · refine Or.inr fun l' hl' m hm => hC l' (k + m) ?_
    have := hs hl'
    lia

end CategoryTheory.Triangulated
