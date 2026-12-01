/-
Copyright (c) 2026 Chris Dare. All rights reserved.
Released under the MIT license.
-/
import K3Twists.CategoryTheory.Triangulated.HomDefect
import K3Twists.CategoryTheory.Triangulated.SerreFunctor.CompositionTrace
import K3Twists.CategoryTheory.Triangulated.StabilityCondition.Weak.Foundation.Slicing.Schur

/-!
# Ext groups between stable objects at a Serre functor of dimension two

Let `C` be a `k`-linear Hom-finite triangulated category with a Serre functor `S`, and `σ` a
prestability condition on `C`. This file reads Ext groups off phases.

## Concentration

`SerreFunctor.SerreFunctorData.finrank_hom_shift_eq_zero_of_isStable`,
`SerreFunctor.SerreFunctorData.finrank_hom_shift_eq_neg_euler_of_isStable`: let `S₁`, `S₂` be
`σ`-stable of phases `φ₁`, `φ₂` with `φ₁ - φ₂ = m ∈ ℤ`, not isomorphic up to the shift
`S₁ ≇ S₂⟦m⟧`, and let `S S₁ ≅ S₁⟦2⟧`. Then `Hom(S₁, S₂⟦j⟧) = 0` for `j ≠ m + 1`, and
`dim Hom(S₁, S₂⟦m + 1⟧) = -χ(S₁, S₂⟦m⟧)`. So all of `Ext*(S₁, S₂)` sits in the one degree
`m + 1`. The degrees `j < m` vanish by the phase gap, `j = m` by Schur's lemma
(`PreStabilityCondition.WithClassMap.hom_eq_zero_of_isStable`), and `j ≥ m + 2` by Serre duality;
the orthogonality lemma `SerreFunctor.SerreFunctorData.finrank_ext_one_eq_neg_euler` does the
rest. On a K3 surface, with `χ = -⟨v, v'⟩`, two spherical objects stable at a common point with
integral phase difference have Ext in one degree, of dimension `|⟨v(S₁), v(S₂)⟩|`.

## Two ends

`SerreFunctor.SerreFunctorData.two_ends`: let `A` be semistable of phase `α` with `S A ≅ A⟦2⟧`,
and let `F` have a top HN factor `T` of phase `φ_T` and a bottom HN factor `B` of phase
`φ_B < φ_T`, given by the first and last triangles of its HN filtration. If
`Hom(A, T⟦j⟧) ≠ 0` with `φ_T + j ≤ α + 1` and `Hom(A, B⟦j'⟧) ≠ 0` with `α + 1 ≤ φ_B + j'`, then
`Hom(A, F⟦j⟧)` and `Hom(A, F⟦j'⟧)` are both nonzero and `j < j'`. The first map is injective by
the phase gap, and the second onto by Serre duality and the phase gap. So `Ext*(A, F)` is
nonzero in at least two degrees.

## Status of the statements

All results are theorems; no field is added. The concentration theorem is stated for any two
stable objects of a 2-Calabi–Yau category; on a K3 surface of Picard rank one, two objects whose
marked punctures see each other are such a pair, and that link is not formalized here (the
interface `VisibilityHypotheses` has no Ext groups).

## Tags

Serre functor, stability condition, stable object, Ext concentration, Calabi–Yau
-/

noncomputable section

universe w v u

open CategoryTheory Limits Module Pretriangulated

namespace CategoryTheory

namespace SerreFunctor.SerreFunctorData

open Triangulated

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [HasZeroObject C] [HasShift C ℤ]
  [Preadditive C] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] [Linear k C]
  [∀ n : ℤ, (shiftFunctor C n).Linear k] [HomFinite k C] (D : SerreFunctorData k C)

/-! ### Concentration -/

section Concentration

variable [IsTriangulated C] {Λ : Type*} [AddCommGroup Λ] {v : K₀ C →+ Λ}
  (σ : PreStabilityCondition.WithClassMap C v) {S₁ S₂ : C} {φ₁ φ₂ : ℝ} {m : ℤ}
  (h₁ : σ.slicing.IsStable φ₁ S₁) (h₂ : σ.slicing.IsStable φ₂ S₂) (hm : φ₁ - φ₂ = m)
  (hiso : IsEmpty (S₁ ≅ S₂⟦m⟧)) (e : D.S.obj S₁ ≅ S₁⟦(2 : ℤ)⟧)

omit [HasZeroObject C] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]
  [IsTriangulated C] [∀ n : ℤ, (shiftFunctor C n).Linear k] [HomFinite k C] in
/-- `dim Hom(S₁, S₂⟦j⟧) = dim Hom(S₁, (S₂⟦m⟧)⟦j - m⟧)`. -/
private theorem finrank_shift_sub (j : ℤ) :
    finrank k (S₁ ⟶ S₂⟦j⟧) = finrank k (S₁ ⟶ (S₂⟦m⟧)⟦j - m⟧) :=
  (Linear.homCongr k (Iso.refl S₁)
    ((shiftFunctorAdd' C m (j - m) j (by ring)).app S₂)).finrank_eq

include h₁ h₂ hm hiso e

omit [∀ n : ℤ, (shiftFunctor C n).Linear k] [HomFinite k C] e in
/-- The four vanishing statements of the orthogonality lemma for `S₁` and `S₂⟦m⟧`. -/
private theorem vanishing_of_isStable :
    (∀ i : ℤ, i < 0 → ∀ f : S₁ ⟶ (S₂⟦m⟧)⟦i⟧, f = 0) ∧
      (∀ i : ℤ, i < 0 → ∀ f : S₂⟦m⟧ ⟶ S₁⟦i⟧, f = 0) ∧
      (∀ f : S₁ ⟶ S₂⟦m⟧, f = 0) ∧ (∀ f : S₂⟦m⟧ ⟶ S₁, f = 0) := by
  have hφ : φ₂ + (m : ℝ) = φ₁ := by linarith
  have h₂' : σ.slicing.IsStable φ₁ (S₂⟦m⟧) := hφ ▸ h₂.shift m
  refine ⟨fun i hi f ↦ ?_, fun i hi f ↦ ?_, fun f ↦ ?_, fun f ↦ ?_⟩
  · have hP := (σ.slicing.shift_int C φ₁ (S₂⟦m⟧) i).1 h₂'.1
    exact σ.slicing.hom_vanishing φ₁ (φ₁ + i) _ _
      (by have : (i : ℝ) < 0 := by exact_mod_cast hi
          linarith) h₁.1 hP f
  · have hP := (σ.slicing.shift_int C φ₁ S₁ i).1 h₁.1
    exact σ.slicing.hom_vanishing φ₁ (φ₁ + i) _ _
      (by have : (i : ℝ) < 0 := by exact_mod_cast hi
          linarith) h₂'.1 hP f
  · exact σ.hom_eq_zero_of_isStable h₁ h₂' hiso f
  · exact σ.hom_eq_zero_of_isStable h₂' h₁ ⟨fun i ↦ hiso.false i.symm⟩ f

/-- **Concentration, the vanishing degrees.** Two stable objects with integral phase difference
`φ₁ - φ₂ = m`, not isomorphic up to that shift, with `S S₁ ≅ S₁⟦2⟧`, have
`Hom(S₁, S₂⟦j⟧) = 0` for every `j ≠ m + 1`. -/
theorem finrank_hom_shift_eq_zero_of_isStable (j : ℤ) (hj : j ≠ m + 1) :
    finrank k (S₁ ⟶ S₂⟦j⟧) = 0 := by
  obtain ⟨hPQ, hQP, h₀, h₀'⟩ := vanishing_of_isStable σ h₁ h₂ hm hiso
  rw [finrank_shift_sub j]
  exact finrank_hom_shift_eq_zero e hPQ hQP h₀ h₀' (j - m) (by lia)

/-- **Concentration, the one degree.** In the setting of
`finrank_hom_shift_eq_zero_of_isStable`, `dim Hom(S₁, S₂⟦m + 1⟧) = -χ(S₁, S₂⟦m⟧)`. -/
theorem finrank_hom_shift_eq_neg_euler_of_isStable :
    (finrank k (S₁ ⟶ S₂⟦m + 1⟧) : ℤ) = -Triangulated.euler k S₁ (S₂⟦m⟧) := by
  obtain ⟨hPQ, hQP, h₀, h₀'⟩ := vanishing_of_isStable σ h₁ h₂ hm hiso
  rw [finrank_shift_sub (m + 1), show m + 1 - m = 1 by ring]
  exact finrank_ext_one_eq_neg_euler e hPQ hQP h₀ h₀'

end Concentration

/-! ### Two ends -/

section TwoEnds

variable {s : Slicing C} {A F T F' F'' B : C} {α φT φB : ℝ}
  {i : T ⟶ F} {p : F ⟶ F'} {q : F' ⟶ T⟦(1 : ℤ)⟧}
  {i' : F'' ⟶ F} {p' : F ⟶ B} {q' : B ⟶ F''⟦(1 : ℤ)⟧}

omit [∀ n : ℤ, (shiftFunctor C n).Linear k] [HomFinite k C] in
variable (k) in
include k in
/-- **The top end.** For a distinguished triangle `T → F → F' → T⟦1⟧` with `F'` of phases
below `φ_T`, and `A` semistable of phase `α` with `φ_T + j ≤ α + 1`, the map
`Hom(A, T⟦j⟧) → Hom(A, F⟦j⟧)` is injective. -/
theorem injective_hom_top (hT : Triangle.mk i p q ∈ distTriang C) (hA : s.P α A)
    (hF' : s.ltProp C φT F') {j : ℤ} (hj : φT + j ≤ α + 1) :
    Function.Injective (fun f : A ⟶ T⟦j⟧ ↦ f ≫ i⟦j⟧') := by
  obtain ⟨l, rfl⟩ : ∃ l, j = l + 1 := ⟨j - 1, by ring⟩
  have hzero : ∀ g : A ⟶ F'⟦l⟧, g = 0 := fun g ↦ by
    have h := (s.ltProp_shift C φT F' l hF')
    refine s.zero_of_geProp_ltProp_at C α (s.geProp_of_semistable C hA)
      (s.ltProp_mono C (show φT + (l : ℝ) ≤ α by push_cast at hj; linarith) _ h) g
  have hker := Triangle.range_homConnecting k A hT l
  rw [(LinearMap.range_eq_bot).2 (LinearMap.ext fun g ↦ by simp [hzero g])] at hker
  have hinj : Function.Injective (Triangle.homMor₁ k (Triangle.mk i p q) A (l + 1)) :=
    LinearMap.ker_eq_bot.1 hker.symm
  intro f g hfg
  exact hinj hfg

include D in
/-- **The bottom end.** For a distinguished triangle `F'' → F → B → F''⟦1⟧` with `F''` of
phases above `φ_B`, and `A` semistable of phase `α` with `S A ≅ A⟦2⟧` and `α + 1 ≤ φ_B + j'`,
the map `Hom(A, F⟦j'⟧) → Hom(A, B⟦j'⟧)` is onto. -/
theorem surjective_hom_bottom (hB : Triangle.mk i' p' q' ∈ distTriang C) (hA : s.P α A)
    (e : D.S.obj A ≅ A⟦(2 : ℤ)⟧) (hF'' : s.gtProp C φB F'') {j' : ℤ}
    (hj' : α + 1 ≤ φB + j') :
    Function.Surjective (fun f : A ⟶ F⟦j'⟧ ↦ f ≫ p'⟦j'⟧') := by
  have hzero : ∀ g : A ⟶ F''⟦j' + 1⟧, g = 0 := by
    have h0 : finrank k (A ⟶ F''⟦j' + 1⟧) = 0 := by
      rw [D.finrank_hom_shift_eq e F'' (j' + 1)]
      refine Module.finrank_zero_iff.2 ⟨fun f g ↦ ?_⟩
      have hY : s.leProp C φB (A⟦2 - (j' + 1)⟧) := by
        have := (s.shift_int C α A (2 - (j' + 1))).1 hA
        exact s.leProp_of_semistable C this (by push_cast; linarith)
      rw [s.hom_eq_zero_of_gtProp_leProp hF'' hY f, s.hom_eq_zero_of_gtProp_leProp hF'' hY g]
    exact fun g ↦ (Module.finrank_zero_iff.1 h0).elim g 0
  have hrange := Triangle.range_homMor₂ k A hB j'
  rw [(LinearMap.ker_eq_top).2 (LinearMap.ext fun g ↦ hzero _)] at hrange
  intro g
  obtain ⟨f, hf⟩ := (LinearMap.range_eq_top.1 hrange) g
  exact ⟨f, hf⟩

/-- **Two ends.** Let `A` be semistable of phase `α` with `S A ≅ A⟦2⟧`, and let `F` have the
first HN triangle `T → F → F' → T⟦1⟧` (`T` the top factor, of phase `φ_T`, and `F'` of phases
below `φ_T`) and the last HN triangle `F'' → F → B → F''⟦1⟧` (`B` the bottom factor, of phase
`φ_B < φ_T`, and `F''` of phases above `φ_B`). If `Hom(A, T⟦j⟧) ≠ 0` with `φ_T + j ≤ α + 1`
and `Hom(A, B⟦j'⟧) ≠ 0` with `α + 1 ≤ φ_B + j'`, then `Hom(A, F⟦j⟧) ≠ 0`,
`Hom(A, F⟦j'⟧) ≠ 0` and `j < j'`. Only the phase bounds on `F'` and `F''` are used, not the
semistability of `T` and `B`. -/
theorem two_ends (hT : Triangle.mk i p q ∈ distTriang C) (hB : Triangle.mk i' p' q' ∈ distTriang C)
    (hA : s.P α A) (e : D.S.obj A ≅ A⟦(2 : ℤ)⟧) (hF' : s.ltProp C φT F')
    (hF'' : s.gtProp C φB F'') (hφ : φB < φT) {j j' : ℤ}
    (hj : φT + j ≤ α + 1) (hj' : α + 1 ≤ φB + j')
    (hTj : ∃ f : A ⟶ T⟦j⟧, f ≠ 0) (hBj : ∃ f : A ⟶ B⟦j'⟧, f ≠ 0) :
    (∃ f : A ⟶ F⟦j⟧, f ≠ 0) ∧ (∃ f : A ⟶ F⟦j'⟧, f ≠ 0) ∧ j < j' := by
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨f, hf⟩ := hTj
    refine ⟨f ≫ i⟦j⟧', fun h ↦ hf ?_⟩
    apply injective_hom_top k hT hA hF' hj
    simpa using h
  · obtain ⟨g, hg⟩ := hBj
    obtain ⟨f, hf⟩ := surjective_hom_bottom D hB hA e hF'' hj' g
    refine ⟨f, fun h ↦ hg ?_⟩
    rw [← hf]
    simp [h]
  · have : (j : ℝ) < j' := by linarith
    exact_mod_cast this

end TwoEnds

end SerreFunctor.SerreFunctorData

end CategoryTheory
