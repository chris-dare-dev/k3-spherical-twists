/-
Copyright (c) 2026 Chris Dare. All rights reserved.
Released under the MIT license.
-/
import K3Twists.CategoryTheory.Triangulated.SerreFunctor.OneBend

/-!
# One bend: a consistency model

Mathlib has no 2-Calabi–Yau category with stability conditions and twist functors, so no
`OneBendHypotheses` comes from a real pair of spherical objects one hole apart. This model is
relative to a prestability condition with two stable objects `S₁`, `B` of integral phase difference
`m`, with `S₁ ≇ B⟦m⟧` and `S S₁ ≅ S₁⟦2⟧`: the visibility interface holds for them as given, and
the tower next to the hole is the tower of `S₂ = 0` with one empty string (`g = 0`) and `Z = 0`.
It shows the fields can hold together; the splitting then reads `0 = 0 + 0` in every degree.

Built by `lake test`.
-/

noncomputable section

namespace CategoryTheory.Triangulated.OneBendModel

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated Module
open scoped ZeroObject

variable {k : Type*} [Field k] {C : Type*} [Category C] [HasZeroObject C] [HasShift C ℤ]
  [Preadditive C] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] [Linear k C]
  [∀ n : ℤ, (shiftFunctor C n).Linear k] [SerreFunctor.HomFinite k C] [IsTriangulated C]
  {Λ : Type*} [AddCommGroup Λ] {v : K₀ C →+ Λ}

variable (C) in
/-- The tower of the zero object with two zero factors. -/
def zeroTower : PostnikovTower C (0 : C) where
  n := 2
  chain := ComposableArrows.mk₂ (0 : (0 : C) ⟶ 0) (0 : (0 : C) ⟶ 0)
  triangle := fun _ ↦ contractibleTriangle (0 : C)
  triangle_dist := fun _ ↦ contractible_distinguished (0 : C)
  triangle_obj₁ := fun i ↦ by fin_cases i <;> exact ⟨Iso.refl _⟩
  triangle_obj₂ := fun i ↦ by fin_cases i <;> exact ⟨Iso.refl _⟩
  base_isZero := isZero_zero C
  top_iso := ⟨Iso.refl _⟩

/-- **The model.** Two stable objects `S₁`, `B` with integral phase difference, and `S₂ = 0`. -/
def model (D : SerreFunctor.SerreFunctorData k C) (σ : PreStabilityCondition.WithClassMap C v)
    {S₁ B : C} {α β : ℝ} {m : ℤ} (h₁ : σ.slicing.IsStable α S₁) (hB : σ.slicing.IsStable β B)
    (hm : α - β = m) (hiso : IsEmpty (S₁ ≅ B⟦m⟧)) (e : D.S.obj S₁ ≅ S₁⟦(2 : ℤ)⟧) :
    OneBendHypotheses k D σ S₁ (0 : C) where
  B := B
  n := 1
  one_le_n := le_rfl
  serre := e
  α := α
  β := β
  m := m
  stable_left := h₁
  stable_bend := hB
  phase_sub := hm
  not_iso := hiso
  g := 0
  r := 0
  tower := zeroTower C
  tower_n := rfl
  factor_iso := fun _ _ ↦ ⟨(isZero_zero C).iso ((shiftFunctor C _).map_isZero
    ((IsZero.iff_id_eq_zero _).2 (biproduct.hom_ext _ _ fun j ↦ j.elim0)))⟩
  ψ := β - 1 / 2
  last_semistable := σ.slicing.zero_mem _
  phase_last_lt := by push_cast; linarith
  lt_phase_last := by push_cast; linarith

/-- The splitting in the model: `S₂ = 0`, the string is empty and `Z = 0`. -/
example (D : SerreFunctor.SerreFunctorData k C) (σ : PreStabilityCondition.WithClassMap C v)
    {S₁ B : C} {α β : ℝ} {m : ℤ} (h₁ : σ.slicing.IsStable α S₁) (hB : σ.slicing.IsStable β B)
    (hm : α - β = m) (hiso : IsEmpty (S₁ ≅ B⟦m⟧)) (e : D.S.obj S₁ ≅ S₁⟦(2 : ℤ)⟧) (i : ℤ) :
    finrank k (S₁ ⟶ (0 : C)⟦i⟧) =
      (if (model D σ h₁ hB hm hiso e).deg ≤ i ∧ i < (model D σ h₁ hB hm hiso e).deg + 1 then 0
        else 0) + finrank k (S₁ ⟶ (model D σ h₁ hB hm hiso e).Z⟦i⟧) := by
  simpa [model] using (model D σ h₁ hB hm hiso e).finrank_hom_eq i

end CategoryTheory.Triangulated.OneBendModel
