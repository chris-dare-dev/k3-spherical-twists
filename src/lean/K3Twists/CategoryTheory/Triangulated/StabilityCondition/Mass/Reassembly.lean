/-
Copyright (c) 2026 Chris Dare. All rights reserved.
Released under the MIT license.
-/
import K3Twists.CategoryTheory.Triangulated.StabilityCondition.MassAdditivity
import K3Twists.CategoryTheory.Triangulated.StabilityCondition.MassDefect

/-!
# Reassembly of the mass along a chain

Let `0 = F₀ → F₁ → ⋯ → F_n = E` be a chain of maps with cones `D_i`, given as a Postnikov tower of
`E` with distinguished triangles `F_{i-1} → F_i → D_i → F_{i-1}⟦1⟧`. By Ikeda subadditivity each
step has a nonnegative defect `m(F_{i-1}) + m(D_i) - m(F_i)`, and these defects add up to
`Σ_i m(D_i) - m(E)` (`PreStabilityCondition.WithClassMap.sum_massDefect_eq`). So

  `m(E) ≤ Σ_i m(D_i)`, with equality exactly when for every `i` and every `t` the cut composite
  `(D_i)_{≥t} → D_i → F_{i-1}⟦1⟧ → (F_{i-1})_{<t}⟦1⟧` vanishes

(`PreStabilityCondition.WithClassMap.mass_le_sum_of_postnikovTower`,
`PreStabilityCondition.WithClassMap.mass_eq_sum_iff_forall_cutVanishes`): the iterated form of
the criterion for one triangle
(`PreStabilityCondition.WithClassMap.forall_cutVanishes_iff_mass_eq_add`).

## Main results

* `PreStabilityCondition.WithClassMap.sum_massDefect_eq`
* `PreStabilityCondition.WithClassMap.mass_le_sum_of_postnikovTower`
* `PreStabilityCondition.WithClassMap.mass_eq_sum_iff_forall_cutVanishes`

## References

* A. Bapat, A. Deopurkar, A. Licata, *Spherical objects and stability conditions on 2-CY quiver
  categories*, arXiv:2006.15722, Appendix A (rectifiable triangles).

## Tags

mass, Postnikov tower, cut, reassembly
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated

universe u v u'

namespace CategoryTheory.Triangulated

variable {C : Type u} [Category.{v} C] [Limits.HasZeroObject C] [HasShift C ℤ]
  [Preadditive C] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] [IsTriangulated C]

namespace PreStabilityCondition.WithClassMap

variable {Λ : Type u'} [AddCommGroup Λ] {v : K₀ C →+ Λ} (σ : WithClassMap C v)

/-- The defect `m(F_{i-1}) + m(D_i) - m(F_i)` of the `i`-th triangle of a Postnikov tower. -/
def massDefect {E : C} (T : PostnikovTower C E) (i : Fin T.n) : ℝ :=
  σ.mass (T.triangle i).obj₁ + σ.mass (T.factor i) - σ.mass (T.triangle i).obj₂

/-- Each defect is nonnegative (Ikeda subadditivity). -/
theorem massDefect_nonneg {E : C} (T : PostnikovTower C E) (i : Fin T.n) :
    0 ≤ σ.massDefect T i := by
  have := σ.mass_le_add_of_distTriang _ (T.triangle_dist i)
  simp only [massDefect, PostnikovTower.factor]
  linarith

omit [IsTriangulated C] in
/-- **The defects add up**: `Σ_i (m(F_{i-1}) + m(D_i) - m(F_i)) = Σ_i m(D_i) - m(E)`. -/
theorem sum_massDefect_eq {E : C} (T : PostnikovTower C E) :
    ∑ i, σ.massDefect T i = ∑ i, σ.mass (T.factor i) - σ.mass E := by
  classical
  have step : ∀ m (hm : m ≤ T.n), σ.mass (T.chain.obj' m (by omega)) =
      ∑ k : Fin T.n, if k.val < m then σ.mass (T.factor k) - σ.massDefect T k else 0 := by
    intro m
    induction m with
    | zero =>
      intro _
      exact (σ.mass_of_isZero T.base_isZero).trans (by simp)
    | succ m ih =>
      intro hm
      let k₀ : Fin T.n := ⟨m, by omega⟩
      obtain ⟨e₁⟩ := T.triangle_obj₁ k₀
      obtain ⟨e₂⟩ := T.triangle_obj₂ k₀
      have h₂ : σ.mass (T.chain.obj' (m + 1) (by omega)) =
          σ.mass (T.chain.obj' m (by omega)) + (σ.mass (T.factor k₀) - σ.massDefect T k₀) := by
        rw [← σ.mass_iso e₂, ← σ.mass_iso e₁]
        simp only [massDefect]
        ring
      rw [h₂, ih (by omega), show (∑ k : Fin T.n,
          if k.val < m + 1 then σ.mass (T.factor k) - σ.massDefect T k else 0) =
          ∑ k : Fin T.n, ((if k.val < m then σ.mass (T.factor k) - σ.massDefect T k else 0) +
            if k = k₀ then σ.mass (T.factor k) - σ.massDefect T k else 0) from
        Finset.sum_congr rfl fun k _ ↦ by
          by_cases h : k.val < m
          · have : k ≠ k₀ := fun h' ↦ by simp [h', k₀] at h
            simp [h, this, show k.val < m + 1 by omega]
          · by_cases h' : k = k₀
            · subst h'
              simp [k₀]
            · have : ¬ k.val < m + 1 := fun h'' ↦ h' (Fin.ext (by simp [k₀]; omega))
              simp [h, h', this]]
      rw [Finset.sum_add_distrib, Finset.sum_ite_eq' Finset.univ k₀]
      simp
  obtain ⟨eE⟩ := T.top_iso
  have h := step T.n le_rfl
  rw [σ.mass_iso eE] at h
  rw [h, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp [k.isLt]

/-- **The mass of `E` is at most the sum of the masses of the cones of a chain** ending at `E`. -/
theorem mass_le_sum_of_postnikovTower {E : C} (T : PostnikovTower C E) :
    σ.mass E ≤ ∑ i, σ.mass (T.factor i) := by
  have h := σ.sum_massDefect_eq T
  have := Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) ↦ σ.massDefect_nonneg T i
  linarith

/-- **Reassembly by phase.** For a chain `0 = F₀ → F₁ → ⋯ → F_n = E` with cones `D_i` (a Postnikov
tower of `E`), `m(E) = Σ_i m(D_i)` exactly when, for every `i` and every real `t`, the cut
composite `(D_i)_{≥t} → D_i → F_{i-1}⟦1⟧ → (F_{i-1})_{<t}⟦1⟧` vanishes. -/
theorem mass_eq_sum_iff_forall_cutVanishes {E : C} (T : PostnikovTower C E) :
    σ.mass E = ∑ i, σ.mass (T.factor i) ↔
      ∀ i t, σ.slicing.CutVanishes t (T.triangle i).mor₃ := by
  have hstep : ∀ i, (∀ t, σ.slicing.CutVanishes t (T.triangle i).mor₃) ↔
      σ.massDefect T i = 0 := fun i ↦ by
    rw [σ.forall_cutVanishes_iff_mass_eq_add (T.triangle_dist i)]
    simp only [massDefect, PostnikovTower.factor]
    constructor <;> intro h <;> linarith
  rw [forall_congr' hstep]
  have h := σ.sum_massDefect_eq T
  constructor
  · intro hE i
    exact (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ σ.massDefect_nonneg T i).1
      (by linarith) i (Finset.mem_univ _)
  · intro h0
    have : ∑ i, σ.massDefect T i = 0 := Finset.sum_eq_zero fun i _ ↦ h0 i
    linarith

end PreStabilityCondition.WithClassMap

end CategoryTheory.Triangulated
