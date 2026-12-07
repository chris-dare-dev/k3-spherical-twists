/-
Copyright (c) 2026 Chris Dare. All rights reserved.
Released under the MIT license.
-/
import K3Twists.CategoryTheory.Triangulated.StabilityCondition.Mass.TwistLimit

/-!
# The mass of `T_A^k E` for every integer `k`

Over `TwistConeHypotheses` (the cone of `E → T_A^{±k} E` is a sum of `h(E)` shifted copies of the
cell object `Λ_k`), suppose the cells have the mass of their `k` factors,
`m_σ(Λ_k) = k m_σ(A)`. Then for every probe `E` (no nonzero summand in the thick subcategory of
`A`) and every nonzero integer `k`,

  `|m_σ(T_A^k E) - |k| m_σ(A) h(E)| ≤ m_σ(E)`
  (`TwistConeHypotheses.abs_mass_twist_sub_le_of_mass_cell`).

For an arbitrary object `E ≅ F ⊞ I` with `F` a probe and `I` in the thick subcategory of `A`, on
which `T_A^k` acts by the shift `⟦-k⟧`, the same bound holds with `h(F)`, the reduced Hom
functional of `E`, in place of `h(E)`
(`TwistConeHypotheses.abs_mass_twist_sub_le_of_iso_biprod`).

The cell masses are equal to `k m_σ(A)` when the centre is semistable, since then the filtration of
`Λ_k` by shifts of `A` is its HN filtration (`LadderFamily.mass_ladder`); in general the library
has `m_σ(Λ_k) ≤ k m_σ(A)` (`TwistConeHypotheses.mass_cell_le`), and the equality is a hypothesis
here. The action of `T_A^k` on the summand `I` and its additivity are hypotheses as well.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated

universe u v u'

namespace CategoryTheory.Triangulated

variable {C : Type u} [Category.{v} C] [HasZeroObject C] [HasShift C ℤ]
  [Preadditive C] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] [IsTriangulated C]

open PreStabilityCondition

namespace TwistConeHypotheses

variable {Λ : Type u'} [AddCommGroup Λ] {v : K₀ C →+ Λ} {σ : WithClassMap C v}
  (H : TwistConeHypotheses (C := C)) (hσ : σ.MassSubadditive)
include hσ

/-- **The twist estimate for every nonzero power.** If `m_σ(Λ_k) = k m_σ(A)` for all `k`, then
`|m_σ(T_A^k E) - |k| m_σ(A) h(E)| ≤ m_σ(E)` for every probe `E` and every integer `k ≠ 0`. -/
theorem abs_mass_twist_sub_le_of_mass_cell
    (hcell : ∀ k : ℕ, σ.mass (H.cell k) = k * σ.mass H.centre) {E : C} (hE : H.IsProbe E)
    {k : ℤ} (hk : k ≠ 0) :
    |σ.mass (H.twist k E) - |k| * σ.mass H.centre * H.hom E| ≤ σ.mass E := by
  rcases le_or_gt 0 k with h0 | h0
  · obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le h0
    have hn : 1 ≤ n := by omega
    have := H.abs_mass_twist_sub_le hσ hE hn
    rw [hcell n] at this
    rw [abs_of_nonneg h0]
    convert this using 3
    push_cast; ring
  · obtain ⟨n, hn⟩ : ∃ n : ℕ, k = -n := ⟨k.natAbs, by omega⟩
    subst hn
    have hn : 1 ≤ n := by omega
    have := H.abs_mass_twist_neg_sub_le hσ hE hn
    rw [hcell n] at this
    rw [abs_neg, Nat.abs_cast]
    convert this using 3
    push_cast; ring

/-- **The twist estimate for an arbitrary object.** Let `E ≅ F ⊞ I` with `F` a probe, and let
`T_A^k E ≅ T_A^k F ⊞ I⟦-k⟧` (the twist is additive and shifts the objects of the thick
subcategory of `A`). If `m_σ(Λ_j) = j m_σ(A)` for all `j`, then
`|m_σ(T_A^k E) - |k| m_σ(A) h(F)| ≤ m_σ(E)` for every integer `k ≠ 0`. -/
theorem abs_mass_twist_sub_le_of_iso_biprod
    (hcell : ∀ k : ℕ, σ.mass (H.cell k) = k * σ.mass H.centre) {E F I : C} (hF : H.IsProbe F)
    (eE : E ≅ F ⊞ I) {k : ℤ} (hk : k ≠ 0) (eT : H.twist k E ≅ H.twist k F ⊞ I⟦-k⟧) :
    |σ.mass (H.twist k E) - |k| * σ.mass H.centre * H.hom F| ≤ σ.mass E := by
  have h := H.abs_mass_twist_sub_le_of_mass_cell hσ hcell hF hk
  rw [σ.mass_iso eT, σ.mass_biprod, σ.mass_shift, σ.mass_iso eE, σ.mass_biprod]
  have hI := σ.mass_nonneg I
  rw [abs_le] at h ⊢
  constructor <;> linarith [h.1, h.2]

end TwistConeHypotheses

end CategoryTheory.Triangulated
