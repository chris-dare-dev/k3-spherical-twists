/-
Copyright (c) 2026 Chris Dare. All rights reserved.
Released under the MIT license.
-/
import K3Twists.Analysis.Complex.Sector
import K3Twists.CategoryTheory.Triangulated.StabilityCondition.Mass

/-!
# Comparing the masses of two nearby stability conditions

Let `σ₁ = (Z₁, P₁)` and `σ₂ = (Z₂, P₂)` be prestability conditions with the same class map whose
masses are subadditive in triangles (`MassSubadditive`), and let `0 ≤ ε < 1/2` and
`0 ≤ ϑ < cos πε`. Suppose

* every nonzero HN factor, for `σ₂`, of a `σ₁`-semistable object of phase `φ` has phase in
  `[φ - ε, φ + ε]`, and conversely with `σ₁` and `σ₂` exchanged (the slicings are within `ε`);
* `|Z₂(E) - Z₁(E)| ≤ ϑ |Z₁(E)|` for every `σ₁`-semistable `E`.

Then for every object `E`

  `(cos πε - ϑ) m_{σ₁}(E) ≤ m_{σ₂}(E) ≤ (1 + ϑ)/cos πε · m_{σ₁}(E)`
  (`PreStabilityCondition.WithClassMap.mass_le_of_near`,
  `PreStabilityCondition.WithClassMap.le_mass_of_near`).

The proof: charges in a closed sector of half-angle `πε < π/2` satisfy
`Σ |z_i| ≤ |Σ z_i|/cos πε` (`Complex.sum_norm_le_norm_sum_div_cos`), and subadditivity in triangles
gives subadditivity along any Postnikov tower (`PreStabilityCondition.WithClassMap.mass_le_sum`).
For stability conditions, subadditivity is Ikeda, arXiv:1612.00995, Proposition 3.3; in the
library it holds for every prestability condition
(`PreStabilityCondition.WithClassMap.massSubadditive`).
-/

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated Real

universe u v u'

namespace CategoryTheory.Triangulated

variable {C : Type u} [Category.{v} C] [HasZeroObject C] [HasShift C ℤ]
  [Preadditive C] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]
variable {Λ : Type u'} [AddCommGroup Λ] {v : K₀ C →+ Λ}

namespace PreStabilityCondition.WithClassMap

variable (σ : WithClassMap C v)

/-- **Subadditivity along a Postnikov tower.** If the mass is subadditive in triangles, then
`m(E) ≤ Σ_i m(M_i)` over the factors of any Postnikov tower of `E`. -/
theorem mass_le_sum (hσ : σ.MassSubadditive) {E : C} (P : PostnikovTower C E) :
    σ.mass E ≤ ∑ i, σ.mass (P.factor i) := by
  have key : ∀ k (hk : k ≤ P.n),
      σ.mass (P.chain.obj' k (by lia)) ≤ ∑ i : Fin k, σ.mass (P.factor ⟨i, by lia⟩) := by
    intro k
    induction k with
    | zero =>
      intro _
      simp only [Finset.univ_eq_empty, Finset.sum_empty]
      exact (σ.mass_of_isZero P.base_isZero).le
    | succ k ih =>
      intro hk
      rw [Fin.sum_univ_castSucc]
      have h1 := ih (by lia)
      have hT := hσ _ (P.triangle_dist ⟨k, by lia⟩)
      rw [σ.mass_iso (P.triangle_obj₁ ⟨k, by lia⟩).some,
        σ.mass_iso (P.triangle_obj₂ ⟨k, by lia⟩).some] at hT
      exact hT.trans (add_le_add h1 le_rfl)
  exact (σ.mass_iso P.top_iso.some).symm.le.trans (key P.n le_rfl)

/-- The charge of a semistable object of phase `ψ` lies in the closed sector of phase `φ` and
half-width `ε` when `|ψ - φ| ≤ ε` or the object is zero. -/
lemma charge_mem_sector {φ ψ ε : ℝ} {A : C} (hA : σ.slicing.P ψ A)
    (h : ¬IsZero A → |ψ - φ| ≤ ε) (hε : 0 ≤ ε) : σ.charge A ∈ Complex.sector φ ε := by
  by_cases hz : IsZero A
  · exact ⟨0, le_rfl, φ, by simpa using hε, by simp [σ.charge_isZero hz]⟩
  · obtain ⟨m, hm, heq⟩ := σ.compat ψ A hA hz
    exact ⟨m, hm.le, ψ, h hz, heq⟩

/-- **The sector budget for a semistable object.** If the nonzero `σ'`-HN factors of a
`σ`-semistable `E` of phase `φ` have phases within `ε < 1/2` of `φ`, then
`m_{σ'}(E) ≤ |Z'(E)|/cos πε`. -/
lemma mass_le_norm_charge_div_cos (σ' : WithClassMap C v) {φ ε : ℝ} (hε0 : 0 ≤ ε)
    (hε : ε < 1 / 2) {E : C}
    (hnear : ∀ F : HNFiltration C σ'.slicing.P E, ∀ i, ¬IsZero (F.factor i) → |F.φ i - φ| ≤ ε) :
    σ'.mass E ≤ ‖σ'.charge E‖ / Real.cos (π * ε) := by
  obtain ⟨F⟩ := σ'.slicing.hn_exists E
  rw [σ'.mass_eq_sum F, σ'.charge_postnikovTower_eq_sum F.toPostnikovTower]
  exact Complex.sum_norm_le_norm_sum_div_cos hε0 hε _ fun i _ ↦
    σ'.charge_mem_sector (F.semistable i) (hnear F i) hε0

lemma cos_pos_of_lt {ε : ℝ} (hε0 : 0 ≤ ε) (hε : ε < 1 / 2) : 0 < Real.cos (π * ε) := by
  apply Real.cos_pos_of_mem_Ioo
  constructor <;> nlinarith [Real.pi_pos]

/-- **The upper bound.** `m_{σ₂}(E) ≤ (1 + ϑ)/cos πε · m_{σ₁}(E)` for every `E`, if the
`σ₂`-phases of the `σ₁`-semistable objects are within `ε < 1/2` and the charges within `ϑ`. -/
theorem mass_le_of_near (σ₁ σ₂ : WithClassMap C v) (h₂ : σ₂.MassSubadditive) {ε ϑ : ℝ}
    (hε0 : 0 ≤ ε) (hε : ε < 1 / 2)
    (hnear : ∀ φ E, σ₁.slicing.P φ E → ∀ F : HNFiltration C σ₂.slicing.P E, ∀ i,
      ¬IsZero (F.factor i) → |F.φ i - φ| ≤ ε)
    (hZ : ∀ φ E, σ₁.slicing.P φ E → ‖σ₂.charge E - σ₁.charge E‖ ≤ ϑ * ‖σ₁.charge E‖)
    (E : C) :
    σ₂.mass E ≤ (1 + ϑ) / Real.cos (π * ε) * σ₁.mass E := by
  have hcos := cos_pos_of_lt hε0 hε
  -- semistable objects
  have hss : ∀ φ A, σ₁.slicing.P φ A →
      σ₂.mass A ≤ (1 + ϑ) / Real.cos (π * ε) * σ₁.mass A := by
    intro φ A hA
    have h1 := σ₂.mass_le_norm_charge_div_cos hε0 hε (hnear φ A hA)
    have h2 : ‖σ₂.charge A‖ ≤ (1 + ϑ) * ‖σ₁.charge A‖ := by
      have h3 := norm_le_norm_add_norm_sub' (σ₂.charge A) (σ₁.charge A)
      have h4 := hZ φ A hA
      linarith
    rw [σ₁.mass_eq_norm_charge_of_semistable hA]
    calc σ₂.mass A ≤ ‖σ₂.charge A‖ / Real.cos (π * ε) := h1
      _ ≤ (1 + ϑ) * ‖σ₁.charge A‖ / Real.cos (π * ε) := div_le_div_of_nonneg_right h2 hcos.le
      _ = _ := by ring
  -- an arbitrary object, through its `σ₁`-HN filtration
  obtain ⟨F⟩ := σ₁.slicing.hn_exists E
  calc σ₂.mass E ≤ ∑ i, σ₂.mass (F.factor i) := σ₂.mass_le_sum h₂ F.toPostnikovTower
    _ ≤ ∑ i, (1 + ϑ) / Real.cos (π * ε) * σ₁.mass (F.factor i) :=
        Finset.sum_le_sum fun i _ ↦ hss _ _ (F.semistable i)
    _ = (1 + ϑ) / Real.cos (π * ε) * σ₁.mass E := by
        rw [← Finset.mul_sum, σ₁.mass_eq_sum F]
        congr 1
        exact Finset.sum_congr rfl fun i _ ↦
          σ₁.mass_eq_norm_charge_of_semistable (F.semistable i)

/-- **The lower bound.** `(cos πε - ϑ) m_{σ₁}(E) ≤ m_{σ₂}(E)` for every `E`, if the `σ₁`-phases
of the `σ₂`-semistable objects are within `ε < 1/2`, `ϑ ≤ cos πε`, and the charges of the
`σ₁`-semistable objects are within `ϑ`. -/
theorem le_mass_of_near (σ₁ σ₂ : WithClassMap C v) (h₁ : σ₁.MassSubadditive) {ε ϑ : ℝ}
    (hε0 : 0 ≤ ε) (hε : ε < 1 / 2) (hϑ : ϑ ≤ Real.cos (π * ε))
    (hnear : ∀ ψ A, σ₂.slicing.P ψ A → ∀ F : HNFiltration C σ₁.slicing.P A, ∀ i,
      ¬IsZero (F.factor i) → |F.φ i - ψ| ≤ ε)
    (hZ : ∀ φ E, σ₁.slicing.P φ E → ‖σ₂.charge E - σ₁.charge E‖ ≤ ϑ * ‖σ₁.charge E‖)
    (E : C) :
    (Real.cos (π * ε) - ϑ) * σ₁.mass E ≤ σ₂.mass E := by
  have hc : 0 ≤ Real.cos (π * ε) - ϑ := by linarith
  -- semistable objects of `σ₂`
  have hss : ∀ ψ A, σ₂.slicing.P ψ A →
      (Real.cos (π * ε) - ϑ) * σ₁.mass A ≤ σ₂.mass A := by
    intro ψ A hA
    obtain ⟨G⟩ := σ₁.slicing.hn_exists A
    -- `cos πε · m₁(A) ≤ |Z₁(A)|`
    have h1 : Real.cos (π * ε) * σ₁.mass A ≤ ‖σ₁.charge A‖ := by
      have := σ₁.mass_le_norm_charge_div_cos hε0 hε (hnear ψ A hA)
      rwa [le_div_iff₀ (cos_pos_of_lt hε0 hε), mul_comm] at this
    -- `|Z₂(A) - Z₁(A)| ≤ ϑ m₁(A)`
    have h2 : ‖σ₂.charge A - σ₁.charge A‖ ≤ ϑ * σ₁.mass A := by
      rw [σ₂.charge_postnikovTower_eq_sum G.toPostnikovTower,
        σ₁.charge_postnikovTower_eq_sum G.toPostnikovTower, ← Finset.sum_sub_distrib,
        σ₁.mass_eq_sum G, Finset.mul_sum]
      exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ hZ _ _ (G.semistable i))
    rw [σ₂.mass_eq_norm_charge_of_semistable hA]
    have h3 := norm_sub_norm_le (σ₁.charge A) (σ₁.charge A - σ₂.charge A)
    rw [sub_sub_cancel, norm_sub_rev] at h3
    nlinarith
  -- an arbitrary object, through its `σ₂`-HN filtration
  obtain ⟨F⟩ := σ₂.slicing.hn_exists E
  calc (Real.cos (π * ε) - ϑ) * σ₁.mass E
      ≤ (Real.cos (π * ε) - ϑ) * ∑ i, σ₁.mass (F.factor i) :=
        mul_le_mul_of_nonneg_left (σ₁.mass_le_sum h₁ F.toPostnikovTower) hc
    _ = ∑ i, (Real.cos (π * ε) - ϑ) * σ₁.mass (F.factor i) := Finset.mul_sum _ _ _
    _ ≤ ∑ i, σ₂.mass (F.factor i) := Finset.sum_le_sum fun i _ ↦ hss _ _ (F.semistable i)
    _ = σ₂.mass E := by
        rw [σ₂.mass_eq_sum F]
        exact Finset.sum_congr rfl fun i _ ↦
          σ₂.mass_eq_norm_charge_of_semistable (F.semistable i)

end PreStabilityCondition.WithClassMap

end CategoryTheory.Triangulated
