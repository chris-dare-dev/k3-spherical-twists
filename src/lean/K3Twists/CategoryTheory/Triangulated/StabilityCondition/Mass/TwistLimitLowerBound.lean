/-
Copyright (c) 2026 Chris Dare. All rights reserved.
Released under the MIT license.
-/
import K3Twists.CategoryTheory.Triangulated.StabilityCondition.Mass.TwistLimit
import K3Twists.CategoryTheory.Triangulated.StabilityCondition.WallAlgorithm
import K3Twists.CategoryTheory.Triangulated.StabilityCondition.Weak.Foundation.Slicing.ConsecutivePhases

/-!
# The twist limit at every stability condition

`TwistConeHypotheses.exists_tendsto_mass_twist` takes as a hypothesis that the cell masses
`λ_k = m_σ(Λ_k)` of a spherical centre `A` grow at least linearly. In a `2`-Calabi–Yau category
this holds at every stability condition, with the constant `s₀` of the support property and the
width `w = φ⁺(A) - φ⁻(A)` of the centre:

  `s₀ (k - w) ≤ λ_k`.

The cell `Λ_k` is indecomposable, and it receives a nonzero map from `A⟦1⟧` and maps nonzero to
`A⟦2 - k⟧`. The first map forces `φ⁺(Λ_k) ≥ φ⁻(A) + 1` and the second `φ⁻(Λ_k) ≤ φ⁺(A) + 2 - k`,
by the slicing axiom. An indecomposable object has consecutive HN phases at distance at most one
(`HNFiltration.phase_le_phase_succ_add_one`), so at least `1 + φ⁺(Λ_k) - φ⁻(Λ_k) ≥ k - w` HN
factors, each of mass at least `s₀`
(`PreStabilityCondition.WithClassMap.mul_le_mass_of_indecomposable`).

The three facts about the cells are hypotheses of the theorems, not fields of
`TwistConeHypotheses`: for an arbitrary spherical centre their only source states them for the
cell objects built from the module `Ext^*(A, -)` over `Ext^*(A, A)`, and **that source has no
published proof and no human review**.

## Main results

* `TwistConeHypotheses.mul_sub_le_mass_cell`: `s₀ (k - w) ≤ λ_k` for every `k`;
* `TwistConeHypotheses.exists_tendsto_mass_twist_of_indecomposable`: **the twist limit at every
  stability condition**: `λ_k / k → c` with `c ∈ [s₀, m_σ(A)]`, so `c > 0`, and
  `m_σ(T_A^{±k} E) / k → c h(E)` for every probe `E`.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated Filter Topology

universe w u v u'

namespace CategoryTheory.Triangulated

variable {C : Type u} [Category.{v} C] [HasZeroObject C] [HasShift C ℤ]
  [Preadditive C] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] [IsTriangulated C]
  {k : Type w} [Field k] [Linear k C]

open PreStabilityCondition

namespace TwistConeHypotheses

variable {Λ : Type u'} [AddCommGroup Λ] {v : K₀ C →+ Λ} {σ : WithClassMap C v}
  (H : TwistConeHypotheses (C := C))

/-- **The cell masses grow linearly, at every stability condition.** In a `2`-Calabi–Yau
category, if every nonzero semistable object has `‖Z‖ ≥ s₀ ≥ 0`, the centre `A` is nonzero, and
for `k ≥ 1` the cell `Λ_k` is indecomposable with nonzero maps `A⟦1⟧ ⟶ Λ_k` and
`Λ_k ⟶ A⟦2 - k⟧`, then `s₀ (k - w) ≤ m_σ(Λ_k)` for every `k`, with `w = φ⁺(A) - φ⁻(A)`. -/
theorem mul_sub_le_mass_cell (D : SerreFunctor.SerreFunctorData k C)
    (e : D.S ≅ shiftFunctor C (2 : ℤ)) {s₀ : ℝ} (hs₀ : 0 ≤ s₀)
    (hZ : ∀ φ X, σ.slicing.P φ X → ¬IsZero X → s₀ ≤ ‖σ.charge X‖) (hA : ¬IsZero H.centre)
    (hind : ∀ n : ℕ, 1 ≤ n → Indecomposable (H.cell n))
    (hfrom : ∀ n : ℕ, 1 ≤ n → ∃ a : H.centre⟦(1 : ℤ)⟧ ⟶ H.cell n, a ≠ 0)
    (hto : ∀ n : ℕ, 1 ≤ n → ∃ b : H.cell n ⟶ H.centre⟦(2 - n : ℤ)⟧, b ≠ 0) (n : ℕ) :
    s₀ * (n - (σ.slicing.phiPlus C H.centre hA - σ.slicing.phiMinus C H.centre hA)) ≤
      σ.mass (H.cell n) := by
  obtain ⟨FA, hnA, hplus, hminus⟩ := σ.slicing.exists_hn_intrinsic_width C hA
  rw [← hplus, ← hminus]
  have hwA : FA.phiMinus C hnA ≤ FA.phiPlus C hnA := FA.phiMinus_le_phiPlus C hnA
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [σ.mass_of_isZero H.isZero_cell_zero]
    push_cast
    nlinarith
  -- an HN filtration of the cell with nonzero factors
  obtain ⟨F₀⟩ := σ.slicing.hn_exists (H.cell n)
  obtain ⟨G, hG, -⟩ := F₀.exists_nonzero_factors
  have hG0 : 0 < G.n := by
    by_contra h0
    exact (hind n hn).1 (G.isZero_of_length_zero (by omega))
  -- the top phase of the cell is at least `φ⁻(A) + 1`
  have htop : FA.phiMinus C hnA + 1 ≤ G.phiPlus C hG0 := by
    by_contra hlt
    push Not at hlt
    obtain ⟨a, ha⟩ := hfrom n hn
    refine ha (σ.slicing.hom_eq_zero_of_phase_gap C (FA.shift C σ.slicing 1) G
      (fun i j => ?_) a)
    have h1 := (G.phase_mem_range C hG0 j).2
    have h2 := (FA.phase_mem_range C hnA i).1
    change G.φ j < FA.φ i + ((1 : ℤ) : ℝ)
    push_cast
    linarith
  -- the bottom phase of the cell is at most `φ⁺(A) + 2 - n`
  have hbot : G.phiMinus C hG0 ≤ FA.phiPlus C hnA + 2 - n := by
    by_contra hlt
    push Not at hlt
    obtain ⟨b, hb⟩ := hto n hn
    refine hb (σ.slicing.hom_eq_zero_of_phase_gap C G (FA.shift C σ.slicing (2 - n))
      (fun i j => ?_) b)
    have h1 := (G.phase_mem_range C hG0 i).1
    have h2 := (FA.phase_mem_range C hnA j).2
    change FA.φ j + ((2 - n : ℤ) : ℝ) < G.φ i
    push_cast
    linarith
  have hmass := σ.mul_le_mass_of_indecomposable D e hs₀ hZ (hind n hn) G hG hG0
  have hw : (n : ℝ) - (FA.phiPlus C hnA - FA.phiMinus C hnA) ≤
      1 + G.phiPlus C hG0 - G.phiMinus C hG0 := by linarith
  exact (mul_le_mul_of_nonneg_left hw hs₀).trans hmass

/-- **The twist limit at every stability condition.** In a `2`-Calabi–Yau category, under
Ikeda subadditivity, with `‖Z‖ ≥ s₀ > 0` on nonzero semistable objects, a nonzero centre and
cells that are indecomposable with nonzero maps from `A⟦1⟧` and to `A⟦2 - k⟧`: the limit
`c = lim λ_k / k` exists and lies in `[s₀, m_σ(A)]`, so it is positive, and
`m_σ(T_A^{±k} E) / k → c h(E)` for every probe `E`. -/
theorem exists_tendsto_mass_twist_of_indecomposable (hσ : σ.MassSubadditive)
    (D : SerreFunctor.SerreFunctorData k C) (e : D.S ≅ shiftFunctor C (2 : ℤ)) {s₀ : ℝ}
    (hs₀ : 0 < s₀) (hZ : ∀ φ X, σ.slicing.P φ X → ¬IsZero X → s₀ ≤ ‖σ.charge X‖)
    (hA : ¬IsZero H.centre) (hind : ∀ n : ℕ, 1 ≤ n → Indecomposable (H.cell n))
    (hfrom : ∀ n : ℕ, 1 ≤ n → ∃ a : H.centre⟦(1 : ℤ)⟧ ⟶ H.cell n, a ≠ 0)
    (hto : ∀ n : ℕ, 1 ≤ n → ∃ b : H.cell n ⟶ H.centre⟦(2 - n : ℤ)⟧, b ≠ 0) :
    ∃ c ∈ Set.Icc s₀ (σ.mass H.centre),
      Tendsto (fun n : ℕ => σ.mass (H.cell n) / n) atTop (𝓝 c) ∧
      ∀ E, H.IsProbe E →
        Tendsto (fun n : ℕ => σ.mass (H.twist n E) / n) atTop (𝓝 (c * H.hom E)) ∧
          Tendsto (fun n : ℕ => σ.mass (H.twist (-n) E) / n) atTop (𝓝 (c * H.hom E)) :=
  H.exists_tendsto_mass_twist hσ
    (H.mul_sub_le_mass_cell D e hs₀.le hZ hA hind hfrom hto)

end TwistConeHypotheses

end CategoryTheory.Triangulated
