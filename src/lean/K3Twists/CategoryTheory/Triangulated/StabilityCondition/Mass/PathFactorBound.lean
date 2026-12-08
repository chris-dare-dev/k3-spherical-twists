/-
Copyright (c) 2026 Chris Dare. All rights reserved.
Released under the MIT license.
-/
import K3Twists.CategoryTheory.Triangulated.StabilityCondition.Mass.PathVariation
import K3Twists.CategoryTheory.Triangulated.StabilityCondition.Mass.Comparison
import K3Twists.CategoryTheory.Triangulated.StabilityCondition.MassDefect

/-!
# The local factor bound from towers of stable factors

Lemma 18.1 of the paper (`PathVariation.lean`) takes the **local factor bound**
(`LocalFactorBound`) as a hypothesis: at each point `s` of the path, `m_s(E) = Σ_j |Z_s(F_j)|`
for objects `F_j` stable in `σ_s`, and `m_{s'}(E) ≤ Σ_j |Z_{s'}(F_j)|` for `s'` near `s`.

This file reduces it to two statements about the stable factors of `E`
(`StableTowerNearby`):

* at each `s`, `E` has a Postnikov tower whose factors `F_j` are stable in `σ_s`, with
  `m_s(E) = Σ_j |Z_s(F_j)|` (the Jordan–Hölder refinement of the HN filtration, which exists for a
  locally finite slicing);
* each `F_j` stays semistable at the points `s'` near `s` (Proposition 9.3 of the paper,
  Bridgeland's openness of stability).

The inequality at nearby points is then Ikeda's subadditivity along the tower
(`PreStabilityCondition.WithClassMap.mass_le_sum`, with
`PreStabilityCondition.WithClassMap.massSubadditive`, which holds for every prestability
condition) and `m(F) = |Z(F)|` for a semistable `F`.

## Main results

* `LocalFactorBound.of_stableTowerNearby`.
-/

open Set Filter Topology
open CategoryTheory CategoryTheory.Limits

universe u v u'

namespace CategoryTheory.Triangulated

variable {C : Type u} [Category.{v} C] [HasZeroObject C] [HasShift C ℤ]
  [Preadditive C] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] [IsTriangulated C]
variable {Λ : Type u'} [AddCommGroup Λ] {v : K₀ C →+ Λ}

/-- **Towers of stable factors which stay semistable nearby.** At each point `s` of the path,
`E` has a Postnikov tower whose factors are stable in `σ_s`, the mass `m_s(E)` is the sum of the
norms of their charges, and every factor is semistable at the points of the path near `s`. -/
def StableTowerNearby (σ : ℝ → PreStabilityCondition.WithClassMap C v) (I : Set ℝ) (E : C) :
    Prop :=
  ∀ s ∈ I, ∃ P : PostnikovTower C E, (∀ j, ∃ φ, (σ s).slicing.IsStable φ (P.factor j)) ∧
    (σ s).mass E = ∑ j, ‖(σ s).charge (P.factor j)‖ ∧
    ∀ᶠ s' in 𝓝 s, s' ∈ I → ∀ j, ∃ φ, (σ s').slicing.P φ (P.factor j)

/-- **The local factor bound from stable towers.** If the stable factors of `E` at each point
stay semistable nearby, `E` satisfies the local factor bound of Lemma 18.1: Ikeda's subadditivity
along the tower gives `m_{s'}(E) ≤ Σ_j m_{s'}(F_j) = Σ_j |Z_{s'}(F_j)|`. -/
theorem LocalFactorBound.of_stableTowerNearby
    {σ : ℝ → PreStabilityCondition.WithClassMap C v} {I : Set ℝ} {E : C}
    (h : StableTowerNearby σ I E) : LocalFactorBound σ I E := by
  intro s hs
  obtain ⟨P, hst, heq, hnear⟩ := h s hs
  refine ⟨P.n, P.factor, hst, heq, ?_⟩
  filter_upwards [hnear] with s' hs' hs'I
  refine ((σ s').mass_le_sum (σ s').massSubadditive P).trans (le_of_eq ?_)
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  obtain ⟨φ, hφ⟩ := hs' hs'I j
  exact (σ s').mass_eq_norm_charge_of_semistable hφ

end CategoryTheory.Triangulated
