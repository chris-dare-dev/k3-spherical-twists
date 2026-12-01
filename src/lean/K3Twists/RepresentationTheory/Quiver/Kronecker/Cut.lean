/-
Copyright (c) 2026 Chris Dare. All rights reserved.
Released under the MIT license.
-/
import K3Twists.RepresentationTheory.Quiver.Kronecker.Budget

/-!
# The three types of a cut with two self-extensions

Let `N = extension A B ξ` be an extension `0 → A → N → B → 0` of representations of the doubled
Kronecker quiver with the preprojective relations and `Hom(A, B) = 0`, and write
`c = dim Ext¹(B, A)/(End(A) ξ + ξ End(B))`, the rank of the map `Ext¹(B, A) → Ext¹(N, N)`,
`v ↦ i v p`. Mukai's equality (`finrank_Ext1_extension`) reads `e(N) = e(A) + e(B) + 2c`, and
`e = dim Ext¹(-, -)` is even on these representations (`DoubledRep.even_selfExtDim`). So:

* `DoubledRep.cut_trichotomy`: **if `e(N) = 2`, exactly one of `(e(A), e(B), c)` is `(2, 0, 0)`,
  `(0, 2, 0)` or `(0, 0, 1)`**: `A` semirigid, `B` semirigid, or both rigid with the
  non-rigidity of `N` in the class `ξ`, whose orbit then has codimension one in `Ext¹(B, A)`;
* `DoubledRep.selfExtDim_extension_zero`: **the direct sum** `A ⊕ B`, the extension with
  `ξ = 0`, has `e(A ⊕ B) = e(A) + e(B) + 2 dim Ext¹(B, A)` when `Hom(A, B) = 0`, so a direct sum
  with `e = 2` either has a semirigid summand and no extensions from `B` to `A`, or two rigid
  summands with a line of extensions (`DoubledRep.selfExtDim_extension_zero_eq_two`): the unsplit
  and the split kinds.

These are the trichotomy of a cut and the dichotomy of a direct sum of semirigid layers, in the
quiver model where Mukai's lemma is an equality with its defect.

## Tags

preprojective algebra, Kronecker quiver, extension, semirigid, Mukai's lemma
-/

namespace Quiver.Kronecker.DoubledRep

open Module

variable {k ι : Type*} [Field k] [Fintype ι]
  {V₀ V₁ W₀ W₁ : Type*} [AddCommGroup V₀] [Module k V₀] [AddCommGroup V₁] [Module k V₁]
  [AddCommGroup W₀] [Module k W₀] [AddCommGroup W₁] [Module k W₁]
  [FiniteDimensional k V₀] [FiniteDimensional k V₁] [FiniteDimensional k W₀]
  [FiniteDimensional k W₁]

variable {A : DoubledRep k ι V₀ V₁} {B : DoubledRep k ι W₀ W₁}
  {ξ : (ι → W₀ →ₗ[k] V₁) × (ι → W₁ →ₗ[k] V₀)}

/-- **The three types of a cut.** For an extension `N` of `B` by `A` with `Hom(A, B) = 0` and
`e(N) = 2`, exactly one holds: `A` is semirigid and `B` rigid with `c = 0`; `A` is rigid and `B`
semirigid with `c = 0`; or both are rigid and `c = 1`. Here
`c = dim Ext¹(B, A)/(End(A) ξ + ξ End(B))`. -/
theorem cut_trichotomy (hA : A.IsPreprojective) (hB : B.IsPreprojective)
    (hξ : ξ ∈ cocycles₁ B A) (hAB : Hom A B = ⊥) (hN : selfExtDim (extension A B ξ) = 2) :
    (selfExtDim A = 2 ∧ selfExtDim B = 0 ∧ finrank k (Ext1 B A ⧸ orbitSpan A B ξ) = 0) ∨
      (selfExtDim A = 0 ∧ selfExtDim B = 2 ∧ finrank k (Ext1 B A ⧸ orbitSpan A B ξ) = 0) ∨
      (selfExtDim A = 0 ∧ selfExtDim B = 0 ∧ finrank k (Ext1 B A ⧸ orbitSpan A B ξ) = 1) := by
  have h := finrank_Ext1_extension hA hB hξ hAB
  obtain ⟨a, ha⟩ := even_selfExtDim hA
  obtain ⟨b, hb⟩ := even_selfExtDim hB
  simp only [selfExtDim] at hN ha hb ⊢
  omega

omit [FiniteDimensional k V₀] [FiniteDimensional k V₁] [FiniteDimensional k W₀]
  [FiniteDimensional k W₁] in
/-- At `ξ = 0` the orbit tangent is the coboundaries, so its image in `Ext¹(B, A)` is zero. -/
theorem orbitSpan_zero : orbitSpan A B 0 = ⊥ := by
  refine eq_bot_iff.2 ?_
  have hle : orbitTangent A B 0 ≤ coboundaries₁ B A := by
    rintro _ ⟨⟨a, b, h⟩, rfl⟩
    refine ⟨-h, ?_⟩
    rw [orbitMap_apply, map_neg]
    have h1 : postcomp (0 : (ι → W₀ →ₗ[k] V₁) × (ι → W₁ →ₗ[k] V₀))
        (a : (V₀ →ₗ[k] V₀) × (V₁ →ₗ[k] V₁)) = 0 :=
      Prod.ext (funext fun _ ↦ LinearMap.comp_zero _) (funext fun _ ↦ LinearMap.comp_zero _)
    have h2 : precomp (0 : (ι → W₀ →ₗ[k] V₁) × (ι → W₁ →ₗ[k] V₀))
        (b : (W₀ →ₗ[k] W₀) × (W₁ →ₗ[k] W₁)) = 0 :=
      Prod.ext (funext fun _ ↦ LinearMap.zero_comp _) (funext fun _ ↦ LinearMap.zero_comp _)
    rw [h1, h2]
    abel
  rw [orbitSpan, ← Submodule.mkQ_map_self ((coboundaries₁ B A).comap (cocycles₁ B A).subtype)]
  exact Submodule.map_mono (Submodule.comap_mono hle)

/-- **The direct sum**: `e(A ⊕ B) = e(A) + e(B) + 2 dim Ext¹(B, A)` when `Hom(A, B) = 0`, with
`A ⊕ B` the extension with class `0`. -/
theorem selfExtDim_extension_zero (hA : A.IsPreprojective) (hB : B.IsPreprojective)
    (hAB : Hom A B = ⊥) :
    selfExtDim (extension A B 0) = selfExtDim A + selfExtDim B + 2 * finrank k (Ext1 B A) := by
  have h := finrank_Ext1_extension hA hB (zero_mem _) hAB
  rw [orbitSpan_zero, (Submodule.quotEquivOfEqBot _ rfl).finrank_eq] at h
  exact h

/-- **A direct sum with `e = 2` is unsplit or split**: one summand is semirigid and
`Ext¹(B, A) = 0`, or both are rigid and `Ext¹(B, A)` is a line. -/
theorem selfExtDim_extension_zero_eq_two (hA : A.IsPreprojective) (hB : B.IsPreprojective)
    (hAB : Hom A B = ⊥) (h2 : selfExtDim (extension A B 0) = 2) :
    ((selfExtDim A = 2 ∧ selfExtDim B = 0 ∨ selfExtDim A = 0 ∧ selfExtDim B = 2) ∧
        finrank k (Ext1 B A) = 0) ∨
      (selfExtDim A = 0 ∧ selfExtDim B = 0 ∧ finrank k (Ext1 B A) = 1) := by
  have h := selfExtDim_extension_zero hA hB hAB
  obtain ⟨a, ha⟩ := even_selfExtDim hA
  obtain ⟨b, hb⟩ := even_selfExtDim hB
  omega

end Quiver.Kronecker.DoubledRep
