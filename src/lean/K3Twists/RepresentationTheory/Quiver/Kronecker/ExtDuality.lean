/-
Copyright (c) 2026 Chris Dare. All rights reserved.
Released under the MIT license.
-/
import K3Twists.RepresentationTheory.Quiver.Kronecker.Ext

/-!
# Duality of `Ext¹` in the preprojective model

For representations `X`, `Y` of the doubled Kronecker quiver with the preprojective relations, the
trace pairing `tracePairing₁` between one-cochains of `(X, Y)` and of `(Y, X)` is perfect, and under
it the coboundaries of `(Y, X)` are exactly the cochains orthogonal to the cocycles of `(X, Y)`.
So it descends to a perfect pairing `Ext¹(X, Y) × Ext¹(Y, X) → k`, the Calabi–Yau duality of the
heart of a wall. Composition with linear maps on both sides is adjoint for it, which gives the
statement used for cuts: **`θ ↦ w θ f` kills every class of `Ext¹(X, Y)` exactly when `v ↦ f v w`
kills every class of `Ext¹(Y', X')`**.

## Main results

* `DoubledRep.tracePairing₁_swap`: the trace pairing is antisymmetric.
* `DoubledRep.tracePairing₁_d₀₁_eq_zero`: a cocycle is orthogonal to the coboundaries.
* `DoubledRep.mem_coboundaries₁_of_forall_tracePairing₁`: a cochain orthogonal to all cocycles is a
  coboundary.
* `DoubledRep.tracePairing₁_map₁`: composition on both sides is adjoint for the pairing.
* `DoubledRep.map₁_mem_coboundaries₁_of_forall`: **the duality of the two composites**.

## Tags

preprojective algebra, Kronecker quiver, Ext, Serre duality, Calabi–Yau
-/

namespace Quiver.Kronecker.DoubledRep

open Module

variable {k ι : Type*} [Field k] [Fintype ι]
  {V₀ V₁ W₀ W₁ : Type*} [AddCommGroup V₀] [Module k V₀] [AddCommGroup V₁] [Module k V₁]
  [AddCommGroup W₀] [Module k W₀] [AddCommGroup W₁] [Module k W₁]
  [FiniteDimensional k V₀] [FiniteDimensional k V₁] [FiniteDimensional k W₀]
  [FiniteDimensional k W₁]

/-- The trace pairing is antisymmetric: `⟨f, g⟩ = -⟨g, f⟩`. -/
theorem tracePairing₁_swap (f : (ι → V₀ →ₗ[k] W₁) × (ι → V₁ →ₗ[k] W₀))
    (g : (ι → W₀ →ₗ[k] V₁) × (ι → W₁ →ₗ[k] V₀)) :
    tracePairing₁ k ι V₀ V₁ W₀ W₁ f g = -tracePairing₁ k ι W₀ W₁ V₀ V₁ g f := by
  simp only [tracePairing₁_apply, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [LinearMap.trace_comp_comm' (g.1 i), LinearMap.trace_comp_comm' (g.2 i)]
  ring

omit [FiniteDimensional k V₀] [FiniteDimensional k V₁] in
/-- A cocycle of `(X, Y)` is orthogonal to the coboundaries of `(Y, X)`. -/
theorem tracePairing₁_d₀₁_eq_zero (X : DoubledRep k ι V₀ V₁) (Y : DoubledRep k ι W₀ W₁)
    {g : (ι → V₀ →ₗ[k] W₁) × (ι → V₁ →ₗ[k] W₀)} (hg : g ∈ cocycles₁ X Y)
    (h : (W₀ →ₗ[k] V₀) × (W₁ →ₗ[k] V₁)) :
    tracePairing₁ k ι V₀ V₁ W₀ W₁ g (d₀₁ Y X h) = 0 := by
  have := LinearMap.congr_fun (LinearMap.congr_fun (dualMap_d₀₁_comp_tracePairing₁ X Y) g) h
  simp only [LinearMap.comp_apply, LinearMap.dualMap_apply] at this
  rw [this, mem_cocycles₁.mp hg, map_zero, LinearMap.zero_apply]

/-- **The coboundaries are the orthogonal of the cocycles.** A one-cochain of `(Y, X)` orthogonal
under the trace pairing to every cocycle of `(X, Y)` is a coboundary. The proof counts dimensions:
the orthogonal has dimension `dim C¹ - dim Z¹(X, Y) = rank d₁₂(X, Y) = rank d₀₁(Y, X)`. -/
theorem mem_coboundaries₁_of_forall_tracePairing₁ {X : DoubledRep k ι V₀ V₁}
    {Y : DoubledRep k ι W₀ W₁} {g : (ι → W₀ →ₗ[k] V₁) × (ι → W₁ →ₗ[k] V₀)}
    (hg : ∀ θ ∈ cocycles₁ X Y, tracePairing₁ k ι V₀ V₁ W₀ W₁ θ g = 0) :
    g ∈ coboundaries₁ Y X := by
  set Φ := (cocycles₁ X Y).map (tracePairing₁ k ι V₀ V₁ W₀ W₁)
  have hle : coboundaries₁ Y X ≤ Φ.dualCoannihilator := by
    rintro _ ⟨h, rfl⟩
    rw [Submodule.mem_dualCoannihilator]
    rintro _ ⟨θ, hθ, rfl⟩
    exact tracePairing₁_d₀₁_eq_zero X Y hθ h
  have hΦ : finrank k Φ = finrank k (cocycles₁ X Y) :=
    (Submodule.equivMapOfInjective _ tracePairing₁_injective _).finrank_eq.symm
  have e₁ := Subspace.finrank_add_finrank_dualCoannihilator_eq Φ
  have e₂ := LinearMap.finrank_range_add_finrank_ker (d₁₂ X Y)
  have e₃ := finrank_range_d₁₂ X Y
  have e₄ : finrank k ((ι → V₀ →ₗ[k] W₁) × (ι → V₁ →ₗ[k] W₀)) =
      finrank k ((ι → W₀ →ₗ[k] V₁) × (ι → W₁ →ₗ[k] V₀)) := by
    simp only [Module.finrank_prod, Module.finrank_pi_fintype, Module.finrank_linearMap,
      Finset.sum_const, Finset.card_univ, smul_eq_mul]
    ring
  have heq : coboundaries₁ Y X = Φ.dualCoannihilator := by
    refine Submodule.eq_of_le_of_finrank_eq hle ?_
    change finrank k (LinearMap.range (d₀₁ Y X)) = _
    rw [cocycles₁] at hΦ
    omega
  rw [heq, Submodule.mem_dualCoannihilator]
  rintro _ ⟨θ, hθ, rfl⟩
  exact hg θ hθ

section Adjoint

variable {V₀' V₁' W₀' W₁' : Type*} [AddCommGroup V₀'] [Module k V₀'] [AddCommGroup V₁']
  [Module k V₁'] [AddCommGroup W₀'] [Module k W₀'] [AddCommGroup W₁'] [Module k W₁']
  [FiniteDimensional k V₀'] [FiniteDimensional k V₁'] [FiniteDimensional k W₀']
  [FiniteDimensional k W₁']

omit [FiniteDimensional k V₀] [FiniteDimensional k V₁] [FiniteDimensional k V₀']
  [FiniteDimensional k V₁'] in
/-- **Composition is adjoint for the trace pairing**: `⟨θ, f v w⟩ = ⟨w θ f, v⟩`. -/
theorem tracePairing₁_map₁ (f : (V₀' →ₗ[k] V₀) × (V₁' →ₗ[k] V₁))
    (w : (W₀ →ₗ[k] W₀') × (W₁ →ₗ[k] W₁')) (θ : (ι → V₀ →ₗ[k] W₁) × (ι → V₁ →ₗ[k] W₀))
    (v : (ι → W₀' →ₗ[k] V₁') × (ι → W₁' →ₗ[k] V₀')) :
    tracePairing₁ k ι V₀ V₁ W₀ W₁ θ (map₁ w f v) =
      tracePairing₁ k ι V₀' V₁' W₀' W₁' (map₁ f w θ) v := by
  simp only [tracePairing₁_apply, map₁_apply_fst, map₁_apply_snd]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have h₁ : θ.1 i ∘ₗ f.1 ∘ₗ v.2 i ∘ₗ w.2 = (θ.1 i ∘ₗ f.1 ∘ₗ v.2 i) ∘ₗ w.2 := rfl
  have h₂ : θ.2 i ∘ₗ f.2 ∘ₗ v.1 i ∘ₗ w.1 = (θ.2 i ∘ₗ f.2 ∘ₗ v.1 i) ∘ₗ w.1 := rfl
  rw [h₁, h₂, LinearMap.trace_comp_comm', LinearMap.trace_comp_comm' w.1]
  rfl

/-- **The duality of the two composites.** For linear maps `f : X' → X` and `w : Y → Y'` at the
vertices: if `θ ↦ w θ f` sends every cocycle of `(X, Y)` to a coboundary of `(X', Y')`, then
`v ↦ f v w` sends every cocycle of `(Y', X')` to a coboundary of `(Y, X)`. In terms of classes:
`Ext¹(X, Y) → Ext¹(X', Y')` vanishes exactly when its transpose
`Ext¹(Y', X') → Ext¹(Y, X)` does. -/
theorem map₁_mem_coboundaries₁_of_forall {X : DoubledRep k ι V₀ V₁} {Y : DoubledRep k ι W₀ W₁}
    {X' : DoubledRep k ι V₀' V₁'} {Y' : DoubledRep k ι W₀' W₁'}
    {f : (V₀' →ₗ[k] V₀) × (V₁' →ₗ[k] V₁)} {w : (W₀ →ₗ[k] W₀') × (W₁ →ₗ[k] W₁')}
    (h : ∀ θ ∈ cocycles₁ X Y, map₁ f w θ ∈ coboundaries₁ X' Y')
    {v : (ι → W₀' →ₗ[k] V₁') × (ι → W₁' →ₗ[k] V₀')} (hv : v ∈ cocycles₁ Y' X') :
    map₁ w f v ∈ coboundaries₁ Y X := by
  refine mem_coboundaries₁_of_forall_tracePairing₁ fun θ hθ ↦ ?_
  obtain ⟨h', hh'⟩ := h θ hθ
  rw [tracePairing₁_map₁, ← hh', tracePairing₁_swap, tracePairing₁_d₀₁_eq_zero Y' X' hv h',
    neg_zero]

end Adjoint

end Quiver.Kronecker.DoubledRep
