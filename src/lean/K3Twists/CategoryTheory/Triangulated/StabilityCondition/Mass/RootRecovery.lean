/-
Copyright (c) 2026 Chris Dare. All rights reserved.
Released under the MIT license.
-/
import K3Twists.CategoryTheory.Triangulated.StabilityCondition.Mass.InteriorProfile

/-!
# Period recovery over a spanning family of roots

`exists_linearIsometryEquiv_of_mass_eq_mul` recovers the central charge, up to scale and an
isometry of `ℂ`, from the masses of spherical objects when the classes lie in a real Mukai lattice
with the doubled line-bundle classes (Kikuta–Koseki–Ouchi, arXiv:2504.12253, Proposition 3.10).
This file states the same recovery for classes in any real space `V` with a symmetric form `B`
and a family `δ` of roots (`B(δ_i, δ_i) = -2`) spanning `V`, with nonzero integral pairings
`B(δ_i, δ_j)` for `i ≠ j`. The roots used are the `δ_i` and their reflections
`δ_j + B(δ_i, δ_j) δ_i`, which lie in the lattice the family spans.

This applies to a 2-Calabi–Yau category whose numerical lattice is spanned by roots, such as the
Kuznetsov component of a special cubic fourfold with roots, with the semistable representatives
of root classes given by Bayer–Lahoz–Macrì–Nuer–Perry–Stellari, *Stability conditions in
families*, Theorem 29.2 (1); for a twisted K3 surface by Bayer–Macrì, arXiv:1301.6968,
Theorem 2.15 (a). Where the lattice has no roots, as for a very general Kuznetsov component, the
statement says nothing.

* `exists_linearIsometryEquiv_of_mass_eq_mul_roots`: if two stability conditions have
  proportional masses on the spherical objects, `m_σ = c m_τ`, their charges differ by `c` times a
  real-linear isometry of `ℂ`.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated Set Submodule

universe u v u'

namespace CategoryTheory.Triangulated.PreStabilityCondition.WithClassMap

variable {C : Type u} [Category.{v} C] [HasZeroObject C] [HasShift C ℤ]
  [Preadditive C] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]
  {V : Type u'} [AddCommGroup V] [Module ℝ V] {v : K₀ C →+ V}

/-- **Proportional masses have equivalent charges, over a spanning family of roots.** Let `B` be
a symmetric form on the real space `V` of classes, and `δ` a family of roots spanning `V` whose
pairings `B(δ_i, δ_j)` are nonzero integers for `i ≠ j`. Let the charges of `σ` and `τ` be the
real-linear maps `Zσ`, `Zτ`, with `Zτ` surjective. If every root of the lattice spanned by `δ`
has semistable representatives in `𝒮` for both, and `m_σ = c m_τ` on `𝒮` with `c > 0`, then
`Zσ = c A Zτ` for a real-linear isometry `A` of `ℂ`. -/
theorem exists_linearIsometryEquiv_of_mass_eq_mul_roots {ι : Type*} [LinearOrder ι]
    (B : LinearMap.BilinForm ℝ V) (hB : ∀ x y, B x y = B y x) {δ : ι → V}
    (hroot : ∀ i, B (δ i) (δ i) = -2) (hδ : span ℝ (range δ) = ⊤)
    (hne : ∀ i j, i ≠ j → B (δ i) (δ j) ≠ 0) (hint : ∀ i j, ∃ n : ℤ, B (δ i) (δ j) = n)
    (σ τ : WithClassMap C v) {Zσ Zτ : V →ₗ[ℝ] ℂ} (hσZ : ∀ x, σ.Z x = Zσ x)
    (hτZ : ∀ x, τ.Z x = Zτ x) (hZ : Function.Surjective Zτ) {𝒮 : Set C} {R : Set V}
    (hσ : σ.HasSemistableRepresentatives 𝒮 R) (hτ : τ.HasSemistableRepresentatives 𝒮 R)
    (hR : ∀ x ∈ span ℤ (range δ), B x x = -2 → x ∈ R) {c : ℝ} (hc : 0 < c)
    (hm : ∀ S ∈ 𝒮, σ.mass S = c * τ.mass S) :
    ∃ A : ℂ ≃ₗᵢ[ℝ] ℂ, ∀ x, Zσ x = c • A (Zτ x) := by
  have hnorm : ∀ x ∈ span ℤ (range δ), B x x = -2 → ‖Zσ x‖ = c * ‖Zτ x‖ := by
    intro x hx hxx
    rw [← hσZ, ← hτZ]
    exact σ.norm_charge_eq_mul_of_mass_eq_mul τ hc.le hm (hσ x (hR x hx hxx))
      (hτ x (hR x hx hxx))
  have hδZ : ∀ k, δ k ∈ span ℤ (range δ) := fun k => subset_span ⟨k, rfl⟩
  refine Mukai.exists_linearIsometryEquiv_of_norm_eq_add_smul hδ
    (t := fun i j => B (δ i) (δ j)) (fun i j hij => hne i j hij.ne) hZ hc
    (fun i => hnorm _ (hδZ i) (hroot i)) fun i j _ => hnorm _ ?_ ?_
  · obtain ⟨n, hn⟩ := hint i j
    rw [hn, Int.cast_smul_eq_zsmul]
    exact add_mem (hδZ j) (zsmul_mem (hδZ i) n)
  · simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
      hroot, hB (δ j) (δ i)]
    ring

end CategoryTheory.Triangulated.PreStabilityCondition.WithClassMap
