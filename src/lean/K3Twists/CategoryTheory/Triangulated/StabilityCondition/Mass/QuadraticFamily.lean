/-
Copyright (c) 2026 Chris Dare. All rights reserved.
Released under the MIT license.
-/
import K3Twists.AlgebraicGeometry.Surface.K3.CuspPoint

/-!
# Unbounded masses of a quadratic family of classes

Let `σ` be a prestability condition with class map `v : K₀(C) → Λ`, let `a`, `b`, `c ∈ Λ`, and let
`L j` be objects of class `a + jb + j²c`. If `Z(c) ≠ 0`, the masses `m_σ(L j)` are unbounded
(`PreStabilityCondition.WithClassMap.not_bddAbove_mass_of_quadratic`): `|Z(L j)| ≤ m_σ(L j)` and
a complex quadratic polynomial bounded on `ℕ` is constant (`Complex.eq_zero_of_norm_quadratic_le`).
So the mass is not a multiple of a functional that is constant on the `L j`
(`not_exists_mass_eq_mul_of_quadratic`).

The hypothesis `Z(c) ≠ 0` holds when `c` is a nonzero isotropic class and `Z` kills no nonzero
isotropic class, as for the charge of a positive period in signature `(2, n)`, whose kernel is
negative definite (`Mukai.negDef_ker_periodCharge`). The line bundles `𝒪(jH)` of a K3 surface,
of classes `(1, 0, 1) + j(0, H, 0) + j²(0, 0, H²/2)`, are the instance
`AlgebraicGeometry.K3.not_bddAbove_mass_lineBundle`; the statement here uses no lattice.

## Tags

mass, central charge, unbounded, cusp
-/

open CategoryTheory CategoryTheory.Limits

universe u v u'

namespace CategoryTheory.Triangulated.PreStabilityCondition.WithClassMap

variable {C : Type u} [Category.{v} C] [HasZeroObject C] [HasShift C ℤ]
  [Preadditive C] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]
  {Λ : Type u'} [AddCommGroup Λ] {v : K₀ C →+ Λ}

/-- **The masses of a quadratic family of classes are unbounded** when the quadratic coefficient
has nonzero charge. -/
theorem not_bddAbove_mass_of_quadratic (σ : WithClassMap C v) {a b c : Λ} (hc : σ.Z c ≠ 0)
    (L : ℕ → C) (hL : ∀ j : ℕ, classOf C v (L j) = a + (j : ℤ) • b + ((j : ℤ) ^ 2) • c) :
    ¬BddAbove (Set.range fun j ↦ σ.mass (L j)) := by
  rintro ⟨M, hM⟩
  have h : ∀ j : ℕ, ‖σ.Z a + j * σ.Z b + (j : ℂ) ^ 2 * σ.Z c‖ ≤ M := fun j ↦ by
    have := (σ.norm_charge_le_mass (L j)).trans (hM ⟨j, rfl⟩)
    rw [charge_def, hL j, map_add, map_add, map_zsmul, map_zsmul, zsmul_eq_mul,
      zsmul_eq_mul] at this
    push_cast at this
    exact this
  exact hc (Complex.eq_zero_of_norm_quadratic_le h).2

/-- **The mass is not a multiple of a functional constant on a quadratic family**: if `R` takes
the value `1` on the objects `L j`, then `m_σ` is not `c · R` on them. -/
theorem not_exists_mass_eq_mul_of_quadratic (σ : WithClassMap C v) {a b c : Λ}
    (hc : σ.Z c ≠ 0) (L : ℕ → C)
    (hL : ∀ j : ℕ, classOf C v (L j) = a + (j : ℤ) • b + ((j : ℤ) ^ 2) • c) (R : C → ℝ)
    (hR : ∀ j, R (L j) = 1) : ¬∃ r : ℝ, ∀ j, σ.mass (L j) = r * R (L j) := by
  rintro ⟨r, hr⟩
  refine σ.not_bddAbove_mass_of_quadratic hc L hL ⟨r, ?_⟩
  rintro _ ⟨j, rfl⟩
  simp [hr j, hR j]

end CategoryTheory.Triangulated.PreStabilityCondition.WithClassMap
