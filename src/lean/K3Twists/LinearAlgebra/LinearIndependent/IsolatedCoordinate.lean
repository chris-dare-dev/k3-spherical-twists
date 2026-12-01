/-
Copyright (c) 2026 Chris Dare. All rights reserved.
Released under the MIT license.
-/
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.LinearAlgebra.FreeModule.StrongRankCondition
import Mathlib.LinearAlgebra.LinearIndependent.Defs

/-!
# Families with an isolated unit coordinate

Let `M` be a module over a commutative ring `R` with coordinate functionals `f_c`. A family
`v_N` in which each `v_N` has a coordinate where it is a unit and every other member of the family
vanishes is linearly independent (`linearIndependent_of_isolated_unit`): a relation
`Σ a_N v_N = 0` read in the coordinate of `N` gives `a_N u = 0` with `u` a unit. Over a nontrivial
commutative ring, which has the strong rank condition, a finitely generated submodule therefore
contains only finitely many members of such a family (`finite_setOf_mem_of_isolated_unit`).

For the Harder–Narasimhan towers of twist words this is the linear algebra of the statement that
the tower vectors `h_N` in a free `ℤ[q^{±1}]`-module admit no finite automaton: if each `h_N` has a
coordinate where it is a unit and all the others vanish, no finitely generated submodule holds
infinitely many of them. The geometric input, the existence of such coordinates for the towers,
is not stated here.
-/

open Submodule

variable {R M ι κ : Type*} [CommRing R] [AddCommGroup M] [Module R M]

/-- **A family with an isolated unit coordinate is linearly independent.** If for each `i` some
coordinate `f c` takes a unit value at `v i` and vanishes at every `v j`, `j ≠ i`, then `v` is
linearly independent. -/
theorem linearIndependent_of_isolated_unit {v : ι → M} {f : κ → M →ₗ[R] R}
    (h : ∀ i, ∃ c, IsUnit (f c (v i)) ∧ ∀ j, j ≠ i → f c (v j) = 0) :
    LinearIndependent R v := by
  classical
  rw [linearIndependent_iff']
  intro s g hg i hi
  obtain ⟨c, hu, h0⟩ := h i
  have := congrArg (f c) hg
  rw [map_sum, map_zero, Finset.sum_eq_single i (fun j _ hji => by
    rw [map_smul, h0 j hji, smul_zero]) (fun hi' => absurd hi hi'), map_smul, smul_eq_mul] at this
  exact (hu.mul_left_eq_zero).mp this

/-- **No finitely generated submodule holds infinitely many members** of a family with an
isolated unit coordinate, over a nontrivial commutative ring. -/
theorem finite_setOf_mem_of_isolated_unit [Nontrivial R] {v : ι → M} {f : κ → M →ₗ[R] R}
    (h : ∀ i, ∃ c, IsUnit (f c (v i)) ∧ ∀ j, j ≠ i → f c (v j) = 0) {N : Submodule R M}
    (hN : N.FG) : {i | v i ∈ N}.Finite := by
  obtain ⟨w, hw⟩ := hN
  have hli := (linearIndependent_of_isolated_unit h).comp
    (Subtype.val : {i | v i ∈ N} → ι) Subtype.val_injective
  have := hli.finite_of_le_span_finite _ (w : Set M) (by
    rintro _ ⟨⟨i, hi⟩, rfl⟩
    rw [hw]; exact hi)
  exact Set.toFinite _
