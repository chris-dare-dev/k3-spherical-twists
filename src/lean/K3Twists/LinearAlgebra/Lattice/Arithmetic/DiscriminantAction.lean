/-
Copyright (c) 2026 Chris Dare. All rights reserved.
Released under the MIT license.
-/
import K3Twists.LinearAlgebra.Lattice.Arithmetic.Gluing

/-!
# Maps that fix the orthogonal complement act trivially on the discriminant group

The setting of `LinearAlgebra/Lattice/Arithmetic/Gluing.lean`: a unimodular lattice `L` in a
finite-dimensional vector space `V` over a field of characteristic zero, a saturated `N ≤ L` with
the form nondegenerate on `W = span N`, and the dual `N^∨ = {x : B(x, N) ⊆ ℤ}`. The discriminant
group of `N` is `(W ∩ N^∨)/N`.

* `sub_mem_of_mem_dualSubmodule`: a linear map `g` of `V` that preserves `L` and `W` and is the
  identity on `W^⊥` **acts trivially on the discriminant group of `N`**: `g x - x ∈ N` for every
  `x ∈ W ∩ N^∨`.

The proof: `x` is the `W`-part of some `ℓ ∈ L` (`exists_mem_eq_proj`), so
`g x - x = g ℓ - ℓ ∈ L ∩ W = N`. For `L = H²` of a K3 surface and `N` its Néron–Severi lattice,
`W^⊥` is the transcendental part; this is the form in which an isometry of `N` that extends by
the identity of the transcendental lattice acts on `N^∨/N` (Nikulin, §1).

## References

* V. V. Nikulin, *Integral symmetric bilinear forms and some of their applications*, Math. USSR
  Izv. 14 (1980), §1.
-/

namespace IntegralLattice

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] {B : LinearMap.BilinForm K V}

/-- **Trivial action on the discriminant group.** Let `L` be unimodular, `N ≤ L` saturated with
`B` nondegenerate on `W = span_K N`, and `g` a linear map that preserves `L` and `W` and is the
identity on `W^⊥`. Then `g x - x ∈ N` for every `x ∈ W ∩ N^∨`. -/
theorem sub_mem_of_mem_dualSubmodule [CharZero K] [FiniteDimensional K V]
    (hB : ∀ x y, B x y = B y x) {L N : Submodule ℤ V} [Module.Finite ℤ L] (hNL : N ≤ L)
    (hunimod : ∀ f : L →ₗ[ℤ] ℤ, ∃ ℓ ∈ L, ∀ (y : V) (hy : y ∈ L), B ℓ y = f ⟨y, hy⟩)
    (hsat : ∀ x ∈ L, x ∈ Submodule.span K (N : Set V) → x ∈ N)
    (hnd : (B.restrict (Submodule.span K (N : Set V))).Nondegenerate) (g : V →ₗ[K] V)
    (hgL : Set.MapsTo g L L)
    (hgW : ∀ w ∈ Submodule.span K (N : Set V), g w ∈ Submodule.span K (N : Set V))
    (hgW' : ∀ w ∈ B.orthogonal (Submodule.span K (N : Set V)), g w = w) {x : V}
    (hxW : x ∈ Submodule.span K (N : Set V)) (hxN : x ∈ B.dualSubmodule N) :
    g x - x ∈ N := by
  obtain ⟨ℓ, hℓ, w', hw', hsum⟩ := exists_mem_eq_proj hB hNL hunimod hsat hnd hxW hxN
  have h : g x - x = g ℓ - ℓ := by
    rw [← hsum, map_add, hgW' w' hw']
    abel
  refine hsat _ ?_ (Submodule.sub_mem _ (hgW x hxW) hxW)
  rw [h]
  exact L.sub_mem (hgL hℓ) hℓ

end IntegralLattice
