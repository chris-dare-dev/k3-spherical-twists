/-
Copyright (c) 2026 Chris Dare. All rights reserved.
Released under the MIT license.
-/
import K3Twists.LinearAlgebra.Lattice.Arithmetic.DiscriminantAction
import K3Twists.LinearAlgebra.Lattice.Mukai.PointTransvection

/-!
# Tensoring with a line bundle on the discriminant group

Let `E` be a finite-dimensional vector space over a field `K` of characteristic zero with a
symmetric form `b`, and `L ⊂ K ⊕ E ⊕ K` an even unimodular lattice for the Mukai form, as in
`LinearAlgebra/Lattice/Arithmetic/Gluing.lean`: for a K3 surface `X`, the Mukai lattice
`H*(X, ℤ) = U ⊕ H²(X, ℤ)` inside `H*(X, ℚ)`. Let `N ≤ L` be saturated with the form
nondegenerate on `W = span N`, containing the point class `pt = (0, 0, 1)` and `(0, D, 0)`: for
`X`, `N = U ⊕ NS(X)`, the Mukai lattice of the Néron–Severi lattice, and `D = c₁(𝒪(D))`. Then
`W^⊥` is the transcendental part, and tensoring with `𝒪(D)`, `⊗𝒪(D) = tensorLine b D (D²/2)`:

* `tensorLine_apply_eq_self`: is **the identity on every vector orthogonal to `pt` and
  `(0, D, 0)`**, hence on `W^⊥` (`tensorLine_apply_eq_self_of_mem_orthogonal`);
* `tensorLine_mapsTo`: preserves `L` (the integral transvection of
  `BilinearForm.eichler_mapsTo_of_even`), and `tensorLine_mem_span` preserves `W`;
* `tensorLine_sub_mem_of_mem_dualSubmodule`: **acts trivially on the discriminant group of `N`**:
  `(⊗𝒪(D)) x - x ∈ N` for every `x ∈ W ∩ N^∨`.

So the charges `(⊗𝒪(D))ⁿ σ` differ by isometries of `N` that act trivially on its discriminant
group, the hypothesis under which an isometry of `N` extends by the identity of the transcendental
lattice to an isometry of `L` (Nikulin, §1).

## References

* V. V. Nikulin, *Integral symmetric bilinear forms and some of their applications*, Math. USSR
  Izv. 14 (1980), §1.
-/

namespace Mukai

variable {K E : Type*} [Field K] [AddCommGroup E] [Module K E] (b : E →ₗ[K] E →ₗ[K] K)

/-- `⊗𝒪(D) v = v + r (0, D, 0) + (b(c, D) + r q) pt` for `v = (r, c, s)`. -/
theorem tensorLine_eq_add (D : E) (q : K) (v : MukaiLattice K E) :
    tensorLine b D q v = v + v.1 • ((0, D, 0) : MukaiLattice K E) +
      (b v.2.1 D + v.1 * q) • (corankUnit : MukaiLattice K E) := by
  obtain ⟨r, c, s⟩ := v
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp [corankUnit, add_assoc]

/-- **`⊗𝒪(D)` is the identity on the vectors orthogonal to `pt` and to `(0, D, 0)`.** -/
theorem tensorLine_apply_eq_self (hb : ∀ x y, b x y = b y x) (D : E) (q : K)
    {v : MukaiLattice K E} (hpt : mukaiForm b corankUnit v = 0)
    (hD : mukaiForm b (0, D, 0) v = 0) : tensorLine b D q v = v := by
  obtain ⟨r, c, s⟩ := v
  simp only [mukaiForm_apply, corankUnit, pairing_mk, map_zero, LinearMap.zero_apply, zero_mul,
    mul_one, zero_sub, sub_zero, mul_zero, neg_eq_zero] at hpt hD
  subst hpt
  rw [hb] at hD
  refine Prod.ext rfl (Prod.ext ?_ ?_) <;> simp [hD]

variable {b}

/-- **`⊗𝒪(D)` is the identity on `W^⊥`**, for `W` containing `pt` and `(0, D, 0)`. -/
theorem tensorLine_apply_eq_self_of_mem_orthogonal (hb : ∀ x y, b x y = b y x) {D : E} (q : K)
    {W : Submodule K (MukaiLattice K E)} (hpt : corankUnit ∈ W) (hD : ((0, D, 0) : _) ∈ W)
    {v : MukaiLattice K E} (hv : v ∈ (mukaiForm b).orthogonal W) : tensorLine b D q v = v :=
  tensorLine_apply_eq_self b hb D q (hv _ hpt) (hv _ hD)

/-- `⊗𝒪(D)` preserves every subspace containing `pt` and `(0, D, 0)`. -/
theorem tensorLine_mem_span {D : E} (q : K) {W : Submodule K (MukaiLattice K E)}
    (hpt : corankUnit ∈ W) (hD : ((0, D, 0) : _) ∈ W) {v : MukaiLattice K E} (hv : v ∈ W) :
    tensorLine b D q v ∈ W := by
  rw [tensorLine_eq_add]
  exact W.add_mem (W.add_mem hv (W.smul_mem _ hD)) (W.smul_mem _ hpt)

/-- **`⊗𝒪(D)` preserves an even integral lattice containing `pt` and `(0, D, 0)`**, with
`q = D²/2`. -/
theorem tensorLine_mapsTo [CharZero K] {L : Submodule ℤ (MukaiLattice K E)}
    (hint : ∀ x ∈ L, ∀ y ∈ L, ∃ n : ℤ, mukaiForm b x y = n)
    (heven : ∀ x ∈ L, ∃ n : ℤ, mukaiForm b x x = 2 * n) {D : E} (hpt : corankUnit ∈ L)
    (hD : ((0, D, 0) : MukaiLattice K E) ∈ L) :
    Set.MapsTo (tensorLine b D (b D D / 2)) L L := by
  have hD' : ((0, -D, 0) : MukaiLattice K E) ∈ L := by
    simpa using L.neg_mem hD
  have h := BilinearForm.eichler_mapsTo_of_even (mukaiForm b) L.toAddSubgroup hint heven
    (e := corankUnit) (a := (0, -D, 0)) hpt hD'
  have hq : mukaiForm b ((0, -D, 0) : MukaiLattice K E) (0, -D, 0) = b D D := by simp
  rw [hq, ← tensorLine_eq_eichler] at h
  exact h

/-- **`⊗𝒪(D)` acts trivially on the discriminant group of `N`.** Let `L` be an even unimodular
lattice for the Mukai form, `N ≤ L` saturated with the form nondegenerate on `W = span N`, and
`pt, (0, D, 0) ∈ N`. Then `(⊗𝒪(D)) x - x ∈ N` for every `x ∈ W ∩ N^∨`. -/
theorem tensorLine_sub_mem_of_mem_dualSubmodule [CharZero K] [FiniteDimensional K E]
    (hb : ∀ x y, b x y = b y x) {L N : Submodule ℤ (MukaiLattice K E)} [Module.Finite ℤ L]
    (hNL : N ≤ L) (hint : ∀ x ∈ L, ∀ y ∈ L, ∃ n : ℤ, mukaiForm b x y = n)
    (heven : ∀ x ∈ L, ∃ n : ℤ, mukaiForm b x x = 2 * n)
    (hunimod : ∀ f : L →ₗ[ℤ] ℤ, ∃ ℓ ∈ L, ∀ (y : MukaiLattice K E) (hy : y ∈ L),
      mukaiForm b ℓ y = f ⟨y, hy⟩)
    (hsat : ∀ x ∈ L, x ∈ Submodule.span K (N : Set (MukaiLattice K E)) → x ∈ N)
    (hnd : ((mukaiForm b).restrict (Submodule.span K (N : Set (MukaiLattice K E)))).Nondegenerate)
    {D : E} (hpt : corankUnit ∈ N) (hD : ((0, D, 0) : MukaiLattice K E) ∈ N)
    {x : MukaiLattice K E} (hxW : x ∈ Submodule.span K (N : Set (MukaiLattice K E)))
    (hxN : x ∈ (mukaiForm b).dualSubmodule N) :
    tensorLine b D (b D D / 2) x - x ∈ N :=
  IntegralLattice.sub_mem_of_mem_dualSubmodule (mukaiForm_comm b hb) hNL hunimod hsat hnd _
    (tensorLine_mapsTo hint heven (hNL hpt) (hNL hD))
    (fun _ hw => tensorLine_mem_span _ (Submodule.subset_span hpt) (Submodule.subset_span hD) hw)
    (fun _ hw => tensorLine_apply_eq_self_of_mem_orthogonal hb _ (Submodule.subset_span hpt)
      (Submodule.subset_span hD) hw)
    hxW hxN

end Mukai
