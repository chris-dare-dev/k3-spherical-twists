/-
Copyright (c) 2026 Chris Dare. All rights reserved.
Released under the MIT license.
-/
import K3Twists.LinearAlgebra.Matrix.ZMatrix.Integer

/-!
# An isotropic sphere sum that pairs nonnegatively with its support is affine

Let `G` be a symmetric integer matrix with nonnegative off-diagonal entries, as the Gram matrix of
stable spheres of one phase is (with `-2` on the diagonal, though the diagonal is not used). Let
`d ∈ ℤ^ι`, `d ≥ 0`, be isotropic, `dᵀ G d = 0`, and pair nonnegatively with every sphere in its
support `S = {i | dᵢ > 0}`: `(G d)ᵢ ≥ 0` for `i ∈ S`. Then:

* `Matrix.mulVec_eq_zero_of_isotropic_of_nonneg`: `(G d)ᵢ = 0` on `S`, since
  `0 = dᵀ G d = ∑_{i ∈ S} dᵢ (G d)ᵢ` is a sum of nonnegative terms;
* `Matrix.affineSupport_posSemidef`: so `A = -G` restricted to `S` is a symmetric Z-matrix with
  the positive null vector `d|_S`: it is positive semidefinite and not positive definite, the
  affine case (`Matrix.IsZMatrix.posSemidef_and_not_posDef_of_int_null`);
* `Matrix.affineSupport_isotropic_eq_smul`, `Matrix.affineSupport_isotropic_int_eq_zsmul`: if
  the support is connected (`-G` on `S` indecomposable), the isotropic vectors on `S` are the
  rational multiples of `d|_S`, and the integer multiples when `d` is primitive: the radical of
  the form on `S` is `ℤd`.

So an isotropic sum of sphere classes that pairs nonnegatively with each sphere it contains, with
connected support, spans an affine subdiagram. This is the lattice half of the statement that
"no affine subdiagram" can replace anisotropy in the condition for keeping the carrier at a wall.
The categorical half, that the isotropic sum at a wall can be moved by reflections to one that
pairs nonnegatively with its support, needs twist functors with their triangles, which the
library does not have.

## Tags

affine diagram, Z-matrix, isotropic vector, Gram matrix, spherical object
-/

open Finset

namespace Matrix

variable {ι : Type*} [Fintype ι] {G : Matrix ι ι ℤ} {d : ι → ℤ}

/-- **An isotropic nonnegative vector pairing nonnegatively with its support is null there.** -/
theorem mulVec_eq_zero_of_isotropic_of_nonneg (hd : ∀ i, 0 ≤ d i)
    (hnull : d ⬝ᵥ G *ᵥ d = 0) (hGd : ∀ i, 0 < d i → 0 ≤ (G *ᵥ d) i) {i : ι} (hi : 0 < d i) :
    (G *ᵥ d) i = 0 := by
  have hterm : ∀ j ∈ (univ : Finset ι), 0 ≤ d j * (G *ᵥ d) j := fun j _ => by
    rcases (hd j).lt_or_eq with h | h
    · exact mul_nonneg h.le (hGd j h)
    · rw [← h, zero_mul]
  have h0 := (Finset.sum_eq_zero_iff_of_nonneg hterm).1 hnull i (mem_univ _)
  exact (mul_eq_zero.1 h0).resolve_left hi.ne'

/-- The restriction of `-G` to the support of `d`. -/
abbrev supportMatrix (G : Matrix ι ι ℤ) (d : ι → ℤ) : Matrix {i // 0 < d i} {i // 0 < d i} ℤ :=
  (-G).submatrix Subtype.val Subtype.val

variable (hG : G.IsSymm) (hoff : ∀ i j, i ≠ j → 0 ≤ G i j) (hd : ∀ i, 0 ≤ d i)
  (hnull : d ⬝ᵥ G *ᵥ d = 0) (hGd : ∀ i, 0 < d i → 0 ≤ (G *ᵥ d) i)
include hG hoff hd hnull hGd

omit hG hoff in
/-- `d|_S` is a positive null vector of `-G` on the support `S` of `d`. -/
theorem supportMatrix_mulVec_eq_zero :
    supportMatrix G d *ᵥ (fun i => d i) = 0 := by
  funext i
  have hi : ∑ j, G i j * d j = 0 := mulVec_eq_zero_of_isotropic_of_nonneg hd hnull hGd i.2
  have hsum : ∑ j : {j // 0 < d j}, G i j * d j = ∑ j, G i j * d j :=
    (Finset.sum_subtype (univ.filter fun j => 0 < d j) (by simp) (fun j => G i j * d j)).symm.trans
      (Finset.sum_filter_of_ne fun j _ hj => (hd j).lt_of_ne fun h => hj (by rw [← h, mul_zero]))
  show ∑ j : {j // 0 < d j}, -G i j * d j = 0
  simp only [neg_mul, Finset.sum_neg_distrib, neg_eq_zero]
  rw [hsum]
  exact hi

omit [Fintype ι] hnull hGd hd in
/-- `-G` on the support is a symmetric Z-matrix. -/
theorem supportMatrix_isZMatrix_isSymm :
    (supportMatrix G d).IsZMatrix ∧ (supportMatrix G d).IsSymm := by
  refine ⟨fun i j hij => ?_, ?_⟩
  · show -G i j ≤ 0
    exact neg_nonpos.2 (hoff _ _ fun h => hij (Subtype.ext h))
  · exact (hG.neg).submatrix _

/-- **Affine type on the support**: `-G` restricted to the support of `d` is positive semidefinite
and not positive definite, if `d ≠ 0`. -/
theorem affineSupport_posSemidef (hd0 : d ≠ 0) :
    (supportMatrix G d).PosSemidef ∧ ¬(supportMatrix G d).PosDef := by
  obtain ⟨k, hk⟩ := Function.ne_iff.1 hd0
  have : Nonempty {i // 0 < d i} := ⟨⟨k, (hd k).lt_of_ne (Ne.symm hk)⟩⟩
  obtain ⟨hZ, hS⟩ := supportMatrix_isZMatrix_isSymm (d := d) hG hoff
  exact hZ.posSemidef_and_not_posDef_of_int_null hS (fun i => i.2)
    (supportMatrix_mulVec_eq_zero hd hnull hGd)

/-- **The radical on a connected support is `ℚd`**: every rational isotropic vector of `-G` on the
support of `d` is a multiple of `d`. -/
theorem affineSupport_isotropic_eq_smul (hconn : (supportMatrix G d).IsIndecomposable)
    {x : {i // 0 < d i} → ℚ} (hx : x ⬝ᵥ ((supportMatrix G d).map ((↑) : ℤ → ℚ)) *ᵥ x = 0) :
    ∃ c : ℚ, x = c • fun i : {i // 0 < d i} => (d i : ℚ) := by
  obtain ⟨hZ, hS⟩ := supportMatrix_isZMatrix_isSymm (d := d) hG hoff
  refine hZ.map_intCast.isotropic_eq_smul (hS.map _) hconn.map_intCast
    (δ := fun i : {i // 0 < d i} => (d i : ℚ)) (fun i => by exact_mod_cast i.2)
    (funext fun i => ?_) hx
  rw [← intCast_mulVec_apply, supportMatrix_mulVec_eq_zero hd hnull hGd]
  simp

/-- **The radical on a connected support is `ℤd`** for a primitive `d`. -/
theorem affineSupport_isotropic_int_eq_zsmul (hconn : (supportMatrix G d).IsIndecomposable)
    (hprim : ∀ n : ℤ, (∀ i, 0 < d i → n ∣ d i) → IsUnit n) {x : {i // 0 < d i} → ℤ}
    (hx : x ⬝ᵥ supportMatrix G d *ᵥ x = 0) : ∃ c : ℤ, x = c • fun i : {i // 0 < d i} => d i := by
  obtain ⟨hZ, hS⟩ := supportMatrix_isZMatrix_isSymm (d := d) hG hoff
  exact hZ.isotropic_int_eq_zsmul hS hconn (fun i => i.2)
    (supportMatrix_mulVec_eq_zero hd hnull hGd) (fun n hn => hprim n fun i hi => hn ⟨i, hi⟩) hx

end Matrix
