/-
Copyright (c) 2026 Chris Dare. All rights reserved.
Released under the MIT license.
-/
import K3Twists.LinearAlgebra.Lattice.Mukai.Eichler
import K3Twists.LinearAlgebra.Lattice.Mukai.ProjectiveModel
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.LinearAlgebra.Matrix.Trace

/-!
# The word `Θ = (- ⊗ 𝒪(H)) ∘ T_𝒪` on the Mukai lattice in each degree

Let `X` be a K3 surface with `Pic X = ℤH`, `H² = 2d`. On Mukai vectors `T_𝒪` acts by the reflection
`s_𝒪` in `v(𝒪_X) = (1, 0, 1)` and `- ⊗ 𝒪(mH)` by `(r, c, s) ↦ (r, c + mr, s + 2dmc + dm²r)`
(`tensorLineBundle`, the rank-one case of `Mukai.tensorLine`). The composite
`Θ = (- ⊗ 𝒪(H)) ∘ T_𝒪` acts by `(r, c, s) ↦ (-s, c - s, -r + 2dc - ds)` (`theta_apply`), with
matrix `thetaMatrix d`, and passes through every kind as the degree grows:

* `d = 1`: `Θ³ = -1` (`theta_one_pow_three`);
* `d = 2`: `Θ⁴ = 1` and `Θ² ≠ 1` (`theta_two_pow_four`, `orderOf_theta_two`);
* `d = 3`: `Θ³ = s_A` with `v(A) = (2, 1, 2)`, `Θ(A) = -v(A)`, and `Θ` has order `6`
  (`theta_three_pow_three`, `theta_three_apply_A`, `orderOf_theta_three`). On the lattice, the
  twists at the full exceptional collection of the quadric through `X` compose to
  `e^{-3H}` in both orders (`reflect_collection_eq_tensor`, `reflect_collection_eq_tensor'`):
  `s_{𝒪(-2H)} s_{𝒪(-H)} s_𝒪 s_A = s_𝒪 s_A s_{𝒪(H)} s_{𝒪(2H)} = ⊗𝒪(-3H)`. These are the lattice
  shadows of `Θ³ ≅ T_A^{-1}[2]` (the relation that Nordskova–Van den Bergh, arXiv:2412.06023,
  §7.2, state up to an even shift);
* `d = 4`: `-Θ` is unipotent with one Jordan block, `(-Θ - 1)³ = 0 ≠ (-Θ - 1)²`, and fixes the
  isotropic class `(2, 1, 2)`, a cusp (`theta_four_unipotent`, `neg_theta_four_apply`);
* every `d`: `-Θ` has trace `d - 1` (`trace_neg_thetaMatrix`), and on the projective model `Θ` is
  the Möbius map `z ↦ 1 - 1/(dz)` of `[[d, -1], [d, 0]]`, of squared normalized trace
  `d² / d = d` (`toModel_theta_kernelVector`). So `-Θ` is elliptic for `d ≤ 3`, parabolic for
  `d = 4` and hyperbolic for `d ≥ 5`.

For `d = 1` the three reflections in `𝒪, 𝒪(H), 𝒪(2H)` compose to `s₀s₁s₂ = -(⊗𝒪(-3H))`
(`reflect_zero_one_two`), so `-s₀s₁s₂` is unipotent with one Jordan block and acts on the model by
`z ↦ z - 3`. The totals `1, 6, 105, 1920, 35133, 642882` of the staircase of a three-letter word
satisfy `t_{j+3} = 19t_{j+2} - 13t_{j+1} + 3t_j` (`staircase_recursion`).
-/

namespace AlgebraicGeometry.K3.PicardRankOne

open MukaiVector

variable {R : Type*} [CommRing R]

/-! ### Tensoring with a line bundle in Picard rank one -/

/-- `- ⊗ 𝒪(mH)` on Mukai vectors of a K3 surface with `Pic = ℤH`, `H² = 2d`: the Eichler
transvection `Mukai.tensorLine` of the rank-one lattice `(R, 2dxy)` at `D = m`, `D²/2 = dm²`. -/
def tensorLineBundle (d m : R) : MukaiVector R →ₗ[R] MukaiVector R :=
  toMukaiLatticeEquiv.symm.toLinearMap ∘ₗ Mukai.tensorLine (Mukai.rankOneForm d) m (d * m ^ 2) ∘ₗ
    toMukaiLatticeEquiv.toLinearMap

@[simp] lemma tensorLineBundle_apply (d m : R) (v : MukaiVector R) :
    tensorLineBundle d m v = ⟨v.r, v.c + m * v.r, v.s + 2 * d * m * v.c + d * m ^ 2 * v.r⟩ := by
  have h : tensorLineBundle d m v =
      ⟨v.r, v.c + v.r • m, v.s + 2 * d * (v.c * m) + v.r * (d * m ^ 2)⟩ := rfl
  rw [h]; ext <;> simp <;> ring

/-- `v(𝒪(mH)) = ⊗𝒪(mH) v(𝒪_X)`. -/
lemma tensorLineBundle_lineBundle_zero (d m : R) :
    tensorLineBundle d m (lineBundle d 0) = lineBundle d m := by
  ext <;> simp [lineBundle]; ring

/-- The reflection in a root `δ` in coordinates. -/
lemma reflectHom_mukaiForm_apply (d : R) (δ v : MukaiVector R) :
    BilinearForm.reflectHom (mukaiForm d) δ v = v + pairing d δ v • δ := by
  rw [BilinearForm.reflectHom_apply, bilinearFormReflect_apply]

/-! ### The word `Θ` -/

/-- `Θ = (- ⊗ 𝒪(H)) ∘ T_𝒪` on Mukai vectors. -/
def theta (d : R) : Module.End R (MukaiVector R) :=
  tensorLineBundle d 1 * BilinearForm.reflectHom (mukaiForm d) (lineBundle d 0)

/-- `Θ(r, c, s) = (-s, c - s, -r + 2dc - ds)`. -/
@[simp] lemma theta_apply (d : R) (v : MukaiVector R) :
    theta d v = ⟨-v.s, v.c - v.s, -v.r + 2 * d * v.c - d * v.s⟩ := by
  simp only [theta, mul_apply_eq_comp, reflectHom_mukaiForm_apply, tensorLineBundle_apply]
  ext <;> simp [pairing, lineBundle] <;> ring

/-- The matrix of `Θ` in the coordinates `(r, c, s)`. -/
def thetaMatrix (d : R) : Matrix (Fin 3) (Fin 3) R := !![0, 0, -1; 0, 1, -1; -1, 2 * d, -d]

open Matrix in
/-- `thetaMatrix d` is the matrix of `Θ`. -/
lemma thetaMatrix_mulVec (d : R) (v : MukaiVector R) :
    thetaMatrix d *ᵥ ![v.r, v.c, v.s] = ![(theta d v).r, (theta d v).c, (theta d v).s] := by
  ext i; fin_cases i <;> simp [thetaMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_three] <;> ring

/-- `-Θ` has trace `d - 1`. -/
theorem trace_neg_thetaMatrix (d : R) : (-thetaMatrix d).trace = d - 1 := by
  simp [thetaMatrix, Matrix.trace, Fin.sum_univ_three]; ring

/-- On the projective model `Θ` is the Möbius map `z ↦ 1 - 1/(dz)` of `[[d, -1], [d, 0]]`: it
sends the point `(b, t) = (Re z, |z|²)` to `(1 - b/(dt), 1 - 2b/(dt) + 1/(d²t))`, which is
`(Re w, |w|²)` for `w = 1 - z̄/(dt)`. The normalized trace of `[[d, -1], [d, 0]]` has square
`d²/d = d`. -/
theorem toModel_theta_kernelVector {d : ℝ} (hd : d ≠ 0) (b t : ℝ) (ht : t ≠ 0) :
    toModel d (theta d (kernelVector d (b, t))) =
        (1 - b / (d * t), 1 - 2 * b / (d * t) + 1 / (d ^ 2 * t)) ∧
      (Matrix.trace !![d, -1; d, 0]) ^ 2 / (!![d, -1; d, 0] : Matrix (Fin 2) (Fin 2) ℝ).det =
        d := by
  refine ⟨?_, ?_⟩
  · simp only [theta_apply, kernelVector, toModel]
    ext <;> simp <;> field_simp <;> ring
  · simp [Matrix.trace, Matrix.det_fin_two]
    field_simp

/-! ### `d = 1`, `d = 2` -/

/-- `Θ³ = -1` in degree two. -/
theorem theta_one_pow_three : theta (1 : R) ^ 3 = -1 := by
  ext1 v; ext <;> simp [pow_succ, mul_apply_eq_comp] <;> ring

/-- `Θ⁴ = 1` in degree four. -/
theorem theta_two_pow_four : theta (2 : R) ^ 4 = 1 := by
  ext1 v; ext <;> simp [pow_succ, mul_apply_eq_comp] <;> ring

/-- `Θ` has order `4` on the integral lattice in degree four. -/
theorem orderOf_theta_two : orderOf (theta (2 : ℤ)) = 4 := by
  rw [orderOf_eq_iff (by norm_num)]
  refine ⟨theta_two_pow_four, fun m hm hm0 h => ?_⟩
  have := congrArg (fun f => f (⟨1, 0, 0⟩ : MukaiVector ℤ)) h
  interval_cases m <;> simp [pow_succ, mul_apply_eq_comp, MukaiVector.ext_iff] at this

/-! ### `d = 3`: a cube root of a twist -/

/-- The class `v(A) = (2, 1, 2)` of the restricted spinor bundle in degree six. -/
def classA : MukaiVector R := ⟨2, 1, 2⟩

lemma isRoot_classA : IsRoot (3 : R) classA := by
  simp [IsRoot, pairing, classA]; norm_num

/-- `Θ(A) = A[1]` on the lattice: `Θ v(A) = -v(A)`. -/
theorem theta_three_apply_A : theta (3 : R) classA = -classA := by
  ext <;> simp [classA] <;> norm_num

/-- **`Θ³ = s_A` in degree six.** -/
theorem theta_three_pow_three :
    theta (3 : R) ^ 3 = BilinearForm.reflectHom (mukaiForm 3) classA := by
  ext1 v; ext <;> simp [pow_succ, mul_apply_eq_comp, bilinearFormReflect_apply, pairing,
    classA] <;> ring

/-- `Θ` has order `6` on the integral lattice in degree six. -/
theorem orderOf_theta_three : orderOf (theta (3 : ℤ)) = 6 := by
  rw [orderOf_eq_iff (by norm_num)]
  refine ⟨?_, fun m hm hm0 h => ?_⟩
  · ext1 v; ext <;> simp [pow_succ, mul_apply_eq_comp] <;> ring
  · have := congrArg (fun f => f (⟨1, 0, 0⟩ : MukaiVector ℤ)) h
    interval_cases m <;> simp [pow_succ, mul_apply_eq_comp, MukaiVector.ext_iff] at this

local notation "s[" δ "]" => BilinearForm.reflectHom (mukaiForm (3 : R)) δ

/-- **The collection `(𝒪(-2H), 𝒪(-H), 𝒪, A)` in degree six:**
`s_{𝒪(-2H)} s_{𝒪(-H)} s_𝒪 s_A = ⊗𝒪(-3H)` on Mukai vectors. -/
theorem reflect_collection_eq_tensor :
    s[lineBundle 3 (-2)] * s[lineBundle 3 (-1)] * s[lineBundle 3 0] * s[classA] =
      tensorLineBundle (3 : R) (-3) := by
  ext1 v; ext <;> simp [mul_apply_eq_comp, bilinearFormReflect_apply, pairing, classA,
    lineBundle] <;> ring

/-- **The collection `(𝒪, A, 𝒪(H), 𝒪(2H))` in degree six:**
`s_𝒪 s_A s_{𝒪(H)} s_{𝒪(2H)} = ⊗𝒪(-3H)` on Mukai vectors. -/
theorem reflect_collection_eq_tensor' :
    s[lineBundle 3 0] * s[classA] * s[lineBundle 3 1] * s[lineBundle 3 2] =
      tensorLineBundle (3 : R) (-3) := by
  ext1 v; ext <;> simp [mul_apply_eq_comp, bilinearFormReflect_apply, pairing, classA,
    lineBundle] <;> ring

/-! ### `d = 4`: a cusp -/

/-- **`-Θ` is unipotent with one Jordan block in degree eight:** `(-Θ - 1)³ = 0 ≠ (-Θ - 1)²` on
the integral lattice. -/
theorem theta_four_unipotent :
    (-theta (4 : ℤ) - 1) ^ 3 = 0 ∧ (-theta (4 : ℤ) - 1) ^ 2 ≠ 0 := by
  refine ⟨?_, ?_⟩
  · ext1 v; ext <;> simp [pow_succ, mul_apply_eq_comp] <;> ring
  · intro h
    have := congrArg (fun f => (f (⟨1, 0, 0⟩ : MukaiVector ℤ)).s) h
    simp [pow_succ, mul_apply_eq_comp] at this

/-- `-Θ` fixes the isotropic class `(2, 1, 2)` in degree eight, a cusp. -/
theorem neg_theta_four_apply :
    -theta (4 : R) ⟨2, 1, 2⟩ = ⟨2, 1, 2⟩ ∧ IsIsotropic (4 : R) ⟨2, 1, 2⟩ := by
  refine ⟨?_, ?_⟩
  · ext <;> simp <;> norm_num
  · simp [IsIsotropic, pairing]; norm_num

/-! ### `d = 1`: three reflections -/

local notation "s₁[" δ "]" => BilinearForm.reflectHom (mukaiForm (1 : R)) δ

/-- In degree two `s₀s₁s₂ = -(⊗𝒪(-3H))` for the reflections `sᵢ` in `v(𝒪(iH))`: so `-s₀s₁s₂` is
unipotent with one Jordan block, the translation `z ↦ z - 3` of the model. -/
theorem reflect_zero_one_two :
    s₁[lineBundle 1 0] * s₁[lineBundle 1 1] * s₁[lineBundle 1 2] =
      -tensorLineBundle (1 : R) (-3) := by
  ext1 v; ext <;> simp [mul_apply_eq_comp, bilinearFormReflect_apply, pairing, lineBundle] <;>
    ring

/-- `⊗𝒪(-3H) - 1` is nilpotent of order exactly three on the integral lattice in degree two. -/
theorem tensorLineBundle_unipotent :
    (tensorLineBundle (1 : ℤ) (-3) - 1) ^ 3 = 0 ∧ (tensorLineBundle (1 : ℤ) (-3) - 1) ^ 2 ≠ 0 := by
  refine ⟨?_, ?_⟩
  · ext1 v; ext <;> simp [pow_succ, mul_apply_eq_comp]
  · intro h
    have := congrArg (fun f => (f (⟨1, 0, 0⟩ : MukaiVector ℤ)).s) h
    simp [pow_succ, mul_apply_eq_comp] at this

/-! ### The staircase totals -/

/-- The totals `1, 6, 105, 1920, 35133, 642882` of the staircase of a three-letter word satisfy
`t_{j+3} = 19t_{j+2} - 13t_{j+1} + 3t_j`, the cubic of the point object on the double plane. -/
theorem staircase_recursion :
    let t : Fin 6 → ℤ := ![1, 6, 105, 1920, 35133, 642882]
    ∀ j : Fin 3, t ⟨j + 3, by omega⟩ = 19 * t ⟨j + 2, by omega⟩ - 13 * t ⟨j + 1, by omega⟩ +
      3 * t ⟨j, by omega⟩ := by
  decide

end AlgebraicGeometry.K3.PicardRankOne
