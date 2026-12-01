/-
Copyright (c) 2026 Chris Dare. All rights reserved.
Released under the MIT license.
-/
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.Tactic.Module

/-!
# Elliptic, parabolic and hyperbolic isometries in signature `(2, 1)`

Let `M` be an isometry of determinant one of a nondegenerate symmetric form `G` on a space of
dimension three: `Mᵀ G M = G`, `det M = 1`. Then `M⁻¹ = G⁻¹ Mᵀ G` is similar to `Mᵀ`, so the sum
of the principal `2 × 2` minors of `M`, the trace of its adjugate `M⁻¹`, is the trace `t` of `M`,
and

  `charpoly M = (X - 1)(X² - (t - 1)X + 1)` (`charpoly_eq_of_isometry`).

For the Mukai form `⟨(r, c, s), (r', c', s')⟩ = 2dcc' - rs' - r's` of a K3 surface of Picard rank
one, of signature `(2, 1)` for `d > 0` (`mukaiGram`), and an isometry that preserves the component
`r > 0` of the timelike cone (`PreservesPositiveCone`), the trace decides the kind:

* `t ≥ -1` (`neg_one_le_trace`): an eigenvalue `λ < 0`, `λ ≠ -1`, would have an isotropic
  eigenvector, which the cone condition sends to the closure of the same component;
* the characteristic polynomial has a complex root of modulus `> 1` exactly when `t > 3`
  (`exists_one_lt_norm_root_iff`): the hyperbolic case; otherwise every root has modulus one;
* `t = 3` and `M ≠ 1` exactly when `(M - 1)³ = 0 ≠ (M - 1)²` (`trace_eq_three_iff`): the parabolic
  case is one Jordan block of size three (Fan–Lai, arXiv:2302.12663, Lemma 6.1). The key step is
  that an isometry with `(M - 1)² = 0` is the identity (`eq_one_of_sub_one_sq_eq_zero`): `M - 1`
  is then skew for the form, and in dimension three a skew map with isotropic image is zero;
* `t < 3` with `t` an integer, for instance for `M` integral: `M¹² = 1` (`pow_twelve_eq_one`): the
  elliptic case has finite order.

In the parabolic case `Mⁿ = 1 + n(M - 1) + (n choose 2)(M - 1)²` (`pow_eq_of_sub_one_pow_three`), so
orbits grow at most quadratically; in the elliptic case they are bounded.
-/

namespace Matrix

open Polynomial

section CommRing

variable {R : Type*} [CommRing R]

/-- The sum of the principal `2 × 2` minors of a `3 × 3` matrix: the middle coefficient of its
characteristic polynomial. -/
def minorSum (M : Matrix (Fin 3) (Fin 3) R) : R :=
  M 0 0 * M 1 1 - M 0 1 * M 1 0 + (M 0 0 * M 2 2 - M 0 2 * M 2 0) +
    (M 1 1 * M 2 2 - M 1 2 * M 2 1)

/-- The characteristic polynomial of a `3 × 3` matrix: `X³ - tX² + mX - det`, with `m` the sum of
the principal `2 × 2` minors. -/
theorem charpoly_fin_three (M : Matrix (Fin 3) (Fin 3) R) :
    M.charpoly = X ^ 3 - C M.trace * X ^ 2 + C (minorSum M) * X - C M.det := by
  rw [charpoly, det_fin_three, det_fin_three]
  simp only [charmatrix_apply, diagonal_apply, trace, Fin.sum_univ_three, diag, minorSum]
  simp only [Fin.isValue, Fin.reduceEq, ite_true, ite_false, map_add, map_sub, map_mul]
  ring

/-- The trace of the adjugate of a `3 × 3` matrix is the sum of its principal `2 × 2` minors. -/
theorem trace_adjugate_fin_three (M : Matrix (Fin 3) (Fin 3) R) :
    (adjugate M).trace = minorSum M := by
  rw [adjugate_fin_three]
  simp [trace, Fin.sum_univ_three, minorSum]
  ring

/-- For an isometry `Mᵀ G M = G` of determinant one of a form with invertible Gram matrix, the sum
of the principal `2 × 2` minors is the trace. -/
theorem minorSum_eq_trace_of_isometry {G M : Matrix (Fin 3) (Fin 3) R} (hG : IsUnit G.det)
    (hM : Mᵀ * G * M = G) (hdet : M.det = 1) : minorSum M = M.trace := by
  have hinv : M⁻¹ = G⁻¹ * Mᵀ * G := by
    refine inv_eq_left_inv ?_
    rw [mul_assoc, mul_assoc, ← mul_assoc Mᵀ, hM, nonsing_inv_mul G hG]
  have hadj : adjugate M = M⁻¹ := by
    rw [inv_def, hdet, Ring.inverse_one, one_smul]
  rw [← trace_adjugate_fin_three, hadj, hinv, trace_mul_comm, ← mul_assoc,
    mul_nonsing_inv G hG, one_mul, trace_transpose]

/-- **The characteristic polynomial of an isometry of determinant one in dimension three:**
`charpoly M = (X - 1)(X² - (t - 1)X + 1)`, `t = tr M`. -/
theorem charpoly_eq_of_isometry {G M : Matrix (Fin 3) (Fin 3) R} (hG : IsUnit G.det)
    (hM : Mᵀ * G * M = G) (hdet : M.det = 1) :
    M.charpoly = (X - 1) * (X ^ 2 - C (M.trace - 1) * X + 1) := by
  rw [charpoly_fin_three, minorSum_eq_trace_of_isometry hG hM hdet, hdet, map_sub, map_one]
  ring

/-- Cayley–Hamilton for such an isometry: `(M - 1)(M² - (t - 1)M + 1) = 0`. -/
theorem sub_one_mul_eq_zero_of_isometry {G M : Matrix (Fin 3) (Fin 3) R} (hG : IsUnit G.det)
    (hM : Mᵀ * G * M = G) (hdet : M.det = 1) :
    (M - 1) * (M ^ 2 - (M.trace - 1) • M + 1) = 0 := by
  have h := aeval_self_charpoly M
  rw [charpoly_eq_of_isometry hG hM hdet] at h
  simpa [Algebra.algebraMap_eq_smul_one, smul_mul_assoc, sub_mul, sub_smul] using h

/-- A polynomial divisible by the characteristic polynomial kills the matrix. -/
theorem aeval_eq_zero_of_charpoly_dvd {n : Type*} [Fintype n] [DecidableEq n]
    {M : Matrix n n R} {p : R[X]} (h : M.charpoly ∣ p) : aeval M p = 0 := by
  obtain ⟨q, rfl⟩ := h
  rw [map_mul, aeval_self_charpoly, zero_mul]

/-- **Unipotent powers.** If `(M - 1)³ = 0`, then `Mⁿ = 1 + n(M - 1) + (n choose 2)(M - 1)²`. -/
theorem pow_eq_of_sub_one_pow_three {n : Type*} [Fintype n] [DecidableEq n]
    {M : Matrix n n R} (hN : (M - 1) ^ 3 = 0) (k : ℕ) :
    M ^ k = 1 + (k : R) • (M - 1) + (k.choose 2 : R) • (M - 1) ^ 2 := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hM : M = (M - 1) + 1 := by abel
    set N := M - 1 with hNdef
    rw [pow_succ, ih]
    rw [hM]
    have h3 : N ^ 2 * N = 0 := by rw [← pow_succ]; exact hN
    simp only [mul_add, add_mul, one_mul, mul_one, smul_mul_assoc, ← sq, h3, smul_zero, add_zero]
    rw [Nat.choose_succ_succ, Nat.choose_one_right]
    push_cast
    module

end CommRing

/-! ### The Mukai form of signature `(2, 1)` -/

section Real

/-- The Gram matrix of the Mukai form `⟨(r, c, s), (r', c', s')⟩ = 2dcc' - rs' - r's` in the
coordinates `(r, c, s)`. -/
def mukaiGram {R : Type*} [CommRing R] (d : R) : Matrix (Fin 3) (Fin 3) R :=
  !![0, 0, -1; 0, 2 * d, 0; -1, 0, 0]

lemma det_mukaiGram {R : Type*} [CommRing R] (d : R) : (mukaiGram d).det = -(2 * d) := by
  simp [mukaiGram, det_fin_three]

lemma dotProduct_mukaiGram {R : Type*} [CommRing R] (d : R) (v w : Fin 3 → R) :
    v ⬝ᵥ (mukaiGram d *ᵥ w) = 2 * d * v 1 * w 1 - v 0 * w 2 - w 0 * v 2 := by
  simp [mukaiGram, dotProduct, mulVec, Fin.sum_univ_three]
  ring

/-- An isometry preserves the pairing of vectors. -/
lemma dotProduct_mulVec_isometry {R : Type*} [CommRing R] {G M : Matrix (Fin 3) (Fin 3) R}
    (hM : Mᵀ * G * M = G) (v w : Fin 3 → R) :
    (M *ᵥ v) ⬝ᵥ (G *ᵥ (M *ᵥ w)) = v ⬝ᵥ (G *ᵥ w) := by
  rw [mulVec_mulVec, dotProduct_mulVec, ← vecMul_transpose, vecMul_vecMul, ← mul_assoc, hM,
    ← dotProduct_mulVec]

variable {d : ℝ} {M : Matrix (Fin 3) (Fin 3) ℝ}

/-- `M` maps the component `r > 0` of the timelike cone `⟨v, v⟩ < 0` of the Mukai form into
itself. -/
def PreservesPositiveCone (d : ℝ) (M : Matrix (Fin 3) (Fin 3) ℝ) : Prop :=
  ∀ v : Fin 3 → ℝ, v ⬝ᵥ (mukaiGram d *ᵥ v) < 0 → 0 < v 0 → 0 < (M *ᵥ v) 0

lemma isUnit_det_mukaiGram (hd : 0 < d) : IsUnit (mukaiGram d).det := by
  rw [det_mukaiGram, isUnit_iff_ne_zero]; linarith

/-- If `a + εb > 0` for every `ε > 0`, then `a ≥ 0`. -/
lemma nonneg_of_forall_pos_add_mul {a b : ℝ} (h : ∀ ε : ℝ, 0 < ε → 0 < a + ε * b) : 0 ≤ a := by
  by_contra ha
  push Not at ha
  have hε : 0 < -a / (|b| + 1) := div_pos (by linarith) (by positivity)
  have h1 := h _ hε
  have h2 : -a / (|b| + 1) * b ≤ -a / (|b| + 1) * |b| := mul_le_mul_of_nonneg_left (le_abs_self b)
    hε.le
  have h3 : -a / (|b| + 1) * |b| < -a := by
    rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
    nlinarith [abs_nonneg b]
  linarith

/-- The cone condition extends to the isotropic vectors on the boundary of the component: for an
isotropic `u` with `u₀, u₂ ≥ 0`, `(Mu)₀ ≥ 0` and `(Mu)₂ ≥ 0`. -/
lemma nonneg_of_isotropic (hd : 0 < d) (hM : Mᵀ * mukaiGram d * M = mukaiGram d)
    (hcone : PreservesPositiveCone d M) {u : Fin 3 → ℝ}
    (hu : u ⬝ᵥ (mukaiGram d *ᵥ u) = 0) (hr : 0 ≤ u 0) (hs : 0 ≤ u 2) :
    0 ≤ (M *ᵥ u) 0 ∧ 0 ≤ (M *ᵥ u) 2 := by
  set e : Fin 3 → ℝ := ![1, 0, 1]
  have key : ∀ ε : ℝ, 0 < ε → 0 < (M *ᵥ u) 0 + ε * (M *ᵥ e) 0 ∧
      0 < (M *ᵥ u) 2 + ε * (M *ᵥ e) 2 := by
    intro ε hε
    set w := u + ε • e
    rw [dotProduct_mukaiGram] at hu
    have hw : w ⬝ᵥ (mukaiGram d *ᵥ w) < 0 := by
      rw [dotProduct_mukaiGram]
      simp only [w, e, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
      nlinarith
    have hw0 : 0 < w 0 := by
      simp only [w, e, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero]
      linarith
    have hMw : M *ᵥ w = M *ᵥ u + ε • (M *ᵥ e) := by rw [mulVec_add, mulVec_smul]
    have h0 := hcone w hw hw0
    have hQ := dotProduct_mulVec_isometry hM w w
    rw [← hQ, dotProduct_mukaiGram] at hw
    have h2 : 0 < (M *ᵥ w) 2 := by nlinarith [sq_nonneg ((M *ᵥ w) 1)]
    rw [hMw] at h0 h2
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at h0 h2
    exact ⟨h0, h2⟩
  exact ⟨nonneg_of_forall_pos_add_mul fun ε hε => (key ε hε).1,
    nonneg_of_forall_pos_add_mul fun ε hε => (key ε hε).2⟩

/-- An eigenvector of `M` for an eigenvalue `λ` with `λ² ≠ 1` is isotropic. -/
lemma isotropic_of_eigen {G : Matrix (Fin 3) (Fin 3) ℝ} (hM : Mᵀ * G * M = G) {v : Fin 3 → ℝ}
    {l : ℝ} (hv : M *ᵥ v = l • v) (hl : l ^ 2 ≠ 1) : v ⬝ᵥ (G *ᵥ v) = 0 := by
  have h := dotProduct_mulVec_isometry hM v v
  rw [hv, mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul] at h
  have : (l ^ 2 - 1) * (v ⬝ᵥ (G *ᵥ v)) = 0 := by linear_combination h
  rcases mul_eq_zero.mp this with h' | h'
  · exact absurd (by linarith) hl
  · exact h'

/-- A real root of the characteristic polynomial gives an eigenvector. -/
lemma exists_eigen_of_root {l : ℝ} (h : M.charpoly.eval l = 0) :
    ∃ v ≠ 0, M *ᵥ v = l • v := by
  rw [eval_charpoly] at h
  obtain ⟨v, hv0, hv⟩ := exists_mulVec_eq_zero_iff.mpr h
  refine ⟨v, hv0, ?_⟩
  rw [sub_mulVec, sub_eq_zero] at hv
  rw [← hv]
  ext i
  simp [scalar_apply, mulVec_diagonal]

/-- **Isometries preserving the cone have trace at least `-1`.** -/
theorem neg_one_le_trace (hd : 0 < d) (hM : Mᵀ * mukaiGram d * M = mukaiGram d)
    (hdet : M.det = 1) (hcone : PreservesPositiveCone d M) : -1 ≤ M.trace := by
  by_contra ht
  push Not at ht
  set a := M.trace - 1 with ha
  have ha2 : a < -2 := by linarith
  have hdisc : 0 ≤ a ^ 2 - 4 := by nlinarith
  set l := (a - √(a ^ 2 - 4)) / 2 with hl
  have hsq := Real.sq_sqrt hdisc
  have hroot : l ^ 2 - a * l + 1 = 0 := by rw [hl]; linear_combination hsq / 4
  have hlneg : l < 0 := by have := Real.sqrt_nonneg (a ^ 2 - 4); rw [hl]; linarith
  have hl1 : l ^ 2 ≠ 1 := by
    intro h1
    have : l = -1 := by nlinarith
    rw [this] at hroot
    linarith
  have heval : M.charpoly.eval l = 0 := by
    rw [charpoly_eq_of_isometry (isUnit_det_mukaiGram hd) hM hdet]
    simp only [eval_mul, eval_sub, eval_X, eval_one, eval_add, eval_pow, eval_C]
    rw [← ha, hroot, mul_zero]
  obtain ⟨v, hv0, hv⟩ := exists_eigen_of_root heval
  have hiso := isotropic_of_eigen hM hv hl1
  have hiso' := hiso
  rw [dotProduct_mukaiGram] at hiso'
  -- `v₀ v₂ = d v₁² ≥ 0`, so `v₀`, `v₂` have one sign; normalize to `≥ 0`
  have hrs : 0 ≤ v 0 * v 2 := by nlinarith [sq_nonneg (v 1)]
  have hzero : ∀ u : Fin 3 → ℝ, M *ᵥ u = l • u → u ⬝ᵥ (mukaiGram d *ᵥ u) = 0 → 0 ≤ u 0 →
      0 ≤ u 2 → u = 0 := by
    intro u hu hiu h0 h2
    obtain ⟨hM0, hM2⟩ := nonneg_of_isotropic hd hM hcone hiu h0 h2
    rw [hu] at hM0 hM2
    simp only [Pi.smul_apply, smul_eq_mul] at hM0 hM2
    have hu0 : u 0 = 0 := by nlinarith
    have hu2 : u 2 = 0 := by nlinarith
    rw [dotProduct_mukaiGram, hu0, hu2] at hiu
    have hu1 : u 1 = 0 := by
      have : 2 * d * (u 1 * u 1) = 0 := by linarith
      rcases mul_eq_zero.mp this with h | h
      · linarith
      · exact mul_self_eq_zero.mp h
    ext i; fin_cases i <;> simp [hu0, hu1, hu2]
  rcases mul_nonneg_iff.mp hrs with ⟨h0, h2⟩ | ⟨h0, h2⟩
  · exact hv0 (hzero v hv hiso h0 h2)
  · refine hv0 (neg_eq_zero.mp (hzero (-v) ?_ ?_ ?_ ?_))
    · rw [mulVec_neg, hv, smul_neg]
    · rw [mulVec_neg, neg_dotProduct, dotProduct_neg, neg_neg]; exact hiso
    · simpa using h0
    · simpa using h2

/-- The roots of `z² - az + 1` for `|a| ≤ 2` lie on the unit circle. -/
lemma norm_eq_one_of_quadratic {a : ℝ} (ha : -2 ≤ a) (ha' : a ≤ 2) {z : ℂ}
    (hz : z ^ 2 - a * z + 1 = 0) : ‖z‖ = 1 := by
  have hre := congrArg Complex.re hz
  have him := congrArg Complex.im hz
  simp [sq] at hre him
  have hn : Complex.normSq z = 1 := by
    rw [Complex.normSq_apply]
    have hy : z.im * (2 * z.re - a) = 0 := by linarith
    rcases mul_eq_zero.mp hy with h | h
    · rw [h] at hre ⊢
      have hsq : (2 * z.re - a) ^ 2 = a ^ 2 - 4 := by linear_combination 4 * hre
      have h0 : (2 * z.re - a) ^ 2 = 0 := by nlinarith [sq_nonneg (2 * z.re - a)]
      have hx : 2 * z.re - a = 0 := pow_eq_zero_iff two_ne_zero |>.mp h0
      nlinarith
    · nlinarith
  have := Complex.normSq_eq_norm_sq z
  rw [hn] at this
  nlinarith [norm_nonneg z]

/-- **The hyperbolic case.** For an isometry of determinant one preserving the cone, the
characteristic polynomial has a complex root of modulus `> 1` exactly when `tr M > 3`. -/
theorem exists_one_lt_norm_root_iff (hd : 0 < d) (hM : Mᵀ * mukaiGram d * M = mukaiGram d)
    (hdet : M.det = 1) (hcone : PreservesPositiveCone d M) :
    (∃ z : ℂ, (M.charpoly.map (algebraMap ℝ ℂ)).IsRoot z ∧ 1 < ‖z‖) ↔ 3 < M.trace := by
  have hchar := charpoly_eq_of_isometry (isUnit_det_mukaiGram hd) hM hdet
  have ht := neg_one_le_trace hd hM hdet hcone
  constructor
  · rintro ⟨z, hz, hz1⟩
    by_contra h3
    push Not at h3
    rw [hchar, IsRoot] at hz
    simp only [Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_add, Polynomial.map_pow,
      map_X, Polynomial.map_one, map_C, eval_mul, eval_sub, eval_X, eval_one, eval_add, eval_pow,
      eval_C] at hz
    rcases mul_eq_zero.mp hz with h | h
    · rw [sub_eq_zero.mp h, norm_one] at hz1; exact lt_irrefl _ hz1
    · have := norm_eq_one_of_quadratic (a := M.trace - 1) (by linarith) (by linarith)
        (z := z) (by rw [← h]; simp)
      linarith
  · intro h3
    set a := M.trace - 1
    have hdisc : 0 ≤ a ^ 2 - 4 := by nlinarith
    set l := (a + √(a ^ 2 - 4)) / 2 with hl
    have hsq := Real.sq_sqrt hdisc
    have hroot : l ^ 2 - a * l + 1 = 0 := by rw [hl]; linear_combination hsq / 4
    have hl1 : 1 < l := by have := Real.sqrt_nonneg (a ^ 2 - 4); rw [hl]; linarith
    refine ⟨(l : ℂ), ?_, ?_⟩
    · rw [hchar, IsRoot]
      simp only [Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_add, Polynomial.map_pow,
        map_X, Polynomial.map_one, map_C, eval_mul, eval_sub, eval_X, eval_one, eval_add, eval_pow,
        eval_C]
      have : ((l : ℂ)) ^ 2 - (algebraMap ℝ ℂ a) * l + 1 = 0 := by
        rw [show (algebraMap ℝ ℂ) a = (a : ℂ) from rfl]; exact_mod_cast hroot
      rw [this, mul_zero]
    · rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)]
      exact hl1

/-- **An isometry with `(M - 1)² = 0` is the identity.** `N = M - 1` is then skew for the form,
`Nᵀ G + G N = 0`, and the Mukai Gram matrix leaves room for no nonzero skew `N` with `N² = 0`. -/
theorem eq_one_of_sub_one_sq_eq_zero {R : Type*} [Field R] [CharZero R] {d : R} (hd : d ≠ 0)
    {M : Matrix (Fin 3) (Fin 3) R} (hM : Mᵀ * mukaiGram d * M = mukaiGram d)
    (h2 : (M - 1) ^ 2 = 0) : M = 1 := by
  set N := M - 1 with hN
  have hMN : M = 1 + N := by rw [hN]; abel
  set G := mukaiGram d
  -- `Nᵀ G + G N + Nᵀ G N = 0`, and multiplying by `N` on the right gives `Nᵀ G N = 0`
  have hE : Nᵀ * G + G * N + Nᵀ * G * N = 0 := by
    rw [hMN, transpose_add, transpose_one] at hM
    have : (1 + Nᵀ) * G * (1 + N) = G + (Nᵀ * G + G * N + Nᵀ * G * N) := by noncomm_ring
    rw [this] at hM
    exact left_eq_add.mp hM.symm
  have hNN : N * N = 0 := by rw [← sq]; exact h2
  have hE2 : Nᵀ * G * N = 0 := by
    have := congrArg (· * N) hE
    simp only [add_mul, zero_mul, mul_assoc, hNN, mul_zero, add_zero] at this
    rw [mul_assoc]; exact this
  have hS : Nᵀ * G + G * N = 0 := by rw [hE2, add_zero] at hE; exact hE
  have entry : ∀ i j, (Nᵀ * G + G * N) i j = 0 := fun i j => by rw [hS]; rfl
  have sq_entry : ∀ i j, (N * N) i j = 0 := fun i j => by rw [hNN]; rfl
  have ev : ∀ i j, (Nᵀ * G + G * N) i j =
      (N 0 i * G 0 j + N 1 i * G 1 j + N 2 i * G 2 j) +
        (G i 0 * N 0 j + G i 1 * N 1 j + G i 2 * N 2 j) := fun i j => by
    simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_three]
  have qv : ∀ i j, (N * N) i j = N i 0 * N 0 j + N i 1 * N 1 j + N i 2 * N 2 j := fun i j => by
    simp only [Matrix.mul_apply, Fin.sum_univ_three]
  have g : ∀ i j, G i j = !![0, 0, -1; 0, 2 * d, 0; -1, 0, 0] i j := fun _ _ => rfl
  have e11 := entry 1 1; have e01 := entry 0 1; have e02 := entry 0 2; have e12 := entry 1 2
  have e00 := entry 0 0; have e22 := entry 2 2
  rw [ev] at e00 e11 e22 e01 e02 e12
  simp only [g, of_apply, cons_val', cons_val_zero, cons_val_one, cons_val_two, empty_val',
    cons_val_fin_one, head_cons, head_fin_const, tail_cons] at e00 e11 e22 e01 e02 e12
  have q02 := sq_entry 0 2; have q20 := sq_entry 2 0; have q00 := sq_entry 0 0
  rw [qv] at q02 q20 q00
  -- `N = [[a, 2d e, 0], [g, 0, e], [0, 2d g, -a]]`
  have h20 : N 2 0 = 0 := by linear_combination -e00 / 2
  have h02 : N 0 2 = 0 := by linear_combination -e22 / 2
  have h21 : N 2 1 = 2 * d * N 1 0 := by linear_combination -e01
  have h22 : N 2 2 = -N 0 0 := by linear_combination -e02
  have h01 : N 0 1 = 2 * d * N 1 2 := by linear_combination -e12
  have h11 : N 1 1 = 0 := by
    rcases mul_eq_zero.mp (show d * N 1 1 = 0 by linear_combination e11 / 4) with h | h
    · exact absurd h hd
    · exact h
  rw [h02, h01, h22] at q02
  rw [h20, h21, h22] at q20
  have he : N 1 2 = 0 := by
    rcases mul_eq_zero.mp (show d * (N 1 2 * N 1 2) = 0 by linear_combination q02 / 2) with h | h
    · exact absurd h hd
    · exact mul_self_eq_zero.mp h
  have hg : N 1 0 = 0 := by
    rcases mul_eq_zero.mp (show d * (N 1 0 * N 1 0) = 0 by linear_combination q20 / 2) with h | h
    · exact absurd h hd
    · exact mul_self_eq_zero.mp h
  rw [h01, h02, h20, he, hg] at q00
  have ha : N 0 0 = 0 := mul_self_eq_zero.mp (by linear_combination q00)
  have hN0 : N = 0 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [ha, h01, h02, he, hg, h11, h20, h21, h22]
  rw [hMN, hN0, add_zero]

/-- **The parabolic case is one Jordan block.** For an isometry of determinant one preserving the
cone, `tr M = 3` and `M ≠ 1` exactly when `(M - 1)³ = 0 ≠ (M - 1)²`. -/
theorem trace_eq_three_iff (hd : 0 < d) (hM : Mᵀ * mukaiGram d * M = mukaiGram d)
    (hdet : M.det = 1) : (M.trace = 3 ∧ M ≠ 1) ↔ ((M - 1) ^ 3 = 0 ∧ (M - 1) ^ 2 ≠ 0) := by
  have hCH := sub_one_mul_eq_zero_of_isometry (isUnit_det_mukaiGram hd) hM hdet
  constructor
  · rintro ⟨ht, hne⟩
    refine ⟨?_, fun h2 => hne (eq_one_of_sub_one_sq_eq_zero hd.ne' hM h2)⟩
    rw [ht] at hCH
    have : (M - 1) ^ 3 = (M - 1) * (M ^ 2 - (3 - 1 : ℝ) • M + 1) := by
      rw [show (3 - 1 : ℝ) = 2 by norm_num, two_smul]
      noncomm_ring
    rw [this, hCH]
  · rintro ⟨h3, h2⟩
    have hnil : IsNilpotent (M - 1) := ⟨3, h3⟩
    have htr := (isNilpotent_trace_of_isNilpotent hnil).eq_zero
    rw [trace_sub, trace_one, Fintype.card_fin, sub_eq_zero] at htr
    refine ⟨by rw [htr]; norm_num, fun h => h2 ?_⟩
    rw [h, sub_self, sq, zero_mul]

/-- **The elliptic case has finite order.** For an isometry of determinant one preserving the
cone with integral trace `t < 3`, `M¹² = 1`: `t ∈ {-1, 0, 1, 2}`, the characteristic polynomial
divides `X¹² - 1` for `t ≥ 0`, and for `t = -1` the square `M²` is an isometry with
`(M² - 1)² = 0`. -/
theorem pow_twelve_eq_one (hd : 0 < d) (hM : Mᵀ * mukaiGram d * M = mukaiGram d)
    (hdet : M.det = 1) (hcone : PreservesPositiveCone d M) (hint : ∃ n : ℤ, M.trace = n)
    (h3 : M.trace < 3) : M ^ 12 = 1 := by
  obtain ⟨n, hn⟩ := hint
  have hlow := neg_one_le_trace hd hM hdet hcone
  have hchar := charpoly_eq_of_isometry (isUnit_det_mukaiGram hd) hM hdet
  rw [hn] at hlow h3 hchar
  have hn1 : -1 ≤ n := by exact_mod_cast hlow
  have hn3 : n < 3 := by exact_mod_cast h3
  have key : ∀ q : ℝ[X], (X - 1) * (X ^ 2 - C ((n : ℝ) - 1) * X + 1) * q = X ^ 12 - 1 →
      M ^ 12 = 1 := by
    intro q hq
    have h := aeval_eq_zero_of_charpoly_dvd (M := M) (p := X ^ 12 - 1) ⟨q, by rw [hchar, hq]⟩
    simpa [sub_eq_zero] using h
  interval_cases n
  · -- `t = -1`: `M²` is an isometry with `(M² - 1)² = 0`
    have h := aeval_eq_zero_of_charpoly_dvd (M := M) (p := (X ^ 2 - 1) ^ 2) ⟨X - 1, by
      rw [hchar]; simp only [Int.cast_neg, Int.cast_one, map_sub, map_neg, map_one]; ring⟩
    have hM2 : (M ^ 2)ᵀ * mukaiGram d * M ^ 2 = mukaiGram d := by
      rw [sq, transpose_mul, show Mᵀ * Mᵀ * mukaiGram d * (M * M) =
        Mᵀ * (Mᵀ * mukaiGram d * M) * M by noncomm_ring, hM, hM]
    have hsq : (M ^ 2 - 1) ^ 2 = 0 := by simpa using h
    have := eq_one_of_sub_one_sq_eq_zero hd.ne' hM2 hsq
    rw [show 12 = 2 * 6 by rfl, pow_mul, this, one_pow]
  · refine key (X ^ 9 + X ^ 6 + X ^ 3 + 1) ?_
    simp only [Int.cast_zero, zero_sub, map_neg, map_one]
    ring
  · refine key ((X + 1) * (X ^ 8 + X ^ 4 + 1)) ?_
    simp only [Int.cast_one, sub_self, map_zero]
    ring
  · refine key ((X + 1) * (X ^ 2 + X + 1) * (X ^ 6 + 1)) ?_
    simp only [Int.cast_ofNat, show (2 : ℝ) - 1 = 1 by norm_num, map_one]
    ring

end Real

end Matrix
