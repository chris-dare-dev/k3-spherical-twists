/-
Copyright (c) 2026 Chris Dare. All rights reserved.
Released under the MIT license.
-/
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.Topology.Algebra.Order.LiminfLimsup
import Mathlib.Topology.Order.MonotoneContinuity

/-!
# The quotient of two positive definite binary quadratic forms

For positive definite real `2 × 2` matrices `Q`, `Q'` the quotient
`R(z) = (zᵀ Q' z)/(zᵀ Q z)` of their quadratic forms on nonzero vectors `z ∈ ℝ²` lies between the
two roots `λ_min ≤ λ_max` of `det (Q' - t Q) = det Q · t² - b t + det Q'`, which are the eigenvalues
of `Q⁻¹ Q'` (`Matrix.det_inv_mul_sub_smul_one`), and attains both. The proof uses no spectral
theorem: if `t = R(z)` then `z` is isotropic for the symmetric matrix `Q' - t Q`, so its
determinant is at most zero (`Matrix.det_nonpos_of_isotropic`), and `t` lies between the roots.

## Main results

* `Matrix.pencilMin_le_ratio`, `Matrix.ratio_le_pencilMax`: `λ_min ≤ R(z) ≤ λ_max`;
* `Matrix.exists_ratio_eq_pencilMax`, `Matrix.exists_ratio_eq_pencilMin`: both are attained;
* `Matrix.sqrt_pencilMin_le_sum_div_sum`, `Matrix.sum_div_sum_le_sqrt_pencilMax`: for every
  finite family of nonzero vectors, `√λ_min ≤ Σ √(z_jᵀ Q' z_j) / Σ √(z_jᵀ Q z_j) ≤ √λ_max`;
* `Matrix.iSup_sqrt_ratio`, `Matrix.iInf_sqrt_ratio`: if the directions of a family of nonzero
  vectors are dense in the projective line, the supremum and infimum of `√R(z_i)` are `√λ_max`
  and `√λ_min`.

These are the linear algebra of the masses on an orbit of `GL⁺₂(ℝ)` acting on a stability
condition, where an object with central charges `z_j` of its semistable factors has mass
`Σ √(z_jᵀ Q z_j)` at the point `Q` of the orbit; see `CategoryTheory/MassProfile/OrbitDisc.lean`.
-/

open Real Set Filter Topology

namespace Matrix

variable (Q Q' : Matrix (Fin 2) (Fin 2) ℝ)

/-- The value `zᵀ Q z` of the quadratic form of `Q`, written out. -/
lemma dotProduct_mulVec_fin_two (z : Fin 2 → ℝ) :
    z ⬝ᵥ Q *ᵥ z = Q 0 0 * z 0 ^ 2 + (Q 0 1 + Q 1 0) * z 0 * z 1 + Q 1 1 * z 1 ^ 2 := by
  simp only [dotProduct, mulVec, Fin.sum_univ_two]
  ring

/-- The middle coefficient of `det (Q' - t Q) = det Q · t² - b t + det Q'`. -/
def pencilMid : ℝ := Q 0 0 * Q' 1 1 + Q 1 1 * Q' 0 0 - Q 0 1 * Q' 1 0 - Q 1 0 * Q' 0 1

/-- The discriminant `b² - 4 det Q det Q'` of the pencil. -/
def pencilDisc : ℝ := pencilMid Q Q' ^ 2 - 4 * Q.det * Q'.det

/-- The larger root `λ_max` of `det (Q' - t Q)`. -/
noncomputable def pencilMax : ℝ := (pencilMid Q Q' + √(pencilDisc Q Q')) / (2 * Q.det)

/-- The smaller root `λ_min` of `det (Q' - t Q)`. -/
noncomputable def pencilMin : ℝ := (pencilMid Q Q' - √(pencilDisc Q Q')) / (2 * Q.det)

/-- The quotient `R(z) = (zᵀ Q' z)/(zᵀ Q z)`. -/
noncomputable def ratio (z : Fin 2 → ℝ) : ℝ := (z ⬝ᵥ Q' *ᵥ z) / (z ⬝ᵥ Q *ᵥ z)

lemma det_sub_smul (t : ℝ) : (Q' - t • Q).det = Q.det * t ^ 2 - pencilMid Q Q' * t + Q'.det := by
  simp only [det_fin_two, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, pencilMid]
  ring

/-- The roots of `det (Q' - t Q)` are the eigenvalues of `Q⁻¹ Q'`:
`det (Q⁻¹ Q' - t) = det (Q' - t Q) / det Q`. -/
lemma det_inv_mul_sub_smul_one (hQ : Q.det ≠ 0) (t : ℝ) :
    (Q⁻¹ * Q' - t • (1 : Matrix (Fin 2) (Fin 2) ℝ)).det = (Q' - t • Q).det / Q.det := by
  have hu : IsUnit Q.det := hQ.isUnit
  have h : Q⁻¹ * Q' - t • (1 : Matrix (Fin 2) (Fin 2) ℝ) = Q⁻¹ * (Q' - t • Q) := by
    rw [Matrix.mul_sub, Matrix.mul_smul, Matrix.nonsing_inv_mul Q hu]
  rw [h, det_mul, det_nonsing_inv, Ring.inverse_eq_inv', inv_mul_eq_div]

/-- **An isotropic vector forces a nonpositive determinant**: if a symmetric `2 × 2` matrix `A`
has `zᵀ A z = 0` for some `z ≠ 0`, then `det A ≤ 0`. -/
theorem det_nonpos_of_isotropic {A : Matrix (Fin 2) (Fin 2) ℝ} (hA : A 1 0 = A 0 1)
    {z : Fin 2 → ℝ} (hz : z ≠ 0) (h0 : z ⬝ᵥ A *ᵥ z = 0) : A.det ≤ 0 := by
  rw [dotProduct_mulVec_fin_two, hA] at h0
  rw [det_fin_two, hA]
  by_contra hpos
  replace hpos := not_le.1 hpos
  set a := A 0 0
  set b := A 0 1
  set c := A 1 1
  have key : (a * z 0 + b * z 1) ^ 2 + (a * c - b * b) * z 1 ^ 2 = 0 := by
    linear_combination a * h0
  have h1 : z 1 = 0 := by
    have : (a * c - b * b) * z 1 ^ 2 ≤ 0 := by nlinarith [sq_nonneg (a * z 0 + b * z 1)]
    have : z 1 ^ 2 ≤ 0 := nonpos_of_mul_nonpos_right (by linarith) hpos
    exact pow_eq_zero_iff (n := 2) (by norm_num) |>.1 (le_antisymm this (sq_nonneg _))
  have ha : a ≠ 0 := by
    rintro ha
    rw [ha] at hpos
    nlinarith [sq_nonneg b]
  have h0' : z 0 = 0 := by
    rw [h1] at key
    have : (a * z 0) ^ 2 = 0 := by linarith
    exact (mul_eq_zero.1 (pow_eq_zero_iff (n := 2) (by norm_num) |>.1 this)).resolve_left ha
  exact hz (funext fun i ↦ by fin_cases i <;> simp [h0', h1])

variable {Q Q'}

/-- A positive definite real matrix is symmetric. -/
lemma PosDef.apply_one_zero (hQ : Q.PosDef) : Q 1 0 = Q 0 1 := by
  simpa using (hQ.isHermitian.apply 1 0).symm

lemma PosDef.quad_pos (hQ : Q.PosDef) {z : Fin 2 → ℝ} (hz : z ≠ 0) : 0 < z ⬝ᵥ Q *ᵥ z := by
  simpa using hQ.dotProduct_mulVec_pos hz

/-- A positive definite `2 × 2` real matrix has positive determinant. -/
lemma PosDef.det_pos_fin_two (hQ : Q.PosDef) : 0 < Q.det := by
  have ha : 0 < Q 0 0 := by
    have := hQ.quad_pos (z := ![1, 0]) (by simp [funext_iff])
    rw [dotProduct_mulVec_fin_two] at this
    simpa using this
  have h := hQ.quad_pos (z := ![Q 0 1, -Q 0 0]) (by simp [funext_iff, ha.ne'])
  simp only [dotProduct_mulVec_fin_two, hQ.apply_one_zero, cons_val_zero, cons_val_one,
    cons_val_fin_one] at h
  rw [det_fin_two, hQ.apply_one_zero]
  have : Q 0 0 * (Q 0 0 * Q 1 1 - Q 0 1 * Q 0 1) > 0 := by linarith
  exact pos_of_mul_pos_right this ha.le

/-- The quotient `t = R(z)` is a point where `det (Q' - t Q) ≤ 0`. -/
lemma det_sub_ratio_smul_nonpos (hQ : Q.PosDef) (hQ' : Q'.PosDef) {z : Fin 2 → ℝ}
    (hz : z ≠ 0) : (Q' - ratio Q Q' z • Q).det ≤ 0 := by
  refine det_nonpos_of_isotropic ?_ hz ?_
  · simp [hQ.apply_one_zero, hQ'.apply_one_zero]
  · rw [sub_mulVec, dotProduct_sub, smul_mulVec, dotProduct_smul, ratio, smul_eq_mul,
      div_mul_cancel₀ _ (hQ.quad_pos hz).ne', sub_self]

lemma pencilDisc_nonneg (hQ : Q.PosDef) (hQ' : Q'.PosDef) : 0 ≤ pencilDisc Q Q' := by
  have h := det_sub_ratio_smul_nonpos hQ hQ' (z := ![1, 0]) (by simp [funext_iff])
  rw [det_sub_smul] at h
  have hd := hQ.det_pos_fin_two
  set r := ratio Q Q' ![1, 0]
  have : (2 * Q.det * r - pencilMid Q Q') ^ 2 ≤ pencilDisc Q Q' := by
    rw [pencilDisc]; nlinarith
  exact (sq_nonneg _).trans this

/-- **The quotient lies between the roots**: `λ_min ≤ R(z) ≤ λ_max` for `z ≠ 0`. -/
theorem pencilMin_le_ratio_le_pencilMax (hQ : Q.PosDef) (hQ' : Q'.PosDef) {z : Fin 2 → ℝ}
    (hz : z ≠ 0) : pencilMin Q Q' ≤ ratio Q Q' z ∧ ratio Q Q' z ≤ pencilMax Q Q' := by
  have h := det_sub_ratio_smul_nonpos hQ hQ' hz
  rw [det_sub_smul] at h
  have hd := hQ.det_pos_fin_two
  set r := ratio Q Q' z
  have hsq : (2 * Q.det * r - pencilMid Q Q') ^ 2 ≤ pencilDisc Q Q' := by
    rw [pencilDisc]; nlinarith
  have habs := abs_le.1 (Real.abs_le_sqrt hsq)
  have h2 : 0 < 2 * Q.det := by positivity
  refine ⟨?_, ?_⟩
  · rw [pencilMin, div_le_iff₀ h2]; linarith [habs.1]
  · rw [pencilMax, le_div_iff₀ h2]; linarith [habs.2]

theorem pencilMin_le_ratio (hQ : Q.PosDef) (hQ' : Q'.PosDef) {z : Fin 2 → ℝ} (hz : z ≠ 0) :
    pencilMin Q Q' ≤ ratio Q Q' z :=
  (pencilMin_le_ratio_le_pencilMax hQ hQ' hz).1

theorem ratio_le_pencilMax (hQ : Q.PosDef) (hQ' : Q'.PosDef) {z : Fin 2 → ℝ} (hz : z ≠ 0) :
    ratio Q Q' z ≤ pencilMax Q Q' :=
  (pencilMin_le_ratio_le_pencilMax hQ hQ' hz).2

/-- A root `t` of `det (Q' - t Q)` is a value of the quotient. -/
lemma exists_ratio_eq_of_det_eq_zero (hQ : Q.PosDef) {t : ℝ} (ht : (Q' - t • Q).det = 0) :
    ∃ z ≠ 0, ratio Q Q' z = t := by
  obtain ⟨z, hz, hker⟩ := exists_mulVec_eq_zero_iff.2 ht
  refine ⟨z, hz, ?_⟩
  have h : z ⬝ᵥ (Q' - t • Q) *ᵥ z = 0 := by rw [hker, dotProduct_zero]
  rw [sub_mulVec, dotProduct_sub, smul_mulVec, dotProduct_smul, smul_eq_mul, sub_eq_zero] at h
  rw [ratio, h, mul_div_cancel_right₀ _ (hQ.quad_pos hz).ne']

lemma det_sub_pencil_smul_eq_zero (hQ : Q.PosDef) (hQ' : Q'.PosDef) {s : ℝ}
    (hs : s = √(pencilDisc Q Q') ∨ s = -√(pencilDisc Q Q')) :
    (Q' - ((pencilMid Q Q' + s) / (2 * Q.det)) • Q).det = 0 := by
  have hd := hQ.det_pos_fin_two
  have hs2 : s ^ 2 = pencilDisc Q Q' := by
    rcases hs with rfl | rfl
    · exact sq_sqrt (pencilDisc_nonneg hQ hQ')
    · rw [neg_sq]; exact sq_sqrt (pencilDisc_nonneg hQ hQ')
  rw [det_sub_smul]
  field_simp
  rw [pencilDisc] at hs2
  linear_combination hs2

/-- **`λ_max` is attained.** -/
theorem exists_ratio_eq_pencilMax (hQ : Q.PosDef) (hQ' : Q'.PosDef) :
    ∃ z ≠ 0, ratio Q Q' z = pencilMax Q Q' :=
  exists_ratio_eq_of_det_eq_zero hQ (det_sub_pencil_smul_eq_zero hQ hQ' (Or.inl rfl))

/-- **`λ_min` is attained.** -/
theorem exists_ratio_eq_pencilMin (hQ : Q.PosDef) (hQ' : Q'.PosDef) :
    ∃ z ≠ 0, ratio Q Q' z = pencilMin Q Q' := by
  have h := det_sub_pencil_smul_eq_zero hQ hQ' (s := -√(pencilDisc Q Q')) (Or.inr rfl)
  rw [← sub_eq_add_neg] at h
  exact exists_ratio_eq_of_det_eq_zero hQ h

lemma ratio_pos (hQ : Q.PosDef) (hQ' : Q'.PosDef) {z : Fin 2 → ℝ} (hz : z ≠ 0) :
    0 < ratio Q Q' z :=
  div_pos (hQ'.quad_pos hz) (hQ.quad_pos hz)

lemma pencilMin_pos (hQ : Q.PosDef) (hQ' : Q'.PosDef) : 0 < pencilMin Q Q' := by
  obtain ⟨z, hz, h⟩ := exists_ratio_eq_pencilMin hQ hQ'
  exact h ▸ ratio_pos hQ hQ' hz

lemma pencilMin_le_pencilMax (hQ : Q.PosDef) (hQ' : Q'.PosDef) : pencilMin Q Q' ≤ pencilMax Q Q' :=
  (pencilMin_le_ratio hQ hQ' (z := ![1, 0]) (by simp [funext_iff])).trans
    (ratio_le_pencilMax hQ hQ' (by simp [funext_iff]))

/-! ### Finite families -/

/-- **A quotient of sums lies between the extreme quotients**: if `m b_j ≤ a_j ≤ M b_j` for every
`j`, then `m Σ b_j ≤ Σ a_j ≤ M Σ b_j`. -/
lemma mul_sum_le_sum_le_mul_sum {ι : Type*} (s : Finset ι) {a b : ι → ℝ} {m M : ℝ}
    (h : ∀ j ∈ s, m * b j ≤ a j ∧ a j ≤ M * b j) :
    m * ∑ j ∈ s, b j ≤ ∑ j ∈ s, a j ∧ ∑ j ∈ s, a j ≤ M * ∑ j ∈ s, b j := by
  rw [Finset.mul_sum, Finset.mul_sum]
  exact ⟨Finset.sum_le_sum fun j hj ↦ (h j hj).1, Finset.sum_le_sum fun j hj ↦ (h j hj).2⟩

/-- `√λ_min √(zᵀ Q z) ≤ √(zᵀ Q' z) ≤ √λ_max √(zᵀ Q z)` for every `z ≠ 0`. -/
lemma sqrt_quad_bounds (hQ : Q.PosDef) (hQ' : Q'.PosDef) {z : Fin 2 → ℝ} (hz : z ≠ 0) :
    √(pencilMin Q Q') * √(z ⬝ᵥ Q *ᵥ z) ≤ √(z ⬝ᵥ Q' *ᵥ z) ∧
      √(z ⬝ᵥ Q' *ᵥ z) ≤ √(pencilMax Q Q') * √(z ⬝ᵥ Q *ᵥ z) := by
  have hq := hQ.quad_pos hz
  have hb := pencilMin_le_ratio_le_pencilMax hQ hQ' hz
  rw [ratio, le_div_iff₀ hq, div_le_iff₀ hq] at hb
  rw [← sqrt_mul (pencilMin_pos hQ hQ').le,
    ← sqrt_mul ((pencilMin_pos hQ hQ').trans_le (pencilMin_le_pencilMax hQ hQ')).le]
  exact ⟨sqrt_le_sqrt hb.1, sqrt_le_sqrt hb.2⟩

/-- **The lower bound for finite families**: `√λ_min ≤ Σ √(z_jᵀ Q' z_j) / Σ √(z_jᵀ Q z_j)` for a
nonempty finite family of nonzero vectors. -/
theorem sqrt_pencilMin_le_sum_div_sum (hQ : Q.PosDef) (hQ' : Q'.PosDef) {ι : Type*}
    {s : Finset ι} (hs : s.Nonempty) {z : ι → Fin 2 → ℝ} (hz : ∀ j ∈ s, z j ≠ 0) :
    √(pencilMin Q Q') ≤
      (∑ j ∈ s, √(z j ⬝ᵥ Q' *ᵥ z j)) / ∑ j ∈ s, √(z j ⬝ᵥ Q *ᵥ z j) := by
  have hpos : 0 < ∑ j ∈ s, √(z j ⬝ᵥ Q *ᵥ z j) :=
    Finset.sum_pos (fun j hj ↦ sqrt_pos.2 (hQ.quad_pos (hz j hj))) hs
  rw [le_div_iff₀ hpos]
  exact (mul_sum_le_sum_le_mul_sum s fun j hj ↦ sqrt_quad_bounds hQ hQ' (hz j hj)).1

/-- **The upper bound for finite families**: `Σ √(z_jᵀ Q' z_j) / Σ √(z_jᵀ Q z_j) ≤ √λ_max` for a
nonempty finite family of nonzero vectors. -/
theorem sum_div_sum_le_sqrt_pencilMax (hQ : Q.PosDef) (hQ' : Q'.PosDef) {ι : Type*}
    {s : Finset ι} (hs : s.Nonempty) {z : ι → Fin 2 → ℝ} (hz : ∀ j ∈ s, z j ≠ 0) :
    (∑ j ∈ s, √(z j ⬝ᵥ Q' *ᵥ z j)) / ∑ j ∈ s, √(z j ⬝ᵥ Q *ᵥ z j) ≤
      √(pencilMax Q Q') := by
  have hpos : 0 < ∑ j ∈ s, √(z j ⬝ᵥ Q *ᵥ z j) :=
    Finset.sum_pos (fun j hj ↦ sqrt_pos.2 (hQ.quad_pos (hz j hj))) hs
  rw [div_le_iff₀ hpos]
  exact (mul_sum_le_sum_le_mul_sum s fun j hj ↦ sqrt_quad_bounds hQ hQ' (hz j hj)).2

/-! ### Dense directions -/

lemma ratio_smul {c : ℝ} (hc : c ≠ 0) (z : Fin 2 → ℝ) : ratio Q Q' (c • z) = ratio Q Q' z := by
  simp only [ratio, mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul]
  rw [← mul_assoc, ← mul_assoc, mul_div_mul_left _ _ (mul_ne_zero hc hc)]

lemma continuousAt_ratio (hQ : Q.PosDef) {v : Fin 2 → ℝ} (hv : v ≠ 0) :
    ContinuousAt (ratio Q Q') v := by
  have hc : ∀ A : Matrix (Fin 2) (Fin 2) ℝ, Continuous fun z : Fin 2 → ℝ ↦ z ⬝ᵥ A *ᵥ z := by
    intro A
    simp only [dotProduct_mulVec_fin_two]
    fun_prop
  exact ((hc Q').continuousAt).div (hc Q).continuousAt (hQ.quad_pos hv).ne'

/-- The directions of a family `z` are **dense in the projective line**: every nonzero vector is
a limit of multiples of members of the family. -/
def DenseDirections {ι : Type*} (z : ι → Fin 2 → ℝ) : Prop :=
  ∀ v : Fin 2 → ℝ, v ≠ 0 → ∀ ε > 0, ∃ i, ∃ c : ℝ, dist (c • z i) v < ε

/-- Near a nonzero vector `v`, some member of a family with dense directions has its quotient
close to `R(v)`. -/
lemma exists_ratio_near {ι : Type*} {z : ι → Fin 2 → ℝ} (hd : DenseDirections z)
    (hQ : Q.PosDef) {v : Fin 2 → ℝ} (hv : v ≠ 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ i, |ratio Q Q' (z i) - ratio Q Q' v| < ε := by
  obtain ⟨δ, hδ, hball⟩ := Metric.continuousAt_iff.1 (continuousAt_ratio (Q' := Q') hQ hv) ε hε
  have hnv : 0 < ‖v‖ := norm_pos_iff.2 hv
  obtain ⟨i, c, hc⟩ := hd v hv (min δ ‖v‖) (lt_min hδ hnv)
  have hc0 : c ≠ 0 := by
    rintro rfl
    rw [zero_smul, dist_zero_left] at hc
    exact (lt_irrefl _ (hc.trans_le (min_le_right _ _)))
  refine ⟨i, ?_⟩
  have := hball (hc.trans_le (min_le_left _ _))
  rwa [ratio_smul hc0, Real.dist_eq] at this

/-- **The supremum over dense directions is `λ_max`.** -/
theorem iSup_ratio {ι : Type*} {z : ι → Fin 2 → ℝ} (hz : ∀ i, z i ≠ 0) (hd : DenseDirections z)
    (hQ : Q.PosDef) (hQ' : Q'.PosDef) : ⨆ i, ratio Q Q' (z i) = pencilMax Q Q' := by
  obtain ⟨v, hv, hvmax⟩ := exists_ratio_eq_pencilMax hQ hQ'
  have : Nonempty ι := ⟨(hd v hv 1 one_pos).choose⟩
  refine ciSup_eq_of_forall_le_of_forall_lt_exists_gt (fun i ↦ ratio_le_pencilMax hQ hQ' (hz i))
    fun w hw ↦ ?_
  obtain ⟨i, hi⟩ := exists_ratio_near (Q' := Q') hd hQ hv (sub_pos.2 hw)
  refine ⟨i, ?_⟩
  rw [hvmax] at hi
  linarith [(abs_lt.1 hi).1]

/-- **The infimum over dense directions is `λ_min`.** -/
theorem iInf_ratio {ι : Type*} {z : ι → Fin 2 → ℝ} (hz : ∀ i, z i ≠ 0) (hd : DenseDirections z)
    (hQ : Q.PosDef) (hQ' : Q'.PosDef) : ⨅ i, ratio Q Q' (z i) = pencilMin Q Q' := by
  obtain ⟨v, hv, hvmin⟩ := exists_ratio_eq_pencilMin hQ hQ'
  have : Nonempty ι := ⟨(hd v hv 1 one_pos).choose⟩
  refine ciInf_eq_of_forall_ge_of_forall_gt_exists_lt (fun i ↦ pencilMin_le_ratio hQ hQ' (hz i))
    fun w hw ↦ ?_
  obtain ⟨i, hi⟩ := exists_ratio_near (Q' := Q') hd hQ hv (sub_pos.2 hw)
  refine ⟨i, ?_⟩
  rw [hvmin] at hi
  linarith [(abs_lt.1 hi).2]

/-- **`√λ_max` is the supremum of the single quotients** `√(zᵀ Q' z)/√(zᵀ Q z)` over a family
with dense directions. -/
theorem iSup_sqrt_ratio {ι : Type*} {z : ι → Fin 2 → ℝ} (hz : ∀ i, z i ≠ 0)
    (hd : DenseDirections z) (hQ : Q.PosDef) (hQ' : Q'.PosDef) :
    ⨆ i, √(ratio Q Q' (z i)) = √(pencilMax Q Q') := by
  obtain ⟨v, hv, -⟩ := exists_ratio_eq_pencilMax hQ hQ'
  have : Nonempty ι := ⟨(hd v hv 1 one_pos).choose⟩
  rw [← iSup_ratio hz hd hQ hQ']
  refine (Monotone.map_ciSup_of_continuousAt continuous_sqrt.continuousAt
    (fun _ _ h ↦ sqrt_le_sqrt h) ⟨pencilMax Q Q', ?_⟩).symm
  rintro _ ⟨i, rfl⟩
  exact ratio_le_pencilMax hQ hQ' (hz i)

/-- **`√λ_min` is the infimum of the single quotients** over a family with dense directions. -/
theorem iInf_sqrt_ratio {ι : Type*} {z : ι → Fin 2 → ℝ} (hz : ∀ i, z i ≠ 0)
    (hd : DenseDirections z) (hQ : Q.PosDef) (hQ' : Q'.PosDef) :
    ⨅ i, √(ratio Q Q' (z i)) = √(pencilMin Q Q') := by
  obtain ⟨v, hv, -⟩ := exists_ratio_eq_pencilMin hQ hQ'
  have : Nonempty ι := ⟨(hd v hv 1 one_pos).choose⟩
  rw [← iInf_ratio hz hd hQ hQ']
  refine (Monotone.map_ciInf_of_continuousAt continuous_sqrt.continuousAt
    (fun _ _ h ↦ sqrt_le_sqrt h) ⟨pencilMin Q Q', ?_⟩).symm
  rintro _ ⟨i, rfl⟩
  exact pencilMin_le_ratio hQ hQ' (hz i)

end Matrix
