/-
Copyright (c) 2026 Chris Dare. All rights reserved.
Released under the MIT license.
-/
import Mathlib.Analysis.Quaternion
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# Linear hyperkähler algebra on `ℍ ≅ ℝ⁴`

Left multiplication by a unit imaginary quaternion `u` is an orthogonal complex structure on
`ℍ = ℝ⁴`, and `ω_u(a, b) = ⟪u a, b⟫` is its Kähler form. The three structures `I`, `J`, `K` of the
standard basis span the sphere of all of them, `u = u₁ I + u₂ J + u₃ K`, and `ω_u` is linear in `u`
(`omega_add`, `omega_smul`). With `q = a b̄`:

* `omega_eq_neg_inner_im`: `ω_u(a, b) = -⟪u, Im q⟫` for imaginary `u`;
* `omegaI_sq_add_omegaJ_sq_add_omegaK_sq`: **the four-square identity**
  `ω_I(a, b)² + ω_J(a, b)² + ω_K(a, b)² = ‖a‖² ‖b‖² - ⟪a, b⟫² = area(a, b)²`;
* `omega_le_area`: **Wirtinger's inequality** `ω_u(a, b) ≤ area(a, b)` for every unit imaginary
  `u`, and `omega_eq_area_iff`: equality holds iff `‖a‖² b = s a + t (u a)` with `t ≥ 0`, that is,
  iff `b` lies in the `u`-complex line through `a` (the plane of `a` and `b` is `u`-invariant, with
  the orientation of `u`), or `a = 0`;
* with `Ω = ω_J + i ω_K` (`holomorphicForm`), the rotated structure `u_θ = cos θ J + sin θ K`
  (`rotJ`) and `v_θ = -sin θ J + cos θ K` (`rotK`): `ω_{u_θ} = Re(e^{-iθ} Ω)` and
  `ω_{v_θ} = Im(e^{-iθ} Ω)`, so the holomorphic form of `u_θ` with respect to the oriented frame
  `(u_θ, v_θ, I)` is `Ω_θ = Im(e^{-iθ} Ω) + i ω_I` (`omega_rotJ`, `omega_rotK`);
* `area_sq_eq`: `area(a, b)² = ω_I(a, b)² + ‖Ω(a, b)‖²`;
* `omegaI_eq_zero_and_holomorphicForm_eq_iff`: **special Lagrangian planes of phase `θ`.** A
  plane is `ω_I`-Lagrangian with `Ω(a, b) = e^{iθ} area(a, b)` iff `ω_{u_θ}(a, b) = area(a, b)`,
  that is (`omega_eq_area_iff`), iff it is a complex line for `u_θ`.

The model is Mathlib's `ℍ[ℝ]` with its inner product `⟪a, b⟫ = Re(a b̄)`; the area of the
parallelogram of `a` and `b` is `area a b = √(‖a‖² ‖b‖² - ⟪a, b⟫²)`, equal to `‖Im(a b̄)‖`
(`area_eq_norm_im`).

## References

* N. Hitchin, *The self-duality equations on a Riemann surface*, Proc. London Math. Soc. 55 (1987),
  for the hyperkähler rotation.
* R. Harvey, H. B. Lawson, *Calibrated geometries*, Acta Math. 148 (1982), §III.1, for the
  pointwise calibration inequality and special Lagrangian planes.
-/

open Quaternion
open scoped RealInnerProductSpace

noncomputable section

namespace Quaternion.Hyperkahler

/-- The quaternion `i`, the complex structure `I`. -/
def unitI : ℍ := ⟨0, 1, 0, 0⟩

/-- The quaternion `j`, the complex structure `J`. -/
def unitJ : ℍ := ⟨0, 0, 1, 0⟩

/-- The quaternion `k`, the complex structure `K`. -/
def unitK : ℍ := ⟨0, 0, 0, 1⟩

/-- `I J = K`. -/
theorem unitI_mul_unitJ : unitI * unitJ = unitK := by
  ext <;> simp [unitI, unitJ, unitK]

theorem unitI_mul_unitI : unitI * unitI = -1 := by
  ext <;> simp [unitI]

theorem unitJ_mul_unitJ : unitJ * unitJ = -1 := by
  ext <;> simp [unitJ]

theorem unitK_mul_unitK : unitK * unitK = -1 := by
  ext <;> simp [unitK]

/-- A unit imaginary quaternion squares to `-1`: left multiplication by it is a complex
structure. -/
theorem mul_self_eq_neg_one {u : ℍ} (hu : u.re = 0) (hu1 : normSq u = 1) : u * u = -1 := by
  rw [normSq_def'] at hu1
  ext <;> simp [hu] <;> nlinarith [hu1]

/-- Left multiplication by a unit quaternion is an isometry. -/
theorem norm_mul_left {u : ℍ} (hu1 : normSq u = 1) (a : ℍ) : ‖u * a‖ = ‖a‖ := by
  have : ‖u‖ = 1 := by
    have h := normSq_eq_norm_mul_self u
    rw [hu1] at h
    nlinarith [norm_nonneg u]
  rw [norm_mul, this, one_mul]

/-! ### The Kähler forms -/

/-- The Kähler form `ω_u(a, b) = ⟪u a, b⟫` of the complex structure `a ↦ u a`. -/
def omega (u a b : ℍ) : ℝ := ⟪u * a, b⟫

theorem omega_def (u a b : ℍ) : omega u a b = (u * (a * star b)).re := by
  rw [omega, inner_def, mul_assoc]

theorem omega_add (u v a b : ℍ) : omega (u + v) a b = omega u a b + omega v a b := by
  simp only [omega, add_mul, inner_add_left]

theorem omega_smul (c : ℝ) (u a b : ℍ) : omega (c • u) a b = c * omega u a b := by
  simp only [omega, smul_mul_assoc, inner_smul_left]
  rfl

/-- `ω_u` is skew. -/
theorem omega_swap {u : ℍ} (hu : u.re = 0) (a b : ℍ) : omega u b a = -omega u a b := by
  simp only [omega_def, re_mul, imI_mul, imJ_mul, imK_mul, re_star, imI_star, imJ_star, imK_star,
    hu]
  ring

/-- **`ω_u(a, b) = -⟪u, Im(a b̄)⟫`** for imaginary `u`. -/
theorem omega_eq_neg_inner_im {u : ℍ} (hu : u.re = 0) (a b : ℍ) :
    omega u a b = -⟪u, (a * star b).im⟫ := by
  rw [omega_def, inner_def, re_mul, re_mul]
  simp [hu]

theorem omega_unitI (a b : ℍ) : omega unitI a b = -(a * star b).imI := by
  rw [omega_eq_neg_inner_im (by simp [unitI]), inner_def, re_mul]; simp [unitI]

theorem omega_unitJ (a b : ℍ) : omega unitJ a b = -(a * star b).imJ := by
  rw [omega_eq_neg_inner_im (by simp [unitJ]), inner_def, re_mul]; simp [unitJ]

theorem omega_unitK (a b : ℍ) : omega unitK a b = -(a * star b).imK := by
  rw [omega_eq_neg_inner_im (by simp [unitK]), inner_def, re_mul]; simp [unitK]

/-! ### The area -/

/-- The area of the parallelogram of `a` and `b`: `√(‖a‖² ‖b‖² - ⟪a, b⟫²)`. -/
def area (a b : ℍ) : ℝ := √(‖a‖ ^ 2 * ‖b‖ ^ 2 - ⟪a, b⟫ ^ 2)

/-- `‖a‖² ‖b‖² - ⟪a, b⟫² = ‖Im(a b̄)‖²`: Lagrange's identity, from `|a b̄| = |a| |b|`. -/
theorem norm_sq_mul_norm_sq_sub_inner_sq (a b : ℍ) :
    ‖a‖ ^ 2 * ‖b‖ ^ 2 - ⟪a, b⟫ ^ 2 = ‖(a * star b).im‖ ^ 2 := by
  have h1 : ‖a * star b‖ ^ 2 = ‖a‖ ^ 2 * ‖b‖ ^ 2 := by
    rw [norm_mul, norm_star, mul_pow]
  have h2 : ‖a * star b‖ ^ 2 = (a * star b).re ^ 2 + ‖(a * star b).im‖ ^ 2 := by
    rw [sq, sq, sq, ← normSq_eq_norm_mul_self, ← normSq_eq_norm_mul_self, normSq_def',
      normSq_def']
    simp only [re_im, imI_im, imJ_im, imK_im]
    ring
  rw [← h1, h2, inner_def]
  ring

theorem area_eq_norm_im (a b : ℍ) : area a b = ‖(a * star b).im‖ := by
  rw [area, norm_sq_mul_norm_sq_sub_inner_sq, Real.sqrt_sq (norm_nonneg _)]

theorem area_nonneg (a b : ℍ) : 0 ≤ area a b := Real.sqrt_nonneg _

theorem area_sq (a b : ℍ) : area a b ^ 2 = ‖a‖ ^ 2 * ‖b‖ ^ 2 - ⟪a, b⟫ ^ 2 := by
  rw [area_eq_norm_im, norm_sq_mul_norm_sq_sub_inner_sq]

/-- **The four-square identity**
`ω_I(a, b)² + ω_J(a, b)² + ω_K(a, b)² = ‖a‖² ‖b‖² - ⟪a, b⟫²`. -/
theorem omegaI_sq_add_omegaJ_sq_add_omegaK_sq (a b : ℍ) :
    omega unitI a b ^ 2 + omega unitJ a b ^ 2 + omega unitK a b ^ 2 =
      ‖a‖ ^ 2 * ‖b‖ ^ 2 - ⟪a, b⟫ ^ 2 := by
  rw [omega_unitI, omega_unitJ, omega_unitK, norm_sq_mul_norm_sq_sub_inner_sq, sq (‖_‖),
    ← normSq_eq_norm_mul_self, normSq_def']
  simp only [re_im, imI_im, imJ_im, imK_im]
  ring

/-! ### The calibration inequality -/

/-- **Wirtinger's inequality**: `ω_u(a, b) ≤ area(a, b)` for every unit imaginary `u`. -/
theorem omega_le_area {u : ℍ} (hu : u.re = 0) (hu1 : normSq u = 1) (a b : ℍ) :
    omega u a b ≤ area a b := by
  have hn : ‖u‖ = 1 := by
    have h := normSq_eq_norm_mul_self u
    rw [hu1] at h
    nlinarith [norm_nonneg u]
  rw [omega_eq_neg_inner_im hu, area_eq_norm_im, ← inner_neg_right]
  calc ⟪u, -(a * star b).im⟫ ≤ ‖u‖ * ‖-(a * star b).im‖ := real_inner_le_norm _ _
    _ = ‖(a * star b).im‖ := by rw [hn, one_mul, norm_neg]

/-- **The equality case of Wirtinger's inequality.** For a unit imaginary `u`,
`ω_u(a, b) = area(a, b)` iff `‖a‖² b = s a + t (u a)` for some `s` and some `t ≥ 0`: the vector
`b` lies in the `u`-complex line of `a`, on the side given by the orientation of `u`. -/
theorem omega_eq_area_iff {u : ℍ} (hu : u.re = 0) (hu1 : normSq u = 1) (a b : ℍ) :
    omega u a b = area a b ↔ ∃ s t : ℝ, 0 ≤ t ∧ normSq a • b = s • a + t • (u * a) := by
  have hn : ‖u‖ = 1 := by
    have h := normSq_eq_norm_mul_self u
    rw [hu1] at h
    nlinarith [norm_nonneg u]
  have hstar : star u = -u := by
    ext <;> simp [hu]
  have key : normSq a • b = star (a * star b) * a := by
    rw [star_mul, star_star, mul_assoc, star_mul_self, mul_coe_eq_smul]
  have hstarq : star (a * star b) = ((a * star b).re : ℍ) - (a * star b).im := by
    ext <;> simp <;> ring
  constructor
  · intro h
    rw [omega_eq_neg_inner_im hu, area_eq_norm_im, ← inner_neg_right] at h
    have h' : ⟪u, -(a * star b).im⟫ = ‖u‖ * ‖-(a * star b).im‖ := by
      rw [hn, one_mul, norm_neg, h]
    rw [inner_eq_norm_mul_iff_real, hn, one_smul, norm_neg] at h'
    set l := ‖(a * star b).im‖
    refine ⟨(a * star b).re, l, norm_nonneg _, ?_⟩
    have him : (a * star b).im = -(l • u) := by rw [h', neg_neg]
    rw [key, hstarq, him, sub_neg_eq_add, add_mul, coe_mul_eq_smul, smul_mul_assoc]
  · rintro ⟨s, t, ht, hb⟩
    by_cases ha : a = 0
    · subst ha
      simp [omega, area]
    have hN : normSq a ≠ 0 := fun h => ha (normSq_eq_zero.mp h)
    -- `‖a‖² a b̄ = a (s a + t u a)‾ = ‖a‖² (s - t u)`
    have hq : a * star b = (s : ℍ) - t • u := by
      have h1 : normSq a • (a * star b) = normSq a • ((s : ℍ) - t • u) := by
        rw [← mul_smul_comm, ← star_smul, hb, star_add, star_smul, star_smul, star_mul, hstar,
          mul_add, mul_smul_comm, mul_smul_comm, self_mul_star, ← mul_assoc, self_mul_star]
        ext <;> simp <;> ring
      exact smul_right_injective ℍ hN h1
    have him : (a * star b).im = -(t • u) := by
      rw [hq]; ext <;> simp [hu]
    rw [omega_eq_neg_inner_im hu, area_eq_norm_im, him, inner_neg_right, neg_neg,
      inner_smul_right, real_inner_self_eq_norm_sq, hn, norm_neg, norm_smul, hn,
      Real.norm_of_nonneg ht]
    ring

/-! ### The holomorphic form and the rotated structures -/

/-- The holomorphic form `Ω = ω_J + i ω_K` of the complex structure `I`. -/
def holomorphicForm (a b : ℍ) : ℂ := ⟨omega unitJ a b, omega unitK a b⟩

/-- The rotated complex structure `u_θ = cos θ J + sin θ K`. -/
def rotJ (θ : ℝ) : ℍ := ⟨0, 0, Real.cos θ, Real.sin θ⟩

/-- `v_θ = -sin θ J + cos θ K`; the frame `(u_θ, v_θ, I)` is oriented: `u_θ v_θ = I`. -/
def rotK (θ : ℝ) : ℍ := ⟨0, 0, -Real.sin θ, Real.cos θ⟩

theorem rotJ_re (θ : ℝ) : (rotJ θ).re = 0 := rfl

theorem rotK_re (θ : ℝ) : (rotK θ).re = 0 := rfl

theorem normSq_rotJ (θ : ℝ) : normSq (rotJ θ) = 1 := by
  rw [normSq_def']
  simp [rotJ, Real.cos_sq_add_sin_sq]

theorem normSq_rotK (θ : ℝ) : normSq (rotK θ) = 1 := by
  rw [normSq_def']
  simp [rotK, Real.sin_sq_add_cos_sq]

/-- `(u_θ, v_θ, I)` is an oriented orthonormal frame of the imaginary quaternions. -/
theorem rotJ_mul_rotK (θ : ℝ) : rotJ θ * rotK θ = unitI := by
  ext <;> simp [rotJ, rotK, unitI] <;> nlinarith [Real.cos_sq_add_sin_sq θ]

/-- **`ω_{u_θ} = Re(e^{-iθ} Ω)`.** -/
theorem omega_rotJ (θ : ℝ) (a b : ℍ) :
    omega (rotJ θ) a b = (Complex.exp (-(θ * Complex.I)) * holomorphicForm a b).re := by
  have : rotJ θ = Real.cos θ • unitJ + Real.sin θ • unitK := by
    ext <;> simp [rotJ, unitJ, unitK]
  rw [this, omega_add, omega_smul, omega_smul, Complex.mul_re,
    show -(θ * Complex.I) = ((-θ : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, Real.cos_neg, Real.sin_neg]
  simp only [holomorphicForm]
  ring

/-- **`ω_{v_θ} = Im(e^{-iθ} Ω)`**: the holomorphic form of `u_θ` in the frame `(u_θ, v_θ, I)` is
`Ω_θ = ω_{v_θ} + i ω_I = Im(e^{-iθ} Ω) + i ω_I`. -/
theorem omega_rotK (θ : ℝ) (a b : ℍ) :
    omega (rotK θ) a b = (Complex.exp (-(θ * Complex.I)) * holomorphicForm a b).im := by
  have : rotK θ = (-Real.sin θ) • unitJ + Real.cos θ • unitK := by
    ext <;> simp [rotK, unitJ, unitK]
  rw [this, omega_add, omega_smul, omega_smul, Complex.mul_im,
    show -(θ * Complex.I) = ((-θ : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, Real.cos_neg, Real.sin_neg]
  simp only [holomorphicForm]
  ring

/-- `‖Ω(a, b)‖² = ω_J(a, b)² + ω_K(a, b)²`. -/
theorem norm_holomorphicForm_sq (a b : ℍ) :
    ‖holomorphicForm a b‖ ^ 2 = omega unitJ a b ^ 2 + omega unitK a b ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp [holomorphicForm, sq]

/-- **`area(a, b)² = ω_I(a, b)² + ‖Ω(a, b)‖²`.** -/
theorem area_sq_eq (a b : ℍ) :
    area a b ^ 2 = omega unitI a b ^ 2 + ‖holomorphicForm a b‖ ^ 2 := by
  rw [area_sq, norm_holomorphicForm_sq, ← omegaI_sq_add_omegaJ_sq_add_omegaK_sq]
  ring

/-- **Special Lagrangian planes of phase `θ`.** The plane of `a` and `b` is `ω_I`-Lagrangian with
`Ω(a, b) = e^{iθ} area(a, b)` iff `ω_{u_θ}(a, b) = area(a, b)`, that is
(`omega_eq_area_iff`), iff it is a complex line for `u_θ = cos θ J + sin θ K` with the orientation
of `u_θ`. -/
theorem omegaI_eq_zero_and_holomorphicForm_eq_iff (θ : ℝ) (a b : ℍ) :
    (omega unitI a b = 0 ∧ holomorphicForm a b = Complex.exp (θ * Complex.I) * area a b) ↔
      omega (rotJ θ) a b = area a b := by
  rw [omega_rotJ]
  set Ω := holomorphicForm a b
  set z := Complex.exp (-(θ * Complex.I)) * Ω with hz
  have hzn : ‖z‖ = ‖Ω‖ := by
    rw [hz, norm_mul, Complex.norm_exp, Complex.neg_re, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im]
    simp
  have hΩ : Ω = Complex.exp (θ * Complex.I) * z := by
    rw [hz, ← mul_assoc, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, one_mul]
  have hA := area_sq_eq a b
  have hA0 := area_nonneg a b
  constructor
  · rintro ⟨-, h⟩
    rw [hz, h, ← mul_assoc, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, one_mul,
      Complex.ofReal_re]
  · intro h
    -- `area ≤ ‖z‖ = ‖Ω‖ ≤ area`
    have h1 : area a b ≤ ‖Ω‖ := h ▸ hzn ▸ Complex.re_le_norm z
    have h2 : ‖Ω‖ ^ 2 ≤ area a b ^ 2 := by rw [hA]; nlinarith [sq_nonneg (omega unitI a b)]
    have h3 : ‖Ω‖ = area a b := le_antisymm (by nlinarith [norm_nonneg Ω]) h1
    refine ⟨?_, ?_⟩
    · rw [h3] at hA
      nlinarith [sq_nonneg (omega unitI a b)]
    · have hzim : z.im = 0 := by
        have := Complex.sq_norm z
        rw [Complex.normSq_apply, hzn, h3, ← h] at this
        nlinarith [sq_nonneg z.im]
      have hzA : z = (area a b : ℂ) := Complex.ext (by simpa using h) (by simpa using hzim)
      rw [hΩ, hzA]

end Quaternion.Hyperkahler
