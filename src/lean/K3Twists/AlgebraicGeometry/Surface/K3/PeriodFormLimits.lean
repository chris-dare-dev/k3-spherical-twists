/-
Copyright (c) 2026 Chris Dare. All rights reserved.
Released under the MIT license.
-/
import K3Twists.AlgebraicGeometry.Surface.K3.CuspPoint
import K3Twists.AlgebraicGeometry.Surface.K3.HeightArithmetic

/-!
# Period forms at the Hom functional of `𝒪` and at the cusp point

A limit period form of a point of the mass closure of a K3 surface is a limit of the forms
`|Z_σ|²`; it is zero or `(a, ·)² + (b, ·)²` with the span of `a, b` positive semidefinite for the
Mukai form. This file proves the linear algebra of two statements about such forms, on the span `V`
of `(1, 0, 0)`, `(0, c₁(L), 0)`, `(0, 0, 1)` for an ample line bundle `L` with `c₁(L)² = 2e`, with
coordinates `(r, c, s)` and the Mukai form `2ecc' - rs' - r's` (`MukaiVector.pairing e`).

**No form at `[h̄_𝒪]`.** The class infimum of the Hom functional of `𝒪` is `en² + 2` on the classes
`(1, n, en² + 1)` of `L^n` and on the classes `(-en² - 1, n, -1)` of `T_𝒪 L^n`, `n ≠ 0`, and `0` on
`±v(𝒪)`.

* `PeriodForm.quadForm_eq_of_lineBundle_twist`: a quadratic form equal to `c₀(en² + 2)²` on both
  families is `c₀(r + s)² = c₀(v(𝒪), ·)²`. The forms vanishing on the first family are the
  multiples of `ec² + r² - rs` (`PeriodForm.quadForm_eq_smul_of_vanishing`), and on the second
  family that form is `en²(en² + 2) ≠ 0`.
* `PeriodForm.eq_zero_of_lineBundle_twist`: if moreover the form vanishes at `v(𝒪) = (1, 0, 1)`,
  then `c₀ = 0`: no quadratic form restricts to the square of the class infimum up to a nonzero
  scale.
* `PeriodForm.not_psd_of_eq_sq_pairing`: no form `(a, ·)² + (b, ·)²` with `a, b ∈ V` and positive
  semidefinite span equals `c₀(v(𝒪), ·)²` with `c₀ ≠ 0`: it would put `a` and `b` on the line of
  `v(𝒪)`, whose square is `-2`.

**The segment at `[R]`.** In Picard rank one with `H² = 2d`, the class infimum of the rank
functional is `1` on every line bundle `𝒪(j)`, of class `(1, j, dj² + 1)`.

* `PeriodForm.exists_eq_sq_pairing_point`: a form `(a, ·)² + (b, ·)²` bounded by `1` on all
  `(1, j, dj² + 1)` is `κ²(pt, ·)²` with `0 ≤ κ ≤ 1`, where `pt = (0, 0, 1)`. The pairing with the
  line-bundle classes is a polynomial of degree two in `j`, bounded, hence constant
  (`Complex.eq_zero_of_norm_quadratic_le`), which puts `a` and `b` on the line of `pt`; the bound at
  `j = 0` is `κ ≤ 1`.
-/

namespace PeriodForm

/-- `q - c₀(r + s)²` is the form with `A`, `C`, `E` replaced by `A - c₀`, `C - c₀`, `E - 2c₀`. -/
lemma quadForm_sub_sq (A B C D E F c₀ r c s : ℝ) :
    quadForm A B C D E F r c s =
      quadForm (A - c₀) B (C - c₀) D (E - 2 * c₀) F r c s + c₀ * (r + s) ^ 2 := by
  simp only [quadForm]
  ring

/-- **The forms that vanish on the line bundles `L^n`, `n ≠ 0`.** For `e ≠ 0`, a quadratic form
that vanishes on every `(1, n, en² + 1)` with `n ≠ 0` is a multiple of `ec² + r² - rs`. -/
theorem quadForm_eq_smul_of_vanishing_ne_zero {A B C D E F e : ℝ} (he : e ≠ 0)
    (h : ∀ n : ℤ, n ≠ 0 → quadForm A B C D E F 1 n (e * n ^ 2 + 1) = 0) :
    ∀ r c s, quadForm A B C D E F r c s = A * (e * c ^ 2 + r ^ 2 - r * s) := by
  have h1 := h 1 one_ne_zero
  have h2 := h (-1) (by norm_num)
  have h3 := h 2 (by norm_num)
  have h4 := h (-2) (by norm_num)
  have h5 := h 3 (by norm_num)
  have h6 := h (-3) (by norm_num)
  simp only [quadForm] at h1 h2 h3 h4 h5 h6
  push_cast at h1 h2 h3 h4 h5 h6
  -- the value at `n = 0`, by interpolation of the even part at `n² = 1, 4, 9`
  have h0 : quadForm A B C D E F 1 (0 : ℤ) (e * (0 : ℤ) ^ 2 + 1) = 0 := by
    simp only [quadForm]
    push_cast
    linear_combination (3 / 4) * (h1 + h2) - (3 / 10) * (h3 + h4) + (1 / 20) * (h5 + h6)
  simp only [quadForm] at h0
  push_cast at h0
  have c4 : C * e ^ 2 = 0 := by linear_combination (h3 + h4 - 4 * h1 - 4 * h2 + 6 * h0) / 24
  have hC : C = 0 := by
    rcases mul_eq_zero.1 c4 with h | h
    · exact h
    · exact absurd (pow_eq_zero_iff two_ne_zero |>.1 h) he
  have c3 : F * e = 0 := by linear_combination (h3 - h4 - 2 * h1 + 2 * h2) / 12
  have hF : F = 0 := (mul_eq_zero.1 c3).resolve_right he
  have hD : D = 0 := by linear_combination (h1 - h2) / 2 - (e + 1) * hF
  have hE : E = -A := by linear_combination h0 - hC
  have hB : B = A * e := by
    linear_combination (h1 + h2) / 2 - h0 - (e ^ 2 + 2 * e) * hC - e * hE
  intro r c s
  rw [quadForm, hB, hC, hD, hE, hF]
  ring

/-- **No form but `c₀(v(𝒪), ·)²`.** For `e ≠ 0`, a quadratic form equal to `c₀(en² + 2)²` on the
classes `(1, n, en² + 1)` of `L^n` and on the classes `(-en² - 1, n, -1)` of `T_𝒪 L^n`, for every
`n ≠ 0`, is `c₀(r + s)²`. -/
theorem quadForm_eq_of_lineBundle_twist {A B C D E F c₀ e : ℝ} (he : e ≠ 0)
    (h1 : ∀ n : ℤ, n ≠ 0 → quadForm A B C D E F 1 n (e * n ^ 2 + 1) = c₀ * (e * n ^ 2 + 2) ^ 2)
    (h2 : ∀ n : ℤ, n ≠ 0 →
      quadForm A B C D E F (-(e * n ^ 2) - 1) n (-1) = c₀ * (e * n ^ 2 + 2) ^ 2) :
    ∀ r c s, quadForm A B C D E F r c s = c₀ * (r + s) ^ 2 := by
  have hv : ∀ n : ℤ, n ≠ 0 →
      quadForm (A - c₀) B (C - c₀) D (E - 2 * c₀) F 1 n (e * n ^ 2 + 1) = 0 := fun n hn ↦ by
    have := h1 n hn
    rw [quadForm_sub_sq _ _ _ _ _ _ c₀] at this
    linear_combination this
  have hq := quadForm_eq_smul_of_vanishing_ne_zero he hv
  have hA : A - c₀ = 0 := by
    have k1 := h2 1 one_ne_zero
    have k2 := h2 2 (by norm_num)
    rw [quadForm_sub_sq _ _ _ _ _ _ c₀, hq] at k1 k2
    push_cast at k1 k2
    have e1 : (A - c₀) * (e * (e + 2)) = 0 := by linear_combination k1
    have e2 : (A - c₀) * (4 * e * (4 * e + 2)) = 0 := by linear_combination k2
    have f1 : (A - c₀) * (e + 2) = 0 := by
      have : e * ((A - c₀) * (e + 2)) = 0 := by linear_combination e1
      exact (mul_eq_zero.1 this).resolve_left he
    have f2 : (A - c₀) * (4 * e + 2) = 0 := by
      have : (4 * e) * ((A - c₀) * (4 * e + 2)) = 0 := by linear_combination e2
      exact (mul_eq_zero.1 this).resolve_left (mul_ne_zero four_ne_zero he)
    linear_combination (4 * f1 - f2) / 6
  intro r c s
  rw [quadForm_sub_sq _ _ _ _ _ _ c₀, hq, hA]
  ring

/-- **The class infimum of the Hom functional of `𝒪` is not a form.** If moreover the form
vanishes at `v(𝒪) = (1, 0, 1)`, where the class infimum is `0`, then `c₀ = 0`. -/
theorem eq_zero_of_lineBundle_twist {A B C D E F c₀ e : ℝ} (he : e ≠ 0)
    (h1 : ∀ n : ℤ, n ≠ 0 → quadForm A B C D E F 1 n (e * n ^ 2 + 1) = c₀ * (e * n ^ 2 + 2) ^ 2)
    (h2 : ∀ n : ℤ, n ≠ 0 →
      quadForm A B C D E F (-(e * n ^ 2) - 1) n (-1) = c₀ * (e * n ^ 2 + 2) ^ 2)
    (h0 : quadForm A B C D E F 1 0 1 = 0) : c₀ = 0 := by
  rw [quadForm_eq_of_lineBundle_twist he h1 h2] at h0
  linear_combination h0 / 4

open MukaiVector

/-- **No positive semidefinite pair restricts to it.** On `V` with the Mukai form
`MukaiVector.pairing e`, `e ≠ 0`: if `(a, x)² + (b, x)² = c₀(r + s)²` for every `x = (r, c, s)`,
with `c₀ ≠ 0`, then the span of `a` and `b` is not positive semidefinite: some combination
`λa + μb` has negative square. -/
theorem not_psd_of_eq_sq_pairing {e c₀ : ℝ} (he : e ≠ 0) (hc₀ : c₀ ≠ 0) {a b : MukaiVector ℝ}
    (h : ∀ x : MukaiVector ℝ, pairing e a x ^ 2 + pairing e b x ^ 2 = c₀ * (x.r + x.s) ^ 2) :
    ∃ lam mu : ℝ, pairing e (⟨lam * a.r + mu * b.r, lam * a.c + mu * b.c, lam * a.s + mu * b.s⟩)
      ⟨lam * a.r + mu * b.r, lam * a.c + mu * b.c, lam * a.s + mu * b.s⟩ < 0 := by
  have k1 := h ⟨1, 0, -1⟩
  have k2 := h ⟨0, 1, 0⟩
  have k3 := h ⟨1, 0, 0⟩
  simp only [pairing] at k1 k2 k3
  norm_num at k1 k2 k3
  -- `a, b ⊥ (1, 0, -1)`: `a_r = a_s`, `b_r = b_s`
  have ha : a.r - a.s = 0 := by nlinarith [sq_nonneg (a.r - a.s), sq_nonneg (b.r - b.s)]
  have hb : b.r - b.s = 0 := by nlinarith [sq_nonneg (a.r - a.s), sq_nonneg (b.r - b.s)]
  -- `a, b ⊥ (0, 1, 0)`: `a_c = b_c = 0`
  have he2 : 0 < (2 * e) ^ 2 := by positivity
  have hac : a.c = 0 := by
    have : (2 * e * a.c) ^ 2 + (2 * e * b.c) ^ 2 = 0 := by linear_combination k2
    have : (2 * e * a.c) ^ 2 = 0 := by nlinarith [sq_nonneg (2 * e * a.c), sq_nonneg (2 * e * b.c)]
    have := pow_eq_zero_iff two_ne_zero |>.1 this
    exact (mul_eq_zero.1 this).resolve_left (mul_ne_zero two_ne_zero he)
  have hbc : b.c = 0 := by
    have : (2 * e * a.c) ^ 2 + (2 * e * b.c) ^ 2 = 0 := by linear_combination k2
    have : (2 * e * b.c) ^ 2 = 0 := by nlinarith [sq_nonneg (2 * e * a.c), sq_nonneg (2 * e * b.c)]
    have := pow_eq_zero_iff two_ne_zero |>.1 this
    exact (mul_eq_zero.1 this).resolve_left (mul_ne_zero two_ne_zero he)
  -- the pairing with `(1, 0, 0)` gives `a_s² + b_s² = c₀`
  refine ⟨a.r, b.r, ?_⟩
  simp only [pairing, hac, hbc]
  have hs : a.s ^ 2 + b.s ^ 2 = c₀ := by linear_combination k3
  have har : a.r = a.s := by linarith
  have hbr : b.r = b.s := by linarith
  rw [har, hbr]
  have : 0 < (a.s ^ 2 + b.s ^ 2) ^ 2 := by rw [hs]; positivity
  nlinarith

/-- **The period forms at `[R]` form a segment.** In Picard rank one with `d > 0`: if
`(a, ·)² + (b, ·)² ≤ 1` on every line-bundle class `(1, j, dj² + 1)`, then
`(a, x)² + (b, x)² = κ²(pt, x)²` for every `x`, with `0 ≤ κ ≤ 1`. -/
theorem exists_eq_sq_pairing_point {d : ℝ} (hd : 0 < d) {a b : MukaiVector ℝ}
    (h : ∀ j : ℤ, pairing d a (lineBundle d j) ^ 2 + pairing d b (lineBundle d j) ^ 2 ≤ 1) :
    ∃ κ : ℝ, 0 ≤ κ ∧ κ ≤ 1 ∧
      ∀ x, pairing d a x ^ 2 + pairing d b x ^ 2 = κ ^ 2 * pairing d point x ^ 2 := by
  -- a bounded quadratic in `j` has vanishing coefficients of `j` and `j²`
  have hcoeff : ∀ v : MukaiVector ℝ, (∀ j : ℤ, pairing d v (lineBundle d j) ^ 2 ≤ 1) →
      v.r = 0 ∧ v.c = 0 := by
    intro v hv
    have hb : ∀ j : ℕ, ‖((-v.r - v.s : ℝ) : ℂ) + j * ((2 * d * v.c : ℝ) : ℂ) +
        (j : ℂ) ^ 2 * ((-(d * v.r) : ℝ) : ℂ)‖ ≤ 1 := fun j ↦ by
      have hj := hv j
      have e : ((-v.r - v.s : ℝ) : ℂ) + j * ((2 * d * v.c : ℝ) : ℂ) +
          (j : ℂ) ^ 2 * ((-(d * v.r) : ℝ) : ℂ) =
            ((pairing d v (lineBundle d (j : ℤ)) : ℝ) : ℂ) := by
        simp only [pairing, lineBundle]
        push_cast
        ring
      rw [e, Complex.norm_real, Real.norm_eq_abs]
      exact abs_le.2 ⟨by nlinarith, by nlinarith⟩
    obtain ⟨h1, h2⟩ := Complex.eq_zero_of_norm_quadratic_le hb
    have h1' : 2 * d * v.c = 0 := by exact_mod_cast h1
    have h2' : -(d * v.r) = 0 := by exact_mod_cast h2
    refine ⟨?_, ?_⟩
    · have : d * v.r = 0 := by linarith
      exact (mul_eq_zero.1 this).resolve_left hd.ne'
    · exact (mul_eq_zero.1 h1').resolve_left (by positivity)
  have hbound : ∀ j : ℤ, pairing d a (lineBundle d j) ^ 2 ≤ 1 ∧
      pairing d b (lineBundle d j) ^ 2 ≤ 1 := fun j ↦
    ⟨by nlinarith [h j, sq_nonneg (pairing d b (lineBundle d j))],
      by nlinarith [h j, sq_nonneg (pairing d a (lineBundle d j))]⟩
  obtain ⟨har, hac⟩ := hcoeff a fun j ↦ (hbound j).1
  obtain ⟨hbr, hbc⟩ := hcoeff b fun j ↦ (hbound j).2
  refine ⟨Real.sqrt (a.s ^ 2 + b.s ^ 2), Real.sqrt_nonneg _, ?_, fun x ↦ ?_⟩
  · have h0 := h 0
    simp only [pairing, lineBundle, har, hac, hbr, hbc] at h0
    norm_num at h0
    exact Real.sqrt_le_one.mpr (by linarith)
  · rw [Real.sq_sqrt (by positivity)]
    simp only [pairing, point, har, hac, hbr, hbc]
    ring

end PeriodForm
