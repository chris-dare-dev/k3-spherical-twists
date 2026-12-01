/-
Copyright (c) 2026 Chris Dare. All rights reserved.
Released under the MIT license.
-/
import Mathlib.Analysis.Complex.UpperHalfPlane.Metric
import K3Twists.AlgebraicGeometry.Surface.K3.PicardRankOne.CentralCharge
import K3Twists.LinearAlgebra.Lattice.Mukai.Hole

/-!
# The modulus of the charge of a root is a hyperbolic sine

Let `X` be a K3 surface with `Pic X = ℤH`, `H² = 2d > 0`, and `Z_z(v) = 2dcz - s - drz²` the
central charge of the geometric stability condition at `z` in the upper half-plane. For a root
`δ = (r, c, s)` of positive rank with hole `h = c/r + i/(r√d)`:

* `charge_eq_neg_mul_sub_hole`: `Z_z(δ) = -dr (z - h)(z - h̄)`;
* `norm_charge_eq_sinh`: `|Z_z(δ)| = 2 Im(z) √d sinh d_ℍ(z, h)`;
* `norm_charge_le_iff`: so `|Z_z(δ)| ≤ T` exactly when the hole lies in the closed hyperbolic ball
  of radius `arsinh (T / (2 Im(z) √d))` about `z`;
* `finite_setOf_norm_charge_le`: there are finitely many integral roots of positive rank with
  `|Z_z(δ)| ≤ T`.

The finiteness is proved from the formula for the charge alone: `|Im Z_z(δ)| ≤ T` bounds
`|c - r Re(z)|`, and then `r Re Z_z(δ) = d r² Im(z)² - 1 - d (c - r Re(z))²` bounds `r`.

The asymptotic count of these roots (a lattice point count in a hyperbolic ball) needs Selberg's
lattice point theorem and is not here.
-/

namespace AlgebraicGeometry.K3.PicardRankOne

open Complex UpperHalfPlane MukaiVector
open scoped ComplexConjugate

variable {d : ℝ}

/-- **The charge factors through the hole**: for a root of nonzero rank,
`Z_z(δ) = -dr (z - h)(z - h̄)`. -/
theorem charge_eq_neg_mul_sub_hole (hd : 0 < d) {v : MukaiVector ℝ} (hv : IsRoot d v)
    (hr : v.r ≠ 0) (z : ℂ) :
    charge d z (v.map ofRealHom) =
      -((d : ℂ) * v.r) * (z - hole d v) * (z - conj (hole d v : ℂ)) := by
  have hp := projectiveModel_hole hd hv hr
  have hre : (hole d v).re = v.c / v.r := by
    simpa [projectiveModel] using congrArg Prod.fst hp
  have hnorm : (hole d v).re ^ 2 + (hole d v).im ^ 2 = v.s / (d * v.r) := by
    simpa [projectiveModel] using congrArg Prod.snd hp
  set h : ℂ := (hole d v : ℂ)
  have hrC : (v.r : ℂ) ≠ 0 := by exact_mod_cast hr
  have hdC : (d : ℂ) ≠ 0 := by exact_mod_cast hd.ne'
  have e1 : (h + conj h) * v.r = 2 * v.c := by
    rw [add_conj]
    have : h.re = v.c / v.r := hre
    rw [this]
    push_cast
    field_simp
  have e2 : h * conj h * (d * v.r) = v.s := by
    rw [mul_conj, normSq_apply]
    have : h.re * h.re + h.im * h.im = v.s / (d * v.r) := by
      simp only [h, UpperHalfPlane.coe_re, UpperHalfPlane.coe_im]
      rw [← hnorm]
      ring
    rw [this]
    push_cast
    field_simp
  simp only [charge, map_r, map_c, map_s, ofRealHom_eq_coe]
  linear_combination (-((d : ℂ) * z)) * e1 + e2

/-- The imaginary part of the hole of a root of positive rank is `1/(r√d)`. -/
lemma im_hole (hd : 0 < d) {v : MukaiVector ℝ} (hv : IsRoot d v) (hr : 0 < v.r) :
    (hole d v).im = 1 / (v.r * √d) := by
  have hp := projectiveModel_hole hd hv hr.ne'
  have h := height_toModel_of_isRoot hd.ne' hv hr.ne'
  rw [← hp] at h
  simp only [height, projectiveModel] at h
  have him2 : (hole d v).im ^ 2 = 1 / (d * v.r ^ 2) := by linarith
  have him : (hole d v).im ^ 2 = (1 / (v.r * √d)) ^ 2 := by
    rw [him2, div_pow, mul_pow, Real.sq_sqrt hd.le]
    ring
  exact (sq_eq_sq₀ (hole d v).im_pos.le (by positivity)).1 him

/-- **The modulus of the charge of a root is a hyperbolic sine**:
`|Z_z(δ)| = 2 Im(z) √d sinh d_ℍ(z, h)` for a root of positive rank with hole `h`. -/
theorem norm_charge_eq_sinh (hd : 0 < d) {v : MukaiVector ℝ} (hv : IsRoot d v) (hr : 0 < v.r)
    (z : ℍ) :
    ‖charge d z (v.map ofRealHom)‖ = 2 * z.im * √d * Real.sinh (dist z (hole d v)) := by
  rw [charge_eq_neg_mul_sub_hole hd hv hr.ne', norm_mul, norm_mul, norm_neg, norm_mul,
    norm_real, norm_real, Real.norm_of_nonneg hd.le, Real.norm_of_nonneg hr.le]
  have hs := sinh_half_dist z (hole d v)
  have hc := cosh_half_dist z (hole d v)
  rw [Complex.dist_eq] at hs hc
  have hzh : 0 < √(z.im * (hole d v).im) := Real.sqrt_pos.2 (mul_pos z.im_pos (hole d v).im_pos)
  have h1 : ‖(z : ℂ) - hole d v‖ = 2 * √(z.im * (hole d v).im) *
      Real.sinh (dist z (hole d v) / 2) := by
    rw [hs]; field_simp
  have h2 : ‖(z : ℂ) - conj (hole d v : ℂ)‖ = 2 * √(z.im * (hole d v).im) *
      Real.cosh (dist z (hole d v) / 2) := by
    rw [hc]; field_simp
  rw [h1, h2]
  have hsq : √(z.im * (hole d v).im) ^ 2 = z.im * (hole d v).im :=
    Real.sq_sqrt (mul_pos z.im_pos (hole d v).im_pos).le
  have hsinh : Real.sinh (dist z (hole d v)) =
      2 * Real.sinh (dist z (hole d v) / 2) * Real.cosh (dist z (hole d v) / 2) := by
    rw [← Real.sinh_two_mul]; ring_nf
  have hdsq : √d ^ 2 = d := Real.sq_sqrt hd.le
  have hd' : 0 < √d := Real.sqrt_pos.2 hd
  have hkey : d * v.r * √(z.im * (hole d v).im) ^ 2 = z.im * √d := by
    rw [hsq, im_hole hd hv hr]
    field_simp
    linear_combination (-1 : ℝ) * hdsq
  rw [hsinh]
  linear_combination (4 * Real.sinh (dist z (hole d v) / 2) *
    Real.cosh (dist z (hole d v) / 2)) * hkey

/-- **Bounded charge means a hole in a closed ball**: `|Z_z(δ)| ≤ T` exactly when
`d_ℍ(z, h) ≤ arsinh (T / (2 Im(z) √d))`. -/
theorem norm_charge_le_iff (hd : 0 < d) {v : MukaiVector ℝ} (hv : IsRoot d v) (hr : 0 < v.r)
    (z : ℍ) (T : ℝ) :
    ‖charge d z (v.map ofRealHom)‖ ≤ T ↔
      dist z (hole d v) ≤ Real.arsinh (T / (2 * z.im * √d)) := by
  have hpos : 0 < 2 * z.im * √d := by have := z.im_pos; positivity
  rw [norm_charge_eq_sinh hd hv hr, mul_comm, ← le_div_iff₀ hpos]
  constructor
  · intro h
    rw [← Real.sinh_le_sinh, Real.sinh_arsinh]
    exact h
  · intro h
    rw [← Real.sinh_le_sinh, Real.sinh_arsinh] at h
    exact h

/-- **Finitely many roots of bounded charge.** For `d > 0`, a point `z` of the upper half-plane
and `T`, there are finitely many integral roots `δ` of positive rank with `|Z_z(δ)| ≤ T`. -/
theorem finite_setOf_norm_charge_le {d : ℤ} (hd : 0 < d) (z : ℍ) (T : ℝ) :
    {δ : MukaiVector ℤ | IsRoot d δ ∧ 0 < δ.r ∧
      ‖charge (d : ℂ) z (δ.toReal.map ofRealHom)‖ ≤ T}.Finite := by
  set x := z.re
  set y := z.im
  have hy : 0 < y := z.im_pos
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  set A := T / (2 * d * y)
  set Rmax := (T + 1 + d * A ^ 2) / (d * y ^ 2)
  set M := Rmax * |x| + A
  -- the bounds on `r` and `c`
  have hbound : ∀ δ : MukaiVector ℤ, IsRoot d δ → 0 < δ.r →
      ‖charge (d : ℂ) z (δ.toReal.map ofRealHom)‖ ≤ T →
      (δ.r : ℝ) ≤ Rmax ∧ |(δ.c : ℝ)| ≤ M := by
    intro δ hδ hr hT
    have hroot : (δ.r : ℝ) * δ.s = d * δ.c ^ 2 + 1 := by
      have := isRoot_toReal.mpr hδ
      simp only [IsRoot, pairing, toReal_r, toReal_c, toReal_s] at this
      linarith
    have hr1 : (1 : ℝ) ≤ δ.r := by exact_mod_cast hr
    set Z := charge (d : ℂ) z (δ.toReal.map ofRealHom)
    have hZre : Z.re = 2 * d * δ.c * x - δ.s - d * δ.r * (x ^ 2 - y ^ 2) := by
      simp only [Z, charge, map_r, map_c, map_s, ofRealHom_eq_coe]
      simp [sq, x, y]
    have hZim : Z.im = 2 * d * y * (δ.c - δ.r * x) := by
      simp only [Z, charge, map_r, map_c, map_s, ofRealHom_eq_coe]
      simp [sq, x, y]
      ring
    have hre : Z.re ≤ T := (Complex.re_le_norm Z).trans hT
    have him : |Z.im| ≤ T := (Complex.abs_im_le_norm Z).trans hT
    have hcA : |(δ.c : ℝ) - δ.r * x| ≤ A := by
      rw [hZim, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * d * y)] at him
      rw [le_div_iff₀ (by positivity)]
      linarith
    have hcA2 : ((δ.c : ℝ) - δ.r * x) ^ 2 ≤ A ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hcA 2
    -- `r Re Z = d r² y² - 1 - d (c - r x)²`
    have hkey : (δ.r : ℝ) * Z.re = d * δ.r ^ 2 * y ^ 2 - 1 - d * ((δ.c : ℝ) - δ.r * x) ^ 2 := by
      rw [hZre]
      linear_combination (-1 : ℝ) * hroot
    have hrR : (δ.r : ℝ) ≤ Rmax := by
      rw [le_div_iff₀ (by positivity)]
      have h1 : (δ.r : ℝ) * Z.re ≤ δ.r * T := mul_le_mul_of_nonneg_left hre (by linarith)
      have hT0 : 0 ≤ T := (norm_nonneg _).trans hT
      have h2 : d * (δ.r : ℝ) ^ 2 * y ^ 2 ≤ δ.r * (T + 1 + d * A ^ 2) := by
        nlinarith [mul_le_mul_of_nonneg_left hcA2 hd'.le,
          mul_nonneg (sub_nonneg.2 hr1) (by positivity : (0 : ℝ) ≤ d * A ^ 2)]
      have h3 : d * (δ.r : ℝ) * y ^ 2 ≤ T + 1 + d * A ^ 2 := by
        have hr0 : (0 : ℝ) < δ.r := by linarith
        nlinarith
      nlinarith
    refine ⟨hrR, ?_⟩
    have hrx : |(δ.r : ℝ) * x| ≤ Rmax * |x| := by
      rw [abs_mul, abs_of_pos (by linarith : (0 : ℝ) < δ.r)]
      exact mul_le_mul_of_nonneg_right hrR (abs_nonneg _)
    calc |(δ.c : ℝ)| = |((δ.c : ℝ) - δ.r * x) + δ.r * x| := by ring_nf
      _ ≤ |(δ.c : ℝ) - δ.r * x| + |(δ.r : ℝ) * x| := abs_add_le _ _
      _ ≤ M := by simp only [M]; linarith
  -- an injection into a finite box
  have hbox : ((Set.Icc 1 ⌈Rmax⌉ ×ˢ Set.Icc (-⌈M⌉) ⌈M⌉) : Set (ℤ × ℤ)).Finite :=
    (Set.finite_Icc _ _).prod (Set.finite_Icc _ _)
  refine Set.Finite.of_finite_image (f := fun δ : MukaiVector ℤ ↦ (δ.r, δ.c))
    (hbox.subset ?_) ?_
  · rintro _ ⟨δ, ⟨hδ, hr, hT⟩, rfl⟩
    obtain ⟨hrR, hcM⟩ := hbound δ hδ hr hT
    refine ⟨⟨hr, ?_⟩, ?_, ?_⟩
    · exact_mod_cast hrR.trans (Int.le_ceil Rmax)
    · have := (abs_le.1 hcM).1
      have h2 := Int.le_ceil M
      have : -(⌈M⌉ : ℝ) ≤ δ.c := by linarith
      exact_mod_cast this
    · have := (abs_le.1 hcM).2
      have h2 := Int.le_ceil M
      have : (δ.c : ℝ) ≤ ⌈M⌉ := by linarith
      exact_mod_cast this
  · rintro δ ⟨hδ, hr, -⟩ δ' ⟨hδ', hr', -⟩ heq
    simp only [Prod.mk.injEq] at heq
    obtain ⟨h1, h2⟩ := heq
    have hs1 : δ.r * δ.s = d * δ.c ^ 2 + 1 := by
      have := hδ; simp only [IsRoot, pairing] at this; linarith
    have hs2 : δ'.r * δ'.s = d * δ'.c ^ 2 + 1 := by
      have := hδ'; simp only [IsRoot, pairing] at this; linarith
    have hs : δ.s = δ'.s := by
      rw [h1, h2] at hs1
      exact mul_left_cancel₀ hr'.ne' (hs1.trans hs2.symm)
    cases δ; cases δ'
    simp_all

end AlgebraicGeometry.K3.PicardRankOne
