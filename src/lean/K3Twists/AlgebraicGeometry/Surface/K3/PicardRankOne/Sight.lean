/-
Copyright (c) 2026 Chris Dare. All rights reserved.
Released under the MIT license.
-/
import K3Twists.AlgebraicGeometry.Surface.K3.PicardRankOne.ChargeSinh
import K3Twists.AlgebraicGeometry.Surface.K3.PicardRankOne.Visibility
import K3Twists.Analysis.Complex.UpperHalfPlane.SightDirection

/-!
# Holes, sight lines and wall lines of the rank-one period plane

Let `X` be a K3 surface with `Pic X = ℤH`, `H² = 2d > 0`, classes `v = (r, c, s)` and the
central charge `Z_z(v) = 2dcz - s - drz²` at a point `z = u + ia` of the upper half-plane. A root
`δ` of positive rank has its hole `h = c/r + i/(r√d)`, and `θ_z(w)` is the direction at `z` of the
geodesic towards `w` (`UpperHalfPlane.sightDirection`). This file proves from Mathlib alone:

## Holes

* `re_hole`, `im_hole_le`: `Re h = c/r`, and `Im h ≤ 1/√d` for an integral root;
* `eq_of_re_hole_eq`: two integral roots of positive rank whose holes have the same real part are
  equal, so each vertical line contains at most one hole;
* `charge_eq_of_isIsotropic`: an isotropic class of nonzero rank has `Z_z(v) = -dr(z - c/r)²`,
  so its charge vanishes only at the cusp `c/r`;
* `c_eq_zero_of_isIsotropic`: an integral isotropic class of rank zero is a multiple of the
  class `(0, 0, 1)` of a point.

## Sight lines

* `charge_eq_sinh_mul_sightDirection`: for a root of positive rank with hole `h ≠ z`,
  `Z_z(δ) = 2a√d sinh d(z, h) · i θ_z(h)`: the argument of the charge is `θ_z(h) + π/2`;
* `charge_eq_mul_sightDirection_of_isIsotropic`: for an isotropic class of positive rank with
  cusp `ξ = c/r`, `Z_z(v) = dr|z - ξ|² · i θ_z(ξ)`;
* `charge_point`: `Z_z(0, 0, 1) = -1 = i · i`, and `i` is the direction towards the cusp `∞`
  (`UpperHalfPlane.sightDirection_of_re_eq`).

## Wall lines

* `wallLine d v w p = d(cr' - c'r)t + (rs' - r's)u + (sc' - s'c)` at the point `p = (u, t)` of
  the chart `z ↦ (Re z, |z|²)`;
* `realCollinear_iff_wallLine_eq_zero`: above the parabola, `Z_p(v)` and `Z_p(w)` lie on one real
  line through `0` exactly when `wallLine d v w p = 0`;
* `exists_eq_smul_of_wallLine_coeff_eq_zero`: the three coefficients vanish only for
  proportional classes;
* `wallLine_toModel_left`, `wallLine_toModel_right`, `wallLine_eq_of_r_eq_zero_of_c_eq_zero`: the
  line passes through the chart points `(c/r, s/(dr))` of the two classes of nonzero rank (a hole
  or a cusp on the parabola), and it is vertical, through the cusp `∞`, when one of them is a
  multiple of `(0, 0, 1)`;
* `wallLine_toModel_mul_r`: `r(f) · wallLine d v w (toModel f) = wallDet f v w`, a determinant of
  the three classes.

The chart takes geodesics to straight lines (`UpperHalfPlane.dist_add_dist_eq_iff`), so the wall
line is the geodesic through the two ends.

When `v` and `w` both have rank zero the coefficients of `t` and `u` vanish and the locus is empty:
the "line" is the line at infinity of the chart.
-/

noncomputable section

namespace AlgebraicGeometry.K3.PicardRankOne

open Complex UpperHalfPlane MukaiVector
open scoped ComplexConjugate

/-! ### Holes -/

section Holes

variable {d : ℝ}

/-- The real part of the hole of a root of nonzero rank is its slope `c/r`. -/
lemma re_hole (hd : 0 < d) {v : MukaiVector ℝ} (hv : IsRoot d v) (hr : v.r ≠ 0) :
    (hole d v).re = v.c / v.r := by
  simpa [projectiveModel] using congrArg Prod.fst (projectiveModel_hole hd hv hr)

/-- **No hole lies above `1/√d`.** The hole of an integral root of positive rank has imaginary
part `1/(r√d) ≤ 1/√d`. -/
theorem im_hole_le {d : ℤ} (hd : 0 < d) {δ : MukaiVector ℤ} (hδ : IsRoot d δ) (hr : 0 < δ.r) :
    (hole d δ.toReal).im ≤ 1 / √(d : ℝ) := by
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  rw [im_hole hd' (isRoot_toReal.2 hδ) (by simpa using hr)]
  have hs : 0 < √(d : ℝ) := Real.sqrt_pos.2 hd'
  have hr1 : (1 : ℝ) ≤ δ.r := by exact_mod_cast hr
  apply one_div_le_one_div_of_le hs
  simp only [toReal_r]
  nlinarith

/-- **Each vertical line contains at most one hole.** Two integral roots of positive rank whose
holes have the same real part are equal. -/
theorem eq_of_re_hole_eq {d : ℤ} (hd : 0 < d) {δ δ' : MukaiVector ℤ} (hδ : IsRoot d δ)
    (hδ' : IsRoot d δ') (hr : 0 < δ.r) (hr' : 0 < δ'.r)
    (h : (hole d δ.toReal).re = (hole d δ'.toReal).re) : δ = δ' := by
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  rw [re_hole hd' (isRoot_toReal.2 hδ) (by simpa using hr.ne'),
    re_hole hd' (isRoot_toReal.2 hδ') (by simpa using hr'.ne')] at h
  simp only [toReal_c, toReal_r] at h
  have hr0 : (δ.r : ℝ) ≠ 0 := by exact_mod_cast hr.ne'
  have hr0' : (δ'.r : ℝ) ≠ 0 := by exact_mod_cast hr'.ne'
  rw [div_eq_div_iff hr0 hr0'] at h
  have hcross : δ.c * δ'.r = δ'.c * δ.r := by exact_mod_cast h
  have hrr : δ.r = δ'.r :=
    rank_eq_of_slope_eq hδ hr hr' (isCoprime_r_c hδ').symm hcross
  have hcc : δ.c = δ'.c := by
    rw [hrr] at hcross
    exact mul_right_cancel₀ hr'.ne' hcross
  exact injOn_rank_c d ⟨hδ, hr⟩ ⟨hδ', hr'⟩ (Prod.ext hrr hcc)

/-- **The charge of an isotropic class.** An isotropic class of nonzero rank has
`Z_z(v) = -dr(z - c/r)²`; it vanishes only at its cusp `c/r` on the real line. -/
theorem charge_eq_of_isIsotropic {v : MukaiVector ℝ} (hv : IsIsotropic d v)
    (hr : v.r ≠ 0) (z : ℂ) :
    charge d z (v.map ofRealHom) = -((d : ℂ) * v.r) * (z - ((v.c / v.r : ℝ) : ℂ)) ^ 2 := by
  have hrs : v.r * v.s = d * v.c ^ 2 := by
    unfold IsIsotropic pairing at hv
    linear_combination -hv / 2
  have hrs' : (v.r : ℂ) * v.s = d * v.c ^ 2 := by exact_mod_cast hrs
  have hrC : (v.r : ℂ) ≠ 0 := by exact_mod_cast hr
  simp only [charge, map_r, map_c, map_s, ofRealHom_eq_coe]
  push_cast
  field_simp
  linear_combination (-1 : ℂ) * hrs'

/-- An integral isotropic class of rank zero has `c = 0`: it is `s · (0, 0, 1)`. -/
theorem c_eq_zero_of_isIsotropic {d : ℤ} (hd : d ≠ 0) {v : MukaiVector ℤ}
    (hv : IsIsotropic d v) (hr : v.r = 0) : v.c = 0 := by
  unfold IsIsotropic pairing at hv
  rw [hr] at hv
  have : 2 * d * (v.c * v.c) = 0 := by linear_combination hv
  rcases mul_eq_zero.1 this with h | h
  · exact absurd h (mul_ne_zero two_ne_zero hd)
  · exact mul_self_eq_zero.1 h

/-- The primitive isotropic classes of rank zero are exactly the point class and its negative. -/
theorem primitive_iff_eq_point_or_neg {d : ℤ} (hd : d ≠ 0) {v : MukaiVector ℤ}
    (hv : IsIsotropic d v) (hr : v.r = 0) :
    (∀ (n : ℤ) (u : MukaiVector ℤ), v = n • u → n = 1 ∨ n = -1) ↔
      v = point ∨ v = -point := by
  constructor
  · intro hprim
    have hc := c_eq_zero_of_isIsotropic hd hv hr
    have h : v = v.s • point := MukaiVector.ext (by simp [point, hr]) (by simp [point, hc])
      (by simp [point])
    rcases hprim _ _ h with hs | hs
    · left
      simpa [hs] using h
    · right
      simpa [hs] using h
  · intro h n u he
    apply Int.isUnit_iff.mp
    apply isUnit_of_dvd_one
    have hs := congrArg MukaiVector.s he
    rcases h with rfl | rfl
    · exact ⟨u.s, by simpa [point] using hs⟩
    · refine ⟨-u.s, ?_⟩
      simpa [point] using congrArg Neg.neg hs

end Holes

/-! ### Sight lines -/

section Sight

variable {d : ℝ}

/-- **The charge of a root along its sight line.** For a root of positive rank with hole `h ≠ z`,
`Z_z(δ) = 2 Im(z) √d sinh d(z, h) · i θ_z(h)`, with `θ_z(h)` the direction at `z` of the geodesic
towards `h`. -/
theorem charge_eq_sinh_mul_sightDirection (hd : 0 < d) {v : MukaiVector ℝ} (hv : IsRoot d v)
    (hr : 0 < v.r) (z : ℍ) :
    charge d z (v.map ofRealHom) =
      ((2 * z.im * √d * Real.sinh (dist z (hole d v)) : ℝ) : ℂ) *
        (Complex.I * sightDirection z (hole d v)) := by
  rw [← norm_charge_eq_sinh hd hv hr, charge_eq_neg_mul_sub_hole hd hv hr.ne']
  have e := neg_sub_mul_sub_conj_eq z (w := (hole d v : ℂ)) (hole d v).im_pos.le
  set X := ((z : ℂ) - hole d v) * ((z : ℂ) - conj (hole d v : ℂ))
  have hdr : 0 ≤ d * v.r := by positivity
  have hn : ‖-((d : ℂ) * v.r) * ((z : ℂ) - hole d v) * ((z : ℂ) - conj (hole d v : ℂ))‖ =
      d * v.r * ‖X‖ := by
    rw [mul_assoc, norm_mul, norm_neg]
    congr 1
    rw [← ofReal_mul, norm_real, Real.norm_of_nonneg hdr]
  rw [hn, mul_assoc, show -((d : ℂ) * v.r) * X = ((d * v.r : ℝ) : ℂ) * -X by push_cast; ring, e]
  push_cast
  ring

/-- **The charge of an isotropic class along its sight line.** For an isotropic class of positive
rank with cusp `ξ = c/r`, `Z_z(v) = dr|z - ξ|² · i θ_z(ξ)`. -/
theorem charge_eq_mul_sightDirection_of_isIsotropic {v : MukaiVector ℝ}
    (hv : IsIsotropic d v) (hr : 0 < v.r) (z : ℍ) :
    charge d z (v.map ofRealHom) =
      ((d * v.r * ‖(z : ℂ) - ((v.c / v.r : ℝ) : ℂ)‖ ^ 2 : ℝ) : ℂ) *
        (Complex.I * sightDirection z ((v.c / v.r : ℝ) : ℂ)) := by
  rw [charge_eq_of_isIsotropic hv hr.ne']
  set ξ : ℂ := ((v.c / v.r : ℝ) : ℂ)
  have hξ : conj ξ = ξ := conj_ofReal _
  have e := neg_sub_mul_sub_conj_eq z (w := ξ) (by simp [ξ])
  rw [hξ, norm_mul] at e
  rw [sq, show -((d : ℂ) * v.r) * (((z : ℂ) - ξ) * ((z : ℂ) - ξ)) =
    ((d * v.r : ℝ) : ℂ) * -(((z : ℂ) - ξ) * ((z : ℂ) - ξ)) by push_cast; ring, e]
  push_cast
  ring

/-- The charge of a point is `-1 = i · i`, `i` being the direction towards the cusp `∞`. -/
theorem charge_point_eq_I_mul_I (z : ℂ) :
    charge d z MukaiVector.point = Complex.I * Complex.I := by
  rw [charge_point, I_mul_I]

end Sight

/-! ### Wall lines -/

section WallLines

variable {d : ℝ}

/-- The wall line of two classes `v = (r, c, s)` and `w = (r', c', s')` at the point `p = (u, t)`
of the chart: `d(cr' - c'r)t + (rs' - r's)u + (sc' - s'c)`. -/
def wallLine (d : ℝ) (v w : MukaiVector ℝ) (p : ℝ × ℝ) : ℝ :=
  d * (v.c * w.r - w.c * v.r) * p.2 + (v.r * w.s - w.r * v.s) * p.1 + (v.s * w.c - w.s * v.c)

/-- The wall line is the form of `wallLine_eq_neg_det`. -/
lemma wallLine_eq (d : ℝ) (v w : MukaiVector ℝ) (p : ℝ × ℝ) :
    wallLine d v w p = (v.c - v.r * p.1) * (d * w.r * p.2 - w.s) -
      (w.c - w.r * p.1) * (d * v.r * p.2 - v.s) := by
  unfold wallLine
  ring

/-- `Im(Z_p(v) · conj Z_p(w)) = 2d√(t - u²) · wallLine d v w p`. -/
theorem im_modelCharge_mul_conj_eq_wallLine (d : ℝ) {p : ℝ × ℝ} (hp : p.1 ^ 2 ≤ p.2)
    (v w : MukaiVector ℝ) :
    (modelCharge d p v * conj (modelCharge d p w)).im =
      2 * d * Real.sqrt (p.2 - p.1 ^ 2) * wallLine d v w p := by
  rw [im_modelCharge_mul_conj d hp, wallLine_eq]

/-- Two complex numbers lie on one real line through `0` exactly when `Im(x ȳ) = 0`. -/
theorem exists_real_dependence_iff (x y : ℂ) :
    (∃ a b : ℝ, (a ≠ 0 ∨ b ≠ 0) ∧ (a : ℂ) * x = b * y) ↔ (x * conj y).im = 0 := by
  constructor
  · rintro ⟨a, b, hab, h⟩
    rcases hab with ha | hb
    · have hx : x = ((b / a : ℝ) : ℂ) * y := by
        have ha' : (a : ℂ) ≠ 0 := by exact_mod_cast ha
        push_cast
        field_simp
        linear_combination h
      rw [hx, mul_assoc, mul_conj]
      simp [← ofReal_mul, -ofReal_div]
    · rcases eq_or_ne a 0 with rfl | ha
      · have hb' : (b : ℂ) ≠ 0 := by exact_mod_cast hb
        have : y = 0 := by
          simpa [hb'] using h.symm
        simp [this]
      · have hx : x = ((b / a : ℝ) : ℂ) * y := by
          have ha' : (a : ℂ) ≠ 0 := by exact_mod_cast ha
          push_cast
          field_simp
          linear_combination h
        rw [hx, mul_assoc, mul_conj]
        simp [← ofReal_mul, -ofReal_div]
  · intro h
    rcases eq_or_ne y 0 with rfl | hy
    · exact ⟨0, 1, Or.inr one_ne_zero, by simp⟩
    refine ⟨Complex.normSq y, (x * conj y).re, Or.inl (normSq_pos.2 hy).ne', ?_⟩
    have hxy : x * conj y = ((x * conj y).re : ℂ) := by
      apply Complex.ext <;> simp [h]
    rw [← hxy, mul_assoc, mul_comm (conj y) y, mul_conj]
    ring

/-- **The wall line.** Above the parabola, the charges `Z_p(v)` and `Z_p(w)` lie on one real line
through `0` exactly when `p` lies on the wall line
`d(cr' - c'r)t + (rs' - r's)u + (sc' - s'c) = 0`. -/
theorem realCollinear_iff_wallLine_eq_zero (hd : d ≠ 0) {p : ℝ × ℝ} (hp : p.1 ^ 2 < p.2)
    (v w : MukaiVector ℝ) :
    (∃ a b : ℝ, (a ≠ 0 ∨ b ≠ 0) ∧ (a : ℂ) * modelCharge d p v = b * modelCharge d p w) ↔
      wallLine d v w p = 0 := by
  rw [exists_real_dependence_iff, im_modelCharge_mul_conj_eq_wallLine d hp.le]
  have ha : 0 < Real.sqrt (p.2 - p.1 ^ 2) := Real.sqrt_pos.2 (sub_pos.2 hp)
  have : 2 * d * Real.sqrt (p.2 - p.1 ^ 2) ≠ 0 := mul_ne_zero (mul_ne_zero two_ne_zero hd) ha.ne'
  rw [mul_eq_zero, or_iff_right this]

/-- The wall equation has no solution even in the full affine chart precisely for independent
rank-zero classes. In this case its left-hand side is a nonzero constant. -/
theorem forall_wallLine_ne_zero_iff (hd : d ≠ 0) (v w : MukaiVector ℝ) :
    (∀ p, wallLine d v w p ≠ 0) ↔
      v.r = 0 ∧ w.r = 0 ∧ v.s * w.c - w.s * v.c ≠ 0 := by
  set A := v.c * w.r - w.c * v.r
  set B := v.r * w.s - w.r * v.s
  set C := v.s * w.c - w.s * v.c
  constructor
  · intro h
    have hC : C ≠ 0 := by simpa [wallLine, C] using h (0, 0)
    have hA : A = 0 := by
      by_contra ha
      apply h (0, -C / (d * A))
      change d * A * (-C / (d * A)) + B * 0 + C = 0
      field_simp
      ring
    have hB : B = 0 := by
      by_contra hb
      apply h (-C / B, 0)
      change d * A * 0 + B * (-C / B) + C = 0
      field_simp
      ring
    refine ⟨(mul_eq_zero.mp ?_).resolve_right hC, (mul_eq_zero.mp ?_).resolve_right hC, hC⟩
    · dsimp [A, B, C] at *
      linear_combination -v.s * hA - v.c * hB
    · dsimp [A, B, C] at *
      linear_combination -w.s * hA - w.c * hB
  · rintro ⟨hv, hw, hC⟩ p
    simpa [wallLine, hv, hw, C] using hC

/-- The wall meets the open half-plane exactly when its vertical line exists, its equation is
identically zero, or its nonvertical line cuts the parabola in two points. -/
theorem exists_wallLine_eq_zero_in_chart_iff (d : ℝ) (v w : MukaiVector ℝ) :
    (∃ p : ℝ × ℝ, p.1 ^ 2 < p.2 ∧ wallLine d v w p = 0) ↔
      let A := d * (v.c * w.r - w.c * v.r)
      let B := v.r * w.s - w.r * v.s
      let C := v.s * w.c - w.s * v.c
      if A = 0 then B ≠ 0 ∨ C = 0 else 4 * A * C < B ^ 2 := by
  dsimp only
  set A := d * (v.c * w.r - w.c * v.r)
  set B := v.r * w.s - w.r * v.s
  set C := v.s * w.c - w.s * v.c
  change (∃ p : ℝ × ℝ, p.1 ^ 2 < p.2 ∧ A * p.2 + B * p.1 + C = 0) ↔ _
  split_ifs with hA
  · rw [hA]
    rcases eq_or_ne B 0 with hB | hB
    · simp only [hB, zero_mul, add_zero, zero_add, ne_self_iff_false, false_or]
      exact ⟨fun ⟨_, _, h⟩ => h, fun hc => ⟨(0, 1), by norm_num, hc⟩⟩
    · refine ⟨fun _ => Or.inl hB, fun _ => ?_⟩
      refine ⟨(-C / B, (-C / B) ^ 2 + 1), by dsimp; linarith, ?_⟩
      dsimp
      field_simp
      ring
  · constructor
    · rintro ⟨⟨u, t⟩, hp, h⟩
      change u ^ 2 < t at hp
      change A * t + B * u + C = 0 at h
      have hpos := mul_pos (sq_pos_of_ne_zero hA) (sub_pos.mpr hp)
      nlinarith [sq_nonneg (2 * A * u + B), show A * (A * t + B * u + C) = 0 by rw [h, mul_zero]]
    · intro hdisc
      set u := -B / (2 * A)
      set t := -(B * u + C) / A
      have hwall : A * t + B * u + C = 0 := by dsimp [t]; field_simp; ring
      refine ⟨(u, t), ?_, hwall⟩
      change u ^ 2 < t
      apply (mul_lt_mul_iff_of_pos_left (sq_pos_of_ne_zero hA)).mp
      have hu : 2 * A * u = -B := by dsimp [u]; field_simp
      nlinarith [show A * (A * t + B * u + C) = 0 by rw [hwall, mul_zero],
        show (2 * A * u + B) ^ 2 = 0 by rw [hu]; ring]

/-- If the three coefficients `cr' - c'r`, `rs' - r's`, `sc' - s'c`
vanish and `v ≠ 0`, then `w` is a multiple of `v`. -/
theorem exists_eq_smul_of_wallLine_coeff_eq_zero {K : Type*} [Field K] {v w : MukaiVector K}
    (hv : v ≠ 0) (h1 : v.c * w.r - w.c * v.r = 0) (h2 : v.r * w.s - w.r * v.s = 0)
    (h3 : v.s * w.c - w.s * v.c = 0) : ∃ a : K, w = a • v := by
  by_cases hr : v.r ≠ 0
  · refine ⟨w.r / v.r, ?_⟩
    ext <;> simp <;> field_simp
    · linear_combination -h1
    · linear_combination h2
  by_cases hc : v.c ≠ 0
  · push Not at hr
    refine ⟨w.c / v.c, ?_⟩
    ext <;> simp [hr] <;> (try field_simp)
    · simpa [hr, hc] using h1
    · linear_combination -h3
  by_cases hs : v.s ≠ 0
  · push Not at hr hc
    refine ⟨w.s / v.s, ?_⟩
    ext <;> simp [hr, hc]
    · simpa [hr, hs] using h2
    · simpa [hc, hs] using h3
    · field_simp
  push Not at hr hc hs
  exact absurd (MukaiVector.ext hr hc hs) hv

/-- The wall line passes through the chart point of `v` when `r(v) ≠ 0`. -/
theorem wallLine_toModel_left (hd : d ≠ 0) {v : MukaiVector ℝ} (hr : v.r ≠ 0)
    (w : MukaiVector ℝ) : wallLine d v w (toModel d v) = 0 := by
  unfold wallLine
  simp only [toModel_fst, toModel_snd]
  field_simp
  ring

/-- The wall line passes through the chart point of `w` when `r(w) ≠ 0`. -/
theorem wallLine_toModel_right (hd : d ≠ 0) (v : MukaiVector ℝ) {w : MukaiVector ℝ}
    (hr : w.r ≠ 0) : wallLine d v w (toModel d w) = 0 := by
  unfold wallLine
  simp only [toModel_fst, toModel_snd]
  field_simp
  ring

/-- **The end at infinity.** If `v` is a multiple of `(0, 0, 1)`, the wall line does not depend
on `t`: it is the vertical line `-r's u + s c' = 0` through the cusp `∞`. -/
theorem wallLine_eq_of_r_eq_zero_of_c_eq_zero {v : MukaiVector ℝ} (hr : v.r = 0) (hc : v.c = 0)
    (w : MukaiVector ℝ) (p : ℝ × ℝ) :
    wallLine d v w p = -(w.r * v.s) * p.1 + v.s * w.c := by
  unfold wallLine
  rw [hr, hc]
  ring

/-- The determinant of three classes which the wall line of `v` and `w` evaluates at the chart
point of `f`: `(cr' - c'r)s_f + (rs' - r's)c_f + (sc' - s'c)r_f`. -/
def wallDet {R : Type*} [CommRing R] (f v w : MukaiVector R) : R :=
  (v.c * w.r - w.c * v.r) * f.s + (v.r * w.s - w.r * v.s) * f.c + (v.s * w.c - w.s * v.c) * f.r

/-- `r(f) · wallLine d v w (toModel f) = wallDet f v w`. -/
theorem wallLine_toModel_mul_r (hd : d ≠ 0) {f : MukaiVector ℝ} (hr : f.r ≠ 0)
    (v w : MukaiVector ℝ) : wallLine d v w (toModel d f) * f.r = wallDet f v w := by
  unfold wallLine wallDet
  simp only [toModel_fst, toModel_snd]
  field_simp

/-- `wallDet` vanishes when `f` is a combination of `v` and `w`. -/
theorem wallDet_smul_add_smul {R : Type*} [CommRing R] (a b : R) (v w : MukaiVector R) :
    wallDet (a • v + b • w) v w = 0 := by
  unfold wallDet
  simp only [add_r, add_c, add_s, smul_r, smul_c, smul_s]
  ring

lemma wallDet_map {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    (f v w : MukaiVector R) : wallDet (f.map φ) (v.map φ) (w.map φ) = φ (wallDet f v w) := by
  simp [wallDet, map]

end WallLines

end AlgebraicGeometry.K3.PicardRankOne
