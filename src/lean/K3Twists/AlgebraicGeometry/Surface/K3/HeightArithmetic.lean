/-
Copyright (c) 2026 Chris Dare. All rights reserved.
Released under the MIT license.
-/
import K3Twists.LinearAlgebra.Lattice.Mukai.PicardRankOne
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.LinearCombination

/-!
# The arithmetic of heights at large volume

Stability of a fixed sheaf or rigid object for `σ_{bH, tH}` above a height `a = dt² > a_E` comes
down, after the sheaf theory, to a few real inequalities. This file proves them. Throughout,
`H² = 2d` with `d > 0`; for a class `(r, cH, s)` and real `b`,

  `δ_b = 2d(c - rb)`,   `ς_b = s - 2dbc + db²r`.

* `HeightArithmetic.shift_identity`: for every class of rank `ρ` and `h = ν - b`,
  `(ς_b - aρ) - hδ_b = ς_ν - ρ(a + dh²)`, the identity behind the stability of pure
  one-dimensional sheaves and behind the concentric walls of a class of rank zero.
* `HeightArithmetic.add_sq_le_of_le_of_le`: from `ρ(a - 1) ≤ d(u² - h²)`, `ρ(a - 1) ≤ d(w² - h²)`
  and `0 ≤ u, w` with `u + w ≤ c`, `ρ(a - 1) + dh² ≤ dc²/4`; the constant `1/4` is attained at
  `u = w = c/2`.
* `HeightArithmetic.pi_expansion`: with `Π(ρ, x, y) = ρ(x - y)(a + dxy) - x/ρ`,
  `x(aρ - dρy² - 1/ρ) - ρy(a - dx² - e/r²) = Π + ρye/r²`.
* `HeightArithmetic.mul_div_lt_pi`: the claim `Π(ρ, x, y) > xe/r` above the height
  `a > max(2 + 2e/r, M²(r + e)²/(2d))`, given the integrality input `ρ(x - y) ≥ 1/(Mr)` when
  `y > x/2` (slopes in `ℤ/(Mρ)` and `ℤ/(Mr)`).
* `HeightArithmetic.lt_of_add_sq_div_four_lt`: if `a > 1 + d(x + z)²/4` and `ε, ε' ≤ 1`, then
  `a > dxz + (xε' + zε)/(x + z)`, the phase inequality between two stable bundles of slopes on both
  sides of `b`.
* `MukaiVector.neg_pairing_of_isRoot`: for roots `(r, c, s)`, `(r', c', s')` of Picard rank one
  with `rr' ≠ 0`, `χ(S', S) = -⟨v, v'⟩ = (d/(rr'))(rc' - r'c)² + r/r' + r'/r`.
* `PeriodForm.quadForm_eq_smul_of_vanishing`: for `e ≠ 0`, the quadratic forms in `(r, c, s)` that
  vanish on every `(1, n, en² + 1)` are the multiples of `ec² + r² - rs`.
-/

namespace HeightArithmetic

/-- **The shift identity.** For a class `(ρ, c, s)`, `h = ν - b`:
`(ς_b - aρ) - hδ_b = ς_ν - ρ(a + dh²)`. -/
theorem shift_identity (d a b ν ρ c s : ℝ) :
    (s - 2 * d * b * c + d * b ^ 2 * ρ - a * ρ) - (ν - b) * (2 * d * (c - ρ * b)) =
      (s - 2 * d * ν * c + d * ν ^ 2 * ρ) - ρ * (a + d * (ν - b) ^ 2) := by
  ring

/-- **Subobjects of a pure one-dimensional sheaf.** If `0 ≤ d`, `0 ≤ u`, `0 ≤ w`, `u + w ≤ c`,
`X ≤ d(u² - h²)` and `X ≤ d(w² - h²)` for `X = ρ(a - 1)`, then `X + dh² ≤ dc²/4`. -/
theorem add_sq_le_of_le_of_le {d X h u w c : ℝ} (hd : 0 ≤ d) (hu : 0 ≤ u) (hw : 0 ≤ w)
    (huw : u + w ≤ c) (h1 : X ≤ d * (u ^ 2 - h ^ 2)) (h2 : X ≤ d * (w ^ 2 - h ^ 2)) :
    X + d * h ^ 2 ≤ d * c ^ 2 / 4 := by
  have hc : (u + w) ^ 2 ≤ c ^ 2 := pow_le_pow_left₀ (by linarith) huw 2
  have key : X + d * h ^ 2 ≤ d * (u * w) := by
    rcases le_total u w with h | h
    · nlinarith [mul_le_mul_of_nonneg_left h hu]
    · nlinarith [mul_le_mul_of_nonneg_left h hw]
  nlinarith [sq_nonneg (u - w)]

/-- The constant `1/4` is attained: `u = w = c/2`, `h = 0`, `X = dc²/4`. -/
theorem add_sq_le_of_le_of_le_sharp (d c : ℝ) :
    d * c ^ 2 / 4 ≤ d * ((c / 2) ^ 2 - 0 ^ 2) ∧ d * c ^ 2 / 4 + d * 0 ^ 2 = d * c ^ 2 / 4 :=
  ⟨le_of_eq (by ring), by ring⟩

/-- `Π(ρ, x, y) = ρ(x - y)(a + dxy) - x/ρ`. -/
noncomputable def pi (a d ρ x y : ℝ) : ℝ := ρ * (x - y) * (a + d * x * y) - x / ρ

/-- **The expansion of the phase comparison.**
`x(aρ - dρy² - 1/ρ) - ρy(a - dx² - e/r²) = Π(ρ, x, y) + ρye/r²`. -/
theorem pi_expansion (a d ρ x y e r : ℝ) :
    x * (a * ρ - d * ρ * y ^ 2 - 1 / ρ) - ρ * y * (a - d * x ^ 2 - e / r ^ 2) =
      pi a d ρ x y + ρ * y * e / r ^ 2 := by
  unfold pi
  ring

/-- **The claim on `Π` above the height.** Let `d, r, M > 0`, `e ≥ 0`, `ρ ≥ 1`, `0 ≤ y < x`,
`a > 2 + 2e/r` and `a > M²(r + e)²/(2d)`, and suppose `ρ(x - y) ≥ 1/(Mr)` when `y > x/2`. Then
`Π(ρ, x, y) > xe/r`. -/
theorem mul_div_lt_pi {a d r e M ρ x y : ℝ} (hd : 0 < d) (hr : 0 < r) (he : 0 ≤ e) (hM : 0 < M)
    (hρ : 1 ≤ ρ) (hx : 0 < x) (hy : 0 ≤ y) (hyx : y < x) (ha1 : 2 + 2 * e / r < a)
    (ha2 : M ^ 2 * (r + e) ^ 2 / (2 * d) < a) (hint : x / 2 < y → 1 / (M * r) ≤ ρ * (x - y)) :
    x * e / r < pi a d ρ x y := by
  unfold pi
  have hρ0 : 0 < ρ := by linarith
  have hxρ : x / ρ ≤ x := div_le_self hx.le hρ
  have ha0 : 0 < a := by
    have : 0 ≤ 2 * e / r := by positivity
    linarith
  rcases le_or_gt y (x / 2) with hy2 | hy2
  · -- `y ≤ x/2`: `Π ≥ x(a/2 - 1)`
    have h1 : ρ * (x / 2) * a ≤ ρ * (x - y) * (a + d * x * y) := by
      have : x / 2 ≤ x - y := by linarith
      have h2 : a ≤ a + d * x * y := by have := mul_nonneg (mul_nonneg hd.le hx.le) hy; linarith
      calc ρ * (x / 2) * a ≤ ρ * (x - y) * a := by gcongr
        _ ≤ ρ * (x - y) * (a + d * x * y) := by gcongr
    have h3 : x / 2 * a ≤ ρ * (x / 2) * a := by
      have : 0 ≤ x / 2 * a := by positivity
      nlinarith
    have h4 : x * e / r < x * (a / 2 - 1) := by
      rw [mul_div_assoc]
      refine mul_lt_mul_of_pos_left ?_ hx
      have : 2 * e / r = 2 * (e / r) := by ring
      linarith
    nlinarith
  · -- `y > x/2`: `Π ≥ (a + dx²/2)/(Mr) - x`, and the quadratic `dx² - 2M(r + e)x + 2a` is positive
    have hint' := hint hy2
    have hMr : 0 < M * r := mul_pos hM hr
    have h1 : (a + d * x ^ 2 / 2) / (M * r) ≤ ρ * (x - y) * (a + d * x * y) := by
      have h2 : a + d * x ^ 2 / 2 ≤ a + d * x * y := by
        nlinarith [mul_lt_mul_of_pos_left hy2 (mul_pos hd hx)]
      have h3 : 0 ≤ a + d * x ^ 2 / 2 := by positivity
      calc (a + d * x ^ 2 / 2) / (M * r) = 1 / (M * r) * (a + d * x ^ 2 / 2) := by ring
        _ ≤ ρ * (x - y) * (a + d * x ^ 2 / 2) := by gcongr
        _ ≤ ρ * (x - y) * (a + d * x * y) := by gcongr
    have hq : 0 < d * x ^ 2 - 2 * M * (r + e) * x + 2 * a := by
      have h2 : M ^ 2 * (r + e) ^ 2 < 2 * d * a := by
        rwa [div_lt_iff₀ (by positivity), mul_comm a] at ha2
      nlinarith [sq_nonneg (d * x - M * (r + e))]
    have h4 : x * e / r < (a + d * x ^ 2 / 2) / (M * r) - x := by
      rw [div_sub' hMr.ne', div_lt_div_iff₀ hr hMr]
      nlinarith
    linarith

/-- **Two bundles on both sides of `b`.** For `x, z > 0`, `ε, ε' ≤ 1` and `a > 1 + d(x + z)²/4`,
`a > dxz + (xε' + zε)/(x + z)`. -/
theorem lt_of_add_sq_div_four_lt {a d x z ε ε' : ℝ} (hd : 0 ≤ d) (hx : 0 < x) (hz : 0 < z)
    (hε : ε ≤ 1) (hε' : ε' ≤ 1) (ha : 1 + d * (x + z) ^ 2 / 4 < a) :
    d * x * z + (x * ε' + z * ε) / (x + z) < a := by
  have h1 : d * x * z ≤ d * (x + z) ^ 2 / 4 := by nlinarith [sq_nonneg (x - z)]
  have h2 : (x * ε' + z * ε) / (x + z) ≤ 1 := by
    rw [div_le_one (by linarith)]
    nlinarith
  linarith

end HeightArithmetic

namespace MukaiVector

/-- **`χ` of two roots of Picard rank one.** If `rs = dc² + 1`, `r's' = dc'² + 1` and `rr' ≠ 0`,
then `-⟨v, v'⟩ = (d/(rr'))(rc' - r'c)² + r/r' + r'/r`. -/
theorem neg_pairing_of_isRoot {K : Type*} [Field K] {d : K} {v w : MukaiVector K}
    (hv : v.r * v.s = d * v.c ^ 2 + 1) (hw : w.r * w.s = d * w.c ^ 2 + 1) (hr : v.r ≠ 0)
    (hr' : w.r ≠ 0) :
    -pairing d v w = d / (v.r * w.r) * (v.r * w.c - w.r * v.c) ^ 2 + v.r / w.r + w.r / v.r := by
  have hs : v.s = (d * v.c ^ 2 + 1) / v.r := by rw [← hv]; field_simp
  have hs' : w.s = (d * w.c ^ 2 + 1) / w.r := by rw [← hw]; field_simp
  rw [pairing, hs, hs']
  field_simp
  ring

end MukaiVector

namespace PeriodForm

/-- The quadratic form `q(r, c, s) = Ar² + Bc² + Cs² + Drc + Ers + Fcs` on `(r, c, s)`. -/
def quadForm (A B C D E F : ℝ) (r c s : ℝ) : ℝ :=
  A * r ^ 2 + B * c ^ 2 + C * s ^ 2 + D * r * c + E * r * s + F * c * s

/-- **No other form vanishes on the line bundles.** For `e ≠ 0`, a quadratic form that vanishes on
every `(1, n, en² + 1)`, `n ∈ ℤ`, is a multiple of `ec² + r² - rs`. -/
theorem quadForm_eq_smul_of_vanishing {A B C D E F e : ℝ} (he : e ≠ 0)
    (h : ∀ n : ℤ, quadForm A B C D E F 1 n (e * n ^ 2 + 1) = 0) :
    ∀ r c s, quadForm A B C D E F r c s = A * (e * c ^ 2 + r ^ 2 - r * s) := by
  have h0 := h 0
  have h1 := h 1
  have h2 := h (-1)
  have h3 := h 2
  have h4 := h (-2)
  simp only [quadForm] at h0 h1 h2 h3 h4
  push_cast at h0 h1 h2 h3 h4
  -- the coefficients of `n⁴, n³, n², n, 1` vanish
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

end PeriodForm
