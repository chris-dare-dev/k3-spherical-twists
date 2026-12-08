/-
Copyright (c) 2026 Chris Dare. All rights reserved.
Released under the MIT license.
-/
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.IntervalCases

/-!
# The charge estimates for a smooth rational curve and at a node

Let `X` be a K3 surface and `σ_{β,ω}` the geometric stability condition with charge
`Z(r, D, s) = β·D - s + r(ω² - β²)/2 + i ω·(D - rβ)`. For a class `v = (r, D, s)` with `r ≠ 0`,

  `2r Re Z(v) = v² + r²ω² - (D - rβ)²`.

This file proves the real inequalities which the stability of `𝒪_C(-1)` for a smooth rational
curve `C` and the stability conditions at a node of two such curves reduce to, once the
objects are analysed.

* `re_charge_factor_ge`: for a slope-stable torsion-free factor `F` of rank `ρ ≥ 1` with
  `x = Im Z(F)`, `v(F)² ≥ -2` and the Hodge index bound `(c₁(F) - ρβ)² ≤ x²/ω²`, and `ω² > 2`,

    `Re Z(F) ≥ ω²/2 - 1 - x²/(2ω²)`;

* `sum_re_charge_ge`: summed over the factors `F_1, …, F_n` of a subobject `A ⊂ 𝒪_C(-1)` with
  `x_j > 0` and `Σ x_j ≤ ω·C`, `Re Z(A) ≥ ω²/2 - 1 - (ω·C)²/(2ω²)`;
* `sum_re_charge_gt_max`: under `ω² > 2 + (ω·C)²/ω² + 2 max{β·C, 0}` this exceeds
  `max{β·C, 0}`, which is the real part of the charge of `𝒪_C(-1)` or zero;
* `abs_charge_gt_third_of_rank_ne_zero`: at the node, for the period `e^{β + i t H}` with
  `β·H = 0` and `(tH)² > 8/3`, a class `(r, D, s)` of square at least `-2` with `r ≠ 0` and real
  charge has `(D - rβ)² ≤ 0` (Hodge index), hence a charge of the sign of `r` and of absolute
  value greater than `1/3`;
* `charge_le_neg_third_of_rank_zero`: at the node, in rank zero, a class `(0, aC₁ + bC₂, s)` of
  square at least `-2` with negative charge `(a + b)/3 - s` has charge at most `-1/3`, with
  equality exactly at the classes of `𝒪_Θ` and of `𝒪_{C_i}(-1)[1]`.

## Tags

K3 surface, stability condition, rational curve, Hodge index theorem
-/

namespace AlgebraicGeometry.K3.RationalCurveCharge

/-- **The estimate for one factor.** If `2ρ re = v2 + ρ²w - X` with `ρ ≥ 1`, `v2 ≥ -2`,
`w > 2` and `X ≤ x²/w`, then `re ≥ w/2 - 1 - x²/(2w)`. Here `w = ω²`, `v2 = v(F)²`,
`X = (c₁(F) - ρβ)²` and `x = Im Z(F)`. -/
theorem re_charge_factor_ge {ρ w v2 X x re : ℝ} (hρ : 1 ≤ ρ) (hw : 2 < w) (hv2 : -2 ≤ v2)
    (hX : X ≤ x ^ 2 / w) (hre : 2 * ρ * re = v2 + ρ ^ 2 * w - X) :
    w / 2 - 1 - x ^ 2 / (2 * w) ≤ re := by
  have hw0 : 0 < w := by linarith
  have hρ0 : 0 < ρ := by linarith
  have hx2 : 0 ≤ x ^ 2 / w := by positivity
  -- `2ρ re ≥ ρ²w - 2 - x²/w`
  have h1 : ρ ^ 2 * w - 2 - x ^ 2 / w ≤ 2 * ρ * re := by rw [hre]; linarith
  -- `ρ²w - 2 ≥ ρ (w - 2)` and `x²/w ≤ ρ x²/w`
  have h2 : ρ * (w - 2) ≤ ρ ^ 2 * w - 2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hρ) (by positivity : (0 : ℝ) ≤ ρ * w + 2)]
  have h3 : x ^ 2 / w ≤ ρ * (x ^ 2 / w) := by nlinarith
  have h4 : ρ * (w - 2 - x ^ 2 / w) ≤ 2 * ρ * re := by nlinarith
  have h5 : w - 2 - x ^ 2 / w ≤ 2 * re := by
    have := le_of_mul_le_mul_left (by linarith : ρ * (w - 2 - x ^ 2 / w) ≤ ρ * (2 * re)) hρ0
    linarith
  have h6 : x ^ 2 / (2 * w) = x ^ 2 / w / 2 := by field_simp
  rw [h6]
  linarith

/-- **The estimate for a subobject.** If each of the nonempty family of factors has
`re_j ≥ w/2 - 1 - x_j²/(2w)` with `x_j > 0`, `w > 2` and `Σ x_j ≤ y`, then
`Σ re_j ≥ w/2 - 1 - y²/(2w)`. -/
theorem sum_re_charge_ge {ι : Type*} (s : Finset ι) (hs : s.Nonempty) {w y : ℝ} (hw : 2 < w)
    (x re : ι → ℝ) (hx : ∀ j ∈ s, 0 < x j) (hy : ∑ j ∈ s, x j ≤ y)
    (hre : ∀ j ∈ s, w / 2 - 1 - x j ^ 2 / (2 * w) ≤ re j) :
    w / 2 - 1 - y ^ 2 / (2 * w) ≤ ∑ j ∈ s, re j := by
  have hw0 : 0 < 2 * w := by linarith
  have hsum := Finset.sum_le_sum hre
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_const, Finset.sum_const,
    nsmul_eq_mul, nsmul_eq_mul] at hsum
  -- `Σ x_j² ≤ (Σ x_j)² ≤ y²`
  have hsq : ∑ j ∈ s, x j ^ 2 ≤ y ^ 2 := by
    have h1 : ∑ j ∈ s, x j ^ 2 ≤ (∑ j ∈ s, x j) ^ 2 :=
      Finset.sum_sq_le_sq_sum_of_nonneg fun j hj => (hx j hj).le
    have h0 : 0 ≤ ∑ j ∈ s, x j := Finset.sum_nonneg fun j hj => (hx j hj).le
    nlinarith
  have hdiv : ∑ j ∈ s, x j ^ 2 / (2 * w) = (∑ j ∈ s, x j ^ 2) / (2 * w) := by
    rw [Finset.sum_div]
  rw [hdiv] at hsum
  have hcard : (1 : ℝ) ≤ s.card := by exact_mod_cast Finset.one_le_card.mpr hs
  have hpos : 0 ≤ w / 2 - 1 := by linarith
  have hq : (∑ j ∈ s, x j ^ 2) / (2 * w) ≤ y ^ 2 / (2 * w) :=
    div_le_div_of_nonneg_right hsq hw0.le
  nlinarith

/-- **The bound of the hypothesis.** If `w > 2 + y²/w + 2 max{b, 0}` then
`w/2 - 1 - y²/(2w) > max{b, 0}`. -/
theorem max_lt_of_lt {w y b : ℝ} (hw : 0 < w) (h : 2 + y ^ 2 / w + 2 * max b 0 < w) :
    max b 0 < w / 2 - 1 - y ^ 2 / (2 * w) := by
  have h6 : y ^ 2 / (2 * w) = y ^ 2 / w / 2 := by field_simp
  rw [h6]
  linarith

/-- **The subobjects of `𝒪_C(-1)` have larger real part.** Under
`w > 2 + y²/w + 2 max{b, 0}` (with `w = ω²`, `y = ω·C`, `b = β·C`), the sum of the real parts of
the charges of the factors exceeds `max{b, 0}`. (`w = ω² > 0` since `ω` is ample.) -/
theorem sum_re_charge_gt_max {ι : Type*} (s : Finset ι) (hs : s.Nonempty) {w y b : ℝ}
    (hw : 0 < w) (h : 2 + y ^ 2 / w + 2 * max b 0 < w) (x re : ι → ℝ) (hx : ∀ j ∈ s, 0 < x j)
    (hy : ∑ j ∈ s, x j ≤ y) (hre : ∀ j ∈ s, w / 2 - 1 - x j ^ 2 / (2 * w) ≤ re j) :
    max b 0 < ∑ j ∈ s, re j := by
  have hw2 : 2 < w := by
    have : 0 ≤ y ^ 2 / w := by positivity
    have : 0 ≤ max b 0 := le_max_right b 0
    linarith
  exact (max_lt_of_lt hw h).trans_le (sum_re_charge_ge s hs hw2 x re hx hy hre)

/-- **The charges at the node in nonzero rank.** Let `a = (tH)² > 8/3`. If
`2r Z = v2 + r²a - X` with `r` a nonzero integer, `v2 ≥ -2` and `X ≤ 0`, then `Z` has the sign
of `r` and `|Z| > 1/3`. Here `X = (D - rβ)²`, which is at most `0` when `D - rβ` is orthogonal
to `H` (Hodge index), and `Z` is the real charge of `(r, D, s)` at the period `e^{β + i t H}`. -/
theorem abs_charge_gt_third_of_rank_ne_zero {r : ℤ} (hr : r ≠ 0) {a v2 X Z : ℝ}
    (ha : 8 / 3 < a) (hv2 : -2 ≤ v2) (hX : X ≤ 0) (hZ : 2 * r * Z = v2 + (r : ℝ) ^ 2 * a - X) :
    0 < r * Z ∧ 1 / 3 < |Z| := by
  have hr1 : (1 : ℝ) ≤ (r : ℝ) ^ 2 := by
    have : (1 : ℤ) ≤ r ^ 2 := by
      have := Int.one_le_abs hr
      nlinarith [abs_mul_abs_self r]
    exact_mod_cast this
  have habs : (1 : ℝ) ≤ |(r : ℝ)| := by
    rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs hr
  -- `2rZ ≥ r²a - 2 > 0`
  have hpos : (r : ℝ) ^ 2 * a - 2 ≤ 2 * r * Z := by rw [hZ]; linarith
  have hrZ : 0 < r * Z := by nlinarith
  refine ⟨hrZ, ?_⟩
  -- `2|r||Z| = 2rZ ≥ r²a - 2 ≥ |r|(a - 2)`, so `|Z| ≥ (a - 2)/2 > 1/3`
  have hrZabs : (r : ℝ) * Z = |(r : ℝ)| * |Z| := by
    rw [← abs_mul, abs_of_pos hrZ]
  have hsq : (r : ℝ) ^ 2 = |(r : ℝ)| ^ 2 := (sq_abs _).symm
  have h1 : |(r : ℝ)| * (a - 2) ≤ 2 * (|(r : ℝ)| * |Z|) := by
    rw [← hrZabs]; nlinarith
  have h2 : a - 2 ≤ 2 * |Z| := by
    have := le_of_mul_le_mul_left (by linarith : |(r : ℝ)| * (a - 2) ≤ |(r : ℝ)| * (2 * |Z|))
      (by linarith : (0 : ℝ) < |(r : ℝ)|)
    linarith
  linarith

/-- **The rank-zero charges at the node.** Let `C₁, C₂` be smooth rational curves meeting
transversally at one point, so that `aC₁ + bC₂` has square `-2(a² - ab + b²)`, and let
`β·C₁ = β·C₂ = 1/3`, as for `β = -Θ/3` with `Θ = C₁ + C₂`. A class `(0, aC₁ + bC₂, s)` has charge
`Z₀ = (a + b)/3 - s` at the period `e^{β + i t H}` when `C₁·H = C₂·H = 0`. If its square is at least
`-2` and its charge is negative, the charge is at most `-1/3`, with equality exactly at
`(a, b, s) = (1, 1, 1)`, the class of `𝒪_Θ`, and at `(-1, 0, 0)` and `(0, -1, 0)`, the classes of
`𝒪_{C₁}(-1)[1]` and `𝒪_{C₂}(-1)[1]`. That every class of rank zero orthogonal to `H` with square at
least `-2` is of this form is Riemann–Roch on the surface and is not part of this lemma. -/
theorem charge_le_neg_third_of_rank_zero {a b s : ℤ} (hsq : -2 ≤ -2 * (a ^ 2 - a * b + b ^ 2))
    (hneg : ((a + b : ℤ) : ℝ) / 3 - s < 0) :
    ((a + b : ℤ) : ℝ) / 3 - s ≤ -1 / 3 ∧
      (((a + b : ℤ) : ℝ) / 3 - s = -1 / 3 ↔
        (a, b, s) = (1, 1, 1) ∨ (a, b, s) = (-1, 0, 0) ∨ (a, b, s) = (0, -1, 0)) := by
  have hlt : a + b < 3 * s := by
    have : ((a + b : ℤ) : ℝ) < 3 * s := by linarith
    exact_mod_cast this
  refine ⟨?_, ?_⟩
  · have : ((a + b + 1 : ℤ) : ℝ) ≤ 3 * s := by exact_mod_cast hlt
    push_cast at this ⊢
    linarith
  · have heq : ((a + b : ℤ) : ℝ) / 3 - s = -1 / 3 ↔ a + b + 1 = 3 * s := by
      constructor
      · intro h
        have : ((a + b + 1 : ℤ) : ℝ) = ((3 * s : ℤ) : ℝ) := by push_cast at h ⊢; linarith
        exact_mod_cast this
      · intro h
        have : ((a + b + 1 : ℤ) : ℝ) = ((3 * s : ℤ) : ℝ) := by rw [h]
        push_cast at this ⊢
        linarith
    rw [heq]
    have hab : a ^ 2 - a * b + b ^ 2 ≤ 1 := by linarith
    have ha : -1 ≤ a ∧ a ≤ 1 := by constructor <;> nlinarith [sq_nonneg (a - 2 * b)]
    have hb : -1 ≤ b ∧ b ≤ 1 := by constructor <;> nlinarith [sq_nonneg (b - 2 * a)]
    obtain ⟨ha1, ha2⟩ := ha
    obtain ⟨hb1, hb2⟩ := hb
    interval_cases a <;> interval_cases b <;> simp at hab ⊢ <;> omega

end AlgebraicGeometry.K3.RationalCurveCharge
