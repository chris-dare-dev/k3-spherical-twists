/-
Copyright (c) 2026 Chris Dare. All rights reserved.
Released under the MIT license.
-/
import K3Twists.AlgebraicGeometry.Surface.K3.PicardRankOne.CentralCharge
import Mathlib.Tactic.LinearCombination

/-!
# The parameters `P`, `Q` and `τ_eff` at the large-volume cusp

Let `X` be a K3 surface with `Pic X = ℤH`, `H² = 2d`, `d > 0`. For real `b` and `t > 0` put
`a = dt²` and let `σ_{b,t} = σ_{bH,tH}`, with central charge `Z_{b,t} = charge d (b + it)`. For
`τ = u + iw` in the upper half-plane let `σ^b_{t,τ}` be `σ_{b,t}` moved by the real matrix that
sends `x + iy` to `x + tτy`: it has the same HN filtrations and the charge

  `Z^b_{t,τ}(r, c, s) = rP + cQ - s`,   `P = a(1 - 2bτ) - db²`,   `Q = 2aτ + 2db`

(`AlgebraicGeometry.K3.PicardRankOne.conformal_charge_eq`). Modulo `ℂ`, every element of the orbit
of `σ_{b,t}` under the real matrices of positive determinant is one `σ^b_{t,τ}`. This file proves
the identities and bounds of these parameters:

* `im_conj_cuspP_mul_cuspQ`: `Im(P̄Q) = 2aw(a + db²)`, positive for `a, w > 0`;
* `cuspTau_eq`: `τ_eff = Q/(2P)` is the Möbius image of `τ` under the real matrix
  `[[a, db], [-2ab, a - db²]]`, of determinant `a(a + db²)` (`cuspMatrix_det`);
* `cuspTau_eq_of_ne_zero`: for `b ≠ 0`, `τ_eff = -1/(2b) - ε/(τ - x₀)` with
  `x₀ = 1/(2b) - b/(2t²)` and `ε = 1/(4b²) + 1/(4t²)`;
* `cuspTau_of_tau_eq`: at `τ = i/t`, `τ_eff = -1/(b + it)`;
* `sub_sq_div_le_re_cuspP`: `Re P ≥ a - ‖Q‖²/(4d)`, and so
  `two_mul_sqrt_sub_le_norm_add_norm`: `‖P‖ + ‖Q‖ ≥ 2d(√(1 + a/d) - 1)`, which tends to infinity
  with `a` (`tendsto_norm_cuspP_add_norm_cuspQ`). With a shift `q ≥ 0` of the charge,
  `P^γ = P + q` satisfies the same bound with `a + q` (`two_mul_sqrt_sub_le_norm_add_norm` applies
  to any `P'` with `Re P' ≥ A - ‖Q‖²/(4d)`).

For `b → b_∞` and `τ → τ_∞` this gives `τ_eff → τ_∞/(1 - 2b_∞τ_∞)` (with `a → ∞`), the case of a
limit of `b`; the identity for `b ≠ 0` treats `|b| → ∞`.
-/

open Complex ComplexConjugate Filter Topology

namespace AlgebraicGeometry.K3.PicardRankOne

variable (d a b : ℝ)

/-- `P = a(1 - 2bτ) - db²`. -/
noncomputable def cuspP (τ : ℂ) : ℂ := a * (1 - 2 * b * τ) - d * b ^ 2

/-- `Q = 2aτ + 2db`. -/
noncomputable def cuspQ (τ : ℂ) : ℂ := 2 * a * τ + 2 * d * b

/-- `τ_eff = Q/(2P)`. -/
noncomputable def cuspTau (τ : ℂ) : ℂ := cuspQ d a b τ / (2 * cuspP d a b τ)

/-- **The charge on the orbit.** For `a = dt²`, the charge `Z_{b,t} = charge d (b + it)` followed by
`x + iy ↦ x + tτy` is `rP + cQ - s` on the class `(r, c, s)`. -/
theorem conformal_charge_eq (t : ℝ) (τ : ℂ) (r c s : ℝ) :
    let Z := charge (d : ℂ) (b + t * I) ⟨r, c, s⟩
    (Z.re : ℂ) + Z.im * (t * τ) =
      r * cuspP d (d * t ^ 2) b τ + c * cuspQ d (d * t ^ 2) b τ - s := by
  intro Z
  have hZ : Z = ((d * r * t ^ 2 - (s - 2 * d * b * c + d * b ^ 2 * r) : ℝ) : ℂ) +
      ((t * (2 * d * (c - r * b)) : ℝ) : ℂ) * I := by
    simp only [Z, charge]
    push_cast
    linear_combination (-(d : ℂ) * r * t ^ 2) * I_sq
  have hre : Z.re = d * r * t ^ 2 - (s - 2 * d * b * c + d * b ^ 2 * r) := by
    rw [hZ]
    simp only [add_re, ofReal_re, mul_re, I_re, I_im, ofReal_im]
    ring
  have him : Z.im = t * (2 * d * (c - r * b)) := by
    rw [hZ]
    simp only [add_im, ofReal_re, mul_im, I_re, I_im, ofReal_im]
    ring
  rw [hre, him, cuspP, cuspQ]
  push_cast
  ring

/-- `Im(P̄Q) = 2aw(a + db²)`, for `τ = u + iw`. -/
theorem im_conj_cuspP_mul_cuspQ (τ : ℂ) :
    (conj (cuspP d a b τ) * cuspQ d a b τ).im = 2 * a * τ.im * (a + d * b ^ 2) := by
  simp only [cuspP, cuspQ, mul_im, mul_re, conj_re, conj_im, sub_re, sub_im, add_re, add_im,
    ofReal_re, ofReal_im, one_re, one_im, re_ofNat, im_ofNat, pow_two]
  ring

/-- `Im(P̄Q) > 0` for `a > 0`, `d ≥ 0` and `τ` in the upper half-plane. -/
theorem im_conj_cuspP_mul_cuspQ_pos {d a : ℝ} (hd : 0 ≤ d) (ha : 0 < a) (b : ℝ) {τ : ℂ}
    (hτ : 0 < τ.im) : 0 < (conj (cuspP d a b τ) * cuspQ d a b τ).im := by
  rw [im_conj_cuspP_mul_cuspQ]
  have : 0 < a + d * b ^ 2 := by positivity
  positivity

/-- `P ≠ 0` for `a > 0`, `d ≥ 0` and `τ` in the upper half-plane. -/
theorem cuspP_ne_zero {d a : ℝ} (hd : 0 ≤ d) (ha : 0 < a) (b : ℝ) {τ : ℂ} (hτ : 0 < τ.im) :
    cuspP d a b τ ≠ 0 := by
  intro h
  have := im_conj_cuspP_mul_cuspQ_pos hd ha b hτ
  rw [h, map_zero, zero_mul, zero_im] at this
  exact this.false

/-- The real matrix `[[a, db], [-2ab, a - db²]]` has determinant `a(a + db²)`. -/
theorem cuspMatrix_det : a * (a - d * b ^ 2) - d * b * (-2 * a * b) = a * (a + d * b ^ 2) := by
  ring

/-- **`τ_eff` is a Möbius image of `τ`**: `τ_eff = (aτ + db)/(-2abτ + a - db²)`. -/
theorem cuspTau_eq (τ : ℂ) :
    cuspTau d a b τ = (a * τ + d * b) / (-2 * a * b * τ + (a - d * b ^ 2)) := by
  rw [cuspTau, cuspQ, cuspP]
  rw [show (2 : ℂ) * a * τ + 2 * d * b = 2 * (a * τ + d * b) by ring,
    show (2 : ℂ) * (a * (1 - 2 * b * τ) - d * b ^ 2) = 2 * (-2 * a * b * τ + (a - d * b ^ 2)) by
      ring, mul_div_mul_left _ _ two_ne_zero]

/-- `τ_eff` lies in the upper half-plane. -/
theorem im_cuspTau_pos {d a : ℝ} (hd : 0 ≤ d) (ha : 0 < a) (b : ℝ) {τ : ℂ} (hτ : 0 < τ.im) :
    0 < (cuspTau d a b τ).im := by
  have hP := cuspP_ne_zero hd ha b hτ
  have hIm := im_conj_cuspP_mul_cuspQ_pos hd ha b hτ
  have h : cuspTau d a b τ = conj (cuspP d a b τ) * cuspQ d a b τ /
      (2 * ((normSq (cuspP d a b τ) : ℝ) : ℂ)) := by
    rw [cuspTau, ← mul_conj, mul_comm (cuspP d a b τ), ← mul_assoc, mul_comm 2 (conj _),
      mul_assoc, mul_div_mul_left _ _ ((map_ne_zero conj).2 hP)]
  rw [h, show (2 : ℂ) * ((normSq (cuspP d a b τ) : ℝ) : ℂ) =
    ((2 * normSq (cuspP d a b τ) : ℝ) : ℂ) by push_cast; ring, div_ofReal_im]
  exact div_pos hIm (mul_pos two_pos (normSq_pos.2 hP))

/-- **`τ_eff` near the real axis.** For `b ≠ 0` and `t ≠ 0`, with `a = dt²`,
`x₀ = 1/(2b) - b/(2t²)` and `ε = 1/(4b²) + 1/(4t²)`: `τ_eff = -1/(2b) - ε/(τ - x₀)`, whenever
`P ≠ 0` and `τ ≠ x₀`. -/
theorem cuspTau_eq_of_ne_zero {d b t : ℝ} (hd : d ≠ 0) (hb : b ≠ 0) (ht : t ≠ 0) {τ : ℂ}
    (hP : cuspP d (d * t ^ 2) b τ ≠ 0)
    (hτ : τ - (1 / (2 * b) - b / (2 * t ^ 2) : ℝ) ≠ 0) :
    cuspTau d (d * t ^ 2) b τ = -1 / (2 * b) -
      ((1 / (4 * b ^ 2) + 1 / (4 * t ^ 2) : ℝ) : ℂ) /
        (τ - (1 / (2 * b) - b / (2 * t ^ 2) : ℝ)) := by
  have hd' : (d : ℂ) ≠ 0 := by exact_mod_cast hd
  have hb' : (b : ℂ) ≠ 0 := by exact_mod_cast hb
  have ht' : (t : ℂ) ≠ 0 := by exact_mod_cast ht
  have key : cuspQ d (d * t ^ 2) b τ * (τ - (1 / (2 * b) - b / (2 * t ^ 2) : ℝ)) * (2 * b) =
      2 * cuspP d (d * t ^ 2) b τ * (-(τ - (1 / (2 * b) - b / (2 * t ^ 2) : ℝ)) -
        2 * b * ((1 / (4 * b ^ 2) + 1 / (4 * t ^ 2) : ℝ) : ℂ)) := by
    simp only [cuspP, cuspQ]
    push_cast
    field_simp
    ring
  rw [cuspTau]
  generalize ((1 / (2 * b) - b / (2 * t ^ 2) : ℝ) : ℂ) = x₀ at hτ key ⊢
  generalize ((1 / (4 * b ^ 2) + 1 / (4 * t ^ 2) : ℝ) : ℂ) = ε at key ⊢
  generalize cuspP d (d * t ^ 2) b τ = P at hP key ⊢
  generalize cuspQ d (d * t ^ 2) b τ = Q at key ⊢
  field_simp
  linear_combination (1 / 2 : ℂ) * key

/-- **On the ray itself.** At `τ = i/t`, `P = -d(b + it)²`, `Q = 2d(b + it)` and
`τ_eff = -1/(b + it)`. -/
theorem cuspTau_of_tau_eq {d b t : ℝ} (hd : d ≠ 0) (ht : t ≠ 0) :
    cuspTau d (d * t ^ 2) b (I / t) = -1 / (b + t * I) := by
  have hd' : (d : ℂ) ≠ 0 := by exact_mod_cast hd
  have ht' : (t : ℂ) ≠ 0 := by exact_mod_cast ht
  have hz : (b : ℂ) + t * I ≠ 0 := by
    intro h
    have := congrArg Complex.im h
    simp at this
    exact ht this
  have ht1 : (t : ℂ) * (t : ℂ)⁻¹ = 1 := mul_inv_cancel₀ ht'
  have hP : cuspP d (d * t ^ 2) b (I / t) = -d * (b + t * I) ^ 2 := by
    simp only [cuspP, div_eq_mul_inv]
    push_cast
    linear_combination ((d : ℂ) * t ^ 2) * I_sq - 2 * d * b * t * I * ht1
  have hQ : cuspQ d (d * t ^ 2) b (I / t) = 2 * d * (b + t * I) := by
    simp only [cuspQ, div_eq_mul_inv]
    push_cast
    linear_combination (2 * d * t * I : ℂ) * ht1
  rw [cuspTau, hP, hQ]
  field_simp

/-! ### The growth of `‖P‖ + ‖Q‖` -/

/-- `Re P = a + db² - b Re Q`. -/
lemma re_cuspP (τ : ℂ) : (cuspP d a b τ).re = a + d * b ^ 2 - b * (cuspQ d a b τ).re := by
  simp only [cuspP, cuspQ, sub_re, add_re, mul_re, ofReal_re, ofReal_im, one_re, re_ofNat,
    im_ofNat, sub_im, one_im, mul_im, pow_two]
  ring

/-- **`Re P ≥ a - ‖Q‖²/(4d)`** for `d > 0`. -/
theorem sub_sq_div_le_re_cuspP {d : ℝ} (hd : 0 < d) (a b : ℝ) (τ : ℂ) :
    a - ‖cuspQ d a b τ‖ ^ 2 / (4 * d) ≤ (cuspP d a b τ).re := by
  rw [re_cuspP]
  set q := (cuspQ d a b τ).re
  have hq : q ^ 2 ≤ ‖cuspQ d a b τ‖ ^ 2 := by
    simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg q) (abs_re_le_norm (cuspQ d a b τ)) 2
  have h4 : 0 < 4 * d := by positivity
  have key : q ^ 2 / (4 * d) + d * b ^ 2 - b * q = (2 * d * b - q) ^ 2 / (4 * d) := by
    field_simp
    ring
  have hsq : 0 ≤ (2 * d * b - q) ^ 2 / (4 * d) := by positivity
  have : q ^ 2 / (4 * d) ≤ ‖cuspQ d a b τ‖ ^ 2 / (4 * d) := div_le_div_of_nonneg_right hq h4.le
  linarith

/-- **A lower bound for `‖P'‖ + ‖Q‖`.** If `d > 0` and `Re P' ≥ A - ‖Q‖²/(4d)`, then
`‖P'‖ + ‖Q‖ ≥ 2d(√(1 + A/d) - 1)`. -/
theorem two_mul_sqrt_sub_le_norm_add_norm {d A : ℝ} (hd : 0 < d) (hA : 0 ≤ A) {P' Q' : ℂ}
    (h : A - ‖Q'‖ ^ 2 / (4 * d) ≤ P'.re) :
    2 * d * (Real.sqrt (1 + A / d) - 1) ≤ ‖P'‖ + ‖Q'‖ := by
  set N := ‖P'‖ + ‖Q'‖
  have hN : 0 ≤ N := by positivity
  have hP : P'.re ≤ ‖P'‖ := re_le_norm P'
  have hQN : ‖Q'‖ ≤ N := le_add_of_nonneg_left (norm_nonneg _)
  have h4 : 0 < 4 * d := by positivity
  -- `N ≥ A - N²/(4d)`, so `(N + 2d)² ≥ 4d² + 4dA`
  have hQ2 : ‖Q'‖ ^ 2 / (4 * d) ≤ N ^ 2 / (4 * d) :=
    div_le_div_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hQN 2) h4.le
  have hPN : ‖P'‖ ≤ N := le_add_of_nonneg_right (norm_nonneg Q')
  have hNA : A - N ^ 2 / (4 * d) ≤ N := by linarith
  have hsq : 4 * d ^ 2 * (1 + A / d) ≤ (N + 2 * d) ^ 2 := by
    have : A ≤ N + N ^ 2 / (4 * d) := by linarith
    have e1 : 4 * d ^ 2 * (1 + A / d) = 4 * d ^ 2 + 4 * d * A := by field_simp
    have e2 : 4 * d * (N + N ^ 2 / (4 * d)) = 4 * d * N + N ^ 2 := by field_simp
    nlinarith
  have hroot : 2 * d * Real.sqrt (1 + A / d) ≤ N + 2 * d := by
    rw [show 2 * d * Real.sqrt (1 + A / d) = Real.sqrt (4 * d ^ 2 * (1 + A / d)) by
      rw [Real.sqrt_mul (by positivity), show 4 * d ^ 2 = (2 * d) ^ 2 by ring,
        Real.sqrt_sq (by positivity)]]
    exact Real.sqrt_le_iff.2 ⟨by positivity, hsq⟩
  linarith

/-- `‖P‖ + ‖Q‖ ≥ 2d(√(1 + a/d) - 1)` for `d > 0` and `a ≥ 0`. -/
theorem two_mul_sqrt_sub_le_norm_cuspP_add_norm_cuspQ {d a : ℝ} (hd : 0 < d) (ha : 0 ≤ a)
    (b : ℝ) (τ : ℂ) :
    2 * d * (Real.sqrt (1 + a / d) - 1) ≤ ‖cuspP d a b τ‖ + ‖cuspQ d a b τ‖ :=
  two_mul_sqrt_sub_le_norm_add_norm hd ha (sub_sq_div_le_re_cuspP hd a b τ)

/-- `2d(√(1 + a/d) - 1) → ∞` as `a → ∞`. -/
lemma tendsto_two_mul_sqrt_sub {d : ℝ} (hd : 0 < d) :
    Tendsto (fun a : ℝ ↦ 2 * d * (Real.sqrt (1 + a / d) - 1)) atTop atTop := by
  have h1 : Tendsto (fun a : ℝ ↦ 1 + a / d) atTop atTop :=
    tendsto_atTop_add_const_left _ _ (tendsto_id.atTop_div_const hd)
  have h2 := (Real.tendsto_sqrt_atTop.comp h1)
  exact (tendsto_atTop_add_const_right _ (-1) h2).const_mul_atTop (by positivity)

/-- **`N = ‖P‖ + ‖Q‖ → ∞`** along any filter on which `a → ∞`, whatever `b` and `τ` do. -/
theorem tendsto_norm_cuspP_add_norm_cuspQ {d : ℝ} (hd : 0 < d) {α : Type*} {l : Filter α}
    {a b : α → ℝ} {τ : α → ℂ} (ha : Tendsto a l atTop) :
    Tendsto (fun n ↦ ‖cuspP d (a n) (b n) (τ n)‖ + ‖cuspQ d (a n) (b n) (τ n)‖) l atTop := by
  refine tendsto_atTop_mono' l ?_ ((tendsto_two_mul_sqrt_sub hd).comp ha)
  filter_upwards [ha.eventually_ge_atTop 0] with n hn
  exact two_mul_sqrt_sub_le_norm_cuspP_add_norm_cuspQ hd hn _ _

end AlgebraicGeometry.K3.PicardRankOne
