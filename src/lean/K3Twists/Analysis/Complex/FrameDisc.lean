/-
Copyright (c) 2026 Chris Dare. All rights reserved.
Released under the MIT license.
-/
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.LinearAlgebra.Span.Basic

/-!
# The disc of trace-one positive semidefinite forms on `ℂ`

A real symmetric `2 × 2` matrix of trace one is `B_u = ½ [[1 + a, b], [b, 1 - a]]` for a complex
number `u = a + ib`, and it is positive semidefinite exactly when `‖u‖ ≤ 1`. In complex notation
`B_u w = (w + u w̄)/2` and the quadratic form is

  `wᵀ B_u w = (‖w‖² + Re(ū w²)) / 2`.

So the closed disc of such matrices is the closed unit disc of `ℂ`, its interior (the positive
definite matrices) the open disc, and its boundary circle the matrices of rank one.

The square root of `B_u` is explicit: with `t = √(1 - ‖u‖²)`, so that `det B_u = t²/4`,

  `R_u w = ((1 + t) w + u w̄) / (2 √(1 + t))`

(`Complex.frameRoot`), and `‖R_u w‖² = wᵀ B_u w` (`Complex.norm_frameRoot_sq`). It is continuous in
`(u, w)`. This file proves the linear algebra used for the orbit of a stability condition under
`GL⁺₂(ℝ)`:

* **polar decomposition** (`Complex.exists_eq_mul_frameRoot`): a real linear map `w ↦ αw + βw̄` of
  positive determinant `‖α‖² - ‖β‖²` is `κ R_u` for some `κ ≠ 0` and `‖u‖ < 1`; conversely `R_u`
  has positive determinant when `‖u‖ < 1` (`Complex.frameRoot_det_pos`);
* **injectivity** (`Complex.eq_of_norm_frameRoot_div_eq`): `u` and a scale `m > 0` are determined
  by the values `‖R_u w‖/m` on an additively closed set spanning `ℂ`;
* **the boundary circle** (`Complex.frameRoot_of_norm_eq_one`): for `‖u‖ = 1`,
  `R_u w = e^{iθ} Re(e^{-iθ} w)` with `2θ = arg u`, the orthogonal projection onto a line; it kills
  a nonzero `z` only for `u = -z²/‖z‖²` (`Complex.eq_neg_sq_div_of_frameRoot_eq_zero`), so the
  boundary points killing a nonzero point of a countable set are countable
  (`Complex.countable_setOf_frameRoot_eq_zero`).
-/

noncomputable section

open Real ComplexConjugate

namespace Complex

/-- The parameter `t = √(1 - ‖u‖²)`, twice the square root of the determinant of `B_u`. -/
def frameDet (u : ℂ) : ℝ := √(1 - ‖u‖ ^ 2)

lemma frameDet_nonneg (u : ℂ) : 0 ≤ frameDet u := sqrt_nonneg _

lemma frameDet_sq {u : ℂ} (hu : ‖u‖ ≤ 1) : frameDet u ^ 2 = 1 - ‖u‖ ^ 2 := by
  rw [frameDet, sq_sqrt]
  nlinarith [norm_nonneg u]

lemma one_add_frameDet_pos (u : ℂ) : 0 < 1 + frameDet u := by
  linarith [frameDet_nonneg u]

lemma frameScale_pos (u : ℂ) : 0 < 2 * √(1 + frameDet u) := by
  have := sqrt_pos.2 (one_add_frameDet_pos u)
  linarith

/-- **The square root of the form `B_u`**: `R_u w = ((1 + t) w + u w̄) / (2 √(1 + t))` with
`t = √(1 - ‖u‖²)`. -/
def frameRoot (u : ℂ) : ℂ →ₗ[ℝ] ℂ where
  toFun w := (((1 + frameDet u : ℝ) : ℂ) * w + u * conj w) / ((2 * √(1 + frameDet u) : ℝ) : ℂ)
  map_add' w z := by
    simp only [map_add]
    ring
  map_smul' c w := by
    simp only [RingHom.id_apply, real_smul, map_mul, conj_ofReal]
    ring

lemma frameRoot_apply (u w : ℂ) : frameRoot u w =
    (((1 + frameDet u : ℝ) : ℂ) * w + u * conj w) / ((2 * √(1 + frameDet u) : ℝ) : ℂ) :=
  rfl

/-- `R_u` is continuous in `(u, w)`. -/
theorem continuous_frameRoot : Continuous fun p : ℂ × ℂ => frameRoot p.1 p.2 := by
  have hdet : Continuous fun p : ℂ × ℂ => frameDet p.1 :=
    (continuous_const.sub ((continuous_norm.comp continuous_fst).pow 2)).sqrt
  simp only [frameRoot_apply]
  refine Continuous.div ?_ ?_ fun p => ?_
  · exact ((continuous_ofReal.comp (continuous_const.add hdet)).mul continuous_snd).add
      (continuous_fst.mul (continuous_conj.comp continuous_snd))
  · exact continuous_ofReal.comp (continuous_const.mul (continuous_const.add hdet).sqrt)
  · exact ofReal_ne_zero.2 (frameScale_pos p.1).ne'

/-- **`R_u` is a square root of `B_u`**: `‖R_u w‖² = (‖w‖² + Re(ū w²)) / 2` for `‖u‖ ≤ 1`. -/
theorem norm_frameRoot_sq {u : ℂ} (hu : ‖u‖ ≤ 1) (w : ℂ) :
    ‖frameRoot u w‖ ^ 2 = (‖w‖ ^ 2 + (conj u * w ^ 2).re) / 2 := by
  have ht := frameDet_sq hu
  have h1 := one_add_frameDet_pos u
  set t := frameDet u
  have hnum : normSq (((1 + t : ℝ) : ℂ) * w + u * conj w) =
      2 * (1 + t) * (‖w‖ ^ 2 + (conj u * w ^ 2).re) := by
    rw [← normSq_eq_norm_sq] at ht ⊢
    simp only [normSq_apply, add_re, add_im, mul_re, mul_im, ofReal_re, ofReal_im, conj_re,
      conj_im, pow_two] at ht ⊢
    linear_combination (w.re * w.re + w.im * w.im) * ht
  rw [← normSq_eq_norm_sq, frameRoot_apply, normSq_div, hnum, normSq_ofReal,
    show (2 * √(1 + t)) * (2 * √(1 + t)) = 4 * (1 + t) by
      rw [mul_mul_mul_comm, mul_self_sqrt h1.le]; ring]
  field_simp
  ring

lemma norm_frameRoot {u : ℂ} (hu : ‖u‖ ≤ 1) (w : ℂ) :
    ‖frameRoot u w‖ = √((‖w‖ ^ 2 + (conj u * w ^ 2).re) / 2) := by
  rw [← norm_frameRoot_sq hu, sqrt_sq (norm_nonneg _)]

/-- In the form `w ↦ αw + βw̄`, `R_u` has `α = (1 + t)/(2√(1 + t))` and `β = u/(2√(1 + t))`;
its determinant `α² - ‖β‖²` is positive inside the disc. -/
theorem frameRoot_det_pos {u : ℂ} (hu : ‖u‖ < 1) :
    0 < (frameRoot u 1).re * (frameRoot u I).im - (frameRoot u 1).im * (frameRoot u I).re := by
  have h1 := one_add_frameDet_pos u
  have hs := frameScale_pos u
  set t := frameDet u
  set s := 2 * √(1 + t)
  simp only [frameRoot_apply, div_ofReal_re, div_ofReal_im, add_re, add_im, mul_re, mul_im,
    ofReal_re, ofReal_im, conj_re, conj_im, one_re, one_im, I_re, I_im]
  have hn : u.re ^ 2 + u.im ^ 2 < 1 := by
    rw [← sq_lt_one_iff₀ (norm_nonneg u), ← normSq_eq_norm_sq, normSq_apply] at hu
    nlinarith
  have hkey : ((1 + t) * 1 + u.re) / s * (((1 + t) * 1 - u.re) / s) -
      (u.im / s) * (u.im / s) = ((1 + t) ^ 2 - (u.re ^ 2 + u.im ^ 2)) / s ^ 2 := by
    field_simp
    ring
  have hpos : 0 < (1 + t) ^ 2 - (u.re ^ 2 + u.im ^ 2) := by nlinarith [frameDet_nonneg u]
  have := div_pos hpos (pow_pos hs 2)
  convert this using 1
  rw [← hkey]
  ring

/-- **Polar decomposition** in complex notation. If `‖β‖ < ‖α‖` (the map `w ↦ αw + βw̄` has
positive determinant `‖α‖² - ‖β‖²`), then `αw + βw̄ = κ R_u w` for all `w`, with `κ ≠ 0` and
`‖u‖ < 1`. -/
theorem exists_eq_mul_frameRoot {α β : ℂ} (h : ‖β‖ < ‖α‖) :
    ∃ u : ℂ, ‖u‖ < 1 ∧ ∃ κ : ℂ, κ ≠ 0 ∧ ∀ w, α * w + β * conj w = κ * frameRoot u w := by
  have hα : 0 < ‖α‖ := (norm_nonneg β).trans_lt h
  have hα0 : α ≠ 0 := norm_pos_iff.1 hα
  set c : ℝ := ‖α‖ ^ 2 + ‖β‖ ^ 2 with hc_def
  have hc : 0 < c := by positivity
  set u : ℂ := 2 * conj α * β / (c : ℂ) with hu_def
  have hnu : ‖u‖ = 2 * ‖α‖ * ‖β‖ / c := by
    rw [hu_def, norm_div, norm_mul, norm_mul, RCLike.norm_conj, norm_real,
      Real.norm_of_nonneg hc.le]
    norm_num
  have hu1 : ‖u‖ < 1 := by
    rw [hnu, div_lt_one hc]
    nlinarith [norm_nonneg β]
  refine ⟨u, hu1, ?_⟩
  -- `t = (‖α‖² - ‖β‖²)/c` and `1 + t = 2‖α‖²/c`.
  have ht : frameDet u = (‖α‖ ^ 2 - ‖β‖ ^ 2) / c := by
    rw [frameDet, hnu]
    have hsq : 1 - (2 * ‖α‖ * ‖β‖ / c) ^ 2 = ((‖α‖ ^ 2 - ‖β‖ ^ 2) / c) ^ 2 := by
      field_simp
      ring
    rw [hsq, sqrt_sq (div_nonneg (by nlinarith [norm_nonneg β]) hc.le)]
  have h1t : 1 + frameDet u = 2 * ‖α‖ ^ 2 / c := by
    rw [ht]
    field_simp
    ring
  have h1t0 : 0 < 1 + frameDet u := one_add_frameDet_pos u
  set r := √(1 + frameDet u)
  have hr : 0 < r := sqrt_pos.2 h1t0
  have hrr : r * r = 1 + frameDet u := mul_self_sqrt h1t0.le
  refine ⟨2 * α / (r : ℂ), div_ne_zero (mul_ne_zero two_ne_zero hα0) (ofReal_ne_zero.2 hr.ne'),
    fun w => ?_⟩
  have hαα : α * conj α = ((‖α‖ ^ 2 : ℝ) : ℂ) := by
    rw [mul_conj, normSq_eq_norm_sq]
  have hβ : α * u = β * ((1 + frameDet u : ℝ) : ℂ) := by
    rw [h1t, hu_def]
    have hc0 : (c : ℂ) ≠ 0 := ofReal_ne_zero.2 hc.ne'
    field_simp
    rw [show α * 2 * conj α * β = 2 * β * (α * conj α) by ring, hαα]
    push_cast
    field_simp
  have hr0 : (r : ℂ) ≠ 0 := ofReal_ne_zero.2 hr.ne'
  have h1t0' : ((1 + frameDet u : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.2 h1t0.ne'
  have hD : (r : ℂ) * (r : ℂ) = ((1 + frameDet u : ℝ) : ℂ) := by exact_mod_cast hrr
  symm
  calc 2 * α / (r : ℂ) * frameRoot u w
      = α * (((1 + frameDet u : ℝ) : ℂ) * w + u * conj w) / ((r : ℂ) * (r : ℂ)) := by
        rw [frameRoot_apply, show √(1 + frameDet u) = r from rfl]
        push_cast
        field_simp
    _ = α * w + β * conj w := by
        rw [hD, show α * (((1 + frameDet u : ℝ) : ℂ) * w + u * conj w) =
          ((1 + frameDet u : ℝ) : ℂ) * (α * w + β * conj w) by linear_combination (conj w) * hβ]
        field_simp

/-- A real linear map of `ℂ` is `w ↦ αw + βw̄` with `α = (L 1 - i L i)/2`, `β = (L 1 + i L i)/2`. -/
lemma linearMap_eq_add_conj (L : ℂ →ₗ[ℝ] ℂ) (w : ℂ) :
    L w = (L 1 - I * L I) / 2 * w + (L 1 + I * L I) / 2 * conj w := by
  have hw : w = w.re • (1 : ℂ) + w.im • I := by
    apply ext <;> simp
  conv_lhs => rw [hw, map_add, map_smul, map_smul]
  conv_rhs => rw [← re_add_im w]
  simp only [real_smul, map_add, map_mul, conj_ofReal, conj_I]
  ring_nf
  rw [I_sq]
  ring

/-- **Polar decomposition of a real linear map of positive determinant.** -/
theorem exists_linearMap_eq_mul_frameRoot (L : ℂ →ₗ[ℝ] ℂ)
    (hL : 0 < (L 1).re * (L I).im - (L 1).im * (L I).re) :
    ∃ u : ℂ, ‖u‖ < 1 ∧ ∃ κ : ℂ, κ ≠ 0 ∧ ∀ w, L w = κ * frameRoot u w := by
  have h0 : ‖L 1 + I * L I‖ < ‖L 1 - I * L I‖ := by
    rw [← sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _), ← normSq_eq_norm_sq, ← normSq_eq_norm_sq]
    simp only [normSq_apply, add_re, add_im, sub_re, sub_im, mul_re, mul_im, I_re, I_im]
    nlinarith
  have h : ‖(L 1 + I * L I) / 2‖ < ‖(L 1 - I * L I) / 2‖ := by
    rw [norm_div, norm_div]
    exact (div_lt_div_iff_of_pos_right (by norm_num)).2 h0
  obtain ⟨u, hu, κ, hκ, hw⟩ := exists_eq_mul_frameRoot h
  exact ⟨u, hu, κ, hκ, fun w => (linearMap_eq_add_conj L w).trans (hw w)⟩

/-! ### Injectivity -/

/-- A real symmetric bilinear form on `ℂ` of the shape `k Re(w z̄) + Re(c̄ w z)`. -/
private def bilin (k : ℝ) (c : ℂ) : ℂ →ₗ[ℝ] ℂ →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ (fun w z => k * (w * conj z).re + (conj c * w * z).re)
    (fun w w' z => by simp only [add_mul, mul_add, add_re]; ring)
    (fun a w z => by
      simp only [real_smul, mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero, mul_im]; ring)
    (fun w z z' => by simp only [mul_add, map_add, add_re]; ring)
    (fun a w z => by
      simp only [real_smul, map_mul, conj_ofReal, mul_re, ofReal_re, ofReal_im, mul_im,
        conj_re, conj_im]
      ring)

private lemma bilin_apply (k : ℝ) (c w z : ℂ) :
    bilin k c w z = k * (w * conj z).re + (conj c * w * z).re := rfl

/-- **`u` and the scale are determined by the normalized values of `R_u`** on an additively
closed set spanning `ℂ` over `ℝ`. -/
theorem eq_of_norm_frameRoot_div_eq {u u' : ℂ} (hu : ‖u‖ ≤ 1) (hu' : ‖u'‖ ≤ 1) {m m' : ℝ}
    (hm : 0 < m) (hm' : 0 < m') {s : Set ℂ} (hs : Submodule.span ℝ s = ⊤)
    (hadd : ∀ a ∈ s, ∀ b ∈ s, a + b ∈ s)
    (h : ∀ w ∈ s, ‖frameRoot u w‖ / m = ‖frameRoot u' w‖ / m') : u = u' ∧ m = m' := by
  set k : ℝ := 1 / m ^ 2 - 1 / m' ^ 2
  set c : ℂ := u / ((m ^ 2 : ℝ) : ℂ) - u' / ((m' ^ 2 : ℝ) : ℂ)
  -- the quadratic form of `bilin k c` vanishes on `s`
  have hq : ∀ w ∈ s, bilin k c w w = 0 := by
    intro w hw
    have h2 := congrArg (· ^ 2) (h w hw)
    simp only [div_pow, norm_frameRoot_sq hu, norm_frameRoot_sq hu'] at h2
    rw [bilin_apply, mul_conj, normSq_eq_norm_sq]
    simp only [c, k, map_sub, map_div₀, conj_ofReal, sub_mul, div_mul_eq_mul_div, sub_re,
      div_ofReal_re, ofReal_re]
    have hm2 : m ^ 2 ≠ 0 := by positivity
    have hm2' : m' ^ 2 ≠ 0 := by positivity
    rw [show conj u * w * w = conj u * w ^ 2 by ring, show conj u' * w * w = conj u' * w ^ 2 by
      ring]
    field_simp at h2 ⊢
    linear_combination h2
  -- polarization: it vanishes on `s × s`, hence everywhere
  have hb : ∀ a ∈ s, ∀ b ∈ s, bilin k c a b = 0 := by
    intro a ha b hb
    have hab := hq (a + b) (hadd a ha b hb)
    simp only [map_add, LinearMap.add_apply, hq a ha, hq b hb] at hab
    have hsymm : bilin k c b a = bilin k c a b := by
      simp only [bilin_apply, mul_re, mul_im, conj_re, conj_im]
      ring
    linarith
  have hzero : bilin k c = 0 := by
    refine LinearMap.ext_on hs fun a ha => ?_
    exact LinearMap.ext_on hs fun b hb' => hb a ha b hb'
  have e1 := congrArg (fun B => B 1 1) hzero
  have e2 := congrArg (fun B => B I I) hzero
  have e3 := congrArg (fun B => B 1 I) hzero
  simp only [bilin_apply, LinearMap.zero_apply, map_one, mul_one, one_re, conj_I, mul_neg,
    I_mul_I, neg_re, conj_re, mul_re, conj_im, I_re, I_im, one_mul, neg_neg, mul_zero,
    add_zero, zero_sub, neg_zero, mul_im] at e1 e2 e3
  have hk : k = 0 := by linarith
  have hcre : c.re = 0 := by linarith
  have hcim : c.im = 0 := by linarith
  have hmm : m = m' := by
    have : 1 / m ^ 2 = 1 / m' ^ 2 := by linarith
    rw [one_div, one_div, inv_inj] at this
    exact (pow_left_inj₀ hm.le hm'.le two_ne_zero).1 this
  subst hmm
  refine ⟨?_, rfl⟩
  have hc0 : c = 0 := ext hcre hcim
  have hm2 : ((m ^ 2 : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.2 (by positivity)
  simp only [c, sub_eq_zero] at hc0
  exact (div_left_inj₀ hm2).1 hc0

/-! ### The boundary circle -/

/-- **On the boundary circle `R_u` is a projection onto a line.** If `‖u‖ = 1` and `2θ = arg u`,
then `R_u w = e^{iθ} Re(e^{-iθ} w)`. -/
theorem frameRoot_of_norm_eq_one {u : ℂ} (hu : ‖u‖ = 1) (w : ℂ) :
    frameRoot u w = exp ((arg u / 2 : ℝ) * I) * ((exp (-((arg u / 2 : ℝ) * I)) * w).re : ℂ) := by
  set θ : ℝ := arg u / 2
  have ht : frameDet u = 0 := by simp [frameDet, hu]
  have hu' : u = exp ((θ : ℂ) * I) * exp ((θ : ℂ) * I) := by
    rw [← exp_add, ← add_mul, ← ofReal_add, show θ + θ = arg u by simp [θ]]
    conv_lhs => rw [← norm_mul_exp_arg_mul_I u, hu]
    simp
  rw [re_eq_add_conj, frameRoot_apply, ht]
  simp only [add_zero, sqrt_one, mul_one, ofReal_one, ofReal_ofNat, one_mul, map_mul, ← exp_conj,
    map_neg, conj_ofReal, conj_I, mul_neg, neg_neg]
  rw [hu']
  have hexp : exp ((θ : ℂ) * I) * exp (-((θ : ℂ) * I)) = 1 := by rw [← exp_add]; simp
  linear_combination (-w / 2) * hexp

/-- On the boundary circle `‖R_u w‖ = |Re(e^{-iθ} w)|` with `2θ = arg u`. -/
theorem norm_frameRoot_of_norm_eq_one {u : ℂ} (hu : ‖u‖ = 1) (w : ℂ) :
    ‖frameRoot u w‖ = |(exp (-((arg u / 2 : ℝ) * I)) * w).re| := by
  rw [frameRoot_of_norm_eq_one hu, norm_mul, norm_exp_ofReal_mul_I, one_mul, norm_real,
    Real.norm_eq_abs]

/-- **On the boundary circle `R_u` kills one direction.** If `‖u‖ = 1` and `R_u z = 0` with
`z ≠ 0`, then `u = -z² / ‖z‖²`. -/
theorem eq_neg_sq_div_of_frameRoot_eq_zero {u z : ℂ} (hu : ‖u‖ = 1) (hz : z ≠ 0)
    (h : frameRoot u z = 0) : u = -z ^ 2 / ((‖z‖ ^ 2 : ℝ) : ℂ) := by
  have h1 := norm_frameRoot_sq hu.le z
  rw [h, norm_zero] at h1
  set w := conj u * z ^ 2 with hw
  have hnw : ‖w‖ = ‖z‖ ^ 2 := by rw [hw, norm_mul, RCLike.norm_conj, hu, one_mul, norm_pow]
  have hre : w.re = -‖z‖ ^ 2 := by linarith
  have him : w.im = 0 := by
    have h2 := Complex.sq_norm w
    rw [normSq_apply, hnw, hre] at h2
    nlinarith
  have hw' : w = -((‖z‖ ^ 2 : ℝ) : ℂ) :=
    Complex.ext (by rw [hre, neg_re, ofReal_re]) (by rw [him, neg_im, ofReal_im, neg_zero])
  have huu : u * conj u = 1 := by
    rw [mul_conj, normSq_eq_norm_sq, hu]
    simp
  have hz2 : ((‖z‖ ^ 2 : ℝ) : ℂ) ≠ 0 :=
    ofReal_ne_zero.2 (pow_pos (norm_pos_iff.2 hz) 2).ne'
  rw [eq_div_iff hz2]
  calc u * ((‖z‖ ^ 2 : ℝ) : ℂ) = -(u * w) := by rw [hw']; ring
    _ = -z ^ 2 := by rw [hw, ← mul_assoc, huu, one_mul]

/-- **The points of the boundary circle at which `R_u` kills a nonzero point of a countable set
form a countable set.** -/
theorem countable_setOf_frameRoot_eq_zero {S : Set ℂ} (hS : S.Countable) :
    {u : ℂ | ‖u‖ = 1 ∧ ∃ z ∈ S, z ≠ 0 ∧ frameRoot u z = 0}.Countable := by
  refine (hS.image fun z : ℂ => -z ^ 2 / ((‖z‖ ^ 2 : ℝ) : ℂ)).mono ?_
  rintro u ⟨hu, z, hzS, hz, h⟩
  exact ⟨z, hzS, (eq_neg_sq_div_of_frameRoot_eq_zero hu hz h).symm⟩

end Complex
