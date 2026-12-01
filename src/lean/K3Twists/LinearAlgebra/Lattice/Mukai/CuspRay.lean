/-
Copyright (c) 2026 Chris Dare. All rights reserved.
Released under the MIT license.
-/
import K3Twists.LinearAlgebra.Lattice.Mukai.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Complex.Basic

/-!
# The cusp ray of exponential charges in the rotated frame

Let `N` be a real vector space with a symmetric form `b` (the real Néron–Severi space of a K3
surface), `β, ω ∈ N` with `ω² = b(ω, ω) > 0`, and `exp(β + iω) = (1, β + iω, (β + iω)²/2)` on
the Mukai lattice `ℝ × N × ℝ`, with real and imaginary parts

  `Re exp(β + iω) = (1, β, (β² - ω²)/2)` (`expRe`), `Im exp(β + iω) = (0, ω, β·ω)` (`expIm`).

Along the ray `t ω`, rescale by `λ_t = |κ|/(t |ω|)` for a number `|κ| > 0`. With `pt = (0, 0, 1)`,
`f' = -exp β = -(1, β, β²/2)` (`fPrime`) and `ŵ = (0, ω, β·ω)/|ω|` (`unitW`):

* `neg_smul_expRe_eq`, `neg_smul_expIm_eq`: `-λ_t Re exp(β + itω) = N_t pt + ε_t f'` and
  `-λ_t Im exp(β + itω) = -|κ| ŵ`, with `N_t = |κ| |ω| t/2` and `ε_t = |κ|/(|ω| t)`, so
  `2 N_t ε_t = |κ|²` (`two_mul_cuspN_mul_cuspEps`);
* `pt² = f'² = 0`, `(pt, f') = 1`, `ŵ² = 1` and `ŵ ⊥ pt, f'` (`pairing_fPrime_fPrime`, ...).

So the real part runs to infinity along the isotropic line of `pt` while the imaginary part is
fixed. For a class `v = (r, D, s)` the rescaled modulus `λ_t |Z_t(v)|` of the charge
`Z_t(v) = (exp(β + itω), v)` (`cuspCharge`) has three behaviours as `t → ∞`:

* rank `r ≠ 0`: `λ_t |Z_t(v)| / t → |κ| |ω| |r|/2` (`tendsto_cuspCharge_of_rank_ne_zero`);
* `r = 0` and `ω·D ≠ 0`: `λ_t |Z_t(v)| → |κ| |ω·D|/|ω|` (`tendsto_cuspCharge_of_rank_eq_zero`);
* `r = 0` and `ω·D = 0`: `λ_t |Z_t(v)| → 0` (`tendsto_cuspCharge_of_degree_eq_zero`).

## The disc and the isotropic plane

Over any field, with `w = (0, ω, β·ω)` and `κ_ω = 2/ω²`, the class
`Ω'' = exp β - a (pt - κ_ω τ w)` has `(Ω'', Ω'') = 2a(1 + a κ_ω τ²)` (`selfPairing_discClass`) and
`(Ω'', v) = a(r + κ_ω τ (w, v)) + (exp β, v)` for `r = -(pt, v)` (`pairing_discClass`).

For an isotropic `f` and `ω₀` with `m = f·ω₀ ≠ 0`, and `y ≠ 0`, the charge of `exp(i(xf + yω₀))`
divided by `-xym` tends, as `x → ∞`, to the pairing with `pt + τ (0, f, 0)`, `τ = -i/(ym)`
(`tendsto_isotropicPlane`).

These are identities and limits of classes and numbers. The rotated complex structure, its
elliptic fibration and the special Lagrangian fibres are not here.
-/

open Filter Topology

noncomputable section

namespace Mukai

section Field

variable {K N : Type*} [Field K] [CharZero K] [AddCommGroup N] [Module K N]
  (b : N →ₗ[K] N →ₗ[K] K)

/-- `exp β = (1, β, β²/2)`. -/
def expClass (β : N) : MukaiLattice K N := (1, β, b β β / 2)

/-- The class `w = (0, ω, β·ω)`. -/
def degreeClass (β ω : N) : MukaiLattice K N := (0, ω, b β ω)

/-- The class `Ω'' = exp β - a (pt - κ_ω τ w)` of a disc point, `κ_ω = 2/ω²`. -/
def discClass (β ω : N) (a τ : K) : MukaiLattice K N :=
  expClass b β - a • (corankUnit - (2 / b ω ω * τ) • degreeClass b β ω)

/-- **`(Ω'', Ω'') = 2a(1 + a κ_ω τ²)`** with `κ_ω = 2/ω²`, for a symmetric `b` with `ω² ≠ 0`. -/
theorem selfPairing_discClass (hb : ∀ x y, b x y = b y x) (β ω : N) (a τ : K)
    (hω : b ω ω ≠ 0) :
    selfPairing b (discClass b β ω a τ) = 2 * a * (1 + a * (2 / b ω ω) * τ ^ 2) := by
  have := hb ω β
  simp only [discClass, expClass, degreeClass, corankUnit, Prod.smul_mk, Prod.mk_sub_mk,
    smul_eq_mul, selfPairing_mk, map_sub, map_smul, LinearMap.sub_apply,
    LinearMap.smul_apply, sub_zero, zero_sub, mul_zero, map_neg, LinearMap.neg_apply]
  rw [this]
  field_simp
  ring

/-- **The charge of the disc class:** `(Ω'', v) = a(r + κ_ω τ (w, v)) + (exp β, v)`, with
`r = -(pt, v)`. -/
theorem pairing_discClass (β ω : N) (a τ : K) (v : MukaiLattice K N) :
    pairing b (discClass b β ω a τ) v =
      a * (-pairing b corankUnit v + 2 / b ω ω * τ * pairing b (degreeClass b β ω) v) +
        pairing b (expClass b β) v := by
  obtain ⟨r, c, s⟩ := v
  simp only [discClass, expClass, degreeClass, corankUnit, Prod.smul_mk, Prod.mk_sub_mk,
    smul_eq_mul, pairing_mk, map_sub, map_smul, map_neg, LinearMap.sub_apply,
    LinearMap.smul_apply, LinearMap.neg_apply, zero_sub, map_zero, LinearMap.zero_apply]
  ring

end Field

variable {N : Type*} [AddCommGroup N] [Module ℝ N] (b : N →ₗ[ℝ] N →ₗ[ℝ] ℝ)

/-! ### The real and imaginary parts of `exp(β + iω)` -/

/-- `Re exp(β + iω) = (1, β, (β² - ω²)/2)`. -/
def expRe (β ω : N) : MukaiLattice ℝ N := (1, β, (b β β - b ω ω) / 2)

/-- `Im exp(β + iω) = (0, ω, β·ω)`. -/
def expIm (β ω : N) : MukaiLattice ℝ N := (0, ω, b β ω)

/-- `f' = -exp β = -(1, β, β²/2)`. -/
def fPrime (β : N) : MukaiLattice ℝ N := -(1, β, b β β / 2)

/-- `|ω| = √(ω²)`. -/
def normω (ω : N) : ℝ := √(b ω ω)

/-- `ŵ = (0, ω, β·ω)/|ω|`. -/
def unitW (β ω : N) : MukaiLattice ℝ N := (normω b ω)⁻¹ • expIm b β ω

/-- `N_t = |κ| |ω| t / 2`. -/
def cuspN (k : ℝ) (ω : N) (t : ℝ) : ℝ := k * normω b ω * t / 2

/-- `ε_t = |κ| / (|ω| t)`, which is also the rescaling `λ_t`. -/
def cuspEps (k : ℝ) (ω : N) (t : ℝ) : ℝ := k / (normω b ω * t)

variable {b}

lemma normω_sq {ω : N} (hω : 0 < b ω ω) : normω b ω ^ 2 = b ω ω :=
  Real.sq_sqrt hω.le

lemma normω_pos {ω : N} (hω : 0 < b ω ω) : 0 < normω b ω := Real.sqrt_pos.mpr hω

/-- **The real part along the ray:** `-λ_t Re exp(β + itω) = N_t pt + ε_t f'`, `λ_t = ε_t`. -/
theorem neg_smul_expRe_eq {β ω : N} (hω : 0 < b ω ω) (k : ℝ) {t : ℝ} (ht : t ≠ 0) :
    -(cuspEps b k ω t • expRe b β (t • ω)) =
      cuspN b k ω t • corankUnit + cuspEps b k ω t • fPrime b β := by
  have h1 := normω_sq hω
  have h0 := (normω_pos hω).ne'
  simp only [cuspEps, cuspN, expRe, fPrime, corankUnit, map_smul, LinearMap.smul_apply,
    smul_eq_mul, Prod.smul_mk, Prod.neg_mk, Prod.mk_add_mk, smul_neg, smul_zero, mul_one,
    zero_add]
  refine Prod.ext (by ring) (Prod.ext (by simp) ?_)
  simp only
  rw [← h1]
  field_simp
  ring

/-- **The imaginary part along the ray:** `-λ_t Im exp(β + itω) = -|κ| ŵ`. -/
theorem neg_smul_expIm_eq {β ω : N} (hω : 0 < b ω ω) (k : ℝ) {t : ℝ} (ht : t ≠ 0) :
    -(cuspEps b k ω t • expIm b β (t • ω)) = -(k • unitW b β ω) := by
  have h0 := (normω_pos hω).ne'
  simp only [cuspEps, unitW, expIm, map_smul, smul_eq_mul, Prod.smul_mk, smul_smul]
  congr 1
  refine Prod.ext (by simp) (Prod.ext ?_ ?_)
  · congr 1
    field_simp
  · field_simp

/-- `2 N_t ε_t = |κ|²`. -/
theorem two_mul_cuspN_mul_cuspEps {ω : N} (hω : 0 < b ω ω) (k : ℝ) {t : ℝ} (ht : t ≠ 0) :
    2 * cuspN b k ω t * cuspEps b k ω t = k ^ 2 := by
  have h0 := (normω_pos hω).ne'
  simp only [cuspN, cuspEps]
  field_simp

theorem pairing_corankUnit_fPrime (β : N) : pairing b corankUnit (fPrime b β) = 1 := by
  simp [corankUnit, fPrime, pairing]

theorem pairing_fPrime_fPrime (β : N) : pairing b (fPrime b β) (fPrime b β) = 0 := by
  simp only [fPrime, Prod.neg_mk, pairing_mk, map_neg, LinearMap.neg_apply]
  ring

theorem pairing_unitW_unitW {β ω : N} (hω : 0 < b ω ω) :
    pairing b (unitW b β ω) (unitW b β ω) = 1 := by
  have h1 := normω_sq hω
  have h0 := (normω_pos hω).ne'
  simp only [unitW, expIm, Prod.smul_mk, smul_eq_mul, pairing_mk, map_smul,
    LinearMap.smul_apply, mul_zero]
  rw [← h1]
  field_simp
  ring

theorem pairing_unitW_corankUnit (β ω : N) : pairing b (unitW b β ω) corankUnit = 0 := by
  simp [unitW, expIm, corankUnit, pairing]

theorem pairing_unitW_fPrime (hb : ∀ x y, b x y = b y x) (β ω : N) :
    pairing b (unitW b β ω) (fPrime b β) = 0 := by
  have := hb ω β
  simp only [unitW, expIm, fPrime, Prod.smul_mk, smul_eq_mul, Prod.neg_mk,
    pairing_mk, map_smul, map_neg, LinearMap.smul_apply, mul_zero,
    zero_mul, sub_zero]
  rw [this]
  ring

/-! ### The charge along the ray -/

variable (b) in
/-- The charge `Z_t(v) = (exp(β + itω), v)`, with real part `(Re exp(β + itω), v)` and imaginary
part `(Im exp(β + itω), v)`. -/
def cuspCharge (β ω : N) (t : ℝ) (v : MukaiLattice ℝ N) : ℂ :=
  ⟨pairing b (expRe b β (t • ω)) v, pairing b (expIm b β (t • ω)) v⟩

theorem cuspCharge_re (β ω : N) (t : ℝ) (v : MukaiLattice ℝ N) :
    (cuspCharge b β ω t v).re =
      (b β v.2.1 - v.2.2 - v.1 * b β β / 2) + v.1 * b ω ω / 2 * t ^ 2 := by
  obtain ⟨r, D, s⟩ := v
  simp only [cuspCharge, expRe, pairing_mk, map_smul, LinearMap.smul_apply, smul_eq_mul]
  ring

theorem cuspCharge_im (β ω : N) (t : ℝ) (v : MukaiLattice ℝ N) :
    (cuspCharge b β ω t v).im = t * (b ω v.2.1 - v.1 * b β ω) := by
  obtain ⟨r, D, s⟩ := v
  simp only [cuspCharge, expIm, pairing_mk, map_smul, LinearMap.smul_apply, smul_eq_mul]
  ring

/-- `√(t² B) = t √B` for `t ≥ 0`. -/
lemma sqrt_eq_mul_sqrt {t A B : ℝ} (ht : 0 ≤ t) (hA : A = t ^ 2 * B) : √A = t * √B := by
  rw [hA, Real.sqrt_mul (sq_nonneg t), Real.sqrt_sq ht]

/-- **Rank `r ≠ 0`: linear growth.** `λ_t |Z_t(v)| / t → |κ| |ω| |r|/2` as `t → ∞`. -/
theorem tendsto_cuspCharge_of_rank_ne_zero {β ω : N} (hω : 0 < b ω ω) (k : ℝ)
    (v : MukaiLattice ℝ N) :
    Tendsto (fun t => cuspEps b k ω t * ‖cuspCharge b β ω t v‖ / t) atTop
      (𝓝 (k * normω b ω * |v.1| / 2)) := by
  have h1 := normω_sq hω
  have h0 := (normω_pos hω).ne'
  set c := b β v.2.1 - v.2.2 - v.1 * b β β / 2 with hc
  set e := b ω v.2.1 - v.1 * b β ω with he
  set g : ℝ → ℝ := fun u => k / normω b ω * √((c * u ^ 2 + v.1 * b ω ω / 2) ^ 2 + (e * u) ^ 2)
  have hg : Tendsto g (𝓝 0) (𝓝 (k * normω b ω * |v.1| / 2)) := by
    have hcont : Continuous g := by fun_prop
    convert hcont.tendsto 0 using 2
    simp only [g]
    rw [show (c * 0 ^ 2 + v.1 * b ω ω / 2) ^ 2 + (e * 0) ^ 2 = (v.1 * b ω ω / 2) ^ 2 by ring,
      Real.sqrt_sq_eq_abs, abs_div, abs_mul, abs_of_pos hω, abs_two, ← h1]
    field_simp
  refine (hg.comp tendsto_inv_atTop_zero).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with t ht
  simp only [Function.comp_apply, g, cuspEps]
  rw [Complex.norm_def, Complex.normSq_apply, cuspCharge_re, cuspCharge_im, ← hc, ← he]
  have hA : (c + v.1 * b ω ω / 2 * t ^ 2) * (c + v.1 * b ω ω / 2 * t ^ 2) + t * e * (t * e) =
      (t ^ 2) ^ 2 * ((c * t⁻¹ ^ 2 + v.1 * b ω ω / 2) ^ 2 + (e * t⁻¹) ^ 2) := by
    field_simp
  rw [sqrt_eq_mul_sqrt (sq_nonneg t) hA]
  field_simp

/-- **Rank zero: a bounded limit.** For `v = (0, D, s)`, `λ_t |Z_t(v)| → |κ| |ω·D|/|ω|` as
`t → ∞`. -/
theorem tendsto_cuspCharge_of_rank_eq_zero {β ω : N} (hω : 0 < b ω ω) (k : ℝ)
    {v : MukaiLattice ℝ N} (hr : v.1 = 0) :
    Tendsto (fun t => cuspEps b k ω t * ‖cuspCharge b β ω t v‖) atTop
      (𝓝 (k * |b ω v.2.1| / normω b ω)) := by
  have h0 := (normω_pos hω).ne'
  set c := b β v.2.1 - v.2.2 with hc
  set d := b ω v.2.1 with hd
  set g : ℝ → ℝ := fun u => k / normω b ω * √((c * u) ^ 2 + d ^ 2)
  have hg : Tendsto g (𝓝 0) (𝓝 (k * |d| / normω b ω)) := by
    have hcont : Continuous g := by fun_prop
    convert hcont.tendsto 0 using 2
    simp only [g, mul_zero, zero_pow two_ne_zero, zero_add, Real.sqrt_sq_eq_abs]
    ring
  refine (hg.comp tendsto_inv_atTop_zero).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with t ht
  simp only [Function.comp_apply, g, cuspEps]
  rw [Complex.norm_def, Complex.normSq_apply, cuspCharge_re, cuspCharge_im]
  simp only [hr, zero_mul, zero_div, sub_zero, add_zero]
  rw [← hc, ← hd]
  have hA : c * c + t * d * (t * d) = t ^ 2 * ((c * t⁻¹) ^ 2 + d ^ 2) := by
    field_simp
  rw [sqrt_eq_mul_sqrt ht.le hA]
  field_simp

/-- **Rank zero and degree zero: decay.** For `v = (0, D, s)` with `ω·D = 0`,
`λ_t |Z_t(v)| → 0`. -/
theorem tendsto_cuspCharge_of_degree_eq_zero {β ω : N} (hω : 0 < b ω ω) (k : ℝ)
    {v : MukaiLattice ℝ N} (hr : v.1 = 0) (hd : b ω v.2.1 = 0) :
    Tendsto (fun t => cuspEps b k ω t * ‖cuspCharge b β ω t v‖) atTop (𝓝 0) := by
  simpa [hd] using tendsto_cuspCharge_of_rank_eq_zero (β := β) hω k hr

/-! ### Over the isotropic plane of a point and a fibre -/

variable (b) in
/-- The charge `(exp(iη), v)` for `η = x f + y ω₀`: `exp(iη) = (1, iη, -η²/2)`. -/
def isotropicCharge (f ω₀ : N) (x y : ℝ) (v : MukaiLattice ℝ N) : ℂ :=
  ⟨pairing b (1, 0, -b (x • f + y • ω₀) (x • f + y • ω₀) / 2) v,
    pairing b (0, x • f + y • ω₀, 0) v⟩

/-- **The limit over the isotropic plane of `pt` and a fibre class.** For `f² = 0`,
`m = f·ω₀ ≠ 0` and `y ≠ 0`, the charge of `exp(i(xf + yω₀))` divided by `-xym` tends, as
`x → ∞`, to `-r - i (f·D)/(ym)` on `v = (r, D, s)`: the pairing with `pt + τ (0, f, 0)`,
`τ = -i/(ym)`. -/
theorem tendsto_isotropicPlane (hb : ∀ x y, b x y = b y x) {f ω₀ : N} (hf : b f f = 0)
    {y : ℝ} (hy : y ≠ 0) (hm : b f ω₀ ≠ 0) (v : MukaiLattice ℝ N) :
    Tendsto (fun x : ℝ => (((-(x * y * b f ω₀))⁻¹ : ℝ) : ℂ) * isotropicCharge b f ω₀ x y v) atTop
      (𝓝 ⟨-v.1, -(b f v.2.1) / (y * b f ω₀)⟩) := by
  set m := b f ω₀
  obtain ⟨r, D, s⟩ := v
  have hsym := hb ω₀ f
  set A := (s - r * y ^ 2 * b ω₀ ω₀ / 2) / (y * m)
  set B := -(b ω₀ D) / m
  have hlim : Tendsto (fun u : ℝ => (((-r + A * u : ℝ) : ℂ) +
      ((-(b f D) / (y * m) + B * u : ℝ) : ℂ) * Complex.I)) (𝓝 0)
      (𝓝 ⟨-r, -(b f D) / (y * m)⟩) := by
    have hcont : Continuous (fun u : ℝ => (((-r + A * u : ℝ) : ℂ) +
        ((-(b f D) / (y * m) + B * u : ℝ) : ℂ) * Complex.I)) := by fun_prop
    convert hcont.tendsto 0 using 2
    apply Complex.ext <;> simp only [Complex.add_re, Complex.add_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im] <;> ring
  refine (hlim.comp tendsto_inv_atTop_zero).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with x hx
  have hx0 := hx.ne'
  simp only [Function.comp_apply, isotropicCharge]
  apply Complex.ext
  · simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, pairing_mk, map_add, map_smul,
      LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, hf, hsym, map_zero,
      LinearMap.zero_apply]
    simp only [A]
    field_simp
    ring
  · simp only [Complex.add_im, Complex.ofReal_re, Complex.mul_im, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, pairing_mk, map_add, map_smul,
      LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, map_zero, LinearMap.zero_apply]
    simp only [B]
    field_simp
    ring

end Mukai
