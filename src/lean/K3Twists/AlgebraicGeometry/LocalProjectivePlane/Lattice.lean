/-
Copyright (c) 2026 Chris Dare. All rights reserved.
Released under the MIT license.
-/
import Mathlib.Analysis.Complex.Basic
import Mathlib.Algebra.Group.End
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Topology.Algebra.Order.LiminfLimsup

/-!
# The lattice of the local projective plane

Let `X` be the total space of the canonical bundle of the projective plane and `D₀` the derived
category of coherent sheaves on `X` supported on the zero section. Its numerical lattice is `ℤ³`,
with co-ordinates `(r, d, c)` given by the Chern character of the push-forward to the plane, in
which `r`, `d` and `c - d/2` are integers (Bayer–Macrì, *The space of stability conditions on the
local projective plane*, Duke Math. J. 160 (2011), arXiv:0912.0043, §1.9). This file sets up that
lattice and everything about the plane which is arithmetic in it.

* `PlaneClass`: the lattice, stored as `(r, d, n)` with `c = n + d/2`; `point` is the class
  `(0, 0, 1)` of a skyscraper sheaf and `lineBundle j` the class `(1, j, j²/2)` of `i_* 𝒪(j)`.
* `euler`: the Euler form `χ(v, w) = 3(r_v d_w - r_w d_v)`, whose radical is `ℤ · point`
  (`euler_eq_zero_iff`).
* `twistT`, `tensorL`: the actions on classes of the spherical twist at `i_* 𝒪` and of the tensor
  product with `π^* 𝒪(1)`; both fix `point`, and on `(r, d)` they act by the matrices
  `matT = !![1, -3; 0, 1]` and `matL = !![1, 0; 1, 1]`.
* `charge a b`: the central charge `Z_{a,b} = -c + a d + b r`, with `Z_{a,b}(point) = -1` and
  `Im Z_{a,b} = Im a · (d - B r)` for `B = -Im b / Im a`.
* `DrezetLePotier`: the function `δ_∞` of Drézet and Le Potier with the slopes of the exceptional
  bundles, as data with the accumulation property; `DrezetLePotier.delta` is the function `δ`.
* `DrezetLePotier.geo`: the region `Geo` of pairs `(a, b)` with `Im a > 0` and
  `Re b + B Re a > B²/2 - δ(B)`.

## Main results

* `point_eq_lineBundle`: `point = [𝒪(-1)] - 2[𝒪] + [𝒪(1)]`.
* `euler_eq_zero_iff`: the radical of the Euler form is spanned by the class of a point.
* `twistT_eq`: the twist acts by `v ↦ v - χ([𝒪], v)[𝒪]`.
* `charge_twistTPow_neg`: `Z_{a - 3nb, b} ∘ T^{-n} = Z_{a,b}`: one charge for all the twisted
  conditions of the slit.
* `DrezetLePotier.eventually_le_delta`: `liminf_{u → B, u ≠ B} δ(u) ≥ δ_∞(B)`.
* `DrezetLePotier.mem_geo_sub`: `(a - 3nb, b) ∈ Geo` for real `b > 0` and `Im a > 0`.
* `charge_slit_tip`: the value of `Z_{i, 3/8 - 3i/4}` composed with the class action of the twist
  at `i_* 𝒪(1)`, and the real-linear map which carries it to `-c + i d`.
* `abs_add_re_ge`, `eventually_abs_sub_lt`: the two inequalities of the complex plane behind the
  rank gap and behind the comparison of two norms over one charge.

## Tags

local projective plane, exceptional bundle, Drézet–Le Potier, Bayer–Macrì, central charge
-/

noncomputable section

open Filter Topology

namespace LocalProjectivePlane

/-! ### The lattice -/

/-- The lattice `K(D₀) ≅ ℤ³` of the local projective plane. A class with Chern character
`(r, d, c)` is stored as `(r, d, n)` with `c = n + d/2`, so that all three entries are integers. -/
abbrev PlaneClass := ℤ × ℤ × ℤ

namespace PlaneClass

/-- The rank `r`. -/
def rk (v : PlaneClass) : ℤ := v.1

/-- The degree `d`. -/
def deg (v : PlaneClass) : ℤ := v.2.1

/-- The integer `n = c - d/2`. -/
def nn (v : PlaneClass) : ℤ := v.2.2

/-- The third co-ordinate `c = ch₂`, a half-integer. -/
def ch2 (v : PlaneClass) : ℝ := v.2.2 + (v.2.1 : ℝ) / 2

@[simp] lemma rk_mk (r d n : ℤ) : rk (r, d, n) = r := rfl
@[simp] lemma deg_mk (r d n : ℤ) : deg (r, d, n) = d := rfl
@[simp] lemma ch2_mk (r d n : ℤ) : ch2 (r, d, n) = n + (d : ℝ) / 2 := rfl

@[simp] lemma rk_zero : rk 0 = 0 := rfl
@[simp] lemma deg_zero : deg 0 = 0 := rfl
@[simp] lemma ch2_zero : ch2 0 = 0 := by simp [ch2]
@[simp] lemma rk_add (v w : PlaneClass) : rk (v + w) = rk v + rk w := rfl
@[simp] lemma deg_add (v w : PlaneClass) : deg (v + w) = deg v + deg w := rfl
@[simp] lemma ch2_add (v w : PlaneClass) : ch2 (v + w) = ch2 v + ch2 w := by
  simp only [ch2, Prod.snd_add, Prod.fst_add, Int.cast_add]; ring
@[simp] lemma rk_neg (v : PlaneClass) : rk (-v) = -rk v := rfl
@[simp] lemma deg_neg (v : PlaneClass) : deg (-v) = -deg v := rfl
@[simp] lemma ch2_neg (v : PlaneClass) : ch2 (-v) = -ch2 v := by
  simp only [ch2, Prod.snd_neg, Prod.fst_neg, Int.cast_neg]; ring
@[simp] lemma rk_zsmul (k : ℤ) (v : PlaneClass) : rk (k • v) = k * rk v := rfl
@[simp] lemma deg_zsmul (k : ℤ) (v : PlaneClass) : deg (k • v) = k * deg v := rfl
@[simp] lemma ch2_zsmul (k : ℤ) (v : PlaneClass) : ch2 (k • v) = k * ch2 v := by
  simp only [ch2, Prod.smul_snd, Prod.smul_fst, smul_eq_mul, Int.cast_mul]; ring

/-- A class is determined by its rank, degree and `ch₂`. -/
lemma ext_ch {v w : PlaneClass} (hr : rk v = rk w) (hd : deg v = deg w) (hc : ch2 v = ch2 w) :
    v = w := by
  obtain ⟨r, d, n⟩ := v
  obtain ⟨r', d', n'⟩ := w
  simp only [rk_mk, deg_mk, ch2_mk] at hr hd hc
  subst hr hd
  have : (n : ℝ) = n' := by linarith
  simp only [Prod.mk.injEq, true_and]
  exact_mod_cast this

/-- The class `(0, 0, 1)` of a skyscraper sheaf `k(z)`. -/
def point : PlaneClass := (0, 0, 1)

@[simp] lemma rk_point : rk point = 0 := rfl
@[simp] lemma deg_point : deg point = 0 := rfl
@[simp] lemma ch2_point : ch2 point = 1 := by simp [point, ch2]

/-- The class `(1, j, j²/2)` of the push-forward `i_* 𝒪(j)` of a line bundle on the zero
section. -/
def lineBundle (j : ℤ) : PlaneClass := (1, j, j * (j - 1) / 2)

@[simp] lemma rk_lineBundle (j : ℤ) : rk (lineBundle j) = 1 := rfl
@[simp] lemma deg_lineBundle (j : ℤ) : deg (lineBundle j) = j := rfl

@[simp] lemma ch2_lineBundle (j : ℤ) : ch2 (lineBundle j) = (j : ℝ) ^ 2 / 2 := by
  have h2 : (2 : ℤ) ∣ j * (j - 1) := (Int.even_mul_pred_self j).two_dvd
  have : ((j * (j - 1) / 2 : ℤ) : ℝ) = (j : ℝ) * (j - 1) / 2 := by
    rw [Int.cast_div h2 (by norm_num)]; push_cast; ring
  simp only [lineBundle, ch2, this]; ring

/-- The class of a point is `[𝒪(-1)] - 2[𝒪] + [𝒪(1)]`. -/
theorem point_eq_lineBundle : point = lineBundle (-1) - 2 • lineBundle 0 + lineBundle 1 := by
  decide

/-! ### The Euler form -/

/-- The Euler form `χ(v, w) = 3(r_v d_w - r_w d_v)` of `D₀`, a skew form. -/
def euler (v w : PlaneClass) : ℤ := 3 * (rk v * deg w - rk w * deg v)

lemma euler_antisymm (v w : PlaneClass) : euler v w = -euler w v := by
  simp only [euler]; ring

/-- The radical of the Euler form is spanned by the class of a point. -/
theorem euler_eq_zero_iff (v : PlaneClass) : (∀ w, euler v w = 0) ↔ ∃ k : ℤ, v = k • point := by
  constructor
  · intro h
    have h1 := h (1, 0, 0)
    have h2 := h (0, 1, 0)
    simp only [euler, rk, deg] at h1 h2
    refine ⟨v.2.2, ?_⟩
    obtain ⟨r, d, n⟩ := v
    simp only at h1 h2
    have hr : r = 0 := by linarith
    have hd : d = 0 := by linarith
    subst hr hd
    simp [point]
  · rintro ⟨k, rfl⟩ w
    simp only [euler, rk_zsmul, deg_zsmul, rk_point, deg_point]; ring

/-- The classes of `𝒪(-1)`, `𝒪` and `𝒪(1)` form a basis of the lattice: every class is an
integral combination of them. -/
theorem exists_lineBundle_combination (v : PlaneClass) :
    ∃ x y z : ℤ, v = x • lineBundle (-1) + y • lineBundle 0 + z • lineBundle 1 := by
  obtain ⟨r, d, n⟩ := v
  -- `lineBundle (-1) = (1, -1, 1)`, `lineBundle 0 = (1, 0, 0)`, `lineBundle 1 = (1, 1, 0)`.
  refine ⟨n, r - d - 2 * n, d + n, ?_⟩
  have h1 : lineBundle (-1) = (1, -1, 1) := by decide
  have h2 : lineBundle 0 = (1, 0, 0) := by decide
  have h3 : lineBundle 1 = (1, 1, 0) := by decide
  rw [h1, h2, h3]
  simp only [Prod.smul_mk, smul_eq_mul, Prod.mk_add_mk, Prod.mk.injEq]
  refine ⟨by ring, by ring, by ring⟩

/-! ### The generators of `Γ₁(3)` on classes -/

/-- The action on classes of the spherical twist at `i_* 𝒪`: `(r, d, c) ↦ (r - 3d, d, c)`. -/
def twistT : PlaneClass ≃+ PlaneClass where
  toFun v := (v.1 - 3 * v.2.1, v.2.1, v.2.2)
  invFun v := (v.1 + 3 * v.2.1, v.2.1, v.2.2)
  left_inv v := by obtain ⟨r, d, n⟩ := v; simp
  right_inv v := by obtain ⟨r, d, n⟩ := v; simp
  map_add' v w := by
    obtain ⟨r, d, n⟩ := v; obtain ⟨r', d', n'⟩ := w
    simp only [Prod.mk_add_mk, Prod.mk.injEq, and_true]; ring

/-- The action on classes of the tensor product with `π^* 𝒪(1)`:
`(r, d, c) ↦ (r, d + r, c + d + r/2)`. -/
def tensorL : PlaneClass ≃+ PlaneClass where
  toFun v := (v.1, v.2.1 + v.1, v.2.2 + v.2.1)
  invFun v := (v.1, v.2.1 - v.1, v.2.2 - v.2.1 + v.1)
  left_inv v := by obtain ⟨r, d, n⟩ := v; simp only [Prod.mk.injEq, true_and]; constructor <;> ring
  right_inv v := by obtain ⟨r, d, n⟩ := v; simp only [Prod.mk.injEq, true_and]; constructor <;> ring
  map_add' v w := by
    obtain ⟨r, d, n⟩ := v; obtain ⟨r', d', n'⟩ := w
    simp only [Prod.mk_add_mk, Prod.mk.injEq, true_and]; constructor <;> ring

@[simp] lemma rk_twistT (v : PlaneClass) : rk (twistT v) = rk v - 3 * deg v := rfl
@[simp] lemma deg_twistT (v : PlaneClass) : deg (twistT v) = deg v := rfl
@[simp] lemma ch2_twistT (v : PlaneClass) : ch2 (twistT v) = ch2 v := rfl
@[simp] lemma rk_tensorL (v : PlaneClass) : rk (tensorL v) = rk v := rfl
@[simp] lemma deg_tensorL (v : PlaneClass) : deg (tensorL v) = deg v + rk v := rfl
@[simp] lemma ch2_tensorL (v : PlaneClass) : ch2 (tensorL v) = ch2 v + deg v + (rk v : ℝ) / 2 := by
  simp only [ch2, tensorL, AddEquiv.coe_mk, Equiv.coe_fn_mk, rk, deg, Int.cast_add]; ring

/-- The twist at `i_* 𝒪` acts by `v ↦ v - χ([𝒪], v)[𝒪]`. -/
theorem twistT_eq (v : PlaneClass) : twistT v = v - euler (lineBundle 0) v • lineBundle 0 := by
  obtain ⟨r, d, n⟩ := v
  simp only [twistT, euler, lineBundle, AddEquiv.coe_mk, Equiv.coe_fn_mk, rk, deg]
  simp only [Prod.smul_mk, smul_eq_mul, Prod.mk_sub_mk, Prod.mk.injEq]
  refine ⟨by ring, by ring, by norm_num⟩

@[simp] lemma twistT_point : twistT point = point := rfl
@[simp] lemma tensorL_point : tensorL point = point := rfl

/-- The twist preserves the Euler form. -/
lemma euler_twistT (v w : PlaneClass) : euler (twistT v) (twistT w) = euler v w := by
  simp only [euler, rk_twistT, deg_twistT]; ring

/-- The tensor product with `π^* 𝒪(1)` preserves the Euler form. -/
lemma euler_tensorL (v w : PlaneClass) : euler (tensorL v) (tensorL w) = euler v w := by
  simp only [euler, rk_tensorL, deg_tensorL]; ring

/-- `T^n` on classes, for every integer `n`: `(r, d, c) ↦ (r - 3nd, d, c)`. -/
def twistTPow (n : ℤ) (v : PlaneClass) : PlaneClass := (rk v - 3 * n * deg v, deg v, v.2.2)

@[simp] lemma twistTPow_zero (v : PlaneClass) : twistTPow 0 v = v := by
  obtain ⟨r, d, m⟩ := v; simp [twistTPow, rk, deg]

lemma twistTPow_one (v : PlaneClass) : twistTPow 1 v = twistT v := by
  obtain ⟨r, d, m⟩ := v; simp [twistTPow, twistT, rk, deg]

lemma twistTPow_add (m n : ℤ) (v : PlaneClass) :
    twistTPow (m + n) v = twistTPow m (twistTPow n v) := by
  obtain ⟨r, d, k⟩ := v
  simp only [twistTPow, rk, deg, Prod.mk.injEq, and_true]; ring

/-- The pair `(r, d)`: the image in `Λ/ℤ · point`. -/
def rd (v : PlaneClass) : Fin 2 → ℤ := ![rk v, deg v]

/-- `A(T)`: the twist at `i_* 𝒪` on `Λ/ℤ · point`. -/
def matT : Matrix (Fin 2) (Fin 2) ℤ := !![1, -3; 0, 1]

/-- `A(L)`: the tensor product with `π^* 𝒪(1)` on `Λ/ℤ · point`. -/
def matL : Matrix (Fin 2) (Fin 2) ℤ := !![1, 0; 1, 1]

lemma rd_twistT (v : PlaneClass) : rd (twistT v) = matT.mulVec (rd v) := by
  ext i; fin_cases i <;> simp [rd, matT, Matrix.mulVec, dotProduct, Fin.sum_univ_two]; ring

lemma rd_tensorL (v : PlaneClass) : rd (tensorL v) = matL.mulVec (rd v) := by
  ext i; fin_cases i <;> simp [rd, matL, Matrix.mulVec, dotProduct, Fin.sum_univ_two]; ring

end PlaneClass

open PlaneClass

/-! ### Central charges -/

/-- The central charge `Z_{a,b}(v) = -c + a d + b r`. -/
def charge (a b : ℂ) (v : PlaneClass) : ℂ := -(ch2 v : ℂ) + a * deg v + b * rk v

/-- The central charge as an additive map. -/
def chargeHom (a b : ℂ) : PlaneClass →+ ℂ where
  toFun := charge a b
  map_zero' := by simp [charge]
  map_add' v w := by simp only [charge, ch2_add, deg_add, rk_add]; push_cast; ring

@[simp] lemma charge_point (a b : ℂ) : charge a b point = -1 := by simp [charge]

/-- The parameter `B = -Im b / Im a`. -/
def slopeParam (a b : ℂ) : ℝ := -b.im / a.im

/-- `Im Z_{a,b} = Im a · (d - B r)`. -/
theorem im_charge (a b : ℂ) (ha : a.im ≠ 0) (v : PlaneClass) :
    (charge a b v).im = a.im * (deg v - slopeParam a b * rk v) := by
  simp only [charge, slopeParam, Complex.add_im, Complex.neg_im, Complex.ofReal_im,
    Complex.mul_im, Complex.intCast_re, Complex.intCast_im, mul_zero, neg_zero, zero_add]
  field_simp
  ring

/-- **One charge for the twisted conditions.** For every integer `n`,
`Z_{a - 3nb, b} ∘ T^{-n} = Z_{a,b}` on classes. -/
theorem charge_twistTPow_neg (a b : ℂ) (n : ℤ) (v : PlaneClass) :
    charge (a - 3 * n * b) b (twistTPow (-n) v) = charge a b v := by
  simp only [twistTPow]
  obtain ⟨r, d, m⟩ := v
  simp only [charge, ch2_mk, deg_mk, rk_mk]
  push_cast
  ring

/-- The class action `v ↦ v - 3(d - r)[𝒪(1)]` of the spherical twist at `i_* 𝒪(1)`. -/
def twistAtOne (v : PlaneClass) : PlaneClass := v - (3 * (deg v - rk v)) • lineBundle 1

/-- **The tip of the slit.** With `(a, b) = (i, 3/8 - 3i/4)`, the charge `Z_{a,b}` composed with
the class action of the twist at `i_* 𝒪(1)` is `-c + (3/8 + i/4) d`; it vanishes on the class of
`i_* 𝒪`. -/
theorem charge_slit_tip (v : PlaneClass) :
    charge Complex.I (3 / 8 - 3 / 4 * Complex.I) (twistAtOne v) =
      -(ch2 v : ℂ) + (3 / 8 + Complex.I / 4) * deg v := by
  have h1 : lineBundle 1 = (1, 1, 0) := by decide
  obtain ⟨r, d, m⟩ := v
  simp only [twistAtOne, h1, charge, ch2, rk, deg, Prod.smul_mk, smul_eq_mul, Prod.mk_sub_mk]
  push_cast
  ring

/-- The real-linear map `g` of `ℂ` with `g(1) = 1` and `g(i) = -3/2 + 4i`, which preserves the
orientation (its determinant is `4`). -/
def slitTipMap (z : ℂ) : ℂ := z.re + z.im * (-3 / 2 + 4 * Complex.I)

/-- `g ∘ (−c + (3/8 + i/4) d) = −c + i d`. -/
theorem slitTipMap_charge (c d : ℝ) :
    slitTipMap (-(c : ℂ) + (3 / 8 + Complex.I / 4) * d) = -(c : ℂ) + Complex.I * d := by
  apply Complex.ext <;> simp [slitTipMap] <;> ring

/-! ### Two inequalities in the complex plane -/

/-- **The gap of a point to the left.** `|ζ| + Re ζ ≥ (Im ζ)² / (2|ζ|)` when `Re ζ < 0`. This is
the inequality which turns a bound `(Im ζ)² ≥ ε₀ |ζ|` into `|ζ| + Re ζ ≥ ε₀/2`. -/
theorem abs_add_re_ge (ζ : ℂ) (hζ : ζ.re < 0) :
    ζ.im ^ 2 / (2 * ‖ζ‖) ≤ ‖ζ‖ + ζ.re := by
  have hn : |ζ.re| ≤ ‖ζ‖ := Complex.abs_re_le_norm ζ
  have hpos : 0 < ‖ζ‖ := by
    have : 0 < |ζ.re| := abs_pos.mpr hζ.ne
    linarith
  have hsq : ‖ζ‖ ^ 2 = ζ.re ^ 2 + ζ.im ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
  rw [div_le_iff₀ (by positivity)]
  have hre : -ζ.re ≤ ‖ζ‖ := by rw [abs_of_neg hζ] at hn; exact hn
  -- `(|ζ| + Re ζ)(|ζ| - Re ζ) = (Im ζ)²` and `|ζ| - Re ζ ≤ 2|ζ|`.
  have hge : 0 ≤ ‖ζ‖ + ζ.re := by
    have := Complex.re_le_norm ζ
    nlinarith [Complex.abs_re_le_norm ζ, sq_nonneg ζ.im]
  nlinarith

/-- **The two norms over one charge.** For `Im a ≠ 0` and every `ε > 0`, eventually in
`c → +∞` one has `|a - c| < c - Re a + ε`: the gap `|a - c| - (c - Re a)` tends to zero. -/
theorem eventually_abs_sub_lt (a : ℂ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ c : ℝ in atTop, ‖a - c‖ < c - a.re + ε := by
  filter_upwards [eventually_gt_atTop (a.re + (a.im ^ 2 + 1) / ε)] with c hc
  have hx : 0 < c - a.re := by
    have : 0 < (a.im ^ 2 + 1) / ε := by positivity
    linarith
  set x := c - a.re with hxdef
  have hnorm : ‖a - c‖ ^ 2 = x ^ 2 + a.im ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.ofReal_re, Complex.sub_im, Complex.ofReal_im, sub_zero]
    rw [hxdef]; ring
  have hxε : a.im ^ 2 < x * ε := by
    have h1 : (a.im ^ 2 + 1) / ε < x := by linarith
    rw [div_lt_iff₀ hε] at h1; linarith
  have hpos : 0 ≤ ‖a - c‖ := norm_nonneg _
  nlinarith [sq_nonneg (x + ε), sq_nonneg ‖a - c‖]

/-! ### The function of Drézet and Le Potier and the region `Geo` -/

/-- The slopes of the exceptional bundles on the plane with the function `δ_∞` of Drézet and Le
Potier (Drézet–Le Potier, *Fibrés stables et fibrés exceptionnels sur P₂*, Ann. Sci. ÉNS 18
(1985); as used in Bayer–Macrì, arXiv:0912.0043, §2, Theorem 2.3 and Appendix A).
The exceptional bundle of slope `α` has rank the denominator of `α` and discriminant
`Δ_α = (1 - r_α⁻²)/2` (Bayer–Macrì, Theorem A.2). -/
structure DrezetLePotier where
  /-- The slopes of the exceptional bundles. -/
  slopes : Set ℚ
  /-- Every integer is a slope (of a line bundle). -/
  int_mem : ∀ k : ℤ, (k : ℚ) ∈ slopes
  /-- The function `δ_∞`. -/
  deltaInf : ℝ → ℝ
  continuous_deltaInf : Continuous deltaInf
  half_le_deltaInf : ∀ B, 1 / 2 ≤ deltaInf B
  deltaInf_le_one : ∀ B, deltaInf B ≤ 1
  /-- The accumulation property (Bayer–Macrì, Theorem 2.3, last assertion): discriminants of
  exceptional bundles whose slopes converge to `B` from either side have lower limit at least
  `δ_∞(B)`. Stated with the punctured neighbourhood: for every `ε > 0`, the exceptional slopes
  `α ≠ B` near `B` have `Δ_α ≥ δ_∞(B) - ε`. -/
  accumulation : ∀ (B : ℝ) {ε : ℝ}, 0 < ε → ∃ η > 0, ∀ α ∈ slopes,
    (α : ℝ) ≠ B → |(α : ℝ) - B| < η → deltaInf B - ε ≤ (1 - 1 / ((α.den : ℝ) ^ 2)) / 2

namespace DrezetLePotier

variable (D : DrezetLePotier)

/-- The discriminant `Δ_α = (1 - r_α⁻²)/2` of the exceptional bundle of slope `α`. -/
def disc (α : ℚ) : ℝ := (1 - 1 / ((α.den : ℝ) ^ 2)) / 2

lemma disc_nonneg (α : ℚ) : 0 ≤ disc α := by
  unfold disc
  have h : (1 : ℝ) ≤ (α.den : ℝ) ^ 2 := by
    have : (1 : ℝ) ≤ α.den := by exact_mod_cast α.pos
    nlinarith
  have : 1 / (α.den : ℝ) ^ 2 ≤ 1 := by rw [div_le_one (by positivity)]; exact h
  linarith

lemma disc_lt_half (α : ℚ) : disc α < 1 / 2 := by
  unfold disc
  have : 0 < 1 / (α.den : ℝ) ^ 2 := by have := α.pos; positivity
  linarith

/-- The function `δ`: `Δ_B` at the slope of an exceptional bundle, `δ_∞(B)` elsewhere. -/
def delta (B : ℝ) : ℝ := by
  classical
  exact if h : ∃ α ∈ D.slopes, (α : ℝ) = B then disc h.choose else D.deltaInf B

lemma delta_of_mem {α : ℚ} (hα : α ∈ D.slopes) : D.delta α = disc α := by
  classical
  have h : ∃ β ∈ D.slopes, (β : ℝ) = α := ⟨α, hα, rfl⟩
  simp only [delta, h, ↓reduceDIte]
  have := h.choose_spec.2
  rw [show h.choose = α from by exact_mod_cast this]

lemma delta_of_not_mem {B : ℝ} (hB : ¬∃ α ∈ D.slopes, (α : ℝ) = B) :
    D.delta B = D.deltaInf B := by
  classical
  simp only [delta, hB, ↓reduceDIte]

lemma delta_le_deltaInf (B : ℝ) : D.delta B ≤ D.deltaInf B := by
  classical
  by_cases h : ∃ α ∈ D.slopes, (α : ℝ) = B
  · obtain ⟨α, hα, rfl⟩ := h
    rw [D.delta_of_mem hα]
    linarith [disc_lt_half α, D.half_le_deltaInf α]
  · rw [D.delta_of_not_mem h]

lemma delta_nonneg (B : ℝ) : 0 ≤ D.delta B := by
  classical
  by_cases h : ∃ α ∈ D.slopes, (α : ℝ) = B
  · obtain ⟨α, hα, rfl⟩ := h
    rw [D.delta_of_mem hα]; exact disc_nonneg α
  · rw [D.delta_of_not_mem h]; linarith [D.half_le_deltaInf B]

lemma delta_le_one (B : ℝ) : D.delta B ≤ 1 := (D.delta_le_deltaInf B).trans (D.deltaInf_le_one B)

/-- **The lower limit of `δ`.** `liminf_{u → B, u ≠ B} δ(u) ≥ δ_∞(B)`: for every `ε > 0`, every
`u ≠ B` close enough to `B` has `δ(u) ≥ δ_∞(B) - ε`. -/
theorem eventually_le_delta (B : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ u in 𝓝[≠] B, D.deltaInf B - ε ≤ D.delta u := by
  classical
  obtain ⟨η, hη, hacc⟩ := D.accumulation B hε
  have hcont : ∀ᶠ u in 𝓝 B, D.deltaInf B - ε < D.deltaInf u :=
    (D.continuous_deltaInf.tendsto B).eventually (lt_mem_nhds (by linarith))
  have hball : ∀ᶠ u in 𝓝 B, |u - B| < η := by
    have : Metric.ball B η ∈ 𝓝 B := Metric.ball_mem_nhds B hη
    filter_upwards [this] with u hu
    simpa [Real.dist_eq] using hu
  filter_upwards [nhdsWithin_le_nhds hcont, nhdsWithin_le_nhds hball, self_mem_nhdsWithin]
    with u hu hub hne
  by_cases h : ∃ α ∈ D.slopes, (α : ℝ) = u
  · obtain ⟨α, hα, rfl⟩ := h
    rw [D.delta_of_mem hα]
    exact hacc α hα hne hub
  · rw [D.delta_of_not_mem h]; exact hu.le

/-- The region `Geo ⊂ ℂ²` of Bayer and Macrì: `Im a > 0` and `Re b + B Re a > B²/2 - δ(B)` with
`B = -Im b / Im a` (Bayer–Macrì, Definition 2.4, with the two inequalities combined, since
`Δ_B < 1/2 ≤ δ_∞(B)`). -/
def geo : Set (ℂ × ℂ) :=
  {p | 0 < p.1.im ∧
    slopeParam p.1 p.2 ^ 2 / 2 - D.delta (slopeParam p.1 p.2) <
      p.2.re + slopeParam p.1 p.2 * p.1.re}

/-- **The pairs of the slit.** For real `b > 0`, `Im a > 0` and every real `s`, the pair
`(a - s b, b)` lies in `Geo`; in particular `(a - 3nb, b) ∈ Geo` for every `n`. -/
theorem mem_geo_sub {a : ℂ} {b : ℝ} (ha : 0 < a.im) (hb : 0 < b) (s : ℝ) :
    (a - s * b, (b : ℂ)) ∈ D.geo := by
  have hB : slopeParam (a - s * b) b = 0 := by simp [slopeParam]
  refine ⟨by simpa using ha, ?_⟩
  rw [hB]
  have := D.delta_nonneg 0
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div, zero_sub,
    Complex.ofReal_re, zero_mul, add_zero]
  linarith

/-- The pair `(i, 3/8 - 3i/4)` lies in `Geo`: `B = 3/4` and `3/8 > B²/2`. -/
theorem mem_geo_slit_tip : (Complex.I, 3 / 8 - 3 / 4 * Complex.I) ∈ D.geo := by
  have hB : slopeParam Complex.I (3 / 8 - 3 / 4 * Complex.I) = 3 / 4 := by
    norm_num [slopeParam]
  refine ⟨by simp, ?_⟩
  rw [hB]
  have := D.delta_nonneg (3 / 4)
  simp only [Complex.sub_re, Complex.mul_re, Complex.I_re, Complex.I_im]
  norm_num at this ⊢; linarith

end DrezetLePotier

end LocalProjectivePlane
