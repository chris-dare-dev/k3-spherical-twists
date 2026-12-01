/-
Copyright (c) 2026 Chris Dare. All rights reserved.
Released under the MIT license.
-/
import K3Twists.Analysis.Matrix.SLTwoRate
import K3Twists.Combinatorics.Quiver.Kronecker.RealRoots
import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup

/-!
# Slopes of real roots, the imaginary cone and the hom functionals of the Kronecker quiver

For `g ≥ 2` put `μ = sl2Rate g = (g + √(g² - 4))/2`, the larger root of `x² - gx + 1`. The positive
real roots of the `g`-Kronecker quiver are `R_k = (u_{k+1}, u_k)` and `L_k = (u_k, u_{k+1})`
(`Quiver.Kronecker.realRoot_classification`). A central charge `Z(a, b) = a Z(S₁) + b Z(S₂)`
with `Z(S₂)/Z(S₁) = τ` vanishes on `(a, b)` at `τ = -a/b`.

* `Quiver.Kronecker.u_succ_sub_mul`: `u_{k+1} - μ u_k = μ^{-k}`;
* `Quiver.Kronecker.sl2Rate_lt_u_div`, `u_div_strictAnti`, `tendsto_u_div`: the slopes
  `u_{k+1}/u_k`, `k ≥ 1`, decrease strictly to `μ`, so the points `-u_{k+1}/u_k` increase to `-μ`;
  `tendsto_u_div_inv`: the slopes `u_k/u_{k+1}` increase to `1/μ`;
  `finite_setOf_abs_u_div_sub_lt`: they accumulate nowhere but at `μ`;
* `Quiver.Kronecker.form_nonpos_iff`: **the imaginary cone.** For `a > 0`, `a² + b² - gab ≤ 0`
  exactly when `1/μ ≤ b/a ≤ μ`;
* `Quiver.Kronecker.homFun`, `eq_or_eq_neg_of_homFun_eq`: the hom functional
  `h_p(v) = |det(p, v)|`; its values on `e₁`, `e₂` and `(g, 1)` determine `p` up to sign, so
  `[p] ↦ [h_p]` is injective on `ℙ¹(ℝ)` as soon as the index set contains these three vectors;
* `Quiver.Kronecker.inv_smul_apply_zero`, `inv_smul_apply_one`: Cramer's rule for `SL(2, ℤ)`,
  `(M⁻¹ v)₁ = det(v, M e₂)` and `(M⁻¹ v)₂ = det(M e₁, v)`;
  `abs_det_div_norm_mul_norm_le`: two columns of determinant one, each of norm at least one,
  have `|det|/(‖c₁‖‖c₂‖) ≤ 1/max(‖c₁‖, ‖c₂‖)`, so their directions converge together once one
  norm diverges;
* `Quiver.Kronecker.sepFun`, `sepFunNeg`: the functionals `Λ(x) = x(e₁) + g x(e₂) - x((1, -g))`
  and `Λ⁻(x) = x(e₁) + g x(e₂) - x((1, g))` on hom functionals: `Λ(h_{(z,1)})` is `0` for
  `z ≥ 0`, `-2gz > 0` for `-1/g ≤ z < 0` and `2` for `z < -1/g`, `Λ(h_{(1,0)}) = 0`, and
  `Λ⁻(h_{(z,1)})` is `0` for `z ≤ 0` and positive for `z > 0`.

These are statements about integers, real numbers and `2 × 2` matrices. That `h_p` is the limit
of masses of stability conditions, and that `Λ`, `Λ⁻` separate the chambers of the stability
space, is not formalized.
-/

namespace Quiver.Kronecker

open Filter Topology Matrix

variable {g : ℤ}

/-! ### Slopes of the real roots -/

lemma sl2Rate_inv_eq (hg : 2 ≤ g) : (sl2Rate g)⁻¹ = g - sl2Rate g := by
  have hg' : (2 : ℝ) ≤ g := by exact_mod_cast hg
  have := sl2Rate_add_inv hg'
  linarith

/-- `u_{k+1} - μ u_k = μ^{-k}`. -/
theorem u_succ_sub_mul (hg : 2 ≤ g) (k : ℕ) :
    (u g (k + 1) : ℝ) - sl2Rate g * u g k = (sl2Rate g)⁻¹ ^ k := by
  have hg' : (2 : ℝ) ≤ g := by exact_mod_cast hg
  have hμ : sl2Rate (g : ℝ) * (sl2Rate g)⁻¹ = 1 := mul_inv_cancel₀ (sl2Rate_pos hg').ne'
  induction k with
  | zero => simp
  | succ k ih =>
    have hr := u_add_one g ((k : ℤ) + 1)
    rw [show (k : ℤ) + 1 + 1 = k + 2 by ring, show (k : ℤ) + 1 - 1 = k by ring] at hr
    have hr' : (u g (k + 2) : ℝ) = g * u g (k + 1) - u g k := by exact_mod_cast hr
    have hi := sl2Rate_inv_eq hg
    rw [show ((k + 1 : ℕ) : ℤ) + 1 = (k : ℤ) + 2 by push_cast; ring,
      show ((k + 1 : ℕ) : ℤ) = (k : ℤ) + 1 by push_cast; ring, pow_succ]
    linear_combination hr' - (u g (k + 1) : ℝ) * hi + (sl2Rate (g : ℝ))⁻¹ * ih +
      (u g k : ℝ) * hμ

lemma le_u (hg : 2 ≤ g) (k : ℕ) : (k : ℤ) ≤ u g k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have := (u_nonneg_and_step hg k).2
    push_cast
    linarith

lemma u_pos (hg : 2 ≤ g) {k : ℕ} (hk : 1 ≤ k) : (0 : ℝ) < u g k := by
  have := le_u hg k
  have : (1 : ℤ) ≤ u g k := by omega
  exact_mod_cast (by omega : (0 : ℤ) < u g k)

/-- The slopes of the real roots `L_k` lie strictly above `μ`: `u_{k+1}/u_k > μ` for `k ≥ 1`. -/
theorem sl2Rate_lt_u_div (hg : 2 ≤ g) {k : ℕ} (hk : 1 ≤ k) :
    sl2Rate g < (u g (k + 1) : ℝ) / u g k := by
  have hg' : (2 : ℝ) ≤ g := by exact_mod_cast hg
  have hu := u_pos hg hk
  rw [lt_div_iff₀ hu]
  have h := u_succ_sub_mul hg k
  have : (0 : ℝ) < (sl2Rate g)⁻¹ ^ k := pow_pos (inv_pos.2 (sl2Rate_pos hg')) _
  linarith

/-- The slopes `u_{k+1}/u_k`, `k ≥ 1`, decrease strictly (Cassini's identity). -/
theorem u_div_strictAnti (hg : 2 ≤ g) :
    StrictAnti fun k : ℕ => (u g (k + 2) : ℝ) / u g (k + 1) := by
  refine strictAnti_nat_of_succ_lt fun k => ?_
  have h1 := u_pos hg (k := k + 1) (by omega)
  have h2 := u_pos hg (k := k + 2) (by omega)
  have hc := u_cassini g ((k : ℤ) + 1)
  rw [show (k : ℤ) + 1 + 1 = ((k + 2 : ℕ) : ℤ) by push_cast; ring,
    show (k : ℤ) + 1 + 2 = ((k + 1 + 2 : ℕ) : ℤ) by push_cast; ring,
    show (k : ℤ) + 1 = ((k + 1 : ℕ) : ℤ) by push_cast; ring] at hc
  have hc' : ((u g ((k + 2 : ℕ) : ℤ)) : ℝ) ^ 2 -
      (u g ((k + 1 : ℕ) : ℤ) : ℝ) * u g ((k + 1 + 2 : ℕ) : ℤ) = 1 := by exact_mod_cast hc
  rw [show ((k + 1 : ℕ) : ℤ) + 2 = ((k + 1 + 2 : ℕ) : ℤ) by push_cast; ring,
    show ((k + 1 : ℕ) : ℤ) + 1 = ((k + 2 : ℕ) : ℤ) by push_cast; ring,
    show (k : ℤ) + 2 = ((k + 2 : ℕ) : ℤ) by push_cast; ring,
    show (k : ℤ) + 1 = ((k + 1 : ℕ) : ℤ) by push_cast; ring, div_lt_div_iff₀ h2 h1]
  linarith

/-- **The slopes converge to `μ`**: `u_{k+1}/u_k → μ`. -/
theorem tendsto_u_div (hg : 2 ≤ g) :
    Tendsto (fun k : ℕ => (u g (k + 1) : ℝ) / u g k) atTop (𝓝 (sl2Rate g)) := by
  have hg' : (2 : ℝ) ≤ g := by exact_mod_cast hg
  have hμ := one_le_sl2Rate hg'
  have hlim : Tendsto (fun k : ℕ => sl2Rate (g : ℝ) + 1 / (k : ℝ)) atTop
      (𝓝 (sl2Rate (g : ℝ) + 0)) :=
    tendsto_const_nhds.add (tendsto_const_div_atTop_nhds_zero_nat 1)
  rw [add_zero] at hlim
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim ?_ ?_
  · filter_upwards [eventually_ge_atTop 1] with k hk
    exact (sl2Rate_lt_u_div hg hk).le
  · filter_upwards [eventually_ge_atTop 1] with k hk
    have hu := u_pos hg hk
    have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
    have hle : (k : ℝ) ≤ u g k := by exact_mod_cast le_u hg k
    have h := u_succ_sub_mul hg k
    have hp : (sl2Rate (g : ℝ))⁻¹ ^ k ≤ 1 :=
      pow_le_one₀ (inv_nonneg.2 (by linarith)) (inv_le_one_of_one_le₀ hμ)
    rw [div_le_iff₀ hu, add_mul, one_div, inv_mul_eq_div]
    have : 1 ≤ (u g k : ℝ) / k := by rw [le_div_iff₀ (by linarith)]; linarith
    nlinarith

/-- The slopes `u_k/u_{k+1}` of the real roots `R_k` converge to `1/μ`. -/
theorem tendsto_u_div_inv (hg : 2 ≤ g) :
    Tendsto (fun k : ℕ => (u g k : ℝ) / u g (k + 1)) atTop (𝓝 (sl2Rate g)⁻¹) := by
  have hg' : (2 : ℝ) ≤ g := by exact_mod_cast hg
  have := (tendsto_u_div hg).inv₀ (sl2Rate_pos hg').ne'
  simpa [inv_div] using this

/-- **The slopes accumulate only at `μ`.** -/
theorem finite_setOf_abs_u_div_sub_lt (hg : 2 ≤ g) {x : ℝ} (hx : x ≠ sl2Rate g) :
    ∃ ε > 0, {k : ℕ | |(u g (k + 1) : ℝ) / u g k - x| < ε}.Finite := by
  set ε := |x - sl2Rate g| / 2 with hεd
  have hε : 0 < ε := by have := abs_pos.2 (sub_ne_zero.2 hx); positivity
  refine ⟨ε, hε, ?_⟩
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 (tendsto_u_div hg) ε hε
  refine (Set.finite_lt_nat N).subset fun k hk => ?_
  by_contra hkN
  simp only [Set.mem_ofPred_eq, not_lt] at hk hkN
  have h1 := hN k hkN
  rw [Real.dist_eq] at h1
  have := abs_sub_abs_le_abs_sub (x - sl2Rate g) ((u g (k + 1) : ℝ) / u g k - sl2Rate g)
  rw [show x - sl2Rate g - ((u g (k + 1) : ℝ) / u g k - sl2Rate g) =
    -((u g (k + 1) : ℝ) / u g k - x) by ring, abs_neg] at this
  linarith

/-- **The imaginary cone.** For `a > 0`, `a² + b² - gab ≤ 0` exactly when `1/μ ≤ b/a ≤ μ`. -/
theorem form_nonpos_iff (hg : 2 ≤ g) {a b : ℝ} (ha : 0 < a) :
    a ^ 2 + b ^ 2 - g * a * b ≤ 0 ↔ (sl2Rate g)⁻¹ ≤ b / a ∧ b / a ≤ sl2Rate g := by
  have hg' : (2 : ℝ) ≤ g := by exact_mod_cast hg
  have hμ := one_le_sl2Rate hg'
  have hsum := sl2Rate_add_inv hg'
  have hμi : sl2Rate (g : ℝ) * (sl2Rate g)⁻¹ = 1 := mul_inv_cancel₀ (by linarith)
  have hle : (sl2Rate (g : ℝ))⁻¹ ≤ sl2Rate g := (inv_le_one_of_one_le₀ hμ).trans hμ
  set μ := sl2Rate (g : ℝ)
  set x := b / a
  have hb : b = x * a := by simp [x, ha.ne']
  have key : a ^ 2 + b ^ 2 - g * a * b = a ^ 2 * ((x - μ) * (x - μ⁻¹)) := by
    rw [hb, ← hsum]
    linear_combination (-(a ^ 2)) * hμi
  rw [key]
  have ha2 : 0 < a ^ 2 := by positivity
  constructor
  · intro h
    have h' : (x - μ) * (x - μ⁻¹) ≤ 0 := by
      by_contra hc; push Not at hc; nlinarith
    constructor <;> nlinarith
  · rintro ⟨h1, h2⟩
    exact mul_nonpos_of_nonneg_of_nonpos ha2.le (mul_nonpos_of_nonpos_of_nonneg (by linarith)
      (by linarith))

/-! ### Hom functionals -/

/-- The **hom functional** `h_p(v) = |det(p, v)|`. -/
noncomputable def homFun (p v : ℝ × ℝ) : ℝ := |p.1 * v.2 - p.2 * v.1|

lemma homFun_smul (c : ℝ) (p v : ℝ × ℝ) : homFun (c • p) v = |c| * homFun p v := by
  simp only [homFun, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  rw [← abs_mul]; ring_nf

lemma homFun_neg (p v : ℝ × ℝ) : homFun (-p) v = homFun p v := by
  simpa using homFun_smul (-1) p v

/-- **The hom functionals separate the points of `ℙ¹(ℝ)`.** For `g ≠ 0`, the values of `h_p` on
`e₁`, `e₂` and `(g, 1)` determine `p` up to sign. -/
theorem eq_or_eq_neg_of_homFun_eq {g : ℝ} (hg : g ≠ 0) {p p' : ℝ × ℝ}
    (h1 : homFun p (1, 0) = homFun p' (1, 0)) (h2 : homFun p (0, 1) = homFun p' (0, 1))
    (h3 : homFun p (g, 1) = homFun p' (g, 1)) : p' = p ∨ p' = -p := by
  simp only [homFun, mul_zero, mul_one, zero_sub, abs_neg, sub_zero] at h1 h2 h3
  have s3 := congrArg (· ^ 2) h3
  simp only [sq_abs] at s3
  have s1 : p.2 ^ 2 = p'.2 ^ 2 := by rw [← sq_abs, h1, sq_abs]
  have s2 : p.1 ^ 2 = p'.1 ^ 2 := by rw [← sq_abs, h2, sq_abs]
  have hprod : p'.1 * p'.2 = p.1 * p.2 := by
    have : 2 * g * (p'.1 * p'.2 - p.1 * p.2) = 0 := by linear_combination s3 - s2 - g ^ 2 * s1
    have := (mul_eq_zero.1 this).resolve_left (by simpa using hg)
    linarith
  obtain ⟨a, b⟩ := p
  obtain ⟨a', b'⟩ := p'
  simp only [Prod.mk.injEq, Prod.neg_mk] at *
  rcases abs_eq_abs.1 h1 with e1 | e1 <;> rcases abs_eq_abs.1 h2 with e2 | e2
  · left; exact ⟨e2.symm, e1.symm⟩
  · rw [e1, e2] at hprod
    rcases mul_eq_zero.1 (by linarith : 2 * (a' * b') = 0) with h | h
    · norm_num at h
    · rcases mul_eq_zero.1 h with h | h
      · left; constructor <;> linarith
      · right; constructor <;> linarith
  · rw [e1, e2] at hprod
    rcases mul_eq_zero.1 (by linarith : 2 * (a' * b') = 0) with h | h
    · norm_num at h
    · rcases mul_eq_zero.1 h with h | h
      · right; constructor <;> linarith
      · left; constructor <;> linarith
  · right; constructor <;> linarith

/-- The same for any index set containing `e₁`, `e₂` and `(g, 1)`. -/
theorem eq_or_eq_neg_of_forall_homFun_eq {g : ℝ} (hg : g ≠ 0) {I : Set (ℝ × ℝ)}
    (h₁ : (1, 0) ∈ I) (h₂ : (0, 1) ∈ I) (h₃ : (g, 1) ∈ I) {p p' : ℝ × ℝ}
    (h : ∀ v ∈ I, homFun p v = homFun p' v) : p' = p ∨ p' = -p :=
  eq_or_eq_neg_of_homFun_eq hg (h _ h₁) (h _ h₂) (h _ h₃)

/-! ### Cramer's rule and converging columns -/

/-- **Cramer's rule**: `(M⁻¹ v)₁ = det(v, M e₂)` for `M ∈ SL(2, ℤ)`. -/
theorem inv_smul_apply_zero (M : SpecialLinearGroup (Fin 2) ℤ) (v : Fin 2 → ℤ) :
    (M⁻¹ • v) 0 = det2 (v 0, v 1) ((M • Pi.single 1 1 : Fin 2 → ℤ) 0,
      (M • Pi.single 1 1 : Fin 2 → ℤ) 1) := by
  simp [SpecialLinearGroup.smul_def, SpecialLinearGroup.coe_inv, adjugate_fin_two,
    Matrix.mulVec, dotProduct, Fin.sum_univ_two, det2]
  ring

/-- **Cramer's rule**: `(M⁻¹ v)₂ = det(M e₁, v)` for `M ∈ SL(2, ℤ)`. -/
theorem inv_smul_apply_one (M : SpecialLinearGroup (Fin 2) ℤ) (v : Fin 2 → ℤ) :
    (M⁻¹ • v) 1 = det2 ((M • Pi.single 0 1 : Fin 2 → ℤ) 0, (M • Pi.single 0 1 : Fin 2 → ℤ) 1)
      (v 0, v 1) := by
  simp [SpecialLinearGroup.smul_def, SpecialLinearGroup.coe_inv, adjugate_fin_two,
    Matrix.mulVec, dotProduct, Fin.sum_univ_two, det2]
  ring

/-- **Columns of determinant one become parallel.** Two vectors of determinant one, each of norm
at least one, have `|det(c₁, c₂)|/(‖c₁‖‖c₂‖) ≤ 1/max(‖c₁‖, ‖c₂‖)`: the sine of the angle between
them tends to zero once one norm diverges. -/
theorem abs_det_div_norm_mul_norm_le (c₁ c₂ : ℝ × ℝ) (hdet : c₁.1 * c₂.2 - c₁.2 * c₂.1 = 1)
    (h₁ : 1 ≤ ‖c₁‖) (h₂ : 1 ≤ ‖c₂‖) :
    |c₁.1 * c₂.2 - c₁.2 * c₂.1| / (‖c₁‖ * ‖c₂‖) ≤ 1 / max ‖c₁‖ ‖c₂‖ := by
  rw [hdet, abs_one]
  have hm : 0 < max ‖c₁‖ ‖c₂‖ := lt_of_lt_of_le one_pos (le_max_of_le_left h₁)
  apply one_div_le_one_div_of_le hm
  rcases le_total ‖c₁‖ ‖c₂‖ with h | h
  · rw [max_eq_right h]; nlinarith
  · rw [max_eq_left h]; nlinarith

/-! ### The separating functionals -/

/-- `Λ(x) = x(e₁) + g x(e₂) - x((1, -g))` on hom functionals. -/
noncomputable def sepFun (g : ℝ) (p : ℝ × ℝ) : ℝ :=
  homFun p (1, 0) + g * homFun p (0, 1) - homFun p (1, -g)

/-- `Λ⁻(x) = x(e₁) + g x(e₂) - x((1, g))` on hom functionals. -/
noncomputable def sepFunNeg (g : ℝ) (p : ℝ × ℝ) : ℝ :=
  homFun p (1, 0) + g * homFun p (0, 1) - homFun p (1, g)

lemma sepFun_eq (g z : ℝ) : sepFun g (z, 1) = 1 + g * |z| - |g * z + 1| := by
  simp only [sepFun, homFun]
  rw [show z * 0 - 1 * 1 = -1 by ring, show z * 1 - 1 * 0 = z by ring,
    show z * -g - 1 * 1 = -(g * z + 1) by ring, abs_neg, abs_neg, abs_one]

lemma sepFunNeg_eq (g z : ℝ) : sepFunNeg g (z, 1) = 1 + g * |z| - |g * z - 1| := by
  simp only [sepFunNeg, homFun]
  rw [show z * 0 - 1 * 1 = -1 by ring, show z * 1 - 1 * 0 = z by ring,
    show z * g - 1 * 1 = g * z - 1 by ring, abs_neg, abs_one]

/-- `Λ` vanishes on the right side `z ≥ 0`. -/
theorem sepFun_eq_zero {g z : ℝ} (hg : 0 ≤ g) (hz : 0 ≤ z) : sepFun g (z, 1) = 0 := by
  rw [sepFun_eq, abs_of_nonneg hz, abs_of_nonneg (by positivity)]; ring

/-- `Λ = -2gz > 0` for `-1/g ≤ z < 0`. -/
theorem sepFun_eq_neg_mul {g z : ℝ} (hg : 0 < g) (hz1 : -1 / g ≤ z) (hz : z < 0) :
    sepFun g (z, 1) = -2 * g * z := by
  have : 0 ≤ g * z + 1 := by
    have := mul_le_mul_of_nonneg_left hz1 hg.le
    rw [mul_div_cancel₀ _ hg.ne'] at this; linarith
  rw [sepFun_eq, abs_of_neg hz, abs_of_nonneg this]; ring

/-- `Λ = 2` for `z < -1/g`. -/
theorem sepFun_eq_two {g z : ℝ} (hg : 0 < g) (hz : z < -1 / g) : sepFun g (z, 1) = 2 := by
  have h : g * z + 1 < 0 := by
    have := mul_lt_mul_of_pos_left hz hg
    rw [mul_div_cancel₀ _ hg.ne'] at this; linarith
  have hz0 : z < 0 := by
    have : -1 / g < 0 := div_neg_of_neg_of_pos (by norm_num) hg
    linarith
  rw [sepFun_eq, abs_of_neg hz0, abs_of_neg h]; ring

/-- `Λ` vanishes at `z = ∞`. -/
theorem sepFun_one_zero {g : ℝ} (hg : 0 ≤ g) : sepFun g (1, 0) = 0 := by
  simp [sepFun, homFun, abs_of_nonneg hg]

/-- `Λ ≥ 0` everywhere on `ℙ¹(ℝ)`, read in the chart `(z, 1)`. -/
theorem sepFun_nonneg {g : ℝ} (hg : 0 ≤ g) (z : ℝ) : 0 ≤ sepFun g (z, 1) := by
  rw [sepFun_eq]
  have := abs_add_le (g * z) 1
  rw [abs_mul, abs_of_nonneg hg, abs_one] at this
  linarith

/-- `Λ⁻` vanishes on the left side `z ≤ 0`. -/
theorem sepFunNeg_eq_zero {g z : ℝ} (hg : 0 ≤ g) (hz : z ≤ 0) : sepFunNeg g (z, 1) = 0 := by
  rw [sepFunNeg_eq, abs_of_nonpos hz, abs_of_nonpos (by nlinarith)]; ring

/-- `Λ⁻ > 0` on the right side `z > 0`. -/
theorem sepFunNeg_pos {g z : ℝ} (hg : 0 < g) (hz : 0 < z) : 0 < sepFunNeg g (z, 1) := by
  rw [sepFunNeg_eq, abs_of_pos hz]
  rcases abs_cases (g * z - 1) with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h] <;> nlinarith

end Quiver.Kronecker
