/-
Copyright (c) 2026 Chris Dare. All rights reserved.
Released under the MIT license.
-/
import K3Twists.LinearAlgebra.Lattice.PlainCharge.Segment
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Topology.Baire.Lemmas

/-!
# Segments cross the walls of finitely many planes transversally

In the coordinates `z : ι → ℂ` of the charges on `ℤ^ι` (`AddMonoidHom.piCharge`), the plane
spanned by independent `a, b : ι → ℤ` is sent into a real line through the origin exactly where
`F(z) = Im(Z(a) · conj Z(b))` vanishes (`AddMonoidHom.crossIm`). Along the line `t ↦ z + t w` this
is the quadratic `F(z) + c t + F(w) t²` (`AddMonoidHom.crossImPoly`), with middle coefficient
`c = AddMonoidHom.crossImMid a b z w`.

* `AddMonoidHom.hasDerivAt_crossIm_add_smul`: the derivative of `t ↦ F(z + t w)` is the derivative
  of that quadratic; a crossing at `t` is **transverse** when it is nonzero.
* `AddMonoidHom.derivative_eval_crossImPoly_ne_zero`: if the discriminant
  `crossImDisc a b z w = c² - 4 F(z) F(w)` is nonzero, every crossing is transverse.
* `AddMonoidHom.piCharge_add_smul_ne_zero`: if `Im(Z(a) conj W(a)) ≠ 0`, the charge of `a` does
  not vanish anywhere on the line.
* `AddMonoidHom.dense_setOf_ne_zero_of_polynomial`: a function which is a polynomial along every
  line and is not identically zero has a dense non-vanishing set.
* `AddMonoidHom.dense_transverse`: **for a finite set `Γ` of independent pairs and a point `z` off
  all their walls, the directions `w` for which the line `z + t w` crosses each wall `Q_P`
  only transversally, with the charge vanishing on no vector of `P` at a crossing, are dense**
  (they contain a dense open set); `dense_transverse_segment` says the same of the far endpoint of a
  segment from `z`. With `finite_setOf_exists_crossIm_eq_zero` the crossings are finitely many.

This is the part of the article's Proposition 14.18 that concerns a single segment in
coordinates: transversality and the nonvanishing of the charge on `P`. Not proved here: that the
crossings with different planes occur at different parameters, so that each crossing lies on exactly
one `Q_P`; and the passage from coordinates to charts of a component of `Stab`.

## Tags

central charge, wall, segment, transversality, discriminant, dense
-/

open Polynomial Filter Topology

variable {ι : Type*} [Fintype ι]

namespace AddMonoidHom

/-- The middle coefficient `Im(Z(a) conj W(b) + W(a) conj Z(b))` of the cross term along the line
`z + t w` (`crossIm_add_smul`). -/
noncomputable def crossImMid (a b : ι → ℤ) (z w : ι → ℂ) : ℝ :=
  (piCharge z a * (starRingEnd ℂ) (piCharge w b) +
    piCharge w a * (starRingEnd ℂ) (piCharge z b)).im

/-- The discriminant `c² - 4 F(z) F(w)` of the cross term along the line `z + t w`. -/
noncomputable def crossImDisc (a b : ι → ℤ) (z w : ι → ℂ) : ℝ :=
  crossImMid a b z w ^ 2 - 4 * crossIm a b z * crossIm a b w

theorem crossImPoly_eq (a b : ι → ℤ) (z w : ι → ℂ) :
    crossImPoly a b z w =
      C (crossIm a b z) + C (crossImMid a b z w) * X + C (crossIm a b w) * X ^ 2 :=
  rfl

theorem derivative_eval_crossImPoly (a b : ι → ℤ) (z w : ι → ℂ) (t : ℝ) :
    (crossImPoly a b z w).derivative.eval t = crossImMid a b z w + 2 * crossIm a b w * t := by
  rw [crossImPoly_eq]
  simp only [derivative_add, derivative_C, derivative_mul, derivative_X, derivative_X_pow,
    eval_add, eval_mul, eval_C, eval_X, eval_pow, zero_mul, zero_add, mul_one, Nat.cast_ofNat]
  ring

/-- **The derivative along the line** of the cross term is the derivative of its quadratic. -/
theorem hasDerivAt_crossIm_add_smul (a b : ι → ℤ) (z w : ι → ℂ) (t : ℝ) :
    HasDerivAt (fun t : ℝ ↦ crossIm a b (z + t • w))
      ((crossImPoly a b z w).derivative.eval t) t := by
  have h : (fun t : ℝ ↦ crossIm a b (z + t • w)) = fun t ↦ (crossImPoly a b z w).eval t :=
    funext fun t ↦ (eval_crossImPoly a b z w t).symm
  rw [h]
  exact Polynomial.hasDerivAt _ t

/-- **A nonzero discriminant makes every crossing transverse**: a root of the quadratic is a simple
root. -/
theorem derivative_eval_crossImPoly_ne_zero {a b : ι → ℤ} {z w : ι → ℂ}
    (hd : crossImDisc a b z w ≠ 0) {t : ℝ} (ht : crossIm a b (z + t • w) = 0) :
    (crossImPoly a b z w).derivative.eval t ≠ 0 := by
  intro h'
  rw [derivative_eval_crossImPoly] at h'
  rw [← eval_crossImPoly, crossImPoly_eq] at ht
  simp only [eval_add, eval_mul, eval_C, eval_X, eval_pow] at ht
  apply hd
  rw [crossImDisc]
  linear_combination (crossImMid a b z w + 2 * crossIm a b w * t) * h' - 4 * crossIm a b w * ht

/-- If `Im(Z(a) conj W(a)) ≠ 0` then `Z(a)` does not vanish on the line `z + t w`. -/
theorem piCharge_add_smul_ne_zero {a : ι → ℤ} {z w : ι → ℂ}
    (h : (piCharge z a * (starRingEnd ℂ) (piCharge w a)).im ≠ 0) (t : ℝ) :
    piCharge (z + t • w) a ≠ 0 := by
  intro h0
  rw [piCharge_add_smul] at h0
  rw [eq_neg_of_add_eq_zero_left h0] at h
  apply h
  simp only [neg_mul, Complex.neg_im, Complex.mul_im, Complex.conj_re, Complex.conj_im,
    Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]
  ring

/-! ### Polynomial functions along lines -/

section Dense

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **A function which is a polynomial along every line, and not identically zero, is nonzero on a
dense set.** -/
theorem dense_setOf_ne_zero_of_polynomial {f : E → ℝ}
    (hf : ∀ w v : E, ∃ p : ℝ[X], ∀ s : ℝ, p.eval s = f (w + s • v)) {w₁ : E} (h₁ : f w₁ ≠ 0) :
    Dense {w | f w ≠ 0} := by
  rw [Metric.dense_iff]
  intro w r hr
  obtain ⟨p, hp⟩ := hf w (w₁ - w)
  have hp0 : p ≠ 0 := by
    rintro rfl
    have := hp 1
    simp only [eval_zero, one_smul, add_sub_cancel] at this
    exact h₁ this.symm
  set δ := r / (‖w₁ - w‖ + 1)
  have hδ : 0 < δ := div_pos hr (by positivity)
  obtain ⟨s, hs, hsr⟩ := ((Set.Ioo_infinite hδ).sdiff
    (Polynomial.finite_setOfPred_isRoot hp0)).nonempty
  refine ⟨w + s • (w₁ - w), ?_, ?_⟩
  · rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
      abs_of_pos hs.1]
    calc s * ‖w₁ - w‖ ≤ δ * ‖w₁ - w‖ := by gcongr; exact hs.2.le
      _ < r := by
        rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
        nlinarith [norm_nonneg (w₁ - w)]
  · show f (w + s • (w₁ - w)) ≠ 0
    rw [← hp s]
    exact hsr

end Dense

/-! ### The discriminant and the charge along lines -/

theorem crossImMid_add_smul (a b : ι → ℤ) (z w v : ι → ℂ) (s : ℝ) :
    crossImMid a b z (w + s • v) = crossImMid a b z w + s * crossImMid a b z v := by
  simp only [crossImMid, piCharge_add_smul, map_add, map_mul, Complex.conj_ofReal, Complex.add_im,
    Complex.mul_im, Complex.mul_re, Complex.add_re, Complex.ofReal_re, Complex.ofReal_im,
    Complex.conj_re, Complex.conj_im]
  ring

theorem continuous_crossImMid (a b : ι → ℤ) (z : ι → ℂ) : Continuous (crossImMid a b z) := by
  unfold crossImMid
  have := continuous_piCharge (ι := ι) a
  have := continuous_piCharge (ι := ι) b
  fun_prop

theorem continuous_crossImDisc (a b : ι → ℤ) (z : ι → ℂ) : Continuous (crossImDisc a b z) := by
  unfold crossImDisc
  have := continuous_crossImMid a b z
  have := continuous_crossIm (ι := ι) a b
  fun_prop

/-- The discriminant is a polynomial along every line of directions. -/
theorem exists_polynomial_crossImDisc (a b : ι → ℤ) (z w v : ι → ℂ) :
    ∃ p : ℝ[X], ∀ s : ℝ, p.eval s = crossImDisc a b z (w + s • v) := by
  refine ⟨(C (crossImMid a b z w) + C (crossImMid a b z v) * X) ^ 2 -
    C (4 * crossIm a b z) * (crossImPoly a b w v), fun s ↦ ?_⟩
  rw [crossImDisc, crossImMid_add_smul, ← eval_crossImPoly]
  simp only [eval_sub, eval_pow, eval_add, eval_mul, eval_C, eval_X]
  ring

/-- The charge of `a` along `t ↦ z + t w` misses `0` when `Im(Z(a) conj W(a)) ≠ 0`; this function
of `w` is linear along lines. -/
theorem exists_polynomial_chargeIm (a : ι → ℤ) (z w v : ι → ℂ) :
    ∃ p : ℝ[X], ∀ s : ℝ, p.eval s =
      (piCharge z a * (starRingEnd ℂ) (piCharge (w + s • v) a)).im := by
  refine ⟨C (piCharge z a * (starRingEnd ℂ) (piCharge w a)).im +
    C (piCharge z a * (starRingEnd ℂ) (piCharge v a)).im * X, fun s ↦ ?_⟩
  simp only [eval_add, eval_mul, eval_C, eval_X, piCharge_add_smul, map_add, map_mul,
    Complex.conj_ofReal, Complex.mul_im, Complex.mul_re, Complex.add_im, Complex.add_re,
    Complex.ofReal_re, Complex.ofReal_im, Complex.conj_re, Complex.conj_im]
  ring

theorem piCharge_star (z : ι → ℂ) (a : ι → ℤ) :
    piCharge (star z) a = (starRingEnd ℂ) (piCharge z a) := by
  simp [piCharge_apply, map_sum]

theorem crossIm_star (a b : ι → ℤ) (z : ι → ℂ) : crossIm a b (star z) = -crossIm a b z := by
  simp only [crossIm, piCharge_star, Complex.mul_im, Complex.conj_re, Complex.conj_im]
  ring

theorem piCharge_smul (c : ℂ) (z : ι → ℂ) (a : ι → ℤ) :
    piCharge (c • z) a = c * piCharge z a := by
  simp only [piCharge_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Off the wall of independent `a, b`, some direction has a nonzero discriminant: one with
`F(z) F(w) < 0`. -/
theorem exists_crossImDisc_ne_zero {a b : ι → ℤ} (h : LinearIndependent ℤ ![a, b]) {z : ι → ℂ}
    (hz : crossIm a b z ≠ 0) : ∃ w, crossImDisc a b z w ≠ 0 := by
  obtain ⟨w₀, hwa, hwb⟩ := exists_piCharge_eq h
  have hF : crossIm a b w₀ = -1 := by
    simp [crossIm, hwa, hwb]
  have key : ∀ w, crossIm a b z * crossIm a b w < 0 → crossImDisc a b z w ≠ 0 := fun w hw ↦ by
    rw [crossImDisc]
    nlinarith [sq_nonneg (crossImMid a b z w)]
  rcases lt_or_gt_of_ne hz with hz' | hz'
  · refine ⟨star w₀, key _ ?_⟩
    rw [crossIm_star, hF]
    linarith
  · refine ⟨w₀, key _ ?_⟩
    rw [hF]
    linarith

/-- Off the wall of `a, b`, the charge of `a` is nonzero, and the direction `w = i z` has
`Im(Z(a) conj W(a)) = -|Z(a)|² ≠ 0`. -/
theorem exists_chargeIm_ne_zero {a : ι → ℤ} {z : ι → ℂ} (ha : piCharge z a ≠ 0) :
    ∃ w, (piCharge z a * (starRingEnd ℂ) (piCharge w a)).im ≠ 0 := by
  refine ⟨Complex.I • z, ?_⟩
  rw [piCharge_smul, map_mul, Complex.conj_I, ← mul_assoc, mul_comm (piCharge z a) (-Complex.I),
    mul_assoc, Complex.mul_conj, neg_mul, Complex.neg_im, Complex.mul_im, Complex.I_re,
    Complex.I_im, Complex.ofReal_im, Complex.ofReal_re, zero_mul, one_mul, zero_add, neg_ne_zero]
  exact (Complex.normSq_pos.mpr ha).ne'

lemma piCharge_ne_zero_left {a b : ι → ℤ} {z : ι → ℂ} (hz : crossIm a b z ≠ 0) :
    piCharge z a ≠ 0 := fun h ↦ hz (by simp [crossIm, h])

lemma piCharge_ne_zero_right {a b : ι → ℤ} {z : ι → ℂ} (hz : crossIm a b z ≠ 0) :
    piCharge z b ≠ 0 := fun h ↦ hz (by simp [crossIm, h])

/-! ### Transverse directions are dense -/

/-- **Transverse directions are dense.** Let `Γ` be a finite set of pairs of independent vectors
and `z` a point off all their walls. The directions `w` for which the line `t ↦ z + t w` meets each
wall `Q_P` only transversally (a simple root of the quadratic `crossImPoly`, so the derivative of
the cross term is nonzero, `hasDerivAt_crossIm_add_smul`), with the charge of both vectors of `P`
nonzero at every crossing, form a dense set. -/
theorem dense_transverse (Γ : Finset ((ι → ℤ) × (ι → ℤ)))
    (hΓ : ∀ P ∈ Γ, LinearIndependent ℤ ![P.1, P.2]) {z : ι → ℂ}
    (hz : ∀ P ∈ Γ, crossIm P.1 P.2 z ≠ 0) :
    Dense {w : ι → ℂ | ∀ P ∈ Γ, ∀ t : ℝ, crossIm P.1 P.2 (z + t • w) = 0 →
      (crossImPoly P.1 P.2 z w).derivative.eval t ≠ 0 ∧ piCharge (z + t • w) P.1 ≠ 0 ∧
        piCharge (z + t • w) P.2 ≠ 0} := by
  let G : ((ι → ℤ) × (ι → ℤ)) → Set (ι → ℂ) := fun P ↦
    {w | crossImDisc P.1 P.2 z w ≠ 0} ∩
      ({w | (piCharge z P.1 * (starRingEnd ℂ) (piCharge w P.1)).im ≠ 0} ∩
        {w | (piCharge z P.2 * (starRingEnd ℂ) (piCharge w P.2)).im ≠ 0})
  have hopen1 : ∀ P : (ι → ℤ) × (ι → ℤ), IsOpen {w | crossImDisc P.1 P.2 z w ≠ 0} := fun P ↦
    isOpen_ne_fun (continuous_crossImDisc _ _ _) continuous_const
  have hcharge : ∀ c : ι → ℤ, Continuous fun w : ι → ℂ ↦
      (piCharge z c * (starRingEnd ℂ) (piCharge w c)).im := fun c ↦ by
    have := continuous_piCharge (ι := ι) c
    fun_prop
  have hopen2 : ∀ c : ι → ℤ,
      IsOpen {w : ι → ℂ | (piCharge z c * (starRingEnd ℂ) (piCharge w c)).im ≠ 0} := fun c ↦
    isOpen_ne_fun (hcharge c) continuous_const
  have hdense2 : ∀ c : ι → ℤ, piCharge z c ≠ 0 →
      Dense {w : ι → ℂ | (piCharge z c * (starRingEnd ℂ) (piCharge w c)).im ≠ 0} :=
    fun c hc ↦ by
      obtain ⟨w₁, h₁⟩ := exists_chargeIm_ne_zero hc
      exact dense_setOf_ne_zero_of_polynomial (exists_polynomial_chargeIm c z) h₁
  have hG : ∀ P ∈ Γ, IsOpen (G P) ∧ Dense (G P) := fun P hP ↦ by
    obtain ⟨w₁, h₁⟩ := exists_crossImDisc_ne_zero (hΓ P hP) (hz P hP)
    have d1 := dense_setOf_ne_zero_of_polynomial (exists_polynomial_crossImDisc P.1 P.2 z) h₁
    have d2 := hdense2 P.1 (piCharge_ne_zero_left (hz P hP))
    have d3 := hdense2 P.2 (piCharge_ne_zero_right (hz P hP))
    refine ⟨(hopen1 P).inter ((hopen2 _).inter (hopen2 _)), ?_⟩
    exact d1.inter_of_isOpen_right (d2.inter_of_isOpen_right d3 (hopen2 _))
      ((hopen2 _).inter (hopen2 _))
  have hdense : Dense (⋂ P ∈ Γ, G P) :=
    dense_biInter_of_isOpen (fun P hP ↦ (hG P hP).1) Γ.countable_toSet fun P hP ↦ (hG P hP).2
  refine hdense.mono fun w hw P hP t ht ↦ ?_
  have hw' := Set.mem_iInter₂.mp hw P hP
  exact ⟨derivative_eval_crossImPoly_ne_zero hw'.1 ht, piCharge_add_smul_ne_zero hw'.2.1 t,
    piCharge_add_smul_ne_zero hw'.2.2 t⟩

/-- **Transverse segments are dense**: with `Γ` and `z₀` as in `dense_transverse`, the far
endpoints `z₁` for which the segment `z₀ + t (z₁ - z₀)` crosses each wall only transversally, with
the charge nonzero on both vectors of `P` there, are dense. -/
theorem dense_transverse_segment (Γ : Finset ((ι → ℤ) × (ι → ℤ)))
    (hΓ : ∀ P ∈ Γ, LinearIndependent ℤ ![P.1, P.2]) {z₀ : ι → ℂ}
    (hz : ∀ P ∈ Γ, crossIm P.1 P.2 z₀ ≠ 0) :
    Dense {z₁ : ι → ℂ | ∀ P ∈ Γ, ∀ t : ℝ, crossIm P.1 P.2 (z₀ + t • (z₁ - z₀)) = 0 →
      (crossImPoly P.1 P.2 z₀ (z₁ - z₀)).derivative.eval t ≠ 0 ∧
        piCharge (z₀ + t • (z₁ - z₀)) P.1 ≠ 0 ∧ piCharge (z₀ + t • (z₁ - z₀)) P.2 ≠ 0} :=
  (dense_transverse Γ hΓ hz).preimage (Homeomorph.subRight z₀).isOpenMap

end AddMonoidHom
