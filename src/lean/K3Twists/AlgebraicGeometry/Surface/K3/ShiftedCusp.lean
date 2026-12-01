/-
Copyright (c) 2026 Chris Dare. All rights reserved.
Released under the MIT license.
-/
import K3Twists.AlgebraicGeometry.Surface.K3.PicardRankOne.CuspParameters
import K3Twists.CategoryTheory.MassProfile.LargeVolumeDiscError
import K3Twists.LinearAlgebra.Lattice.Mukai.ReducedClass
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# The cusp law with a shift of `β`

Let `X` be a K3 surface, `H` an ample class with `H² = 2d`, and `H^⊥ ⊂ NS(X)_ℝ` its orthogonal
complement, with the inner product `⟨x, y⟩ = -x·y`. A *shift* is a class `γ ∈ H^⊥`; put
`q = |γ|²/2`. The stability condition `σ^γ_{b,t} = σ_{bH + γ, tH}` has the heart of `σ_{b,t}` and,
moved by `x + iy ↦ x + tτy`, the charge

  `rP^γ + cQ - s - ⟨γ, D^⊥⟩`,   `P^γ = P + q`,

on a class `(r, cH + D^⊥, s)`, with `P = a(1 - 2bτ) - db²`, `Q = 2aτ + 2db` and `a = dt²` the
parameters of `PicardRankOne/CuspParameters.lean`. Above a height `a^γ_E`, an object `E` of a set
`𝒮` (the spherical objects) has mass within `C^γ_E` of `Σ_{(ρ, θ) ∈ HN(E)} ‖ρP^γ + θQ/(2d)‖`,
and the height and the constant grow at most like `A_E(1 + |γ|)⁴` and `B_E(1 + |γ|)`. These are
the inputs `ShiftedCuspHypotheses`, for a family `(b_n, γ_n, t_n, τ_n)` along a filter with

  `t_n → ∞`,   `|γ_n|⁴/t_n² → 0`.

From them:

* `ShiftedCuspHypotheses.two_mul_sqrt_sub_le_norm_add_norm`:
  `N^γ_n = ‖P^γ_n‖ + ‖Q_n‖ ≥ 2d(√(1 + (a_n + q_n)/d) - 1)`, so `N^γ_n ≥ 2d(t_n - 1)`;
* `ShiftedCuspHypotheses.toErrorHypotheses`: the hypothesis on `γ_n` puts every `E ∈ 𝒮` above its
  height eventually, and makes the error `B_E(1 + |γ_n|)` small against `N^γ_n`; so the pair
  `(P^γ_n, Q_n)` satisfies `LargeVolumeDiscErrorHypotheses`, and every conclusion of the cusp law
  holds with `τ^γ_eff = Q_n/(2P^γ_n)`: the cluster points of the normalized profiles are the disc
  profiles at the cluster points of `τ^γ_eff`, and they converge iff `τ^γ_eff` converges in the
  closed disc;
* `ShiftedCuspHypotheses.tendsto_discPoint_sub`: the Cayley coordinates of `τ^γ_eff` and of
  `τ_eff = Q_n/(2P_n)` have difference tending to `0`, because `|q_n| = o(t_n)`; so
  `ShiftedCuspHypotheses.tendsto_normalized_iff`: the profiles converge to the disc profile at `z`
  iff the Cayley coordinate of the unshifted `τ_eff` converges to `z`.

The hypothesis is used three times: for the height (the fourth power), for the error
(`|γ_n|/t_n → 0` would do), and for the comparison of `τ^γ_eff` with `τ_eff` (`|γ_n|² = o(t_n)`).

## The constants

The growth of the height and of the constant with the shift rests on three bounds in
`LinearAlgebra/Lattice/Mukai/ReducedClass.lean`: for a stable bundle `G` of rank `ρ` with
`m = c₁(G)^⊥/ρ`, `-e^γ ≤ ρ²(|m| + |γ|)²/2 + max(v², 0)/2` (`Mukai.neg_shiftDiscrepancy_le`),
`|s + ⟨γ, ρm⟩| ≤ |s| + ρ|m||γ|` (`Mukai.abs_add_inner_le`), and
`ε^γ_G - ε^γ_{G'} = ε_G - ε_{G'} + ⟨m_G - m_{G'}, γ⟩` (`Mukai.shiftEps_sub_shiftEps`).
`ShiftedCusp.sum_abs_add_inner_le` sums the second into `B(1 + |γ|)`, the form of the constant in
`abs_mass_sub_le`.

## The field

`abs_mass_sub_le` has no published proof and no human review. Its content is the mass statement of
the shifted analysis of the semistable objects of large volume, with the growth of its height and
its constant. For a fixed shift the half-planes `σ_{bH + γ, tH}` are those of Maciocia's study of
walls (arXiv:1202.4587), which bounds the walls of a fixed Chern character there; the mass
statement is not in the literature.

`K3TwistsTest/ShiftedCuspModel.lean` is a model on the classes of a lattice of rank two, with a
shift that grows like `t^{1/4}`.
-/

open Filter Topology Metric Complex ComplexConjugate
open scoped NNReal

namespace AlgebraicGeometry.K3

open PicardRankOne

/-- **The shifted cusp law.** Along a filter `l`, a family `(b_n, |γ_n|, t_n, τ_n)` with `t_n → ∞`
and `|γ_n|⁴/t_n² → 0`, the mass profiles of `σ^{b_n, γ_n}_{t_n, τ_n}`, a set `𝒮` of objects with
their HN vectors, the bound `abs_mass_sub_le` above the height `A_E(1 + |γ_n|)⁴`, and three test
objects of `𝒮` with single HN vectors `(1, x_k)`, `x_k` distinct. -/
structure ShiftedCuspHypotheses (Obj α : Type*) (l : Filter α) where
  /-- Half the square of the polarization, `H² = 2d`. -/
  d : ℝ
  d_pos : 0 < d
  /-- The coefficient `b_n` of `β_n = b_n H + γ_n`. -/
  b : α → ℝ
  /-- The volume parameter `t_n`, with `a_n = dt_n²`. -/
  t : α → ℝ
  /-- The point `τ_n` of the upper half-plane. -/
  τ : α → ℂ
  im_τ_pos : ∀ n, 0 < (τ n).im
  /-- The length `|γ_n|` of the shift `γ_n ∈ H^⊥`. -/
  γ : α → ℝ
  γ_nonneg : ∀ n, 0 ≤ γ n
  tendsto_t : Tendsto t l atTop
  /-- **The hypothesis on the shift**: `|γ_n|⁴/t_n² → 0`. -/
  tendsto_shift : Tendsto (fun n ↦ γ n ^ 4 / t n ^ 2) l (𝓝 0)
  /-- The mass profiles `m_n`. -/
  mass : α → Profile Obj
  /-- The objects on which the law holds (the spherical objects). -/
  𝒮 : Set Obj
  /-- The HN vectors `(ρ, θ)` (rank and degree `H·c₁`) of the cohomology sheaves of an object. -/
  hn : Obj → Multiset (ℝ × ℝ)
  /-- **Shifted masses above a height.** For `E ∈ 𝒮` there are `A_E` and `B_E` such that, whenever
  `a_n = dt_n² > A_E(1 + |γ_n|)⁴`,
  `|m_n(E) - Σ_{HN(E)} ‖ρ(P_n + q_n) + θQ_n/(2d)‖| ≤ B_E(1 + |γ_n|)`, with `q_n = |γ_n|²/2`. No
  published proof and no human review. -/
  abs_mass_sub_le : ∀ E ∈ 𝒮, ∃ A B : ℝ, ∀ n, A * (1 + γ n) ^ 4 < d * t n ^ 2 →
    |(mass n E : ℝ) - ((hn E).map fun v ↦ ‖(v.1 : ℂ) *
      (cuspP d (d * t n ^ 2) (b n) (τ n) + ((γ n ^ 2 / 2 : ℝ) : ℂ)) +
        v.2 * cuspQ d (d * t n ^ 2) (b n) (τ n) / (2 * d)‖).sum| ≤ B * (1 + γ n)
  /-- Three test objects. -/
  E : Fin 3 → Obj
  E_mem : ∀ k, E k ∈ 𝒮
  /-- Their HN vectors `(1, x_k)`. -/
  x : Fin 3 → ℝ
  hn_E : ∀ k, hn (E k) = {(1, x k)}
  x_injective : Function.Injective x

namespace ShiftedCuspHypotheses

variable {Obj α : Type*} {l : Filter α} (H : ShiftedCuspHypotheses Obj α l)

/-- `a_n = dt_n²`. -/
noncomputable def a (n : α) : ℝ := H.d * H.t n ^ 2

/-- `q_n = |γ_n|²/2`. -/
noncomputable def q (n : α) : ℝ := H.γ n ^ 2 / 2

/-- The unshifted parameter `P_n`. -/
noncomputable def P (n : α) : ℂ := cuspP H.d (H.a n) (H.b n) (H.τ n)

/-- The parameter `Q_n`, the same with and without the shift. -/
noncomputable def Q (n : α) : ℂ := cuspQ H.d (H.a n) (H.b n) (H.τ n)

/-- The shifted parameter `P^γ_n = P_n + q_n`. -/
noncomputable def Pγ (n : α) : ℂ := H.P n + (H.q n : ℂ)

lemma q_nonneg (n : α) : 0 ≤ H.q n := by unfold q; positivity

lemma a_nonneg (n : α) : 0 ≤ H.a n := by unfold a; have := H.d_pos; positivity

/-- `Im(P̄^γ Q) = 2aw(a + db² + q)`, for `τ = u + iw`. -/
theorem im_conj_Pγ_mul_Q (n : α) :
    (conj (H.Pγ n) * H.Q n).im = 2 * H.a n * (H.τ n).im * (H.a n + H.d * H.b n ^ 2 + H.q n) := by
  have h := im_conj_cuspP_mul_cuspQ H.d (H.a n) (H.b n) (H.τ n)
  have hQ : (H.Q n).im = 2 * H.a n * (H.τ n).im := by
    simp [Q, cuspQ]
  simp only [Pγ, map_add, conj_ofReal, add_mul, add_im, im_ofReal_mul, P, Q] at h hQ ⊢
  rw [h, hQ]
  ring

lemma im_conj_Pγ_mul_Q_nonneg (n : α) : 0 ≤ (conj (H.Pγ n) * H.Q n).im := by
  rw [im_conj_Pγ_mul_Q]
  have := H.d_pos.le
  have := (H.im_τ_pos n).le
  have := H.a_nonneg n
  have := H.q_nonneg n
  positivity

lemma im_conj_P_mul_Q_nonneg (n : α) : 0 ≤ (conj (H.P n) * H.Q n).im := by
  rw [P, Q, im_conj_cuspP_mul_cuspQ]
  have := H.d_pos.le
  have := (H.im_τ_pos n).le
  have := H.a_nonneg n
  positivity

/-- **The growth of the shifted parameters.**
`‖P^γ_n‖ + ‖Q_n‖ ≥ 2d(√(1 + (a_n + q_n)/d) - 1)`. -/
theorem two_mul_sqrt_sub_le_norm_add_norm (n : α) :
    2 * H.d * (Real.sqrt (1 + (H.a n + H.q n) / H.d) - 1) ≤ ‖H.Pγ n‖ + ‖H.Q n‖ := by
  refine PicardRankOne.two_mul_sqrt_sub_le_norm_add_norm H.d_pos
    (add_nonneg (H.a_nonneg n) (H.q_nonneg n)) ?_
  have h := sub_sq_div_le_re_cuspP H.d_pos (H.a n) (H.b n) (H.τ n)
  simp only [Pγ, add_re, ofReal_re, P, Q] at h ⊢
  linarith

/-- `‖P^γ_n‖ + ‖Q_n‖ ≥ 2d(t_n - 1)`. -/
theorem two_mul_sub_le_norm_add_norm (n : α) : 2 * H.d * (H.t n - 1) ≤ ‖H.Pγ n‖ + ‖H.Q n‖ := by
  refine le_trans ?_ (H.two_mul_sqrt_sub_le_norm_add_norm n)
  have hd := H.d_pos
  have h1 : H.t n ≤ Real.sqrt (1 + (H.a n + H.q n) / H.d) := by
    refine (le_abs_self _).trans (Real.abs_le_sqrt ?_)
    have : H.a n / H.d = H.t n ^ 2 := by rw [a]; field_simp
    have hq : 0 ≤ H.q n / H.d := div_nonneg (H.q_nonneg n) hd.le
    rw [add_div, this]
    linarith
  nlinarith

lemma eventually_t_pos : ∀ᶠ n in l, 0 < H.t n := H.tendsto_t.eventually_gt_atTop 0

/-- `|γ_n|²/t_n → 0`. -/
theorem tendsto_sq_div : Tendsto (fun n ↦ H.γ n ^ 2 / H.t n) l (𝓝 0) := by
  have h := (Real.continuous_sqrt.tendsto 0).comp H.tendsto_shift
  rw [Real.sqrt_zero] at h
  refine h.congr' ?_
  filter_upwards [H.eventually_t_pos] with n hn
  simp only [Function.comp_apply]
  rw [Real.sqrt_div' _ (by positivity), show H.γ n ^ 4 = (H.γ n ^ 2) ^ 2 by ring,
    Real.sqrt_sq (by positivity), Real.sqrt_sq hn.le]

/-- `1/t_n → 0`. -/
lemma tendsto_inv_t : Tendsto (fun n ↦ (H.t n)⁻¹) l (𝓝 0) := H.tendsto_t.inv_tendsto_atTop

/-- `|γ_n|/t_n → 0`. -/
theorem tendsto_div : Tendsto (fun n ↦ H.γ n / H.t n) l (𝓝 0) := by
  have h : Tendsto (fun n ↦ H.γ n ^ 2 / H.t n + (H.t n)⁻¹) l (𝓝 0) := by
    simpa using H.tendsto_sq_div.add H.tendsto_inv_t
  refine squeeze_zero' ?_ ?_ h
  · filter_upwards [H.eventually_t_pos] with n hn
    exact div_nonneg (H.γ_nonneg n) hn.le
  · filter_upwards [H.eventually_t_pos] with n hn
    have : H.γ n / H.t n ≤ (H.γ n ^ 2 + 1) / H.t n :=
      div_le_div_of_nonneg_right (by nlinarith [sq_nonneg (H.γ n - 1)]) hn.le
    rwa [add_div, one_div] at this

/-- **Above every height, eventually.** For every `A`, eventually `A(1 + |γ_n|)⁴ < dt_n²`. -/
theorem eventually_height_lt (A : ℝ) : ∀ᶠ n in l, A * (1 + H.γ n) ^ 4 < H.d * H.t n ^ 2 := by
  have h8 : Tendsto (fun n ↦ A * (8 * (H.t n)⁻¹ ^ 2 + 8 * (H.γ n ^ 4 / H.t n ^ 2))) l (𝓝 0) := by
    simpa using ((H.tendsto_inv_t.pow 2).const_mul 8 |>.add
      (H.tendsto_shift.const_mul 8)).const_mul A
  have hlt := h8.abs.eventually (gt_mem_nhds (by simpa using H.d_pos))
  filter_upwards [hlt, H.eventually_t_pos] with n hn ht
  have ht2 : 0 < H.t n ^ 2 := by positivity
  have hγ := H.γ_nonneg n
  have hpow : (1 + H.γ n) ^ 4 ≤ 8 + 8 * H.γ n ^ 4 := by
    have : 0 ≤ (H.γ n - 1) ^ 2 * (7 * H.γ n ^ 2 + 10 * H.γ n + 7) := by positivity
    nlinarith
  have key : A * (1 + H.γ n) ^ 4 ≤
      |A * (8 * (H.t n)⁻¹ ^ 2 + 8 * (H.γ n ^ 4 / H.t n ^ 2))| * H.t n ^ 2 := by
    have e : A * (8 * (H.t n)⁻¹ ^ 2 + 8 * (H.γ n ^ 4 / H.t n ^ 2)) * H.t n ^ 2 =
        A * (8 + 8 * H.γ n ^ 4) := by
      field_simp
    calc A * (1 + H.γ n) ^ 4 ≤ |A| * (8 + 8 * H.γ n ^ 4) := by
          rcases le_total 0 A with hA | hA
          · rw [abs_of_nonneg hA]; exact mul_le_mul_of_nonneg_left hpow hA
          · have : A * (1 + H.γ n) ^ 4 ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hA (by positivity)
            exact this.trans (by positivity)
      _ = |A * (8 * (H.t n)⁻¹ ^ 2 + 8 * (H.γ n ^ 4 / H.t n ^ 2)) * H.t n ^ 2| := by
          rw [e, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 8 + 8 * H.γ n ^ 4)]
      _ = _ := by rw [abs_mul, abs_of_pos ht2]
  calc A * (1 + H.γ n) ^ 4
      ≤ |A * (8 * (H.t n)⁻¹ ^ 2 + 8 * (H.γ n ^ 4 / H.t n ^ 2))| * H.t n ^ 2 := key
    _ < H.d * H.t n ^ 2 := mul_lt_mul_of_pos_right hn ht2

/-- `N^γ_n → ∞`. -/
theorem tendsto_norm_add_norm : Tendsto (fun n ↦ ‖H.Pγ n‖ + ‖H.Q n‖) l atTop := by
  refine tendsto_atTop_mono H.two_mul_sub_le_norm_add_norm ?_
  exact (tendsto_atTop_add_const_right _ (-1) H.tendsto_t).const_mul_atTop (by
    have := H.d_pos; positivity)

/-- Eventually `‖P^γ_n‖ + ‖Q_n‖ ≥ dt_n`. -/
lemma eventually_mul_le_norm_add_norm : ∀ᶠ n in l, H.d * H.t n ≤ ‖H.Pγ n‖ + ‖H.Q n‖ := by
  filter_upwards [H.tendsto_t.eventually_ge_atTop 2] with n hn
  have := H.two_mul_sub_le_norm_add_norm n
  have := H.d_pos
  nlinarith

/-- **The error is small.** `B(1 + |γ_n|)/N^γ_n → 0`. -/
theorem tendsto_error_div (B : ℝ) :
    Tendsto (fun n ↦ B * (1 + H.γ n) / (‖H.Pγ n‖ + ‖H.Q n‖)) l (𝓝 0) := by
  have h : Tendsto (fun n ↦ |B| / H.d * ((H.t n)⁻¹ + H.γ n / H.t n)) l (𝓝 0) := by
    simpa using (H.tendsto_inv_t.add H.tendsto_div).const_mul (|B| / H.d)
  refine squeeze_zero_norm' ?_ h
  filter_upwards [H.eventually_mul_le_norm_add_norm, H.eventually_t_pos] with n hN ht
  have hd := H.d_pos
  have hdt : 0 < H.d * H.t n := mul_pos hd ht
  have hγ := H.γ_nonneg n
  rw [Real.norm_eq_abs, abs_div, abs_mul, abs_of_nonneg (by linarith : 0 ≤ 1 + H.γ n),
    abs_of_pos (hdt.trans_le hN)]
  calc |B| * (1 + H.γ n) / (‖H.Pγ n‖ + ‖H.Q n‖) ≤ |B| * (1 + H.γ n) / (H.d * H.t n) :=
        div_le_div_of_nonneg_left (by positivity) hdt hN
    _ = |B| / H.d * ((H.t n)⁻¹ + H.γ n / H.t n) := by field_simp

/-- **The shifted cusp law is a cusp law with a growing error**, for the pair `(P^γ_n, Q_n)`. -/
noncomputable def toErrorHypotheses : LargeVolumeDiscErrorHypotheses Obj α l where
  d := H.d
  d_pos := H.d_pos
  P := H.Pγ
  Q := H.Q
  im_conj_mul_nonneg := H.im_conj_Pγ_mul_Q_nonneg
  tendsto_norm_add_norm := H.tendsto_norm_add_norm
  mass := H.mass
  𝒮 := H.𝒮
  hn := H.hn
  abs_mass_sub_le E hE := by
    obtain ⟨A, B, hAB⟩ := H.abs_mass_sub_le E hE
    refine ⟨fun n ↦ B * (1 + H.γ n), H.tendsto_error_div B, ?_⟩
    filter_upwards [H.eventually_height_lt A] with n hn
    exact hAB n hn
  E := H.E
  E_mem := H.E_mem
  x := H.x
  hn_E := H.hn_E
  x_injective := H.x_injective

/-- The Cayley coordinate `z^γ_n` of `τ^γ_eff = Q_n/(2P^γ_n)`. -/
noncomputable def discPoint (n : α) : ℂ := H.toErrorHypotheses.discPoint n

/-- The Cayley coordinate `z_n = (Q_n - 2iP_n)/(Q_n + 2iP_n)` of the unshifted `τ_eff = Q_n/(2P_n)`.
-/
noncomputable def discPoint₀ (n : α) : ℂ :=
  (H.Q n - 2 * Complex.I * H.P n) / (H.Q n + 2 * Complex.I * H.P n)

lemma discPoint_def (n : α) :
    H.discPoint n = (H.Q n - 2 * Complex.I * H.Pγ n) / (H.Q n + 2 * Complex.I * H.Pγ n) := rfl

/-- If `Im(P̄Q) ≥ 0` and `Q + 2iP = 0`, then `P = 0`. -/
lemma eq_zero_of_add_two_I_mul_eq_zero {P Q : ℂ} (him : 0 ≤ (conj P * Q).im)
    (h : Q + 2 * Complex.I * P = 0) : P = 0 := by
  have := LargeVolumeDiscHypotheses.normSq_add_two_I_mul P Q
  rw [h, map_zero] at this
  have hP : normSq P = 0 := by nlinarith [normSq_nonneg Q, normSq_nonneg P]
  exact normSq_eq_zero.1 hP

/-- `‖Q‖ ≤ ‖Q + 2iP‖` if `Im(P̄Q) ≥ 0`. -/
lemma norm_le_norm_add_two_I_mul {P Q : ℂ} (him : 0 ≤ (conj P * Q).im) :
    ‖Q‖ ≤ ‖Q + 2 * Complex.I * P‖ := by
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), ← normSq_eq_norm_sq, ← normSq_eq_norm_sq,
    LargeVolumeDiscHypotheses.normSq_add_two_I_mul]
  nlinarith [normSq_nonneg P]

/-- `‖z^γ - z‖ ≤ 4q/‖Q + 2iP^γ‖` when both denominators are nonzero. -/
lemma norm_discPoint_sub_le {n : α} (h0 : H.Q n + 2 * Complex.I * H.P n ≠ 0)
    (hγ : H.Q n + 2 * Complex.I * H.Pγ n ≠ 0) :
    ‖H.discPoint n - H.discPoint₀ n‖ ≤ 4 * H.q n / ‖H.Q n + 2 * Complex.I * H.Pγ n‖ := by
  have key : H.discPoint n - H.discPoint₀ n =
      -(4 * Complex.I * H.Q n * (H.q n : ℂ)) /
        ((H.Q n + 2 * Complex.I * H.Pγ n) * (H.Q n + 2 * Complex.I * H.P n)) := by
    rw [discPoint_def, discPoint₀, div_sub_div _ _ hγ h0]
    congr 1
    simp only [Pγ]
    ring
  have hQ := norm_le_norm_add_two_I_mul (H.im_conj_P_mul_Q_nonneg n)
  have hpos0 : 0 < ‖H.Q n + 2 * Complex.I * H.P n‖ := norm_pos_iff.2 h0
  have hposγ : 0 < ‖H.Q n + 2 * Complex.I * H.Pγ n‖ := norm_pos_iff.2 hγ
  rw [key, norm_div, norm_neg, norm_mul, norm_mul, norm_mul, norm_mul, norm_I,
    Complex.norm_ofNat, norm_real, Real.norm_of_nonneg (H.q_nonneg n),
    div_le_div_iff₀ (mul_pos hposγ hpos0) hposγ]
  have hq := H.q_nonneg n
  have : 4 * 1 * ‖H.Q n‖ * H.q n * ‖H.Q n + 2 * Complex.I * H.Pγ n‖ ≤
      4 * H.q n * (‖H.Q n + 2 * Complex.I * H.Pγ n‖ * ‖H.Q n + 2 * Complex.I * H.P n‖) := by
    have := mul_le_mul_of_nonneg_left hQ (by positivity : (0 : ℝ) ≤
      4 * H.q n * ‖H.Q n + 2 * Complex.I * H.Pγ n‖)
    nlinarith
  linarith

/-- **The shifted and the unshifted `τ_eff` have the same limits**: `z^γ_n - z_n → 0`. -/
theorem tendsto_discPoint_sub : Tendsto (fun n ↦ H.discPoint n - H.discPoint₀ n) l (𝓝 0) := by
  have h : Tendsto (fun n ↦ (4 / H.d) * (H.γ n ^ 2 / H.t n)) l (𝓝 0) := by
    simpa using H.tendsto_sq_div.const_mul (4 / H.d)
  refine squeeze_zero_norm' ?_ h
  have hd := H.d_pos
  filter_upwards [H.eventually_mul_le_norm_add_norm, H.eventually_t_pos] with n hN ht
  have ha : 0 < H.a n := by unfold a; positivity
  have hP0 : H.P n ≠ 0 := cuspP_ne_zero hd.le ha _ (H.im_τ_pos n)
  have h0 : H.Q n + 2 * Complex.I * H.P n ≠ 0 := fun h ↦
    hP0 (eq_zero_of_add_two_I_mul_eq_zero (H.im_conj_P_mul_Q_nonneg n) h)
  have hM := H.toErrorHypotheses.norm_add_norm_div_le_scale n
  change (‖H.Pγ n‖ + ‖H.Q n‖) / 8 ≤ ‖H.Q n + 2 * Complex.I * H.Pγ n‖ / 4 at hM
  have hdt : 0 < H.d * H.t n := mul_pos hd ht
  have hγpos : 0 < ‖H.Q n + 2 * Complex.I * H.Pγ n‖ := by linarith
  refine (H.norm_discPoint_sub_le h0 (norm_pos_iff.1 hγpos)).trans ?_
  rw [div_le_iff₀ hγpos]
  have : H.d * H.t n / 2 ≤ ‖H.Q n + 2 * Complex.I * H.Pγ n‖ := by linarith
  have e : 4 / H.d * (H.γ n ^ 2 / H.t n) * (H.d * H.t n / 2) = 4 * H.q n := by
    rw [q]; field_simp
  calc 4 * H.q n = 4 / H.d * (H.γ n ^ 2 / H.t n) * (H.d * H.t n / 2) := e.symm
    _ ≤ 4 / H.d * (H.γ n ^ 2 / H.t n) * ‖H.Q n + 2 * Complex.I * H.Pγ n‖ := by
        have : 0 ≤ 4 / H.d * (H.γ n ^ 2 / H.t n) := by positivity
        gcongr

/-- `z^γ_n → z` iff `z_n → z`. -/
theorem tendsto_discPoint_iff {z : ℂ} :
    Tendsto H.discPoint l (𝓝 z) ↔ Tendsto H.discPoint₀ l (𝓝 z) := by
  constructor
  · intro h
    simpa using h.sub H.tendsto_discPoint_sub
  · intro h
    simpa using h.add H.tendsto_discPoint_sub

/-- **The shifted cusp law.** For `z` in the closed disc, the normalized mass profiles converge to
the disc profile `ℓ̃_z` iff the Cayley coordinate of the unshifted `τ_eff = Q_n/(2P_n)` converges
to `z`. -/
theorem tendsto_normalized_iff {z : ℂ} (hz : z ∈ closedBall (0 : ℂ) 1) :
    Tendsto H.toErrorHypotheses.normalized l (𝓝 (H.toErrorHypotheses.discProfile z)) ↔
      Tendsto H.discPoint₀ l (𝓝 z) :=
  (H.toErrorHypotheses.tendsto_iff hz).trans H.tendsto_discPoint_iff

/-- **Every limit is a point of the disc.** The cluster points of the normalized profiles are the
disc profiles at the cluster points of `z^γ_n`. -/
theorem mapClusterPt_iff {ν : H.𝒮 → ℝ} :
    MapClusterPt ν l H.toErrorHypotheses.normalized ↔
      ∃ z ∈ closedBall (0 : ℂ) 1, MapClusterPt z l H.discPoint ∧
        H.toErrorHypotheses.discProfile z = ν :=
  H.toErrorHypotheses.mapClusterPt_iff

end ShiftedCuspHypotheses

namespace ShiftedCusp

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- **The constant grows linearly in the shift.** For finitely many bundles `G_i` with constants
`s_i`, ranks `ρ_i ≥ 0` and `m_i = c₁(G_i)^⊥/ρ_i`,
`Σ_i |s_i + ⟨γ, ρ_i m_i⟩| ≤ B(1 + |γ|)` with `B = Σ_i (|s_i| + ρ_i|m_i|)`, independent of `γ`. -/
theorem sum_abs_add_inner_le {ι : Type*} (I : Finset ι) (s ρ : ι → ℝ) (hρ : ∀ i ∈ I, 0 ≤ ρ i)
    (m : ι → F) (γ : F) :
    ∑ i ∈ I, |s i + inner ℝ γ (ρ i • m i)| ≤
      (∑ i ∈ I, (|s i| + ρ i * ‖m i‖)) * (1 + ‖γ‖) := by
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun i hi ↦ (Mukai.abs_add_inner_le (hρ i hi) _ _ _).trans ?_
  have : 0 ≤ ρ i * ‖m i‖ := mul_nonneg (hρ i hi) (norm_nonneg _)
  nlinarith [abs_nonneg (s i), norm_nonneg γ]

end ShiftedCusp

end AlgebraicGeometry.K3
