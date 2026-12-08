/-
Copyright (c) 2026 Chris Dare. All rights reserved.
Released under the MIT license.
-/
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.LinearAlgebra.AffineSpace.AffineMap
import Mathlib.Order.Filter.AtTopBot.Floor
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Topology.Algebra.Module.Basic
import Mathlib.Topology.Order.Basic

/-!
# The segment of limits at a hole

This file assembles Theorem 21.3 of the paper (`thm:hole-segment`) from its estimates, and proves
the part of Corollary 22.1 (`cor:k3-root-graph-interval`) which concerns the normalized masses.

Let `σ_n` be stability conditions near a hole of a root `δ`, written `σ_n = T_A^{-2k_n} τ̂_n`, with
`a_n = |Z_n(δ)| → 0` and `r_n = 2|k_n| a_n`. The proof of the theorem has three inputs:

* the **twist ladder estimate**: `|m_{σ_n}(E) - m_{τ̂_n}(E) - r_n h̄_A(E)| ≤ B_E a_n`
  (`PreStabilityCondition.WithClassMap.abs_mass_twist_word_sub_le` in `TwistLadder.lean`; here
  `m_{σ_n}(E) = m_{τ̂_n}(T_A^{2k_n} E)`);
* the **comparison with the radial segment**: `m_{τ̂_n}(E)` is within a factor `e^{±ε_n}` of
  `m_{τ_{a_n}}(E)` with `ε_n → 0` (Lemma 21.2 (b), `Hole/Radial.lean`);
* the **radial limit**: `m_{τ_a}(E) → m_*(E)` as `a → 0` (Lemma 21.2 (a)).

From these, for every object `E`, `m_{σ_n}(E) - r_n h̄_A(E) → m_*(E)`
(`tendsto_sub_of_ladder`). The rest is real analysis, done here for any functions
`m_*, h : Obj → ℝ` and a normalizing object `G` with `m_*(G) > 0`, `h(G) > 0`:

* (a) if `r_n → r < ∞` then `m_{σ_n}(E) → m_*(E) + r h(E)` and the normalized masses tend to
  `p_r = (m_* + r h)/(m_*(G) + r h(G))` (`tendsto_of_tendsto`, `tendsto_normalized`); if
  `r_n → ∞` then `m_{σ_n}(E)/r_n → h(E)` and the normalized masses tend to `p_∞ = h/h(G)`
  (`tendsto_div_of_tendsto_atTop`, `tendsto_normalized_of_tendsto_atTop`);
* (b) `p_r` is the point of weight `λ_r = r h(G)/(m_*(G) + r h(G))` on the segment from `p_0` to
  `p_∞` (`point_eq_lineMap`), every point of the segment other than `p_∞` is some `p_r`
  (`exists_point_eq_lineMap`), `r ↦ p_r` is injective when `p_0 ≠ p_∞` (`point_injOn`), and if
  `p_0 ≠ p_∞` the normalized masses converge only if `r_n` converges in `[0, ∞]`
  (`tendsto_or_tendsto_atTop_of_tendsto_normalized`);
* (c), first half: for `a_n → 0+` and every `r ≥ 0` there are integers `k_n → ∞` with
  `2 k_n a_n → r` (`exists_tendsto_two_mul_mul`).

With (a), the last item of (b) says that the normalized masses of `σ_n` converge exactly when
`r_n` converges in `[0, ∞]`, which is the first co-ordinate of the statement of Corollary 22.1.

## Implementation notes

Normalized masses are functions `Obj → ℝ` with the product topology, as in
`CategoryTheory/MassProfile/ProjectiveJoin.lean`. Which `p_r` are not images of points of the
quotient `M` (the second half of (c)) and the other two co-ordinates of the stable-norm graph in
Corollary 22.1 are not treated here.
-/

noncomputable section

open Filter Topology Set

namespace CategoryTheory.Triangulated.HoleSegment

variable {Obj : Type*} (mstar h : Obj → ℝ) (G : Obj)

/-- The normalized limit `p_r = (m_* + r h)/(m_*(G) + r h(G))`. -/
def point (r : ℝ) : Obj → ℝ := fun E ↦ (mstar E + r * h E) / (mstar G + r * h G)

/-- The end `p_∞ = h/h(G)` of the segment. -/
def pointInf : Obj → ℝ := fun E ↦ h E / h G

/-- The weight `λ_r = r h(G)/(m_*(G) + r h(G))` of `p_r` on the segment from `p_0` to `p_∞`. -/
def weight (r : ℝ) : ℝ := r * h G / (mstar G + r * h G)

variable {mstar h G}

theorem weight_nonneg (hm : 0 < mstar G) (hh : 0 < h G) {r : ℝ} (hr : 0 ≤ r) :
    0 ≤ weight mstar h G r :=
  div_nonneg (mul_nonneg hr hh.le) (by positivity)

theorem weight_lt_one (hm : 0 < mstar G) (hh : 0 < h G) {r : ℝ} (hr : 0 ≤ r) :
    weight mstar h G r < 1 := by
  rw [weight, div_lt_one (by positivity)]
  linarith

theorem one_sub_weight (hm : 0 < mstar G) (hh : 0 < h G) {r : ℝ} (hr : 0 ≤ r) :
    1 - weight mstar h G r = mstar G / (mstar G + r * h G) := by
  have : 0 < mstar G + r * h G := by positivity
  rw [weight]
  field_simp
  ring

/-- **(b) The limits lie on a segment.** `p_r = (1 - λ_r) p_0 + λ_r p_∞`. -/
theorem point_eq_lineMap (hm : 0 < mstar G) (hh : 0 < h G) {r : ℝ} (hr : 0 ≤ r) :
    point mstar h G r =
      AffineMap.lineMap (point mstar h G 0) (pointInf h G) (weight mstar h G r) := by
  have hD : 0 < mstar G + r * h G := by positivity
  funext E
  rw [AffineMap.lineMap_apply_module]
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, point, pointInf, zero_mul, add_zero]
  rw [one_sub_weight hm hh hr, weight]
  field_simp

/-- **(b) Every point of the segment other than `p_∞` is a limit `p_r`.** -/
theorem exists_point_eq_lineMap (hm : 0 < mstar G) (hh : 0 < h G) {t : ℝ} (ht₀ : 0 ≤ t)
    (ht₁ : t < 1) :
    ∃ r, 0 ≤ r ∧ point mstar h G r =
      AffineMap.lineMap (point mstar h G 0) (pointInf h G) t := by
  have h1 : 0 < 1 - t := by linarith
  have hr0 : 0 ≤ t * mstar G / ((1 - t) * h G) :=
    div_nonneg (mul_nonneg ht₀ hm.le) (mul_nonneg h1.le hh.le)
  refine ⟨t * mstar G / ((1 - t) * h G), hr0, ?_⟩
  rw [point_eq_lineMap hm hh hr0]
  congr 1
  rw [weight]
  field_simp
  ring

/-- **(b) `r ↦ p_r` is injective** on `[0, ∞)` when `p_0 ≠ p_∞`. -/
theorem point_injOn (hm : 0 < mstar G) (hh : 0 < h G)
    (hne : point mstar h G 0 ≠ pointInf h G) : InjOn (point mstar h G) (Ici 0) := by
  intro r hr s hs hrs
  rw [point_eq_lineMap hm hh hr, point_eq_lineMap hm hh hs] at hrs
  have hw := (AffineMap.lineMap_injective ℝ hne) hrs
  simp only [weight] at hw
  have hDr : 0 < mstar G + r * h G := by have := hr.out; positivity
  have hDs : 0 < mstar G + s * h G := by have := hs.out; positivity
  rw [div_eq_div_iff hDr.ne' hDs.ne'] at hw
  have : (r - s) * (h G * mstar G) = 0 := by linear_combination hw
  rcases mul_eq_zero.1 this with h0 | h0
  · linarith
  · nlinarith

/-- `p_∞` is not a point `p_r` with `r < ∞` when `p_0 ≠ p_∞`. -/
theorem point_ne_pointInf (hm : 0 < mstar G) (hh : 0 < h G)
    (hne : point mstar h G 0 ≠ pointInf h G) {r : ℝ} (hr : 0 ≤ r) :
    point mstar h G r ≠ pointInf h G := by
  intro heq
  rw [point_eq_lineMap hm hh hr] at heq
  have h1 : AffineMap.lineMap (point mstar h G 0) (pointInf h G) (1 : ℝ) = pointInf h G :=
    AffineMap.lineMap_apply_one _ _
  exact (weight_lt_one hm hh hr).ne ((AffineMap.lineMap_injective ℝ hne) (heq.trans h1.symm))

/-! ### Convergence of the masses -/

variable {m : ℕ → Obj → ℝ} {r : ℕ → ℝ}

/-- **The expansion of the masses.** If `|m_n(E) - m̂_n(E) - r_n h(E)| ≤ B a_n` with `a_n → 0`
(the twist ladder estimate), `m̂_n(E)` lies between `e^{-ε_n} μ_n(E)` and `e^{ε_n} μ_n(E)` with
`ε_n → 0` (the comparison with the radial segment), and `μ_n(E) → m_*(E)` (the radial limit),
then `m_n(E) - r_n h(E) → m_*(E)`. -/
theorem tendsto_sub_of_ladder {mhat μ : ℕ → ℝ} {a ε : ℕ → ℝ} {E : Obj} {B : ℝ}
    (hladder : ∀ n, |m n E - mhat n - r n * h E| ≤ B * a n) (ha : Tendsto a atTop (𝓝 0))
    (hcmp : ∀ n, mhat n ∈ Icc (Real.exp (-ε n) * μ n) (Real.exp (ε n) * μ n))
    (hε : Tendsto ε atTop (𝓝 0)) (hμ : Tendsto μ atTop (𝓝 (mstar E))) :
    Tendsto (fun n ↦ m n E - r n * h E) atTop (𝓝 (mstar E)) := by
  have hhat : Tendsto mhat atTop (𝓝 (mstar E)) := by
    have h1 : Tendsto (fun n ↦ Real.exp (-ε n) * μ n) atTop (𝓝 (mstar E)) := by
      simpa using ((Real.continuous_exp.tendsto 0).comp hε.neg).mul hμ
    have h2 : Tendsto (fun n ↦ Real.exp (ε n) * μ n) atTop (𝓝 (mstar E)) := by
      simpa using ((Real.continuous_exp.tendsto 0).comp hε).mul hμ
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le h1 h2 (fun n ↦ (hcmp n).1)
      (fun n ↦ (hcmp n).2)
  have herr : Tendsto (fun n ↦ m n E - mhat n - r n * h E) atTop (𝓝 0) := by
    refine squeeze_zero_norm (fun n ↦ ?_) (by simpa using ha.const_mul B)
    rw [Real.norm_eq_abs]
    exact hladder n
  have := herr.add hhat
  rw [zero_add] at this
  exact this.congr fun n ↦ by ring

variable (hexp : ∀ E, Tendsto (fun n ↦ m n E - r n * h E) atTop (𝓝 (mstar E)))
include hexp

/-- **(a), finite `r`: the masses.** If `r_n → r` then `m_n(E) → m_*(E) + r h(E)`. -/
theorem tendsto_of_tendsto {ρ : ℝ} (hr : Tendsto r atTop (𝓝 ρ)) (E : Obj) :
    Tendsto (fun n ↦ m n E) atTop (𝓝 (mstar E + ρ * h E)) :=
  ((hexp E).add (hr.mul_const (h E))).congr fun n ↦ by ring

/-- **(a), finite `r`: the normalized masses** tend to `p_r`. -/
theorem tendsto_normalized (hm : 0 < mstar G) (hh : 0 < h G) {ρ : ℝ} (hρ : 0 ≤ ρ)
    (hr : Tendsto r atTop (𝓝 ρ)) :
    Tendsto (fun n E ↦ m n E / m n G) atTop (𝓝 (point mstar h G ρ)) :=
  tendsto_pi_nhds.2 fun E ↦ (tendsto_of_tendsto hexp hr E).div
    (tendsto_of_tendsto hexp hr G) (by positivity)

/-- **(a), infinite `r`: the masses.** If `r_n → ∞` then `m_n(E)/r_n → h(E)`. -/
theorem tendsto_div_of_tendsto_atTop (hr : Tendsto r atTop atTop) (E : Obj) :
    Tendsto (fun n ↦ m n E / r n) atTop (𝓝 (h E)) := by
  have h1 : Tendsto (fun n ↦ (m n E - r n * h E) / r n) atTop (𝓝 0) :=
    (hexp E).div_atTop hr
  have := h1.add_const (h E)
  rw [zero_add] at this
  refine this.congr' ?_
  filter_upwards [hr.eventually_gt_atTop 0] with n hn
  field_simp
  ring

/-- **(a), infinite `r`: the normalized masses** tend to `p_∞ = h/h(G)`. -/
theorem tendsto_normalized_of_tendsto_atTop (hh : 0 < h G) (hr : Tendsto r atTop atTop) :
    Tendsto (fun n E ↦ m n E / m n G) atTop (𝓝 (pointInf h G)) := by
  refine tendsto_pi_nhds.2 fun E ↦ ?_
  have := (tendsto_div_of_tendsto_atTop hexp hr E).div
    (tendsto_div_of_tendsto_atTop hexp hr G) hh.ne'
  refine this.congr' ?_
  filter_upwards [hr.eventually_gt_atTop 0] with n hn
  simp only [Pi.div_apply]
  exact div_div_div_cancel_right₀ hn.ne' _ _

/-- **(b) The normalized masses converge only if `r_n` converges.** If `m_*(G) > 0`, `h(G) > 0`,
`p_0 ≠ p_∞`, `r_n ≥ 0`, and the normalized masses converge, then `r_n` converges to a finite
limit or tends to `∞`. -/
theorem tendsto_or_tendsto_atTop_of_tendsto_normalized (hm : 0 < mstar G) (hh : 0 < h G)
    (hne : point mstar h G 0 ≠ pointInf h G) (hr0 : ∀ n, 0 ≤ r n) {q : Obj → ℝ}
    (hq : Tendsto (fun n E ↦ m n E / m n G) atTop (𝓝 q)) :
    (∃ ρ, 0 ≤ ρ ∧ Tendsto r atTop (𝓝 ρ)) ∨ Tendsto r atTop atTop := by
  -- the weights `λ_n` and the denominators `D_n = m_*(G) + r_n h(G)`
  set w := fun n ↦ weight mstar h G (r n) with hwdef
  obtain ⟨D, hDdef⟩ : ∃ D : ℕ → ℝ, ∀ n, D n = mstar G + r n * h G := ⟨_, fun _ ↦ rfl⟩
  have hD : ∀ n, mstar G ≤ D n := fun n ↦ by
    have := mul_nonneg (hr0 n) hh.le; rw [hDdef]; linarith
  have hDpos : ∀ n, 0 < D n := fun n ↦ hm.trans_le (hD n)
  have hw_eq : ∀ n, w n = r n * h G / D n := fun n ↦ by rw [hDdef]; rfl
  have h1w : ∀ n, 1 - w n = mstar G / D n := fun n ↦ by
    rw [hDdef]; exact one_sub_weight hm hh (hr0 n)
  -- a co-ordinate at which `p_0` and `p_∞` differ
  obtain ⟨E, hE⟩ : ∃ E, point mstar h G 0 E ≠ pointInf h G E := by
    by_contra hall
    push Not at hall
    exact hne (funext hall)
  obtain ⟨L, hLdef⟩ : ∃ L : ℕ → Obj → ℝ, ∀ n F, L n F = point mstar h G (r n) F :=
    ⟨_, fun _ _ ↦ rfl⟩
  have hL : ∀ n F, L n F = point mstar h G 0 F + w n * (pointInf h G F - point mstar h G 0 F) :=
    fun n F ↦ by
      rw [hLdef, point_eq_lineMap hm hh (hr0 n), AffineMap.lineMap_apply_module]
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, w]
      ring
  have hLD : ∀ n F, D n * L n F = mstar F + r n * h F := fun n F ↦ by
    rw [hLdef, point, ← hDdef]
    field_simp [(hDpos n).ne']
  -- `L_n` is bounded at each co-ordinate
  have hLb : ∀ F, ∃ M, 0 ≤ M ∧ ∀ n, |L n F| ≤ M := fun F ↦ by
    refine ⟨|point mstar h G 0 F| + |pointInf h G F - point mstar h G 0 F|, by positivity,
      fun n ↦ ?_⟩
    rw [hL]
    have hw0 := weight_nonneg hm hh (hr0 n)
    have hw1 := (weight_lt_one hm hh (hr0 n)).le
    calc |point mstar h G 0 F + w n * (pointInf h G F - point mstar h G 0 F)|
        ≤ |point mstar h G 0 F| + |w n * (pointInf h G F - point mstar h G 0 F)| :=
          abs_add_le _ _
      _ ≤ _ := by
          rw [abs_mul, abs_of_nonneg hw0]
          gcongr
          exact mul_le_of_le_one_left (abs_nonneg _) hw1
  -- the normalized masses minus `L_n` tend to `0`
  have hε : ∀ F, Tendsto (fun n ↦ m n F - r n * h F - mstar F) atTop (𝓝 0) := fun F ↦ by
    simpa using (hexp F).sub_const (mstar F)
  have hdiff : ∀ F, Tendsto (fun n ↦ m n F / m n G - L n F) atTop (𝓝 0) := fun F ↦ by
    obtain ⟨M, hM0, hM⟩ := hLb F
    have hev : ∀ᶠ n in atTop, mstar G / 2 ≤ D n + (m n G - r n * h G - mstar G) := by
      filter_upwards [(hε G).eventually (Ioi_mem_nhds (by linarith : -(mstar G / 2) < 0))]
        with n hn
      have := hD n
      linarith
    have hkey : ∀ᶠ n in atTop, |m n F / m n G - L n F| ≤
        (|m n F - r n * h F - mstar F| + M * |m n G - r n * h G - mstar G|) / (mstar G / 2) := by
      filter_upwards [hev] with n hn
      set εF := m n F - r n * h F - mstar F
      set εG := m n G - r n * h G - mstar G
      have hpos : 0 < D n + εG := by linarith
      have hmG : m n G = D n + εG := by rw [hDdef]; simp only [εG]; ring
      have hmF : m n F = D n * L n F + εF := by rw [hLD]; simp only [εF]; ring
      rw [hmG, hmF, show (D n * L n F + εF) / (D n + εG) - L n F =
        (εF - L n F * εG) / (D n + εG) by field_simp; ring, abs_div,
        abs_of_pos hpos]
      have hnum : |εF - L n F * εG| ≤ |εF| + M * |εG| := by
        calc |εF - L n F * εG| ≤ |εF| + |L n F * εG| := abs_sub _ _
          _ ≤ _ := by rw [abs_mul]; gcongr; exact hM n
      calc |εF - L n F * εG| / (D n + εG) ≤ (|εF| + M * |εG|) / (D n + εG) := by
            gcongr
        _ ≤ _ := div_le_div_of_nonneg_left (by positivity) (by linarith) hn
    refine squeeze_zero_norm' (by simpa [Real.norm_eq_abs] using hkey) ?_
    have := (((hε F).abs).add (((hε G).abs).const_mul M)).div_const (mstar G / 2)
    simpa using this
  -- so `L_n(E) → q(E)`, hence `λ_n → λ`
  have hLE : Tendsto (fun n ↦ L n E) atTop (𝓝 (q E)) := by
    have := (tendsto_pi_nhds.1 hq E).sub (hdiff E)
    rw [sub_zero] at this
    exact this.congr fun n ↦ by ring
  set d := pointInf h G E - point mstar h G 0 E
  have hd : d ≠ 0 := sub_ne_zero.2 (Ne.symm hE)
  set l := (q E - point mstar h G 0 E) / d
  have hw : Tendsto w atTop (𝓝 l) := by
    have := (hLE.sub_const (point mstar h G 0 E)).div_const d
    refine this.congr fun n ↦ ?_
    rw [hL, add_sub_cancel_left, mul_div_assoc, div_self hd, mul_one]
  have hl1 : l ≤ 1 := le_of_tendsto' hw fun n ↦ (weight_lt_one hm hh (hr0 n)).le
  have hl0 : 0 ≤ l := ge_of_tendsto' hw fun n ↦ weight_nonneg hm hh (hr0 n)
  -- `r_n = λ_n m_*(G) / ((1 - λ_n) h(G))`
  have hrw : ∀ n, r n = w n * mstar G / ((1 - w n) * h G) := fun n ↦ by
    rw [h1w, hw_eq]
    have := hDpos n
    field_simp
  rcases hl1.lt_or_eq with hlt | heq
  · left
    have h1l : 0 < 1 - l := by linarith
    refine ⟨l * mstar G / ((1 - l) * h G),
      div_nonneg (mul_nonneg hl0 hm.le) (mul_nonneg h1l.le hh.le), ?_⟩
    have := (hw.mul_const (mstar G)).div
      (((tendsto_const_nhds (x := (1 : ℝ))).sub hw).mul_const (h G)) (mul_pos h1l hh).ne'
    exact this.congr fun n ↦ (hrw n).symm
  · right
    -- `1 - λ_n = m_*(G) / D_n → 0+`, so `D_n → ∞`
    have h1 : Tendsto (fun n ↦ 1 - w n) atTop (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun n ↦ ?_⟩
      · simpa [heq] using (tendsto_const_nhds (x := (1 : ℝ))).sub hw
      · simp only [mem_Ioi, sub_pos]
        exact weight_lt_one hm hh (hr0 n)
    have h2 : Tendsto (fun n ↦ (1 - w n)⁻¹) atTop atTop := tendsto_inv_nhdsGT_zero.comp h1
    have h3 : ∀ n, mstar G * (1 - w n)⁻¹ = D n := fun n ↦ by
      rw [h1w]
      have := hDpos n
      field_simp
    have hDtop : Tendsto D atTop atTop := (h2.const_mul_atTop hm).congr h3
    have : Tendsto (fun n ↦ (D n + -mstar G) / h G) atTop atTop :=
      (tendsto_atTop_add_const_right _ (-mstar G) hDtop).atTop_div_const hh
    refine this.congr fun n ↦ ?_
    rw [hDdef]
    field_simp
    ring

omit hexp in
/-- **(c), the sequences.** If `a_n > 0` and `a_n → 0`, then for every `r ≥ 0` there are natural
numbers `k_n → ∞` with `2 k_n a_n → r`: every `p_r` is a limit of normalized masses along a
sequence with `|k_n| → ∞`. -/
theorem exists_tendsto_two_mul_mul {a : ℕ → ℝ} (ha0 : ∀ n, 0 < a n)
    (ha : Tendsto a atTop (𝓝 0)) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    ∃ k : ℕ → ℕ, Tendsto k atTop atTop ∧ Tendsto (fun n ↦ 2 * k n * a n) atTop (𝓝 ρ) := by
  -- `k_n = ⌈ρ / (2 a_n)⌉ + ⌊a_n^{-1/2}⌋`
  set k : ℕ → ℕ := fun n ↦ ⌈ρ / (2 * a n)⌉₊ + ⌊Real.sqrt (a n)⁻¹⌋₊
  have ha' : Tendsto a atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.2 ⟨ha, Eventually.of_forall ha0⟩
  have hsq : Tendsto (fun n ↦ Real.sqrt (a n)⁻¹) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp (tendsto_inv_nhdsGT_zero.comp ha')
  refine ⟨k, ?_, ?_⟩
  · exact tendsto_atTop_mono (fun n ↦ Nat.le_add_left _ _)
      ((tendsto_nat_floor_atTop).comp hsq)
  · -- `ρ ≤ 2 k_n a_n ≤ ρ + 2 a_n + 2 √a_n`
    have hlo : ∀ n, ρ ≤ 2 * k n * a n := fun n ↦ by
      have h1 := Nat.le_ceil (ρ / (2 * a n))
      have h2 : (⌈ρ / (2 * a n)⌉₊ : ℝ) ≤ k n := by simp [k]
      have := ha0 n
      calc ρ = 2 * (ρ / (2 * a n)) * a n := by field_simp
        _ ≤ 2 * k n * a n := by gcongr; exact h1.trans h2
    have hhi : ∀ n, 2 * k n * a n ≤ ρ + 2 * a n + 2 * Real.sqrt (a n) := fun n ↦ by
      have h0 := ha0 n
      have h1 := Nat.ceil_lt_add_one (show 0 ≤ ρ / (2 * a n) by positivity)
      have h2 := Nat.floor_le (show 0 ≤ Real.sqrt (a n)⁻¹ by positivity)
      have hk : (k n : ℝ) ≤ ρ / (2 * a n) + 1 + Real.sqrt (a n)⁻¹ := by
        simp only [k, Nat.cast_add]
        linarith
      have hs : Real.sqrt (a n)⁻¹ * a n = Real.sqrt (a n) := by
        rw [Real.sqrt_inv]
        have hs0 : 0 < Real.sqrt (a n) := Real.sqrt_pos.2 h0
        field_simp
        rw [Real.sq_sqrt h0.le]
      calc 2 * k n * a n ≤ 2 * (ρ / (2 * a n) + 1 + Real.sqrt (a n)⁻¹) * a n := by gcongr
        _ = ρ + 2 * a n + 2 * (Real.sqrt (a n)⁻¹ * a n) := by field_simp
        _ = _ := by rw [hs]
    have hup : Tendsto (fun n ↦ ρ + 2 * a n + 2 * Real.sqrt (a n)) atTop (𝓝 ρ) := by
      have := ((tendsto_const_nhds (x := ρ)).add (ha.const_mul 2)).add
        (((Real.continuous_sqrt.tendsto 0).comp ha).const_mul 2)
      simpa using this
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hup hlo hhi

end CategoryTheory.Triangulated.HoleSegment
