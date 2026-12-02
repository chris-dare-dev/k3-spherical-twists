/-
Copyright (c) 2026 Chris Dare. All rights reserved.
Released under the MIT license.
-/
import K3Twists.AlgebraicGeometry.Surface.K3.ShiftedCusp

/-!
# The shifted cusp law on classes of Picard rank two

A model of `ShiftedCuspHypotheses` on the formal direct sums of classes of a lattice
`NS = ℤH ⊕ ℤN` with `H² = 2d` and `N ∈ H^⊥`, `|N| = ν`. A summand `(r, c, m, s)` is the class
`(r, cH + mN, s)`. For a shift `γ = (|γ|/ν)N` the charge of `σ^{b,γ}_{t,τ}` on it is

  `r(P + q) + cQ - s - ⟨γ, mN⟩ = r(P + q) + cQ - s - |γ|νm`,

the mass of a sum is the sum of the absolute values of the charges of its summands, and the HN
vector of a summand is `(r, 2dc)`. The field `abs_mass_sub_le` then holds with no height and with
`B = Σ_j (|s_j| + ν|m_j|)`, because `|s + |γ|νm| ≤ (|s| + ν|m|)(1 + |γ|)`. The test objects are
`𝒪, 𝒪(H), 𝒪(2H)`.

So the shifted law runs on classes. At `d = ν = 1`, along `b = 0`, `τ = i`, `t → ∞` with the shift
`|γ_t| = t^{1/4}` (so `|γ_t|⁴/t² = 1/t → 0`, while `|γ_t| → ∞`), the unshifted `τ_eff` is `i` for
every `t`, and the normalized masses converge to the disc profile at its Cayley coordinate `0`.

As for the model of Picard rank one, the masses are those of direct sums of semistable objects of
the given classes; the model says nothing about which objects of `D^b(X)` have these HN factors.

Built by `lake test`.
-/

namespace K3TwistsTest.ShiftedCuspModel

open Filter Topology Complex AlgebraicGeometry.K3 PicardRankOne
open scoped NNReal

/-- A summand `(r, c, m, s)`: the class `(r, cH + mN, s)`. -/
abbrev Cls := ℤ × ℤ × ℤ × ℤ

/-- Formal direct sums of classes. -/
abbrev Obj := Multiset Cls

/-- The charge `r(P + q) + cQ - s - gνm` of a summand, for `g = |γ|`. -/
noncomputable def charge (ν : ℝ) (P Q : ℂ) (q g : ℝ) (x : Cls) : ℂ :=
  (x.1 : ℂ) * (P + (q : ℂ)) + (x.2.1 : ℂ) * Q - (x.2.2.2 : ℂ) - ((g * ν * x.2.2.1 : ℝ) : ℂ)

/-- The mass `Σ_j ‖charge(x_j)‖` of a sum. -/
noncomputable def massR (ν : ℝ) (P Q : ℂ) (q g : ℝ) (U : Obj) : ℝ :=
  (U.map fun x ↦ ‖charge ν P Q q g x‖).sum

lemma massR_nonneg (ν : ℝ) (P Q : ℂ) (q g : ℝ) (U : Obj) : 0 ≤ massR ν P Q q g U :=
  Multiset.sum_nonneg fun _ hx ↦ by
    obtain ⟨v, -, rfl⟩ := Multiset.mem_map.1 hx
    exact norm_nonneg _

/-- The HN vector `(r, 2dc)` of a summand. -/
def hnVec (d : ℝ) (x : Cls) : ℝ × ℝ := ((x.1 : ℝ), 2 * d * x.2.1)

/-- `|‖charge‖ - ‖r(P + q) + 2dc Q/(2d)‖| ≤ (|s| + ν|m|)(1 + g)`. -/
lemma abs_norm_charge_sub_le {d ν g : ℝ} (hd : d ≠ 0) (hν : 0 ≤ ν) (hg : 0 ≤ g) (P Q : ℂ)
    (q : ℝ) (x : Cls) :
    |‖charge ν P Q q g x‖ - ‖((hnVec d x).1 : ℂ) * (P + (q : ℂ)) + (hnVec d x).2 * Q / (2 * d)‖|
      ≤ (|(x.2.2.2 : ℝ)| + ν * |(x.2.2.1 : ℝ)|) * (1 + g) := by
  have hd' : (d : ℂ) ≠ 0 := by exact_mod_cast hd
  have h : ((hnVec d x).1 : ℂ) * (P + (q : ℂ)) + (hnVec d x).2 * Q / (2 * d) =
      (x.1 : ℂ) * (P + (q : ℂ)) + (x.2.1 : ℂ) * Q := by
    simp only [hnVec]
    push_cast
    field_simp
  rw [h]
  refine (abs_norm_sub_norm_le _ _).trans ?_
  have e : charge ν P Q q g x - ((x.1 : ℂ) * (P + (q : ℂ)) + (x.2.1 : ℂ) * Q) =
      -(((x.2.2.2 + g * ν * x.2.2.1 : ℝ)) : ℂ) := by
    simp only [charge]
    push_cast
    ring
  rw [e, norm_neg, norm_real, Real.norm_eq_abs]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul, abs_of_nonneg hg, abs_of_nonneg hν]
  have h1 : 0 ≤ |(x.2.2.2 : ℝ)| := abs_nonneg _
  have h2 : 0 ≤ ν * |(x.2.2.1 : ℝ)| := by positivity
  nlinarith

/-- **The model.** For `d > 0`, `ν ≥ 0` and a family `(b_n, |γ_n|, t_n, τ_n)` with `τ_n` in the
upper half-plane, `t_n → ∞` and `|γ_n|⁴/t_n² → 0`. -/
noncomputable def model {α : Type*} {l : Filter α} {d ν : ℝ} (hd : 0 < d) (hν : 0 ≤ ν)
    (b t : α → ℝ) (τ : α → ℂ) (hτ : ∀ n, 0 < (τ n).im) (γ : α → ℝ) (hγ : ∀ n, 0 ≤ γ n)
    (ht : Tendsto t l atTop) (hshift : Tendsto (fun n ↦ γ n ^ 4 / t n ^ 2) l (𝓝 0)) :
    ShiftedCuspHypotheses Obj α l where
  d := d
  d_pos := hd
  b := b
  t := t
  τ := τ
  im_τ_pos := hτ
  γ := γ
  γ_nonneg := hγ
  tendsto_t := ht
  tendsto_shift := hshift
  mass n := Profile.ofFun fun U ↦ (massR ν (cuspP d (d * t n ^ 2) (b n) (τ n))
    (cuspQ d (d * t n ^ 2) (b n) (τ n)) (γ n ^ 2 / 2) (γ n) U).toNNReal
  𝒮 := Set.univ
  hn U := U.map (hnVec d)
  abs_mass_sub_le U _ := ⟨0, (U.map fun x ↦ |(x.2.2.2 : ℝ)| + ν * |(x.2.2.1 : ℝ)|).sum,
    fun n _ ↦ by
      simp only [Profile.ofFun_apply]
      rw [Real.coe_toNNReal _ (massR_nonneg _ _ _ _ _ _)]
      simp only [massR, Multiset.map_map, Function.comp_def]
      rw [← Multiset.sum_map_mul_right]
      exact (Multiset.abs_sum_map_sub_sum_map_le _ _ _).trans
        (Multiset.sum_map_le_sum_map _ _ fun x _ ↦
          abs_norm_charge_sub_le hd.ne' hν (hγ n) _ _ _ x)⟩
  E k := ({((1 : ℤ), ((k : ℕ) : ℤ), (0 : ℤ), (0 : ℤ))} : Multiset Cls)
  E_mem _ := Set.mem_univ _
  x k := 2 * d * (k : ℕ)
  hn_E k := by simp [hnVec]
  x_injective i j h := by
    have hd' : (2 * d : ℝ) ≠ 0 := by positivity
    have := mul_left_cancel₀ hd' h
    exact Fin.ext (by exact_mod_cast this)

/-- The growing shift `|γ_t| = t^{1/4}`, as `√√|t|`. -/
noncomputable def shift (t : ℝ) : ℝ := Real.sqrt (Real.sqrt |t|)

lemma shift_pow_four (t : ℝ) : shift t ^ 4 = |t| := by
  rw [shift, show (4 : ℕ) = 2 * 2 from rfl, pow_mul, Real.sq_sqrt (Real.sqrt_nonneg _),
    Real.sq_sqrt (abs_nonneg _)]

lemma tendsto_shift : Tendsto (fun t : ℝ ↦ shift t ^ 4 / t ^ 2) atTop (𝓝 0) := by
  refine tendsto_inv_atTop_zero.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with t ht
  rw [shift_pow_four, abs_of_pos ht]
  field_simp

/-- The model at `d = ν = 1`, along `b = 0`, `τ = i`, `t → ∞`, with the shift `t^{1/4}`. -/
noncomputable abbrev H :=
  model one_pos zero_le_one (fun _ : ℝ ↦ 0) id (fun _ ↦ I) (fun _ ↦ by simp) shift
    (fun _ ↦ Real.sqrt_nonneg _) tendsto_id tendsto_shift

/-- The shift grows: `|γ_t| → ∞`. -/
example : Tendsto shift atTop atTop :=
  (Real.tendsto_sqrt_atTop.comp Real.tendsto_sqrt_atTop).comp tendsto_abs_atTop_atTop

/-- At `b = 0`, `τ = i` the unshifted `τ_eff` is `i`, of Cayley coordinate `0`. -/
theorem discPoint₀_eq_zero (t : ℝ) : H.discPoint₀ t = 0 := by
  simp only [ShiftedCuspHypotheses.discPoint₀, ShiftedCuspHypotheses.P,
    ShiftedCuspHypotheses.Q, ShiftedCuspHypotheses.a]
  change (cuspQ 1 (1 * t ^ 2) 0 I - 2 * I * cuspP 1 (1 * t ^ 2) 0 I) / _ = 0
  simp only [cuspP, cuspQ]
  push_cast
  ring_nf

/-- **The shifted law on classes**: with the growing shift, the normalized masses converge to the
disc profile at `0`. -/
example : Tendsto H.toErrorHypotheses.normalized atTop
    (𝓝 (H.toErrorHypotheses.discProfile 0)) :=
  (H.tendsto_normalized_iff (by simp)).2 (by
    rw [show H.discPoint₀ = fun _ ↦ 0 from funext discPoint₀_eq_zero]
    exact tendsto_const_nhds)

end K3TwistsTest.ShiftedCuspModel
