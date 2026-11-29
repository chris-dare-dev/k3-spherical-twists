/-
Copyright (c) 2026 Chris Dare. All rights reserved.
Released under the MIT license.
-/
import K3Twists.GroupTheory.GroupAction.CountCocycle
import K3Twists.GroupTheory.GroupAction.TwistSystem

/-!
# Tight seeds bound the exponent of the centre counts from below

A count cocycle (`CountCocycleHypotheses`) gives exact rates on tight seeds
(`CountCocycleHypotheses.tendsto_tight`), and a twist system (`HomTwistSystem₀`) has an exponent
`η = lim log P_N / N` of its centre counts. This file connects the two: when the signed vectors of
a count cocycle are detected by the counts from the centres, `|v(Y)_k| ≤ h(S_{σ(k)}, f(Y))`, the
rate of a tight seed is a lower bound for `η`.

## Main results

* `HomTwistSystem₀.le_exp_mul_homExponent`: if `x_n^{1/n} → r` and `x_n ≤ P_{nl+c}`, then
  `r ≤ e^{lη}`;
* `HomTwistSystem₀.gelfandRadius_countWord_le_exp`: **a tight rate bounds `η` from below.** Under
  sign coherence, a tight seed `Y₀` with `f(Y₀) = U S_j` and counts bounded below gives
  `ρ(P_W) ≤ e^{|W| η}` for every word `W` of the cocycle. The cocycle may live on other objects
  and another monoid (for instance on the words in two letters, acting on the orbit of a centre);
  only the map `f` and the detection inequality connect it to the twist system.
-/

open Filter Topology Real Matrix
open scoped Matrix.Norms.Operator

namespace HomTwistSystem₀

variable {G Obj ι α : Type*} [Group G] [MulAction G Obj] (H : HomTwistSystem₀ G Obj ι α)
variable [Fintype ι] [Fintype α] [Nonempty ι]

/-- **Lower bounds for the exponent from an arithmetic progression of depths.** If `x ≥ 0` has
`x_n^{1/n} → r` and `x_n ≤ P_{nl+c}` for every `n`, then `r ≤ e^{lη}`. -/
theorem le_exp_mul_homExponent (hL : H.LowerBound) (hsph : H.IsSpherical) {d : ℕ}
    (hconn : H.DirectedConnected d) {x : ℕ → ℝ} (hx : ∀ n, 0 ≤ x n) {r : ℝ}
    (hlim : Tendsto (fun n : ℕ => x n ^ (n : ℝ)⁻¹) atTop (𝓝 r)) (l c : ℕ)
    (hle : ∀ n, x n ≤ H.maxCount (n * l + c)) :
    r ≤ exp (l * H.homExponent) := by
  have hη := H.tendsto_homExponent hL hsph hconn
  have hpos : ∀ N, (0 : ℝ) < H.maxCount N := fun N => by
    have := H.two_le_maxCount hsph N
    exact_mod_cast (by omega : 0 < H.maxCount N)
  have hsub : Tendsto (fun n : ℕ => log (H.maxCount (n * l + c)) / n) atTop
      (𝓝 (l * H.homExponent)) := by
    rcases Nat.eq_zero_or_pos l with hl | hl
    · subst hl
      simpa using (tendsto_const_nhds (x := log (H.maxCount c))).div_atTop
        tendsto_natCast_atTop_atTop
    · have hN : Tendsto (fun n : ℕ => n * l + c) atTop atTop :=
        tendsto_atTop_atTop.2 fun b => ⟨b, fun n hn =>
          le_trans hn ((Nat.le_mul_of_pos_right n hl).trans (Nat.le_add_right _ _))⟩
      have h1 := hη.comp hN
      have h2 : Tendsto (fun n : ℕ => (l : ℝ) + c / n) atTop (𝓝 ((l : ℝ) + 0)) :=
        tendsto_const_nhds.add (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
      rw [add_zero] at h2
      refine (h2.mul h1).congr' ?_
      filter_upwards [eventually_gt_atTop 0] with n hn
      have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
      have hN' : ((n * l + c : ℕ) : ℝ) ≠ 0 := by
        have : 0 < n * l + c := by positivity
        exact_mod_cast this.ne'
      simp only [Function.comp]
      field_simp
      push_cast
      ring
  have hexp := ((continuous_exp.tendsto _).comp hsub)
  refine le_of_tendsto_of_tendsto hlim hexp ?_
  filter_upwards [eventually_ne_atTop 0] with n hn
  simp only [Function.comp]
  rw [← rpow_inv_eq_exp_log_div (hpos _)]
  exact rpow_le_rpow (hx n) (hle n) (by positivity)

/-- **A tight rate bounds the exponent from below.** Let `C` be a count cocycle over any monoid
acting on any objects, with a map `f` to the objects of the twist system that sends each letter
of `C` to a letter `ℓ(b)` of `H`, and suppose that the signed vectors are detected by the counts
of `H`: `|v(Y)_k| ≤ h(S_{σ(k)}, f(Y))`. If the signs `e` are sign-coherent for `C` and the seed
`Y₀` is tight with counts at least `m > 0` and `f(Y₀) = U S_j` for a word `U`, then every word `W`
of `C` has `ρ(P_W) ≤ e^{|W| η}`. -/
theorem gelfandRadius_countWord_le_exp (hL : H.LowerBound) (hsph : H.IsSpherical) {d : ℕ}
    (hconn : H.DirectedConnected d) {M Obj' κ β : Type*} [Monoid M] [MulAction M Obj']
    [Fintype κ] [DecidableEq κ] (C : CountCocycleHypotheses M Obj' κ β) (f : Obj' → Obj)
    (ℓ : β → α) (hf : ∀ b Y, f (C.T b • Y) = H.T (ℓ b) • f Y) (σ : κ → ι)
    (hcmp : ∀ Y k, |C.signed Y k| ≤ H.h (H.S (σ k)) (f Y)) {e : κ → ℝ}
    (he : C.SignCoherent e) {Y₀ : Obj'} (hY₀ : C.IsTight e Y₀) {m : ℝ} (hm : 0 < m)
    (hc : ∀ k, m ≤ C.count Y₀ k) (u : List α) (j : ι) (hfY₀ : f Y₀ = H.word u • H.S j)
    (w : List β) :
    gelfandRadius (C.countWord w) ≤ exp (w.length * H.homExponent) := by
  have hfw : ∀ (v : List β) (Y : Obj'), f (C.word v • Y) = H.word (v.map ℓ) • f Y := by
    intro v Y
    induction v with
    | nil => simp [CountCocycleHypotheses.word]
    | cons b v ih =>
      simp only [CountCocycleHypotheses.word, List.map_cons, List.prod_cons, mul_smul] at ih ⊢
      rw [hf, ih, word_cons, mul_smul]
  have hpow : ∀ n : ℕ, ∃ v : List α, v.length = n * w.length + u.length ∧
      f (C.word w ^ n • Y₀) = H.word v • H.S j := by
    intro n
    induction n with
    | zero => exact ⟨u, by simp, by simpa using hfY₀⟩
    | succ n ih =>
      obtain ⟨v, hv, hfv⟩ := ih
      refine ⟨w.map ℓ ++ v, by simp [hv]; ring, ?_⟩
      rw [pow_succ', mul_smul, hfw, hfv, word_append, mul_smul]
  have hle : ∀ n : ℕ, ‖C.count (C.word w ^ n • Y₀)‖ ≤
      H.maxCount (n * w.length + u.length) := by
    intro n
    obtain ⟨v, hv, hfv⟩ := hpow n
    have htight := (C.tight_pow he hY₀ w n).1
    refine (pi_norm_le_iff_of_nonneg (Nat.cast_nonneg _)).2 fun k => ?_
    have hck : C.count (C.word w ^ n • Y₀) k = |C.signed (C.word w ^ n • Y₀) k| := by
      rw [htight]
      simp only [Pi.mul_apply, abs_mul, he.1.abs_eq, one_mul]
      exact (abs_of_nonneg (C.count_nonneg _ k)).symm
    rw [Real.norm_eq_abs, abs_of_nonneg (C.count_nonneg _ k), hck]
    refine (hcmp _ k).trans ?_
    rw [hfv]
    exact_mod_cast H.le_maxCount (σ k) j v hv.le
  exact H.le_exp_mul_homExponent hL hsph hconn (fun n => norm_nonneg _)
    (C.tendsto_tight he hY₀ hm hc w).1 w.length u.length hle

end HomTwistSystem₀
