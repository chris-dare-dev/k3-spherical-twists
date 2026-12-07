/-
Copyright (c) 2026 Chris Dare. All rights reserved.
Released under the MIT license.
-/
import Mathlib.Algebra.Order.Round
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import K3Twists.Analysis.Convex.RootGauge

/-!
# The root gauge of the affine root system `Â₂` near `W(δ) = 0`

Take the root lattice of the affine diagram `Â₂` with basis `α₁, α₂, δ`, `δ` the imaginary root,
inside `V = ℝ³`. Its real roots are `±(α + kδ)` with `α ∈ {α₁, α₂, α₁ + α₂}` and `k ∈ ℤ`. For a
real linear map `W : V → ℂ` let `N_W` be the largest seminorm bounded by `|W|` on the real roots
and on `±δ`, the root gauge of `Analysis/Convex/RootGauge.lean` for this set of vectors.

Let `W_ε` be the map with `W_ε(α₁) = 1`, `W_ε(α₂) = i` and `W_ε(δ) = ε e^{iθ}`. As `ε → 0⁺`
the maps `W_ε` converge to a map vanishing on `δ`, and the values `N_{W_ε}(α₁ - α₂)` depend on
the direction `θ` of approach:

* for `θ = 3π/4` the value is `2` for every `ε > 0`
  (`RootGauge.AffineA2.rootGauge_three_pi_div_four`);
* for `θ = π/4` the values tend to `√2 = |W(α₁ - α₂)|`
  (`RootGauge.AffineA2.tendsto_rootGauge_pi_div_four`).

So `W ↦ N_W` does not extend continuously across the locus `W(δ) = 0`.

The upper bounds come from the decompositions `α₁ - α₂ = (α₁ + kδ) - (α₂ + kδ)`; the lower
bounds from `N_W(v) ≥ |W(v)|` and, for `θ = 3π/4`, from the real linear form with values
`1, -1, -ε/√2` on `α₁, α₂, δ`, which is bounded by `|W_ε|` on every root.
-/

open Complex Filter Topology Real

namespace RootGauge.AffineA2

/-- The real span of the root lattice of `Â₂`, with co-ordinates in the basis `α₁, α₂, δ`. -/
abbrev V := Fin 3 → ℝ

/-- The first simple root. -/
def α₁ : V := ![1, 0, 0]

/-- The second simple root. -/
def α₂ : V := ![0, 1, 0]

/-- The imaginary root. -/
def δ : V := ![0, 0, 1]

/-- The real roots `±(α + kδ)`, `α ∈ {α₁, α₂, α₁ + α₂}`, `k ∈ ℤ`, together with `±δ`. -/
def roots : Set V :=
  {v | ∃ k : ℤ, ∃ α ∈ ({α₁, α₂, α₁ + α₂} : Set V),
    v = α + (k : ℝ) • δ ∨ v = -(α + (k : ℝ) • δ)} ∪ {δ, -δ}

/-- The real linear map `W` with `W(α₁) = 1`, `W(α₂) = i` and `W(δ) = c`. -/
noncomputable def charge (c : ℂ) : V →ₗ[ℝ] ℂ :=
  Fintype.linearCombination ℝ ![1, I, c]

theorem charge_re (c : ℂ) (v : V) : (charge c v).re = v 0 + v 2 * c.re := by
  simp [charge, Fintype.linearCombination_apply, Fin.sum_univ_three]

theorem charge_im (c : ℂ) (v : V) : (charge c v).im = v 1 + v 2 * c.im := by
  simp [charge, Fintype.linearCombination_apply, Fin.sum_univ_three]

/-- The weight `|W|` of the root gauge. -/
noncomputable def weight (c : ℂ) (v : V) : ℝ := ‖charge c v‖

theorem weight_nonneg (c : ℂ) : ∀ w ∈ roots, 0 ≤ weight c w := fun _ _ => norm_nonneg _

theorem α₁_mem : α₁ ∈ roots := Or.inl ⟨0, α₁, by simp, Or.inl (by simp)⟩

theorem neg_α₂_mem : -α₂ ∈ roots := Or.inl ⟨0, α₂, by simp, Or.inr (by simp)⟩

theorem mem_span : α₁ - α₂ ∈ Submodule.span ℝ roots :=
  Submodule.sub_mem _ (Submodule.subset_span α₁_mem)
    (by simpa using Submodule.neg_mem _ (Submodule.subset_span neg_α₂_mem))

theorem add_smul_mem (α : V) (hα : α ∈ ({α₁, α₂, α₁ + α₂} : Set V)) (k : ℤ) :
    α + (k : ℝ) • δ ∈ roots := Or.inl ⟨k, α, hα, Or.inl rfl⟩

theorem neg_add_smul_mem (α : V) (hα : α ∈ ({α₁, α₂, α₁ + α₂} : Set V)) (k : ℤ) :
    -(α + (k : ℝ) • δ) ∈ roots := Or.inl ⟨k, α, hα, Or.inr rfl⟩

/-- The upper bound from the decomposition `α₁ - α₂ = (α₁ + kδ) - (α₂ + kδ)`. -/
theorem rootGauge_le_of_int (c : ℂ) (k : ℤ) :
    rootGauge roots (weight c) (α₁ - α₂) ≤ ‖1 + k * c‖ + ‖I + k * c‖ := by
  have h := rootGauge_le_two (weight_nonneg c) (add_smul_mem α₁ (by simp) k)
    (neg_add_smul_mem α₂ (by simp) k) 1 1
  have hv : (1 : ℝ) • (α₁ + (k : ℝ) • δ) + (1 : ℝ) • -(α₂ + (k : ℝ) • δ) = α₁ - α₂ := by
    simp only [one_smul]; abel
  rw [hv] at h
  refine h.trans (le_of_eq ?_)
  simp only [abs_one, one_mul, weight, map_neg, norm_neg, map_add, map_smul]
  congr 2 <;> simp [charge, Fintype.linearCombination_apply, Fin.sum_univ_three, α₁, α₂, δ]

/-- The lower bound `|W(α₁ - α₂)| = |1 - i|`. -/
theorem norm_le_rootGauge (c : ℂ) : ‖(1 : ℂ) - I‖ ≤ rootGauge roots (weight c) (α₁ - α₂) := by
  have h := RootGauge.norm_le_rootGauge (charge c) mem_span
  have e : charge c (α₁ - α₂) = 1 - I := by
    apply Complex.ext <;> simp [charge_re, charge_im, α₁, α₂]
  rw [e] at h
  exact h

theorem norm_one_sub_I : ‖(1 : ℂ) - I‖ = √2 := by
  rw [Complex.norm_def, Complex.normSq_apply]
  norm_num

theorem abs_le_norm_of_sq_le {x : ℝ} {z : ℂ} (h : x ^ 2 ≤ z.re * z.re + z.im * z.im) :
    |x| ≤ ‖z‖ := by
  rw [Complex.norm_def, Complex.normSq_apply]
  exact Real.abs_le_sqrt h

/-- For `W(δ) = t(-1 + i)` with `t ≥ 0`, the root gauge of `α₁ - α₂` is `2`. -/
theorem rootGauge_of_neg_one_add_I {t : ℝ} :
    rootGauge roots (weight (t * (-1 + I))) (α₁ - α₂) = 2 := by
  set c : ℂ := t * (-1 + I)
  have hre : c.re = -t := by simp [c]
  have him : c.im = t := by simp [c]
  apply le_antisymm
  · have h := rootGauge_le_of_int c 0
    simp only [Int.cast_zero, zero_mul, add_zero, norm_one, Complex.norm_I] at h
    linarith
  · let ℓ : V →ₗ[ℝ] ℝ := Fintype.linearCombination ℝ ![1, -1, -t]
    have hℓ : ∀ v : V, ℓ v = v 0 - v 1 - t * v 2 := fun v => by
      simp [ℓ, Fintype.linearCombination_apply, Fin.sum_univ_three]; ring
    have key : ∀ w ∈ roots, |ℓ w| ≤ weight c w := by
      have pos : ∀ w : V, (w 0 - w 1 - t * w 2) ^ 2 ≤
          (w 0 + w 2 * c.re) * (w 0 + w 2 * c.re) + (w 1 + w 2 * c.im) * (w 1 + w 2 * c.im) →
          |ℓ w| ≤ weight c w := fun w h => by
        rw [hℓ]; exact abs_le_norm_of_sq_le (by rwa [charge_re, charge_im])
      have neg : ∀ w : V, |ℓ w| ≤ weight c w → |ℓ (-w)| ≤ weight c (-w) := fun w h => by
        simpa [weight] using h
      have base : ∀ k : ℤ, ∀ α ∈ ({α₁, α₂, α₁ + α₂} : Set V),
          |ℓ (α + (k : ℝ) • δ)| ≤ weight c (α + (k : ℝ) • δ) := by
        intro k α hα
        apply pos
        rw [hre, him]
        rcases hα with rfl | rfl | rfl <;>
          simp [α₁, α₂, δ] <;> nlinarith [sq_nonneg ((k : ℝ) * t)]
      have hδ : |ℓ δ| ≤ weight c δ := by
        apply pos
        rw [hre, him]
        simp [δ]
        nlinarith [sq_nonneg t]
      rintro w (⟨k, α, hα, rfl | rfl⟩ | hw)
      · exact base k α hα
      · exact neg _ (base k α hα)
      · rcases hw with rfl | rfl
        · exact hδ
        · exact neg _ hδ
    have h := le_rootGauge_of_linear mem_span ℓ key
    have e : (α₁ - α₂) 0 - (α₁ - α₂) 1 - t * (α₁ - α₂) 2 = 2 := by
      simp [α₁, α₂]; norm_num
    rw [hℓ, e] at h
    exact h

theorem exp_ofReal_mul_I_eq (x : ℝ) :
    exp ((x : ℂ) * I) = ((Real.cos x : ℝ) : ℂ) + ((Real.sin x : ℝ) : ℂ) * I := by
  rw [exp_mul_I, ← ofReal_cos, ← ofReal_sin]

theorem cos_three_pi_div_four : Real.cos (3 * π / 4) = -(√2 / 2) := by
  rw [show 3 * π / 4 = π - π / 4 by ring, Real.cos_pi_sub, Real.cos_pi_div_four]

theorem sin_three_pi_div_four : Real.sin (3 * π / 4) = √2 / 2 := by
  rw [show 3 * π / 4 = π - π / 4 by ring, Real.sin_pi_sub, Real.sin_pi_div_four]

/-- At `θ = 3π/4`, `N_{W_ε}(α₁ - α₂) = 2` for every `ε ≥ 0`, so the limit as `ε → 0⁺` is `2`. -/
theorem rootGauge_three_pi_div_four (ε : ℝ) :
    rootGauge roots (weight (ε * exp ((3 * π / 4 : ℝ) * I))) (α₁ - α₂) = 2 := by
  have : (ε : ℂ) * exp ((3 * π / 4 : ℝ) * I) = ((ε * (√2 / 2) : ℝ) : ℂ) * (-1 + I) := by
    rw [exp_ofReal_mul_I_eq, cos_three_pi_div_four, sin_three_pi_div_four]
    apply Complex.ext <;> simp
  rw [this]
  exact rootGauge_of_neg_one_add_I

theorem tendsto_rootGauge_three_pi_div_four :
    Tendsto (fun ε : ℝ => rootGauge roots (weight (ε * exp ((3 * π / 4 : ℝ) * I))) (α₁ - α₂))
      (𝓝[>] 0) (𝓝 2) := by
  simp only [rootGauge_three_pi_div_four]
  exact tendsto_const_nhds

/-- At `θ = π/4`, `N_{W_ε}(α₁ - α₂) → √2` as `ε → 0⁺`. -/
theorem tendsto_rootGauge_pi_div_four :
    Tendsto (fun ε : ℝ => rootGauge roots (weight (ε * exp ((π / 4 : ℝ) * I))) (α₁ - α₂))
      (𝓝[>] 0) (𝓝 √2) := by
  set u : ℂ := exp ((π / 4 : ℝ) * I)
  have hu : u = ((√2 / 2 : ℝ) : ℂ) * (1 + I) := by
    rw [show u = exp ((π / 4 : ℝ) * I) from rfl, exp_ofReal_mul_I_eq, Real.cos_pi_div_four,
      Real.sin_pi_div_four]
    apply Complex.ext <;> simp
  -- the integers `k(ε)` with `k(ε) ε → -1/√2`
  let k : ℝ → ℤ := fun ε => round (-(1 / √2) / ε)
  have hk : Tendsto (fun ε : ℝ => (k ε : ℝ) * ε) (𝓝[>] 0) (𝓝 (-(1 / √2))) := by
    have hbound : ∀ ε : ℝ, 0 < ε → |(k ε : ℝ) * ε - -(1 / √2)| ≤ ε / 2 := by
      intro ε hε
      have h := abs_sub_round (-(1 / √2) / ε)
      have : (k ε : ℝ) * ε - -(1 / √2) = -((-(1 / √2) / ε - k ε) * ε) := by
        field_simp; ring
      rw [this, abs_neg, abs_mul, abs_of_pos hε]
      nlinarith [abs_nonneg (-(1 / √2) / ε - k ε)]
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero' (g := fun ε => ε / 2) (Eventually.of_forall fun _ => norm_nonneg _) ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with ε hε
      exact hbound ε hε
    · have : Tendsto (fun ε : ℝ => ε / 2) (𝓝 0) (𝓝 (0 / 2)) :=
        tendsto_id.div_const 2
      simpa using this.mono_left nhdsWithin_le_nhds
  let g : ℂ → ℝ := fun x => ‖1 + x‖ + ‖I + x‖
  have hg : Continuous g := by fun_prop
  have hx : Tendsto (fun ε : ℝ => (((k ε : ℝ) * ε : ℝ) : ℂ) * u) (𝓝[>] 0)
      (𝓝 (((-(1 / √2) : ℝ) : ℂ) * u)) :=
    ((continuous_ofReal.tendsto _).comp hk).mul_const u
  have hlim : g (((-(1 / √2) : ℝ) : ℂ) * u) = √2 := by
    have h2 : (√2 : ℝ) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hs : (0 : ℝ) < √2 := by positivity
    have e1 : (1 : ℂ) + ((-(1 / √2) : ℝ) : ℂ) * u = ((1 / 2 : ℝ) : ℂ) * (1 - I) := by
      rw [hu]; apply Complex.ext <;> simp <;> field_simp <;> nlinarith
    have e2 : I + ((-(1 / √2) : ℝ) : ℂ) * u = ((1 / 2 : ℝ) : ℂ) * (-1 + I) := by
      rw [hu]; apply Complex.ext <;> simp <;> field_simp <;> nlinarith
    have n2 : ‖(-1 : ℂ) + I‖ = √2 := by
      rw [Complex.norm_def, Complex.normSq_apply]; norm_num
    simp only [g, e1, e2, norm_mul, Complex.norm_real, n2, norm_one_sub_I]
    norm_num
    ring
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (hlim ▸ (hg.tendsto _).comp hx) (fun ε => ?_) (fun ε => ?_)
  · simpa [norm_one_sub_I] using norm_le_rootGauge (ε * u)
  · have h := rootGauge_le_of_int ((ε : ℂ) * u) (k ε)
    refine h.trans (le_of_eq ?_)
    simp only [g, Function.comp, ofReal_mul, ofReal_intCast]
    ring_nf

end RootGauge.AffineA2
