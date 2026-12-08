/-
Copyright (c) 2026 Chris Dare. All rights reserved.
Released under the MIT license.
-/
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Topology.Order.Basic
import K3Twists.AlgebraicGeometry.Surface.K3.PicardRankOne.CentralCharge

/-!
# No mass limit at the ideal point of a line bundle

On a K3 surface of Picard rank one with `H² = 2d`, let `A = 𝒪_X` with hole `h_A = i/√d`, and
`L_j = 𝒪_X(jH)`, `N_j = 2 + dj² = -⟨v(A), v(L_j)⟩`. Two approaches to the ideal point of the
twist `T_A²` give different limits of the normalized masses:

* along the radial approach `h_A + iρ`, `ρ → 0`, inside the geometric sheet, `L_j` stays stable
  and its mass tends to `|Z_{h_A}(L_j)| = |-dj² + 2ij√d| = √(N_j² - 4)`
  (`AlgebraicGeometry.K3.PicardRankOne.norm_charge_hole_lineBundle`);
* along the orbit `T_A^{2l} y`, the normalized masses tend to the reduced `Hom` function `h̄_A`,
  with `h̄_A(L_j) = dim H⁰(L_j) = N_j`.

So the mass ratio `m(L₂)/m(L₁)` tends to `√(N₂² - 4)/√(N₁² - 4)` along the first and to `N₂/N₁`
along the second, and these differ since `s ↦ √(s² - 4)/s` is strictly increasing for `s ≥ 2`
(`Real.strictMonoOn_sqrt_sq_sub_four_div`, `Real.sqrt_div_sqrt_ne_div`). Hence no function
continuous at the ideal point extends the mass ratio
(`AlgebraicGeometry.K3.PicardRankOne.not_exists_continuousAt_extend_massRatio`).

That both approaches converge to the same point of the ideal circle, the fixed point of the
parabolic deck transformation `T_A²`, needs the conformal structure of the cover of the punctured
half-plane, which is not formalized; here it is the hypothesis that both filters tend to the
point `ξ` of a topological space `Y` containing the image of the cover.
-/

open Filter Topology Set Complex

namespace Real

/-- `s ↦ √(s² - 4)/s` is strictly increasing on `[2, ∞)`. -/
theorem strictMonoOn_sqrt_sq_sub_four_div :
    StrictMonoOn (fun s : ℝ => √(s ^ 2 - 4) / s) (Ici 2) := by
  intro s hs t ht hst
  simp only [mem_Ici] at hs ht
  have hs0 : 0 < s := by linarith
  have ht0 : 0 < t := by linarith
  have key : ∀ u : ℝ, 0 < u → √(u ^ 2 - 4) / u = √(1 - 4 / u ^ 2) := fun u hu => by
    rw [show 1 - 4 / u ^ 2 = (u ^ 2 - 4) / u ^ 2 by field_simp, Real.sqrt_div' _ (by positivity),
      Real.sqrt_sq hu.le]
  simp only [key s hs0, key t ht0]
  apply Real.sqrt_lt_sqrt
  · rw [sub_nonneg, div_le_one (by positivity)]; nlinarith
  · have : 4 / t ^ 2 < 4 / s ^ 2 := div_lt_div_of_pos_left (by norm_num) (by positivity)
      (by nlinarith)
    linarith

/-- For `2 < N₁ < N₂` the ratios `√(N₂² - 4)/√(N₁² - 4)` and `N₂/N₁` differ. -/
theorem sqrt_div_sqrt_ne_div {N₁ N₂ : ℝ} (h₁ : 2 < N₁) (h₁₂ : N₁ < N₂) :
    √(N₂ ^ 2 - 4) / √(N₁ ^ 2 - 4) ≠ N₂ / N₁ := by
  intro h
  have hN₁ : 0 < N₁ := by linarith
  have hN₂ : 0 < N₂ := by linarith
  have hs₁ : 0 < √(N₁ ^ 2 - 4) := Real.sqrt_pos.2 (by nlinarith)
  have hmono := strictMonoOn_sqrt_sq_sub_four_div (mem_Ici.2 h₁.le)
    (mem_Ici.2 (h₁.trans h₁₂).le) h₁₂
  simp only at hmono
  rw [div_lt_div_iff₀ hN₁ hN₂] at hmono
  rw [div_eq_div_iff hs₁.ne' hN₁.ne'] at h
  linarith

end Real

namespace AlgebraicGeometry.K3.PicardRankOne

/-- At the hole `i/√d` of `𝒪_X`, the line bundle `𝒪_X(jH)`, of class `(1, j, dj² + 1)`, has
central charge `-dj² + 2ij√d`. -/
theorem charge_hole_lineBundle {d : ℝ} (hd : 0 < d) (j : ℝ) :
    charge d (I / √d) ⟨1, j, d * j ^ 2 + 1⟩ =
      ((-(d * j ^ 2) : ℝ) : ℂ) + ((2 * j * √d : ℝ) : ℂ) * I := by
  have hs : (√d : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.2 hd).ne'
  have hsq : (√d : ℂ) ^ 2 = d := by exact_mod_cast Real.sq_sqrt hd.le
  simp only [charge]
  push_cast
  rw [← hsq]
  field_simp
  linear_combination (-1 : ℂ) * I_sq

/-- `|Z_{h_A}(L_j)| = √(N_j² - 4)` with `N_j = 2 + dj²`. -/
theorem norm_charge_hole_lineBundle {d : ℝ} (hd : 0 < d) (j : ℝ) :
    ‖charge d (I / √d) ⟨1, j, d * j ^ 2 + 1⟩‖ = √((2 + d * j ^ 2) ^ 2 - 4) := by
  rw [charge_hole_lineBundle hd, Complex.norm_add_mul_I]
  congr 1
  rw [mul_pow, mul_pow, Real.sq_sqrt hd.le]
  ring

/-- **No continuous extension at a point with two different limits.** If two filters on `X`
whose images under `ι : X → Y` both tend to `ξ` give different limits `a ≠ b` of a function
`r : X → ℝ`, then no function on `Y` continuous at `ξ` restricts to `r`. -/
theorem not_exists_continuousAt_extend {X Y : Type*} [TopologicalSpace Y] {ι : X → Y} {ξ : Y}
    {l₁ l₂ : Filter X} [l₁.NeBot] (h₁ : Tendsto ι l₁ (𝓝 ξ)) (h₂ : Tendsto ι l₂ (𝓝 ξ))
    {r : X → ℝ} {a b : ℝ} (ha : Tendsto r l₁ (𝓝 a)) (hb : Tendsto r l₂ (𝓝 b)) [l₂.NeBot]
    (hab : a ≠ b) : ¬ ∃ g : Y → ℝ, ContinuousAt g ξ ∧ ∀ x, g (ι x) = r x := by
  rintro ⟨g, hg, hgr⟩
  have hr : r = g ∘ ι := funext fun x => (hgr x).symm
  have e₁ : Tendsto r l₁ (𝓝 (g ξ)) := hr ▸ hg.tendsto.comp h₁
  have e₂ : Tendsto r l₂ (𝓝 (g ξ)) := hr ▸ hg.tendsto.comp h₂
  exact hab ((tendsto_nhds_unique ha e₁).trans (tendsto_nhds_unique hb e₂).symm)

/-- **The mass ratio has no limit at the ideal point of `𝒪_X`.** Let `m x` be the masses of
`L₁ = 𝒪_X(H)` and `L₂ = 𝒪_X(2H)` at the points `x` of the cover, mapped by `ι` to a space `Y`
containing the ideal point `ξ`. Suppose that along a filter `l₁` (the radial approach to the hole
`i/√d`) the masses tend to `|Z_{h_A}(L_j)|`, and along `l₂` (the orbit `T_A^{2l} y`) the
normalized masses `m x j / n x` tend to `h̄_A(L_j) = N_j = 2 + dj²`, both filters tending to `ξ`.
Then the ratio `m(L₂)/m(L₁)` extends to no function continuous at `ξ`. -/
theorem not_exists_continuousAt_extend_massRatio {X Y : Type*} [TopologicalSpace Y]
    {ι : X → Y} {ξ : Y} {l₁ l₂ : Filter X} [l₁.NeBot] [l₂.NeBot] (h₁ : Tendsto ι l₁ (𝓝 ξ))
    (h₂ : Tendsto ι l₂ (𝓝 ξ)) {d : ℝ} (hd : 0 < d) (m₁ m₂ n : X → ℝ)
    (hn : ∀ᶠ x in l₂, n x ≠ 0)
    (hrad₁ : Tendsto m₁ l₁ (𝓝 ‖charge d (I / √d) ⟨1, ((1 : ℝ) : ℂ), d * ((1 : ℝ) : ℂ) ^ 2 + 1⟩‖))
    (hrad₂ : Tendsto m₂ l₁ (𝓝 ‖charge d (I / √d) ⟨1, ((2 : ℝ) : ℂ), d * ((2 : ℝ) : ℂ) ^ 2 + 1⟩‖))
    (horb₁ : Tendsto (fun x => m₁ x / n x) l₂ (𝓝 (2 + d * 1 ^ 2)))
    (horb₂ : Tendsto (fun x => m₂ x / n x) l₂ (𝓝 (2 + d * 2 ^ 2))) :
    ¬ ∃ g : Y → ℝ, ContinuousAt g ξ ∧ ∀ x, g (ι x) = m₂ x / m₁ x := by
  rw [norm_charge_hole_lineBundle hd 1] at hrad₁
  rw [norm_charge_hole_lineBundle hd 2] at hrad₂
  have hs₁ : √((2 + d * 1 ^ 2) ^ 2 - 4) ≠ 0 := (Real.sqrt_pos.2 (by nlinarith)).ne'
  refine not_exists_continuousAt_extend h₁ h₂ (hrad₂.div hrad₁ hs₁)
    ((horb₂.div horb₁ (by positivity)).congr' (hn.mono fun x hx => ?_)) ?_
  · rw [Pi.div_apply, div_div_div_cancel_right₀ hx]
  · exact Real.sqrt_div_sqrt_ne_div (by nlinarith) (by nlinarith)

end AlgebraicGeometry.K3.PicardRankOne
