/-
Copyright (c) 2026 Chris Dare. All rights reserved.
Released under the MIT license.
-/
import K3Twists.Analysis.Complex.PolygonLength
import Mathlib.Topology.MetricSpace.ProperSpace
import Mathlib.Topology.Separation.Hausdorff
import Mathlib.Tactic.LinearCombination

/-!
# The closed-disc embedding of polygon lengths

The large-volume disc is `D̄ = ℍ ∪ ℝ ∪ {∞}`, with the polygon lengths `ℓ_τ` of
`Analysis/Complex/PolygonLength.lean` at `τ ∈ ℍ ∪ ℝ` and `ℓ_∞` at infinity. This file models `D̄`
by the closed unit disc `|z| ≤ 1` through the Cayley coordinate `z = (τ - i)/(τ + i)`, with inverse
`τ = i(1 + z)/(1 - z)`, and the point `z = 1` for `τ = ∞`. On this model the lengths, multiplied
by `|1 - z|`, are

  `ℓ̃_z(V) = Σ_{(ρ, θ) ∈ V} ‖ρ(1 - z) + iκθ(1 + z)‖`         (`Complex.discLength`),

a continuous function of `z` on all of `ℂ` (`Complex.continuous_discLength`), with
`ℓ̃_z = |1 - z| ℓ_τ` for `z ≠ 1` (`Complex.discLength_eq_norm_mul_polygonLength`) and
`ℓ̃_1 = 2|κ| ℓ_∞` (`Complex.discLength_one`). So `ℓ̃_z` represents the point `[ℓ_τ]` of the disc.

## The embedding

On a single vector `(1, x)` the square of `ℓ̃_z` is the polynomial
`|1 - z|² - 4y Im z + y²|1 + z|²` in `y = κx` (`Complex.normSq_disc_eq`). Three distinct values of
`y` determine its three coefficients, and the coefficients determine `z`. So for three distinct
reals `x_0, x_1, x_2` and `κ ≠ 0`:

* `Complex.discTriple_injective`: `z ↦ (ℓ̃_z(1, x_k))_k` is injective on `ℂ`;
* `Complex.isClosedEmbedding_discTriple`: restricted to the closed unit disc it is a closed
  embedding, a continuous injective map from a compact space to a Hausdorff one;
* `Complex.eq_of_discTriple_eq_smul`: two points of the closed disc whose triples are positively
  proportional are equal, so the map to triples up to positive scale is injective as well.

`Complex.norm_cayley_le_one` and `Complex.cayleyInv_cayley` identify the closed upper half-plane
with the closed disc minus `1`.
-/

open Filter Topology Metric

namespace Complex

/-- The Cayley coordinate `z = (τ - i)/(τ + i)` of the closed upper half-plane. -/
noncomputable def cayley (τ : ℂ) : ℂ := (τ - I) / (τ + I)

/-- The inverse Cayley map `τ = i(1 + z)/(1 - z)`. -/
noncomputable def cayleyInv (z : ℂ) : ℂ := I * (1 + z) / (1 - z)

lemma add_I_ne_zero_of_im_nonneg {τ : ℂ} (hτ : 0 ≤ τ.im) : τ + I ≠ 0 := by
  intro h
  have := congrArg Complex.im h
  simp only [add_im, I_im, zero_im] at this
  linarith

/-- The closed upper half-plane maps into the closed unit disc. -/
theorem norm_cayley_le_one {τ : ℂ} (hτ : 0 ≤ τ.im) : ‖cayley τ‖ ≤ 1 := by
  have hne := add_I_ne_zero_of_im_nonneg hτ
  rw [cayley, norm_div, div_le_one (norm_pos_iff.2 hne), ← sq_le_sq₀ (norm_nonneg _)
    (norm_nonneg _), ← normSq_eq_norm_sq, ← normSq_eq_norm_sq]
  simp only [normSq_apply, sub_re, sub_im, add_re, add_im, I_re, I_im]
  nlinarith

lemma cayley_ne_one {τ : ℂ} (hτ : 0 ≤ τ.im) : cayley τ ≠ 1 := by
  have hne := add_I_ne_zero_of_im_nonneg hτ
  intro h
  rw [cayley, div_eq_one_iff_eq hne] at h
  have := congrArg Complex.im h
  simp only [sub_im, add_im, I_im] at this
  linarith

/-- `τ = i(1 + z)/(1 - z)` for `z = (τ - i)/(τ + i)`. -/
theorem cayleyInv_cayley {τ : ℂ} (hτ : 0 ≤ τ.im) : cayleyInv (cayley τ) = τ := by
  have hne := add_I_ne_zero_of_im_nonneg hτ
  have h1 : 1 - cayley τ = 2 * I / (τ + I) := by
    rw [cayley]; field_simp; ring
  have h2 : 1 + cayley τ = 2 * τ / (τ + I) := by
    rw [cayley]; field_simp; ring
  rw [cayleyInv, h1, h2]
  field_simp

/-- `cayley 0 = -1`: the cusp point `[R]` is `z = -1`. -/
@[simp] lemma cayley_zero : cayley 0 = -1 := by
  rw [cayley, zero_sub, zero_add, neg_div, div_self I_ne_zero]

lemma continuousAt_cayley {τ : ℂ} (hτ : 0 ≤ τ.im) : ContinuousAt cayley τ := by
  have hne := add_I_ne_zero_of_im_nonneg hτ
  unfold cayley
  fun_prop (disch := exact hne)

/-! ### Lengths on the disc model -/

/-- The length on the disc model: `ℓ̃_z(V) = Σ_{(ρ, θ) ∈ V} ‖ρ(1 - z) + iκθ(1 + z)‖`. -/
noncomputable def discLength (κ : ℝ) (z : ℂ) (V : Multiset (ℝ × ℝ)) : ℝ :=
  (V.map fun v ↦ ‖(v.1 : ℂ) * (1 - z) + I * (κ * v.2) * (1 + z)‖).sum

@[simp]
lemma discLength_cons (κ : ℝ) (z : ℂ) (v : ℝ × ℝ) (V : Multiset (ℝ × ℝ)) :
    discLength κ z (v ::ₘ V) =
      ‖(v.1 : ℂ) * (1 - z) + I * (κ * v.2) * (1 + z)‖ + discLength κ z V := by
  simp [discLength]

@[simp]
lemma discLength_singleton (κ : ℝ) (z : ℂ) (v : ℝ × ℝ) :
    discLength κ z {v} = ‖(v.1 : ℂ) * (1 - z) + I * (κ * v.2) * (1 + z)‖ := by
  simp [discLength]

lemma discLength_nonneg (κ : ℝ) (z : ℂ) (V : Multiset (ℝ × ℝ)) : 0 ≤ discLength κ z V :=
  Multiset.sum_nonneg fun _ hx ↦ by
    obtain ⟨v, -, rfl⟩ := Multiset.mem_map.1 hx
    exact norm_nonneg _

theorem continuous_discLength (κ : ℝ) (V : Multiset (ℝ × ℝ)) :
    Continuous fun z : ℂ ↦ discLength κ z V := by
  induction V using Multiset.induction_on with
  | empty => simpa [discLength] using continuous_const
  | cons v V ih =>
    simp only [discLength_cons]
    exact ((continuous_const.mul (continuous_const.sub continuous_id)).add
      (continuous_const.mul (continuous_const.add continuous_id))).norm.add ih

/-- `ℓ̃_z = |1 - z| ℓ_τ` with `τ = i(1 + z)/(1 - z)`, for `z ≠ 1`. -/
theorem discLength_eq_norm_mul_polygonLength (κ : ℝ) {z : ℂ} (hz : z ≠ 1)
    (V : Multiset (ℝ × ℝ)) :
    discLength κ z V = ‖1 - z‖ * polygonLength κ (cayleyInv z) V := by
  have hz' : 1 - z ≠ 0 := sub_ne_zero.2 (Ne.symm hz)
  rw [discLength, polygonLength, ← Multiset.sum_map_mul_left]
  congr 1
  refine Multiset.map_congr rfl fun v _ ↦ ?_
  rw [← norm_mul, cayleyInv]
  congr 1
  field_simp

/-- At `z = 1` (the point `τ = ∞`), `ℓ̃_1 = 2|κ| ℓ_∞`. -/
theorem discLength_one (κ : ℝ) (V : Multiset (ℝ × ℝ)) :
    discLength κ 1 V = 2 * |κ| * polygonLengthInfty V := by
  rw [discLength, polygonLengthInfty, ← Multiset.sum_map_mul_left]
  congr 1
  refine Multiset.map_congr rfl fun v _ ↦ ?_
  rw [show (v.1 : ℂ) * (1 - 1) + I * (κ * v.2) * (1 + 1) = ((2 * κ * v.2 : ℝ) : ℂ) * I by
    push_cast; ring, norm_mul, norm_I, mul_one, norm_real, Real.norm_eq_abs, abs_mul, abs_mul,
    abs_two]

/-- At `z = -1` (the point `τ = 0`, the cusp point `[R]`), `ℓ̃_{-1} = 2 Σ |ρ|`. -/
theorem discLength_neg_one (κ : ℝ) (V : Multiset (ℝ × ℝ)) :
    discLength κ (-1) V = 2 * (V.map fun v ↦ |v.1|).sum := by
  rw [discLength, ← Multiset.sum_map_mul_left]
  congr 1
  refine Multiset.map_congr rfl fun v _ ↦ ?_
  rw [show (v.1 : ℂ) * (1 - -1) + I * (κ * v.2) * (1 + -1) = ((2 * v.1 : ℝ) : ℂ) by
    push_cast; ring, norm_real, Real.norm_eq_abs, abs_mul, abs_two]

/-! ### Three values determine the point -/

/-- The square of `ℓ̃_z` on a single vector `(1, x)`, with `y = κx`:
`|1 - z|² - 4y Im z + y²|1 + z|²`. -/
theorem normSq_disc_eq (y : ℝ) (z : ℂ) :
    ‖(1 : ℂ) * (1 - z) + I * y * (1 + z)‖ ^ 2 =
      ((1 - z.re) ^ 2 + z.im ^ 2) - 4 * y * z.im + y ^ 2 * ((1 + z.re) ^ 2 + z.im ^ 2) := by
  rw [← normSq_eq_norm_sq]
  simp only [normSq_apply, add_re, add_im, mul_re, mul_im, sub_re, sub_im, one_re, one_im, I_re,
    I_im, ofReal_re, ofReal_im]
  ring

/-- A real polynomial of degree at most two vanishing at three distinct points is zero. -/
lemma eq_zero_of_quadratic {α β γ : ℝ} {y : Fin 3 → ℝ} (hy : Function.Injective y)
    (h : ∀ k, α + β * y k + γ * y k ^ 2 = 0) : α = 0 ∧ β = 0 ∧ γ = 0 := by
  have h01 : y 0 - y 1 ≠ 0 := sub_ne_zero.2 (hy.ne (by decide))
  have h02 : y 0 - y 2 ≠ 0 := sub_ne_zero.2 (hy.ne (by decide))
  have h12 : y 1 - y 2 ≠ 0 := sub_ne_zero.2 (hy.ne (by decide))
  have e1 : β + γ * (y 0 + y 1) = 0 := by
    have : (y 0 - y 1) * (β + γ * (y 0 + y 1)) = 0 := by linear_combination h 0 - h 1
    exact (mul_eq_zero.1 this).resolve_left h01
  have e2 : β + γ * (y 0 + y 2) = 0 := by
    have : (y 0 - y 2) * (β + γ * (y 0 + y 2)) = 0 := by linear_combination h 0 - h 2
    exact (mul_eq_zero.1 this).resolve_left h02
  have hγ : γ = 0 := by
    have : (y 1 - y 2) * γ = 0 := by linear_combination e1 - e2
    exact (mul_eq_zero.1 this).resolve_left h12
  have hβ : β = 0 := by simpa [hγ] using e1
  refine ⟨?_, hβ, hγ⟩
  simpa [hβ, hγ] using h 0

/-- The triple `(ℓ̃_z(1, x_k))_k` of the three vectors `(1, x_k)`. -/
noncomputable def discTriple (κ : ℝ) (x : Fin 3 → ℝ) (z : ℂ) : Fin 3 → ℝ :=
  fun k ↦ discLength κ z {(1, x k)}

lemma discTriple_apply (κ : ℝ) (x : Fin 3 → ℝ) (z : ℂ) (k : Fin 3) :
    discTriple κ x z k = ‖(1 : ℂ) * (1 - z) + I * ((κ * x k : ℝ) : ℂ) * (1 + z)‖ := by
  simp [discTriple]

theorem continuous_discTriple (κ : ℝ) (x : Fin 3 → ℝ) : Continuous (discTriple κ x) :=
  continuous_pi fun _ ↦ continuous_discLength κ _

/-- Coefficients of the squared triple: if `s ℓ̃_z(1, x_k)² = ℓ̃_{z'}(1, x_k)²` for three distinct
values `κ x_k`, the three coefficients of the two quadratics agree up to the factor `s`. -/
lemma coeff_eq_of_sq_eq {κ : ℝ} {x : Fin 3 → ℝ} (hy : Function.Injective fun k ↦ κ * x k)
    {z z' : ℂ} {s : ℝ} (h : ∀ k, s * discTriple κ x z k ^ 2 = discTriple κ x z' k ^ 2) :
    s * ((1 - z.re) ^ 2 + z.im ^ 2) = (1 - z'.re) ^ 2 + z'.im ^ 2 ∧
      s * z.im = z'.im ∧ s * ((1 + z.re) ^ 2 + z.im ^ 2) = (1 + z'.re) ^ 2 + z'.im ^ 2 := by
  have hq := eq_zero_of_quadratic (y := fun k ↦ κ * x k) hy
    (α := s * ((1 - z.re) ^ 2 + z.im ^ 2) - ((1 - z'.re) ^ 2 + z'.im ^ 2))
    (β := -4 * (s * z.im - z'.im))
    (γ := s * ((1 + z.re) ^ 2 + z.im ^ 2) - ((1 + z'.re) ^ 2 + z'.im ^ 2)) fun k ↦ by
      have hk := h k
      rw [discTriple_apply, discTriple_apply, normSq_disc_eq, normSq_disc_eq] at hk
      linear_combination hk
  obtain ⟨h1, h2, h3⟩ := hq
  exact ⟨by linarith, by linarith, by linarith⟩

/-- **Three values determine the point.** For `κ ≠ 0` and distinct `x_k`, the map
`z ↦ (ℓ̃_z(1, x_k))_k` is injective on `ℂ`. -/
theorem discTriple_injective {κ : ℝ} (hκ : κ ≠ 0) {x : Fin 3 → ℝ} (hx : Function.Injective x) :
    Function.Injective (discTriple κ x) := by
  intro z z' h
  have hy : Function.Injective fun k ↦ κ * x k := fun i j hij ↦
    hx (mul_left_cancel₀ hκ hij)
  obtain ⟨h1, h2, h3⟩ := coeff_eq_of_sq_eq (s := 1) hy (z := z) (z' := z') fun _ ↦ by
    rw [one_mul, h]
  apply Complex.ext
  · nlinarith
  · linarith

/-- **The closed-disc embedding.** For `κ ≠ 0` and distinct `x_k`, the map
`z ↦ (ℓ̃_z(1, x_k))_k` on the closed unit disc is a closed embedding. -/
theorem isClosedEmbedding_discTriple {κ : ℝ} (hκ : κ ≠ 0) {x : Fin 3 → ℝ}
    (hx : Function.Injective x) :
    Topology.IsClosedEmbedding fun z : closedBall (0 : ℂ) 1 ↦ discTriple κ x z := by
  have : CompactSpace (closedBall (0 : ℂ) 1) :=
    isCompact_iff_compactSpace.1 (isCompact_closedBall _ _)
  exact ((continuous_discTriple κ x).comp continuous_subtype_val).isClosedEmbedding
    ((discTriple_injective hκ hx).comp Subtype.val_injective)

/-- **Injective up to scale.** Two points of the closed unit disc whose triples are positively
proportional are equal. -/
theorem eq_of_discTriple_eq_smul {κ : ℝ} (hκ : κ ≠ 0) {x : Fin 3 → ℝ}
    (hx : Function.Injective x) {z z' : ℂ} (hz : ‖z‖ ≤ 1) (hz' : ‖z'‖ ≤ 1) {c : ℝ} (hc : 0 < c)
    (h : discTriple κ x z' = c • discTriple κ x z) : z = z' := by
  have hy : Function.Injective fun k ↦ κ * x k := fun i j hij ↦
    hx (mul_left_cancel₀ hκ hij)
  obtain ⟨h1, h2, h3⟩ := coeff_eq_of_sq_eq (s := c ^ 2) hy (z := z) (z' := z') fun k ↦ by
    rw [h, Pi.smul_apply, smul_eq_mul, mul_pow]
  set s := c ^ 2 with hs
  have hspos : 0 < s := by positivity
  -- `Re z' = s Re z`, `Im z' = s Im z` and `1 + |z'|² = s (1 + |z|²)`
  have hre : z'.re = s * z.re := by nlinarith
  have hnorm : 1 + (z'.re ^ 2 + z'.im ^ 2) = s * (1 + (z.re ^ 2 + z.im ^ 2)) := by nlinarith
  have hn : z.re ^ 2 + z.im ^ 2 ≤ 1 := by
    have := (sq_le_one_iff₀ (norm_nonneg z)).2 hz
    rwa [← normSq_eq_norm_sq, normSq_apply, ← sq, ← sq] at this
  have hn' : z'.re ^ 2 + z'.im ^ 2 ≤ 1 := by
    have := (sq_le_one_iff₀ (norm_nonneg z')).2 hz'
    rwa [← normSq_eq_norm_sq, normSq_apply, ← sq, ← sq] at this
  -- `(s - 1)(s |z|² - 1) = 0`, and both factors vanish only for `s = 1`
  have hfac : (s - 1) * (s * (z.re ^ 2 + z.im ^ 2) - 1) = 0 := by
    rw [hre, ← h2] at hnorm
    linear_combination hnorm
  have hs1 : s = 1 := by
    rcases mul_eq_zero.1 hfac with h | h
    · linarith
    · -- `s |z|² = 1` with `|z|² ≤ 1` gives `s ≥ 1`, and `|z'|² = s` gives `s ≤ 1`
      have hz'eq : z'.re ^ 2 + z'.im ^ 2 = s := by
        rw [hre, ← h2]
        linear_combination s * h
      have : 1 ≤ s := by nlinarith
      linarith
  apply Complex.ext
  · rw [hre, hs1, one_mul]
  · rw [← h2, hs1, one_mul]

end Complex
