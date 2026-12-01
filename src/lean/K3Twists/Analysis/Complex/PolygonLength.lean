/-
Copyright (c) 2026 Chris Dare. All rights reserved.
Released under the MIT license.
-/
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Normed.Order.Lattice
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Algebra.Order.Field

/-!
# Polygon lengths

The HN vectors `(ρ, θ)` of the cohomology sheaves of an object (rank and reduced degree of each
factor of the HN filtrations, by decreasing slope) are the edges of its HN polygons. For `κ > 0`
and `τ` in the upper half-plane, `(ρ, θ) ↦ ‖ρ + κθτ‖` is a Euclidean norm on the plane of rank and
degree, and the **polygon length**

  `ℓ_τ(V) = Σ_{(ρ, θ) ∈ V} ‖ρ + κθτ‖`        (`Complex.polygonLength`)

is the total length of the polygons in that norm. For real `τ` and at `τ = ∞` the norm degenerates
to the absolute value of a linear form; at infinity the length is `ℓ_∞(V) = Σ |θ|`
(`Complex.polygonLengthInfty`). These are the points of the large-volume disc of a K3 surface on
the objects with HN vectors `V`. The carrier is a multiset of vectors of `ℝ × ℝ`.

## Main statements

* `Complex.abs_sum_norm_sub_polygonLength_le`: the masses at large volume differ from `a ℓ_τ` by
  at most `Σ |ς_j|`: `|Σ_j ‖a(r_j + κ δ_j τ) - ς_j‖ - a ℓ_τ| ≤ Σ_j |ς_j|`.
* `Complex.polygonLength_shear`: under the shear `θ ↦ θ - ρe/κ`, the length at `τ` is
  `‖1 - eτ‖` times the length of the original vectors at `τ/(1 - eτ)`.
* `Complex.shearMoebius_iterate` and `Complex.tendsto_shearMoebius_iterate`: the iterates of
  `τ ↦ τ/(1 - eτ)` are `τ/(1 - neτ)`, which tend to `0` for `e ≠ 0`.
* `Complex.polygonLength_add_smul`: merging two positively proportional vectors does not change the
  length.
* `Complex.polygonLength_ofReal`: for real `x ≠ 0`, `ℓ_x(V) = |κx| ℓ_∞` of the vectors sheared by
  `θ ↦ θ + ρ/(κx)`.
* `Complex.continuous_polygonLength_div` and `Complex.tendsto_polygonLength_div_cocompact`:
  `τ ↦ ℓ_τ(V)/(1 + ‖τ‖)` is continuous and tends to `|κ| ℓ_∞(V)` at infinity.
-/

open Filter Topology

namespace Complex

/-- The **polygon length** `ℓ_τ(V) = Σ_{(ρ, θ) ∈ V} ‖ρ + κθτ‖`. -/
noncomputable def polygonLength (κ : ℝ) (τ : ℂ) (V : Multiset (ℝ × ℝ)) : ℝ :=
  (V.map fun v ↦ ‖(v.1 : ℂ) + κ * v.2 * τ‖).sum

/-- The **polygon length at infinity** `ℓ_∞(V) = Σ_{(ρ, θ) ∈ V} |θ|`. -/
noncomputable def polygonLengthInfty (V : Multiset (ℝ × ℝ)) : ℝ :=
  (V.map fun v ↦ |v.2|).sum

variable {κ : ℝ}

@[simp]
lemma polygonLength_zero (κ : ℝ) (τ : ℂ) : polygonLength κ τ 0 = 0 := by
  simp [polygonLength]

@[simp]
lemma polygonLength_cons (κ : ℝ) (τ : ℂ) (v : ℝ × ℝ) (V : Multiset (ℝ × ℝ)) :
    polygonLength κ τ (v ::ₘ V) = ‖(v.1 : ℂ) + κ * v.2 * τ‖ + polygonLength κ τ V := by
  simp [polygonLength]

lemma polygonLength_add (κ : ℝ) (τ : ℂ) (V W : Multiset (ℝ × ℝ)) :
    polygonLength κ τ (V + W) = polygonLength κ τ V + polygonLength κ τ W := by
  simp [polygonLength]

lemma polygonLength_nonneg (κ : ℝ) (τ : ℂ) (V : Multiset (ℝ × ℝ)) : 0 ≤ polygonLength κ τ V :=
  Multiset.sum_nonneg fun _ hx ↦ by
    obtain ⟨v, -, rfl⟩ := Multiset.mem_map.1 hx
    exact norm_nonneg _

lemma polygonLengthInfty_nonneg (V : Multiset (ℝ × ℝ)) : 0 ≤ polygonLengthInfty V :=
  Multiset.sum_nonneg fun _ hx ↦ by
    obtain ⟨v, -, rfl⟩ := Multiset.mem_map.1 hx
    exact abs_nonneg _

/-- At `τ = 0` the length is the total absolute rank `Σ |ρ|`. -/
lemma polygonLength_at_zero (κ : ℝ) (V : Multiset (ℝ × ℝ)) :
    polygonLength κ 0 V = (V.map fun v ↦ |v.1|).sum := by
  simp [polygonLength, Complex.norm_real, Real.norm_eq_abs]

/-- `|Σ_V f - Σ_V g| ≤ Σ_V |f - g|` on a multiset. -/
lemma _root_.Multiset.abs_sum_map_sub_sum_map_le {α : Type*} (V : Multiset α) (f g : α → ℝ) :
    |(V.map f).sum - (V.map g).sum| ≤ (V.map fun v ↦ |f v - g v|).sum := by
  induction V using Multiset.induction_on with
  | empty => simp
  | cons v V ih =>
    simp only [Multiset.map_cons, Multiset.sum_cons]
    calc |f v + (V.map f).sum - (g v + (V.map g).sum)|
        = |(f v - g v) + ((V.map f).sum - (V.map g).sum)| := by ring_nf
      _ ≤ |f v - g v| + |(V.map f).sum - (V.map g).sum| := abs_add_le _ _
      _ ≤ _ := add_le_add le_rfl ih

/-- **Masses at large volume and polygon lengths.** For triples `(r_j, δ_j, ς_j)` and `a > 0`,
`|Σ_j ‖a(r_j + κ δ_j τ) - ς_j‖ - a ℓ_τ| ≤ Σ_j |ς_j|`, where `ℓ_τ` is the length of the vectors
`(r_j, δ_j)`. -/
theorem abs_sum_norm_sub_polygonLength_le (κ : ℝ) (τ : ℂ) {a : ℝ} (ha : 0 ≤ a)
    (W : Multiset (ℝ × ℝ × ℝ)) :
    |(W.map fun w ↦ ‖(a : ℂ) * ((w.1 : ℂ) + κ * w.2.1 * τ) - w.2.2‖).sum -
        a * polygonLength κ τ (W.map fun w ↦ (w.1, w.2.1))| ≤ (W.map fun w ↦ |w.2.2|).sum := by
  have h : a * polygonLength κ τ (W.map fun w ↦ (w.1, w.2.1)) =
      (W.map fun w ↦ ‖(a : ℂ) * ((w.1 : ℂ) + κ * w.2.1 * τ)‖).sum := by
    rw [polygonLength, Multiset.map_map, ← Multiset.sum_map_mul_left]
    congr 1
    refine Multiset.map_congr rfl fun w _ ↦ ?_
    simp [Complex.norm_real, Real.norm_of_nonneg ha]
  rw [h]
  refine (Multiset.abs_sum_map_sub_sum_map_le W _ _).trans (Multiset.sum_map_le_sum_map _ _ ?_)
  intro w _
  refine (abs_norm_sub_norm_le _ _).trans (le_of_eq ?_)
  rw [sub_sub_cancel_left, norm_neg, Complex.norm_real, Real.norm_eq_abs]

/-- The same bound divided by `a > 0`: `|Σ_j ‖a(r_j + κ δ_j τ) - ς_j‖/a - ℓ_τ| ≤ Σ_j |ς_j|/a`. -/
theorem abs_sum_norm_div_sub_polygonLength_le (κ : ℝ) (τ : ℂ) {a : ℝ} (ha : 0 < a)
    (W : Multiset (ℝ × ℝ × ℝ)) :
    |(W.map fun w ↦ ‖(a : ℂ) * ((w.1 : ℂ) + κ * w.2.1 * τ) - w.2.2‖).sum / a -
        polygonLength κ τ (W.map fun w ↦ (w.1, w.2.1))| ≤ (W.map fun w ↦ |w.2.2|).sum / a := by
  have h := abs_sum_norm_sub_polygonLength_le κ τ ha.le W
  rw [div_sub' ha.ne', abs_div, abs_of_pos ha]
  exact div_le_div_of_nonneg_right h ha.le

/-! ### Shears and the Möbius action -/

/-- The shear `(ρ, θ) ↦ (ρ, θ - ρe/κ)` of the HN vectors, under the change `β ↦ β'` with
`e = κ (β' - β)·ω`, or under tensoring with a line bundle. -/
noncomputable def shearVector (κ e : ℝ) (v : ℝ × ℝ) : ℝ × ℝ := (v.1, v.2 - v.1 * e / κ)

/-- The Möbius transformation `τ ↦ τ/(1 - eτ)`. -/
noncomputable def shearMoebius (e : ℝ) (τ : ℂ) : ℂ := τ / (1 - e * τ)

/-- **The shear acts by a Möbius transformation.** For `κ ≠ 0` and `1 - eτ ≠ 0`,
`ℓ_τ(shear V) = ‖1 - eτ‖ ℓ_{τ/(1 - eτ)}(V)`. -/
theorem polygonLength_shear (hκ : κ ≠ 0) (e : ℝ) {τ : ℂ} (hτ : 1 - e * τ ≠ 0)
    (V : Multiset (ℝ × ℝ)) :
    polygonLength κ τ (V.map (shearVector κ e)) =
      ‖1 - e * τ‖ * polygonLength κ (shearMoebius e τ) V := by
  rw [polygonLength, polygonLength, Multiset.map_map, ← Multiset.sum_map_mul_left]
  congr 1
  refine Multiset.map_congr rfl fun v _ ↦ ?_
  simp only [Function.comp_apply, shearVector, shearMoebius]
  rw [← norm_mul]
  congr 1
  have hκ' : (κ : ℂ) ≠ 0 := by exact_mod_cast hκ
  push_cast
  field_simp
  ring

/-- For `τ` in the upper half-plane and real `e`, `1 - eτ ≠ 0`. -/
lemma one_sub_mul_ne_zero_of_im_pos (e : ℝ) {τ : ℂ} (hτ : 0 < τ.im) : 1 - e * τ ≠ 0 := by
  intro h
  have him := congrArg Complex.im h
  simp only [Complex.sub_im, Complex.one_im, Complex.im_ofReal_mul, Complex.zero_im, zero_sub,
    neg_eq_zero, mul_eq_zero] at him
  rcases him with he | hτ0
  · simp [he] at h
  · exact hτ.ne' hτ0

/-- Composition of the Möbius shears: `τ/(1 - e'τ)` sheared by `e` is `τ/(1 - (e + e')τ)`. -/
lemma shearMoebius_shearMoebius (e e' : ℝ) {τ : ℂ} (hτ : 1 - e' * τ ≠ 0) :
    shearMoebius e (shearMoebius e' τ) = shearMoebius (e + e') τ := by
  simp only [shearMoebius]
  have key : 1 - e * (τ / (1 - e' * τ)) = (1 - ((e + e' : ℝ) : ℂ) * τ) / (1 - e' * τ) := by
    rw [eq_div_iff hτ, sub_mul, one_mul, mul_assoc, div_mul_cancel₀ _ hτ]
    push_cast
    ring
  rw [key, div_div_div_cancel_right₀ hτ]

/-- **The iterates of a Möbius shear.** On the upper half-plane,
`(τ ↦ τ/(1 - eτ))^[n] τ = τ/(1 - neτ)`. -/
theorem shearMoebius_iterate (e : ℝ) {τ : ℂ} (hτ : 0 < τ.im) (n : ℕ) :
    (shearMoebius e)^[n] τ = shearMoebius (n * e) τ := by
  induction n with
  | zero => simp [shearMoebius]
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih]
    rw [shearMoebius_shearMoebius _ _ (one_sub_mul_ne_zero_of_im_pos _ hτ)]
    congr 1
    push_cast
    ring

/-- **The iterates tend to `0`.** For `e ≠ 0`, `τ/(1 - neτ) → 0` as `n → ∞`. -/
theorem tendsto_shearMoebius_iterate {e : ℝ} (he : e ≠ 0) (τ : ℂ) :
    Tendsto (fun n : ℕ ↦ shearMoebius (n * e) τ) atTop (𝓝 0) := by
  by_cases hτ : τ = 0
  · simp [shearMoebius, hτ]
  have hden : Tendsto (fun n : ℕ ↦ ‖1 - ((n : ℝ) * e : ℝ) * τ‖) atTop atTop := by
    have hlin : Tendsto (fun n : ℕ ↦ (n : ℝ) * ‖(e : ℂ) * τ‖ - 1) atTop atTop := by
      have hpos : 0 < ‖(e : ℂ) * τ‖ := by
        rw [norm_mul]
        exact mul_pos (by simpa using he) (norm_pos_iff.2 hτ)
      exact tendsto_atTop_add_const_right _ _
        (tendsto_natCast_atTop_atTop.atTop_mul_const hpos)
    refine tendsto_atTop_mono (fun n ↦ ?_) hlin
    have h1 := norm_sub_norm_le (((n : ℝ) * e : ℝ) * τ : ℂ) 1
    rw [norm_sub_rev] at h1
    have h2 : ‖(((n : ℝ) * e : ℝ) * τ : ℂ)‖ = (n : ℝ) * ‖(e : ℂ) * τ‖ := by
      rw [Complex.ofReal_mul, mul_assoc, norm_mul, Complex.norm_real, Real.norm_natCast]
    rw [h2, norm_one] at h1
    linarith
  have hinv := hden.inv_tendsto_atTop
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have : Tendsto (fun n : ℕ ↦ ‖τ‖ * ‖1 - ((n : ℝ) * e : ℝ) * τ‖⁻¹) atTop (𝓝 (‖τ‖ * 0)) :=
    tendsto_const_nhds.mul hinv
  rw [mul_zero] at this
  refine this.congr fun n ↦ ?_
  simp [shearMoebius, div_eq_mul_inv]

/-! ### Merging and the rim -/

/-- **Merging positively proportional vectors.** For `c, c' ≥ 0`,
`ℓ_τ(cv, c'v, V) = ℓ_τ((c + c')v, V)`. -/
theorem polygonLength_add_smul (κ : ℝ) (τ : ℂ) {c c' : ℝ} (hc : 0 ≤ c) (hc' : 0 ≤ c')
    (v : ℝ × ℝ) (V : Multiset (ℝ × ℝ)) :
    polygonLength κ τ (c • v ::ₘ c' • v ::ₘ V) = polygonLength κ τ ((c + c') • v ::ₘ V) := by
  simp only [polygonLength_cons, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, ← add_assoc]
  congr 1
  have h : ∀ x : ℝ, ((x * v.1 : ℝ) : ℂ) + κ * (x * v.2 : ℝ) * τ =
      (x : ℂ) * ((v.1 : ℂ) + κ * v.2 * τ) := fun x ↦ by push_cast; ring
  rw [h, h, h, norm_mul, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
    Complex.norm_real, Real.norm_of_nonneg hc, Real.norm_of_nonneg hc',
    Real.norm_of_nonneg (add_nonneg hc hc'), add_mul]

/-- **The rim of the disc.** For real `x` with `κx ≠ 0`, `ℓ_x(V) = |κx| ℓ_∞(V')`, where `V'` is
`V` sheared by `θ ↦ θ + ρ/(κx)` (for `κ = 2/ω²`, the shear by `ω²/(2x)`). -/
theorem polygonLength_ofReal {x : ℝ} (hx : κ * x ≠ 0) (V : Multiset (ℝ × ℝ)) :
    polygonLength κ x V =
      |κ * x| * polygonLengthInfty (V.map fun v ↦ (v.1, v.2 + v.1 / (κ * x))) := by
  rw [polygonLength, polygonLengthInfty, Multiset.map_map, ← Multiset.sum_map_mul_left]
  congr 1
  refine Multiset.map_congr rfl fun v _ ↦ ?_
  simp only [Function.comp_apply]
  have h : (v.1 : ℂ) + κ * v.2 * x = ((κ * x * (v.2 + v.1 / (κ * x)) : ℝ) : ℂ) := by
    rw [mul_add, mul_div_cancel₀ _ hx]
    push_cast
    ring
  rw [h, Complex.norm_real, Real.norm_eq_abs, abs_mul]

/-! ### Continuity on the closed disc -/

/-- `|‖ρ + κθτ‖ - |κθ| ‖τ‖| ≤ |ρ|`. -/
lemma abs_norm_sub_le (κ : ℝ) (τ : ℂ) (v : ℝ × ℝ) :
    |‖(v.1 : ℂ) + κ * v.2 * τ‖ - |κ * v.2| * ‖τ‖| ≤ |v.1| := by
  have h : |κ * v.2| * ‖τ‖ = ‖((κ * v.2 : ℝ) : ℂ) * τ‖ := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  rw [h]
  refine (abs_norm_sub_norm_le _ _).trans (le_of_eq ?_)
  push_cast
  rw [add_sub_cancel_right, Complex.norm_real, Real.norm_eq_abs]

lemma continuous_polygonLength (κ : ℝ) (V : Multiset (ℝ × ℝ)) :
    Continuous fun τ : ℂ ↦ polygonLength κ τ V := by
  induction V using Multiset.induction_on with
  | empty => simpa using continuous_const
  | cons v V ih =>
    simp only [polygonLength_cons]
    exact (continuous_const.add (continuous_const.mul continuous_id)).norm.add ih

/-- `τ ↦ ℓ_τ(V)/(1 + ‖τ‖)` is continuous on `ℂ`. -/
theorem continuous_polygonLength_div (κ : ℝ) (V : Multiset (ℝ × ℝ)) :
    Continuous fun τ : ℂ ↦ polygonLength κ τ V / (1 + ‖τ‖) :=
  (continuous_polygonLength κ V).div (continuous_const.add continuous_norm) fun τ ↦
    (add_pos_of_pos_of_nonneg one_pos (norm_nonneg τ)).ne'

/-- **The length at infinity.** `ℓ_τ(V)/(1 + ‖τ‖) → |κ| ℓ_∞(V)` as `τ → ∞`. -/
theorem tendsto_polygonLength_div_cocompact (κ : ℝ) (V : Multiset (ℝ × ℝ)) :
    Tendsto (fun τ : ℂ ↦ polygonLength κ τ V / (1 + ‖τ‖)) (cocompact ℂ)
      (𝓝 (|κ| * polygonLengthInfty V)) := by
  have hN : Tendsto (fun τ : ℂ ↦ 1 + ‖τ‖) (cocompact ℂ) atTop :=
    tendsto_atTop_add_const_left _ _ tendsto_norm_cocompact_atTop
  have hfrac : Tendsto (fun τ : ℂ ↦ ‖τ‖ / (1 + ‖τ‖)) (cocompact ℂ) (𝓝 1) := by
    have h1 : Tendsto (fun τ : ℂ ↦ 1 - (1 + ‖τ‖)⁻¹) (cocompact ℂ) (𝓝 (1 - 0)) :=
      tendsto_const_nhds.sub hN.inv_tendsto_atTop
    rw [sub_zero] at h1
    refine h1.congr fun τ ↦ ?_
    have : (1 + ‖τ‖) ≠ 0 := (add_pos_of_pos_of_nonneg one_pos (norm_nonneg τ)).ne'
    field_simp
    ring
  -- the error `(ℓ_τ - |κ| ℓ_∞ ‖τ‖)/(1 + ‖τ‖)` tends to `0`
  let L := |κ| * polygonLengthInfty V
  let B := (V.map fun v ↦ |v.1|).sum
  have hB : Tendsto (fun τ : ℂ ↦ B / (1 + ‖τ‖)) (cocompact ℂ) (𝓝 0) := by
    have h := (tendsto_const_nhds (x := B)).mul hN.inv_tendsto_atTop
    rw [mul_zero] at h
    exact h.congr fun τ ↦ (div_eq_mul_inv _ _).symm
  have hmain : Tendsto (fun τ : ℂ ↦ L * (‖τ‖ / (1 + ‖τ‖))) (cocompact ℂ) (𝓝 L) := by
    simpa using tendsto_const_nhds.mul hfrac
  have hlin : ∀ τ : ℂ, |polygonLength κ τ V - L * ‖τ‖| ≤ B := by
    intro τ
    have hL : L * ‖τ‖ = (V.map fun v ↦ |κ * v.2| * ‖τ‖).sum := by
      simp only [L, polygonLengthInfty, abs_mul]
      rw [Multiset.sum_map_mul_right, Multiset.sum_map_mul_left]
    rw [hL, polygonLength]
    exact (Multiset.abs_sum_map_sub_sum_map_le V _ _).trans
      (Multiset.sum_map_le_sum_map _ _ fun v _ ↦ abs_norm_sub_le κ τ v)
  have herr : Tendsto (fun τ : ℂ ↦ polygonLength κ τ V / (1 + ‖τ‖) - L * (‖τ‖ / (1 + ‖τ‖)))
      (cocompact ℂ) (𝓝 0) := by
    refine squeeze_zero_norm (fun τ ↦ ?_) hB
    have hpos : 0 < 1 + ‖τ‖ := add_pos_of_pos_of_nonneg one_pos (norm_nonneg τ)
    rw [Real.norm_eq_abs, ← mul_div_assoc, ← sub_div, abs_div, abs_of_pos hpos]
    exact div_le_div_of_nonneg_right (hlin τ) hpos.le
  simpa using herr.add hmain

end Complex
