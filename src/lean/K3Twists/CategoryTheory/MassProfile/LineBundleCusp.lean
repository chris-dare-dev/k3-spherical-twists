/-
Copyright (c) 2026 Chris Dare. All rights reserved.
Released under the MIT license.
-/
import K3Twists.CategoryTheory.MassProfile.Basic
import Mathlib.Topology.Instances.Int

/-!
# The cusp point along powers of an ample line bundle

Let `X` be a K3 surface, `σ` a stability condition with mass `m = m_σ`, and `L` an ample, globally
generated line bundle. Tensoring by `L` moves `σ` along a horocycle: the profile of
`(⊗L)^{-n} σ` is `E ↦ m(E ⊗ Lⁿ)`. With the rank functional `R(E) = Σ_j rk 𝓗^j(E)`:

  `|m(E ⊗ Lⁿ) - R(E) m(Lⁿ)| ≤ c_E(1 + |n|)`   and   `m(Lⁿ) ≥ c n² - c'(1 + |n|)`, `c > 0`

(`LineBundleCuspHypotheses.exists_abs_mass_tensor_sub_le`), so
`m(E ⊗ Lⁿ)/m(Lⁿ) → R(E)` as `n → ±∞` (`LineBundleCuspHypotheses.tendsto_mass_tensor_div`), and the
profiles of `(⊗L)^{∓n} σ` normalized by their value on `𝒪` converge to the cusp point `[R]`
(`LineBundleCuspHypotheses.tendsto_normalize`). This holds from every starting point `σ`, by
triangle inequalities alone; it is the "every starting point" complement of the large-volume limit
of `MassProfile/LargeVolume.lean` (`LargeVolumeHypotheses.tendsto_normalize`).

The proof: an object `E` receives a map from `R(E)` shifted copies of `L^{-m₀}` whose cone `Q` has
torsion cohomology; subadditivity of the mass in the triangle, tensored with `Lⁿ`, gives
`|m(E ⊗ Lⁿ) - R(E) m(L^{n - m₀})| ≤ m(Q ⊗ Lⁿ)`; for torsion `T` a section of `L` gives
`|m(T ⊗ Lⁿ) - m(T)| ≤ |n| C_T`; and the sequences `0 → L^{j-1} → L^j → 𝒪_D ⊗ L^j → 0` give
`|m(L^j) - m(L^{j-1})| ≤ m(𝒪_D ⊗ L^j)`, which telescopes to
`|m(L^{n-m₀}) - m(Lⁿ)| ≤ c(1 + |n|)` (`LineBundleCuspHypotheses.abs_mass_pow_sub_le`).

## The fields

Mathlib has neither `D^b(X)` nor the tensor product by a line bundle on it, so the inputs are
fields, each a statement about `D^b(X)`:

* `abs_mass_tensor_sub_rank_le` (the map from copies of `L^{-m₀}` with torsion-type cone, together
  with subadditivity of the mass in triangles) and `abs_mass_tensor_torsion_sub_le` (the bound on a
  torsion object, from a section of `L` and the finite length of the restriction to its divisor,
  with the bound `sup_x m(𝒪_x) < ∞` from a Koszul complex): no published proof and no human review.
  They are statements of sheaf theory (global generation, restriction to a divisor) with no single
  published source for the mass form.
* `abs_mass_pow_succ_sub_le`: subadditivity of the mass in the triangles
  `L^{j-1} → L^j → 𝒪_D ⊗ L^j` for a divisor `D` of a section of `L`.
* `mass_pow_ge`: `m(Lⁿ) ≥ |Z_σ(v(Lⁿ))| = |Z_σ(1, nL, n²L²/2 + 1)|`, quadratic in `n` with leading
  coefficient `L²|Z_σ(pt)|/2 > 0` for a stability condition in the distinguished component, since
  `Z_σ(pt) ≠ 0` there (Bridgeland, arXiv:math/0307164).

`K3TwistsTest/LineBundleCuspModel.lean` is a consistency model.

## Main definitions

* `LineBundleCuspHypotheses Obj`: the mass, the tensor action, `𝒪`, the rank functional, a class of
  torsion objects, and the four fields.
* `LineBundleCuspHypotheses.pow n = 𝒪 ⊗ Lⁿ = Lⁿ`.
-/

open Filter Topology
open scoped NNReal

/-- **Line bundles and the cusp point.** A mass profile `m`, the tensor action `E ↦ E ⊗ Lⁿ` of an
ample, globally generated line bundle `L`, the structure sheaf `𝒪`, the rank functional `R` with
`R(𝒪) = 1`, a class of torsion objects, and the bounds that subadditivity of the mass gives from
the sheaf theory of `L`. -/
structure LineBundleCuspHypotheses (Obj : Type*) where
  /-- The mass profile `m_σ` of a stability condition. -/
  mass : Profile Obj
  /-- The tensor action `E ↦ E ⊗ Lⁿ`. -/
  tensor : ℤ → Obj → Obj
  /-- The structure sheaf `𝒪`. -/
  unit : Obj
  /-- The rank functional `R(E) = Σ_j rk 𝓗^j(E)`. -/
  rank : Profile Obj
  rank_unit : rank unit = 1
  /-- The objects whose cohomology sheaves are torsion sheaves. -/
  IsTorsion : Obj → Prop
  /-- **Torsion objects.** For a torsion object `T` there is `C_T` with
  `|m(T ⊗ Lⁿ) - m(T)| ≤ |n| C_T`. No published proof and no human review. -/
  abs_mass_tensor_torsion_sub_le : ∀ T, IsTorsion T → ∃ C : ℝ, ∀ n : ℤ,
    |(mass (tensor n T) : ℝ) - mass T| ≤ |(n : ℝ)| * C
  /-- **The map from copies of `L^{-m₀}`.** For every `E` there are `m₀` and a torsion object `Q`
  (the cone of a map from `R(E)` shifted copies of `L^{-m₀}` to `E`) with
  `|m(E ⊗ Lⁿ) - R(E) m(L^{n - m₀})| ≤ m(Q ⊗ Lⁿ)` for every `n`. No published proof and no human
  review. -/
  abs_mass_tensor_sub_rank_le : ∀ E, ∃ m₀ : ℤ, ∃ Q, IsTorsion Q ∧ ∀ n : ℤ,
    |(mass (tensor n E) : ℝ) - rank E * mass (tensor (n - m₀) unit)| ≤ mass (tensor n Q)
  /-- **Consecutive powers.** There is a torsion object `T` (`𝒪_D` for a divisor `D` of a section
  of `L`) with `|m(L^j) - m(L^{j-1})| ≤ m(T ⊗ L^j)`: subadditivity of the mass in triangles. -/
  abs_mass_pow_succ_sub_le : ∃ T, IsTorsion T ∧ ∀ j : ℤ,
    |(mass (tensor j unit) : ℝ) - mass (tensor (j - 1) unit)| ≤ mass (tensor j T)
  /-- **The powers grow quadratically**: `m(Lⁿ) ≥ cn² - c'(1 + |n|)` with `c > 0`, from
  `m(Lⁿ) ≥ |Z(v(Lⁿ))|`. -/
  mass_pow_ge : ∃ c > (0 : ℝ), ∃ c' : ℝ, ∀ n : ℤ,
    c * (n : ℝ) ^ 2 - c' * (1 + |(n : ℝ)|) ≤ mass (tensor n unit)

namespace LineBundleCuspHypotheses

variable {Obj : Type*} (H : LineBundleCuspHypotheses Obj)

/-- `Lⁿ = 𝒪 ⊗ Lⁿ`. -/
def pow (n : ℤ) : Obj := H.tensor n H.unit

/-- **A torsion object grows at most linearly**: `m(T ⊗ Lⁿ) ≤ c(1 + |n|)`. -/
theorem exists_mass_tensor_torsion_le {T : Obj} (hT : H.IsTorsion T) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ n : ℤ, (H.mass (H.tensor n T) : ℝ) ≤ c * (1 + |(n : ℝ)|) := by
  obtain ⟨C, hC⟩ := H.abs_mass_tensor_torsion_sub_le T hT
  refine ⟨H.mass T + |C|, by positivity, fun n ↦ ?_⟩
  have h1 := (abs_le.1 (hC n)).2
  have h2 : |(n : ℝ)| * C ≤ |(n : ℝ)| * |C| := mul_le_mul_of_nonneg_left (le_abs_self C)
    (abs_nonneg _)
  have h3 : (0 : ℝ) ≤ H.mass T := (H.mass T).2
  nlinarith [abs_nonneg (n : ℝ), abs_nonneg C]

/-- A telescoping bound: if `|f(j) - f(j - 1)| ≤ C(1 + |j|)` for every `j`, then
`|f(n + k) - f(n)| ≤ kC(1 + |n| + k)` and `|f(n - k) - f(n)| ≤ kC(1 + |n| + k)` for `k ∈ ℕ`. -/
theorem abs_sub_le_of_abs_succ_sub_le {f : ℤ → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ j : ℤ, |f j - f (j - 1)| ≤ C * (1 + |(j : ℝ)|)) (n : ℤ) (k : ℕ) :
    |f (n + k) - f n| ≤ k * C * (1 + |(n : ℝ)| + k) ∧
      |f (n - k) - f n| ≤ k * C * (1 + |(n : ℝ)| + k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    obtain ⟨ih1, ih2⟩ := ih
    have hn := abs_nonneg (n : ℝ)
    have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    push_cast
    constructor
    · have step := h (n + (k + 1))
      have e : n + (k + 1) - 1 = n + k := by ring
      rw [e] at step
      have habs : |((n + (k + 1) : ℤ) : ℝ)| ≤ |(n : ℝ)| + (k + 1) := by
        push_cast
        refine (abs_add_le _ _).trans ?_
        rw [abs_of_nonneg (by positivity : (0 : ℝ) ≤ k + 1)]
      calc |f (n + (k + 1)) - f n| ≤ |f (n + (k + 1)) - f (n + k)| + |f (n + k) - f n| :=
            abs_sub_le _ _ _
        _ ≤ C * (1 + (|(n : ℝ)| + (k + 1))) + k * C * (1 + |(n : ℝ)| + k) :=
            add_le_add (step.trans (mul_le_mul_of_nonneg_left (by linarith) hC)) ih1
        _ ≤ (k + 1) * C * (1 + |(n : ℝ)| + (k + 1)) := by nlinarith
    · have step := h (n - k)
      have e : n - k - 1 = n - (k + 1) := by ring
      rw [e] at step
      have habs : |((n - k : ℤ) : ℝ)| ≤ |(n : ℝ)| + (k + 1) := by
        push_cast
        refine (abs_sub _ _).trans ?_
        rw [abs_of_nonneg hk]
        linarith
      calc |f (n - (k + 1)) - f n| ≤ |f (n - k) - f (n - (k + 1))| + |f (n - k) - f n| := by
            rw [abs_sub_comm (f (n - k)) (f (n - (k + 1)))]
            exact abs_sub_le _ _ _
        _ ≤ C * (1 + (|(n : ℝ)| + (k + 1))) + k * C * (1 + |(n : ℝ)| + k) :=
            add_le_add (step.trans (mul_le_mul_of_nonneg_left (by linarith) hC)) ih2
        _ ≤ (k + 1) * C * (1 + |(n : ℝ)| + (k + 1)) := by nlinarith

/-- **Powers of `L` at a fixed distance.** For every `m₀` there is `c` with
`|m(L^{n - m₀}) - m(Lⁿ)| ≤ c(1 + |n|)`. -/
theorem abs_mass_pow_sub_le (m₀ : ℤ) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ n : ℤ,
      |(H.mass (H.pow (n - m₀)) : ℝ) - H.mass (H.pow n)| ≤ c * (1 + |(n : ℝ)|) := by
  obtain ⟨T, hT, hstep⟩ := H.abs_mass_pow_succ_sub_le
  obtain ⟨C, hC0, hC⟩ := H.exists_mass_tensor_torsion_le hT
  have hf : ∀ j : ℤ, |(H.mass (H.pow j) : ℝ) - H.mass (H.pow (j - 1))| ≤ C * (1 + |(j : ℝ)|) :=
    fun j ↦ (hstep j).trans (hC j)
  have tele := abs_sub_le_of_abs_succ_sub_le (f := fun j ↦ (H.mass (H.pow j) : ℝ)) hC0 hf
  set k := m₀.natAbs
  have hk : (k : ℝ) = |(m₀ : ℝ)| := by rw [Nat.cast_natAbs, Int.cast_abs]
  refine ⟨k * C * (1 + k), by positivity, fun n ↦ ?_⟩
  have hbound : |(H.mass (H.pow (n - m₀)) : ℝ) - H.mass (H.pow n)| ≤
      k * C * (1 + |(n : ℝ)| + k) := by
    rcases Int.natAbs_eq m₀ with h | h
    · have := (tele n k).2
      rwa [← h] at this
    · have := (tele n k).1
      rwa [show n + (k : ℤ) = n - m₀ by rw [h]; ring] at this
  refine hbound.trans ?_
  have hn := abs_nonneg (n : ℝ)
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have : 0 ≤ k * C := by positivity
  nlinarith [mul_nonneg this (mul_nonneg hk0 hn)]

/-- **The mass along the powers.** For every `E` there is `c_E` with
`|m(E ⊗ Lⁿ) - R(E) m(Lⁿ)| ≤ c_E(1 + |n|)` for every `n`. -/
theorem exists_abs_mass_tensor_sub_le (E : Obj) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ n : ℤ,
      |(H.mass (H.tensor n E) : ℝ) - H.rank E * H.mass (H.pow n)| ≤ c * (1 + |(n : ℝ)|) := by
  obtain ⟨m₀, Q, hQ, hE⟩ := H.abs_mass_tensor_sub_rank_le E
  obtain ⟨c₁, hc₁, hQc⟩ := H.exists_mass_tensor_torsion_le hQ
  obtain ⟨c₂, hc₂, hpow⟩ := H.abs_mass_pow_sub_le m₀
  have hR : (0 : ℝ) ≤ H.rank E := (H.rank E).2
  refine ⟨c₁ + H.rank E * c₂, by positivity, fun n ↦ ?_⟩
  have h1 := (hE n).trans (hQc n)
  have h2 := hpow n
  have e : (H.mass (H.tensor n E) : ℝ) - H.rank E * H.mass (H.pow n) =
      ((H.mass (H.tensor n E) : ℝ) - H.rank E * H.mass (H.tensor (n - m₀) H.unit)) +
        H.rank E * ((H.mass (H.pow (n - m₀)) : ℝ) - H.mass (H.pow n)) := by
    simp only [pow]; ring
  rw [e]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_of_nonneg hR]
  nlinarith [mul_le_mul_of_nonneg_left h2 hR]

/-- `1 + |n| → ∞` along the cofinite filter of `ℤ`, that is as `n → ±∞`. -/
lemma tendsto_one_add_abs : Tendsto (fun n : ℤ ↦ 1 + |(n : ℝ)|) cofinite atTop := by
  rw [Int.cofinite_eq, tendsto_sup]
  constructor
  · refine tendsto_atTop_add_const_left _ _ ?_
    exact tendsto_abs_atBot_atTop.comp (tendsto_intCast_atBot_iff.2 tendsto_id)
  · refine tendsto_atTop_add_const_left _ _ ?_
    exact tendsto_abs_atTop_atTop.comp tendsto_intCast_atTop_atTop

/-- For `u = 1 + |x| ≥ max(2, 8|c'|/c)`: `cx² - c'u ≥ cu²/8`. -/
lemma mul_sq_div_le {c c' x : ℝ} (hc : 0 < c) (hx : max 2 (8 * |c'| / c) ≤ 1 + |x|) :
    c * (1 + |x|) ^ 2 / 8 ≤ c * x ^ 2 - c' * (1 + |x|) := by
  set u := 1 + |x| with hu_def
  have hu2 : 2 ≤ u := le_of_max_le_left hx
  have hu3 : 8 * |c'| / c ≤ u := le_of_max_le_right hx
  have hn2 : x ^ 2 = (u - 1) ^ 2 := by rw [hu_def, add_sub_cancel_left, sq_abs]
  rw [hn2]
  have h2 : u ^ 2 / 4 ≤ (u - 1) ^ 2 := by nlinarith
  have h3 : |c'| * 8 ≤ c * u := by rw [div_le_iff₀ hc] at hu3; linarith
  have h4 : c' * u ≤ |c'| * u := mul_le_mul_of_nonneg_right (le_abs_self c') (by linarith)
  nlinarith

/-- **Linear against quadratic.** If `f(n) ≥ cn² - c'(1 + |n|)` with `c > 0` and
`|g(n)| ≤ K(1 + |n|)`, then `g(n)/f(n) → 0` as `n → ±∞`. -/
theorem tendsto_div_of_le {f g : ℤ → ℝ} {c c' K : ℝ} (hc : 0 < c)
    (hf : ∀ n : ℤ, c * (n : ℝ) ^ 2 - c' * (1 + |(n : ℝ)|) ≤ f n)
    (hg : ∀ n : ℤ, |g n| ≤ K * (1 + |(n : ℝ)|)) :
    Tendsto (fun n ↦ g n / f n) cofinite (𝓝 0) := by
  have hu := tendsto_one_add_abs
  have hlim : Tendsto (fun n : ℤ ↦ 8 * |K| / c * (1 + |(n : ℝ)|)⁻¹) cofinite (𝓝 0) := by
    simpa using hu.inv_tendsto_atTop.const_mul (8 * |K| / c)
  refine squeeze_zero_norm' ?_ hlim
  filter_upwards [hu.eventually_ge_atTop (max 2 (8 * |c'| / c))] with n hn
  have hfu := (mul_sq_div_le hc hn).trans (hf n)
  set u := 1 + |(n : ℝ)| with hu_def
  have hu2 : 2 ≤ u := le_of_max_le_left hn
  have hfpos : 0 < f n := lt_of_lt_of_le (by positivity) hfu
  rw [Real.norm_eq_abs, abs_div, abs_of_pos hfpos, div_le_iff₀ hfpos]
  have hgK : |g n| ≤ |K| * u := (hg n).trans (mul_le_mul_of_nonneg_right (le_abs_self K)
    (by linarith))
  calc |g n| ≤ |K| * u := hgK
    _ = 8 * |K| / c * u⁻¹ * (c * u ^ 2 / 8) := by field_simp
    _ ≤ 8 * |K| / c * u⁻¹ * f n := by gcongr

/-- **The cusp point along the powers of `L`.** `m(E ⊗ Lⁿ)/m(Lⁿ) → R(E)` as `n → ±∞`. -/
theorem tendsto_mass_tensor_div (E : Obj) :
    Tendsto (fun n : ℤ ↦ (H.mass (H.tensor n E) : ℝ) / H.mass (H.pow n)) cofinite
      (𝓝 (H.rank E)) := by
  obtain ⟨cE, -, hE⟩ := H.exists_abs_mass_tensor_sub_le E
  obtain ⟨c, hc, c', hpow⟩ := H.mass_pow_ge
  have h := tendsto_div_of_le hc hpow hE
  have hpos : ∀ᶠ n in cofinite, (0 : ℝ) < H.mass (H.pow n) := by
    filter_upwards [tendsto_one_add_abs.eventually_ge_atTop (max 2 (8 * |c'| / c))] with n hn
    have hu2 : 2 ≤ 1 + |(n : ℝ)| := le_of_max_le_left hn
    exact lt_of_lt_of_le (by positivity) ((mul_sq_div_le hc hn).trans (hpow n))
  have h' := h.const_add (H.rank E : ℝ)
  rw [add_zero] at h'
  refine h'.congr' ?_
  filter_upwards [hpos] with n hn
  change (H.rank E : ℝ) + ((H.mass (H.tensor n E) : ℝ) - H.rank E * H.mass (H.pow n)) /
    H.mass (H.pow n) = _
  field_simp
  ring

/-- **The normalized profiles of `(⊗L)^{∓n} σ` converge to the cusp point.** The profiles
`E ↦ m(E ⊗ Lⁿ)`, normalized by their value on `𝒪`, converge to `R` as `n → ±∞`. -/
theorem tendsto_normalize :
    Tendsto (fun n : ℤ ↦ Profile.normalize (Profile.ofFun fun E ↦ H.mass (H.tensor n E)) H.unit)
      cofinite (𝓝 H.rank) := by
  rw [Profile.tendsto_nhds_iff]
  intro E
  rw [← NNReal.tendsto_coe]
  refine (H.tendsto_mass_tensor_div E).congr fun n ↦ ?_
  simp only [Profile.normalize_apply, Profile.ofFun_apply, NNReal.coe_mul, NNReal.coe_inv, pow]
  ring

end LineBundleCuspHypotheses
