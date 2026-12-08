/-
Copyright (c) 2026 Chris Dare. All rights reserved.
Released under the MIT license.
-/
import K3Twists.Combinatorics.Quiver.Kronecker.PositiveSolutions

/-!
# Towers of exceptional bundles on the projective plane

Let `A` be an exceptional bundle on `P²` of rank `R` and slope `α`. Repeated left mutation of an
exceptional collection `(A, V₀, V₋₁)` at its middle term gives exceptional collections
`(A, V_{j+1}, V_j)` of bundles, `j ≥ -1`, with exact sequences
`0 → V_{j+1} → Hom(V_{j+1}, V_j)^∨ ⊗ V_j → V_{j-1} → 0` (Bayer–Macrì, *The space of stability
conditions on the local projective plane*, arXiv:0912.0043, §6 and Remark 6.2, after
Gorodentsev–Rudakov and Drézet). Mathlib has no exceptional bundles, so `ExceptionalTower` records
the numbers of such a tower: the ranks and degrees of the bundles and the dimensions of the
spaces of morphisms in the collections, with the facts of the literature that relate them as
fields. The bundle `V_{n-1}` is indexed by `n : ℕ`, so that the collection `n` is
`(A, V_n, V_{n-1})`, the bundles of indices `n + 1` and `n`.

From the fields we prove the two identities between ranks and slopes,
`r_j r_{j+1} (μ_j - μ_{j+1}) = R` and `R r_{j+1} (μ_{j+1} - α) = r_j`, the recursion
`r_{j+1} = 3R r_j - r_{j-1}`, and the limits `r_j → ∞`, `r_j / r_{j+1} → θ⁻¹` and
`μ_j → α + 1/(Rθ)`, where `θ = sl2Rate (3R)` is the root `θ > 1` of `θ + θ⁻¹ = 3R`.

## Main results

* `ExceptionalTower.rank_mul_rank_mul_slope_sub`: `r_j r_{j+1} (μ_j - μ_{j+1}) = R`.
* `ExceptionalTower.rank_mul_slope_sub`: `R r_{j+1} (μ_{j+1} - α) = r_j`.
* `ExceptionalTower.rank_rec`: `r_{j+1} = 3R r_j - r_{j-1}`.
* `ExceptionalTower.tendsto_rank`, `tendsto_rank_div`, `tendsto_slope`: the three limits.
* `ExceptionalTower.rank_kernel`, `deg_kernel`: the kernel `K_j` of `A^{⊕3r_j} → V_{j+1}` has rank
  `r_{j-1}` and slope `α - r_j/(R r_{j-1})`.

## Real objects

No instance: Mathlib has no vector bundles on `P²` with Riemann–Roch, nor exceptional
collections. Existence of a tower for every exceptional bundle is the cited result.
-/

open Filter Topology

namespace AlgebraicGeometry.ProjectivePlane

/-- **The numbers of a tower of exceptional bundles** over an exceptional bundle `A` of rank `R`
and degree `degA`. The bundle `V_{n-1}` has rank `r n` and degree `d n`; `homW n` is
`dim Hom(V_n, V_{n-1})` and `homA n` is `dim Hom(A, V_n)`, the dimensions in the collection
`(A, V_n, V_{n-1})`. -/
structure ExceptionalTower where
  /-- The rank of `A`. -/
  R : ℕ
  /-- The degree of `A`. -/
  degA : ℤ
  /-- The rank of `V_{n-1}`. -/
  r : ℕ → ℕ
  /-- The degree of `V_{n-1}`. -/
  d : ℕ → ℤ
  /-- `dim Hom(V_n, V_{n-1})`. -/
  homW : ℕ → ℕ
  /-- `dim Hom(A, V_n)`. -/
  homA : ℕ → ℕ
  /-- Bundles have positive rank. -/
  one_le_R : 1 ≤ R
  /-- Bundles have positive rank. -/
  r_pos : ∀ n, 0 < r n
  /-- **Riemann–Roch on a strong exceptional collection.** For bundles `F` before `G` in a strong
  exceptional collection on `P²`, `dim Hom(F, G) = χ(F, G) - χ(G, F) = 3 (rk F deg G - rk G deg F)`
  (the collection is strong, Bayer–Macrì §6; the antisymmetrized Riemann–Roch formula). Here for
  `(V_n, V_{n-1})`. -/
  homW_eq_rr : ∀ n, (homW n : ℤ) = 3 * (r (n + 1) * d n - r n * d (n + 1))
  /-- **Riemann–Roch on a strong exceptional collection**, for `(A, V_n)`. -/
  homA_eq_rr : ∀ n, (homA n : ℤ) = 3 * (R * d (n + 1) - r (n + 1) * degA)
  /-- **Dimensions in an exceptional collection of bundles** `(F₀, F₁, F₂)` on `P²`:
  `dim Hom(F₁, F₂) = 3 rk F₀` (the coefficient of the class of a point in the basis of the
  collection, which is full and strong: Bayer–Macrì §6, the two paragraphs before
  Definition 6.1, with Riemann–Roch). Here `dim Hom(V_n, V_{n-1}) = 3R`. -/
  homW_eq : ∀ n, homW n = 3 * R
  /-- **Dimensions in an exceptional collection of bundles:** `dim Hom(F₀, F₁) = 3 rk F₂`. Here
  `dim Hom(A, V_n) = 3 rk V_{n-1}`. -/
  homA_eq : ∀ n, homA n = 3 * r n
  /-- **The mutation sequence** `0 → V_{n+1} → Hom(V_{n+1}, V_n)^∨ ⊗ V_n → V_{n-1} → 0`
  (Bayer–Macrì, Remark 6.2 and the definition of `τ₁` before it), through additivity of rank. -/
  rank_exact : ∀ n, r (n + 2) + r n = homW (n + 1) * r (n + 1)

namespace ExceptionalTower

variable (V : ExceptionalTower)

/-- The slope of `A`. -/
noncomputable def α : ℝ := V.degA / V.R

/-- The slope of `V_{n-1}`. -/
noncomputable def μ (n : ℕ) : ℝ := V.d n / V.r n

lemma R_pos : (0 : ℝ) < V.R := by exact_mod_cast V.one_le_R

lemma r_pos' (n : ℕ) : (0 : ℝ) < V.r n := by exact_mod_cast V.r_pos n

lemma d_eq (n : ℕ) : (V.d n : ℝ) = V.r n * V.μ n := by
  rw [μ, mul_div_cancel₀ _ (V.r_pos' n).ne']

lemma degA_eq : (V.degA : ℝ) = V.R * V.α := by
  rw [α, mul_div_cancel₀ _ V.R_pos.ne']

/-- **First identity:** `r_j r_{j+1} (μ_j - μ_{j+1}) = R`. -/
theorem rank_mul_rank_mul_slope_sub (n : ℕ) :
    (V.r n : ℝ) * V.r (n + 1) * (V.μ n - V.μ (n + 1)) = V.R := by
  have h := V.homW_eq_rr n
  rw [V.homW_eq n] at h
  have h' : (3 * V.R : ℝ) = 3 * (V.r (n + 1) * V.d n - V.r n * V.d (n + 1)) := by
    exact_mod_cast h
  rw [V.d_eq, V.d_eq] at h'
  linarith

/-- **Second identity:** `R r_{j+1} (μ_{j+1} - α) = r_j`. -/
theorem rank_mul_slope_sub (n : ℕ) :
    (V.R : ℝ) * V.r (n + 1) * (V.μ (n + 1) - V.α) = V.r n := by
  have h := V.homA_eq_rr n
  rw [V.homA_eq n] at h
  have h' : (3 * V.r n : ℝ) = 3 * (V.R * V.d (n + 1) - V.r (n + 1) * V.degA) := by
    exact_mod_cast h
  rw [V.d_eq, V.degA_eq] at h'
  linarith

/-- **The recursion** `r_{j+1} = 3R r_j - r_{j-1}`. -/
theorem rank_rec (n : ℕ) : (V.r (n + 2) : ℝ) = 3 * V.R * V.r (n + 1) - V.r n := by
  have h := V.rank_exact n
  rw [V.homW_eq] at h
  have h' : (V.r (n + 2) + V.r n : ℝ) = 3 * V.R * V.r (n + 1) := by exact_mod_cast h
  linarith

lemma two_lt : (2 : ℝ) < 3 * V.R := by
  have : (1 : ℝ) ≤ V.R := by exact_mod_cast V.one_le_R
  linarith

/-- `θ = sl2Rate (3R)`, the root `θ > 1` of `θ + θ⁻¹ = 3R`. -/
noncomputable def θ : ℝ := Matrix.sl2Rate (3 * V.R)

lemma one_lt_θ : 1 < V.θ := Matrix.one_lt_sl2Rate V.two_lt

lemma θ_add_inv : V.θ + V.θ⁻¹ = 3 * V.R := Matrix.sl2Rate_add_inv V.two_lt.le

lemma one_le_r (n : ℕ) : (1 : ℝ) ≤ V.r n := by exact_mod_cast V.r_pos n

/-- **The ranks tend to infinity.** -/
theorem tendsto_rank : Tendsto (fun n => (V.r n : ℝ)) atTop atTop :=
  Quiver.Kronecker.tendsto_atTop_of_rec_sl2Rate V.two_lt V.rank_rec V.one_le_r

/-- **The ratios of the ranks tend to `θ⁻¹`.** -/
theorem tendsto_rank_div :
    Tendsto (fun n => (V.r n : ℝ) / V.r (n + 1)) atTop (𝓝 V.θ⁻¹) :=
  Quiver.Kronecker.tendsto_div_succ_of_rec_sl2Rate V.two_lt V.rank_rec V.one_le_r

/-- `μ_{j+1} = α + r_j / (R r_{j+1})`. -/
lemma slope_succ_eq (n : ℕ) : V.μ (n + 1) = V.α + V.r n / V.r (n + 1) / V.R := by
  have h := V.rank_mul_slope_sub n
  have h1 := V.r_pos' (n + 1)
  have h2 := V.R_pos
  field_simp
  linarith

/-- **The slopes tend to `α + 1/(Rθ)`.** -/
theorem tendsto_slope : Tendsto V.μ atTop (𝓝 (V.α + 1 / (V.R * V.θ))) := by
  have h : Tendsto (fun n => V.α + V.r n / V.r (n + 1) / V.R) atTop
      (𝓝 (V.α + V.θ⁻¹ / V.R)) := (V.tendsto_rank_div.div_const _).const_add _
  rw [show V.θ⁻¹ / V.R = 1 / (V.R * V.θ) by field_simp] at h
  rw [← tendsto_add_atTop_iff_nat 1]
  exact h.congr fun n => (V.slope_succ_eq n).symm

/-! ### The kernel of the evaluation map `A^{⊕3r_j} → V_{j+1}` -/

/-- The rank `3R r_j - r_{j+1}` of the kernel `K_j` of `A^{⊕3r_j} → V_{j+1}`, a bundle by
Bayer–Macrì, Remark 6.2 (the mutation `τ₂`), is `r_{j-1}`. -/
theorem rank_kernel (n : ℕ) :
    3 * (V.r (n + 1) : ℝ) * V.R - V.r (n + 2) = V.r n := by
  linarith [V.rank_rec n]

/-- The degree `3 r_j deg A - deg V_{j+1}` of the kernel `K_j` is `r_{j-1} α - r_j / R`, so its
slope is `α - r_j / (R r_{j-1})`. -/
theorem deg_kernel (n : ℕ) :
    3 * (V.r (n + 1) : ℝ) * V.degA - V.d (n + 2) = V.r n * V.α - V.r (n + 1) / V.R := by
  have h := V.rank_mul_slope_sub (n + 1)
  have hR := V.R_pos
  rw [show n + 1 + 1 = n + 2 from rfl] at h
  rw [V.degA_eq, V.d_eq]
  have hrec := V.rank_rec n
  field_simp
  linear_combination (-1) * h - (V.R * V.α) * hrec

end ExceptionalTower

end AlgebraicGeometry.ProjectivePlane
