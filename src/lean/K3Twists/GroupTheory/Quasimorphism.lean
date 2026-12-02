/-
Copyright (c) 2026 Chris Dare. All rights reserved.
Released under the MIT license.
-/
import Mathlib.Analysis.Subadditive
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Algebra.Group.Commute.Basic

/-!
# Quasimorphisms and their homogenization

A function `φ : G → ℝ` on a group is a **quasimorphism of defect at most `D`** if
`|φ(gh) - φ(g) - φ(h)| ≤ D` for all `g, h` (`IsQuasimorphism`). Its **homogenization**

  `φ̄(g) = lim_{n → ∞} φ(gⁿ)/n` (`homogenization`)

exists by Fekete's lemma, since `n ↦ φ(gⁿ) + D` is subadditive (`tendsto_homogenization`). This
file proves:

* `abs_homogenization_sub_le`: `|φ̄ - φ| ≤ D`;
* `homogenization_pow`, `homogenization_inv`, `homogenization_zpow`: `φ̄(gᵏ) = k φ̄(g)` for
  `k ∈ ℤ`;
* `homogenization_conj`: `φ̄` is invariant under conjugation;
* `IsQuasimorphism.homogenization`: `φ̄` is a quasimorphism of defect at most `4D`.

The sharp bound `2D` for the defect of `φ̄` (Bavard; Calegari, *scl*, Lemma 2.58) is
`IsQuasimorphism.homogenization_two_mul` in `GroupTheory/Quasimorphism/Defect.lean`.

Mathlib has no quasimorphisms.

## References

* C. Bavard, *Longueur stable des commutateurs*, Enseign. Math. 37 (1991).
* D. Calegari, *scl*, MSJ Memoirs 20 (2009), §2.2.
-/

open Filter Topology

variable {G : Type*} [Group G]

/-- `φ` is a **quasimorphism of defect at most `D`**: `|φ(gh) - φ(g) - φ(h)| ≤ D`. -/
def IsQuasimorphism (φ : G → ℝ) (D : ℝ) : Prop :=
  ∀ g h : G, |φ (g * h) - φ g - φ h| ≤ D

/-- The **homogenization** `φ̄(g) = lim φ(gⁿ)/n`. -/
noncomputable def homogenization (φ : G → ℝ) (g : G) : ℝ :=
  limUnder atTop fun n : ℕ ↦ φ (g ^ n) / n

namespace IsQuasimorphism

variable {φ : G → ℝ} {D : ℝ} (hφ : IsQuasimorphism φ D)
include hφ

lemma nonneg (g : G) : 0 ≤ D := (abs_nonneg _).trans (hφ g g)

lemma le_mul (g h : G) : φ (g * h) ≤ φ g + φ h + D := by
  linarith [(abs_le.1 (hφ g h)).2]

lemma mul_ge (g h : G) : φ g + φ h - D ≤ φ (g * h) := by
  linarith [(abs_le.1 (hφ g h)).1]

/-- `φ(gⁿ) ≤ φ(1) + n (φ(g) + D)`. -/
lemma pow_le (g : G) (n : ℕ) : φ (g ^ n) ≤ φ 1 + n * (φ g + D) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ]
    have := hφ.le_mul (g ^ n) g
    push_cast
    linarith

/-- `φ(1) + n (φ(g) - D) ≤ φ(gⁿ)`. -/
lemma pow_ge (g : G) (n : ℕ) : φ 1 + n * (φ g - D) ≤ φ (g ^ n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ]
    have := hφ.mul_ge (g ^ n) g
    push_cast
    linarith

/-- `n ↦ φ(gⁿ) + D` is subadditive. -/
lemma subadditive_pow (g : G) : Subadditive fun n : ℕ ↦ φ (g ^ n) + D := fun m n ↦ by
  dsimp only
  rw [pow_add]
  linarith [hφ.le_mul (g ^ m) (g ^ n)]

/-- **The homogenization exists**: `φ(gⁿ)/n → φ̄(g)`. -/
theorem tendsto_homogenization (g : G) :
    Tendsto (fun n : ℕ ↦ φ (g ^ n) / n) atTop (𝓝 (homogenization φ g)) := by
  have hsub := hφ.subadditive_pow g
  have hbdd : BddBelow (Set.range fun n : ℕ ↦ (φ (g ^ n) + D) / n) := by
    refine ⟨min 0 (φ g - D - |φ 1 + D|), ?_⟩
    rintro _ ⟨n, rfl⟩
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    · have hn' : (0 : ℝ) < n := by exact_mod_cast hn
      have h1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
      refine (min_le_right _ _).trans ?_
      rw [le_div_iff₀ hn']
      have := hφ.pow_ge g n
      have habs : -|φ 1 + D| * n ≤ φ 1 + D := by
        nlinarith [neg_abs_le (φ 1 + D), abs_nonneg (φ 1 + D)]
      nlinarith
  have h := hsub.tendsto_lim hbdd
  have hD : Tendsto (fun n : ℕ ↦ D / n) atTop (𝓝 0) :=
    tendsto_const_div_atTop_nhds_zero_nat D
  have h' : Tendsto (fun n : ℕ ↦ φ (g ^ n) / n) atTop (𝓝 hsub.lim) := by
    have := h.sub hD
    rw [sub_zero] at this
    refine this.congr fun n ↦ ?_
    rw [add_div, add_sub_cancel_right]
  rw [homogenization, h'.limUnder_eq]
  exact h'

/-- **`|φ̄ - φ| ≤ D`.** -/
theorem abs_homogenization_sub_le (g : G) : |homogenization φ g - φ g| ≤ D := by
  have ht := hφ.tendsto_homogenization g
  have hup : homogenization φ g ≤ φ g + D := by
    have h2 : Tendsto (fun n : ℕ ↦ φ 1 / n + (φ g + D)) atTop (𝓝 (0 + (φ g + D))) :=
      (tendsto_const_div_atTop_nhds_zero_nat _).add tendsto_const_nhds
    rw [zero_add] at h2
    refine le_of_tendsto_of_tendsto ht h2 (eventually_atTop.2 ⟨1, fun n hn ↦ ?_⟩)
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    dsimp only
    rw [div_add' _ _ _ hn'.ne', div_le_div_iff_of_pos_right hn']
    linarith [hφ.pow_le g n]
  have hlow : φ g - D ≤ homogenization φ g := by
    have h2 : Tendsto (fun n : ℕ ↦ φ 1 / n + (φ g - D)) atTop (𝓝 (0 + (φ g - D))) :=
      (tendsto_const_div_atTop_nhds_zero_nat _).add tendsto_const_nhds
    rw [zero_add] at h2
    refine le_of_tendsto_of_tendsto h2 ht (eventually_atTop.2 ⟨1, fun n hn ↦ ?_⟩)
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    dsimp only
    rw [div_add' _ _ _ hn'.ne', div_le_div_iff_of_pos_right hn']
    linarith [hφ.pow_ge g n]
  rw [abs_le]
  constructor <;> linarith

/-- Two sequences at bounded distance have the same homogenized limit. -/
lemma homogenization_eq_of_bounded {g g' : G} {C : ℝ}
    (hC : ∀ n : ℕ, |φ (g' ^ n) - φ (g ^ n)| ≤ C) : homogenization φ g' = homogenization φ g := by
  have ht := hφ.tendsto_homogenization g
  have hdiff : Tendsto (fun n : ℕ ↦ φ (g' ^ n) / n - φ (g ^ n) / n) atTop (𝓝 0) := by
    have hz : Tendsto (fun n : ℕ ↦ C / n) atTop (𝓝 0) := tendsto_const_div_atTop_nhds_zero_nat C
    refine squeeze_zero_norm' (eventually_atTop.2 ⟨1, fun n hn ↦ ?_⟩) hz
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    rw [Real.norm_eq_abs, ← sub_div, abs_div, abs_of_pos hn']
    exact div_le_div_of_nonneg_right (hC n) hn'.le
  have := hdiff.add ht
  rw [zero_add] at this
  refine tendsto_nhds_unique (hφ.tendsto_homogenization g') (this.congr fun n ↦ ?_)
  ring

/-- **The homogenization is invariant under conjugation.** -/
theorem homogenization_conj (k g : G) :
    homogenization φ (k * g * k⁻¹) = homogenization φ g := by
  refine hφ.homogenization_eq_of_bounded (C := |φ k| + |φ k⁻¹| + 2 * D) fun n ↦ ?_
  rw [conj_pow]
  have h1 := hφ (k * g ^ n) k⁻¹
  have h2 := hφ k (g ^ n)
  rw [abs_le] at h1 h2 ⊢
  constructor <;>
    linarith [abs_nonneg (φ k), abs_nonneg (φ k⁻¹), le_abs_self (φ k), neg_abs_le (φ k),
      le_abs_self (φ k⁻¹), neg_abs_le (φ k⁻¹)]

/-- **`φ̄(gᵏ) = k φ̄(g)`** for `k ∈ ℕ`. -/
theorem homogenization_pow (g : G) (k : ℕ) : homogenization φ (g ^ k) = k * homogenization φ g := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp only [pow_zero, Nat.cast_zero, zero_mul]
    have := hφ.tendsto_homogenization 1
    simp only [one_pow] at this
    exact tendsto_nhds_unique this (tendsto_const_div_atTop_nhds_zero_nat _)
  · have hk' : (0 : ℝ) < k := by exact_mod_cast hk
    have ht := (hφ.tendsto_homogenization g).comp
      (tendsto_id.const_mul_atTop' hk : Tendsto (fun n : ℕ ↦ k * n) atTop atTop)
    have ht' := ht.const_mul (k : ℝ)
    refine tendsto_nhds_unique (hφ.tendsto_homogenization (g ^ k)) (ht'.congr' ?_)
    refine eventually_atTop.2 ⟨1, fun n hn ↦ ?_⟩
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    simp only [Function.comp_apply, ← pow_mul]
    push_cast
    field_simp

/-- **`φ̄(g⁻¹) = -φ̄(g)`.** -/
theorem homogenization_inv (g : G) : homogenization φ g⁻¹ = -homogenization φ g := by
  have hdiff : Tendsto (fun n : ℕ ↦ φ (g⁻¹ ^ n) / n + φ (g ^ n) / n) atTop (𝓝 0) := by
    have hz : Tendsto (fun n : ℕ ↦ (|φ 1| + D) / n) atTop (𝓝 0) :=
      tendsto_const_div_atTop_nhds_zero_nat _
    refine squeeze_zero_norm' (eventually_atTop.2 ⟨1, fun n hn ↦ ?_⟩) hz
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    rw [Real.norm_eq_abs, ← add_div, abs_div, abs_of_pos hn']
    refine div_le_div_of_nonneg_right ?_ hn'.le
    have h := hφ (g⁻¹ ^ n) (g ^ n)
    rw [inv_pow, inv_mul_cancel, abs_le] at h
    rw [inv_pow, abs_le]
    constructor <;> linarith [le_abs_self (φ 1), neg_abs_le (φ 1)]
  have := hdiff.sub (hφ.tendsto_homogenization g)
  rw [zero_sub] at this
  exact tendsto_nhds_unique (hφ.tendsto_homogenization g⁻¹) (this.congr fun n ↦ by ring)

/-- **`φ̄(gᵏ) = k φ̄(g)`** for `k ∈ ℤ`. -/
theorem homogenization_zpow (g : G) (k : ℤ) :
    homogenization φ (g ^ k) = k * homogenization φ g := by
  rcases Int.eq_nat_or_neg k with ⟨m, rfl | rfl⟩
  · rw [zpow_natCast, hφ.homogenization_pow]
    rfl
  · rw [zpow_neg, zpow_natCast, hφ.homogenization_inv, hφ.homogenization_pow]
    push_cast
    ring

/-- **The homogenization is a quasimorphism**, of defect at most `4D`. -/
theorem homogenization : IsQuasimorphism (homogenization φ) (4 * D) := fun g h ↦ by
  have h1 := hφ.abs_homogenization_sub_le (g * h)
  have h2 := hφ.abs_homogenization_sub_le g
  have h3 := hφ.abs_homogenization_sub_le h
  have h4 := hφ g h
  rw [abs_le] at h1 h2 h3 h4 ⊢
  constructor <;> linarith

end IsQuasimorphism
