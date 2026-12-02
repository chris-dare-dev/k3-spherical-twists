/-
Copyright (c) 2026 Chris Dare. All rights reserved.
Released under the MIT license.
-/
import Mathlib.Tactic.Group
import K3Twists.GroupTheory.Quasimorphism

/-!
# Homogenization at most doubles the defect

For a quasimorphism `φ` of defect at most `D` on a group, the homogenization `φ̄` is a
quasimorphism of defect at most `2D` (`IsQuasimorphism.homogenization_two_mul`). This is Bavard's
estimate (Calegari, *scl*, Lemma 2.58). `GroupTheory/Quasimorphism.lean` proves the bound `4D`
from `|φ̄ - φ| ≤ D` alone.

The proof is short and needs only one commutator identity.

* **Antisymmetrization.** `φₐ(g) = (φ(g) - φ(g⁻¹))/2` is a quasimorphism of defect at most `D`
  (`IsQuasimorphism.antisymmetrize`), odd, and with the same homogenization
  (`IsQuasimorphism.homogenization_antisymmetrize`).
* **A commutator costs `3D`.** For odd `φ`, `|φ([a, b])| ≤ 3D`
  (`IsQuasimorphism.abs_commutator_le`).
* **The commutator identity.** With `xₙ = (gh)ⁿ h⁻ⁿ g⁻ⁿ`, one has
  `xₙ₊₂ = xₙ · K [ghg, h^{-(n+1)}g⁻¹] K⁻¹` for `K = gⁿhⁿ` (`succ_succ_powCommutator`), so `xₙ`
  is a product of `⌊n/2⌋` commutators and, for odd `φ`, `|φ(xₙ)| ≤ 2nD`
  (`IsQuasimorphism.abs_powCommutator_le`).
* **The limit.** `(gh)ⁿ = xₙ gⁿ hⁿ`, so `|φ((gh)ⁿ) - φ(gⁿ) - φ(hⁿ)| ≤ 2nD + 2D`; divide by `n`.

## References

* C. Bavard, *Longueur stable des commutateurs*, Enseign. Math. 37 (1991).
* D. Calegari, *scl*, MSJ Memoirs 20 (2009), §2.2, Lemma 2.58.
-/

open Filter Topology

variable {G : Type*} [Group G]

/-- `xₙ = (gh)ⁿ h⁻ⁿ g⁻ⁿ`, the error between `(gh)ⁿ` and `gⁿhⁿ`. -/
def powCommutator (g h : G) (n : ℕ) : G := (g * h) ^ n * (h ^ n)⁻¹ * (g ^ n)⁻¹

@[simp] lemma powCommutator_zero (g h : G) : powCommutator g h 0 = 1 := by
  simp [powCommutator]

@[simp] lemma powCommutator_one (g h : G) : powCommutator g h 1 = 1 := by
  simp [powCommutator, mul_assoc]

lemma pow_mul_eq_powCommutator_mul (g h : G) (n : ℕ) :
    (g * h) ^ n = powCommutator g h n * (g ^ n * h ^ n) := by
  simp [powCommutator, mul_assoc]

/-- **The commutator identity**: `xₙ₊₂ = xₙ · [a, b]` with `a = K ghg K⁻¹`,
`b = K h^{-(n+1)} g⁻¹ K⁻¹` and `K = gⁿhⁿ`. -/
lemma succ_succ_powCommutator (g h : G) (n : ℕ) :
    powCommutator g h (n + 2) =
      powCommutator g h n *
        ((g ^ n * h ^ n * (g * h * g) * (g ^ n * h ^ n)⁻¹) *
          (g ^ n * h ^ n * ((h ^ (n + 1))⁻¹ * g⁻¹) * (g ^ n * h ^ n)⁻¹) *
          (g ^ n * h ^ n * (g * h * g) * (g ^ n * h ^ n)⁻¹)⁻¹ *
          (g ^ n * h ^ n * ((h ^ (n + 1))⁻¹ * g⁻¹) * (g ^ n * h ^ n)⁻¹)⁻¹) := by
  simp only [powCommutator, pow_succ]
  group

namespace IsQuasimorphism

variable {φ : G → ℝ} {D : ℝ}

/-- The **antisymmetrization** `φₐ(g) = (φ(g) - φ(g⁻¹))/2`. -/
noncomputable def antisymm (φ : G → ℝ) (g : G) : ℝ := (φ g - φ g⁻¹) / 2

lemma antisymm_inv (φ : G → ℝ) (g : G) : antisymm φ g⁻¹ = -antisymm φ g := by
  simp only [antisymm, inv_inv]
  ring

/-- **The antisymmetrization keeps the defect.** -/
theorem antisymmetrize (hφ : IsQuasimorphism φ D) : IsQuasimorphism (antisymm φ) D := fun g h ↦ by
  have h1 := hφ g h
  have h2 := hφ h⁻¹ g⁻¹
  rw [← mul_inv_rev] at h2
  simp only [antisymm]
  rw [abs_le] at h1 h2 ⊢
  constructor <;> linarith

/-- **The antisymmetrization has the same homogenization.** -/
theorem homogenization_antisymmetrize (hφ : IsQuasimorphism φ D) (g : G) :
    _root_.homogenization (antisymm φ) g = _root_.homogenization φ g := by
  have h1 := hφ.tendsto_homogenization g
  have h2 := hφ.tendsto_homogenization g⁻¹
  have h := (h1.sub h2).div_const 2
  rw [hφ.homogenization_inv, sub_neg_eq_add, ← two_mul, mul_div_cancel_left₀ _ two_ne_zero] at h
  refine tendsto_nhds_unique (hφ.antisymmetrize.tendsto_homogenization g) (h.congr fun n ↦ ?_)
  simp only [antisymm, inv_pow]
  ring

section Odd

variable (hφ : IsQuasimorphism φ D) (hodd : ∀ g, φ g⁻¹ = -φ g)
include hφ hodd

omit hφ in
lemma map_one_of_odd : φ 1 = 0 := by
  have := hodd 1
  rw [inv_one] at this
  linarith

/-- **A commutator costs `3D`** for an odd quasimorphism. -/
theorem abs_commutator_le (a b : G) : |φ (a * b * a⁻¹ * b⁻¹)| ≤ 3 * D := by
  have h1 := hφ (a * b * a⁻¹) b⁻¹
  have h2 := hφ (a * b) a⁻¹
  have h3 := hφ a b
  rw [hodd] at h1 h2
  rw [abs_le] at h1 h2 h3 ⊢
  constructor <;> linarith

/-- `|φ(xₙ)| ≤ 2nD` for an odd quasimorphism, since `xₙ` is a product of `⌊n/2⌋` commutators. -/
theorem abs_powCommutator_le (g h : G) (n : ℕ) : |φ (powCommutator g h n)| ≤ 2 * n * D := by
  have hD := hφ.nonneg 1
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n, ih with
    | 0, _ => simp [map_one_of_odd hodd]
    | 1, _ => simp [map_one_of_odd hodd]; positivity
    | n + 2, ih =>
      rw [succ_succ_powCommutator]
      set a := g ^ n * h ^ n * (g * h * g) * (g ^ n * h ^ n)⁻¹
      set b := g ^ n * h ^ n * ((h ^ (n + 1))⁻¹ * g⁻¹) * (g ^ n * h ^ n)⁻¹
      have h1 := hφ (powCommutator g h n) (a * b * a⁻¹ * b⁻¹)
      have h2 := hφ.abs_commutator_le hodd a b
      have h3 := ih n (by omega)
      push_cast
      rw [abs_le] at h1 h2 h3 ⊢
      constructor <;> nlinarith

/-- `|φ((gh)ⁿ) - φ(gⁿ) - φ(hⁿ)| ≤ 2nD + 2D` for an odd quasimorphism. -/
theorem abs_pow_mul_sub_le (g h : G) (n : ℕ) :
    |φ ((g * h) ^ n) - φ (g ^ n) - φ (h ^ n)| ≤ 2 * n * D + 2 * D := by
  rw [pow_mul_eq_powCommutator_mul]
  have h1 := hφ (powCommutator g h n) (g ^ n * h ^ n)
  have h2 := hφ (g ^ n) (h ^ n)
  have h3 := hφ.abs_powCommutator_le hodd g h n
  rw [abs_le] at h1 h2 h3 ⊢
  constructor <;> linarith

/-- **Bavard's estimate for an odd quasimorphism**: `φ̄` has defect at most `2D`. -/
theorem homogenization_two_mul_of_odd :
    IsQuasimorphism (_root_.homogenization φ) (2 * D) := fun g h ↦ by
  have ht := ((hφ.tendsto_homogenization (g * h)).sub (hφ.tendsto_homogenization g)).sub
    (hφ.tendsto_homogenization h)
  have hb : Tendsto (fun n : ℕ ↦ 2 * D + 2 * D / n) atTop (𝓝 (2 * D + 0)) :=
    tendsto_const_nhds.add (tendsto_const_div_atTop_nhds_zero_nat _)
  rw [add_zero] at hb
  have hev : ∀ᶠ n : ℕ in atTop,
      |φ ((g * h) ^ n) / n - φ (g ^ n) / n - φ (h ^ n) / n| ≤ 2 * D + 2 * D / n := by
    refine eventually_atTop.2 ⟨1, fun n hn ↦ ?_⟩
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    have key := hφ.abs_pow_mul_sub_le hodd g h n
    rw [div_sub_div_same, div_sub_div_same, abs_div, abs_of_pos hn',
      show 2 * D + 2 * D / n = (2 * n * D + 2 * D) / n by field_simp]
    exact div_le_div_of_nonneg_right key hn'.le
  exact le_of_tendsto_of_tendsto ht.abs hb hev

end Odd

/-- **Bavard's estimate** (Calegari, *scl*, Lemma 2.58): the homogenization of a quasimorphism of
defect at most `D` is a quasimorphism of defect at most `2D`. -/
theorem homogenization_two_mul (hφ : IsQuasimorphism φ D) :
    IsQuasimorphism (_root_.homogenization φ) (2 * D) := by
  have h := hφ.antisymmetrize.homogenization_two_mul_of_odd (antisymm_inv φ)
  intro g h'
  have := h g h'
  simp only [hφ.homogenization_antisymmetrize] at this
  exact this

end IsQuasimorphism
