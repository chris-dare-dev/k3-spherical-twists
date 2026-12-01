/-
Copyright (c) 2026 Chris Dare. All rights reserved.
Released under the MIT license.
-/
import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.BilinearForm.Basic
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.LinearAlgebra.FreeModule.StrongRankCondition
import Mathlib.LinearAlgebra.FiniteDimensional.Defs

/-!
# Three spheres of one phase, and plain charges

Let `Λ` be an abelian group with a bilinear form `q` and an additive charge `Z : Λ →+ ℂ`. This
file proves the lattice half of a count of stable spheres at a wall.

* `LinearMap.BilinForm.linearIndependent_of_pos`: **three classes of square `-2` with
  nonnegative pairings, on which some additive real functional is positive, are linearly
  independent over `ℤ`.** A relation `∑ gᵢ sᵢ = 0` has coefficients of both signs, since the
  functional is positive on the `sᵢ`; of three coefficients one sign is then carried by a single
  index `i`, and pairing `gᵢ sᵢ = -∑_{j ≠ i} gⱼ sⱼ` with `sᵢ` gives `-2gᵢ` on the left and a sum
  of the opposite sign on the right.
* `LinearMap.BilinForm.linearIndependent_of_charge`: the same when the charges `Z(sᵢ)` lie on
  one open ray of `ℂ`, as the charges of nonzero semistable objects of one phase do.
* `AddMonoidHom.IsPlain`: `Z` is **plain** if it sends no three linearly independent vectors into
  one real line through the origin. At a plain charge the classes of one phase span a lattice of
  rank at most two, so with the two results above a phase has at most two sphere classes with
  nonnegative pairings.
* `AddMonoidHom.isPlain_of_finrank_le_three`: on a lattice of rank at most three, a charge that
  does not send the whole lattice into a real line is plain. For the Mukai lattice of a K3
  surface of Picard rank one this is every charge of a stability condition.

The density of plain charges on a lattice of any finite rank is in
`LinearAlgebra/Lattice/PlainCharge/Dense.lean`; the count of sphere types at a wall is
`CategoryTheory.Triangulated.WallStep.card_sphereType_le_two`.

## References

The independence is the spherical case of Bayer–Bridgeland's count of stable rigid objects of one
phase (arXiv:1310.8266, Lemma 3.3) and, for a hyperbolic lattice of rank two, of Bayer–Macrì,
arXiv:1301.6968, Proposition 6.3; the argument here uses only the square, the signs of the
pairings and the ray of the charges.

## Tags

spherical object, root, linear independence, central charge, plain stability condition
-/

open Module

variable {Λ : Type*} [AddCommGroup Λ]

namespace LinearMap.BilinForm

/-- The sign argument behind `linearIndependent_of_pos`, for three real coefficients. -/
theorem eq_zero_of_three_relations {g₀ g₁ g₂ a₁₀ a₂₀ a₀₁ a₂₁ a₀₂ a₁₂ x₀ x₁ x₂ : ℝ}
    (h₁₀ : 0 ≤ a₁₀) (h₂₀ : 0 ≤ a₂₀) (h₀₁ : 0 ≤ a₀₁) (h₂₁ : 0 ≤ a₂₁) (h₀₂ : 0 ≤ a₀₂)
    (h₁₂ : 0 ≤ a₁₂) (hx₀ : 0 < x₀) (hx₁ : 0 < x₁) (hx₂ : 0 < x₂)
    (e₀ : -2 * g₀ + g₁ * a₁₀ + g₂ * a₂₀ = 0) (e₁ : g₀ * a₀₁ - 2 * g₁ + g₂ * a₂₁ = 0)
    (e₂ : g₀ * a₀₂ + g₁ * a₁₂ - 2 * g₂ = 0) (e : g₀ * x₀ + g₁ * x₁ + g₂ * x₂ = 0) :
    g₀ = 0 ∧ g₁ = 0 ∧ g₂ = 0 := by
  rcases lt_trichotomy g₀ 0 with c₀ | c₀ | c₀ <;>
  rcases lt_trichotomy g₁ 0 with c₁ | c₁ | c₁ <;>
  rcases lt_trichotomy g₂ 0 with c₂ | c₂ | c₂ <;>
  first
  | exact ⟨c₀, c₁, c₂⟩
  | (exfalso; nlinarith)

/-- **Three classes of square `-2` with nonnegative pairings are linearly independent** when an
additive real functional `f` is positive on them. The form need not be symmetric. -/
theorem linearIndependent_of_pos (q : LinearMap.BilinForm ℤ Λ) {s : Fin 3 → Λ}
    (hs : ∀ i, q (s i) (s i) = -2) (hq : ∀ i j, i ≠ j → 0 ≤ q (s i) (s j)) (f : Λ →+ ℝ)
    (hf : ∀ i, 0 < f (s i)) : LinearIndependent ℤ s := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  have hfg := congrArg f hg
  have h₀ := congrArg (fun x => q x (s 0)) hg
  have h₁ := congrArg (fun x => q x (s 1)) hg
  have h₂ := congrArg (fun x => q x (s 2)) hg
  simp only [Fin.sum_univ_three, map_add, map_zsmul, map_zero, LinearMap.add_apply,
    LinearMap.smul_apply, LinearMap.zero_apply, smul_eq_mul, zsmul_eq_mul] at hfg h₀ h₁ h₂
  rw [hs] at h₀ h₁ h₂
  have r₀ : (-2 * g 0 + g 1 * q (s 1) (s 0) + g 2 * q (s 2) (s 0) : ℝ) = 0 := by
    exact_mod_cast (by linear_combination h₀ : -2 * g 0 + g 1 * q (s 1) (s 0) +
      g 2 * q (s 2) (s 0) = 0)
  have r₁ : (g 0 * q (s 0) (s 1) - 2 * g 1 + g 2 * q (s 2) (s 1) : ℝ) = 0 := by
    exact_mod_cast (by linear_combination h₁ : g 0 * q (s 0) (s 1) - 2 * g 1 +
      g 2 * q (s 2) (s 1) = 0)
  have r₂ : (g 0 * q (s 0) (s 2) + g 1 * q (s 1) (s 2) - 2 * g 2 : ℝ) = 0 := by
    exact_mod_cast (by linear_combination h₂ : g 0 * q (s 0) (s 2) + g 1 * q (s 1) (s 2) -
      2 * g 2 = 0)
  have hpos : ∀ i j, i ≠ j → (0 : ℝ) ≤ q (s i) (s j) := fun i j h => by
    exact_mod_cast hq i j h
  obtain ⟨z₀, z₁, z₂⟩ := eq_zero_of_three_relations (hpos 1 0 (by decide)) (hpos 2 0 (by decide))
    (hpos 0 1 (by decide)) (hpos 2 1 (by decide)) (hpos 0 2 (by decide)) (hpos 1 2 (by decide))
    (hf 0) (hf 1) (hf 2) r₀ r₁ r₂ hfg
  intro i
  fin_cases i
  · exact_mod_cast z₀
  · exact_mod_cast z₁
  · exact_mod_cast z₂

/-- **Three stable spheres of one phase have linearly independent classes**, as lattice
algebra: classes of square `-2`, with nonnegative pairings, whose charges are positive multiples
of one nonzero `u : ℂ`. -/
theorem linearIndependent_of_charge (q : LinearMap.BilinForm ℤ Λ) {s : Fin 3 → Λ}
    (hs : ∀ i, q (s i) (s i) = -2) (hq : ∀ i j, i ≠ j → 0 ≤ q (s i) (s j)) (Z : Λ →+ ℂ)
    {u : ℂ} (hu : u ≠ 0) (hZ : ∀ i, ∃ m : ℝ, 0 < m ∧ Z (s i) = m * u) :
    LinearIndependent ℤ s := by
  refine linearIndependent_of_pos q hs hq
    (Complex.reAddGroupHom.comp ((AddMonoidHom.mulLeft ((starRingEnd ℂ) u)).comp Z)) fun i => ?_
  obtain ⟨m, hm, h⟩ := hZ i
  have hu' : 0 < Complex.normSq u := Complex.normSq_pos.2 hu
  change 0 < ((starRingEnd ℂ) u * Z (s i)).re
  rw [h]
  have : (starRingEnd ℂ) u * (m * u) = ((m * Complex.normSq u : ℝ) : ℂ) := by
    rw [Complex.ofReal_mul, Complex.normSq_eq_conj_mul_self]
    ring
  rw [this, Complex.ofReal_re]
  positivity

end LinearMap.BilinForm

namespace AddMonoidHom

/-- **A plain charge**: `Z` sends no three linearly independent vectors of `Λ` into one real line
`ℝu` through the origin. A stability condition is plain when its charge is; at a plain charge the
classes whose charges lie on one real line span a lattice of rank at most two. -/
def IsPlain (Z : Λ →+ ℂ) : Prop :=
  ∀ (s : Fin 3 → Λ) (u : ℂ), (∀ i, ∃ r : ℝ, Z (s i) = r * u) → ¬LinearIndependent ℤ s

/-- **On a lattice of rank at most three, a charge that does not send the lattice into a real
line is plain.** Three independent vectors with charges on `ℝu` and a fourth vector `x` satisfy a
relation in which `x` has a nonzero coefficient, so `Z(x) ∈ ℝu` for every `x`. -/
theorem isPlain_of_finrank_le_three [Module.Finite ℤ Λ] (Z : Λ →+ ℂ) (hΛ : finrank ℤ Λ ≤ 3)
    (hZ : ∀ u : ℂ, ∃ x, ∀ r : ℝ, Z x ≠ r * u) : Z.IsPlain := by
  intro s u hsu hli
  obtain ⟨x, hx⟩ := hZ u
  have hdep : ¬LinearIndependent ℤ (Fin.cons x s : Fin 4 → Λ) := fun h => by
    have := h.fintype_card_le_finrank
    simp only [Fintype.card_fin] at this
    omega
  rw [Fintype.not_linearIndependent_iff] at hdep
  obtain ⟨g, hg, i, hi⟩ := hdep
  rw [Fin.sum_univ_succ] at hg
  simp only [Fin.cons_zero, Fin.cons_succ] at hg
  have hg0 : g 0 ≠ 0 := by
    intro h0
    rw [h0, zero_smul, zero_add] at hg
    have := Fintype.linearIndependent_iff.1 hli (fun j => g j.succ) hg
    refine hi ?_
    cases i using Fin.cases with
    | zero => exact h0
    | succ j => exact this j
  choose r hr using hsu
  have hZg := congrArg Z hg
  simp only [map_add, map_sum, map_zsmul, map_zero, hr, zsmul_eq_mul] at hZg
  refine hx (-(∑ j, (g j.succ : ℝ) * r j) / g 0) ?_
  have hg0' : (g 0 : ℂ) ≠ 0 := by exact_mod_cast hg0
  have hsum : ∑ j, (g j.succ : ℂ) * ((r j : ℂ) * u) = (∑ j, (g j.succ : ℂ) * (r j : ℂ)) * u := by
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [hsum] at hZg
  push_cast
  field_simp
  linear_combination hZg

end AddMonoidHom
