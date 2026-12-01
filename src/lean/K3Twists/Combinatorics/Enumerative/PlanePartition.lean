/-
Copyright (c) 2026 Chris Dare. All rights reserved.
Released under the MIT license.
-/
import Mathlib.Order.UpperLower.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Card
import Mathlib.SetTheory.Cardinal.Finite

/-!
# A verified enumerator of plane partitions

A plane partition of `n` is a finite lower set of `ℕ³` with `n` elements (a stack of `n` unit
cubes in a corner, each resting on the floor, the walls or other cubes). This file enumerates
them: `planePartitions n` is built from `planePartitions (n - 1)` by adding one cube at an
addable corner, and `mem_planePartitions` shows that it is exactly the set of lower sets of
`ℕ³` with `n` elements. The enumerator is computable, so its cardinalities can be evaluated by
`decide`: they are `1, 1, 3, 6, 13, 24, 48` for `n ≤ 6` (`card_planePartitions_le_six`).

MacMahon's generating function `∑ₙ pp(n) xⁿ = ∏_{m ≥ 1} (1 - x^m)^{-m}` (MacMahon,
*Combinatory Analysis*, vol. 2, 1916) is cited, not formalized; the framed multiplier of the
Jordan quiver checks it in low degree (`Combinatorics/DT/Jordan.lean`).

## Main definitions

* `PlanePartition.planePartitions n`: the plane partitions of `n`, as a finset of finsets.
* `PlanePartition.count n`: their number.

## Main results

* `PlanePartition.mem_planePartitions`: `s ∈ planePartitions n` iff `s` is a lower set with `n`
  elements.
* `PlanePartition.count_eq_natCard`: `count n` is the number of lower sets of `ℕ³` with `n`
  elements.
* `PlanePartition.card_planePartitions_le_six`: the values for `n ≤ 6`.
-/

namespace PlanePartition

/-- A lattice point of `ℕ³`, with the product order. -/
abbrev Point := ℕ × ℕ × ℕ

/-- The point one step up in the first coordinate. -/
def up₁ (x : Point) : Point := (x.1 + 1, x.2.1, x.2.2)

/-- The point one step up in the second coordinate. -/
def up₂ (x : Point) : Point := (x.1, x.2.1 + 1, x.2.2)

/-- The point one step up in the third coordinate. -/
def up₃ (x : Point) : Point := (x.1, x.2.1, x.2.2 + 1)

/-- The points where a cube might be added to `s`: the origin and the points one step above a
point of `s`. -/
def candidates (s : Finset Point) : Finset Point :=
  insert (0, 0, 0) (s.image up₁ ∪ s.image up₂ ∪ s.image up₃)

/-- `x` is an addable corner of `s`: it is not in `s`, and each of its lower neighbours is. -/
def Addable (s : Finset Point) (x : Point) : Prop :=
  x ∉ s ∧ (0 < x.1 → (x.1 - 1, x.2.1, x.2.2) ∈ s) ∧ (0 < x.2.1 → (x.1, x.2.1 - 1, x.2.2) ∈ s) ∧
    (0 < x.2.2 → (x.1, x.2.1, x.2.2 - 1) ∈ s)

instance (s : Finset Point) : DecidablePred (Addable s) := fun _ => by
  unfold Addable; infer_instance

/-- **The plane partitions of `n`**, by adding one cube at an addable corner. -/
def planePartitions : ℕ → Finset (Finset Point)
  | 0 => {∅}
  | n + 1 => (planePartitions n).biUnion fun s =>
      ((candidates s).filter (Addable s)).image (insert · s)

/-- The number of plane partitions of `n`. -/
def count (n : ℕ) : ℕ := (planePartitions n).card

/-- Adding an addable corner to a lower set gives a lower set. -/
theorem isLowerSet_insert {s : Finset Point} (hs : IsLowerSet (s : Set Point)) {x : Point}
    (hx : Addable s x) : IsLowerSet ((insert x s : Finset Point) : Set Point) := by
  obtain ⟨-, h₁, h₂, h₃⟩ := hx
  intro z y hyz hz
  simp only [Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe] at hz ⊢
  rcases hz with rfl | hz
  · by_cases hy : y = z
    · exact Or.inl hy
    · right
      obtain ⟨⟨a, b, c⟩, ⟨a', b', c'⟩⟩ := (⟨y, z⟩ : Point × Point)
      obtain ⟨y₁, y₂, y₃⟩ := y
      obtain ⟨z₁, z₂, z₃⟩ := z
      have hle : y₁ ≤ z₁ ∧ y₂ ≤ z₂ ∧ y₃ ≤ z₃ := by
        simpa [Prod.le_def] using hyz
      simp only at h₁ h₂ h₃
      by_cases e₁ : y₁ = z₁
      · by_cases e₂ : y₂ = z₂
        · have e₃ : y₃ < z₃ := lt_of_le_of_ne hle.2.2 fun h => hy (by rw [e₁, e₂, h])
          exact hs (by simp [Prod.le_def]; omega) (h₃ (by omega))
        · exact hs (by simp [Prod.le_def]; omega) (h₂ (by omega))
      · exact hs (by simp [Prod.le_def]; omega) (h₁ (by omega))
  · exact Or.inr (hs hyz hz)

/-- The sum of the coordinates. -/
def weight (x : Point) : ℕ := x.1 + x.2.1 + x.2.2

theorem eq_of_le_of_weight_le {x y : Point} (h : x ≤ y) (hw : weight y ≤ weight x) : x = y := by
  obtain ⟨x₁, x₂, x₃⟩ := x
  obtain ⟨y₁, y₂, y₃⟩ := y
  simp only [Prod.le_def, weight] at h hw
  simp only [Prod.mk.injEq]
  omega

/-- Removing a point of maximal weight from a lower set gives a lower set to which the point is
addable, and the point is a candidate. -/
theorem erase_of_max {s : Finset Point} (hs : IsLowerSet (s : Set Point)) {x : Point}
    (hx : x ∈ s) (hmax : ∀ y ∈ s, weight y ≤ weight x) :
    IsLowerSet (s.erase x : Set Point) ∧ Addable (s.erase x) x ∧ x ∈ candidates (s.erase x) := by
  have hlow : ∀ y : Point, y ≤ x → y ≠ x → y ∈ s.erase x := fun y hy hne =>
    Finset.mem_erase.2 ⟨hne, hs hy hx⟩
  obtain ⟨x₁, x₂, x₃⟩ := x
  refine ⟨?_, ⟨by simp, fun h => hlow _ (by simp [Prod.le_def]) (by simp at h ⊢; omega),
    fun h => hlow _ (by simp [Prod.le_def]) (by simp at h ⊢; omega),
    fun h => hlow _ (by simp [Prod.le_def]) (by simp at h ⊢; omega)⟩, ?_⟩
  · intro z y hyz hz
    simp only [Finset.coe_erase, Set.mem_sdiff, Finset.mem_coe, Set.mem_singleton_iff] at hz ⊢
    refine ⟨hs hyz hz.1, fun hyx => hz.2 ?_⟩
    subst hyx
    exact (eq_of_le_of_weight_le hyz (hmax z hz.1)).symm
  · simp only [candidates, Finset.mem_insert, Finset.mem_union, Finset.mem_image]
    rcases Nat.eq_zero_or_pos x₁ with h₁ | h₁
    · rcases Nat.eq_zero_or_pos x₂ with h₂ | h₂
      · rcases Nat.eq_zero_or_pos x₃ with h₃ | h₃
        · exact Or.inl (by rw [h₁, h₂, h₃])
        · refine Or.inr (Or.inr ⟨(x₁, x₂, x₃ - 1), hlow _ (by simp [Prod.le_def])
            (by simp; omega), by simp [up₃]; omega⟩)
      · refine Or.inr (Or.inl (Or.inr ⟨(x₁, x₂ - 1, x₃), hlow _ (by simp [Prod.le_def])
          (by simp; omega), by simp [up₂]; omega⟩))
    · refine Or.inr (Or.inl (Or.inl ⟨(x₁ - 1, x₂, x₃), hlow _ (by simp [Prod.le_def])
        (by simp; omega), by simp [up₁]; omega⟩))

/-- **The enumerator is correct**: `planePartitions n` is the set of lower sets of `ℕ³` with `n`
elements. -/
theorem mem_planePartitions {n : ℕ} {s : Finset Point} :
    s ∈ planePartitions n ↔ IsLowerSet (s : Set Point) ∧ s.card = n := by
  induction n generalizing s with
  | zero =>
    simp only [planePartitions, Finset.mem_singleton, Finset.card_eq_zero]
    exact ⟨fun h => ⟨by simp [h, isLowerSet_empty], h⟩, fun h => h.2⟩
  | succ n ih =>
    simp only [planePartitions, Finset.mem_biUnion, Finset.mem_image, Finset.mem_filter]
    constructor
    · rintro ⟨t, ht, x, ⟨-, hx⟩, rfl⟩
      obtain ⟨htl, htc⟩ := ih.1 ht
      exact ⟨isLowerSet_insert htl hx, by rw [Finset.card_insert_of_notMem hx.1, htc]⟩
    · rintro ⟨hs, hc⟩
      have hne : s.Nonempty := Finset.card_pos.1 (by omega)
      obtain ⟨x, hx, hmax⟩ := Finset.exists_max_image s weight hne
      obtain ⟨hl, hadd, hcand⟩ := erase_of_max hs hx hmax
      refine ⟨s.erase x, ih.2 ⟨hl, by rw [Finset.card_erase_of_mem hx, hc]; rfl⟩, x,
        ⟨hcand, hadd⟩, Finset.insert_erase hx⟩

/-- `count n` is the number of lower sets of `ℕ³` with `n` elements. -/
theorem count_eq_natCard (n : ℕ) :
    count n = Nat.card {s : Finset Point // IsLowerSet (s : Set Point) ∧ s.card = n} := by
  have : Fintype {s : Finset Point // IsLowerSet (s : Set Point) ∧ s.card = n} :=
    Fintype.subtype (planePartitions n) fun _ => mem_planePartitions
  rw [Nat.card_eq_fintype_card, Fintype.card_of_subtype (planePartitions n)
    fun _ => mem_planePartitions]
  rfl

/-- **The numbers of plane partitions of `0, …, 6`**: `1, 1, 3, 6, 13, 24, 48`. -/
theorem card_planePartitions_le_six :
    (List.range 7).map count = [1, 1, 3, 6, 13, 24, 48] := by
  decide +kernel

end PlanePartition
