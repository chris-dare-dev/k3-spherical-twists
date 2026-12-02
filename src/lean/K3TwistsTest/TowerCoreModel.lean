/-
Copyright (c) 2026 Chris Dare. All rights reserved.
Released under the MIT license.
-/
import K3Twists.RepresentationTheory.Quiver.Kronecker.TowerCore

/-!
# The core of a tower on a model relation

The relation "`(a, b]` contains `(1, 3]`" on the intervals of `{0, …, 4}` satisfies the hypotheses
of `Quiver.Kronecker.DoubledRep.exists_unique_core_of_flag`, and its core is `(1, 3]`. The relation
"`(a, b]` contains `(0, 2]` or `(1, 3]`", with two overlapping minimal intervals, is monotone and
satisfies every other hypothesis, but not the flag exclusion: that is the case the classes of
`Quiver.Kronecker.DoubledRep.ShortExact.false_of_flag` rule out.
-/

open Quiver.Kronecker

/-- The core of the model relation is `(1, 3]`. -/
example : ∃! q : ℕ × ℕ, q.1 + 1 < q.2 ∧ q.2 ≤ 4 ∧
    ∀ a b, b ≤ 4 → ((a < b ∧ a ≤ 1 ∧ 3 ≤ b) ↔ a ≤ q.1 ∧ q.2 ≤ b) :=
  DoubledRep.exists_unique_core_of_flag (fun a b ↦ a < b ∧ a ≤ 1 ∧ 3 ≤ b) (fun _ _ h ↦ h.1)
    (fun _ _ _ _ _ _ _ h ↦ ⟨by omega, by omega, by omega⟩) (by decide) (fun _ h ↦ by omega)
    (fun _ _ h₁ h₂ ↦ by omega) (fun _ _ _ _ _ _ _ _ _ ↦ by omega)

/-- With two overlapping minimal intervals `(0, 2]` and `(1, 3]` in `{0, …, 3}`, the flag
`(0, 1] ⊂ (0, 2]` has `(0, 1]` and `(1, 2]` rigid but `(0, 2]` and `(1, 3]` not. -/
example : let NR : ℕ → ℕ → Prop := fun a b ↦ a < b ∧ ((a ≤ 0 ∧ 2 ≤ b) ∨ (a ≤ 1 ∧ 3 ≤ b))
    ¬NR 0 1 ∧ NR 0 2 ∧ NR 1 3 ∧ ¬NR 1 2 := by
  decide
