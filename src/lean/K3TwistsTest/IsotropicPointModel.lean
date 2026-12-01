/-
Copyright (c) 2026 Chris Dare. All rights reserved.
Released under the MIT license.
-/
import K3Twists.RepresentationTheory.Quiver.Kronecker.IsotropicPoint

/-!
# Points of a pairing-two wall on explicit representations

With two arrows over `ℚ`:

* `lineRep 0 (1, 0)` is stable on the side where vertex `1` has the larger phase and not on the
  other side;
* `lineRep 0 (1, 0)` and `lineRep 0 (2, 0)` are the same point, and `lineRep 0 (1, 0)` and
  `lineRep 0 (0, 1)` are different points.
-/

open Module Quiver.Kronecker

example : (DoubledRep.wallSlope ℚ (DoubledRep.lineRep (0 : Fin 2 → ℚ) ![1, 0])).IsStable ⊥ ⊤ :=
  DoubledRep.lineRep_isStable_iff.2 fun h ↦ by simpa using congrFun h 0

example : ¬(DoubledRep.wallSlope ℚ (DoubledRep.lineRep (0 : Fin 2 → ℚ) ![1, 0])).neg.IsStable ⊥ ⊤ :=
  fun h ↦ DoubledRep.lineRep_isStable_neg_iff.1 h rfl

example : Nonempty (DoubledRep.Iso (DoubledRep.lineRep (0 : Fin 2 → ℚ) ![1, 0])
    (DoubledRep.lineRep (0 : Fin 2 → ℚ) ![2, 0])) :=
  DoubledRep.nonempty_iso_lineRep_zero_iff.2 ⟨2, two_ne_zero, by ext i; fin_cases i <;> simp⟩

example : IsEmpty (DoubledRep.Iso (DoubledRep.lineRep (0 : Fin 2 → ℚ) ![1, 0])
    (DoubledRep.lineRep (0 : Fin 2 → ℚ) ![0, 1])) := by
  refine ⟨fun u ↦ ?_⟩
  obtain ⟨c, -, hc⟩ := DoubledRep.nonempty_iso_lineRep_zero_iff.1 ⟨u⟩
  simpa using congrFun hc 1
