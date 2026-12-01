/-
Copyright (c) 2026 Chris Dare. All rights reserved.
Released under the MIT license.
-/
import K3Twists.Combinatorics.DT.Jordan
import K3Twists.Combinatorics.DT.RootIndicator
import K3Twists.Combinatorics.DT.RowSeries
import K3Twists.RingTheory.Polynomial.ContactOrder
import K3Twists.RepresentationTheory.Quiver.Preprojective.Tripled
import K3Twists.CategoryTheory.Triangulated.TStructure.PrefixTower
import K3Twists.CategoryTheory.Triangulated.StabilityCondition.MassDefect

/-!
# Models of the framed counts at walls

* **`A₂` has finite type** (`isFiniteType_extA_two`): its root form `-2x² - 2y² + 2xy` is
  negative definite, so the root-indicator hypothesis is met; the pair `e₀ + e₁` has norm `-2`.
* **Two length-two schemes** (`contactOrder_zero`, `contactOrder_s`): on a curve `C = (v)`, the
  quotients by `(u², v)` and `(u, v²)` give `v ↦ 0` and `v ↦ s` in `k[s]/(s²)`, with contact
  orders `2` and `1`, so the indicators `(1, 1)` and `(1, 0)`.
* **The first row series** (`rowSeries_one_one`): at `k = 1`, `m = 1` the double row of the deep
  simple is empty, and at `m = 2` it has coefficient `2`.
* **The Jordan quiver at `χ = 2`** (`coeff_Z_jordan_sq`): `Z_1²` has `y`-coefficient `-2`.
* **The zero representation** of a double is a critical point of the potential with zero loops.
* **`H⁰` of the heart of a slicing** satisfies the prefix-tower lemma (`heart_shortExact`).

Built by `lake test`.
-/

namespace K3TwistsTest.FramedCountsModel

open CoxeterMatrix Quiver MvPowerSeries MvPowerSeries.FramedMultiplier

/-! ### `A₂` -/

theorem rootForm_extA_two (v : Fin 2 → ℤ) :
    rootForm (extA 2) v v = -2 * v 0 ^ 2 - 2 * v 1 ^ 2 + 2 * v 0 * v 1 := by
  rw [rootForm_apply_self]
  simp [Matrix.mulVec, dotProduct, rootMatrix, Fin.sum_univ_two, extA]
  ring

theorem isFiniteType_extA_two : IsFiniteType (extA 2) := by
  intro v hv
  rw [rootForm_extA_two]
  have : v 0 ≠ 0 ∨ v 1 ≠ 0 := by
    by_contra h
    push Not at h
    exact hv (funext fun i => by fin_cases i <;> simp [h.1, h.2])
  rcases this with h | h
  · have := pow_pos (abs_pos.2 h) 2
    nlinarith [sq_nonneg (v 0 - v 1), sq_abs (v 0)]
  · have := pow_pos (abs_pos.2 h) 2
    nlinarith [sq_nonneg (v 0 - v 1), sq_abs (v 1)]

example : rootForm (extA 2) (stdRoot 0 + stdRoot 1) (stdRoot 0 + stdRoot 1) = -2 :=
  (rootForm_pair_eq_neg_two_iff (extA_symm 2) (by decide)).2 (by decide)

/-! ### Contact orders -/

theorem contactOrder_zero : Polynomial.Truncated.contactOrder (0 : Polynomial.Truncated ℚ 2) = 2 :=
  Polynomial.Truncated.contactOrder_eq le_rfl 1
    (by rw [Units.val_one, mul_one, Polynomial.Truncated.s_pow_self])

theorem contactOrder_s :
    Polynomial.Truncated.contactOrder (Polynomial.Truncated.s : Polynomial.Truncated ℚ 2) = 1 :=
  Polynomial.Truncated.contactOrder_eq (by norm_num) 1 (by simp)

/-! ### Row series -/

theorem rowSeries_one_one :
    RowSeries.rowSeries 1 1 (RowSeries.c + 2 • RowSeries.b) = 0 ∧
      RowSeries.rowSeries 1 2 (RowSeries.c + 2 • RowSeries.b) = 2 := by
  rw [RowSeries.rowSeries_apply_second le_rfl le_rfl,
    RowSeries.rowSeries_apply_second le_rfl (by norm_num)]
  norm_num

/-! ### The Jordan quiver -/

theorem coeff_Z_jordan_sq :
    coeff (mk1 1) (Z (R := ℤ) (σ := Unit) 1 (fun _ => -(2 : ℕ))) = -2 := by
  rw [coeff_Z_one, framedS, coeff_S_single]
  simp [pair_mk1]

/-! ### The tripled quiver -/

example {k I : Type*} [Field k] [Fintype I] [DecidableEq I] {Q : I → I → Type*}
    [∀ i j, Fintype (Q i j)] [∀ i j, DecidableEq (Q i j)] {V : I → Type*}
    [∀ i, AddCommGroup (V i)] [∀ i, Module k (V i)] [∀ i, FiniteDimensional k (V i)]
    (M' : Preprojective.DoubledRep k Q V) (t' : ∀ i, Module.End k (V i)) :
    (Preprojective.DoubledRep.zero : Preprojective.DoubledRep k Q V).potentialDeriv 0 M' t' = 0 :=
  ((Preprojective.DoubledRep.zero).potentialDeriv_eq_zero_iff 0).2
    ⟨fun i => by simp [Preprojective.DoubledRep.relation, Preprojective.DoubledRep.zero],
      fun i j a => by simp [Preprojective.DoubledRep.zero]⟩ M' t'

/-! ### `H⁰` of a heart -/

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
  CategoryTheory.Triangulated

/-- The prefix-tower lemma applies to the cohomology `H⁰_a` of the heart of a slicing. -/
theorem heart_shortExact {C : Type*} [Category C] [HasZeroObject C] [HasShift C ℤ]
    [Preadditive C] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]
    [IsTriangulated C] (s : Slicing C) (a : ℝ) {T : Triangle C} (hT : T ∈ distTriang C) {g : ℤ}
    (hN : ∀ j < g, IsZero (((s.heartHomology C a).shift j).obj T.obj₃))
    (hX : ∀ j > g, IsZero (((s.heartHomology C a).shift j).obj T.obj₁)) :
    (ShortComplex.mk _ _ ((s.heartHomology C a).homologySequence_comp T hT g)).ShortExact :=
  (s.heartHomology C a).shortExact_shift hT hN hX

end K3TwistsTest.FramedCountsModel
