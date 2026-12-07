/-
Copyright (c) 2026 Chris Dare. All rights reserved.
Released under the MIT license.
-/
import Mathlib.CategoryTheory.Linear.Basic
import Mathlib.CategoryTheory.Shift.Basic

/-!
# Maps to and from a spherical object kill its top class

Let `k` be a field and `C` a `k`-linear category with a shift by `ℤ`. A spherical object `S`
(`Hom^*(S, S) = k ⊕ k[-2]`) comes with perfect pairings

  `Hom(S⟦p⟧, E) × Hom(E, S⟦p + 2⟧) → Hom(S⟦p⟧, S⟦p + 2⟧) ≅ Hom²(S, S)`

for every object `E` and every `p`. Write `u_p : S⟦p⟧ → S⟦p + 2⟧` for a top class. If no shift
`S⟦p⟧` is a direct summand of `E` (there is no pair `ι : S⟦p⟧ → E`, `π : E → S⟦p⟧` with
`ι ≫ π = 𝟙`), then

  `a ≫ u_p = 0` for every `a : E → S⟦p⟧`, and `u_p ≫ b = 0` for every `b : S⟦p + 2⟧ → E`
  (`comp_top_eq_zero_of_not_isShiftSummand`, `top_comp_eq_zero_of_not_isShiftSummand`,
  `comp_top_eq_zero_and_top_comp_eq_zero`).

The proof uses only two properties of `S`, taken as hypotheses: every endomorphism of `S⟦p⟧` is
a scalar multiple of the identity, and the pairing is nondegenerate on the side that is used.
In particular `u_p` can be any map `S⟦p⟧ → S⟦p + 2⟧`. The pairings are stated for all shifts
`S⟦p⟧` at once, which for an autoequivalence `⟦1⟧` is the same as stating them for `S`.
-/

open CategoryTheory

namespace CategoryTheory

variable {k : Type*} [Field k] {C : Type*} [Category C] [Preadditive C] [Linear k C]
  [HasShift C ℤ]

/-- `S⟦p⟧` is a direct summand of `E`: there is a pair `ι : S⟦p⟧ → E`, `π : E → S⟦p⟧` with
`ι ≫ π = 𝟙`. -/
def IsShiftSummand (S E : C) (p : ℤ) : Prop :=
  ∃ (ι : S⟦p⟧ ⟶ E) (π : E ⟶ S⟦p⟧), ι ≫ π = 𝟙 _

variable (k)

/-- If `y ≫ a` is a nonzero scalar multiple of the identity of `S⟦p⟧`, then `S⟦p⟧` is a summand
of `E`. -/
lemma isShiftSummand_of_comp_eq_smul {S E : C} {p : ℤ} {y : S⟦p⟧ ⟶ E} {a : E ⟶ S⟦p⟧} {c : k}
    (hc : c ≠ 0) (h : y ≫ a = c • 𝟙 _) : IsShiftSummand S E p :=
  ⟨c⁻¹ • y, a, by rw [Linear.smul_comp, h, smul_smul, inv_mul_cancel₀ hc, one_smul]⟩

/-- **A map to a spherical object kills its top class.** Let every endomorphism of `S⟦p⟧` be a
scalar multiple of the identity, and the pairing `Hom(S⟦p⟧, E) × Hom(E, S⟦p+2⟧) → Hom(S⟦p⟧,
S⟦p+2⟧)` be nondegenerate on the right. If `S⟦p⟧` is not a summand of `E`, then `a ≫ u = 0`
for every `a : E → S⟦p⟧` and every `u : S⟦p⟧ → S⟦p + 2⟧`. -/
theorem comp_top_eq_zero_of_not_isShiftSummand {S E : C} {p : ℤ}
    (hend : ∀ f : S⟦p⟧ ⟶ S⟦p⟧, ∃ c : k, f = c • 𝟙 _)
    (hpair : ∀ x : E ⟶ S⟦p + 2⟧, x ≠ 0 → ∃ y : S⟦p⟧ ⟶ E, y ≫ x ≠ 0)
    (hE : ¬ IsShiftSummand S E p) (a : E ⟶ S⟦p⟧) (u : S⟦p⟧ ⟶ S⟦p + 2⟧) : a ≫ u = 0 := by
  by_contra hx
  obtain ⟨y, hy⟩ := hpair _ hx
  obtain ⟨c, hc⟩ := hend (y ≫ a)
  rcases eq_or_ne c 0 with rfl | hc0
  · rw [zero_smul] at hc
    exact hy (by rw [← Category.assoc, hc, Limits.zero_comp])
  · exact hE (isShiftSummand_of_comp_eq_smul k hc0 hc)

/-- **A map from a spherical object kills its top class.** Let every endomorphism of `S⟦p + 2⟧`
be a scalar multiple of the identity, and the pairing be nondegenerate on the left. If
`S⟦p + 2⟧` is not a summand of `E`, then `u ≫ b = 0` for every `b : S⟦p + 2⟧ → E` and every
`u : S⟦p⟧ → S⟦p + 2⟧`. -/
theorem top_comp_eq_zero_of_not_isShiftSummand {S E : C} {p : ℤ}
    (hend : ∀ f : S⟦p + 2⟧ ⟶ S⟦p + 2⟧, ∃ c : k, f = c • 𝟙 _)
    (hpair : ∀ x : S⟦p⟧ ⟶ E, x ≠ 0 → ∃ y : E ⟶ S⟦p + 2⟧, x ≫ y ≠ 0)
    (hE : ¬ IsShiftSummand S E (p + 2)) (b : S⟦p + 2⟧ ⟶ E) (u : S⟦p⟧ ⟶ S⟦p + 2⟧) :
    u ≫ b = 0 := by
  by_contra hx
  obtain ⟨y, hy⟩ := hpair _ hx
  obtain ⟨c, hc⟩ := hend (b ≫ y)
  rcases eq_or_ne c 0 with rfl | hc0
  · rw [zero_smul] at hc
    exact hy (by rw [Category.assoc, hc, Limits.comp_zero])
  · exact hE (isShiftSummand_of_comp_eq_smul k hc0 hc)

/-- **No shifted summand, both sides.** For an object `S` with scalar endomorphisms of every
shift and perfect pairings `Hom(S⟦p⟧, E) × Hom(E, S⟦p+2⟧) → Hom(S⟦p⟧, S⟦p+2⟧)`, and an object `E`
with no shift of `S` as a direct summand, every composite `E → S⟦p⟧ → S⟦p + 2⟧` and every
composite `S⟦p⟧ → S⟦p + 2⟧ → E` through a map `S⟦p⟧ → S⟦p+2⟧` vanishes. -/
theorem comp_top_eq_zero_and_top_comp_eq_zero {S E : C}
    (hend : ∀ (p : ℤ) (f : S⟦p⟧ ⟶ S⟦p⟧), ∃ c : k, f = c • 𝟙 _)
    (hpairR : ∀ (p : ℤ) (x : E ⟶ S⟦p + 2⟧), x ≠ 0 → ∃ y : S⟦p⟧ ⟶ E, y ≫ x ≠ 0)
    (hpairL : ∀ (p : ℤ) (x : S⟦p⟧ ⟶ E), x ≠ 0 → ∃ y : E ⟶ S⟦p + 2⟧, x ≫ y ≠ 0)
    (hE : ∀ p, ¬ IsShiftSummand S E p) (p : ℤ) (u : S⟦p⟧ ⟶ S⟦p + 2⟧) :
    (∀ a : E ⟶ S⟦p⟧, a ≫ u = 0) ∧ ∀ b : S⟦p + 2⟧ ⟶ E, u ≫ b = 0 :=
  ⟨fun a => comp_top_eq_zero_of_not_isShiftSummand k (hend p) (hpairR p) (hE p) a u,
    fun b => top_comp_eq_zero_of_not_isShiftSummand k (hend (p + 2)) (hpairL p) (hE (p + 2)) b u⟩

end CategoryTheory
