/-
Copyright (c) 2026 Chris Dare. All rights reserved.
Released under the MIT license.
-/
import K3Twists.CategoryTheory.Triangulated.HomSplitting
import K3Twists.CategoryTheory.Triangulated.SerreFunctor.StableExt
import K3Twists.CategoryTheory.Triangulated.StabilityCondition.Weak.Foundation.Slicing.DivisibilityObstruction
import K3Twists.LinearAlgebra.Lattice.Mukai.HalfTurnAbs

/-!
# Ext between spherical objects one hole apart

Let `S₁`, `S₂` be spherical objects of a K3 surface `X` with `Pic X = ℤH`, marked by punctures of
the cover of the punctured half-plane, and let the geodesic between their punctures have one bend,
at the puncture of a spherical object `B`, turning by a sweep in `(nπ, (n + 1)π)`. Then
`Ext*(S₁, S₂)` is nonzero in at least two degrees. This file proves that statement over the two
geometric inputs it needs, as the fields of `Triangulated.OneBendHypotheses`.

## The inputs

At a stability condition `σ` on the first segment of the geodesic, close to the puncture of `B`:

* **the visibility interface near the puncture**: `S₁` and `B` are `σ`-stable of phases `α` and
  `β` with `α - β = m ∈ ℤ`, and `S₁ ≇ B⟦m⟧`;
* **the tower next to the hole**: `S₂` has a filtration with factors
  `X₀, …, X_{n-1}, Z`, where `X_j ≅ (B^{⊕ g})⟦r - j⟧` and `Z` is semistable of a phase strictly
  between `φ(X_{n-1}) - 1` and `φ(X_{n-1})`. Here `g = dim Ext*(B, S₂)`, which sits in the one
  degree `-r`, and `Z` is `S₂` turned back by `n` half-turns about the puncture of `B`.

## The splitting

`OneBendHypotheses.finrank_hom_eq`: with `p = m + 1 - r` and `g₁ = dim Hom(S₁, B⟦m + 1⟧)`,

  `dim Hom(S₁, S₂⟦i⟧) = [p ≤ i < p + n] g₁ g + dim Hom(S₁, Z⟦i⟧)` for every `i`,

and `Hom(S₁, Z⟦i⟧) = 0` for `i ∉ {p + n - 1, p + n}` (`OneBendHypotheses.hom_last_eq_zero`). The
strings contribute one block `k^{g₁ g}` in each degree `p, …, p + n - 1`: `Ext*(S₁, B)` sits in the
one degree `m + 1` by concentration for two stable objects with integral phase difference
(`SerreFunctor.SerreFunctorData.finrank_hom_shift_eq_zero_of_isStable`). `Z` contributes only in
the degrees `p + n - 1` and `p + n`, by its phase and Serre duality. No connecting map can be
nonzero, because the degrees of the factors increase along the tower
(`Triangulated.PostnikovTower.finrank_hom_eq_sum_of_degrees`).

## Two degrees

`OneBendHypotheses.finrank_ne_zero`: in Picard rank one, with `χ(E, F) = -⟨v(E), v(F)⟩` for all
objects (Mukai's Riemann–Roch) and spherical `S₁`, `B`, `S₂`, both `Ext^p(S₁, S₂)` and
`Ext^{p + 1}(S₁, S₂)` are nonzero. For `n ≥ 2` both degrees carry a block `k^{g₁ g}`. For `n = 1`
the dimensions are `g₁ g + x` and `y` with `x`, `y` the dimensions of `Ext*(S₁, Z)`, and
`y ≠ 0` because the half-turn identity
`|χ(S₁, S₂)| = g₁ g - |χ(S₁, Z)|` (`Triangulated.abs_euler_eq_of_halfTurn`, from
`MukaiVector.abs_pairing_reflect`) leaves no room for `y = 0` (`Int.not_concentrated_of_halfTurn`).
The class of `Z` is not used: the Euler number `χ(S₁, Z) = ±(x - y)` is read off the splitting.

## Status of the inputs

Both inputs are fields. The tower next to a hole is a lemma of the notes behind this library,
derived there from the triangles of twist powers and the visibility theorem; **it has no published
proof and no human review.** The visibility interface is the statement that two punctures that see
each other carry spheres stable at a common point with integral phase difference; **it also has no
published proof and no human review**, and the interface
`AlgebraicGeometry.K3.PicardRankOne.VisibilityHypotheses` has no Ext groups to state it in. The
case of a straight bend (sweep in `πℤ`), where `S₂` is a twist power of a shift of `S₁`, needs
spherical twist functors, which Mathlib does not have, and is not stated.

## Real objects

`OneBendHypotheses` has no instance from real objects: the missing input is the 2-Calabi–Yau
category `D^b(X)` with its stability conditions and twist functors. The consistency model
`K3TwistsTest/OneBendModel.lean` builds the structure from any two stable objects with integral
phase difference, with `S₂ = 0`.

## Tags

spherical object, Ext groups, stability condition, half-turn, Postnikov tower, Picard rank one
-/

noncomputable section

universe w v u

open CategoryTheory Limits Module Pretriangulated

namespace CategoryTheory.Triangulated

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [HasZeroObject C] [HasShift C ℤ]
  [Preadditive C] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] [Linear k C]
  [∀ n : ℤ, (shiftFunctor C n).Linear k] [SerreFunctor.HomFinite k C]

/-! ### The half-turn hypothesis -/

omit [HasZeroObject C] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]
  [∀ n : ℤ, (shiftFunctor C n).Linear k] [SerreFunctor.HomFinite k C] in
/-- **The half-turn hypothesis of the separated-degree count.** Let `S₁`, `S₂`, `Z` be objects whose
Euler numbers are minus the Mukai pairings of roots, `χ(S₁, S₂) = -⟨v₁, v₂⟩` and
`|χ(S₁, Z)| = |⟨v₁, s_u(v₂)⟩|`, where `s_u` is the reflection in a root `u` (the class of the twist
`T_U Z'` of an object of class `v₂`). Then `|χ(S₁, S₂)| = |⟨v₁, u⟩| |⟨u, v₂⟩| - |χ(S₁, Z)|`: the
identity that `Int.not_concentrated_of_halfTurn` takes as its hypothesis, with
`G = |⟨v₁, u⟩| |⟨u, v₂⟩|`. -/
theorem abs_euler_eq_of_halfTurn {d : ℤ} (hd : 0 < d) {S₁ S₂ Z : C}
    {v₁ u v₂ : MukaiVector ℤ} (h₁ : MukaiVector.IsRoot d v₁) (hu : MukaiVector.IsRoot d u)
    (h₂ : MukaiVector.IsRoot d v₂) (h₁₂ : euler k S₁ S₂ = -MukaiVector.pairing d v₁ v₂)
    (h₁Z : |euler k S₁ Z| =
      |MukaiVector.pairing d v₁ (BilinearForm.reflect (MukaiVector.mukaiForm d) u v₂)|) :
    |euler k S₁ S₂| =
      |MukaiVector.pairing d v₁ u| * |MukaiVector.pairing d u v₂| - |euler k S₁ Z| := by
  rw [h₁Z, MukaiVector.abs_pairing_reflect hd h₁ hu h₂, h₁₂, abs_neg]
  ring

/-! ### Hom into a shifted sum of copies -/

omit [HasZeroObject C] [Pretriangulated C] [∀ n : ℤ, (shiftFunctor C n).Linear k] in
/-- `dim Hom(S, ((B^{⊕ g})⟦q⟧)⟦i⟧) = g · dim Hom(S, B⟦q + i⟧)`. -/
theorem finrank_hom_biproduct_shift (S B : C) (g : ℕ) (q i : ℤ) [HasBiproduct fun _ : Fin g ↦ B]
    [HasBiproduct fun _ : Fin g ↦ B⟦q + i⟧] :
    finrank k (S ⟶ ((⨁ fun _ : Fin g ↦ B)⟦q⟧)⟦i⟧) = g * finrank k (S ⟶ B⟦q + i⟧) := by
  have e : ((⨁ fun _ : Fin g ↦ B)⟦q⟧)⟦i⟧ ≅ ⨁ fun _ : Fin g ↦ B⟦q + i⟧ :=
    (shiftFunctorAdd' C q i (q + i) rfl).symm.app _ ≪≫
      (shiftFunctor C (q + i)).mapBiproduct fun _ : Fin g ↦ B
  rw [(Linear.homCongr k (Iso.refl S) e).finrank_eq,
    (Linear.biproductHomLinearEquiv k (fun _ : Fin g ↦ B⟦q + i⟧) S).finrank_eq,
    Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]

/-! ### The inputs -/

variable [IsTriangulated C] {Λ : Type*} [AddCommGroup Λ] {v : K₀ C →+ Λ}

variable (k) in
/-- **One bend.** The inputs of the theorem on `Ext*(S₁, S₂)` for two spherical objects whose
geodesic has one bend, at the puncture of a spherical object `B`, with a sweep in
`(nπ, (n + 1)π)`: the visibility interface near that puncture and the tower of `S₂` next to its
hole, at a stability condition `σ` on the first segment of the geodesic, close to the puncture. -/
structure OneBendHypotheses (D : SerreFunctor.SerreFunctorData k C)
    (σ : PreStabilityCondition.WithClassMap C v) (S₁ S₂ : C) where
  /-- The spherical object at the bend. -/
  B : C
  /-- The number of half-turns of the sweep beyond the first: the sweep lies in
  `(nπ, (n + 1)π)`. -/
  n : ℕ
  one_le_n : 1 ≤ n
  /-- `S S₁ ≅ S₁⟦2⟧`: the Serre functor of the 2-Calabi–Yau category `D^b(X)`. -/
  serre : D.S.obj S₁ ≅ S₁⟦(2 : ℤ)⟧
  /-- The phase of `S₁` at `σ`. -/
  α : ℝ
  /-- The phase of `B` at `σ`. -/
  β : ℝ
  /-- The phase difference of `S₁` and `B`. -/
  m : ℤ
  /-- **The visibility interface near the puncture of `B`.** `S₁` sees the puncture of `B` along
  the first segment, `σ` lies on that segment close to the puncture, and there `S₁` and `B` are
  stable with integral phase difference `α - β = m`, and `S₁ ≇ B⟦m⟧`. Two punctures that see
  each other carry spheres stable at a common point of the segment between them, aligned there.
  **This statement has no published proof and no human review.** Stability of a sphere along an
  unobstructed segment to its puncture is the lemma "Visibility on the cover"
  (`AlgebraicGeometry.K3.PicardRankOne.VisibilityHypotheses`); the alignment at a common point is
  not part of that interface, which has no Ext groups. -/
  stable_left : σ.slicing.IsStable α S₁
  stable_bend : σ.slicing.IsStable β B
  phase_sub : α - β = m
  not_iso : IsEmpty (S₁ ≅ B⟦m⟧)
  /-- The multiplicity of the strings: `g = dim Ext*(B, S₂) = |⟨v(B), v(S₂)⟩|`. -/
  g : ℕ
  /-- The shift of the first string: `Ext*(B, S₂)` sits in the one degree `-r`. -/
  r : ℤ
  /-- The tower of `S₂` next to the hole of `B`. -/
  tower : PostnikovTower C S₂
  tower_n : tower.n = n + 1
  /-- **The tower next to a hole.** At `σ`, the HN factors of `S₂` are, in decreasing phase,
  `n` strings `X_j ≅ (B^{⊕ g})⟦r - j⟧`, `j < n`, followed by one object `Z = T_B^n S₂` (`S₂`
  turned back by `n` half-turns about the puncture of `B`), semistable of a phase `ψ` strictly
  between `φ(X_{n-1}) - 1` and `φ(X_{n-1}) = β + r - n + 1`. The filtration comes from the
  triangle `S₂ → T_B^n S₂ → g · Str_n(B⟦-b⟧) → S₂⟦1⟧` of the twist power (Bapat–Deopurkar–Licata,
  arXiv:2011.07908, Lemma 4.11, under their two hypotheses on `S₂`), and the phases from the
  visibility theorem near the puncture. **This statement has no published proof and no human
  review.** -/
  factor_iso : ∀ j : Fin tower.n, (j : ℕ) < n →
    Nonempty (tower.factor j ≅ (⨁ fun _ : Fin g ↦ B)⟦r - (j : ℕ)⟧)
  /-- The phase of the last factor. -/
  ψ : ℝ
  last_semistable : σ.slicing.P ψ (tower.factor ⟨n, by rw [tower_n]; lia⟩)
  phase_last_lt : ψ < β + r - n + 1
  lt_phase_last : β + r - n < ψ

namespace OneBendHypotheses

variable {D : SerreFunctor.SerreFunctorData k C} {σ : PreStabilityCondition.WithClassMap C v}
  {S₁ S₂ : C} (h : OneBendHypotheses k D σ S₁ S₂)

/-- The index of the last factor `Z`. -/
def last : Fin h.tower.n :=
  ⟨h.n, by rw [h.tower_n]; lia⟩

/-- The last factor `Z = T_B^n S₂` of the tower. -/
def Z : C :=
  h.tower.factor h.last

/-- The first degree `p = m + 1 - r` of `Ext*(S₁, S₂)`. -/
def deg : ℤ :=
  h.m + 1 - h.r

/-- `g₁ = dim Hom(S₁, B⟦m + 1⟧) = dim Ext*(S₁, B)`. -/
def extDim : ℕ :=
  finrank k (S₁ ⟶ h.B⟦h.m + 1⟧)

omit [HasZeroObject C] [HasShift C ℤ] [∀ n : ℤ, (shiftFunctor C n).Additive]
  [Pretriangulated C] [∀ n : ℤ, (shiftFunctor C n).Linear k] [IsTriangulated C] in
variable (k) in
private theorem forall_eq_zero_of_finrank_eq_zero {X Y : C} (hXY : finrank k (X ⟶ Y) = 0)
    (f : X ⟶ Y) : f = 0 :=
  (Module.finrank_zero_iff.1 hXY).elim f 0

/-- `Ext*(S₁, B)` sits in the one degree `m + 1`. -/
theorem finrank_hom_bend_eq_zero (q : ℤ) (hq : q ≠ h.m + 1) :
    finrank k (S₁ ⟶ h.B⟦q⟧) = 0 :=
  D.finrank_hom_shift_eq_zero_of_isStable σ h.stable_left h.stable_bend h.phase_sub h.not_iso
    h.serre q hq

/-- `g₁ = -χ(S₁, B⟦m⟧)`. -/
theorem extDim_eq_neg_euler : (h.extDim : ℤ) = -euler k S₁ (h.B⟦h.m⟧) :=
  D.finrank_hom_shift_eq_neg_euler_of_isStable σ h.stable_left h.stable_bend h.phase_sub h.not_iso
    h.serre

/-- **A string contributes one block.** For `j < n`, `dim Hom(S₁, X_j⟦i⟧)` is `g₁ g` in the degree
`i = p + j` and zero otherwise. -/
theorem finrank_hom_factor (j : Fin h.tower.n) (hj : (j : ℕ) < h.n) (i : ℤ) :
    finrank k (S₁ ⟶ (h.tower.factor j)⟦i⟧) = if i = h.deg + j then h.g * h.extDim else 0 := by
  obtain ⟨e⟩ := h.factor_iso j hj
  rw [(Linear.homCongr k (Iso.refl S₁) ((shiftFunctor C i).mapIso e)).finrank_eq,
    finrank_hom_biproduct_shift]
  split_ifs with hi
  · rw [extDim, show h.r - (j : ℕ) + i = h.m + 1 by rw [hi, deg]; ring]
  · rw [h.finrank_hom_bend_eq_zero _ (by rw [deg] at hi; lia), mul_zero]

omit [IsTriangulated C] in
/-- **`Z` contributes in two degrees only.** `Hom(S₁, Z⟦i⟧) = 0` for `i ∉ {p + n - 1, p + n}`:
below by the phase gap, above by Serre duality and the phase gap. -/
theorem hom_last_eq_zero (i : ℤ) (h₁ : i ≠ h.deg + h.n - 1) (h₂ : i ≠ h.deg + h.n)
    (f : S₁ ⟶ h.Z⟦i⟧) : f = 0 := by
  have hα : h.α = h.β + h.m := by linarith [h.phase_sub]
  rcases lt_or_gt_of_ne h₁ with hi | hi
  · have hi' : (i : ℝ) ≤ h.deg + h.n - 2 := by
      have : i ≤ h.deg + h.n - 2 := by lia
      exact_mod_cast this
    refine σ.slicing.hom_vanishing h.α (h.ψ + i) _ _ ?_ h.stable_left.1
      ((σ.slicing.shift_int C h.ψ h.Z i).1 h.last_semistable) f
    simp only [deg] at hi'
    push_cast at hi'
    linarith [h.phase_last_lt]
  · have hi' : h.deg + h.n + 1 ≤ i := by lia
    refine forall_eq_zero_of_finrank_eq_zero k ?_ f
    rw [D.finrank_hom_shift_eq h.serre h.Z i]
    refine Module.finrank_zero_iff.2 ⟨fun a b ↦ ?_⟩
    have hv := fun c : h.Z ⟶ S₁⟦2 - i⟧ ↦ σ.slicing.hom_vanishing h.ψ (h.α + ((2 - i : ℤ) : ℝ))
      _ _ ?_ h.last_semistable ((σ.slicing.shift_int C h.α S₁ (2 - i)).1 h.stable_left.1) c
    · rw [hv a, hv b]
    · have : ((h.deg + h.n + 1 : ℤ) : ℝ) ≤ i := by exact_mod_cast hi'
      simp only [deg] at this
      push_cast at this ⊢
      linarith [h.lt_phase_last]

/-- **One bend: the splitting.** For every `i`,
`dim Hom(S₁, S₂⟦i⟧) = [p ≤ i < p + n] g₁ g + dim Hom(S₁, Z⟦i⟧)`, with `p = m + 1 - r`,
`g₁ = dim Ext*(S₁, B)` and `g` the multiplicity of the strings: one block `k^{g₁ g}` for each
string, in the degrees `p, …, p + n - 1`, and the Ext groups of `Z`, in the degrees `p + n - 1` and
`p + n` (`hom_last_eq_zero`). -/
theorem finrank_hom_eq (i : ℤ) :
    finrank k (S₁ ⟶ S₂⟦i⟧) =
      (if h.deg ≤ i ∧ i < h.deg + h.n then h.g * h.extDim else 0) + finrank k (S₁ ⟶ h.Z⟦i⟧) := by
  classical
  rw [PostnikovTower.finrank_hom_eq_sum_of_degrees k h.tower S₁ h.tower_n h.deg
    (fun j hj i' hi' f ↦ forall_eq_zero_of_finrank_eq_zero k
      (by rw [h.finrank_hom_factor j hj, ite_eq_right hi']) f)
    (fun j hj i' h₁ h₂ f ↦ by
      have : j = h.last := Fin.ext hj
      subst this
      exact h.hom_last_eq_zero i' h₁ h₂ f) i]
  let F : ℕ → ℕ := fun j ↦ if hj : j < h.tower.n then finrank k (S₁ ⟶ (h.tower.factor ⟨j, hj⟩)⟦i⟧)
    else 0
  have hsum : ∑ j : Fin h.tower.n, finrank k (S₁ ⟶ (h.tower.factor j)⟦i⟧) =
      ∑ j ∈ Finset.range h.tower.n, F j := by
    rw [← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [F, j.isLt, ↓reduceDIte]
  have hlast : F h.n = finrank k (S₁ ⟶ h.Z⟦i⟧) := by
    simp only [F, show h.n < h.tower.n by rw [h.tower_n]; lia, ↓reduceDIte]
    rfl
  have hlow : ∀ j ∈ Finset.range h.n, F j = if i = h.deg + j then h.g * h.extDim else 0 := by
    intro j hj
    have hj' : j < h.n := Finset.mem_range.1 hj
    simp only [F, show j < h.tower.n by rw [h.tower_n]; lia, ↓reduceDIte]
    exact h.finrank_hom_factor ⟨j, _⟩ hj' i
  rw [hsum, h.tower_n, Finset.sum_range_succ, hlast, Finset.sum_congr rfl hlow]
  congr 1
  split_ifs with hi
  · rw [Finset.sum_eq_single (i - h.deg).toNat]
    · rw [ite_eq_left (by lia)]
    · intro j _ hj
      rw [ite_eq_right (by lia)]
    · intro hj
      exact absurd (Finset.mem_range.2 (by lia)) hj
  · refine Finset.sum_eq_zero fun j hj ↦ ite_eq_right ?_
    have := Finset.mem_range.1 hj
    lia

omit [HasZeroObject C] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]
  [∀ n : ℤ, (shiftFunctor C n).Linear k] [SerreFunctor.HomFinite k C] [IsTriangulated C] in
/-- The Euler number of two objects whose Hom groups sit in the degrees `a` and `a + 1`. -/
private theorem euler_eq_of_two {P Q : C} (a : ℤ)
    (hPQ : ∀ i, i ≠ a → i ≠ a + 1 → finrank k (P ⟶ Q⟦i⟧) = 0) :
    euler k P Q = (a.negOnePow : ℤ) *
      ((finrank k (P ⟶ Q⟦a⟧) : ℤ) - finrank k (P ⟶ Q⟦a + 1⟧)) := by
  classical
  rw [euler, finsum_eq_sum_of_support_subset _ (s := {a, a + 1}) fun i hi ↦ ?_,
    Finset.sum_pair (by lia), Int.negOnePow_succ]
  · push_cast
    ring
  · by_contra hi'
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff, not_or] at hi'
    exact hi (by simp [hPQ i hi'.1 hi'.2])

/-- `((a.negOnePow : ℤˣ) : ℤ)` squares to one. -/
private theorem negOnePow_mul_self (a : ℤ) : (a.negOnePow : ℤ) * a.negOnePow = 1 := by
  rw [← Units.val_mul, Int.units_mul_self, Units.val_one]

/-- `|(a.negOnePow : ℤ) * x| = |x|`. -/
private theorem abs_negOnePow_mul (a x : ℤ) : |(a.negOnePow : ℤ) * x| = |x| := by
  rcases Int.even_or_odd a with ha | ha
  · rw [Int.negOnePow_even a ha]
    simp
  · rw [Int.negOnePow_odd a ha]
    simp

omit [IsTriangulated C] in
/-- The class of a shift: `v(E⟦a⟧) = (-1)^a v(E)`. -/
private theorem classOf_shift (w : K₀ C →+ MukaiVector ℤ) (E : C) (a : ℤ) :
    classOf C w (E⟦a⟧) = (a.negOnePow : ℤ) • classOf C w E := by
  rw [classOf, K₀.of_shift_int, map_zsmul]
  congr 1
  rcases Int.even_or_odd a with ha | ha
  · rw [Int.negOnePow_even a ha, (Int.natAbs_even.2 ha).neg_one_pow]
    rfl
  · rw [Int.negOnePow_odd a ha, (Int.natAbs_odd.2 ha).neg_one_pow]
    rfl

/-- **One bend costs a degree.** Let the class map be the Mukai vector of a K3 surface
of Picard rank one, with `χ(E, F) = -⟨v(E), v(F)⟩` for all objects (Mukai's Riemann–Roch), let
`S₁`, `B`, `S₂` be spherical (their classes are roots), and let `Ext*(B, S₂)` sit in the degree of
the strings, `χ(B, S₂) = (-1)^r g`. Then `Ext^p(S₁, S₂)` and `Ext^{p + 1}(S₁, S₂)` are both
nonzero, `p = m + 1 - r`: `Ext*(S₁, S₂)` is not concentrated in one degree.

For `n ≥ 2` both degrees carry a block `k^{g₁ g}` of the strings. For `n = 1` the dimensions are
`g₁ g + x` and `y`, where `x`, `y` are the dimensions of `Ext*(S₁, Z)`; the half-turn identity
`|χ(S₁, S₂)| = g₁ g - |x - y|` with `|x - y| = |⟨v(S₁), s_B(v(S₂))⟩| > 0` forces `y ≠ 0`
(`Int.not_concentrated_of_halfTurn`). -/
theorem finrank_ne_zero {d : ℤ} (hd : 0 < d) {w : K₀ C →+ MukaiVector ℤ}
    {σ : PreStabilityCondition.WithClassMap C w} (h : OneBendHypotheses k D σ S₁ S₂)
    (hχ : ∀ X Y : C, euler k X Y = -MukaiVector.pairing d (classOf C w X) (classOf C w Y))
    (h₁ : MukaiVector.IsRoot d (classOf C w S₁)) (hB : MukaiVector.IsRoot d (classOf C w h.B))
    (h₂ : MukaiVector.IsRoot d (classOf C w S₂))
    (hχB : euler k h.B S₂ = (h.r.negOnePow : ℤ) * h.g) :
    finrank k (S₁ ⟶ S₂⟦h.deg⟧) ≠ 0 ∧ finrank k (S₁ ⟶ S₂⟦h.deg + 1⟧) ≠ 0 := by
  set v₁ := classOf C w S₁
  set vB := classOf C w h.B
  set v₂ := classOf C w S₂
  set em : ℤ := (h.m.negOnePow : ℤ)
  set er : ℤ := (h.r.negOnePow : ℤ)
  have hem : em * em = 1 := negOnePow_mul_self _
  have her : er * er = 1 := negOnePow_mul_self _
  -- the two multiplicities as pairings
  have hg₁ : (h.extDim : ℤ) = em * MukaiVector.pairing d v₁ vB := by
    rw [h.extDim_eq_neg_euler, hχ, neg_neg, classOf_shift, MukaiVector.pairing_smul_right]
  have hgB : MukaiVector.pairing d vB v₂ = -(er * h.g) := by
    rw [← hχB, hχ, neg_neg]
  have hpair₁ : MukaiVector.pairing d v₁ vB = em * h.extDim := by
    rw [hg₁, ← mul_assoc, hem, one_mul]
  have hg₁pos : 0 < (h.extDim : ℤ) := by
    have := MukaiVector.IsRoot.pairing_ne_zero hd h₁ hB
    rw [hpair₁] at this
    have h0 : (h.extDim : ℤ) ≠ 0 := fun h0 ↦ this (by rw [h0, mul_zero])
    lia
  have hgpos : 0 < (h.g : ℤ) := by
    have := MukaiVector.IsRoot.pairing_ne_zero hd hB h₂
    rw [hgB] at this
    have h0 : (h.g : ℤ) ≠ 0 := fun h0 ↦ this (by rw [h0, mul_zero, neg_zero])
    lia
  have hG : 0 < h.g * h.extDim := by
    have : (0 : ℤ) < h.g * h.extDim := mul_pos hgpos hg₁pos
    exact_mod_cast this
  rcases Nat.lt_or_ge h.n 2 with hn | hn
  · -- one half-turn: `n = 1`
    have hn1 : h.n = 1 := by have := h.one_le_n; lia
    set x := finrank k (S₁ ⟶ h.Z⟦h.deg⟧)
    set y := finrank k (S₁ ⟶ h.Z⟦h.deg + 1⟧)
    have hp : finrank k (S₁ ⟶ S₂⟦h.deg⟧) = h.g * h.extDim + x := by
      rw [h.finrank_hom_eq, ite_eq_left (by rw [hn1]; push_cast; lia)]
    have hp1 : finrank k (S₁ ⟶ S₂⟦h.deg + 1⟧) = y := by
      rw [h.finrank_hom_eq, ite_eq_right (by rw [hn1]; push_cast; lia), zero_add]
    have hZ : ∀ i, i ≠ h.deg → i ≠ h.deg + 1 → finrank k (S₁ ⟶ h.Z⟦i⟧) = 0 := by
      intro i hi hi'
      refine Module.finrank_zero_iff.2 ⟨fun a b ↦ ?_⟩
      have hv := h.hom_last_eq_zero i (by rw [hn1]; push_cast; lia) (by rw [hn1]; push_cast; lia)
      rw [hv a, hv b]
    have hS₂ : ∀ i, i ≠ h.deg → i ≠ h.deg + 1 → finrank k (S₁ ⟶ S₂⟦i⟧) = 0 := by
      intro i hi hi'
      rw [h.finrank_hom_eq, ite_eq_right (by rw [hn1]; push_cast; lia), zero_add, hZ i hi hi']
    -- the Euler numbers read off the splitting
    have hχ₁₂ := euler_eq_of_two (k := k) h.deg hS₂
    rw [hp, hp1] at hχ₁₂
    have hdeg : (h.deg.negOnePow : ℤ) = -(em * er) := by
      rw [deg, Int.negOnePow_sub, Int.negOnePow_add, Int.negOnePow_one]
      push_cast
      ring
    rw [hdeg, hχ] at hχ₁₂
    push_cast at hχ₁₂
    have habs : ∀ z : ℤ, |em * er * z| = |z| := fun z ↦ by
      rw [mul_assoc, abs_negOnePow_mul, abs_negOnePow_mul]
    -- the pairing with the reflected class
    have hrefl : MukaiVector.pairing d v₁
        (BilinearForm.reflect (MukaiVector.mukaiForm d) vB v₂) =
        em * er * ((x : ℤ) - y) := by
      rw [MukaiVector.bilinearFormReflect_apply, MukaiVector.pairing_add_right,
        MukaiVector.pairing_smul_right, hgB, hpair₁]
      linear_combination (-1 : ℤ) * hχ₁₂
    have h12 : MukaiVector.pairing d v₁ v₂ = em * er * ((h.g : ℤ) * h.extDim + x - y) := by
      linear_combination (-1 : ℤ) * hχ₁₂
    have hm3 := MukaiVector.abs_pairing_reflect hd h₁ hB h₂
    rw [hrefl, habs, h12, habs, hpair₁, abs_negOnePow_mul, hgB, abs_neg, abs_negOnePow_mul,
      abs_of_nonneg (by positivity : (0 : ℤ) ≤ h.extDim),
      abs_of_nonneg (by positivity : (0 : ℤ) ≤ h.g)] at hm3
    have hxy : 0 < |(x : ℤ) - y| := by
      have := MukaiVector.IsRoot.pairing_ne_zero hd h₁ (MukaiVector.isRoot_reflect hB h₂)
      rw [hrefl] at this
      rw [← habs]
      exact abs_pos.2 this
    have key := Int.not_concentrated_of_halfTurn (G := (h.g : ℤ) * h.extDim)
      (by exact_mod_cast hG) (Nat.cast_nonneg x) hxy (by linarith)
    refine ⟨fun h0 ↦ ?_, fun h0 ↦ key.2 ?_⟩
    · rw [hp] at h0
      lia
    · rw [hp1] at h0
      exact_mod_cast h0
  · -- two or more half-turns: both degrees carry a string
    refine ⟨fun h0 ↦ ?_, fun h0 ↦ ?_⟩
    · rw [h.finrank_hom_eq, ite_eq_left (by lia)] at h0
      lia
    · rw [h.finrank_hom_eq, ite_eq_left (by lia)] at h0
      lia

end OneBendHypotheses

end CategoryTheory.Triangulated
