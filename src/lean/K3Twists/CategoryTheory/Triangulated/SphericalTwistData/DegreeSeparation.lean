/-
Copyright (c) 2026 Chris Dare. All rights reserved.
Released under the MIT license.
-/
import DerivedAlgGeo.CategoryTheory.Linear.SerreFunctor.Basic
import K3Twists.CategoryTheory.Triangulated.DegreeSeparation
import K3Twists.CategoryTheory.Triangulated.TwistTower

/-!
# The rank defect read degree by degree, and degree separation for the twist count

For twist data `Z : SphericalTwistData k C` the rank defect `r_n` is the rank of
`Hom^*(E, P_n) → Hom^*(E, D)`. This file reads it degree by degree,

  `r_n = Σ_j rk (Hom(E, P_n⟦j⟧) → Hom(E, D⟦j⟧))` (`SphericalTwistData.rankDefect_eq_coneRank`),

and draws two consequences in a category with a Serre functor `S ≅ ⟦2⟧`.

* **Degree separation for the twist count.** Serre duality makes the map
  `Hom(E, P_n⟦j⟧) → Hom(E, D⟦j⟧)` zero as soon as the restriction
  `Hom(D, E⟦2 - j⟧) → Hom(P_n, E⟦2 - j⟧)` is zero
  (`SerreFunctor.SerreFunctorData.comp_shift_eq_zero_of_restrict`). With the filtrations of
  `CategoryTheory/Triangulated/DegreeSeparation.lean`: if `P_n` is filtered by the cells
  `S⟦-m⟧`, `m ≥ 1`, and `E` has a filtration that separates degrees against `D`, then `r_n = 0`
  and the twist adds exactly,
  `h(E, TⁿD) = h(E, D) + n h(E, S) h(S, D)`
  (`SphericalTwistData.totalHom_twistPow_of_degreeSeparation`). With factors whose `Hom` from `S`
  sits in one degree and shifts not increasing, the hypotheses are decided by degrees
  (`SphericalTwistData.totalHom_twistPow_of_shifts_antitone`).
* **The rank defect one.** When the degrees of `Hom^*(E, P_n)` and `Hom^*(E, D)` meet in a single
  degree where `Hom(E, D⟦j₀⟧)` is a line and the map is not zero, `r_n = 1`
  (`SphericalTwistData.rankDefect_eq_one`). For `E = D = B` with `Hom^*(B, S)` in degree one,
  `Hom^*(B, B)` in degrees `0` and `2`, and `P_n` filtered by `S⟦-1⟧, …, S⟦-n⟧`, the degrees meet
  only in degree two; there the map is Serre dual to `End(B) → Hom(P_n, B)`, which sends the
  identity to `P_n → B`, so it is not zero. Hence `h(B, TⁿB) = n h(B, S) h(S, B)`
  (`SphericalTwistData.totalHom_twistPow_self`).

## Status

The statements hold for any `SphericalTwistData` in a category with a Serre functor naturally
isomorphic to `⟦2⟧`, for instance a `TwoCYHypotheses` category. The filtration of `P_n` by the
cells `S⟦-m⟧` is a hypothesis of the theorems, not a field of the structure: the library has no
spherical twist functor, so the cells of the twist triangle are not data yet.

## References

* P. Seidel, R. Thomas, *Braid group actions on derived categories of coherent sheaves*,
  Duke Math. J. 108 (2001).
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits Module

namespace CategoryTheory.SerreFunctor.SerreFunctorData

variable {k : Type*} [Field k] {C : Type*} [Category C] [Preadditive C] [Linear k C]
  (DS : SerreFunctorData k C)

/-- Naturality of Serre duality in the second variable, evaluated:
`η⁻¹(p ≫ v) = η⁻¹(v) ∘ (- ≫ p)`. -/
theorem eta_symm_comp {E P D : C} (p : P ⟶ D) (v : D ⟶ DS.S.obj E) :
    (DS.eta E P).symm (p ≫ v) = ((DS.eta E D).symm v).comp (Linear.rightComp k E p) := by
  have h := DS.naturality_right p ((DS.eta E D).symm v)
  rw [LinearEquiv.apply_symm_apply] at h
  rw [← h, LinearEquiv.symm_apply_apply]

/-- **Serre duality turns a vanishing restriction into a vanishing push-forward.** If
`p ≫ v = 0` for every `v : D ⟶ S E`, then `f ≫ p = 0` for every `f : E ⟶ P`. -/
theorem comp_eq_zero_of_restrict {E P D : C} (p : P ⟶ D) (h : ∀ v : D ⟶ DS.S.obj E, p ≫ v = 0)
    (f : E ⟶ P) : f ≫ p = 0 := by
  refine DS.pairing_separating_left E D (f ≫ p) fun v => ?_
  have h' := DS.eta_symm_comp p v
  rw [h v, map_zero] at h'
  simpa [Linear.rightComp] using (LinearMap.congr_fun h' f).symm

/-- **The converse direction.** If `f ≫ p = 0` for every `f : E ⟶ P`, then `p ≫ v = 0` for every
`v : D ⟶ S E`. -/
theorem restrict_eq_zero_of_comp {E P D : C} (p : P ⟶ D) (h : ∀ f : E ⟶ P, f ≫ p = 0)
    (v : D ⟶ DS.S.obj E) : p ≫ v = 0 := by
  refine DS.pairing_separating_right E P (p ≫ v) fun f => ?_
  rw [pairing_apply, DS.eta_symm_comp p v]
  simp [Linear.rightComp, h f]

variable [HasShift C ℤ] [∀ n : ℤ, (shiftFunctor C n).Additive]

/-- **Degree separation, read through Serre duality.** With `S ≅ ⟦2⟧`: if the restriction
`Hom(D, E⟦k⟧) → Hom(P, E⟦k⟧)` along `p : P ⟶ D` is zero for every `k`, then so is the
push-forward `Hom(E, P⟦j⟧) → Hom(E, D⟦j⟧)` for every `j`. -/
theorem comp_shift_eq_zero_of_restrict (eS : DS.S ≅ shiftFunctor C (2 : ℤ)) {E P D : C}
    (p : P ⟶ D) (hres : ∀ (k : ℤ) (w : D ⟶ E⟦k⟧), p ≫ w = 0) (j : ℤ) (f : E ⟶ P⟦j⟧) :
    f ≫ p⟦j⟧' = 0 :=
  DS.comp_eq_zero_of_restrict (p⟦j⟧') (fun v => by
    have h0 := Triangulated.shift_comp_eq_zero p hres j 2 (v ≫ eS.hom.app E)
    calc p⟦j⟧' ≫ v = (p⟦j⟧' ≫ v ≫ eS.hom.app E) ≫ eS.inv.app E := by simp
      _ = 0 := by rw [h0, zero_comp]) f

end CategoryTheory.SerreFunctor.SerreFunctorData

namespace CategoryTheory.Pretriangulated

open Triangulated TwistTowerAux

variable {k : Type*} [Field k] {C : Type*} [Category C] [Preadditive C] [HasShift C ℤ]
  [Linear k C] [HasZeroObject C] [∀ n : ℤ, (CategoryTheory.shiftFunctor C n).Additive]
  [Pretriangulated C] [∀ (X Y : C) (j : ℤ), FiniteDimensional k (ShiftedHom X Y j)]

namespace SphericalTwistData

variable (Z : SphericalTwistData k C)

lemma support_coneRank_subset (n : ℕ) (D E : C) :
    (Function.support fun j : ℤ ↦
        finrank k (LinearMap.range ((Z.triangle n D).homMor₁ k E j))) ⊆
      Function.support fun j : ℤ ↦ finrank k (ShiftedHom E (Z.cone n D) j) := fun j hj ↦ by
  simp only [Function.mem_support, ne_eq] at hj ⊢
  intro h0
  exact hj (Nat.eq_zero_of_le_zero ((LinearMap.finrank_range_le _).trans h0.le))

/-- The rank family `j ↦ rk (Hom(E, P_n⟦j⟧) → Hom(E, D⟦j⟧))`. -/
def coneRank (n : ℕ) (D E : C) : ℤ →₀ ℕ :=
  Finsupp.ofSupportFinite _ ((Z.support_finite E (Z.cone n D)).subset
    (Z.support_coneRank_subset n D E))

@[simp]
lemma coneRank_apply (n : ℕ) (D E : C) (j : ℤ) :
    Z.coneRank n D E j = finrank k (LinearMap.range ((Z.triangle n D).homMor₁ k E j)) :=
  rfl

/-- **The rank defect degree by degree**:
`r_n = Σ_j rk (Hom(E, P_n⟦j⟧) → Hom(E, D⟦j⟧))`. -/
theorem rankDefect_eq_coneRank {n : ℕ} {D : C} (hD : Z.Admissible D) (E : C) :
    Z.rankDefect n D E = (Z.coneRank n D E).poincareOne := by
  have h : homDim k E (Z.cone n D) (Z.support_finite E (Z.cone n D)) =
      Finsupp.mapDomain (· + 1) ((Z.triangle n D).connectingRank k E
        (Z.support_finite E (Z.twistPow n D))) + Z.coneRank n D E := by
    ext j
    obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by ring⟩
    rw [Finsupp.add_apply, mapDomain_add_one_apply, coneRank_apply]
    exact Triangle.homDim_obj₁_succ k E (T := Z.triangle n D) _ _ (Z.distinguished n D hD) i
  have h' := congrArg Finsupp.poincareOne h
  rw [Finsupp.poincareOne_add, poincareOne_mapDomain_add_one] at h'
  simp only [rankDefect, totalHom, connectingTotal]
  rw [h']
  push_cast
  ring

/-- `r_n = 0` exactly when the map `Hom(E, P_n⟦j⟧) → Hom(E, D⟦j⟧)` is zero in every degree. -/
theorem rankDefect_eq_zero_of_comp {n : ℕ} {D : C} (hD : Z.Admissible D) {E : C}
    (h : ∀ (j : ℤ) (f : E ⟶ (Z.cone n D)⟦j⟧), f ≫ (Z.coneMap n D)⟦j⟧' = 0) :
    Z.rankDefect n D E = 0 := by
  rw [Z.rankDefect_eq_coneRank hD E]
  have : Z.coneRank n D E = 0 := by
    ext j
    rw [coneRank_apply, Finsupp.coe_zero, Pi.zero_apply, Submodule.finrank_eq_zero,
      LinearMap.range_eq_bot]
    ext f
    exact h j f
  rw [this]
  rfl

/-- **The twist adds exactly when the restriction vanishes.** In a category with a Serre functor
`S ≅ ⟦2⟧`: if `Hom(D, E⟦k⟧) → Hom(P_n, E⟦k⟧)` is zero for every `k`, then `r_n = 0` and
`h(E, TⁿD) = h(E, D) + n h(E, S) h(S, D)`. -/
theorem totalHom_twistPow_of_restrict (DS : SerreFunctor.SerreFunctorData k C)
    (eS : DS.S ≅ shiftFunctor C (2 : ℤ)) {n : ℕ} {D : C} (hD : Z.Admissible D) {E : C}
    (hres : ∀ (j : ℤ) (w : D ⟶ E⟦j⟧), Z.coneMap n D ≫ w = 0) :
    Z.rankDefect n D E = 0 ∧ (Z.totalHom E (Z.twistPow n D) : ℤ) =
      Z.totalHom E D + n * Z.totalHom E Z.S * Z.totalHom Z.S D := by
  have h0 := Z.rankDefect_eq_zero_of_comp hD
    (DS.comp_shift_eq_zero_of_restrict eS (Z.coneMap n D) hres)
  refine ⟨h0, ?_⟩
  rw [Z.totalHom_twistPow hD E, h0]
  ring

/-- **Degree separation for the twist count.** In a category with a Serre functor `S ≅ ⟦2⟧`, let
`P_n` be filtered by cells `S⟦-m⟧`, `m ≥ 1`, and let `E` have a filtration with triangles
`E_{l-1} → E_l → G_l` such that for every `l` and `k` either `Hom(D, E_l⟦k⟧) → Hom(D, G_l⟦k⟧)` is
zero or `Hom(S, G_{l'}⟦k + m⟧) = 0` for all `l' ≤ l` and `m ≥ 1`. Then `r_n = 0` and
`h(E, TⁿD) = h(E, D) + n h(E, S) h(S, D)`. -/
theorem totalHom_twistPow_of_degreeSeparation (DS : SerreFunctor.SerreFunctorData k C)
    (eS : DS.S ≅ shiftFunctor C (2 : ℤ)) {n : ℕ} {D : C} (hD : Z.Admissible D) {E : C}
    (FE : PostnikovTower C E) (FP : PostnikovTower C (Z.cone n D))
    (hP : ∀ i, ∃ m : ℤ, 1 ≤ m ∧ Nonempty (FP.factor i ≅ Z.S⟦-m⟧))
    (hsep : ∀ (l : Fin FE.n) (k : ℤ),
      (∀ f : D ⟶ (FE.triangle l).obj₂⟦k⟧, f ≫ (FE.triangle l).mor₂⟦k⟧' = 0) ∨
        ∀ l' : Fin FE.n, l' ≤ l → ∀ m : ℤ, 1 ≤ m →
          ∀ g : Z.S ⟶ (FE.factor l')⟦k + m⟧, g = 0) :
    Z.rankDefect n D E = 0 ∧ (Z.totalHom E (Z.twistPow n D) : ℤ) =
      Z.totalHom E D + n * Z.totalHom E Z.S * Z.totalHom Z.S D :=
  Z.totalHom_twistPow_of_restrict DS eS hD
    (comp_eq_zero_of_degreeSeparation FE FP hP hsep (Z.coneMap n D))

/-- **Exact additivity for a filtration with ordered shifts.** In a category with a Serre functor
`S ≅ ⟦2⟧`, let `P_n` be filtered by cells `S⟦-m⟧`, `m ≥ 1`, and let `E` have a filtration whose
factors `G_l = F_l⟦s_l⟧` have `Hom^*(S, F_l)` in degree one, shifts `s_l` not increasing, and
`Hom^{≤ 0}(D, F_l) = 0`. Then `h(E, TⁿD) = h(E, D) + n h(E, S) h(S, D)`. With one factor this is
the count for an object `E` that the twist does not see from the other side. -/
theorem totalHom_twistPow_of_shifts_antitone (DS : SerreFunctor.SerreFunctorData k C)
    (eS : DS.S ≅ shiftFunctor C (2 : ℤ)) {n : ℕ} {D : C} (hD : Z.Admissible D) {E : C}
    (FE : PostnikovTower C E) (FP : PostnikovTower C (Z.cone n D))
    (hP : ∀ i, ∃ m : ℤ, 1 ≤ m ∧ Nonempty (FP.factor i ≅ Z.S⟦-m⟧))
    (s : Fin FE.n → ℤ) (hs : Antitone s)
    (hC : ∀ l (j : ℤ), j ≠ 1 - s l → ∀ g : Z.S ⟶ (FE.factor l)⟦j⟧, g = 0)
    (hDl : ∀ l (j : ℤ), j ≤ -s l → ∀ g : D ⟶ (FE.factor l)⟦j⟧, g = 0) :
    Z.rankDefect n D E = 0 ∧ (Z.totalHom E (Z.twistPow n D) : ℤ) =
      Z.totalHom E D + n * Z.totalHom E Z.S * Z.totalHom Z.S D :=
  Z.totalHom_twistPow_of_restrict DS eS hD
    (comp_eq_zero_of_shifts_antitone FE FP hP s hs hC hDl (Z.coneMap n D))

/-! ### The rank defect one -/

/-- **The rank defect is one** when the degrees of `Hom^*(E, P_n)` and `Hom^*(E, D)` meet only in
`j₀`, where `Hom(E, D⟦j₀⟧)` is a line and `Hom(E, P_n⟦j₀⟧) → Hom(E, D⟦j₀⟧)` is not zero. -/
theorem rankDefect_eq_one {n : ℕ} {D : C} (hD : Z.Admissible D) {E : C} (j₀ : ℤ)
    (hdeg : ∀ j, j ≠ j₀ → (∀ f : E ⟶ (Z.cone n D)⟦j⟧, f = 0) ∨ ∀ g : E ⟶ D⟦j⟧, g = 0)
    (hline : finrank k (E ⟶ D⟦j₀⟧) = 1)
    (hne : ∃ f : E ⟶ (Z.cone n D)⟦j₀⟧, f ≫ (Z.coneMap n D)⟦j₀⟧' ≠ 0) :
    Z.rankDefect n D E = 1 := by
  rw [Z.rankDefect_eq_coneRank hD E]
  have : Z.coneRank n D E = Finsupp.single j₀ 1 := by
    ext j
    rw [coneRank_apply]
    by_cases hj : j = j₀
    · subst hj
      rw [Finsupp.single_eq_same]
      obtain ⟨f, hf⟩ := hne
      have hle : finrank k (LinearMap.range ((Z.triangle n D).homMor₁ k E j)) ≤ 1 :=
        (Submodule.finrank_le _).trans_eq hline
      have hpos : 0 < finrank k (LinearMap.range ((Z.triangle n D).homMor₁ k E j)) := by
        rw [Module.finrank_pos_iff_exists_ne_zero]
        exact ⟨⟨_, LinearMap.mem_range_self _ f⟩, fun h => hf (congrArg Subtype.val h)⟩
      lia
    · rw [Finsupp.single_eq_of_ne hj, Submodule.finrank_eq_zero,
        LinearMap.range_eq_bot]
      ext f
      rcases hdeg j hj with h | h
      · simp [h f]
      · exact h _
  rw [this, Finsupp.poincareOne_single]
  rfl

/-- **The twist count of an object against itself.** In a category with a Serre functor
`S ≅ ⟦2⟧`, let `B` be admissible with `Hom^*(B, S)` in degree one, `Hom^*(B, B)` in degrees `0`
and `2` with `Hom(B, B⟦2⟧)` a line and `h(B, B) = 2`, let `P_n` be filtered by cells `S⟦-m⟧`,
`m ≥ 1`, and let `P_n → B` be nonzero. Then `r_n = 1` and `h(B, TⁿB) = n h(B, S) h(S, B)`. -/
theorem totalHom_twistPow_self (DS : SerreFunctor.SerreFunctorData k C)
    (eS : DS.S ≅ shiftFunctor C (2 : ℤ)) {n : ℕ} {B : C} (hB : Z.Admissible B)
    (FP : PostnikovTower C (Z.cone n B))
    (hP : ∀ i, ∃ m : ℤ, 1 ≤ m ∧ Nonempty (FP.factor i ≅ Z.S⟦-m⟧))
    (hBS : ∀ j : ℤ, j ≠ 1 → ∀ g : B ⟶ Z.S⟦j⟧, g = 0)
    (hBB : ∀ j : ℤ, j ≠ 0 → j ≠ 2 → ∀ g : B ⟶ B⟦j⟧, g = 0)
    (hline : finrank k (B ⟶ B⟦(2 : ℤ)⟧) = 1) (htwo : Z.totalHom B B = 2)
    (hp : Z.coneMap n B ≠ 0) :
    Z.rankDefect n B B = 1 ∧
      (Z.totalHom B (Z.twistPow n B) : ℤ) = n * Z.totalHom B Z.S * Z.totalHom Z.S B := by
  have hlow : ∀ j : ℤ, j ≤ 1 → ∀ f : B ⟶ (Z.cone n B)⟦j⟧, f = 0 := fun j hj =>
    FP.hom_shift_eq_zero B j fun i => by
      obtain ⟨m, hm, ⟨e⟩⟩ := hP i
      exact hom_shift_eq_zero_of_iso e.symm
        (hom_shift_shift_eq_zero (hBS _ (by lia)))
  have h1 : Z.rankDefect n B B = 1 := by
    refine Z.rankDefect_eq_one hB 2 (fun j hj => ?_) hline ?_
    · by_cases hj1 : j ≤ 1
      · exact Or.inl (hlow j hj1)
      · exact Or.inr (hBB j (by lia) hj)
    · by_contra hcon
      push Not at hcon
      have hv := DS.restrict_eq_zero_of_comp ((Z.coneMap n B)⟦(2 : ℤ)⟧') hcon (eS.inv.app B)
      apply hp
      apply (shiftFunctor C (2 : ℤ)).map_injective
      rw [Functor.map_zero]
      calc (Z.coneMap n B)⟦(2 : ℤ)⟧' = ((Z.coneMap n B)⟦(2 : ℤ)⟧' ≫ eS.inv.app B) ≫
            eS.hom.app B := by simp
        _ = 0 := by rw [hv, zero_comp]
  refine ⟨h1, ?_⟩
  rw [Z.totalHom_twistPow hB B, h1, htwo]
  push_cast
  ring

end SphericalTwistData

end CategoryTheory.Pretriangulated
