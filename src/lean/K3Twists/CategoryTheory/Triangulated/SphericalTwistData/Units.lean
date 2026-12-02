/-
Copyright (c) 2026 Chris Dare. All rights reserved.
Released under the MIT license.
-/
import K3Twists.CategoryTheory.Triangulated.Ghost
import K3Twists.CategoryTheory.Triangulated.SphericalTwistData.DegreeSeparation

/-!
# The units of a spherical twist: the rank defect grows, and its limit

For a spherical object `S` the map `D → T^{n+1}D` is `D → TⁿD` followed by the unit
`TⁿD → T(TⁿD)`, whose fibre is `Hom^*(S, TⁿD) ⊗ S`. The unit induces zero on `Hom(S⟦i⟧, -)` for
every `i`: on `Hom^*(S, -)` the map from the fibre is the module action, which is onto. And the
first term `P_n` of the twist triangle `P_n → D → TⁿD` lies in `thick(S)`. `TwistUnits` holds the
units with these two properties as fields over `SphericalTwistData`.

From them:

* **`r_n` does not fall.** By exactness, `r_n` is the total dimension of the kernels of
  `Hom(E, D⟦j⟧) → Hom(E, TⁿD⟦j⟧)` (`SphericalTwistData.coneRank_eq_finrank_kerTwist`), and these
  kernels grow with `n` (`TwistUnits.kerTwist_mono`). So `r_n ≤ r_{n+1}`
  (`TwistUnits.rankDefect_mono`).
* **Its limit is `dim I_S`.** A map `E ⟶ D⟦j⟧` is killed by some `D → TⁿD` exactly when it factors
  through an object of `thick(S)` (`TwistUnits.exists_comp_eq_zero_iff`): `P_n` lies in
  `thick(S)`, and conversely the units are `S`-ghosts, so by the ghost lemma
  (`ObjectProperty.comp_eq_zero_of_thickLevel`) `D → TⁿD` kills `Hom(W, D)` for `W` in the
  `ℓ`-th level of `thick(S)` once `n > ℓ`. The kernels stabilize, so for `n` large
  `r_n = Σ_j dim I_S(E, D⟦j⟧)` with `I_S` the maps through `thick(S)`
  (`TwistUnits.eventually_rankDefect_eq`), and `r_n ≤ Σ_j dim I_S(E, D⟦j⟧)` for every `n`
  (`SphericalTwistData.rankDefect_le_throughThickTotal`). Hence the constant term
  `h(E, TⁿD) - n h(E, S) h(S, D)` is at least `h(E, D) - 2 dim I_S` for every `n`, with equality
  for `n` large (`SphericalTwistData.totalHom_twistPow_ge`,
  `TwistUnits.eventually_totalHom_twistPow`).

## Status of the fields

The units and their two properties are facts about the spherical twist functor of Seidel–Thomas:
the unit `X → T_S X` is the cone of the evaluation `Hom^*(S, X) ⊗ S → X`, which is onto on
`Hom^*(S, -)`, and `P_n` is built from `n` such fibres by the octahedral axiom. The library has no
spherical twist functor; the missing input is a 2-Calabi–Yau triangulated category with its twist
functors, so they are fields. `K3TwistsTest/DegreeSeparationModel.lean` gives the consistency
model with `S = 0`.

## References

* P. Seidel, R. Thomas, *Braid group actions on derived categories of coherent sheaves*,
  Duke Math. J. 108 (2001).
* J. D. Christensen, *Ideals in triangulated categories: phantoms, ghosts and skeleta*,
  Adv. Math. 136 (1998).
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits Module

namespace CategoryTheory.Pretriangulated

open Triangulated TwistTowerAux

variable {k : Type*} [Field k] {C : Type*} [Category C] [Preadditive C] [HasShift C ℤ]
  [Linear k C] [HasZeroObject C] [∀ n : ℤ, (CategoryTheory.shiftFunctor C n).Additive]
  [Pretriangulated C] [∀ (X Y : C) (j : ℤ), FiniteDimensional k (ShiftedHom X Y j)]

namespace SphericalTwistData

variable (Z : SphericalTwistData k C)

/-- The kernel of `Hom(E, D⟦j⟧) → Hom(E, TⁿD⟦j⟧)`. -/
def kerTwist (n : ℕ) (D E : C) (j : ℤ) : Submodule k (ShiftedHom E D j) :=
  LinearMap.ker ((Z.triangle n D).homMor₂ k E j)

omit [∀ (X Y : C) (j : ℤ), FiniteDimensional k (ShiftedHom X Y j)] in
lemma mem_kerTwist {n : ℕ} {D E : C} {j : ℤ} (f : ShiftedHom E D j) :
    f ∈ Z.kerTwist n D E j ↔ f ≫ (Z.twistMap n D)⟦j⟧' = 0 :=
  Iff.rfl

/-- By exactness, the rank in degree `j` is the dimension of the kernel of `D → TⁿD`. -/
theorem coneRank_eq_finrank_kerTwist {n : ℕ} {D : C} (hD : Z.Admissible D) (E : C) (j : ℤ) :
    Z.coneRank n D E j = finrank k (Z.kerTwist n D E j) := by
  rw [coneRank_apply, kerTwist, Triangle.range_homMor₁ k E (Z.distinguished n D hD) j]
  rfl

/-- `I_S(E, D⟦j⟧)`: the maps `E ⟶ D⟦j⟧` through `thick(S)`, the union of the kernels of
`D → TⁿD`. -/
def throughThick (D E : C) (j : ℤ) : Submodule k (ShiftedHom E D j) :=
  ⨆ n, Z.kerTwist n D E j

omit [∀ (X Y : C) (j : ℤ), FiniteDimensional k (ShiftedHom X Y j)] in
lemma kerTwist_le_throughThick (n : ℕ) (D E : C) (j : ℤ) :
    Z.kerTwist n D E j ≤ Z.throughThick D E j :=
  le_iSup (fun n => Z.kerTwist n D E j) n

lemma support_throughThick_subset (D E : C) :
    (Function.support fun j : ℤ ↦ finrank k (Z.throughThick D E j)) ⊆
      Function.support fun j : ℤ ↦ finrank k (ShiftedHom E D j) := fun j hj ↦ by
  simp only [Function.mem_support, ne_eq] at hj ⊢
  intro h0
  exact hj (Nat.eq_zero_of_le_zero ((Submodule.finrank_le _).trans h0.le))

/-- The family `j ↦ dim I_S(E, D⟦j⟧)`. -/
def throughThickDim (D E : C) : ℤ →₀ ℕ :=
  Finsupp.ofSupportFinite _ ((Z.support_finite E D).subset (Z.support_throughThick_subset D E))

/-- `dim I_S(E, D) = Σ_j dim I_S(E, D⟦j⟧)`. -/
def throughThickTotal (D E : C) : ℕ := (Z.throughThickDim D E).poincareOne

/-- **`r_n ≤ dim I_S`** for every `n`. -/
theorem rankDefect_le_throughThickTotal {D : C} (hD : Z.Admissible D) (E : C) (n : ℕ) :
    Z.rankDefect n D E ≤ Z.throughThickTotal D E := by
  rw [Z.rankDefect_eq_coneRank hD E, SphericalTwistData.throughThickTotal]
  exact_mod_cast SphericalTwistData.poincareOne_le_of_le fun j => by
    rw [Z.coneRank_eq_finrank_kerTwist hD]
    exact Submodule.finrank_mono (Z.kerTwist_le_throughThick n D E j)

/-- **The constant term is at least `h(E, D) - 2 dim I_S`** for every `n`:
`h(E, TⁿD) ≥ h(E, D) + n h(E, S) h(S, D) - 2 dim I_S`. -/
theorem totalHom_twistPow_ge {D : C} (hD : Z.Admissible D) (E : C) (n : ℕ) :
    (Z.totalHom E D : ℤ) + n * Z.totalHom E Z.S * Z.totalHom Z.S D -
        2 * Z.throughThickTotal D E ≤ Z.totalHom E (Z.twistPow n D) := by
  rw [Z.totalHom_twistPow hD E]
  have := Z.rankDefect_le_throughThickTotal hD E n
  linarith

end SphericalTwistData

/-- A map `E ⟶ D⟦j⟧` factors through an object of `thick(S)`: through `b⟦j⟧` for some
`b : W ⟶ D` with `W` in a level of `thick(S)`. -/
def ThroughThick (S : C) {E D : C} {j : ℤ} (f : E ⟶ D⟦j⟧) : Prop :=
  ∃ (ℓ : ℕ) (W : C), ObjectProperty.thickLevel S ℓ W ∧
    ∃ (a : E ⟶ W⟦j⟧) (b : W ⟶ D), f = a ≫ b⟦j⟧'

/-- **The units of a spherical twist.** The units `TⁿD → T^{n+1}D` through which
`D → T^{n+1}D` factors, each inducing zero on `Hom(S⟦i⟧, -)`, and `P_n` in `thick(S)`. -/
structure TwistUnits (Z : SphericalTwistData k C) where
  /-- The unit `TⁿD → T^{n+1}D`. -/
  unit : ∀ n D, Z.twistPow n D ⟶ Z.twistPow (n + 1) D
  /-- `D → T^{n+1}D` is `D → TⁿD` followed by the unit. A property of the twist functor: the
  library has no spherical twist functor yet. -/
  twistMap_succ : ∀ n D, Z.Admissible D → Z.twistMap (n + 1) D = Z.twistMap n D ≫ unit n D
  /-- The unit kills every map from a shift of `S`: its fibre is `Hom^*(S, TⁿD) ⊗ S`, and the
  evaluation is onto on `Hom^*(S, -)` (Seidel–Thomas). A property of the twist functor: the
  library has no spherical twist functor yet. -/
  unit_ghost : ∀ n D, Z.Admissible D → ∀ (i : ℤ) (g : Z.S⟦i⟧ ⟶ Z.twistPow n D),
    g ≫ unit n D = 0
  /-- `P_n` lies in a level of `thick(S)`: it is built from shifts of `S` by the octahedral
  axiom. A property of the twist functor: the library has no spherical twist functor yet. -/
  cone_thick : ∀ n D, Z.Admissible D → ∃ ℓ, ObjectProperty.thickLevel Z.S ℓ (Z.cone n D)

namespace ObjectProperty

variable {P : ObjectProperty C}

omit [Linear k C] [∀ (X Y : C) (j : ℤ), FiniteDimensional k (ShiftedHom X Y j)] [HasZeroObject C]
  [HasShift C ℤ] [∀ n : ℤ, (CategoryTheory.shiftFunctor C n).Additive] [Pretriangulated C] in
/-- A composite of `n + 1` ghosts followed by one more ghost is a composite of `n + 2` ghosts. -/
lemma isGhostComp_comp_isGhost {n : ℕ} {X Y Z : C} {f : X ⟶ Y} {g : Y ⟶ Z}
    (hf : P.IsGhostComp n f) (hg : P.IsGhost g) : P.IsGhostComp (n + 1) (f ≫ g) := by
  induction n generalizing X Y f with
  | zero => exact ⟨Y, f, g, hf, hg, rfl⟩
  | succ n ih =>
    obtain ⟨W, f₁, f₂, h₁, h₂, rfl⟩ := hf
    exact ⟨W, f₁, f₂ ≫ g, h₁, ih h₂ hg, (Category.assoc _ _ _)⟩

end ObjectProperty

namespace TwistUnits

variable {Z : SphericalTwistData k C} (U : TwistUnits Z)
include U

/-- The composite `TᵐD → T^{m+k}D` of `k` units. -/
def unitComp (D : C) (m : ℕ) : (k : ℕ) → (Z.twistPow m D ⟶ Z.twistPow (m + k) D)
  | 0 => 𝟙 _
  | k + 1 => unitComp D m k ≫ U.unit (m + k) D

omit [∀ (X Y : C) (j : ℤ), FiniteDimensional k (ShiftedHom X Y j)] in
/-- `D → T^{m+k}D` is `D → TᵐD` followed by `k` units. -/
theorem twistMap_add {D : C} (hD : Z.Admissible D) (m : ℕ) :
    ∀ k : ℕ, Z.twistMap (m + k) D = Z.twistMap m D ≫ U.unitComp D m k
  | 0 => (Category.comp_id _).symm
  | k + 1 => by
    have h := U.twistMap_succ (m + k) D hD
    rw [twistMap_add hD m k, Category.assoc] at h
    exact h

omit [∀ (X Y : C) (j : ℤ), FiniteDimensional k (ShiftedHom X Y j)] in
/-- The composite of `ℓ + 1` units is a composite of `ℓ + 1` ghosts for the first level of
`thick(S)`. -/
theorem isGhostComp_unitComp {D : C} (hD : Z.Admissible D) (m : ℕ) :
    ∀ ℓ : ℕ, (ObjectProperty.shiftSum Z.S).IsGhostComp ℓ (U.unitComp D m (ℓ + 1))
  | 0 => by
    change (ObjectProperty.shiftSum Z.S).IsGhost (𝟙 _ ≫ U.unit (m + 0) D)
    rw [Category.id_comp]
    exact ObjectProperty.isGhost_shiftSum (U.unit_ghost _ D hD)
  | ℓ + 1 => ObjectProperty.isGhostComp_comp_isGhost (isGhostComp_unitComp hD m ℓ)
      (ObjectProperty.isGhost_shiftSum (U.unit_ghost _ D hD))

omit [∀ (X Y : C) (j : ℤ), FiniteDimensional k (ShiftedHom X Y j)] in
/-- **The ghost lemma for the twist.** `D → TⁿD` kills `Hom(W, D)` for `W` in the `ℓ`-th level of
`thick(S)` once `n > ℓ`. -/
theorem comp_twistMap_eq_zero {D : C} (hD : Z.Admissible D) {ℓ : ℕ} {W : C}
    (hW : ObjectProperty.thickLevel Z.S ℓ W) (b : W ⟶ D) {n : ℕ} (hn : ℓ < n) :
    b ≫ Z.twistMap n D = 0 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + (ℓ + 1) := ⟨n - (ℓ + 1), by lia⟩
  rw [U.twistMap_add hD m (ℓ + 1), ← Category.assoc]
  exact ObjectProperty.comp_eq_zero_of_thickLevel ℓ hW (U.isGhostComp_unitComp hD m ℓ) _

omit [∀ (X Y : C) (j : ℤ), FiniteDimensional k (ShiftedHom X Y j)] in
/-- **The kernels grow**: a map killed by `D → TⁿD` is killed by `D → T^{n+1}D`. -/
theorem kerTwist_mono {D : C} (hD : Z.Admissible D) (E : C) (j : ℤ) :
    Monotone fun n => Z.kerTwist n D E j := by
  refine monotone_nat_of_le_succ fun n f hf => ?_
  rw [SphericalTwistData.mem_kerTwist] at hf ⊢
  rw [U.twistMap_succ n D hD, Functor.map_comp, ← Category.assoc, hf, zero_comp]

/-- **`r_n` does not fall.** -/
theorem rankDefect_mono {D : C} (hD : Z.Admissible D) (E : C) :
    Monotone fun n => Z.rankDefect n D E := by
  refine monotone_nat_of_le_succ fun n => ?_
  simp only [Z.rankDefect_eq_coneRank hD E]
  exact_mod_cast SphericalTwistData.poincareOne_le_of_le fun j => by
    rw [Z.coneRank_eq_finrank_kerTwist hD, Z.coneRank_eq_finrank_kerTwist hD]
    exact Submodule.finrank_mono (U.kerTwist_mono hD E j n.le_succ)

omit [∀ (X Y : C) (j : ℤ), FiniteDimensional k (ShiftedHom X Y j)] in
/-- **A map is killed by some `D → TⁿD` exactly when it factors through `thick(S)`.** -/
theorem exists_comp_eq_zero_iff {D : C} (hD : Z.Admissible D) {E : C} {j : ℤ}
    (f : E ⟶ D⟦j⟧) : (∃ n, f ≫ (Z.twistMap n D)⟦j⟧' = 0) ↔ ThroughThick Z.S f := by
  constructor
  · rintro ⟨n, hn⟩
    obtain ⟨g, rfl⟩ := coyoneda_exact₂_shift _ (Z.distinguished n D hD) j f hn
    obtain ⟨ℓ, hℓ⟩ := U.cone_thick n D hD
    exact ⟨ℓ, _, hℓ, g, Z.coneMap n D, rfl⟩
  · rintro ⟨ℓ, W, hW, a, b, rfl⟩
    refine ⟨ℓ + 1, ?_⟩
    rw [Category.assoc, ← Functor.map_comp, U.comp_twistMap_eq_zero hD hW b (by lia),
      Functor.map_zero, comp_zero]

omit [∀ (X Y : C) (j : ℤ), FiniteDimensional k (ShiftedHom X Y j)] in
/-- **`I_S` is the set of maps through `thick(S)`.** -/
theorem mem_throughThick_iff {D : C} (hD : Z.Admissible D) {E : C} {j : ℤ}
    (f : ShiftedHom E D j) : f ∈ Z.throughThick D E j ↔ ThroughThick Z.S f := by
  rw [SphericalTwistData.throughThick,
    Submodule.mem_iSup_of_directed _ (U.kerTwist_mono hD E j).directed_le]
  exact U.exists_comp_eq_zero_iff hD f

/-- The kernels stabilize at `I_S`. -/
theorem exists_kerTwist_eq {D : C} (hD : Z.Admissible D) (E : C) (j : ℤ) :
    ∃ N, ∀ n, N ≤ n → Z.kerTwist n D E j = Z.throughThick D E j := by
  obtain ⟨N, hN⟩ := (monotone_stabilizes_iff_noetherian.mpr inferInstance)
    ⟨fun n => Z.kerTwist n D E j, U.kerTwist_mono hD E j⟩
  refine ⟨N, fun n hn => le_antisymm (Z.kerTwist_le_throughThick n D E j) ?_⟩
  refine iSup_le fun m => ?_
  rcases le_total m N with h | h
  · exact (U.kerTwist_mono hD E j h).trans (U.kerTwist_mono hD E j hn)
  · exact (le_of_eq (hN m h).symm).trans (U.kerTwist_mono hD E j hn)

/-- **`r_∞ = dim I_S`**: for `n` large, `r_n = Σ_j dim I_S(E, D⟦j⟧)`. -/
theorem eventually_rankDefect_eq {D : C} (hD : Z.Admissible D) (E : C) :
    ∃ N, ∀ n, N ≤ n → Z.rankDefect n D E = Z.throughThickTotal D E := by
  classical
  let s := (Z.support_finite E D).toFinset
  choose N hN using fun j => U.exists_kerTwist_eq hD E j
  refine ⟨s.sup N, fun n hn => ?_⟩
  rw [Z.rankDefect_eq_coneRank hD E, SphericalTwistData.throughThickTotal]
  congr 1
  congr 1
  ext j
  rw [Z.coneRank_eq_finrank_kerTwist hD]
  change _ = finrank k (Z.throughThick D E j)
  by_cases hj : j ∈ s
  · rw [hN j n ((Finset.le_sup hj).trans hn)]
  · have h0 : finrank k (ShiftedHom E D j) = 0 := by
      simpa [s] using hj
    have h1 := (Submodule.finrank_le (Z.kerTwist n D E j)).trans h0.le
    have h2 := (Submodule.finrank_le (Z.throughThick D E j)).trans h0.le
    lia

/-- **With equality for `n` large**: `h(E, TⁿD) = h(E, D) + n h(E, S) h(S, D) - 2 dim I_S`. So
the inequality `h(E, TⁿD) ≥ n h(E, S) h(S, D)` holds for all `n` exactly when
`2 dim I_S ≤ h(E, D)`. -/
theorem eventually_totalHom_twistPow {D : C} (hD : Z.Admissible D) (E : C) :
    ∃ N, ∀ n, N ≤ n → (Z.totalHom E (Z.twistPow n D) : ℤ) =
      Z.totalHom E D + n * Z.totalHom E Z.S * Z.totalHom Z.S D -
        2 * Z.throughThickTotal D E := by
  obtain ⟨N, hN⟩ := U.eventually_rankDefect_eq hD E
  exact ⟨N, fun n hn => by rw [Z.totalHom_twistPow hD E, hN n hn]⟩

end TwistUnits

end CategoryTheory.Pretriangulated
