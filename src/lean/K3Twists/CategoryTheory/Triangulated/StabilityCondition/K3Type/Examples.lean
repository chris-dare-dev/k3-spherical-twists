/-
Copyright (c) 2026 Chris Dare. All rights reserved.
Released under the MIT license.
-/
import K3Twists.CategoryTheory.Triangulated.StabilityCondition.K3Type.Basic
import Mathlib.LinearAlgebra.FreeModule.Finite.Basic

/-!
# Families of K3 type from the literature

The conditions of a family of K3 type reduce to a few statements about one class at a time,
which is how they are proved in the examples:

* **condition (b)** follows from Serre duality: a stable object `F` has `Hom(F, F) = ℂ`, so its
  class satisfies `v(F)² = dim Hom¹(F, F) - 2`, and `dim Hom¹(F, F)` is even. On an even lattice the
  class therefore lies in `C⁺` or has square `-2`; if moreover no stable object is rigid, as on an
  abelian surface, its square is non-negative;
* **condition (c)** reduces to primitive classes, because a nonzero class is a positive multiple
  of a primitive class (`exists_eq_nsmul_isPrimitive`) and a direct sum of copies of a semistable
  object is semistable; and it reduces to a dense set of stability conditions, because carrying a
  semistable object of a given class is a closed condition on a connected component.

`Inputs` collects these statements as fields, with the theorems of the literature which give them
for the distinguished components of projective K3 surfaces, of twisted projective K3 surfaces and
of the Kuznetsov components of cubic and Gushel–Mukai fourfolds; `Inputs.isOfK3Type` proves that
the family is of K3 type with `Δ` the set of all classes of square `-2`. `AbelianInputs` does the
same for an abelian surface with `Δ` empty (`AbelianInputs.isOfK3Type`).

None of these categories is constructed in Lean; the fields record what the cited theorems give.

## Main definitions

* `K3Type.IsPrimitive w`: `w` is nonzero and not a proper multiple.
* `K3Type.Inputs`: the inputs for an even lattice with `Δ` the classes of square `-2`.
* `K3Type.AbelianInputs`: the inputs for an abelian surface.

## Main statements

* `K3Type.exists_eq_nsmul_isPrimitive`: in a free abelian group of finite rank every nonzero
  element is a positive multiple of a primitive one.
* `K3Type.Inputs.isOfK3Type`, `K3Type.AbelianInputs.isOfK3Type`.
-/

open Set PositiveConeGauge

noncomputable section

namespace K3Type

section Primitive

variable {Λ : Type*} [AddCommGroup Λ]

/-- `w` is **primitive**: nonzero and not a multiple `n • u` with `n ≥ 2`. -/
def IsPrimitive (w : Λ) : Prop :=
  w ≠ 0 ∧ ∀ (n : ℕ) (u : Λ), w = n • u → n = 1

/-- **Primitive decomposition.** In a free abelian group of finite rank every nonzero element is
`n • u` with `n ≥ 1` and `u` primitive. -/
theorem exists_eq_nsmul_isPrimitive [Module.Free ℤ Λ] [Module.Finite ℤ Λ] {w : Λ} (hw : w ≠ 0) :
    ∃ n : ℕ, 0 < n ∧ ∃ u : Λ, IsPrimitive u ∧ w = n • u := by
  classical
  let b := Module.Free.chooseBasis ℤ Λ
  -- A nonzero coordinate of `w` bounds every `n` with `w ∈ n • Λ`.
  obtain ⟨i, hi⟩ : ∃ i, b.repr w i ≠ 0 := by
    by_contra h
    push Not at h
    exact hw (b.ext_elem fun i => by simp [h i])
  have hbound : ∀ (n : ℕ) (u : Λ), w = n • u → n ≤ (b.repr w i).natAbs := by
    intro n u hu
    have : b.repr w i = n * b.repr u i := by
      rw [hu, map_nsmul, Finsupp.smul_apply, nsmul_eq_mul]
    have hdvd : (n : ℤ) ∣ b.repr w i := ⟨_, this⟩
    exact Nat.le_of_dvd (Int.natAbs_pos.mpr hi) (Int.natCast_dvd.mp hdvd)
  -- Take the largest such `n`.
  let P : ℕ → Prop := fun n => 0 < n ∧ ∃ u : Λ, w = n • u
  have hP1 : P 1 := ⟨one_pos, w, by simp⟩
  have hPb : ∀ n, P n → n ≤ (b.repr w i).natAbs := fun n hn => by
    obtain ⟨_, u, hu⟩ := hn
    exact hbound n u hu
  let N := Nat.findGreatest P (b.repr w i).natAbs
  have hN : P N := Nat.findGreatest_spec (hPb 1 hP1) hP1
  obtain ⟨hNpos, u, hu⟩ := hN
  refine ⟨N, hNpos, u, ⟨?_, fun m u' hu' => ?_⟩, hu⟩
  · rintro rfl; exact hw (by simp [hu])
  · have hm0 : m ≠ 0 := by rintro rfl; exact hw (by simp [hu, hu'])
    have hPm : P (N * m) := ⟨Nat.mul_pos hNpos (Nat.pos_of_ne_zero hm0), u', by
      rw [hu, hu', smul_smul, mul_comm]⟩
    have hle : N * m ≤ N := Nat.le_findGreatest (hPb _ hPm) hPm
    have : m ≤ 1 := by
      by_contra h
      push Not at h
      nlinarith
    omega

end Primitive

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
variable {Stab Λ : Type*} [AddCommGroup Λ]

/-- The classes of square `-2`. -/
def roots (D : ClassData Stab Λ V) (B : LinearMap.BilinForm ℝ V) : Set Λ :=
  {w | B (D.ι w) (D.ι w) = -2}

/-- **The inputs for a family of K3 type with all roots.** The family has class data `D` and the
lattice carries the even form `B` (the negative of the Euler form). The fields are what the
literature gives for the distinguished components of projective K3 surfaces (Bridgeland,
*Stability conditions on K3 surfaces*, Theorem 1.1; Bayer–Macrì, *Projectivity and
birational geometry of Bridgeland moduli spaces*, Theorem 6.8), of twisted projective K3 surfaces
(Huybrechts–Macrì–Stellari, *Stability conditions for generic K3 categories*, Section 3.1 and
Proposition 3.10; Bayer–Macrì, *MMP for moduli of sheaves on K3s via wall-crossing*,
Theorems 2.10 and 2.15), of the Kuznetsov components of cubic fourfolds
(Bayer–Lahoz–Macrì–Stellari, *Stability conditions on Kuznetsov components*, Proposition and
Definition 9.5, Propositions 9.9, 9.10; Bayer–Lahoz–Macrì–Nuer–Perry–Stellari, *Stability
conditions in families*, Theorems 29.1, 29.2 and Lemma 12.13) and of Gushel–Mukai fourfolds
(Perry–Pertusi–Zhao, *Stability conditions and moduli spaces for Kuznetsov components of
Gushel–Mukai varieties*, Theorems 1.4, 1.5 and 4.13). -/
structure Inputs (D : ClassData Stab Λ V) (B : LinearMap.BilinForm ℝ V) [TopologicalSpace Stab]
    where
  /-- The form is even on the lattice. -/
  even : ∀ w : Λ, ∃ k : ℤ, B (D.ι w) (D.ι w) = 2 * k
  /-- The rows of every central charge span a positive definite plane: the description of the
  image of the central charge map (the covering theorems cited above). -/
  isPositivePlane : ∀ σ, IsPositivePlane B (D.Z σ)
  /-- Serre duality with `Hom(F, F) = ℂ`: the class of a stable object has square
  `dim Hom¹(F, F) - 2 ≥ -2`. -/
  neg_two_le : ∀ σ w, D.IsStableClass σ w → -2 ≤ B (D.ι w) (D.ι w)
  /-- A direct sum of `n` copies of a semistable object is semistable. -/
  nsmul : ∀ σ w (n : ℕ), 0 < n → D.IsSemistableClass σ w → D.IsSemistableClass σ (n • w)
  /-- Every nonzero class is a positive multiple of a primitive class (the lattice is free of
  finite rank: `exists_eq_nsmul_isPrimitive`). -/
  exists_primitive : ∀ w : Λ, w ≠ 0 → ∃ n : ℕ, 0 < n ∧ ∃ u : Λ, IsPrimitive u ∧ w = n • u
  /-- Non-empty moduli at generic stability conditions: for a primitive class of square at least
  `-2` the stability conditions with a semistable object of that class are dense (the
  non-emptiness theorems cited above, and the density of the stability conditions generic for a
  class, Bayer–Lahoz–Macrì–Nuer–Perry–Stellari, Lemma 12.13). -/
  dense_semistable : ∀ w, IsPrimitive w → -2 ≤ B (D.ι w) (D.ι w) →
    Dense {σ | D.IsSemistableClass σ w}
  /-- Carrying a semistable object of a given class is a closed condition on a connected
  component: a class which is semistable on a dense set is semistable everywhere. -/
  semistable_of_dense : ∀ w, Dense {σ | D.IsSemistableClass σ w} → ∀ σ, D.IsSemistableClass σ w

namespace Inputs

variable {D : ClassData Stab Λ V} {B : LinearMap.BilinForm ℝ V} [TopologicalSpace Stab]
  (I : Inputs D B)

include I in
/-- On an even lattice a class of square at least `-2` lies in `C⁺` or has square `-2`. -/
theorem mem_posCone_or_roots {w : Λ} (hw : -2 ≤ B (D.ι w) (D.ι w)) :
    D.ι w ∈ posCone B ∨ w ∈ roots D B := by
  obtain ⟨k, hk⟩ := I.even w
  rcases le_or_gt 0 (B (D.ι w) (D.ι w)) with h | h
  · exact Or.inl h
  · right
    have hk' : k = -1 := by
      have h1 : (-1 : ℝ) ≤ k := by linarith
      have h2 : (k : ℝ) < 0 := by linarith
      have h1' : -1 ≤ k := by exact_mod_cast h1
      have h2' : k < 0 := by exact_mod_cast h2
      omega
    simp [roots, hk, hk']

include I in
theorem semistable_primitive {u : Λ} (hu : IsPrimitive u) (h2 : -2 ≤ B (D.ι u) (D.ι u))
    (σ : Stab) : D.IsSemistableClass σ u :=
  I.semistable_of_dense u (I.dense_semistable u hu h2) σ

include I in
/-- **A family with these inputs is of K3 type**, with `Δ` the set of all classes of square
`-2`. -/
theorem isOfK3Type : IsOfK3Type D B (roots D B) where
  neg_mem δ hδ := by simpa [roots] using hδ
  sq_eq δ hδ := hδ
  isPositivePlane := I.isPositivePlane
  stable_mem σ w hw := I.mem_posCone_or_roots (I.neg_two_le σ w hw)
  semistable σ w hw := by
    have hw0 : w ≠ 0 := by
      rcases hw with hw | hw
      · exact hw.1
      · rintro rfl; simp [roots] at hw
    obtain ⟨n, hn, u, hu, rfl⟩ := I.exists_primitive w hw0
    have hsq : B (D.ι (n • u)) (D.ι (n • u)) = (n : ℝ) ^ 2 * B (D.ι u) (D.ι u) := by
      rw [map_nsmul, ← Nat.cast_smul_eq_nsmul ℝ]
      simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]; ring
    have hnpos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    -- The primitive class has square at least `-2`.
    have h2 : -2 ≤ B (D.ι u) (D.ι u) := by
      rcases hw with ⟨-, hC⟩ | hΔ
      · have : 0 ≤ (n : ℝ) ^ 2 * B (D.ι u) (D.ι u) := hsq ▸ hC
        have : 0 ≤ B (D.ι u) (D.ι u) := (mul_nonneg_iff_of_pos_left (pow_pos hnpos 2)).mp this
        linarith
      · have h : (n : ℝ) ^ 2 * B (D.ι u) (D.ι u) = -2 := hsq ▸ hΔ
        have h1 : (1 : ℝ) ≤ (n : ℝ) ^ 2 := by
          have : (1 : ℝ) ≤ n := by exact_mod_cast hn
          nlinarith
        nlinarith
    exact I.nsmul σ u n hn (I.semistable_primitive hu h2 σ)

end Inputs

/-- **The inputs for an abelian surface.** The form is the negative of the Euler form on the
numerical lattice. The fields: the central charge map makes the distinguished component the
universal cover of a set of charges whose rows span positive definite planes (Bridgeland,
*Stability conditions on K3 surfaces*, Theorem 15.2); a stable object `F` has
`v(F)² = dim Hom¹(F, F) - 2` with `dim Hom¹(F, F)` even, and it is not rigid because there are no
spherical objects (ibid., Lemma 15.1); a shift turns a class `v` into `-v`; and every primitive
class of non-negative square has `v` or `-v` semistable at every stability condition, from the
theorems of Mukai on semi-homogeneous bundles (as stated by Orlov, *On equivalences of derived
categories of coherent sheaves on abelian varieties*, Propositions 2.4, 4.5, 4.6), the
primitivity of their classes (Yanagihara–Yoshioka, Fact 2.10) and the existence of stable
objects at rational stability conditions (Minamide–Yanagida–Yoshioka, Lemma 5.3.4). -/
structure AbelianInputs (D : ClassData Stab Λ V) (B : LinearMap.BilinForm ℝ V) where
  isPositivePlane : ∀ σ, IsPositivePlane B (D.Z σ)
  /-- Serre duality: the class of a stable object has square `e - 2` with `e = dim Hom¹(F, F)`
  even and, as there are no spherical objects, nonzero. -/
  ext_one : ∀ σ w, D.IsStableClass σ w →
    ∃ e : ℕ, Even e ∧ e ≠ 0 ∧ B (D.ι w) (D.ι w) = e - 2
  /-- A direct sum of `n` copies of a semistable object is semistable. -/
  nsmul : ∀ σ w (n : ℕ), 0 < n → D.IsSemistableClass σ w → D.IsSemistableClass σ (n • w)
  /-- The shift of a semistable object is semistable, of the opposite class. -/
  neg : ∀ σ w, D.IsSemistableClass σ w → D.IsSemistableClass σ (-w)
  exists_primitive : ∀ w : Λ, w ≠ 0 → ∃ n : ℕ, 0 < n ∧ ∃ u : Λ, IsPrimitive u ∧ w = n • u
  /-- A primitive class of non-negative square, or its negative, is semistable everywhere. -/
  semistable_or_neg : ∀ σ w, IsPrimitive w → 0 ≤ B (D.ι w) (D.ι w) →
    D.IsSemistableClass σ w ∨ D.IsSemistableClass σ (-w)

namespace AbelianInputs

variable {D : ClassData Stab Λ V} {B : LinearMap.BilinForm ℝ V} (I : AbelianInputs D B)

include I in
/-- **An abelian surface is of K3 type** with `Δ` empty. -/
theorem isOfK3Type : IsOfK3Type D B ∅ where
  neg_mem δ hδ := hδ.elim
  sq_eq δ hδ := hδ.elim
  isPositivePlane := I.isPositivePlane
  stable_mem σ w hw := by
    left
    obtain ⟨e, ⟨k, rfl⟩, he, hsq⟩ := I.ext_one σ w hw
    rw [mem_posCone, hsq]
    have : 1 ≤ k := by omega
    have : (1 : ℝ) ≤ k := by exact_mod_cast this
    push_cast; linarith
  semistable σ w hw := by
    rcases hw with ⟨hw0, hC⟩ | hΔ
    · obtain ⟨n, hn, u, hu, rfl⟩ := I.exists_primitive w hw0
      have hsq : B (D.ι (n • u)) (D.ι (n • u)) = (n : ℝ) ^ 2 * B (D.ι u) (D.ι u) := by
        rw [map_nsmul, ← Nat.cast_smul_eq_nsmul ℝ]
        simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]; ring
      have hnpos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
      have hu0 : 0 ≤ B (D.ι u) (D.ι u) := by
        have : 0 ≤ (n : ℝ) ^ 2 * B (D.ι u) (D.ι u) := hsq ▸ hC
        exact (mul_nonneg_iff_of_pos_left (pow_pos hnpos 2)).mp this
      have hu' : D.IsSemistableClass σ u := by
        rcases I.semistable_or_neg σ u hu hu0 with h | h
        · exact h
        · simpa using I.neg σ _ h
      exact I.nsmul σ u n hn hu'
    · exact hΔ.elim

end AbelianInputs

end K3Type
