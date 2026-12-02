/-
Copyright (c) 2026 Chris Dare. All rights reserved.
Released under the MIT license.
-/
import K3Twists.CategoryTheory.Triangulated.StabilityCondition.Mass.TwistLimit

/-!
# Consistency models for the twist limit

Mathlib has no twist functors, so `TwistConeHypotheses` and `OrthogonalTwistConeHypotheses` have
no instance from real objects. In any pretriangulated category the zero centre is a consistency
model: the twist is the identity, every cell is zero, every count is zero and every object is a
probe. The twist limit then says `m(E) / k → 0`.

Built by `lake test`.
-/

namespace CategoryTheory.Triangulated.TwistLimitModel

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated Filter Topology
open scoped ZeroObject

variable {C : Type*} [Category C] [HasZeroObject C] [HasShift C ℤ]
  [Preadditive C] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] [IsTriangulated C]
  {Λ : Type*} [AddCommGroup Λ] {v : K₀ C →+ Λ}

omit [IsTriangulated C] in
lemma hasDistTriangle_of_isZero {X Y Z : C} (hX : IsZero X) (hY : IsZero Y) (hZ : IsZero Z) :
    HasDistTriangle X Y Z :=
  ⟨0, 0, 0, isomorphic_distinguished _ (contractible_distinguished (0 : C)) _
    (Triangle.isoMk _ _ (hX.iso (isZero_zero C)) (hY.iso (isZero_zero C))
      (hZ.iso (isZero_zero C)) (hX.eq_of_src _ _) (hY.eq_of_src _ _) (hZ.eq_of_src _ _))⟩

omit [IsTriangulated C] in
lemma hasDistTriangle_self (E : C) : HasDistTriangle E E (0 : C) :=
  ⟨_, _, _, contractible_distinguished E⟩

omit [IsTriangulated C] in
lemma isZero_biproduct_of_isEmpty {ι : Type*} [Fintype ι] [IsEmpty ι] (L : ι → C) :
    IsZero (⨁ L) :=
  (IsZero.iff_id_eq_zero _).2 (by rw [← biproduct.total]; simp)

omit [Pretriangulated C] [IsTriangulated C] in
lemma isZero_shift_zero (n : ℤ) : IsZero ((0 : C)⟦n⟧) :=
  (shiftFunctor C n).map_isZero (isZero_zero C)

/-- **The zero centre** is a consistency model of `TwistConeHypotheses`. -/
noncomputable def zeroCentre : TwistConeHypotheses (C := C) where
  centre := 0
  twist _ E := E
  cell _ := 0
  hom _ := 0
  IsProbe _ := True
  isZero_cell_zero := isZero_zero C
  cellOneIso := (isZero_zero C).iso (isZero_shift_zero 1)
  cell_add _ _ _ _ := hasDistTriangle_of_isZero (isZero_zero C) (isZero_zero C)
    (isZero_shift_zero _)
  cone_pos E _ _ _ := ⟨Fin.elim0, 0, hasDistTriangle_self E,
    ⟨(isZero_zero C).iso (isZero_biproduct_of_isEmpty _)⟩⟩
  cone_neg E _ _ _ := ⟨Fin.elim0, 0, hasDistTriangle_self E,
    ⟨(isZero_zero C).iso (isZero_biproduct_of_isEmpty _)⟩⟩

/-- The twist limit in the model: `m(E) / k → 0`. -/
example (σ : PreStabilityCondition.WithClassMap C v) (hσ : σ.MassSubadditive) (E : C) :
    Tendsto (fun k : ℕ => σ.mass E / k) atTop (𝓝 0) := by
  have hc : Tendsto (fun k : ℕ => σ.mass ((zeroCentre (C := C)).cell k) / k) atTop (𝓝 0) := by
    simp only [zeroCentre, σ.mass_of_isZero (isZero_zero C), zero_div]
    exact tendsto_const_nhds
  simpa [zeroCentre] using (zeroCentre.tendsto_mass_twist hσ hc (E := E) trivial).1

instance {ι : Type*} : IsEmpty (Σ _ : ι, Fin 0) := ⟨fun p => p.2.elim0⟩

/-- **The zero centres** are a consistency model of `OrthogonalTwistConeHypotheses`. -/
noncomputable def zeroCentres (ι : Type*) [Fintype ι] :
    OrthogonalTwistConeHypotheses (C := C) ι where
  centre _ := 0
  cell _ _ := 0
  hom _ _ := 0
  IsProbe _ := True
  twistProd _ E := E
  cone E _ _ _ := ⟨fun p => p.2.elim0, 0, hasDistTriangle_self E,
    ⟨(isZero_zero C).iso (isZero_biproduct_of_isEmpty _)⟩⟩

/-- The several-centre estimate in the model is `|m(E) - 0| ≤ m(E)`. -/
example (σ : PreStabilityCondition.WithClassMap C v) (hσ : σ.MassSubadditive) (E : C)
    (ι : Type*) [Fintype ι] (k : ι → ℕ) (hk : ∀ i, 1 ≤ k i) :
    |σ.mass E - ∑ i : ι, ((zeroCentres (C := C) ι).hom i E : ℝ) *
      σ.mass ((zeroCentres (C := C) ι).cell i (k i))| ≤ σ.mass E :=
  (zeroCentres ι).abs_mass_twistProd_sub_le hσ (E := E) trivial k hk

end CategoryTheory.Triangulated.TwistLimitModel
