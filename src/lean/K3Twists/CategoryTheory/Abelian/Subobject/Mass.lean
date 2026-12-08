/-
Copyright (c) 2026 Chris Dare. All rights reserved.
Released under the MIT license.
-/
import K3Twists.CategoryTheory.Abelian.Subobject.Valuation
import K3Twists.CategoryTheory.Triangulated.TStructure.AbelianSubcategory
import Mathlib.CategoryTheory.Subobject.ArtinianObject
import Mathlib.Basic.Real.Basic

/-!
# Finite length from a mass

Let `C` be an abelian category and `m : C → ℝ` a **mass**: additive on short exact sequences,
positive on nonzero objects, and taking only finitely many values below each bound. Then every
object of `C` has finite length: its subobjects satisfy both chain conditions.

This is the situation of the objects of one phase of a stability condition, with the mass
`|Z(E)|`: by the support property only finitely many classes of semistable objects have mass
below a given bound. Over a field the objects of one phase in a family form an abelian
subcategory of a triangulated category in the sense of Beilinson–Bernstein–Deligne
(`ObjectProperty.IsAbelianSubcategory`), with the distinguished triangles as short exact
sequences; a mass additive on these triangles then gives finite length there as well.

## Main results

* `Subobject.strictMono_mass`: a positive additive function is strictly monotone on the
  subobjects of every object.
* `isNoetherianObject_of_mass`, `isArtinianObject_of_mass`: **every object has finite length.**
* `ObjectProperty.IsAbelianSubcategory.isNoetherianObject_of_mass`,
  `ObjectProperty.IsAbelianSubcategory.isArtinianObject_of_mass`: the same for an abelian
  subcategory of a triangulated category, with a mass additive on its distinguished triangles.

## Tags

finite length, Artinian object, Noetherian object, mass, abelian subcategory
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated

namespace CategoryTheory

section Abelian

variable {C : Type*} [Category C] [Abelian C] {m : C → ℝ}

namespace Subobject

/-- **A positive additive function is strictly monotone on subobjects.** -/
theorem strictMono_mass (hm : ∀ S : ShortComplex C, S.ShortExact → m S.X₂ = m S.X₁ + m S.X₃)
    (hpos : ∀ X : C, ¬IsZero X → 0 < m X) {X : C} :
    StrictMono fun A : Subobject X => m (A : C) := by
  intro A B hAB
  have hle := hAB.le
  have hadd := additive_cokernel_ofLE hm hle
  have hnz : ¬IsZero (cokernel (ofLE A B hle)) := fun hz =>
    hAB.ne (eq_of_le_of_isZero_cokernel hle hz)
  dsimp only
  linarith [hpos _ hnz]

end Subobject

/-- The masses of the subobjects of `X` lie in a finite set. -/
theorem finite_range_mass_subobject
    (hm : ∀ S : ShortComplex C, S.ShortExact → m S.X₂ = m S.X₁ + m S.X₃)
    (hpos : ∀ X : C, ¬IsZero X → 0 < m X) (hfin : ∀ b : ℝ, {x | ∃ X : C, m X = x ∧ x ≤ b}.Finite)
    (X : C) : (Set.range fun A : Subobject X => m (A : C)).Finite := by
  refine (hfin (m ((⊤ : Subobject X) : C))).subset ?_
  rintro _ ⟨A, rfl⟩
  exact ⟨A, rfl, (Subobject.strictMono_mass hm hpos).monotone le_top⟩

/-- The mass of a subobject, as a map to the finite set of masses of subobjects. -/
private def massCod (X : C) : Subobject X → Set.range fun A : Subobject X => m (A : C) :=
  fun A => ⟨m (A : C), A, rfl⟩

private theorem strictMono_massCod
    (hm : ∀ S : ShortComplex C, S.ShortExact → m S.X₂ = m S.X₁ + m S.X₃)
    (hpos : ∀ X : C, ¬IsZero X → 0 < m X) (X : C) : StrictMono (massCod (m := m) X) :=
  fun _ _ h => Subobject.strictMono_mass hm hpos h

/-- **Every object is Noetherian** for a mass with finitely many values below each bound. -/
theorem isNoetherianObject_of_mass
    (hm : ∀ S : ShortComplex C, S.ShortExact → m S.X₂ = m S.X₁ + m S.X₃)
    (hpos : ∀ X : C, ¬IsZero X → 0 < m X) (hfin : ∀ b : ℝ, {x | ∃ X : C, m X = x ∧ x ≤ b}.Finite)
    (X : C) : IsNoetherianObject X := by
  have : Finite (Set.range fun A : Subobject X => m (A : C)) :=
    (finite_range_mass_subobject hm hpos hfin X).to_subtype
  have : WellFoundedGT (Subobject X) := (strictMono_massCod hm hpos X).dual.wellFoundedLT
  exact ⟨‹WellFoundedGT (Subobject X)›⟩

/-- **Every object is Artinian** for a mass with finitely many values below each bound. -/
theorem isArtinianObject_of_mass
    (hm : ∀ S : ShortComplex C, S.ShortExact → m S.X₂ = m S.X₁ + m S.X₃)
    (hpos : ∀ X : C, ¬IsZero X → 0 < m X) (hfin : ∀ b : ℝ, {x | ∃ X : C, m X = x ∧ x ≤ b}.Finite)
    (X : C) : IsArtinianObject X := by
  have : Finite (Set.range fun A : Subobject X => m (A : C)) :=
    (finite_range_mass_subobject hm hpos hfin X).to_subtype
  have : WellFoundedLT (Subobject X) := (strictMono_massCod hm hpos X).wellFoundedLT
  exact ⟨‹WellFoundedLT (Subobject X)›⟩

end Abelian

namespace ObjectProperty.IsAbelianSubcategory

variable {C : Type*} [Category C] [HasZeroObject C] [HasShift C ℤ] [Preadditive C]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] [IsTriangulated C]
  {P : ObjectProperty C} [P.IsAbelianSubcategory] {m : C → ℝ}

/-- A mass additive on the distinguished triangles of `P` is additive on its short exact
sequences. -/
theorem mass_shortExact
    (hm : ∀ T ∈ distTriang C, P T.obj₁ → P T.obj₂ → P T.obj₃ → m T.obj₂ = m T.obj₁ + m T.obj₃)
    (S : ShortComplex P.FullSubcategory) (hS : letI := abelian P; S.ShortExact) :
    m S.X₂.obj = m S.X₁.obj + m S.X₃.obj := by
  obtain ⟨δ, hT⟩ := exists_distTriang_of_shortExact hS
  exact hm _ hT S.X₁.property S.X₂.property S.X₃.property

omit [HasZeroObject C] [HasShift C ℤ] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]
  [IsTriangulated C] [P.IsAbelianSubcategory] in
/-- An object of `P` which is zero in `C` is zero in `P`. -/
theorem isZero_of_isZero_obj {X : P.FullSubcategory} (h : IsZero X.obj) : IsZero X := by
  rw [IsZero.iff_id_eq_zero]
  exact P.ι.map_injective (by simpa using h.eq_of_src (𝟙 X.obj) 0)

/-- **Every object of `P` is Noetherian** for a mass additive on the distinguished triangles of
`P`, positive on its nonzero objects, with finitely many values below each bound. -/
theorem isNoetherianObject_of_mass
    (hm : ∀ T ∈ distTriang C, P T.obj₁ → P T.obj₂ → P T.obj₃ → m T.obj₂ = m T.obj₁ + m T.obj₃)
    (hpos : ∀ X : C, P X → ¬IsZero X → 0 < m X)
    (hfin : ∀ b : ℝ, {x | ∃ X : C, P X ∧ m X = x ∧ x ≤ b}.Finite) (X : P.FullSubcategory) :
    IsNoetherianObject X := by
  letI := abelian P
  refine CategoryTheory.isNoetherianObject_of_mass (m := fun Y : P.FullSubcategory => m Y.obj)
    (mass_shortExact hm) (fun Y hY => hpos _ Y.property fun h => hY (isZero_of_isZero_obj h))
    (fun b => (hfin b).subset ?_) X
  rintro _ ⟨Y, rfl, hb⟩
  exact ⟨Y.obj, Y.property, rfl, hb⟩

/-- **Every object of `P` is Artinian** under the hypotheses of `isNoetherianObject_of_mass`. -/
theorem isArtinianObject_of_mass
    (hm : ∀ T ∈ distTriang C, P T.obj₁ → P T.obj₂ → P T.obj₃ → m T.obj₂ = m T.obj₁ + m T.obj₃)
    (hpos : ∀ X : C, P X → ¬IsZero X → 0 < m X)
    (hfin : ∀ b : ℝ, {x | ∃ X : C, P X ∧ m X = x ∧ x ≤ b}.Finite) (X : P.FullSubcategory) :
    IsArtinianObject X := by
  letI := abelian P
  refine CategoryTheory.isArtinianObject_of_mass (m := fun Y : P.FullSubcategory => m Y.obj)
    (mass_shortExact hm) (fun Y hY => hpos _ Y.property fun h => hY (isZero_of_isZero_obj h))
    (fun b => (hfin b).subset ?_) X
  rintro _ ⟨Y, rfl, hb⟩
  exact ⟨Y.obj, Y.property, rfl, hb⟩

end ObjectProperty.IsAbelianSubcategory

end CategoryTheory
