/-
Copyright (c) 2026 Chris Dare. All rights reserved.
Released under the MIT license.
-/
import K3Twists.CategoryTheory.Triangulated.StabilityCondition.Endpoint

/-!
# Persistence of a Harder–Narasimhan filtration and its chamber

Let `E` have a Postnikov tower whose `j`-th factor is filtered by copies of one object `G j`
(for instance `G j ^ {⊕ n j}`). As long as each `G j` stays semistable and the phases of the
`G j` stay strictly decreasing, the triangles of the tower are the Harder–Narasimhan filtration of
`E`: nothing happens to the filtration until a generator is destabilized or two phases meet. This
file proves this for any family of slicings, and the converse which identifies the set of points
where the filtration keeps its triangles and its stable factors.

## Main results

* `CategoryTheory.Triangulated.Slicing.phase_eq_of_not_isZero`: a nonzero object is semistable
  of at most one phase.
* `CategoryTheory.Triangulated.PostnikovTower.toHNFiltration`: the HN filtration with the
  triangles of a tower whose factors are filtered by semistable generators of strictly decreasing
  phases.
* `CategoryTheory.Triangulated.PostnikovTower.exists_hnFiltration_of_stable`: **persistence**.
  For a family of slicings `s x` and a predicate `Stable x A` implying semistability of a phase
  `phase x A`, at every `x` where the generators are stable with strictly decreasing phases the
  tower is an HN filtration.
* `CategoryTheory.Triangulated.PostnikovTower.setOf_hnFiltration_eq`: **the chamber of a
  filtration.** When the factors are nonzero, the set of points where the tower is an HN filtration
  with stable generators is exactly the set where the generators are stable and their phases
  strictly decrease.

## Tags

Harder–Narasimhan filtration, Postnikov tower, slicing, wall, chamber
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated

universe u v w

namespace CategoryTheory.Triangulated

variable {C : Type u} [Category.{v} C] [HasZeroObject C] [HasShift C ℤ]
  [Preadditive C] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]

namespace Slicing

/-- **A nonzero object has at most one phase.** If `X` is semistable of phases `φ` and `ψ` and is
not zero, then `φ = ψ`: otherwise the identity of `X` vanishes by the vanishing of morphisms from
higher to lower phase. -/
theorem phase_eq_of_not_isZero (s : Slicing C) {φ ψ : ℝ} {X : C} (hX : ¬IsZero X)
    (hφ : s.P φ X) (hψ : s.P ψ X) : φ = ψ := by
  by_contra hne
  rcases lt_or_gt_of_ne hne with h | h
  · exact hX ((IsZero.iff_id_eq_zero X).2 (s.hom_vanishing ψ φ X X h hψ hφ (𝟙 X)))
  · exact hX ((IsZero.iff_id_eq_zero X).2 (s.hom_vanishing φ ψ X X h hφ hψ (𝟙 X)))

end Slicing

namespace PostnikovTower

variable [IsTriangulated C] {E : C} (T : PostnikovTower C E)

/-- The objects isomorphic to `A`. Its extension closure holds the objects filtered by copies of
`A`, among them the finite sums `A ^ {⊕ n}`. -/
def isoTo (A : C) : ObjectProperty C := fun X ↦ Nonempty (X ≅ A)

/-- Objects filtered by copies of a semistable object of phase `φ` are semistable of phase `φ`. -/
theorem semistable_of_isoTo (s : Slicing C) {φ : ℝ} {A X : C} (hA : s.P φ A)
    (hX : (isoTo A).extensionClosure X) : s.P φ X :=
  s.semistable_of_extensionClosure (fun _ hY ↦ (s.P φ).prop_of_iso hY.some.symm hA) hX

/-- **The HN filtration with the triangles of a tower.** If the `j`-th factor of `T` is filtered
by copies of `G j`, the object `G j` is semistable of phase `φ j`, and the phases `φ` strictly
decrease, then `T` with the phases `φ` is a Harder–Narasimhan filtration of `E`. -/
def toHNFiltration (s : Slicing C) (G : Fin T.n → C) (φ : Fin T.n → ℝ) (hφ : StrictAnti φ)
    (hG : ∀ j, s.P (φ j) (G j)) (hT : ∀ j, (isoTo (G j)).extensionClosure (T.factor j)) :
    HNFiltration C s.P E where
  toPostnikovTower := T
  φ := φ
  hφ := hφ
  semistable j := semistable_of_isoTo s (hG j) (hT j)

@[simp]
lemma toHNFiltration_toPostnikovTower (s : Slicing C) (G : Fin T.n → C) (φ : Fin T.n → ℝ)
    (hφ : StrictAnti φ) (hG : ∀ j, s.P (φ j) (G j))
    (hT : ∀ j, (isoTo (G j)).extensionClosure (T.factor j)) :
    (T.toHNFiltration s G φ hφ hG hT).toPostnikovTower = T :=
  rfl

variable {X : Type w} (s : X → Slicing C) (Stable : X → C → Prop) (phase : X → C → ℝ)

/-- **Persistence of a filtration.** Let `s x` be a family of slicings (the points of a path, or
of a cover of a space of stability conditions), and let `Stable x A` imply that `A` is
semistable of phase `phase x A` at `s x`. If the `j`-th factor of `T` is filtered by copies of
`G j`, then at every point where every `G j` is stable and the phases of the `G j` strictly
decrease, the triangles of `T` are a Harder–Narasimhan filtration of `E`. -/
theorem exists_hnFiltration_of_stable
    (hst : ∀ x A, Stable x A → (s x).P (phase x A) A)
    (G : Fin T.n → C) (hT : ∀ j, (isoTo (G j)).extensionClosure (T.factor j)) {x : X}
    (hG : ∀ j, Stable x (G j)) (hanti : StrictAnti fun j ↦ phase x (G j)) :
    ∃ F : HNFiltration C (s x).P E, F.toPostnikovTower = T :=
  ⟨T.toHNFiltration (s x) G _ hanti (fun j ↦ hst x _ (hG j)) hT, rfl⟩

/-- At a point where the generators are semistable, the phases of an HN filtration with the
triangles of `T` and nonzero factors are the phases of the generators. -/
theorem hnFiltration_φ_eq {x : X} (hst : ∀ x A, Stable x A → (s x).P (phase x A) A)
    (G : Fin T.n → C) (hT : ∀ j, (isoTo (G j)).extensionClosure (T.factor j))
    (hnz : ∀ j, ¬IsZero (T.factor j)) (hG : ∀ j, Stable x (G j))
    (F : HNFiltration C (s x).P E) (hF : F.toPostnikovTower = T) (j : Fin T.n) :
    F.φ (Fin.cast (congrArg PostnikovTower.n hF).symm j) = phase x (G j) := by
  subst hF
  exact (s x).phase_eq_of_not_isZero (hnz j) (F.semistable j)
    (semistable_of_isoTo (s x) (hst x _ (hG j)) (hT j))

/-- **The chamber of a filtration.** Let the `j`-th factor of `T` be nonzero and filtered by
copies of `G j`. The points at which the generators `G j` are stable and the triangles of `T` are
a Harder–Narasimhan filtration of `E` are exactly the points at which the generators are stable
and their phases strictly decrease. -/
theorem setOf_hnFiltration_eq (hst : ∀ x A, Stable x A → (s x).P (phase x A) A)
    (G : Fin T.n → C) (hT : ∀ j, (isoTo (G j)).extensionClosure (T.factor j))
    (hnz : ∀ j, ¬IsZero (T.factor j)) :
    {x | (∀ j, Stable x (G j)) ∧ ∃ F : HNFiltration C (s x).P E, F.toPostnikovTower = T} =
      {x | (∀ j, Stable x (G j)) ∧ StrictAnti fun j ↦ phase x (G j)} := by
  ext x
  refine ⟨fun ⟨hG, F, hF⟩ ↦ ⟨hG, ?_⟩, fun ⟨hG, hanti⟩ ↦
    ⟨hG, T.exists_hnFiltration_of_stable s Stable phase hst G hT hG hanti⟩⟩
  have h := T.hnFiltration_φ_eq s Stable phase hst G hT hnz hG F hF
  subst hF
  intro i j hij
  have hi := h i
  have hj := h j
  simp only [Fin.cast_eq_self] at hi hj
  change phase x (G j) < phase x (G i)
  rw [← hi, ← hj]
  exact F.hφ hij

end PostnikovTower

end CategoryTheory.Triangulated
