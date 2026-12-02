/-
Copyright (c) 2026 Chris Dare. All rights reserved.
Released under the MIT license.
-/
import K3Twists.CategoryTheory.Triangulated.StabilityCondition.Budget.StableFactors
import K3Twists.AlgebraicGeometry.Surface.K3.PicardRankOne.AnisotropicWall

/-!
# Rigid layers of at most two spheres at a plain wall

Let `W` be a named wall (`WallStep`) with budget `b` and let `E` be rigid, `e(E) = 0`: a spherical
object, say. Every HN factor of `E` at the wall is rigid (`MukaiBudget.rigid_factors`), and every
stable factor of every HN factor is rigid, by the rigid-factor lemma of Bayer–Bridgeland
(`MukaiBudget.StableFactorHypotheses.e_stableFactor_eq_zero`). So the stable factors of the layer
of phase `φ` are stable spheres of phase `φ` at the wall. If the charge of the wall is plain, a
phase has at most two sphere types (`WallStep.not_injective_fin_three`). Hence:

* `WallStep.rigid_layer_of_isPlain`: **at a plain wall every layer of a rigid object is a rigid
  layer of at most two spheres**: the layer is rigid, each of its stable factors is a stable
  sphere of its phase, and there are spheres `S`, `S'` with every stable factor isomorphic to `S`
  or to `S'`;
* `AlgebraicGeometry.K3.PicardRankOne.RankOneWall.rigid_layer`: the same in Picard rank one,
  where the charge of every wall is plain and the Gram hypotheses are the fields of
  `RankOneWall`.

## Status of the inputs

The rigid-factor lemma is the field of `MukaiBudget.StableFactorHypotheses` (Bayer–Bridgeland,
arXiv:1310.8266, Lemma 2.6 (a)), and Mukai's lemma stays the field of `MukaiBudget`. That a rigid
stable object has class of square `-2` (`v(S)² = e(S) - 2` for a stable object) and that distinct
stable spheres of one phase pair nonnegatively are hypotheses on the Gram matrix in the general
statement, as in `WallStep.card_sphereType_le_two`, and the fields `isRoot` and `pairing_nonneg` of
`RankOneWall` in Picard rank one. Stability at the wall in the sense of the slicing is assumed to
give stability in the sense of `WallStep.Stable` (both describe the simple objects of `P_w(φ)`).

## Tags

wall, spherical object, rigid layer, stable factor, plain stability condition
-/

open CategoryTheory CategoryTheory.Limits

universe w u u'

namespace CategoryTheory.Triangulated.WallStep

variable {C : Type u} [Category.{w} C] [HasZeroObject C] [HasShift C ℤ]
  [Preadditive C] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]
  {Λ : Type u'} [AddCommGroup Λ]
  {b : MukaiBudget C} {q : LinearMap.BilinForm ℤ Λ} {v : K₀ C →+ Λ}
  {carrier : Slicing C → ObjectProperty C} {t₁ t₂ : Slicing C}
  (W : WallStep b q v carrier t₁ t₂)

/-- **At most two sphere types among the factors of a tower.** If every factor of a tower of
objects is a stable sphere of phase `φ` at a plain wall, there are two spheres `S`, `S'` with
every factor isomorphic to `S` or to `S'`. -/
theorem exists_two_spheres_of_isPlain (hplain : W.wall.Z.IsPlain) {φ : ℝ}
    (hroot : ∀ i, W.gram φ i i = -2) (hnonneg : ∀ i j, i ≠ j → 0 ≤ W.gram φ i j) {X : C}
    (T : PostnikovTower C X) (hT : ∀ j, W.IsSphere φ (T.factor j)) :
    ∃ S S' : C, ∀ j, Nonempty (T.factor j ≅ S) ∨ Nonempty (T.factor j ≅ S') := by
  classical
  let τ : Fin T.n → W.SphereType φ := fun j ↦ SphereType.mk W (T.factor j) (hT j)
  have hτ : ∀ j j', τ j = τ j' ↔ Nonempty (T.factor j ≅ T.factor j') := fun j j' ↦
    SphereType.mk_eq_mk_iff W (hT j) (hT j')
  by_cases h₀ : Nonempty (Fin T.n)
  · obtain ⟨j₀⟩ := h₀
    by_cases h₁ : ∃ j₁, τ j₁ ≠ τ j₀
    · obtain ⟨j₁, hj₁⟩ := h₁
      refine ⟨T.factor j₀, T.factor j₁, fun j ↦ ?_⟩
      by_contra hj
      rw [not_or, ← hτ, ← hτ] at hj
      refine W.not_injective_fin_three hplain hroot hnonneg ![τ j₀, τ j₁, τ j] ?_
      intro a a' haa'
      fin_cases a <;> fin_cases a' <;> simp_all [eq_comm]
    · push Not at h₁
      exact ⟨T.factor j₀, T.factor j₀, fun j ↦ Or.inl ((hτ j j₀).1 (h₁ j))⟩
  · exact ⟨X, X, fun j ↦ (h₀ ⟨j⟩).elim⟩

/-- **Rigid layers of at most two spheres at a plain wall.** Let `E` be rigid, `F` an HN
filtration of `E` at the wall, and `T` a Jordan–Hölder tower of its layer `i` (a Postnikov tower
whose factors are stable of the phase of the layer). With the rigid-factor lemma, at a plain wall
whose stable spheres have classes of square `-2` and pair nonnegatively when distinct:

* the layer is rigid;
* every stable factor of the layer is a stable sphere of its phase at the wall;
* there are spheres `S`, `S'` such that every stable factor is isomorphic to `S` or to `S'`. -/
theorem rigid_layer_of_isPlain (hplain : W.wall.Z.IsPlain)
    (hfac : b.StableFactorHypotheses W.wall.slicing)
    (hstable : ∀ φ S, W.wall.slicing.IsStable φ S → W.Stable φ S)
    (hroot : ∀ φ i, W.gram φ i i = -2) (hnonneg : ∀ φ i j, i ≠ j → 0 ≤ W.gram φ i j)
    {E : C} (hE : b.e E = 0) (F : HNFiltration C W.wall.slicing.P E) (i : Fin F.n)
    (T : PostnikovTower C (F.factor i)) (hT : ∀ j, W.wall.slicing.IsStable (F.φ i) (T.factor j)) :
    b.e (F.factor i) = 0 ∧ (∀ j, W.IsSphere (F.φ i) (T.factor j)) ∧
      ∃ S S' : C, ∀ j, Nonempty (T.factor j ≅ S) ∨ Nonempty (T.factor j ≅ S') := by
  have hsph : ∀ j, W.IsSphere (F.φ i) (T.factor j) := fun j ↦
    ⟨hstable _ _ (hT j), hfac.e_stableFactor_eq_zero hE F i T hT j⟩
  exact ⟨b.rigid_factors W.wall.slicing.hom_vanishing hE F i, hsph,
    W.exists_two_spheres_of_isPlain hplain (hroot _) (hnonneg _) T hsph⟩

end CategoryTheory.Triangulated.WallStep

namespace AlgebraicGeometry.K3.PicardRankOne.RankOneWall

open CategoryTheory.Triangulated MukaiVector

variable {C : Type u} [Category.{w} C] [HasZeroObject C] [HasShift C ℤ]
  [Preadditive C] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]
  {b : MukaiBudget C} {d : ℤ} {v : K₀ C →+ MukaiVector ℤ} {carrier : Slicing C → ObjectProperty C}
  {t₁ t₂ : Slicing C} {W : WallStep b (mukaiForm d) v carrier t₁ t₂}

/-- **Rigid layers of at most two spheres, in Picard rank one.** At a wall of a K3 surface of
Picard rank one, every layer of a rigid (for instance spherical) object is rigid, and its stable
factors are stable spheres of at most two isomorphism types. -/
theorem rigid_layer (hW : RankOneWall W) (hfac : b.StableFactorHypotheses W.wall.slicing)
    (hstable : ∀ φ S, W.wall.slicing.IsStable φ S → W.Stable φ S)
    {E : C} (hE : b.e E = 0) (F : HNFiltration C W.wall.slicing.P E) (i : Fin F.n)
    (T : PostnikovTower C (F.factor i)) (hT : ∀ j, W.wall.slicing.IsStable (F.φ i) (T.factor j)) :
    b.e (F.factor i) = 0 ∧ (∀ j, W.IsSphere (F.φ i) (T.factor j)) ∧
      ∃ S S' : C, ∀ j, Nonempty (T.factor j ≅ S) ∨ Nonempty (T.factor j ≅ S') :=
  W.rigid_layer_of_isPlain hW.isPlain hfac hstable (fun _ ↦ hW.gram_self)
    (fun _ ↦ hW.gram_nonneg) hE F i T hT

end AlgebraicGeometry.K3.PicardRankOne.RankOneWall
