/-
Copyright (c) 2026 Chris Dare. All rights reserved.
Released under the MIT license.
-/
import K3Twists.CategoryTheory.Triangulated.TStructure.Homology

/-!
# The cohomology of a prefix tower with non-overlapping degrees

Let `F : C ⥤ A` be a homological functor from a pretriangulated category to an abelian category,
with cohomology `H^j = F.shift j`; the cohomology `H⁰` of a t-structure with values in a heart
(`TStructure.homology₀`, homological by `TStructure.isHomological_homology₀`) is the case of
interest. For a distinguished triangle `X → X' → N → X⟦1⟧` whose cone `N` lives in degrees
`≥ g` and whose first term `X` lives in degrees `≤ g`, the long exact sequence leaves no room for
extensions outside the shared degree `g`:

* `H^j X ≅ H^j X'` for `j < g` (`isIso_shift_map_mor₁_of_lt`);
* `H^j X' ≅ H^j N` for `j > g` (`isIso_shift_map_mor₂_of_gt`);
* `0 → H^g X → H^g X' → H^g N → 0` is short exact (`shortExact_shift`);
* in the heart of a t-structure, that sequence splits when `Hom(H^g N, (H^g X)⟦1⟧) = 0`, the
  group `Ext¹(H^g N, H^g X)` of the heart (`TStructure.nonempty_splitting_of_shortExact`).

Along a tower `X₀ → X₁ → X₂ → ⋯` whose cones `N_i` live in degrees `[g_i, g_{i+1}]` with `g`
monotone, this iterates (`tower_isZero_of_gt`, `tower_iso_of_lt`): `X_i` lives in degrees
`≤ g_i`, and below `g_i` the cohomology of `X_i` is that of every later `X_n`. This is the lemma
used to read the cohomology sheaves of the prefixes of a twist word, when the comparison triangle
of each new letter adds a cone in degrees above the old ones. The comparison triangles and their
cones, and the `Ext¹` vanishings that make the shared degrees split, are inputs; Mathlib has no
twist functors.
-/

universe v u v' u'

open CategoryTheory Category Limits Pretriangulated

namespace CategoryTheory.Functor

variable {C : Type u} [Category.{v} C] [HasZeroObject C] [HasShift C ℤ] [Preadditive C]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]
  {A : Type u'} [Category.{v'} A] [Abelian A] (F : C ⥤ A) [F.IsHomological] [F.ShiftSequence ℤ]

section Step

variable {T : Triangle C} (hT : T ∈ distTriang C) {g : ℤ}
include hT

/-- **Below the shared degree** the first map is an isomorphism: `H^j X ≅ H^j X'` for `j < g`,
when the cone has no cohomology below `g`. -/
theorem isIso_shift_map_mor₁_of_lt (hN : ∀ j < g, IsZero ((F.shift j).obj T.obj₃)) {j : ℤ}
    (hj : j < g) : IsIso ((F.shift j).map T.mor₁) := by
  have : Mono ((F.shift j).map T.mor₁) :=
    (F.homologySequence_exact₁ T hT (j - 1) j (by omega)).mono_g
      ((hN (j - 1) (by omega)).eq_of_src _ _)
  have : Epi ((F.shift j).map T.mor₁) :=
    (F.homologySequence_exact₂ T hT j).epi_f ((hN j hj).eq_of_tgt _ _)
  exact isIso_of_mono_of_epi _

/-- **Above the shared degree** the second map is an isomorphism: `H^j X' ≅ H^j N` for `j > g`,
when the first term has no cohomology above `g`. -/
theorem isIso_shift_map_mor₂_of_gt (hX : ∀ j > g, IsZero ((F.shift j).obj T.obj₁)) {j : ℤ}
    (hj : g < j) : IsIso ((F.shift j).map T.mor₂) := by
  have : Mono ((F.shift j).map T.mor₂) :=
    (F.homologySequence_exact₂ T hT j).mono_g ((hX j hj).eq_of_src _ _)
  have : Epi ((F.shift j).map T.mor₂) :=
    (F.homologySequence_exact₃ T hT j (j + 1) rfl).epi_f
      ((hX (j + 1) (by omega)).eq_of_tgt _ _)
  exact isIso_of_mono_of_epi _

/-- **In the shared degree** the sequence `0 → H^g X → H^g X' → H^g N → 0` is short exact. -/
theorem shortExact_shift (hN : ∀ j < g, IsZero ((F.shift j).obj T.obj₃))
    (hX : ∀ j > g, IsZero ((F.shift j).obj T.obj₁)) :
    (ShortComplex.mk _ _ (F.homologySequence_comp T hT g)).ShortExact :=
  ShortComplex.ShortExact.mk' (F.homologySequence_exact₂ T hT g)
    ((F.homologySequence_exact₁ T hT (g - 1) g (by omega)).mono_g
      ((hN (g - 1) (by omega)).eq_of_src _ _))
    ((F.homologySequence_exact₃ T hT g (g + 1) rfl).epi_f
      ((hX (g + 1) (by omega)).eq_of_tgt _ _))

/-- The middle term has no cohomology above `g'` when the outer terms have none. -/
theorem isZero_shift_obj₂_of_gt {g' : ℤ} (hX : ∀ j > g', IsZero ((F.shift j).obj T.obj₁))
    (hN : ∀ j > g', IsZero ((F.shift j).obj T.obj₃)) {j : ℤ} (hj : g' < j) :
    IsZero ((F.shift j).obj T.obj₂) :=
  (F.homologySequence_exact₂ T hT j).isZero_of_both_isZero (hX j hj) (hN j hj)

end Step

/-! ### Iterating along a tower -/

section Tower

variable {X N : ℕ → C} (f : ∀ i, X i ⟶ X (i + 1)) (p : ∀ i, X (i + 1) ⟶ N i)
  (δ : ∀ i, N i ⟶ (X i)⟦(1 : ℤ)⟧) (hT : ∀ i, Triangle.mk (f i) (p i) (δ i) ∈ distTriang C)
  {g : ℕ → ℤ}
include hT

/-- **The top degree of a tower.** If `X₀` lives in degrees `≤ g₀` and the cone `N_i` of
`X_i → X_{i+1}` in degrees `≤ g_{i+1}`, with `g` monotone, then `X_i` lives in degrees `≤ g_i`. -/
theorem tower_isZero_of_gt (hg : Monotone g) (h₀ : ∀ j > g 0, IsZero ((F.shift j).obj (X 0)))
    (hN : ∀ i, ∀ j > g (i + 1), IsZero ((F.shift j).obj (N i))) :
    ∀ i, ∀ j > g i, IsZero ((F.shift j).obj (X i)) := by
  intro i
  induction i with
  | zero => exact h₀
  | succ i ih =>
    intro j hj
    exact F.isZero_shift_obj₂_of_gt (hT i)
      (fun j' hj' => ih j' (lt_of_le_of_lt (hg (Nat.le_succ i)) hj')) (hN i) hj

/-- **Below `g_i` the tower is stationary.** If the cone `N_n` of `X_n → X_{n+1}` has no
cohomology below `g_n`, with `g` monotone, then for `j < g_i` the cohomology `H^j X_i` is
isomorphic to `H^j X_n` for every `n ≥ i`. -/
theorem tower_iso_of_lt (hg : Monotone g)
    (hN : ∀ i, ∀ j < g i, IsZero ((F.shift j).obj (N i))) {i : ℕ} {j : ℤ} (hj : j < g i) :
    ∀ n, i ≤ n → Nonempty ((F.shift j).obj (X i) ≅ (F.shift j).obj (X n)) := by
  intro n hn
  induction n, hn using Nat.le_induction with
  | base => exact ⟨Iso.refl _⟩
  | succ n hin ih =>
    obtain ⟨e⟩ := ih
    have : IsIso ((F.shift j).map (f n)) :=
      F.isIso_shift_map_mor₁_of_lt (hT n) (hN n) (lt_of_lt_of_le hj (hg hin))
    exact ⟨e ≪≫ asIso ((F.shift j).map (f n))⟩

/-- **The new degrees of a tower.** Above `g_i`, the cohomology of `X_{i+1}` is that of the
cone `N_i`. -/
theorem tower_isIso_of_gt (hg : Monotone g) (h₀ : ∀ j > g 0, IsZero ((F.shift j).obj (X 0)))
    (hNt : ∀ i, ∀ j > g (i + 1), IsZero ((F.shift j).obj (N i))) (i : ℕ) {j : ℤ} (hj : g i < j) :
    IsIso ((F.shift j).map (p i)) :=
  F.isIso_shift_map_mor₂_of_gt (hT i) (F.tower_isZero_of_gt f p δ hT hg h₀ hNt i) hj

end Tower

end CategoryTheory.Functor

namespace CategoryTheory.Triangulated.TStructure

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasZeroObject C] [HasShift C ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] [IsTriangulated C]
  (t : TStructure C) (H : Type u') [Category.{v'} H] [Preadditive H] [t.Heart H]

/-- **A short exact sequence of the heart splits when its `Ext¹` vanishes.** If every morphism
`X₃ → X₁⟦1⟧` in `C` is zero, that is `Ext¹(X₃, X₁) = 0` in the heart, then
`0 → X₁ → X₂ → X₃ → 0` splits. -/
theorem nonempty_splitting_of_shortExact {S : ShortComplex H}
    (hS : letI := t.heartAbelian' H; S.ShortExact)
    (hExt : ∀ φ : t.ιHeart.obj S.X₃ ⟶ (t.ιHeart.obj S.X₁)⟦(1 : ℤ)⟧, φ = 0) :
    letI := t.heartAbelian' H
    Nonempty S.Splitting := by
  letI := t.heartAbelian' H
  obtain ⟨δ, hT⟩ := t.exists_distTriang_of_shortExact hS
  obtain ⟨s', hs'⟩ := Triangle.coyoneda_exact₃ _ hT (𝟙 _) (by simp [hExt δ])
  have hsg : t.ιHeart.preimage s' ≫ S.g = 𝟙 S.X₃ :=
    t.ιHeart.map_injective (by simpa using hs'.symm)
  exact ⟨ShortComplex.Splitting.ofExactOfSection S hS.exact _ hsg hS.mono_f⟩

end CategoryTheory.Triangulated.TStructure
