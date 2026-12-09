/-
Copyright (c) 2026 Chris Dare. All rights reserved.
Released under the MIT license.
-/
import DerivedAlgGeo.CategoryTheory.Triangulated.PostnikovTower
import Mathlib.CategoryTheory.Triangulated.Triangulated

/-!
# The interval objects of a Postnikov tower

Let `0 = M₀ → M₁ → ⋯ → Mₙ ≅ E` be a Postnikov tower with factors `A_i` in the triangles
`M_i → M_{i+1} → A_i`. For `a ≤ b ≤ n` the **interval object** `E_[a, b]` is a cone of the
composite `M_a → M_b`; its factors are `A_a, …, A_{b-1}`.

* `PostnikovTower.intervalOctahedron`: for `a ≤ b ≤ c` the octahedral axiom gives a distinguished
  triangle `E_[a, b] → E_[a, c] → E_[b, c] → E_[a, b]⟦1⟧`.
* `PostnikovTower.intervalZeroIso`, `PostnikovTower.intervalTopIso`,
  `PostnikovTower.intervalSuccIso`: `E_[0, b] ≅ M_b`, `E_[0, n] ≅ E` and `E_[i, i+1] ≅ A_i`.
* `PostnikovTower.interval_hom_eq_zero`: if `Hom(A_i, A_j) = 0` for `i < j`, then
  `Hom(E_[a, b], E_[b, c]) = 0`, so every octahedral triangle satisfies the hypothesis of
  Mukai's lemma.

The maps of the chain of a `PostnikovTower` are not tied to its triangles; the composite
`M_a → M_b` is taken along the first maps of the triangles (`PostnikovTower.arrows`).

## Tags

Postnikov tower, interval, octahedral axiom, subquotient
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated

universe v u

namespace CategoryTheory.Triangulated.PostnikovTower

variable {C : Type u} [Category.{v} C] [HasZeroObject C] [HasShift C ℤ] [Preadditive C]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] {E : C}
  (T : PostnikovTower C E)

/-- The map `M_i → M_{i+1}` of a tower, read off its `i`-th triangle. -/
def step (i : Fin T.n) : T.chain.obj i.castSucc ⟶ T.chain.obj i.succ :=
  (T.triangle_obj₁ i).some.inv ≫ (T.triangle i).mor₁ ≫ (T.triangle_obj₂ i).some.hom

theorem step_comp_inv (i : Fin T.n) :
    T.step i ≫ (T.triangle_obj₂ i).some.inv =
      (T.triangle_obj₁ i).some.inv ≫ (T.triangle i).mor₁ := by
  simp [step]

/-- The chain of a tower with the maps of its triangles. -/
def arrows : ComposableArrows C T.n :=
  ComposableArrows.mkOfObjOfMapSucc T.chain.obj T.step

/-- The triangle `M_a → M_b → E_[a, b] → M_a⟦1⟧` on a chosen cone of the composite. -/
def intervalTriangle (a b : ℕ) (hab : a ≤ b := by lia) (hb : b ≤ T.n := by lia) : Triangle C :=
  Triangle.mk (T.arrows.map' a b)
    (distinguished_cocone_triangle (T.arrows.map' a b)).choose_spec.choose
    (distinguished_cocone_triangle (T.arrows.map' a b)).choose_spec.choose_spec.choose

theorem intervalTriangle_dist (a b : ℕ) (hab : a ≤ b) (hb : b ≤ T.n) :
    T.intervalTriangle a b hab hb ∈ distTriang C :=
  (distinguished_cocone_triangle (T.arrows.map' a b)).choose_spec.choose_spec.choose_spec

/-- **The interval object** `E_[a, b]`, a cone of `M_a → M_b`, with factors `A_a, …, A_{b-1}`. -/
def interval (a b : ℕ) (hab : a ≤ b := by lia) (hb : b ≤ T.n := by lia) : C :=
  (T.intervalTriangle a b hab hb).obj₃

/-- `E_[a, a]` is zero. -/
theorem isZero_interval_self (a : ℕ) (ha : a ≤ T.n) : IsZero (T.interval a a le_rfl ha) := by
  refine Triangle.isZero₃_of_isIso₁ _ (T.intervalTriangle_dist a a le_rfl ha) ?_
  change IsIso (T.arrows.map' a a le_rfl ha)
  rw [T.arrows.map'_self a ha]
  infer_instance

/-- `E_[0, b] ≅ M_b`. -/
def intervalZeroIso (b : ℕ) (hb : b ≤ T.n) :
    T.interval 0 b (Nat.zero_le b) hb ≅ T.chain.obj' b hb :=
  haveI := (Triangle.isZero₁_iff_isIso₂ _ (T.intervalTriangle_dist 0 b (Nat.zero_le b) hb)).mp
    (T.base_isZero : IsZero (T.chain.obj' 0 (Nat.zero_le _)))
  (asIso (T.intervalTriangle 0 b (Nat.zero_le b) hb).mor₂).symm

/-- `E_[0, n] ≅ E`. -/
def intervalTopIso : T.interval 0 T.n (Nat.zero_le _) le_rfl ≅ E :=
  T.intervalZeroIso T.n le_rfl ≪≫ T.top_iso.some

/-- `E_[i, i + 1] ≅ A_i`. -/
theorem nonempty_intervalSuccIso (i : ℕ) (hi : i < T.n) :
    Nonempty (T.interval i (i + 1) (Nat.le_succ i) hi ≅ T.factor ⟨i, hi⟩) := by
  have hmap : T.arrows.map' i (i + 1) = T.step ⟨i, hi⟩ :=
    ComposableArrows.mkOfObjOfMapSucc_map_succ _ _ i hi
  let e₁ := (T.triangle_obj₁ ⟨i, hi⟩).some
  let e₂ := (T.triangle_obj₂ ⟨i, hi⟩).some
  let α : Arrow.mk (T.intervalTriangle i (i + 1) (Nat.le_succ i) hi).mor₁ ≅
      Arrow.mk (T.triangle ⟨i, hi⟩).mor₁ :=
    Arrow.isoMk e₁.symm e₂.symm (by
      change e₁.inv ≫ (T.triangle ⟨i, hi⟩).mor₁ =
        T.arrows.map' i (i + 1) (Nat.le_succ i) hi ≫ e₂.inv
      rw [hmap]
      exact (T.step_comp_inv ⟨i, hi⟩).symm)
  obtain ⟨e', -, -⟩ := exists_iso_of_arrow_iso _ _ (T.intervalTriangle_dist i (i + 1) _ hi)
    (T.triangle_dist ⟨i, hi⟩) α
  exact ⟨Triangle.π₃.mapIso e'⟩

/-- `E_[i, i + 1] ≅ A_i`. -/
def intervalSuccIso (i : ℕ) (hi : i < T.n) :
    T.interval i (i + 1) (Nat.le_succ i) hi ≅ T.factor ⟨i, hi⟩ :=
  (T.nonempty_intervalSuccIso i hi).some

variable [IsTriangulated C]

/-- The octahedron on `M_a → M_b → M_c`. -/
def octahedron (a b c : ℕ) (hab : a ≤ b) (hbc : b ≤ c) (hc : c ≤ T.n) :
    Triangulated.Octahedron (T.arrows.map'_comp a b c hab hbc hc).symm
      (T.intervalTriangle_dist a b hab (hbc.trans hc)) (T.intervalTriangle_dist b c hbc hc)
      (T.intervalTriangle_dist a c (hab.trans hbc) hc) :=
  Triangulated.someOctahedron _ _ _ _

/-- **The octahedral triangle** `E_[a, b] → E_[a, c] → E_[b, c] → E_[a, b]⟦1⟧`. -/
def intervalOctahedron (a b c : ℕ) (hab : a ≤ b) (hbc : b ≤ c) (hc : c ≤ T.n) : Triangle C :=
  (T.octahedron a b c hab hbc hc).triangle

theorem intervalOctahedron_dist (a b c : ℕ) (hab : a ≤ b) (hbc : b ≤ c) (hc : c ≤ T.n) :
    T.intervalOctahedron a b c hab hbc hc ∈ distTriang C :=
  (T.octahedron a b c hab hbc hc).mem

@[simp]
theorem intervalOctahedron_obj₁ (a b c : ℕ) (hab : a ≤ b) (hbc : b ≤ c) (hc : c ≤ T.n) :
    (T.intervalOctahedron a b c hab hbc hc).obj₁ = T.interval a b hab (hbc.trans hc) :=
  rfl

@[simp]
theorem intervalOctahedron_obj₂ (a b c : ℕ) (hab : a ≤ b) (hbc : b ≤ c) (hc : c ≤ T.n) :
    (T.intervalOctahedron a b c hab hbc hc).obj₂ = T.interval a c (hab.trans hbc) hc :=
  rfl

@[simp]
theorem intervalOctahedron_obj₃ (a b c : ℕ) (hab : a ≤ b) (hbc : b ≤ c) (hc : c ≤ T.n) :
    (T.intervalOctahedron a b c hab hbc hc).obj₃ = T.interval b c hbc hc :=
  rfl

/-- Maps out of an interval object vanish if they vanish on each of its factors. -/
theorem interval_hom_eq_zero_of_factor {Y : C} (a : ℕ) :
    ∀ m (ham : a ≤ m) (hm : m ≤ T.n),
      (∀ i (hi : i < T.n), a ≤ i → i < m → ∀ f : T.factor ⟨i, hi⟩ ⟶ Y, f = 0) →
      ∀ f : T.interval a m ham hm ⟶ Y, f = 0 := by
  intro m
  induction m with
  | zero =>
    intro ham hm _ f
    obtain rfl : a = 0 := by lia
    exact (T.isZero_interval_self 0 hm).eq_of_src _ _
  | succ m ih =>
    intro ham hm hY f
    rcases Nat.eq_or_lt_of_le ham with rfl | ham'
    · exact (T.isZero_interval_self _ hm).eq_of_src _ _
    have hT := T.intervalOctahedron_dist a m (m + 1) (by lia) (Nat.le_succ m) hm
    have h₁ : (T.intervalOctahedron a m (m + 1) (by lia) (Nat.le_succ m) hm).mor₁ ≫ f = 0 :=
      ih (by lia) (by lia) (fun i hi h₁ h₂ => hY i hi h₁ (by lia)) _
    obtain ⟨g, rfl⟩ := Triangle.yoneda_exact₂ _ hT f h₁
    have hg : ∀ g : T.interval m (m + 1) (Nat.le_succ m) hm ⟶ Y, g = 0 := fun g => by
      rw [← Iso.hom_inv_id_assoc (T.intervalSuccIso m hm) g,
        hY m hm (by lia) (by lia) ((T.intervalSuccIso m hm).inv ≫ g), comp_zero]
    have hg' : g = 0 := hg g
    rw [hg', comp_zero]
    rfl

/-- Maps into an interval object vanish if they vanish into each of its factors. -/
theorem hom_interval_eq_zero_of_factor {X : C} (b : ℕ) :
    ∀ m (hbm : b ≤ m) (hm : m ≤ T.n),
      (∀ j (hj : j < T.n), b ≤ j → j < m → ∀ f : X ⟶ T.factor ⟨j, hj⟩, f = 0) →
      ∀ f : X ⟶ T.interval b m hbm hm, f = 0 := by
  intro m
  induction m with
  | zero =>
    intro hbm hm _ f
    obtain rfl : b = 0 := by lia
    exact (T.isZero_interval_self 0 hm).eq_of_tgt _ _
  | succ m ih =>
    intro hbm hm hX f
    rcases Nat.eq_or_lt_of_le hbm with rfl | hbm'
    · exact (T.isZero_interval_self _ hm).eq_of_tgt _ _
    have hT := T.intervalOctahedron_dist b m (m + 1) (by lia) (Nat.le_succ m) hm
    have hz : ∀ g : X ⟶ T.interval m (m + 1) (Nat.le_succ m) hm, g = 0 := fun g => by
      rw [← Category.comp_id g, ← Iso.hom_inv_id (T.intervalSuccIso m hm), ← Category.assoc,
        hX m hm (by lia) (by lia) (g ≫ (T.intervalSuccIso m hm).hom), zero_comp]
    have h₂ : f ≫ (T.intervalOctahedron b m (m + 1) (by lia) (Nat.le_succ m) hm).mor₂ = 0 :=
      hz _
    obtain ⟨g, rfl⟩ := Triangle.coyoneda_exact₂ _ hT f h₂
    have hg : g = 0 := ih (by lia) (by lia) (fun j hj h₁ h₂ => hX j hj h₁ (by lia)) g
    rw [hg]
    exact zero_comp

/-- **Orthogonal factors give orthogonal intervals.** If `Hom(A_i, A_j) = 0` for `i < j`, then
`Hom(E_[a, b], E_[b, c]) = 0` for `a ≤ b ≤ c`. -/
theorem interval_hom_eq_zero
    (hfac : ∀ i j : Fin T.n, i < j → ∀ f : T.factor i ⟶ T.factor j, f = 0)
    (a b c : ℕ) (hab : a ≤ b) (hbc : b ≤ c) (hc : c ≤ T.n)
    (f : T.interval a b hab (hbc.trans hc) ⟶ T.interval b c hbc hc) : f = 0 :=
  T.interval_hom_eq_zero_of_factor a b hab (hbc.trans hc) (fun i hi hai hib g =>
    T.hom_interval_eq_zero_of_factor b c hbc hc (fun j hj hbj _ g' =>
      hfac ⟨i, hi⟩ ⟨j, hj⟩ (Fin.mk_lt_mk.mpr (by lia)) g') g) f

end CategoryTheory.Triangulated.PostnikovTower
