/-
Copyright (c) 2026 Chris Dare. All rights reserved.
Released under the MIT license.
-/
import K3Twists.CategoryTheory.Triangulated.StabilityCondition.MassAdditivity

/-!
# The rank of a morphism

Let `σ` be a prestability condition with a class map on a triangulated category, and
`f : U ⟶ V` a morphism with cone `C_f`, so that `U → V → C_f → U⟦1⟧` is distinguished. The
**rank** of `f` is

  `r(f) = (m(U) + m(V) - m(C_f)) / 2`
  (`PreStabilityCondition.WithClassMap.rank`),

for any choice of the cone (`PreStabilityCondition.WithClassMap.rank_eq_of_distTriang`). The name
follows Chuang–Lazarev, *Rank functions on triangulated categories* (arXiv:2111.12287); nothing
is quoted from that paper. Then:

* `PreStabilityCondition.WithClassMap.rank_nonneg`, `rank_le_left`, `rank_le_right`:
  `0 ≤ r(f) ≤ min (m(U), m(V))`, by Ikeda subadditivity on the three rotations of the triangle;
* `PreStabilityCondition.WithClassMap.rank_eq_integral`: `r(f) = (π/2) ∫₀¹ Σ_k ℓ_a(I^k_a) da`,
  where `I^k_a` is the image of the connecting map `Hᵏ_a(U⟦1⟧) → H^{k+1}_a(V)` of the rotated
  triangle `V → C_f → U⟦1⟧ → V⟦1⟧`, a map induced by `f` (the mass defect identity);
* `PreStabilityCondition.WithClassMap.rank_eq_zero_iff`: `r(f) = 0` exactly when the cut
  composites `(U⟦1⟧)_{≥t} → U⟦1⟧ → V⟦1⟧ → (V_{<t})⟦1⟧` of `-f⟦1⟧` vanish for every `t`, that is,
  when `f` respects every cut of the slicing (flag reassembly);
* `PreStabilityCondition.WithClassMap.rank_neg`: the rank does not change under a sign.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated

universe u v u'

namespace CategoryTheory.Triangulated

variable {C : Type u} [Category.{v} C] [HasZeroObject C] [HasShift C ℤ]
  [Preadditive C] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]

namespace PreStabilityCondition.WithClassMap

variable {Λ : Type u'} [AddCommGroup Λ] {v : K₀ C →+ Λ} (σ : WithClassMap C v)

/-- A chosen cone of `f : U ⟶ V`. -/
def coneObj {U V : C} (f : U ⟶ V) : C := (distinguished_cocone_triangle f).choose

lemma exists_coneObj_distTriang {U V : C} (f : U ⟶ V) :
    ∃ (g : V ⟶ coneObj f) (h : coneObj f ⟶ U⟦(1 : ℤ)⟧), Triangle.mk f g h ∈ distTriang C :=
  (distinguished_cocone_triangle f).choose_spec

/-- **The rank of a morphism** `f : U ⟶ V`: `r(f) = (m(U) + m(V) - m(C_f)) / 2`, with `C_f` a
cone of `f`. -/
def rank {U V : C} (f : U ⟶ V) : ℝ := (σ.mass U + σ.mass V - σ.mass (coneObj f)) / 2

/-- The rank does not depend on the choice of the cone. -/
theorem rank_eq_of_distTriang {T : Triangle C} (hT : T ∈ distTriang C) :
    σ.rank T.mor₁ = (σ.mass T.obj₁ + σ.mass T.obj₂ - σ.mass T.obj₃) / 2 := by
  obtain ⟨g, h, hT'⟩ := exists_coneObj_distTriang T.mor₁
  obtain ⟨e, -⟩ := exists_iso_of_arrow_iso _ _ hT' hT (Iso.refl _)
  have : σ.mass (coneObj T.mor₁) = σ.mass T.obj₃ := σ.mass_iso (Triangle.π₃.mapIso e)
  simp only [rank, this]

lemma rank_mk {U V W : C} {f : U ⟶ V} {g : V ⟶ W} {h : W ⟶ U⟦(1 : ℤ)⟧}
    (hT : Triangle.mk f g h ∈ distTriang C) :
    σ.rank f = (σ.mass U + σ.mass V - σ.mass W) / 2 := by
  have := σ.rank_eq_of_distTriang hT
  exact this

/-- `m(C_f) = m(U) + m(V) - 2 r(f)`. -/
lemma mass_cone_eq {U V W : C} {f : U ⟶ V} {g : V ⟶ W} {h : W ⟶ U⟦(1 : ℤ)⟧}
    (hT : Triangle.mk f g h ∈ distTriang C) :
    σ.mass W = σ.mass U + σ.mass V - 2 * σ.rank f := by
  rw [σ.rank_mk hT]; ring

section Bounds

variable [IsTriangulated C]

/-- **`0 ≤ r(f)`**: Ikeda subadditivity on `V → C_f → U⟦1⟧`. -/
theorem rank_nonneg {U V : C} (f : U ⟶ V) : 0 ≤ σ.rank f := by
  obtain ⟨g, h, hT⟩ := exists_coneObj_distTriang f
  have := σ.massSubadditive _ (rot_of_distTriang _ hT)
  simp only [Triangle.rotate_obj₁, Triangle.rotate_obj₂, Triangle.rotate_obj₃, Triangle.mk_obj₁,
    Triangle.mk_obj₂, Triangle.mk_obj₃, σ.mass_shift] at this
  rw [rank]; linarith

/-- **`r(f) ≤ m(U)`**: Ikeda subadditivity on `U → V → C_f`. -/
theorem rank_le_left {U V : C} (f : U ⟶ V) : σ.rank f ≤ σ.mass U := by
  obtain ⟨g, h, hT⟩ := exists_coneObj_distTriang f
  have := σ.massSubadditive _ hT
  simp only [Triangle.mk_obj₁, Triangle.mk_obj₂, Triangle.mk_obj₃] at this
  rw [rank]; linarith

/-- **`r(f) ≤ m(V)`**: Ikeda subadditivity on `C_f⟦-1⟧ → U → V`. -/
theorem rank_le_right {U V : C} (f : U ⟶ V) : σ.rank f ≤ σ.mass V := by
  obtain ⟨g, h, hT⟩ := exists_coneObj_distTriang f
  have := σ.massSubadditive _ (inv_rot_of_distTriang _ hT)
  simp only [Triangle.invRotate_obj₁, Triangle.invRotate_obj₂, Triangle.invRotate_obj₃,
    Triangle.mk_obj₁, Triangle.mk_obj₂, Triangle.mk_obj₃, σ.mass_shift] at this
  rw [rank]; linarith

/-- **`0 ≤ r(f) ≤ min (m(U), m(V))`.** -/
theorem rank_mem_Icc {U V : C} (f : U ⟶ V) :
    σ.rank f ∈ Set.Icc 0 (min (σ.mass U) (σ.mass V)) :=
  ⟨σ.rank_nonneg f, le_min (σ.rank_le_left f) (σ.rank_le_right f)⟩

/-- **The rank as an integral over the family of hearts.** For a distinguished triangle
`U → V → W → U⟦1⟧` on `f`, `r(f) = (π/2) ∫₀¹ Σ_k ℓ_a(I^k_a) da`, where `I^k_a` is the image of the
connecting map `Hᵏ_a(U⟦1⟧) → H^{k+1}_a(V)` of the rotated triangle `V → W → U⟦1⟧ → V⟦1⟧`, whose
third map is `-f⟦1⟧`. -/
theorem rank_eq_integral {T : Triangle C} (hT : T ∈ distTriang C) :
    σ.rank T.mor₁ = Real.pi / 2 * ∫ a in (0 : ℝ)..1,
      ∑ᶠ k : ℤ, σ.heartWeight a (K₀.of C (σ.slicing.connectingImage C a T.rotate k).obj) := by
  have h := σ.mass_add_sub_eq_integral T.rotate (rot_of_distTriang _ hT)
  simp only [Triangle.rotate_obj₁, Triangle.rotate_obj₂, Triangle.rotate_obj₃,
    σ.mass_shift] at h
  rw [σ.rank_eq_of_distTriang hT, div_mul_eq_mul_div, ← h]
  ring

end Bounds

/-- **Rank zero is flag reassembly.** For a distinguished triangle `U → V → W → U⟦1⟧` on `f`,
`r(f) = 0` exactly when, for every `t`, the cut composite
`(U⟦1⟧)_{≥t} → U⟦1⟧ → V⟦1⟧ → (V_{<t})⟦1⟧` of the third map `-f⟦1⟧` of the rotated triangle
vanishes. -/
theorem rank_eq_zero_iff [IsTriangulated C] {U V W : C} {f : U ⟶ V} {g : V ⟶ W}
    {h : W ⟶ U⟦(1 : ℤ)⟧} (hT : Triangle.mk f g h ∈ distTriang C) :
    σ.rank f = 0 ↔ ∀ t, σ.slicing.CutVanishes t (-f⟦(1 : ℤ)⟧') := by
  have hR := rot_of_distTriang _ hT
  rw [σ.forall_cutVanishes_iff_mass_eq_add (u := g) (e := h) (δ := -f⟦(1 : ℤ)⟧') hR,
    σ.mass_shift, σ.rank_mk hT]
  constructor <;> intro h <;> linarith

/-! ### Elementary values -/

/-- The rank is unchanged by a sign. -/
theorem rank_neg {U V : C} (f : U ⟶ V) : σ.rank (-f) = σ.rank f := by
  obtain ⟨g, h, hT⟩ := exists_coneObj_distTriang f
  have hT' : Triangle.mk (-f) (-g) h ∈ distTriang C := by
    refine isomorphic_distinguished _ hT _ (Triangle.isoMk _ _ (Iso.refl _) (-Iso.refl _)
      (Iso.refl _) ?_ ?_ ?_)
    · simp
    · simp
    · simp
  rw [σ.rank_mk hT, σ.rank_mk hT']

end PreStabilityCondition.WithClassMap

end CategoryTheory.Triangulated
