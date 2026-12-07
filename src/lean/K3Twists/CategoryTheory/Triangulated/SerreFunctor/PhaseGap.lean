/-
Copyright (c) 2026 Chris Dare. All rights reserved.
Released under the MIT license.
-/
import K3Twists.CategoryTheory.Triangulated.SerreFunctor.TwoCalabiYau
import DerivedAlgGeo.CategoryTheory.Triangulated.StabilityCondition.Weak.Foundation.Slicing.FiltrationOperations
import DerivedAlgGeo.CategoryTheory.Triangulated.StabilityCondition.Weak.Foundation.Slicing.IntrinsicPhases
/-!
# No phase gap above one in an indecomposable object of a 2-Calabi–Yau category

Let `C` be a `k`-linear triangulated category whose Serre functor is the shift by two, with a
slicing `s`, and let `E` have a Harder–Narasimhan filtration with phases `φ₀ > ⋯ > φₘ₋₁`. If
`φⱼ - φⱼ₊₁ > 1` for some `j`, then `E` is the biproduct of the two parts of its filtration at `j`
(`CategoryTheory.Triangulated.exists_iso_biprod_of_phase_gap`). So an indecomposable object whose
first and last factors are nonzero has all consecutive gaps at most one
(`CategoryTheory.Triangulated.sub_phase_le_one_of_indecomposable`).

The proof:

* cut the filtration at the phase `φⱼ₊₁` into a distinguished triangle `X → E → Y → X⟦1⟧`, with
  the phases of `X` among `φ₀, …, φⱼ` and those of `Y` at most `φⱼ₊₁`
  (`HNFiltration.exists_split_at_cutoff`);
* by Serre duality `Hom(Y, X⟦1⟧)` is dual to `Hom(X⟦-1⟧, Y)`
  (`CategoryTheory.Triangulated.hom_shift_one_eq_zero_of_serre`), and this group vanishes because
  the phases of `X⟦-1⟧` are at least `φⱼ - 1 > φⱼ₊₁`;
* a distinguished triangle whose third map is zero splits (Mathlib's
  `Pretriangulated.exists_iso_binaryBiproduct_of_distTriang`).

The statement is made for any `2`-Calabi–Yau category; for `D^b(X)` of a K3 surface the Serre
functor is the shift by two, a field of `TwoCYHypotheses`
(`CategoryTheory.Triangulated.TwoCYHypotheses.sub_phase_le_one_of_indecomposable`).
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated

universe w w' v u

namespace CategoryTheory.Triangulated

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [HasZeroObject C] [HasShift C ℤ]
  [Preadditive C] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] [Linear k C]

omit [HasZeroObject C] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] in
/-- **Serre duality in a 2-Calabi–Yau category**: if every map `X⟦-1⟧ ⟶ Y` vanishes, then so does
every map `Y ⟶ X⟦1⟧`, since `Hom(Y, X⟦1⟧) ≅ Hom(Y, S(X⟦-1⟧))` is dual to `Hom(X⟦-1⟧, Y)`. -/
theorem hom_shift_one_eq_zero_of_serre (D : SerreFunctor.SerreFunctorData k C)
    (eS : D.S ≅ shiftFunctor C (2 : ℤ)) {X Y : C}
    (h : ∀ f : X⟦(-1 : ℤ)⟧ ⟶ Y, f = 0) (g : Y ⟶ X⟦(1 : ℤ)⟧) : g = 0 := by
  let A := X⟦(-1 : ℤ)⟧
  let i : X⟦(1 : ℤ)⟧ ≅ D.S.obj A :=
    (shiftFunctorAdd' C (-1) 2 1 (by norm_num)).app X ≪≫ (eS.app A).symm
  have hdual : (D.eta A Y).symm (g ≫ i.hom) = 0 := by
    ext f
    rw [h f, map_zero]
    rfl
  have hg : g ≫ i.hom = 0 := by
    rw [← (D.eta A Y).apply_symm_apply (g ≫ i.hom), hdual, map_zero]
  rw [← cancel_mono i.hom, hg, zero_comp]

variable [IsTriangulated C]

/-- **A phase gap above one splits.** If the Harder–Narasimhan phases of `E` have
`φⱼ₊₁ + 1 < φⱼ`, then `E ≅ X ⊞ Y` where `X` has a Harder–Narasimhan filtration with phases at
least `φⱼ` and `Y` one with phases at most `φⱼ₊₁`. -/
theorem exists_iso_biprod_of_phase_gap (D : SerreFunctor.SerreFunctorData k C)
    (eS : D.S ≅ shiftFunctor C (2 : ℤ)) (s : Slicing C) {E : C} (F : HNFiltration C s.P E)
    (j : ℕ) (hj : j + 1 < F.n) (hgap : F.φ ⟨j + 1, hj⟩ + 1 < F.φ ⟨j, by omega⟩) :
    ∃ (X Y : C) (GX : HNFiltration C s.P X) (GY : HNFiltration C s.P Y),
      Nonempty (E ≅ X ⊞ Y) ∧ (∀ i, F.φ ⟨j, by omega⟩ ≤ GX.φ i) ∧
        (∀ i, GY.φ i ≤ F.φ ⟨j + 1, hj⟩) := by
  obtain ⟨X, Y, GX, GY, f, g, h, hT, hGX, hGY, -, hGXorig⟩ :=
    F.exists_split_at_cutoff C (F.φ ⟨j + 1, hj⟩)
  have hX : ∀ i, F.φ ⟨j, by omega⟩ ≤ GX.φ i := by
    intro i
    obtain ⟨i', hi'⟩ := hGXorig i
    have hlt := hGX i
    rw [hi'] at hlt ⊢
    have : i'.val ≤ j := by
      by_contra hc
      have : (⟨j + 1, hj⟩ : Fin F.n) ≤ i' := Fin.mk_le_of_le_val (by omega)
      exact absurd (F.hφ.antitone this) (not_le.2 hlt)
    exact F.hφ.antitone (Fin.mk_le_of_le_val this)
  have hzero : ∀ u : X⟦(-1 : ℤ)⟧ ⟶ Y, u = 0 := by
    intro u
    refine s.hom_eq_zero_of_phase_gap C (GX.shift C s (-1)) GY (fun a b ↦ ?_) u
    have h1 := hGY b
    have h2 := hX a
    change GY.φ b < GX.φ a + ((-1 : ℤ) : ℝ)
    push_cast
    linarith
  have hh : h = 0 := hom_shift_one_eq_zero_of_serre D eS hzero h
  obtain ⟨e, -, -⟩ := exists_iso_binaryBiproduct_of_distTriang (Triangle.mk f g h) hT hh
  exact ⟨X, Y, GX, GY, ⟨e⟩, hX, hGY⟩

/-- **No phase gap above one in an indecomposable object.** In a `2`-Calabi–Yau category, if `E`
is indecomposable (in every decomposition `E ≅ X ⊞ Y` one summand is zero) and its
Harder–Narasimhan filtration has nonzero first and last factors, then consecutive phases differ by
at most one. -/
theorem sub_phase_le_one_of_indecomposable (D : SerreFunctor.SerreFunctorData k C)
    (eS : D.S ≅ shiftFunctor C (2 : ℤ)) (s : Slicing C) {E : C} (F : HNFiltration C s.P E)
    (hE : ∀ X Y : C, Nonempty (E ≅ X ⊞ Y) → IsZero X ∨ IsZero Y)
    (hfirst : ∀ hn : 0 < F.n, ¬IsZero (F.factor ⟨0, hn⟩))
    (hlast : ∀ hn : 0 < F.n, ¬IsZero (F.factor ⟨F.n - 1, by omega⟩))
    (j : ℕ) (hj : j + 1 < F.n) : F.φ ⟨j, by omega⟩ - F.φ ⟨j + 1, hj⟩ ≤ 1 := by
  by_contra hc
  have hgap : F.φ ⟨j + 1, hj⟩ + 1 < F.φ ⟨j, by omega⟩ := by linarith
  obtain ⟨X, Y, GX, GY, ⟨e⟩, hX, hY⟩ := exists_iso_biprod_of_phase_gap D eS s F j hj hgap
  have hn : 0 < F.n := by omega
  rcases hE X Y ⟨e⟩ with hXz | hYz
  · -- `E ≅ Y` has all phases at most `φⱼ₊₁`, so the first factor maps to it by zero
    refine hfirst hn (F.firstFactor_isZero_of_hom_eq_zero C s hn fun u ↦ ?_)
    let hA := HNFiltration.single C (F.factor ⟨0, hn⟩) (F.φ ⟨0, hn⟩) (F.semistable ⟨0, hn⟩)
    have h0 : F.φ ⟨j, by omega⟩ ≤ F.φ ⟨0, hn⟩ :=
      F.hφ.antitone (Fin.mk_le_of_le_val (Nat.zero_le _))
    have hsnd : u ≫ e.hom ≫ biprod.snd = 0 :=
      s.hom_eq_zero_of_phase_gap C hA GY (fun a b ↦ by
        change GY.φ b < F.φ ⟨0, hn⟩
        linarith [hY b]) _
    have hue : u ≫ e.hom = 0 := biprod.hom_ext _ _ (hXz.eq_of_tgt _ _)
      (by rw [Category.assoc, hsnd, zero_comp])
    rw [← cancel_mono e.hom, hue, zero_comp]
  · -- `E ≅ X` has all phases at least `φⱼ`, so it maps to the last factor by zero
    refine hlast hn (F.lastFactor_isZero_of_hom_eq_zero C s hn fun u ↦ ?_)
    let hA := HNFiltration.single C (F.factor ⟨F.n - 1, by omega⟩) (F.φ ⟨F.n - 1, by omega⟩)
      (F.semistable ⟨F.n - 1, by omega⟩)
    have h0 : F.φ ⟨F.n - 1, by omega⟩ ≤ F.φ ⟨j + 1, hj⟩ :=
      F.hφ.antitone (Fin.mk_le_of_le_val (by simp; omega))
    have hfst : biprod.inl ≫ e.inv ≫ u = 0 :=
      s.hom_eq_zero_of_phase_gap C GX hA (fun a b ↦ by
        change F.φ ⟨F.n - 1, by omega⟩ < GX.φ a
        linarith [hX a]) _
    have hue : e.inv ≫ u = 0 := biprod.hom_ext' _ _ (by rw [hfst, comp_zero])
      (hYz.eq_of_src _ _)
    rw [← cancel_epi e.inv, hue, comp_zero]

/-- **No phase gap above one**, for the 2-Calabi–Yau inputs of the Mukai budget. -/
theorem TwoCYHypotheses.sub_phase_le_one_of_indecomposable {Λ : Type w'} [AddCommGroup Λ]
    {q : LinearMap.BilinForm ℤ Λ} {v : K₀ C →+ Λ} (hC : TwoCYHypotheses k C q v) (s : Slicing C)
    {E : C} (F : HNFiltration C s.P E)
    (hE : ∀ X Y : C, Nonempty (E ≅ X ⊞ Y) → IsZero X ∨ IsZero Y)
    (hfirst : ∀ hn : 0 < F.n, ¬IsZero (F.factor ⟨0, hn⟩))
    (hlast : ∀ hn : 0 < F.n, ¬IsZero (F.factor ⟨F.n - 1, by omega⟩))
    (j : ℕ) (hj : j + 1 < F.n) : F.φ ⟨j, by omega⟩ - F.φ ⟨j + 1, hj⟩ ≤ 1 := by
  obtain ⟨D, ⟨eS⟩⟩ := hC.serre
  exact Triangulated.sub_phase_le_one_of_indecomposable D eS s F hE hfirst hlast j hj

end CategoryTheory.Triangulated
