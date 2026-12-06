/-
Copyright (c) 2026 Chris Dare. All rights reserved.
Released under the MIT license.
-/
import K3Twists.CategoryTheory.Triangulated.SerreFunctor.TwoCalabiYau
import K3Twists.CategoryTheory.Triangulated.StabilityCondition.Mass
import K3Twists.CategoryTheory.Triangulated.StabilityCondition.Weak.Foundation.Slicing.Evaluation
import DerivedAlgGeo.CategoryTheory.Triangulated.StabilityCondition.Weak.Foundation.Slicing.IntrinsicPhases
/-!
# Consecutive HN phases of an indecomposable object in a 2-Calabi–Yau category

Let `C` be a `k`-linear pretriangulated category with a Serre functor `S ≅ ⟦2⟧` (a
`2`-Calabi–Yau category: `D^b(X)` of a K3 surface, a K3 category, or the Kuznetsov component of a
cubic fourfold) and `s` a slicing of `C`. An indecomposable object cannot have a gap of more than
one between two consecutive HN phases.

Cut the HN filtration of `Y` above the `(i+1)`-st factor: `Y' → Y → Y'' → Y'⟦1⟧`, with the phases
of `Y'` above `t + 1` and those of `Y''` at most `t`, `t = φ_{i+1}`. The connecting map lies in
`Hom(Y'', Y'⟦1⟧)`, whose dual is `Hom(Y'⟦1⟧, S Y'') = Hom(Y'⟦1⟧, Y''⟦2⟧)`; this vanishes by the
slicing axiom, so the triangle splits and `Y ≅ Y' ⊞ Y''`. For `Y` indecomposable one of the two is
zero, which no HN filtration with nonzero factors allows. Kikuta–Koseki–Ouchi (*Thurston
compactifications of spaces of stability conditions on curves*, arXiv:2504.12253, Lemma 3.3) prove
the case of aligned phases.

Only the injectivity of `Hom(A, B) → Hom(B, S A)^*` is used
(`SerreFunctor.SerreFunctorData.pairing_separating_left`), so no Hom-finiteness is needed.

## Main results

* `Slicing.hom_eq_zero_of_gtProp_add_one_leProp`: in a `2`-Calabi–Yau category, every map
  `Y ⟶ X⟦1⟧` from an object of phases at most `t` to the shift of one of phases above `t + 1`
  vanishes.
* `Slicing.isZero_or_isZero_of_indecomposable`: a distinguished triangle `X → E → Y → X⟦1⟧` with
  `X` of phases above `t + 1`, `Y` of phases at most `t` and `E` indecomposable has `X = 0` or
  `Y = 0`.
* `HNFiltration.phase_le_phase_succ_add_one`: **an indecomposable object has consecutive HN
  phases at distance at most one**, `φ_i ≤ φ_{i+1} + 1`, for every HN filtration with nonzero
  factors.
* `HNFiltration.phiPlus_sub_phiMinus_le`: hence `φ⁺ - φ⁻ ≤ n - 1`, so the number of HN factors is
  at least `1 + φ⁺ - φ⁻`.
* `PreStabilityCondition.WithClassMap.mul_le_mass_of_indecomposable`: if every nonzero semistable
  object has `‖Z‖ ≥ s₀`, an indecomposable object has mass at least `s₀ (1 + φ⁺ - φ⁻)`. This is the
  lower bound of the mass of a cell object of a spherical twist, once its extreme phases are
  bounded through nonzero maps from and to shifts of the centre.
* `TwoCYHypotheses.phase_le_phase_succ_add_one`: the same over the `2`-Calabi–Yau inputs of the
  library, whose Serre functor is the shift by two.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated

universe w w' v u

namespace CategoryTheory.Triangulated

variable {C : Type u} [Category.{v} C] [HasZeroObject C] [HasShift C ℤ]
  [Preadditive C] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]
  {k : Type w} [Field k] [Linear k C]

namespace Slicing

/-- **Serre vanishing of the connecting map.** If the Serre functor is the shift by two, every
map `Y ⟶ X⟦1⟧` with `Y` of phases at most `t` and `X` of phases above `t + 1` vanishes: its
Serre dual space `Hom(X⟦1⟧, Y⟦2⟧)` is zero. -/
theorem hom_eq_zero_of_gtProp_add_one_leProp (s : Slicing C)
    (D : SerreFunctor.SerreFunctorData k C) (e : D.S ≅ shiftFunctor C (2 : ℤ)) {t : ℝ}
    {X Y : C} (hX : s.gtProp C (t + 1) X) (hY : s.leProp C t Y) (h : Y ⟶ X⟦(1 : ℤ)⟧) :
    h = 0 := by
  refine D.pairing_separating_left Y (X⟦(1 : ℤ)⟧) h fun g => ?_
  have h1 := s.gtProp_shift C (t + 1) X 1 hX
  have h2 := s.leProp_shift C t Y 2 hY
  have e1 : t + 1 + ((1 : ℤ) : ℝ) = t + 2 := by push_cast; ring
  have e2 : t + ((2 : ℤ) : ℝ) = t + 2 := by push_cast; ring
  rw [e1] at h1
  rw [e2] at h2
  have h0 : g ≫ (e.app Y).hom = 0 := s.hom_eq_zero_of_gtProp_leProp h1 h2 _
  have hg : g = 0 := (cancel_mono (e.app Y).hom).1 (h0.trans zero_comp.symm)
  rw [hg, map_zero]

/-- **An indecomposable object does not straddle a gap of length one.** For a distinguished
triangle `X → E → Y → X⟦1⟧` with `X` of phases above `t + 1` and `Y` of phases at most `t`, the
connecting map vanishes, so `E ≅ X ⊞ Y`; if `E` is indecomposable, `X = 0` or `Y = 0`. -/
theorem isZero_or_isZero_of_indecomposable (s : Slicing C)
    (D : SerreFunctor.SerreFunctorData k C) (e : D.S ≅ shiftFunctor C (2 : ℤ)) {t : ℝ}
    {X E Y : C} {f : X ⟶ E} {g : E ⟶ Y} {h : Y ⟶ X⟦(1 : ℤ)⟧}
    (hT : Triangle.mk f g h ∈ distTriang C) (hX : s.gtProp C (t + 1) X) (hY : s.leProp C t Y)
    (hE : Indecomposable E) : IsZero X ∨ IsZero Y := by
  have h0 : h = 0 := s.hom_eq_zero_of_gtProp_add_one_leProp D e hX hY h
  obtain ⟨iso, -⟩ := exists_iso_binaryBiproduct_of_distTriang _ hT h0
  exact hE.2 X Y iso

end Slicing

/-- **Consecutive HN phases of an indecomposable object are at distance at most one**, in a
`2`-Calabi–Yau category: for every HN filtration with nonzero factors, `φ_i ≤ φ_{i+1} + 1`. -/
theorem HNFiltration.phase_le_phase_succ_add_one [IsTriangulated C] (s : Slicing C)
    (D : SerreFunctor.SerreFunctorData k C) (e : D.S ≅ shiftFunctor C (2 : ℤ)) {E : C}
    (hE : Indecomposable E) (F : HNFiltration C s.P E) (hF : ∀ j, ¬IsZero (F.factor j))
    (i : ℕ) (hi : i + 1 < F.n) : F.φ ⟨i, by omega⟩ ≤ F.φ ⟨i + 1, hi⟩ + 1 := by
  by_contra hlt
  push Not at hlt
  have hn : 0 < F.n := by omega
  obtain ⟨X, Y, GX, GY, f, g, h, hT, hGX, hGY, -, hGXorig⟩ :=
    F.exists_split_at_cutoff C (F.φ ⟨i + 1, hi⟩)
  set t := F.φ ⟨i + 1, hi⟩ with ht
  have hX : s.gtProp C (t + 1) X := by
    by_cases hGn : 0 < GX.n
    · refine s.gtProp_of_hn C GX (t + 1) (fun j => ?_) hGn
      obtain ⟨l, hl⟩ := hGXorig j
      have hlt' : t < F.φ l := hl ▸ hGX j
      have hli : l.val ≤ i := by
        by_contra hli
        push Not at hli
        have : F.φ l ≤ t := F.hφ.antitone (Fin.mk_le_mk.mpr (by omega))
        linarith
      have : F.φ ⟨i, by omega⟩ ≤ F.φ l := F.hφ.antitone (Fin.mk_le_mk.mpr hli)
      rw [hl]
      linarith
    · exact Or.inl (GX.isZero_of_length_zero (by omega))
  have hY : s.leProp C t Y := by
    by_cases hGn : 0 < GY.n
    · exact s.leProp_of_hn C GY t hGY hGn
    · exact Or.inl (GY.isZero_of_length_zero (by omega))
  rcases s.isZero_or_isZero_of_indecomposable D e hT hX hY hE with hX0 | hY0
  · -- `E ≅ Y` has phases at most `t`, so the first factor, of phase `φ₀ > t`, is zero
    have : IsIso g := (Triangle.isZero₁_iff_isIso₂ _ hT).1 hX0
    have h0 : t < F.φ ⟨0, hn⟩ := by
      have : F.φ ⟨i, by omega⟩ ≤ F.φ ⟨0, hn⟩ :=
        F.hφ.antitone (Fin.mk_le_mk.mpr (Nat.zero_le _))
      linarith
    have hfac : s.gtProp C t (F.factor ⟨0, hn⟩) :=
      s.gtProp_of_hn C (HNFiltration.single C _ _ (F.semistable ⟨0, hn⟩)) t (fun _ => h0)
        (by change 0 < 1; omega)
    refine hF ⟨0, hn⟩ (F.firstFactor_isZero_of_hom_eq_zero C s hn fun a => ?_)
    have hag : a ≫ g = 0 := s.hom_eq_zero_of_gtProp_leProp hfac hY _
    exact (cancel_mono g).1 (hag.trans zero_comp.symm)
  · -- `E ≅ X` has phases above `t`, so the last factor, of phase `φ_{n-1} ≤ t`, is zero
    have : IsIso f := (Triangle.isZero₃_iff_isIso₁ _ hT).1 hY0
    have h0 : F.φ ⟨F.n - 1, by omega⟩ ≤ t := F.hφ.antitone (Fin.mk_le_mk.mpr (by omega))
    have hfac : s.leProp C t (F.factor ⟨F.n - 1, by omega⟩) :=
      s.leProp_of_hn C (HNFiltration.single C _ _ (F.semistable ⟨F.n - 1, by omega⟩)) t
        (fun _ => h0) (by change 0 < 1; omega)
    refine hF ⟨F.n - 1, by omega⟩ (F.lastFactor_isZero_of_hom_eq_zero C s hn fun a => ?_)
    have hfa : f ≫ a = 0 :=
      s.hom_eq_zero_of_gtProp_leProp (s.gtProp_anti C (by linarith : t ≤ t + 1) X hX) hfac _
    exact (cancel_epi f).1 (hfa.trans comp_zero.symm)

/-- **The width bound**: `φ₀ - φ_j ≤ j` for an indecomposable object of a `2`-Calabi–Yau
category and an HN filtration with nonzero factors. -/
theorem HNFiltration.phase_zero_le_phase_add [IsTriangulated C] (s : Slicing C)
    (D : SerreFunctor.SerreFunctorData k C) (e : D.S ≅ shiftFunctor C (2 : ℤ)) {E : C}
    (hE : Indecomposable E) (F : HNFiltration C s.P E) (hF : ∀ j, ¬IsZero (F.factor j))
    (j : ℕ) (hj : j < F.n) : F.φ ⟨0, by omega⟩ ≤ F.φ ⟨j, hj⟩ + j := by
  induction j with
  | zero => simp
  | succ j ih =>
    have h1 := ih (by omega)
    have h2 := F.phase_le_phase_succ_add_one s D e hE hF j hj
    push_cast
    linarith

/-- **The number of HN factors of an indecomposable object** of a `2`-Calabi–Yau category is at
least `1 + φ⁺ - φ⁻`: `φ⁺ - φ⁻ ≤ n - 1` for an HN filtration with nonzero factors. -/
theorem HNFiltration.phiPlus_sub_phiMinus_le [IsTriangulated C] (s : Slicing C)
    (D : SerreFunctor.SerreFunctorData k C) (e : D.S ≅ shiftFunctor C (2 : ℤ)) {E : C}
    (hE : Indecomposable E) (F : HNFiltration C s.P E) (hF : ∀ j, ¬IsZero (F.factor j))
    (hn : 0 < F.n) : F.phiPlus C hn - F.phiMinus C hn ≤ (F.n : ℝ) - 1 := by
  have := F.phase_zero_le_phase_add s D e hE hF (F.n - 1) (by omega)
  have hcast : ((F.n - 1 : ℕ) : ℝ) = (F.n : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega)]; simp
  simp only [HNFiltration.phiPlus, HNFiltration.phiMinus]
  linarith

/-- **The mass of an indecomposable object** of a `2`-Calabi–Yau category: if every nonzero
semistable object has a charge of norm at least `s₀ ≥ 0`, an indecomposable object has mass at
least `s₀ (1 + φ⁺ - φ⁻)`, computed on any HN filtration with nonzero factors. -/
theorem PreStabilityCondition.WithClassMap.mul_le_mass_of_indecomposable [IsTriangulated C]
    {Λ : Type w'} [AddCommGroup Λ] {v : K₀ C →+ Λ} (σ : PreStabilityCondition.WithClassMap C v)
    (D : SerreFunctor.SerreFunctorData k C) (e : D.S ≅ shiftFunctor C (2 : ℤ)) {s₀ : ℝ}
    (hs₀ : 0 ≤ s₀) (hZ : ∀ φ X, σ.slicing.P φ X → ¬IsZero X → s₀ ≤ ‖σ.charge X‖) {E : C}
    (hE : Indecomposable E) (F : HNFiltration C σ.slicing.P E) (hF : ∀ j, ¬IsZero (F.factor j))
    (hn : 0 < F.n) : s₀ * (1 + F.phiPlus C hn - F.phiMinus C hn) ≤ σ.mass E := by
  have hw := F.phiPlus_sub_phiMinus_le σ.slicing D e hE hF hn
  have hsum : (F.n : ℝ) * s₀ ≤ σ.mass E := by
    rw [σ.mass_eq_sum F]
    calc (F.n : ℝ) * s₀ = ∑ _i : Fin F.n, s₀ := by simp
      _ ≤ ∑ i, ‖σ.charge (F.factor i)‖ :=
        Finset.sum_le_sum fun i _ => hZ _ _ (F.semistable i) (hF i)
  nlinarith

namespace TwoCYHypotheses

variable {Λ : Type w'} [AddCommGroup Λ] {q : LinearMap.BilinForm ℤ Λ} {v : K₀ C →+ Λ}

/-- **Consecutive HN phases over the `2`-Calabi–Yau inputs**: an indecomposable object has
`φ_i ≤ φ_{i+1} + 1` for every slicing and every HN filtration with nonzero factors. -/
theorem phase_le_phase_succ_add_one [IsTriangulated C] (h : TwoCYHypotheses k C q v) (s : Slicing C)
    {E : C} (hE : Indecomposable E) (F : HNFiltration C s.P E) (hF : ∀ j, ¬IsZero (F.factor j))
    (i : ℕ) (hi : i + 1 < F.n) : F.φ ⟨i, by omega⟩ ≤ F.φ ⟨i + 1, hi⟩ + 1 := by
  obtain ⟨D, ⟨e⟩⟩ := h.serre
  exact F.phase_le_phase_succ_add_one s D e hE hF i hi

/-- **The number of HN factors over the `2`-Calabi–Yau inputs**: `φ⁺ - φ⁻ ≤ n - 1`. -/
theorem phiPlus_sub_phiMinus_le [IsTriangulated C] (h : TwoCYHypotheses k C q v) (s : Slicing C)
    {E : C} (hE : Indecomposable E) (F : HNFiltration C s.P E) (hF : ∀ j, ¬IsZero (F.factor j))
    (hn : 0 < F.n) : F.phiPlus C hn - F.phiMinus C hn ≤ (F.n : ℝ) - 1 := by
  obtain ⟨D, ⟨e⟩⟩ := h.serre
  exact F.phiPlus_sub_phiMinus_le s D e hE hF hn

end TwoCYHypotheses

end CategoryTheory.Triangulated
