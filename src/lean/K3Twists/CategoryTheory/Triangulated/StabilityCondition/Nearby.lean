/-
Copyright (c) 2026 Chris Dare. All rights reserved.
Released under the MIT license.
-/
import K3Twists.CategoryTheory.Abelian.Uniserial
import K3Twists.CategoryTheory.Triangulated.StabilityCondition.IntersectingWalls

/-!
# Filtrations near a stability condition

This file collects what is known about the HN filtrations of a prestability condition `τ` close
to a prestability condition `σ`, in the form in which later files use them.

* **Nonsplit extensions in a slice.** For two `σ`-stable objects `A`, `B` of one phase `φ`, a
  nonsplit extension `A → E → B → A⟦1⟧` is semistable of phase `φ`, and its only subobjects in
  the heart `P_σ((φ - 1, φ])` are `0`, `A` and `E`
  (`PreStabilityCondition.WithClassMap.subobject_eq_of_isStable_of_nonsplit`). A stable object of
  phase `φ` is a simple object of that heart (`PreStabilityCondition.WithClassMap.simple_heartObj`).
* **Masses along a tower with separated phases.** If the factors `D_k` of a Postnikov tower of `E`
  are separated by cuts (every earlier factor has phases above the cut `c_k`, the factor `D_k`
  has phases at most `c_k`), then `m(E) = Σ_k m(D_k)`
  (`PreStabilityCondition.WithClassMap.mass_eq_sum_of_postnikovTower`).
* **Refinement.** If the slicings of `σ` and `τ` are `ε`-close and the `σ`-phases of the HN
  factors `A_k` of `E` are at least `2ε` apart, the `τ`-HN filtration of `E` refines its `σ`-HN
  filtration: each `A_k` has a `τ`-HN filtration with phases within `ε` of `φ_k`, these assemble
  into a `τ`-HN filtration of `E`, and `m_τ(E) = Σ_k m_τ(A_k)`
  (`PreStabilityCondition.WithClassMap.exists_hnFiltration_refinement_of_phaseClose`).

The equivariance of HN filtrations under an autoequivalence is
`WeakStabilityCondition.StabilityCondition.GroupAction.TriEquiv.exists_iso_of_hnFiltration`, with
masses `StabilitySpaceHypotheses.mass_smul`. The computation of the `τ`-HN filtration of an object
of a slice inside the abelian category `P_σ(φ)`, for its first step, is
`PreStabilityCondition.WithClassMap.greedy_rule_of_isPhaseGap` and
`PreStabilityCondition.WithClassMap.exists_chain_one_eq_of_isPhaseGap`.

## Main results

* `PreStabilityCondition.WithClassMap.simple_heartObj`
* `PreStabilityCondition.WithClassMap.subobject_eq_of_isStable_of_nonsplit`
* `PreStabilityCondition.WithClassMap.mass_eq_sum_of_postnikovTower`
* `PreStabilityCondition.WithClassMap.exists_hnFiltration_refinement_of_phaseClose`

## References

* T. Bridgeland, *Stability conditions on triangulated categories*, arXiv:math/0212237, §5
  (the abelian categories `P(φ)`), §7 (nearby stability conditions).
* A. Bayer, T. Bridgeland, *Derived automorphism groups of K3 surfaces of Picard rank 1*,
  arXiv:1310.8266, Lemma 2.7 (filtrations near a stability condition).

## Tags

stability condition, Harder–Narasimhan filtration, nearby stability condition, slice, mass
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open scoped ZeroObject

universe u v u'

namespace CategoryTheory.Triangulated

variable {C : Type u} [Category.{v} C] [HasZeroObject C] [HasShift C ℤ]
  [Preadditive C] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] [IsTriangulated C]

namespace PreStabilityCondition.WithClassMap

variable {Λ : Type u'} [AddCommGroup Λ] {v : K₀ C →+ Λ} (σ : WithClassMap C v)

/-! ### Nonsplit extensions of two stable objects of one phase -/

section Slice

variable {φ : ℝ}

/-- **A stable object of phase `φ` is simple in the heart `P((φ - 1, φ])`.** -/
theorem simple_heartObj {A : C} (hA : σ.slicing.IsStable φ A) : Simple (σ.heartObj hA.1) := by
  have hSerre := σ.isSerreClass_heartTop (φ - 1)
  have hA' : σ.slicing.heartTop C (φ - 1) (σ.heartObj hA.1) := (σ.heartTop_iff).mpr hA.1
  refine ⟨fun {Y} f _ ↦ ⟨fun hf h0 ↦ ?_, fun hf0 ↦ ?_⟩⟩
  · apply hA.2.1
    have hY : IsZero Y := by
      rw [IsZero.iff_id_eq_zero, ← cancel_mono f, h0, comp_zero, comp_zero]
    exact σ.isZero_obj_of_isZero (hY.of_iso (asIso f).symm)
  · let S := ShortComplex.mk f (cokernel.π f) (cokernel.condition f)
    have hS : S.ShortExact := ShortComplex.ShortExact.mk'
      (ShortComplex.exact_of_g_is_cokernel _ (cokernelIsCokernel f)) inferInstance inferInstance
    obtain ⟨δ, hT⟩ := Slicing.HeartCat.exists_distTriang_of_shortExact hS
    have hY : σ.slicing.P φ Y.obj :=
      (σ.heartTop_iff).mp ((σ.slicing.heartTop C (φ - 1)).prop_of_mono f hA')
    have hQ : σ.slicing.P φ (cokernel f).obj :=
      (σ.heartTop_iff).mp ((σ.slicing.heartTop C (φ - 1)).prop_of_epi (cokernel.π f) hA')
    rcases hA.2.2 _ _ _ hT hY hQ with hY0 | hQ0
    · exact absurd (IsZero.eq_of_src (X := Y) (by
        rw [IsZero.iff_id_eq_zero]
        exact ObjectProperty.hom_ext _ (hY0.eq_of_src _ _)) f 0) hf0
    · refine hS.isIso_f_iff.mpr ?_
      rw [IsZero.iff_id_eq_zero]
      exact ObjectProperty.hom_ext _ (hQ0.eq_of_src _ _)

/-- **A nonsplit extension of two stable objects of one phase.** Let `A`, `B` be stable of phase
`φ` and `A → E → B →δ A⟦1⟧` a distinguished triangle with `δ ≠ 0`. Then `E` is semistable of
phase `φ`, and the only subobjects of `E` in the heart `P((φ - 1, φ])` are `0`, the subobject
`A → E`, and `E`. (Every subobject of `E` in the heart lies in `P(φ)`, which is a Serre class of
the heart, so these are the subobjects of `E` in `P(φ)`.) -/
theorem subobject_eq_of_isStable_of_nonsplit {A E B : C} (hA : σ.slicing.IsStable φ A)
    (hB : σ.slicing.IsStable φ B) {i : A ⟶ E} {p : E ⟶ B} {δ : B ⟶ A⟦(1 : ℤ)⟧}
    (hT : Triangle.mk i p δ ∈ distTriang C) (hδ : δ ≠ 0) :
    ∃ hE : σ.slicing.P φ E, ∀ T : Subobject (σ.heartObj hE),
      T = ⊥ ∨ T = σ.subobjectOfTriangle hE hA.1 hB.1 hT ∨ T = ⊤ := by
  have hE : σ.slicing.P φ E := σ.slicing.semistable_of_geProp_of_leProp
    (σ.slicing.geProp_ext₂ hT (σ.slicing.geProp_of_semistable C hA.1)
      (σ.slicing.geProp_of_semistable C hB.1))
    (σ.slicing.leProp_ext₂ hT (σ.slicing.leProp_of_semistable C hA.1 le_rfl)
      (σ.slicing.leProp_of_semistable C hB.1 le_rfl))
  refine ⟨hE, fun T ↦ ?_⟩
  have hA1 : σ.slicing.P φ A := hA.1
  have hB1 : σ.slicing.P φ B := hB.1
  have hS := Slicing.HeartCat.shortExact_of_distTriang (X₁ := σ.heartObj hA1)
    (X₂ := σ.heartObj hE) (X₃ := σ.heartObj hB1) (f := ObjectProperty.homMk i)
    (g := ObjectProperty.homMk p) hT
  have := hS.mono_f
  have : Simple (σ.heartObj hA1) := σ.simple_heartObj hA
  have : Simple (σ.heartObj hB1) := σ.simple_heartObj hB
  have hns : ∀ s : σ.heartObj hB1 ⟶ σ.heartObj hE,
      s ≫ (ObjectProperty.homMk p : σ.heartObj hE ⟶ σ.heartObj hB1) ≠ 𝟙 _ := by
    intro s hs
    apply hδ
    obtain ⟨s', hs'⟩ : ∃ s' : B ⟶ E, s' ≫ p = 𝟙 B := ⟨s.hom, congrArg (fun g ↦ g.hom) hs⟩
    have h2 : p ≫ δ = 0 := comp_distTriang_mor_zero₂₃ _ hT
    have h3 : δ = s' ≫ p ≫ δ := by
      rw [← Category.assoc, hs', Category.id_comp]
    rw [h3, h2, comp_zero]
  exact hS.subobject_eq_of_nonsplit hns T

end Slice

/-! ### Masses along a tower with separated phases -/

/-- **The mass along a tower with separated phases.** Let `T` be a Postnikov tower of `E` with
factors `D_k`, and let `c_k` be cuts such that `D_k` has phases at most `c_k` and every earlier
factor `D_j`, `j < k`, has phases above `c_k`. Then `m(E) = Σ_k m(D_k)`. -/
theorem mass_eq_sum_of_postnikovTower {E : C} (T : PostnikovTower C E) (c : Fin T.n → ℝ)
    (hle : ∀ k, σ.slicing.leProp C (c k) (T.factor k))
    (hgt : ∀ j k, j < k → σ.slicing.gtProp C (c k) (T.factor j)) :
    σ.mass E = ∑ k, σ.mass (T.factor k) := by
  classical
  have step : ∀ m (hm : m ≤ T.n),
      σ.mass (T.chain.obj' m (by omega)) =
        (∑ k : Fin T.n, if k.val < m then σ.mass (T.factor k) else 0) ∧
      ∀ k : Fin T.n, m ≤ k.val → σ.slicing.gtProp C (c k) (T.chain.obj' m (by omega)) := by
    intro m
    induction m with
    | zero =>
      intro _
      have h0 : IsZero (T.chain.obj' 0 (by omega)) := T.base_isZero
      exact ⟨(σ.mass_of_isZero h0).trans (by simp), fun k _ ↦ Or.inl h0⟩
    | succ m ih =>
      intro hm
      obtain ⟨ihm, ihg⟩ := ih (by omega)
      let k₀ : Fin T.n := ⟨m, by omega⟩
      obtain ⟨e₁⟩ := T.triangle_obj₁ k₀
      obtain ⟨e₂⟩ := T.triangle_obj₂ k₀
      have hT := T.triangle_dist k₀
      have h₁ : ∀ k : Fin T.n, m ≤ k.val →
          σ.slicing.gtProp C (c k) (T.triangle k₀).obj₁ := fun k hk ↦
        (σ.slicing.gtProp C (c k)).prop_of_iso e₁.symm (ihg k hk)
      have hmass : σ.mass (T.triangle k₀).obj₂ =
          σ.mass (T.triangle k₀).obj₁ + σ.mass (T.factor k₀) :=
        σ.mass_eq_add_of_triangle hT (h₁ k₀ le_rfl) (hle k₀)
      refine ⟨?_, fun k hk ↦ ?_⟩
      · rw [← σ.mass_iso e₂, hmass, σ.mass_iso e₁, ihm]
        rw [show (∑ k : Fin T.n, if k.val < m + 1 then σ.mass (T.factor k) else 0) =
            ∑ k : Fin T.n, ((if k.val < m then σ.mass (T.factor k) else 0) +
              if k = k₀ then σ.mass (T.factor k) else 0) from
          Finset.sum_congr rfl fun k _ ↦ by
            by_cases h : k.val < m
            · have : k ≠ k₀ := fun h' ↦ by simp [h', k₀] at h
              simp [h, this, show k.val < m + 1 by omega]
            · by_cases h' : k = k₀
              · subst h'
                simp [k₀]
              · have : ¬ k.val < m + 1 := fun h'' ↦ h' (Fin.ext (by simp [k₀]; omega))
                simp [h, h', this]]
        rw [Finset.sum_add_distrib, Finset.sum_ite_eq' Finset.univ k₀]
        simp
      · have hk₀ : k₀ < k := Fin.mk_lt_mk.2 (by omega)
        exact (σ.slicing.gtProp C (c k)).prop_of_iso e₂
          (σ.slicing.gtProp_ext₂ hT (h₁ k (by omega)) (hgt k₀ k hk₀))
  obtain ⟨h, -⟩ := step T.n le_rfl
  obtain ⟨eE⟩ := T.top_iso
  rw [← σ.mass_iso eE]
  refine h.trans (Finset.sum_congr rfl fun k _ ↦ ?_)
  simp [k.isLt]

/-! ### Refinement of a filtration at a nearby prestability condition -/

section Refinement

variable (τ : WithClassMap C v) {ε : ℝ}

omit [IsTriangulated C] in
/-- The `τ`-phases of a `σ`-semistable object of phase `φ` lie within `ε` of `φ` when the slicings
are `ε`-close: some `τ`-HN filtration has all its phases in `(φ - ε, φ + ε)`. -/
theorem exists_hnFiltration_abs_sub_lt_of_phaseClose
    (hclose : σ.slicing.PhaseClose τ.slicing ε) {φ : ℝ} {B : C} (hB : σ.slicing.P φ B) :
    ∃ G : HNFiltration C τ.slicing.P B, ∀ j, |G.φ j - φ| < ε := by
  by_cases hB0 : IsZero B
  · exact ⟨HNFiltration.zero C B hB0, fun j ↦ j.elim0⟩
  obtain ⟨G, hn, -, -, -, -, hb⟩ := τ.slicing.exists_hn_phase_bounds hB0
  obtain ⟨hpσ, hmσ⟩ := σ.slicing.phiPlus_eq_phiMinus_of_semistable' hB0 hB
  obtain ⟨h₁, h₂⟩ := hclose B hB0
  rw [hpσ] at h₁
  rw [hmσ] at h₂
  refine ⟨G, fun j ↦ ?_⟩
  obtain ⟨hlo, hhi⟩ := hb j
  rw [abs_lt] at h₁ h₂ ⊢
  constructor <;> linarith

/-- **Refinement of the HN filtration at a nearby prestability condition.** Let the slicings of
`σ` and `τ` be `ε`-close, and let `E` have a `σ`-HN filtration `F` whose phases are at least `2ε`
apart. Then each factor `A_k` of `F` has a `τ`-HN filtration `G_k` with phases within `ε` of
`φ_k`; these assemble into a `τ`-HN filtration `H` of `E` (each factor of `H` is, with its phase,
a factor of some `G_k`); and `m_τ(E) = Σ_k m_τ(A_k)`. -/
theorem exists_hnFiltration_refinement_of_phaseClose
    (hclose : σ.slicing.PhaseClose τ.slicing ε) {E : C} (F : HNFiltration C σ.slicing.P E)
    (hsep : ∀ k l : Fin F.n, k < l → 2 * ε ≤ F.φ k - F.φ l) :
    ∃ (G : ∀ k : Fin F.n, HNFiltration C τ.slicing.P (F.factor k))
      (H : HNFiltration C τ.slicing.P E),
      (∀ k j, |(G k).φ j - F.φ k| < ε) ∧
      (∀ i, ∃ k j, H.φ i = (G k).φ j ∧ Nonempty (H.factor i ≅ (G k).factor j)) ∧
      τ.mass E = ∑ k, τ.mass (F.factor k) := by
  choose G hG using fun k ↦
    σ.exists_hnFiltration_abs_sub_lt_of_phaseClose τ hclose (F.semistable k)
  have hsep' : ∀ k l : Fin F.n, k < l → ∀ i j, (G l).φ j < (G k).φ i := fun k l hkl i j ↦ by
    have h₁ := hG k i
    have h₂ := hG l j
    have h₃ := hsep k l hkl
    rw [abs_lt] at h₁ h₂
    linarith
  obtain ⟨H, hH, -⟩ := HNFiltration.exists_refinement F G hsep'
  refine ⟨G, H, hG, hH, ?_⟩
  -- the cuts `φ_k + ε` separate the factors
  have hle : ∀ k, τ.slicing.leProp C (F.φ k + ε) (F.toPostnikovTower.factor k) := fun k ↦ by
    by_cases hn : (G k).n = 0
    · exact Or.inl ((G k).isZero_of_length_zero hn)
    exact τ.slicing.leProp_of_hn C (G k) _
      (fun j ↦ by have := hG k j; rw [abs_lt] at this; linarith) (by omega)
  have hgt : ∀ j k : Fin F.n, j < k →
      τ.slicing.gtProp C (F.φ k + ε) (F.toPostnikovTower.factor j) := fun j k hjk ↦ by
    by_cases hn : (G j).n = 0
    · exact Or.inl ((G j).isZero_of_length_zero hn)
    exact τ.slicing.gtProp_of_hn C (G j) _
      (fun i ↦ by
        have h₁ := hG j i
        have h₂ := hsep j k hjk
        rw [abs_lt] at h₁
        linarith) (by omega)
  exact τ.mass_eq_sum_of_postnikovTower F.toPostnikovTower _ hle hgt

end Refinement

end PreStabilityCondition.WithClassMap

end CategoryTheory.Triangulated
