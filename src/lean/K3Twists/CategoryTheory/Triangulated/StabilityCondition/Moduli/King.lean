/-
Copyright (c) 2026 Chris Dare. All rights reserved.
Released under the MIT license.
-/
import K3Twists.CategoryTheory.Triangulated.StabilityCondition.Weak.Foundation.Slicing.ExtensionClosure
import K3Twists.CategoryTheory.Triangulated.StabilityCondition.Weak.Foundation.Slicing.Heart
import K3Twists.CategoryTheory.Triangulated.StabilityCondition.Weak.Foundation.Slicing.ShortStep
import Mathlib.CategoryTheory.Abelian.Exact

/-!
# Semistable objects of a heart as King-semistable modules

Let `σ = (Z, P)` be a stability condition and `𝒜 = P((t, t+1])` the heart at `t`. For a phase
`φ ∈ (t, t+1]` and an object `E` of `𝒜` whose charge lies on the ray of phase `φ`, `E` is
semistable of phase `φ` exactly when `Im(e^{-iπφ} Z(F)) ≤ 0` for every subobject `F` of `E` in
`𝒜`, and stable exactly when the inequality is strict for the proper nonzero subobjects
(Bridgeland, arXiv:math/0212237, proof of Proposition 5.3). Through an equivalence `Ξ` of `𝒜`
with a category of modules whose dimension vectors compute `Z`, this is King's
`λ`-(semi)stability for `λ(d') = Im(Z(d') / Z(E))` (King, *Moduli of representations of finite
dimensional algebras*, 1994).

## Main definitions

* `CategoryTheory.IsKingSemistable μ X`: `μ(F) ≤ 0` for every subobject `F` of `X`.
* `CategoryTheory.IsKingStable μ X`: `X ≠ 0` and `μ(F) < 0` for every proper nonzero subobject.

## Main results

* `PreStabilityCondition.WithClassMap.semistable_iff_forall_mono` and
  `PreStabilityCondition.WithClassMap.isStable_iff_forall_mono`: the criterion in the heart.
* `PreStabilityCondition.WithClassMap.semistable_iff_isKingSemistable` and
  `PreStabilityCondition.WithClassMap.isStable_iff_isKingStable`: an object of charge
  `r e^{iπφ}`, `r > 0`, is (semi)stable of phase `φ` exactly when it lies in the heart and its
  image under `Ξ` is King-(semi)stable for `λ`.

## What is not here

The target of `Ξ` is any category with zero morphisms, and the dimension vector any function to
`ι → ℕ` whose weighted sum is the charge of the corresponding object of the heart. The category
of nilpotent modules over a quiver with relations, its dimension vectors and the equivalence with
a heart of finite length are not built; they are the hypotheses of the results.

## Tags

stability condition, heart, King stability, quiver representation, semistable
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated

universe w₁ w₂ v u u'

namespace CategoryTheory

variable {M : Type w₂} [Category.{w₁} M]

/-- **King semistability** for a function `μ` on objects: `μ(F) ≤ 0` for every subobject `F` of
`X`. For modules over a quiver with relations, `μ` is a linear form on dimension vectors
vanishing on that of `X`. -/
def IsKingSemistable (μ : M → ℝ) (X : M) : Prop :=
  ∀ ⦃F : M⦄ (i : F ⟶ X), Mono i → μ F ≤ 0

/-- **King stability**: `X` is nonzero and `μ(F) < 0` for every proper nonzero subobject `F`. -/
def IsKingStable (μ : M → ℝ) (X : M) : Prop :=
  ¬IsZero X ∧ ∀ ⦃F : M⦄ (i : F ⟶ X), Mono i → ¬IsZero F → ¬IsIso i → μ F < 0

end CategoryTheory

namespace CategoryTheory.Triangulated

variable {C : Type u} [Category.{v} C] [HasZeroObject C] [HasShift C ℤ]
  [Preadditive C] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] [IsTriangulated C]

namespace PreStabilityCondition.WithClassMap

variable {Λ : Type u'} [AddCommGroup Λ] {v : K₀ C →+ Λ} (σ : WithClassMap C v) {t φ : ℝ}

omit [IsTriangulated C] in
private lemma ltProp_of_leProp_of_lt (s : Slicing C) {a b : ℝ} (h : a < b) {E : C}
    (hE : s.leProp C a E) : s.ltProp C b E := by
  rcases hE with hE | ⟨F, hF, hle⟩
  · exact Or.inl hE
  · exact Or.inr ⟨F, hF, hle.trans_lt h⟩

private lemma isZero_of_mono_eq_zero {A : Type*} [Category A] [HasZeroMorphisms A] {X Y : A}
    (i : X ⟶ Y) [Mono i] (h : i = 0) : IsZero X :=
  (IsZero.iff_id_eq_zero X).2 ((cancel_mono i).1 (by rw [h]; simp))

omit [IsTriangulated C] in
private lemma obj_isZero {a : ℝ} {X : σ.slicing.HeartCat C a} (hX : IsZero X) : IsZero X.obj := by
  rw [IsZero.iff_id_eq_zero] at hX ⊢
  exact congrArg (fun f => f.hom) hX

omit [IsTriangulated C] in
private lemma charge_eq_of_iso {X Y : C} (e : X ≅ Y) : σ.charge X = σ.charge Y := by
  simp only [charge_def, classOf_iso C v e]

omit [IsTriangulated C] in
private lemma imPhase_eq_zero_of_semistable {E : C} (hE : σ.slicing.P φ E) :
    σ.imPhase φ E = 0 := by
  obtain ⟨m, -, -, he⟩ := σ.exists_imPhase_of_semistable φ hE
  simp [he]

omit [IsTriangulated C] in
private lemma gtProp_heart (hφ : φ ≤ t + 1) (X : σ.slicing.HeartCat C t) :
    σ.slicing.gtProp C (φ - 1) X.obj :=
  σ.slicing.gtProp_anti C (by linarith) _ X.property.1

/-- An object of the heart `P((t, t+1])` whose subobjects in the heart with phases above `φ` are
all zero has its phases at most `φ`. -/
theorem leProp_of_forall_mono (htφ : t ≤ φ) (hφ : φ ≤ t + 1) (E : σ.slicing.HeartCat C t)
    (h : ∀ ⦃F : σ.slicing.HeartCat C t⦄ (i : F ⟶ E), Mono i → σ.slicing.gtProp C φ F.obj →
      IsZero F.obj) :
    σ.slicing.leProp C φ E.obj := by
  obtain ⟨X₁, X₃, i, p, w, hS, h₁, h₃⟩ := σ.slicing.exists_shortExact_heartAbove C htφ hφ E
  have hz : IsZero X₁ := Slicing.HeartCat.isZero_of_obj_isZero C (h i hS.mono_f h₁)
  have : IsIso p := hS.isIso_g_iff.2 hz
  exact ObjectProperty.prop_of_iso _ ((σ.slicing.heartProp C t).ι.mapIso (asIso p)).symm h₃

/-- A subobject in the heart of an object of phase `φ` has phases at most `φ`. -/
theorem leProp_of_mono_of_semistable (htφ : t ≤ φ) (hφ : φ ≤ t + 1)
    {F E : σ.slicing.HeartCat C t} (i : F ⟶ E) [Mono i] (hE : σ.slicing.P φ E.obj) :
    σ.slicing.leProp C φ F.obj :=
  σ.leProp_of_forall_mono htφ hφ F fun F' j _ hF' => by
    have h0 : (j ≫ i).hom = 0 := Slicing.hom_eq_zero_of_gtProp_leProp σ.slicing hF'
      (σ.slicing.leProp_of_semistable C hE le_rfl) _
    exact σ.obj_isZero (isZero_of_mono_eq_zero (j ≫ i) (ObjectProperty.hom_ext _ h0))

/-- **Semistability in a heart** (Bridgeland, arXiv:math/0212237, proof of Proposition 5.3). For
`φ ∈ (t, t+1]` and `E` in the heart `P((t, t+1])` with `Im(e^{-iπφ} Z(E)) = 0`, `E` is semistable
of phase `φ` exactly when `Im(e^{-iπφ} Z(F)) ≤ 0` for every subobject `F` of `E` in the heart. -/
theorem semistable_iff_forall_mono (htφ : t < φ) (hφ : φ ≤ t + 1) (E : σ.slicing.HeartCat C t)
    (hE : σ.imPhase φ E.obj = 0) :
    σ.slicing.P φ E.obj ↔
      ∀ ⦃F : σ.slicing.HeartCat C t⦄ (i : F ⟶ E), Mono i → σ.imPhase φ F.obj ≤ 0 := by
  constructor
  · intro hP F i _
    exact σ.imPhase_nonpos (σ.gtProp_heart hφ F)
      (σ.leProp_of_mono_of_semistable htφ.le hφ i hP)
  · intro h
    by_cases hE0 : IsZero E.obj
    · exact σ.slicing.zero_mem_of_isZero C φ _ hE0
    refine σ.semistable_of_imPhase_eq_zero hE0 (σ.gtProp_heart hφ E)
      (σ.leProp_of_forall_mono htφ.le hφ E fun F i hi hF => ?_) hE
    by_contra hF0
    have := σ.imPhase_pos hF0 hF
      (ltProp_of_leProp_of_lt σ.slicing (by linarith : t + 1 < φ + 1) F.property.2)
    linarith [h i hi]

/-- **Stability in a heart.** For `φ ∈ (t, t+1]` and `E` in the heart `P((t, t+1])` with
`Im(e^{-iπφ} Z(E)) = 0`, `E` is stable of phase `φ` exactly when it is nonzero and
`Im(e^{-iπφ} Z(F)) < 0` for every proper nonzero subobject `F` of `E` in the heart. -/
theorem isStable_iff_forall_mono (htφ : t < φ) (hφ : φ ≤ t + 1) (E : σ.slicing.HeartCat C t)
    (hE : σ.imPhase φ E.obj = 0) :
    σ.slicing.IsStable φ E.obj ↔ ¬IsZero E.obj ∧
      ∀ ⦃F : σ.slicing.HeartCat C t⦄ (i : F ⟶ E), Mono i → ¬IsZero F.obj → ¬IsIso i →
        σ.imPhase φ F.obj < 0 := by
  constructor
  · rintro ⟨hP, hE0, hst⟩
    refine ⟨hE0, fun F i _ hF0 hiso => ?_⟩
    refine lt_of_le_of_ne ((σ.semistable_iff_forall_mono htφ hφ E hE).1 hP i inferInstance)
      fun hF => ?_
    -- `F` and the cokernel `G` of `i` are semistable of phase `φ`, against stability of `E`
    have hS : (ShortComplex.mk i (cokernel.π i) (by simp)).ShortExact :=
      ShortComplex.ShortExact.mk' (ShortComplex.exact_cokernel i) inferInstance inferInstance
    obtain ⟨δ, hT⟩ := Slicing.HeartCat.exists_distTriang_of_shortExact hS
    have hFP : σ.slicing.P φ F.obj := σ.semistable_of_imPhase_eq_zero hF0
      (σ.gtProp_heart hφ F) (σ.leProp_of_mono_of_semistable htφ.le hφ i hP) hF
    have hG : σ.imPhase φ (cokernel i).obj = 0 := by
      have := σ.imPhase_triangle φ _ hT
      simp only [Triangle.mk_obj₁, Triangle.mk_obj₂, Triangle.mk_obj₃] at this
      linarith
    have hG0 : ¬IsZero (cokernel i).obj := fun hz =>
      hiso (hS.isIso_f_iff.2 (Slicing.HeartCat.isZero_of_obj_isZero C hz))
    have hshift : σ.slicing.geProp C φ (F.obj⟦(1 : ℤ)⟧) := by
      have h1 := σ.slicing.gtProp_shift C t F.obj 1 F.property.1
      push_cast at h1
      exact σ.slicing.geProp_anti C hφ _ (σ.slicing.geProp_of_gtProp C _ h1)
    have hGge : σ.slicing.geProp C φ (cokernel i).obj :=
      σ.slicing.geProp_ext₂ (rot_of_distTriang _ hT) (σ.slicing.geProp_of_semistable C hP)
        hshift
    have hGP : σ.slicing.P φ (cokernel i).obj := σ.semistable_of_imPhase_eq_zero' hG0 hGge
      (ltProp_of_leProp_of_lt σ.slicing (by linarith : t + 1 < φ + 1) (cokernel i).property.2)
      hG
    rcases hst i.hom (cokernel.π i).hom δ hT hFP hGP with h | h
    · exact hF0 h
    · exact hG0 h
  · rintro ⟨hE0, h⟩
    have hP : σ.slicing.P φ E.obj := (σ.semistable_iff_forall_mono htφ hφ E hE).2 fun F i hi => by
      by_cases hF0 : IsZero F.obj
      · exact (σ.imPhase_isZero φ hF0).le
      by_cases hiso : IsIso i
      · rw [σ.imPhase_iso φ (show F.obj ≅ E.obj from
          (σ.slicing.heartProp C t).ι.mapIso (asIso i))]
        exact hE.le
      exact (h i hi hF0 hiso).le
    refine ⟨hP, hE0, fun N Q i p δ hT hN hQ => ?_⟩
    by_contra hNQ
    push Not at hNQ
    let N' : σ.slicing.HeartCat C t := ⟨N, σ.slicing.heartProp_of_semistable C hN htφ hφ⟩
    let Q' : σ.slicing.HeartCat C t := ⟨Q, σ.slicing.heartProp_of_semistable C hQ htφ hφ⟩
    have hS := Slicing.HeartCat.shortExact_of_distTriang (X₁ := N') (X₂ := E) (X₃ := Q')
      (f := ObjectProperty.homMk i) (g := ObjectProperty.homMk p) hT
    have := hS.mono_f
    have hiso : ¬IsIso (ObjectProperty.homMk i : N' ⟶ E) := fun hi =>
      hNQ.2 (σ.obj_isZero (hS.isIso_f_iff.1 hi))
    have := h (ObjectProperty.homMk i : N' ⟶ E) inferInstance hNQ.1 hiso
    rw [σ.imPhase_eq_zero_of_semistable hN] at this
    exact lt_irrefl _ this

/-! ### Transport to a category of modules -/

section King

variable {M : Type w₂} [Category.{w₁} M] [HasZeroMorphisms M] {ι : Type*} [Fintype ι]

omit [IsTriangulated C] in
private lemma im_div_charge {r : ℝ} {E : C}
    (hEZ : σ.charge E = r * Complex.exp (((Real.pi * φ : ℝ) : ℂ) * Complex.I)) (X : C) :
    (σ.charge X / σ.charge E).im = σ.imPhase φ X / r := by
  rw [hEZ, imPhase, Complex.exp_neg, mul_comm (r : ℂ), ← div_div, Complex.div_ofReal_im,
    inv_mul_eq_div]

omit [IsTriangulated C] in
private lemma imPhase_eq_zero_of_charge {r : ℝ} {E : C}
    (hEZ : σ.charge E = r * Complex.exp (((Real.pi * φ : ℝ) : ℂ) * Complex.I)) :
    σ.imPhase φ E = 0 := by
  rw [imPhase, hEZ, mul_left_comm, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero,
    mul_one, Complex.ofReal_im]

omit [IsTriangulated C] [HasZeroMorphisms M] in
/-- The form `λ(X) = Im(Z(dim X) / Z(E))` on the objects of `M`. -/
private lemma king_form_eq (Ξ : σ.slicing.HeartCat C t ≌ M) (dim : M → ι → ℕ) (zS : ι → ℂ)
    (hZ : ∀ X : M, σ.charge (Ξ.inverse.obj X).obj = ∑ i, (dim X i : ℂ) * zS i) {r : ℝ}
    {E : C} (hEZ : σ.charge E = r * Complex.exp (((Real.pi * φ : ℝ) : ℂ) * Complex.I))
    (X : M) :
    ((∑ i, (dim X i : ℂ) * zS i) / σ.charge E).im =
      σ.imPhase φ (Ξ.inverse.obj X).obj / r := by
  rw [← hZ, σ.im_div_charge hEZ]

omit [HasZeroMorphisms M] in
/-- **Semistable objects as King-semistable modules.** Let `Ξ` be an equivalence of the heart
`P((t, t+1])` with a category `M`, and `dim` a dimension vector on `M` with
`Z(Ξ⁻¹ X) = Σ_i dim(X)_i Z(S_i)`. For `φ ∈ (t, t+1]`, an object `E` with `Z(E) = r e^{iπφ}`,
`r > 0`, is semistable of phase `φ` exactly when it lies in the heart and `Ξ(E)` is
King-semistable for `λ(d') = Im(Z(d') / Z(E))`. -/
theorem semistable_iff_isKingSemistable (htφ : t < φ) (hφ : φ ≤ t + 1)
    (Ξ : σ.slicing.HeartCat C t ≌ M) (dim : M → ι → ℕ) (zS : ι → ℂ)
    (hZ : ∀ X : M, σ.charge (Ξ.inverse.obj X).obj = ∑ i, (dim X i : ℂ) * zS i) {r : ℝ}
    (hr : 0 < r) {E : C}
    (hEZ : σ.charge E = r * Complex.exp (((Real.pi * φ : ℝ) : ℂ) * Complex.I)) :
    σ.slicing.P φ E ↔ ∃ hE : σ.slicing.heartProp C t E,
      IsKingSemistable (fun X => ((∑ i, (dim X i : ℂ) * zS i) / σ.charge E).im)
        (Ξ.functor.obj ⟨E, hE⟩) := by
  have hE0 := σ.imPhase_eq_zero_of_charge hEZ
  constructor
  · intro hP
    let E' : σ.slicing.HeartCat C t := ⟨E, σ.slicing.heartProp_of_semistable C hP htφ hφ⟩
    refine ⟨E'.property, fun F' j _ => ?_⟩
    beta_reduce
    rw [σ.king_form_eq Ξ dim zS hZ hEZ, div_nonpos_iff]
    right
    refine ⟨(σ.semistable_iff_forall_mono htφ hφ E' hE0).1 hP
      (Ξ.inverse.map j ≫ Ξ.unitIso.inv.app E') inferInstance, hr.le⟩
  · rintro ⟨hE, hK⟩
    refine (σ.semistable_iff_forall_mono htφ hφ ⟨E, hE⟩ hE0).2 fun F i _ => ?_
    have h := hK (Ξ.functor.map i) inferInstance
    simp only at h
    rw [σ.king_form_eq Ξ dim zS hZ hEZ, div_nonpos_iff] at h
    rw [σ.imPhase_iso φ (show F.obj ≅ _ from
      (σ.slicing.heartProp C t).ι.mapIso (Ξ.unitIso.app F))]
    rcases h with ⟨-, h⟩ | ⟨h, -⟩
    · exact absurd h (not_le.2 hr)
    · exact h

/-- **Stable objects as King-stable modules**, in the setting of
`semistable_iff_isKingSemistable`: `E` is stable of phase `φ` exactly when it lies in the heart
and `Ξ(E)` is King-stable for `λ(d') = Im(Z(d') / Z(E))`. -/
theorem isStable_iff_isKingStable (htφ : t < φ) (hφ : φ ≤ t + 1)
    (Ξ : σ.slicing.HeartCat C t ≌ M) (dim : M → ι → ℕ) (zS : ι → ℂ)
    (hZ : ∀ X : M, σ.charge (Ξ.inverse.obj X).obj = ∑ i, (dim X i : ℂ) * zS i) {r : ℝ}
    (hr : 0 < r) {E : C}
    (hEZ : σ.charge E = r * Complex.exp (((Real.pi * φ : ℝ) : ℂ) * Complex.I)) :
    σ.slicing.IsStable φ E ↔ ∃ hE : σ.slicing.heartProp C t E,
      IsKingStable (fun X => ((∑ i, (dim X i : ℂ) * zS i) / σ.charge E).im)
        (Ξ.functor.obj ⟨E, hE⟩) := by
  have hE0 := σ.imPhase_eq_zero_of_charge hEZ
  -- zero objects correspond under `Ξ`
  have hzero : ∀ X : σ.slicing.HeartCat C t, IsZero (Ξ.functor.obj X) → IsZero X.obj :=
    fun X hX => σ.obj_isZero ((Ξ.inverse.map_isZero hX).of_iso (Ξ.unitIso.app X))
  constructor
  · intro hst
    let E' : σ.slicing.HeartCat C t := ⟨E, σ.slicing.heartProp_of_semistable C hst.1 htφ hφ⟩
    obtain ⟨hE0', h⟩ := (σ.isStable_iff_forall_mono htφ hφ E' hE0).1 hst
    refine ⟨E'.property, fun hz => hE0' (hzero E' hz), fun F' j _ hF' hj => ?_⟩
    beta_reduce
    rw [σ.king_form_eq Ξ dim zS hZ hEZ]
    refine div_neg_of_neg_of_pos (h (Ξ.inverse.map j ≫ Ξ.unitIso.inv.app E') inferInstance
      (fun hz => hF' ?_) fun hi => hj ?_) hr
    · exact (Ξ.functor.map_isZero (Slicing.HeartCat.isZero_of_obj_isZero C hz)).of_iso
        (Ξ.counitIso.app F').symm
    · have : IsIso (Ξ.inverse.map j) := by
        have := hi
        exact IsIso.of_isIso_comp_right _ (Ξ.unitIso.inv.app E')
      exact isIso_of_reflects_iso j Ξ.inverse
  · rintro ⟨hE, hz, hK⟩
    refine (σ.isStable_iff_forall_mono htφ hφ ⟨E, hE⟩ hE0).2
      ⟨fun h0 => hz (Ξ.functor.map_isZero (Slicing.HeartCat.isZero_of_obj_isZero C h0)),
        fun F i _ hF hi => ?_⟩
    have h := hK (Ξ.functor.map i) inferInstance
      (fun h0 => hF (hzero F h0)) (fun h0 => hi (isIso_of_reflects_iso i Ξ.functor))
    simp only at h
    rw [σ.king_form_eq Ξ dim zS hZ hEZ, div_neg_iff] at h
    rw [σ.imPhase_iso φ (show F.obj ≅ _ from
      (σ.slicing.heartProp C t).ι.mapIso (Ξ.unitIso.app F))]
    rcases h with ⟨-, h⟩ | ⟨h, -⟩
    · exact absurd h (not_lt.2 hr.le)
    · exact h

end King

end PreStabilityCondition.WithClassMap

end CategoryTheory.Triangulated
