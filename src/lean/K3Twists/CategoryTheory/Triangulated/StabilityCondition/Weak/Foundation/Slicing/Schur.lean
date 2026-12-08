/-
Copyright (c) 2026 Chris Dare. All rights reserved.
Released under the MIT license.
-/
import K3Twists.CategoryTheory.Triangulated.StabilityCondition.Weak.Foundation.Slicing.HeartRadical
import K3Twists.CategoryTheory.Triangulated.StabilityCondition.Weak.Foundation.Slicing.ShortStep
import Mathlib.CategoryTheory.Preadditive.Schur

/-!
# Schur's lemma for stable objects of a slicing

`Slicing.IsStable φ Y` is defined through distinguished triangles: `Y` is nonzero, semistable of
phase `φ`, and every distinguished triangle `N → Y → Q → N⟦1⟧` with `N` and `Q` semistable of
phase `φ` has `N = 0` or `Q = 0`. This file proves the two facts about it that Ext computations
between stable objects need.

* `Slicing.IsStable.shift`: a shift of a stable object is stable, of the shifted phase.
* `Slicing.IsStable.isIso_of_ne_zero`: a nonzero map between stable objects of one phase is an
  isomorphism, under the same closure hypothesis as Schur's lemma.
* `Slicing.IsStable.hom_eq_zero_of_isEmpty_iso`, **Schur's lemma**: two stable objects of one phase
  that are not isomorphic have no nonzero morphism between them, provided the objects of phase `φ`
  are closed under subobjects in the heart `P((φ - 1, φ])`. The proof works in that heart, which is
  abelian (`Slicing.instAbelianHeartCat`) with the distinguished triangles on heart objects as
  short exact sequences: the kernel and the cokernel of a nonzero map `f : X → Y` lie in `P(φ)`,
  so stability of `X` makes `f` a monomorphism and stability of `Y` an epimorphism.
* `PreStabilityCondition.WithClassMap.hom_eq_zero_of_isStable`: for a prestability condition the
  closure under subobjects holds (`PreStabilityCondition.WithClassMap.heartTop_hereditary`), so
  Schur's lemma holds with no further hypothesis.
* `PreStabilityCondition.WithClassMap.finrank_end_of_isStable`: over an algebraically closed field,
  the finite-dimensional endomorphism space of a stable object has dimension one.

## Implementation notes

For a bare slicing the objects of phase `φ` need not be closed under subobjects in the heart (the
`A₂` example in `Slicing/Heart.lean`), and the kernel of a map between two stable objects of phase
`φ` may then leave `P(φ)`. So Schur's lemma for a slicing takes that closure as a hypothesis, and
the charge of a prestability condition supplies it.

## Tags

slicing, stable object, Schur's lemma, heart
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated

universe u v

namespace CategoryTheory.Triangulated

variable {C : Type u} [Category.{v} C] [HasZeroObject C] [HasShift C ℤ]
  [Preadditive C] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]

namespace Slicing

variable {s : Slicing C} {φ : ℝ} {X Y : C}

/-- The stability condition applies to every distinguished triangle whose middle object is
isomorphic to `Y`. -/
theorem IsStable.isZero_or_isZero (hY : s.IsStable φ Y) (T : Triangle C) (hT : T ∈ distTriang C)
    (e : T.obj₂ ≅ Y) (h₁ : s.P φ T.obj₁) (h₃ : s.P φ T.obj₃) : IsZero T.obj₁ ∨ IsZero T.obj₃ := by
  have hT' : Triangle.mk (T.mor₁ ≫ e.hom) (e.inv ≫ T.mor₂) T.mor₃ ∈ distTriang C :=
    isomorphic_distinguished _ hT _
      (Triangle.isoMk _ _ (Iso.refl _) e.symm (Iso.refl _) (by simp) (by simp) (by simp))
  exact hY.2.2 _ _ _ hT' h₁ h₃

omit [HasZeroObject C] [Pretriangulated C] in
/-- An object whose shift is zero is zero. -/
private theorem isZero_of_isZero_shift {Z : C} (n : ℤ) (h : IsZero (Z⟦n⟧)) : IsZero Z :=
  ((shiftFunctor C (-n)).map_isZero h).of_iso
    ((shiftFunctorCompIsoId C n (-n) (add_neg_cancel n)).app Z).symm

/-- **A shift of a stable object is stable**, of the shifted phase. -/
theorem IsStable.shift (hY : s.IsStable φ Y) (n : ℤ) : s.IsStable (φ + n) (Y⟦n⟧) := by
  refine ⟨(s.shift_int C φ Y n).1 hY.1, fun h ↦ hY.2.1 (isZero_of_isZero_shift n h), ?_⟩
  intro N Q i p δ hT hN hQ
  have hT' := Triangle.shift_distinguished _ hT (-n)
  have hback : ∀ {Z : C}, s.P (φ + n) Z → s.P φ (Z⟦-n⟧) := fun {Z} hZ ↦ by
    have := (s.shift_int C (φ + n) Z (-n)).1 hZ
    rwa [show φ + (n : ℝ) + ((-n : ℤ) : ℝ) = φ by push_cast; ring] at this
  rcases hY.isZero_or_isZero _ hT' ((shiftFunctorCompIsoId C n (-n) (add_neg_cancel n)).app Y)
    (hback hN) (hback hQ) with h | h
  · exact Or.inl (isZero_of_isZero_shift (-n) h)
  · exact Or.inr (isZero_of_isZero_shift (-n) h)

variable [IsTriangulated C]

/-- **A nonzero map between stable objects of one phase is an isomorphism**, provided the
objects of phase `φ` are closed under subobjects in the heart `P((φ - 1, φ])`. -/
theorem IsStable.isIso_of_ne_zero
    (hsub : (s.heartTop C (φ - 1)).IsClosedUnderSubobjects)
    (hX : s.IsStable φ X) (hY : s.IsStable φ Y) {f : X ⟶ Y} (hf : f ≠ 0) : IsIso f := by
  have hφ : φ - 1 + 1 = φ := sub_add_cancel φ 1
  have hP : ∀ {Z : C}, s.P φ Z → s.heartProp C (φ - 1) Z := fun hZ ↦
    s.heartProp_of_semistable C hZ (by linarith) hφ.ge
  let X' : s.HeartCat C (φ - 1) := ⟨X, hP hX.1⟩
  let Y' : s.HeartCat C (φ - 1) := ⟨Y, hP hY.1⟩
  have hX' : s.heartTop C (φ - 1) X' := by
    change s.P (φ - 1 + 1) X
    rw [hφ]
    exact hX.1
  have hY' : s.heartTop C (φ - 1) Y' := by
    change s.P (φ - 1 + 1) Y
    rw [hφ]
    exact hY.1
  have htop : ∀ {Z : s.HeartCat C (φ - 1)}, s.heartTop C (φ - 1) Z → s.P φ Z.obj := fun hZ ↦ by
    have : s.P (φ - 1 + 1) _ := hZ
    rwa [hφ] at this
  let g : X' ⟶ Y' := ObjectProperty.homMk f
  have hg : g ≠ 0 := fun h ↦ hf (congrArg (fun u ↦ u.hom) h)
  -- `g` is a monomorphism: its kernel is a subobject of `X` of phase `φ`.
  have hmono : Mono g := by
    let S := ShortComplex.mk (kernel.ι g) (cokernel.π (kernel.ι g)) (cokernel.condition _)
    have hS : S.ShortExact :=
      { exact := ShortComplex.exact_of_g_is_cokernel _ (cokernelIsCokernel _) }
    obtain ⟨δ, hδ⟩ := HeartCat.exists_distTriang_of_shortExact (C := C) hS
    have hK : s.heartTop C (φ - 1) (kernel g) := hsub.prop_of_mono (kernel.ι g) hX'
    have hQ : s.heartTop C (φ - 1) (cokernel (kernel.ι g)) :=
      ObjectProperty.prop_of_epi _ (cokernel.π (kernel.ι g)) hX'
    rcases hX.isZero_or_isZero _ hδ (Iso.refl _) (htop hK) (htop hQ) with h | h
    · exact Preadditive.mono_of_kernel_zero
        ((HeartCat.isZero_of_obj_isZero C h).eq_of_src _ _)
    · exfalso
      have hz : cokernel.π (kernel.ι g) = 0 :=
        (HeartCat.isZero_of_obj_isZero C h).eq_of_tgt _ _
      have : Epi (kernel.ι g) := Preadditive.epi_of_cokernel_zero hz
      exact hg ((cancel_epi (kernel.ι g)).1 (by simp))
  -- `g` is an epimorphism: its cokernel is a quotient of `Y` of phase `φ`.
  have hepi : Epi g := by
    let S := ShortComplex.mk (kernel.ι (cokernel.π g)) (cokernel.π g) (kernel.condition _)
    have hS : S.ShortExact :=
      { exact := ShortComplex.exact_of_f_is_kernel _ (kernelIsKernel _) }
    obtain ⟨δ, hδ⟩ := HeartCat.exists_distTriang_of_shortExact (C := C) hS
    have hK : s.heartTop C (φ - 1) (kernel (cokernel.π g)) :=
      hsub.prop_of_mono (kernel.ι (cokernel.π g)) hY'
    have hQ : s.heartTop C (φ - 1) (cokernel g) := ObjectProperty.prop_of_epi _ (cokernel.π g) hY'
    rcases hY.isZero_or_isZero _ hδ (Iso.refl _) (htop hK) (htop hQ) with h | h
    · exfalso
      have hz : kernel.ι (cokernel.π g) = 0 :=
        (HeartCat.isZero_of_obj_isZero C h).eq_of_src _ _
      have : Mono (cokernel.π g) := Preadditive.mono_of_kernel_zero hz
      exact hg ((cancel_mono (cokernel.π g)).1 (by simp))
    · exact Preadditive.epi_of_cokernel_zero ((HeartCat.isZero_of_obj_isZero C h).eq_of_tgt _ _)
  have : IsIso g := isIso_of_mono_of_epi g
  exact (inferInstance : IsIso ((s.heartProp C (φ - 1)).ι.map g))

/-- **Schur's lemma for stable objects of a slicing.** Let `X` and `Y` be stable of phase `φ`
and not isomorphic, and let the objects of phase `φ` be closed under subobjects in the heart
`P((φ - 1, φ])`. Then every morphism `X → Y` is zero. -/
theorem IsStable.hom_eq_zero_of_isEmpty_iso
    (hsub : (s.heartTop C (φ - 1)).IsClosedUnderSubobjects)
    (hX : s.IsStable φ X) (hY : s.IsStable φ Y) (hXY : IsEmpty (X ≅ Y)) (f : X ⟶ Y) : f = 0 := by
  by_contra hf
  have := hX.isIso_of_ne_zero hsub hY hf
  exact hXY.false (asIso f)

end Slicing

namespace PreStabilityCondition.WithClassMap

variable [IsTriangulated C] {Λ : Type*} [AddCommGroup Λ] {v : K₀ C →+ Λ}

/-- **A nonzero map between stable objects of one phase of a prestability condition is an
isomorphism.** -/
theorem isIso_of_isStable_of_ne_zero (σ : WithClassMap C v) {φ : ℝ} {X Y : C}
    (hX : σ.slicing.IsStable φ X) (hY : σ.slicing.IsStable φ Y) {f : X ⟶ Y} (hf : f ≠ 0) :
    IsIso f :=
  hX.isIso_of_ne_zero (σ.heartTop_hereditary (φ - 1)) hY hf

/-- **Schur's lemma for a prestability condition**: two stable objects of one phase that are not
isomorphic have no nonzero morphism between them. -/
theorem hom_eq_zero_of_isStable (σ : WithClassMap C v) {φ : ℝ} {X Y : C}
    (hX : σ.slicing.IsStable φ X) (hY : σ.slicing.IsStable φ Y) (hXY : IsEmpty (X ≅ Y))
    (f : X ⟶ Y) : f = 0 :=
  hX.hom_eq_zero_of_isEmpty_iso (σ.heartTop_hereditary (φ - 1)) hY hXY f

/-- Over an algebraically closed field, a stable object with finite-dimensional endomorphisms
has a one-dimensional endomorphism space. -/
theorem finrank_end_of_isStable (k : Type*) [Field k] [IsAlgClosed k] [Linear k C]
    (σ : WithClassMap C v) {φ : ℝ} {X : C} (hX : σ.slicing.IsStable φ X)
    [FiniteDimensional k (X ⟶ X)] : Module.finrank k (X ⟶ X) = 1 := by
  apply finrank_endomorphism_eq_one k
  intro f
  refine ⟨fun h hf => hX.2.1 ((IsZero.iff_id_eq_zero X).2 ?_),
    σ.isIso_of_isStable_of_ne_zero hX hX⟩
  haveI := h
  calc
    𝟙 X = f ≫ inv f := (IsIso.hom_inv_id f).symm
    _ = 0 := (congrArg (fun g => g ≫ inv f) hf).trans zero_comp

end PreStabilityCondition.WithClassMap

end CategoryTheory.Triangulated
