/-
Copyright (c) 2026 Chris Dare. All rights reserved.
Released under the MIT license.
-/
import K3Twists.CategoryTheory.Triangulated.StabilityCondition.Symmetry.Autoequivalence.Slicing.HarderNarasimhan
import K3Twists.CategoryTheory.Triangulated.StabilityCondition.Weak.Foundation.Slicing.Schur
import K3Twists.CategoryTheory.Triangulated.StabilityCondition.Foundation.PreStabilityCondition

/-!
# Stable objects under isomorphisms, shifts and autoequivalences

Stability of an object for a slicing is a property of its isomorphism class, it is carried by a
shift to the shifted phase and back, and an exact autoequivalence `Φ` carries the objects which
are stable for `s` to the objects which are stable for the transported slicing `Φ s`. A nonzero
object is semistable of at most one phase, and two prestability conditions with the same central
charge give a nonzero object, semistable for both, phases which differ by an even integer.

## Main results

* `Slicing.IsStable.of_iso`, `Slicing.IsStable.of_shift`: stability is invariant under
  isomorphism and can be read off a shift.
* `Slicing.IsStable.act`, `Slicing.IsStable.of_act`: stability along an exact autoequivalence.
* `Slicing.eq_of_P_of_P`: a nonzero object has at most one phase.
* `PreStabilityCondition.WithClassMap.exists_eq_add_two_mul_of_Z_eq`: with the same central
  charge, the phases of a nonzero semistable object differ by an even integer.

## Tags

slicing, stable object, autoequivalence, phase
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open CategoryTheory.Triangulated.WeakStabilityCondition.StabilityCondition.GroupAction

universe u v u'

namespace CategoryTheory.Triangulated

variable {C : Type u} [Category.{v} C] [HasZeroObject C] [HasShift C ℤ]
  [Preadditive C] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]

namespace Slicing

variable {s : Slicing C} {φ : ℝ} {X Y : C}

/-- **Stability is invariant under isomorphism.** -/
theorem IsStable.of_iso (hX : s.IsStable φ X) (e : X ≅ Y) : s.IsStable φ Y :=
  ⟨(s.P φ).prop_of_iso e hX.1, fun h => hX.2.1 (h.of_iso e),
    fun _ _ _ _ _ hT hN hQ => hX.isZero_or_isZero _ hT e.symm hN hQ⟩

/-- If `Y⟦n⟧` is stable of phase `φ`, then `Y` is stable of phase `φ - n`. -/
theorem IsStable.of_shift {n : ℤ} (h : s.IsStable φ (Y⟦n⟧)) : s.IsStable (φ - n) Y := by
  have h' := h.shift (-n)
  rw [show φ + ((-n : ℤ) : ℝ) = φ - n by push_cast; ring] at h'
  exact h'.of_iso ((shiftFunctorCompIsoId C n (-n) (add_neg_cancel n)).app Y)

/-- **A nonzero object has at most one phase**: the identity of an object which is semistable of
two different phases vanishes. -/
theorem eq_of_P_of_P {ψ : ℝ} (hφ : s.P φ X) (hψ : s.P ψ X) (hX : ¬IsZero X) : φ = ψ := by
  by_contra hne
  apply hX
  rw [IsZero.iff_id_eq_zero]
  rcases lt_or_gt_of_ne hne with h | h
  · exact s.hom_vanishing ψ φ X X h hψ hφ (𝟙 X)
  · exact s.hom_vanishing φ ψ X X h hφ hψ (𝟙 X)

/-- `Φ` reflects zero objects through its inverse. -/
private theorem isZero_of_isZero_inverse (Φ : TriEquiv C) {N : C}
    (h : IsZero (Φ.e.inverse.obj N)) : IsZero N :=
  (Φ.e.functor.map_isZero h).of_iso (Φ.e.counitIso.app N).symm

/-- **An exact autoequivalence carries stable objects to stable objects**: if `X` is stable of
phase `φ` for `s`, then `Φ X` is stable of phase `φ` for `Φ s`. -/
theorem IsStable.act (Φ : TriEquiv C) (h : s.IsStable φ X) :
    (Φ.act s).IsStable φ (Φ.e.functor.obj X) := by
  refine ⟨TriEquiv.act_P_functor_obj Φ s h.1,
    fun hz => h.2.1 ((Φ.isZero_functor_obj_iff X).mp hz), ?_⟩
  intro N Q i p δ hT hN hQ
  have hT' := Φ.e.inverse.map_distinguished _ hT
  rcases h.isZero_or_isZero _ hT' (Φ.e.unitIso.app X).symm hN hQ with h | h
  · exact Or.inl (isZero_of_isZero_inverse Φ h)
  · exact Or.inr (isZero_of_isZero_inverse Φ h)

/-- **Stability for a transported slicing**: if `Y` is stable of phase `φ` for `Φ s`, then
`Φ⁻¹ Y` is stable of phase `φ` for `s`. -/
theorem IsStable.of_act (Φ : TriEquiv C) (h : (Φ.act s).IsStable φ Y) :
    s.IsStable φ (Φ.e.inverse.obj Y) := by
  refine ⟨h.1, fun hz => h.2.1 (isZero_of_isZero_inverse Φ hz), ?_⟩
  intro N Q i p δ hT hN hQ
  have hT' := Φ.e.functor.map_distinguished _ hT
  rcases h.isZero_or_isZero _ hT' (Φ.e.counitIso.app Y) (TriEquiv.act_P_functor_obj Φ s hN)
    (TriEquiv.act_P_functor_obj Φ s hQ) with h | h
  · exact Or.inl ((Φ.isZero_functor_obj_iff N).mp h)
  · exact Or.inr ((Φ.isZero_functor_obj_iff Q).mp h)

end Slicing

namespace PreStabilityCondition.WithClassMap

variable {Λ : Type u'} [AddCommGroup Λ] {v : K₀ C →+ Λ}

/-- **Phases modulo two.** If `σ` and `τ` have the same central charge and a nonzero object `X`
is semistable of phase `φ` for `σ` and of phase `ψ` for `τ`, then `ψ - φ` is an even integer: the
charge `Z(X)` lies on both rays `ℝ_{>0} e^{iπφ}` and `ℝ_{>0} e^{iπψ}`. -/
theorem exists_eq_add_two_mul_of_Z_eq {σ τ : WithClassMap C v} (hZ : σ.Z = τ.Z) {φ ψ : ℝ}
    {X : C} (hσ : σ.slicing.P φ X) (hτ : τ.slicing.P ψ X) (hX : ¬IsZero X) :
    ∃ n : ℤ, ψ = φ + 2 * n := by
  obtain ⟨m, hm, hmX⟩ := σ.compat φ X hσ hX
  obtain ⟨m', hm', hmY⟩ := τ.compat ψ X hτ hX
  have hc : σ.charge X = τ.charge X := charge_congr hZ X
  rw [hmX, hmY] at hc
  have hnorm := congrArg norm hc
  simp only [norm_mul, Complex.norm_exp_ofReal_mul_I, Complex.norm_real, Real.norm_eq_abs,
    mul_one, abs_of_pos hm, abs_of_pos hm'] at hnorm
  subst hnorm
  have hexp := mul_left_cancel₀ (by exact_mod_cast hm.ne') hc
  obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.mp hexp
  refine ⟨-n, ?_⟩
  have := congrArg Complex.im hn
  simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
    Complex.I_im, Complex.add_im, Complex.intCast_re, Complex.intCast_im, Complex.mul_re,
    Complex.re_ofNat, Complex.im_ofNat] at this
  have hπ := Real.pi_pos
  have h2 : Real.pi * ψ = Real.pi * (φ + 2 * ((-n : ℤ) : ℝ)) := by push_cast; linarith
  exact mul_left_cancel₀ hπ.ne' h2

end PreStabilityCondition.WithClassMap

end CategoryTheory.Triangulated
