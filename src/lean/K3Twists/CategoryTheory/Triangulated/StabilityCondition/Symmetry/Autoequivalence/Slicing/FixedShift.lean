/-
Copyright (c) 2026 Chris Dare. All rights reserved.
Released under the MIT license.
-/
import DerivedAlgGeo.CategoryTheory.Triangulated.StabilityCondition.Metric.Isometry.Phase
import DerivedAlgGeo.CategoryTheory.Triangulated.StabilityCondition.Symmetry.Autoequivalence.Slicing.Quotient

/-!
# An autoequivalence which fixes one object and shifts another moves every slicing

Let `F` be an exact autoequivalence and `s` a slicing. Suppose that `F` fixes, up to isomorphism,
a nonzero object `P` which is semistable at `s`, and sends a nonzero object `S` to a nonzero
shift `S⟦m⟧`. Then `F · s` is not a translate of `s` in the phases: there is no real `c` with
`(F · s).P ψ = s.P (ψ - c)` for all `ψ` (`Slicing.act_ne_phaseTranslate`). In particular `F · s`
is not an even shift of `s`, while `P` is still semistable of the same phase at `F · s`
(`Slicing.act_P_of_iso`).

The application is to a K3 surface `X` with a smooth rational curve `C`: the square `T²` of the
spherical twist at `S = 𝒪_C(k)` acts trivially on cohomology, so it keeps the central charge of
every stability condition; it fixes the skyscraper sheaf `P = 𝒪_x` of a point `x ∉ C`, since
`RHom(S, 𝒪_x) = 0`; and `T² S = S⟦-2⟧` (Seidel–Thomas, arXiv:math/0001043). So `𝒪_x` stays
stable of the same phase at `T² · τ`, which is not an even shift of `τ`: one skyscraper sheaf
does not determine a geometric stability condition in its fibre of the central charge map.

The proof compares phases. If `(F · s).P ψ = s.P (ψ - c)`, then `P` is semistable of phase `φ`
and of phase `φ - c` at `s`, so `c = 0` and `F · s = s`. Then the highest phase `φ⁺` is invariant
under `F⁻¹`, while `φ⁺(S⟦m⟧) = φ⁺(S) + m` (`Slicing.phiPlus_shiftFunctor`).

## Main results

* `Slicing.phiPlus_shiftFunctor`: `φ⁺(E⟦a⟧) = φ⁺(E) + a`.
* `Slicing.act_P_of_iso`: an object fixed by `F` keeps its phase at `F · s`.
* `Slicing.act_ne_phaseTranslate`: `F · s` is not a phase translate of `s`.

## Tags

slicing, autoequivalence, spherical twist, even shift
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open CategoryTheory.Triangulated.WeakStabilityCondition.StabilityCondition.GroupAction

universe w u

namespace CategoryTheory.Triangulated

variable {C : Type u} [Category.{w} C] [HasZeroObject C] [HasShift C ℤ]
  [Preadditive C] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]

omit [HasZeroObject C] [Pretriangulated C] in
/-- A shift of a nonzero object is nonzero. -/
lemma not_isZero_shift {E : C} (hE : ¬IsZero E) (a : ℤ) : ¬IsZero (E⟦a⟧) := fun h =>
  hE (IsZero.of_iso ((shiftFunctor C (-a)).map_isZero h)
    ((shiftFunctorCompIsoId C a (-a) (add_neg_cancel a)).app E).symm)

/-- **The highest phase of a shift.** `φ⁺(E⟦a⟧) = φ⁺(E) + a`. -/
theorem Slicing.phiPlus_shiftFunctor (s : Slicing C) {E : C} (hE : ¬IsZero E) (a : ℤ)
    (hEa : ¬IsZero (E⟦a⟧)) : s.phiPlus C (E⟦a⟧) hEa = s.phiPlus C E hE + a := by
  obtain ⟨F, hn, hne⟩ := s.exists_hn_nonzero_first C hE
  rw [s.phiPlus_eq C E hE F hn hne,
    s.phiPlus_eq C _ hEa (F.shift C s a) hn (not_isZero_shift hne a)]
  rfl

/-- **A fixed object keeps its phase.** If `F P ≅ P` and `P` is semistable of phase `φ` at `s`,
then it is semistable of phase `φ` at `F · s`. -/
theorem Slicing.act_P_of_iso (s : Slicing C) (F : TriEquiv C) {P : C}
    (e : F.e.functor.obj P ≅ P) {φ : ℝ} (hP : s.P φ P) : (F.act s).P φ P := by
  rw [TriEquiv.act_P]
  exact ObjectProperty.prop_of_iso _
    ((F.e.unitIso.app P).trans (F.e.inverse.mapIso e)) hP

/-- **No phase translate.** Let `F` fix a nonzero `s`-semistable object `P` up to isomorphism and
send a nonzero object `S` to `S⟦m⟧` with `m ≠ 0`. Then for no real `c` is `F · s` the slicing
`ψ ↦ s.P (ψ - c)`; in particular `F · s` is not an even shift of `s`. -/
theorem Slicing.act_ne_phaseTranslate (s : Slicing C) (F : TriEquiv C) {P S : C} {φ : ℝ}
    (hP : s.P φ P) (hP0 : ¬IsZero P) (eP : F.e.functor.obj P ≅ P) (hS0 : ¬IsZero S) {m : ℤ}
    (hm : m ≠ 0) (eS : F.e.functor.obj S ≅ S⟦m⟧) (c : ℝ) :
    ¬∀ ψ X, (F.act s).P ψ X ↔ s.P (ψ - c) X := by
  intro h
  -- `P` has phases `φ` and `φ - c` at `s`, so `c = 0`.
  have h1 : s.P (φ - c) P := (h φ P).mp (s.act_P_of_iso F eP hP)
  have hc : c = 0 := by
    have e1 := s.phiPlus_eq_of_semistable C P hP0 φ hP
    have e2 := s.phiPlus_eq_of_semistable C P hP0 (φ - c) h1
    linarith
  subst hc
  have hfix : F.act s = s := Slicing.ext C (by
    funext ψ X
    exact propext (by simpa using h ψ X))
  -- `φ⁺` is invariant under `F⁻¹`; apply it to `F S ≅ S⟦m⟧`.
  have hFS0 : ¬IsZero (F.e.functor.obj S) := fun hz =>
    not_isZero_shift hS0 m (IsZero.of_iso hz eS.symm)
  have hinv0 : ¬IsZero (F.e.inverse.obj (F.e.functor.obj S)) := fun hz =>
    hS0 (IsZero.of_iso hz (F.e.unitIso.app S))
  have key := mapEquiv_phiPlus F.e s (F.e.functor.obj S) hFS0 hinv0
  change (F.act s).phiPlus C _ hFS0 = _ at key
  have e2 : F.e.inverse.obj (F.e.functor.obj S) ≅ S := (F.e.unitIso.app S).symm
  rw [hfix, s.phiPlus_iso C eS hFS0 (not_isZero_shift hS0 m),
    s.phiPlus_iso C e2 hinv0 hS0,
    s.phiPlus_shiftFunctor hS0 m] at key
  have : (m : ℝ) = 0 := by linarith
  exact hm (by exact_mod_cast this)

end CategoryTheory.Triangulated
