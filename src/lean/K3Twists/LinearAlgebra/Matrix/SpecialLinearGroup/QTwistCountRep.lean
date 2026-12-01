/-
Copyright (c) 2026 Chris Dare. All rights reserved.
Released under the MIT license.
-/
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
import K3Twists.Analysis.Convex.ProjectiveCocycle

/-!
# The `q`-deformed count representation of two twists

For a commutative ring `R`, a unit `s` (standing for `q^{1/2}`) and `n ∈ R`, the homomorphism

  `ψ_s : FreeGroup (Fin 2) →* SL(2, R)`, `T₁ ↦ [[s⁻¹, n], [0, s]]`, `T₂ ↦ [[s, 0], [-n, s⁻¹]]`

(`Matrix.qTwistCountRep`) deforms the count representation of two twists along spherical objects
with `n = dim Ext*(S₁, S₂)`: at `s = 1` it is the integral form of `Matrix.twistCountRep`
(`Matrix.qTwistCountRep_one`). It records the layers of the images of the two spherical objects
on the wall where they have one phase, the variable `q` marking the shift.

**Trace symmetry** (`Matrix.trace_qTwistCountRep_inv`). Over a domain, if
`(s - s⁻¹)² + n² ≠ 0`, then `tr ψ_{s⁻¹}(g) = tr ψ_s(g)` for every `g`. The proof:

* `ψ_{s⁻¹}(g) = D ψ_s(ι g) D` with `D = diag(1, -1)` and `ι` the automorphism inverting both
  generators (`Matrix.qTwistCountRep_inv_eq`);
* the symmetric matrix `C = [[-κ, n], [n, κ]]`, `κ = s - s⁻¹`, has `C ψ_s(Tᵢ)` symmetric, so
  `C ψ_s(g) = ψ_s(ι g⁻¹)ᵀ C` for every `g` (`Matrix.qTwistCountMatrix_mul_eq`), and
  `det C = -(κ² + n²)`;
* a matrix of determinant one has the trace of its inverse.

So for real `s = e^{t/2}` the trace, and with it the spectral rate, is an even function of `t`
(`Matrix.trace_qTwistCountRep_exp_neg`).
-/

open Matrix

namespace Matrix

variable {R : Type*} [CommRing R]

/-- The image of `T₁`: `[[s⁻¹, n], [0, s]]`. -/
def qTwistGenA (s : Rˣ) (n : R) : SpecialLinearGroup (Fin 2) R :=
  ⟨!![(s⁻¹ : Rˣ), n; 0, s], by simp [det_fin_two]⟩

/-- The image of `T₂`: `[[s, 0], [-n, s⁻¹]]`. -/
def qTwistGenB (s : Rˣ) (n : R) : SpecialLinearGroup (Fin 2) R :=
  ⟨!![(s : R), 0; -n, (s⁻¹ : Rˣ)], by simp [det_fin_two]⟩

@[simp] lemma coe_qTwistGenA (s : Rˣ) (n : R) :
    (qTwistGenA s n : Matrix (Fin 2) (Fin 2) R) = !![((s⁻¹ : Rˣ) : R), n; 0, (s : R)] := rfl

@[simp] lemma coe_qTwistGenB (s : Rˣ) (n : R) :
    (qTwistGenB s n : Matrix (Fin 2) (Fin 2) R) = !![(s : R), 0; -n, ((s⁻¹ : Rˣ) : R)] := rfl

/-- The **`q`-deformed count representation** `ψ_s` of the free group on `T₁ = of 0`,
`T₂ = of 1`. -/
def qTwistCountRep (s : Rˣ) (n : R) : FreeGroup (Fin 2) →* SpecialLinearGroup (Fin 2) R :=
  FreeGroup.lift ![qTwistGenA s n, qTwistGenB s n]

@[simp] lemma qTwistCountRep_of_zero (s : Rˣ) (n : R) :
    qTwistCountRep s n (FreeGroup.of 0) = qTwistGenA s n := by simp [qTwistCountRep]

@[simp] lemma qTwistCountRep_of_one (s : Rˣ) (n : R) :
    qTwistCountRep s n (FreeGroup.of 1) = qTwistGenB s n := by simp [qTwistCountRep]

/-- **At `s = 1` it is the count representation**: `ψ_1` over `ℤ`, cast to `ℝ`, is
`Matrix.twistCountRep n`. -/
theorem qTwistCountRep_one (n : ℤ) :
    (SpecialLinearGroup.toGL.comp (SpecialLinearGroup.map (Int.castRingHom ℝ))).comp
      (qTwistCountRep 1 n) = twistCountRep (n : ℝ) := by
  refine FreeGroup.ext_hom _ _ fun a ↦ ?_
  refine Units.ext ?_
  fin_cases a
  · simp only [MonoidHom.comp_apply, Fin.zero_eta, qTwistCountRep_of_zero]
    rw [coe_twistCountRep_of_zero]
    change (Int.castRingHom ℝ).mapMatrix (qTwistGenA 1 (n : ℤ) : Matrix (Fin 2) (Fin 2) ℤ) = _
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  · simp only [MonoidHom.comp_apply, Fin.mk_one, qTwistCountRep_of_one]
    rw [coe_twistCountRep_of_one]
    change (Int.castRingHom ℝ).mapMatrix (qTwistGenB 1 (n : ℤ) : Matrix (Fin 2) (Fin 2) ℤ) = _
    ext i j
    fin_cases i <;> fin_cases j <;> simp

/-! ### Inverting `s` -/

/-- `D = diag(1, -1)`. -/
def signDiag : Matrix (Fin 2) (Fin 2) R := !![1, 0; 0, -1]

lemma signDiag_mul_self : (signDiag : Matrix (Fin 2) (Fin 2) R) * signDiag = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [signDiag]

/-- Conjugation by `D = diag(1, -1)` on `SL(2, R)`. -/
def conjSignDiag : SpecialLinearGroup (Fin 2) R →* SpecialLinearGroup (Fin 2) R where
  toFun A := ⟨signDiag * A.1 * signDiag, by
    rw [det_mul, det_mul, SpecialLinearGroup.det_coe, mul_one, ← det_mul, signDiag_mul_self,
      det_one]⟩
  map_one' := Subtype.ext (by
    change signDiag * (1 : Matrix (Fin 2) (Fin 2) R) * signDiag = 1
    rw [Matrix.mul_one, signDiag_mul_self])
  map_mul' A B := Subtype.ext (by
    change signDiag * (A.1 * B.1) * signDiag =
      (signDiag * A.1 * signDiag) * (signDiag * B.1 * signDiag)
    rw [show signDiag * A.1 * signDiag * (signDiag * B.1 * signDiag) =
        signDiag * A.1 * (signDiag * signDiag) * B.1 * signDiag by simp only [Matrix.mul_assoc],
      signDiag_mul_self, Matrix.mul_one]
    simp only [Matrix.mul_assoc])

@[simp] lemma coe_conjSignDiag (A : SpecialLinearGroup (Fin 2) R) :
    (conjSignDiag A : Matrix (Fin 2) (Fin 2) R) = signDiag * A.1 * signDiag := rfl

/-- The automorphism `ι` of the free group inverting both generators. -/
def invertGens : FreeGroup (Fin 2) →* FreeGroup (Fin 2) := FreeGroup.lift fun i ↦ (FreeGroup.of i)⁻¹

/-- **`ψ_{s⁻¹} = D ψ_s(ι ·) D`.** -/
theorem qTwistCountRep_inv_eq (s : Rˣ) (n : R) :
    qTwistCountRep s⁻¹ n = conjSignDiag.comp ((qTwistCountRep s n).comp invertGens) := by
  refine FreeGroup.ext_hom _ _ fun a ↦ ?_
  refine Subtype.ext ?_
  fin_cases a <;>
  · simp only [invertGens, MonoidHom.comp_apply, FreeGroup.lift_apply_of, _root_.map_inv]
    simp only [Fin.zero_eta, Fin.mk_one, qTwistCountRep_of_zero, qTwistCountRep_of_one]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [signDiag, SpecialLinearGroup.coe_inv, adjugate_fin_two]

/-! ### Reversing words -/

/-- The homomorphism `g ↦ ψ_s(ι g⁻¹)ᵀ`, which reverses the order of the letters of `g`. -/
def qTwistCountRepRev (s : Rˣ) (n : R) : FreeGroup (Fin 2) →* SpecialLinearGroup (Fin 2) R where
  toFun g := SpecialLinearGroup.transpose (qTwistCountRep s n (invertGens g⁻¹))
  map_one' := Subtype.ext (by simp [SpecialLinearGroup.transpose])
  map_mul' g h := by
    have hgh : invertGens (g * h)⁻¹ = invertGens h⁻¹ * invertGens g⁻¹ := by
      rw [_root_.mul_inv_rev, _root_.map_mul]
    simp only [hgh, _root_.map_mul]
    refine SpecialLinearGroup.ext _ _ fun i j ↦ ?_
    simp only [SpecialLinearGroup.coe_mul, SpecialLinearGroup.coe_transpose, Matrix.transpose_mul]

/-- The symmetric matrix `C = [[-κ, n], [n, κ]]`, `κ = s - s⁻¹`. -/
def qTwistCountMatrix (s : Rˣ) (n : R) : Matrix (Fin 2) (Fin 2) R :=
  !![-((s : R) - (s⁻¹ : Rˣ)), n; n, (s : R) - (s⁻¹ : Rˣ)]

lemma det_qTwistCountMatrix (s : Rˣ) (n : R) :
    (qTwistCountMatrix s n).det = -(((s : R) - (s⁻¹ : Rˣ)) ^ 2 + n ^ 2) := by
  simp [qTwistCountMatrix, det_fin_two]
  ring

/-- An intertwining `C A = B C` of two elements of `SL(2, R)` passes to their inverses. -/
lemma intertwine_inv {C : Matrix (Fin 2) (Fin 2) R} {A B : SpecialLinearGroup (Fin 2) R}
    (h : C * (A : Matrix (Fin 2) (Fin 2) R) = (B : Matrix (Fin 2) (Fin 2) R) * C) :
    C * ((A⁻¹ : SpecialLinearGroup (Fin 2) R) : Matrix (Fin 2) (Fin 2) R) =
      ((B⁻¹ : SpecialLinearGroup (Fin 2) R) : Matrix (Fin 2) (Fin 2) R) * C := by
  calc C * ((A⁻¹ : SpecialLinearGroup (Fin 2) R) : Matrix (Fin 2) (Fin 2) R)
      = ((B⁻¹ : SpecialLinearGroup (Fin 2) R) : Matrix (Fin 2) (Fin 2) R) *
          (B : Matrix (Fin 2) (Fin 2) R) * C * ((A⁻¹ : SpecialLinearGroup (Fin 2) R) :
            Matrix (Fin 2) (Fin 2) R) := by
        rw [← SpecialLinearGroup.coe_mul, inv_mul_cancel, SpecialLinearGroup.coe_one,
          Matrix.one_mul]
    _ = ((B⁻¹ : SpecialLinearGroup (Fin 2) R) : Matrix (Fin 2) (Fin 2) R) *
          (C * (A : Matrix (Fin 2) (Fin 2) R)) * ((A⁻¹ : SpecialLinearGroup (Fin 2) R) :
            Matrix (Fin 2) (Fin 2) R) := by
        rw [h]; simp only [Matrix.mul_assoc]
    _ = ((B⁻¹ : SpecialLinearGroup (Fin 2) R) : Matrix (Fin 2) (Fin 2) R) * C := by
        rw [Matrix.mul_assoc, Matrix.mul_assoc, ← SpecialLinearGroup.coe_mul, mul_inv_cancel,
          SpecialLinearGroup.coe_one, Matrix.mul_one]

/-- **`C ψ_s(g) = ψ_s(ι g⁻¹)ᵀ C`** for every `g`. -/
theorem qTwistCountMatrix_mul_eq (s : Rˣ) (n : R) (g : FreeGroup (Fin 2)) :
    qTwistCountMatrix s n * (qTwistCountRep s n g : Matrix (Fin 2) (Fin 2) R) =
      (qTwistCountRepRev s n g : Matrix (Fin 2) (Fin 2) R) * qTwistCountMatrix s n := by
  induction g using FreeGroup.induction_on with
  | one => simp
  | of a =>
    fin_cases a <;>
    · simp only [qTwistCountRepRev, MonoidHom.coe_mk, OneHom.coe_mk, invertGens,
        FreeGroup.lift_apply_of, _root_.map_inv, inv_inv, Fin.zero_eta, Fin.mk_one,
        qTwistCountRep_of_zero, qTwistCountRep_of_one]
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [qTwistCountMatrix, SpecialLinearGroup.transpose, Matrix.mul_apply,
          Fin.sum_univ_two] <;> ring
  | inv_of a ih =>
    rw [_root_.map_inv, _root_.map_inv]
    exact intertwine_inv ih
  | mul g h hg hh =>
    rw [_root_.map_mul, _root_.map_mul, SpecialLinearGroup.coe_mul, SpecialLinearGroup.coe_mul,
      ← Matrix.mul_assoc, hg, Matrix.mul_assoc, hh, Matrix.mul_assoc]

/-- A matrix of determinant one has the trace of its inverse. -/
lemma trace_inv_sl (A : SpecialLinearGroup (Fin 2) R) :
    ((A⁻¹ : SpecialLinearGroup (Fin 2) R) : Matrix (Fin 2) (Fin 2) R).trace =
      (A : Matrix (Fin 2) (Fin 2) R).trace := by
  rw [SpecialLinearGroup.coe_inv, adjugate_fin_two, trace_fin_two, trace_fin_two]
  simp [add_comm]

/-- If `C P = Q C`, then `det C · tr P = det C · tr Q`. -/
lemma det_mul_trace_eq_of_mul_eq {C P Q : Matrix (Fin 2) (Fin 2) R} (h : C * P = Q * C) :
    C.det * P.trace = C.det * Q.trace := by
  have e1 : C.adjugate * (C * P) = C.det • P := by
    rw [← Matrix.mul_assoc, adjugate_mul, Matrix.smul_mul, Matrix.one_mul]
  have e2 : (C.adjugate * (Q * C)).trace = C.det * Q.trace := by
    rw [Matrix.trace_mul_comm, Matrix.mul_assoc, mul_adjugate, Matrix.mul_smul, Matrix.mul_one,
      Matrix.trace_smul, smul_eq_mul]
  rw [← e2, ← h, e1, Matrix.trace_smul, smul_eq_mul]

/-- **Trace symmetry**: over a domain, if `(s - s⁻¹)² + n² ≠ 0`, then
`tr ψ_{s⁻¹}(g) = tr ψ_s(g)`. -/
theorem trace_qTwistCountRep_inv [IsDomain R] (s : Rˣ) (n : R)
    (hC : ((s : R) - (s⁻¹ : Rˣ)) ^ 2 + n ^ 2 ≠ 0) (g : FreeGroup (Fin 2)) :
    ((qTwistCountRep s⁻¹ n g : Matrix (Fin 2) (Fin 2) R)).trace =
      ((qTwistCountRep s n g : Matrix (Fin 2) (Fin 2) R)).trace := by
  -- `tr ψ_{s⁻¹}(g) = tr ψ_s(ι g)`
  have h1 : ((qTwistCountRep s⁻¹ n g : Matrix (Fin 2) (Fin 2) R)).trace =
      ((qTwistCountRep s n (invertGens g) : Matrix (Fin 2) (Fin 2) R)).trace := by
    rw [qTwistCountRep_inv_eq, MonoidHom.comp_apply, coe_conjSignDiag, Matrix.trace_mul_comm,
      ← Matrix.mul_assoc, signDiag_mul_self, Matrix.one_mul]
    rfl
  -- `tr ψ_s(ι g) = tr ψ_s(ι g⁻¹)ᵀ`
  have h2 : ((qTwistCountRep s n (invertGens g) : Matrix (Fin 2) (Fin 2) R)).trace =
      ((qTwistCountRepRev s n g : Matrix (Fin 2) (Fin 2) R)).trace := by
    change _ = (((qTwistCountRep s n (invertGens g⁻¹) : Matrix (Fin 2) (Fin 2) R)))ᵀ.trace
    rw [Matrix.trace_transpose, _root_.map_inv, _root_.map_inv, trace_inv_sl]
  -- the intertwining by `C`
  set C := qTwistCountMatrix s n
  have hdet : C.det ≠ 0 := by rw [det_qTwistCountMatrix]; exact neg_ne_zero.2 hC
  have h3 : C.det * ((qTwistCountRep s n g : Matrix (Fin 2) (Fin 2) R)).trace =
      C.det * ((qTwistCountRepRev s n g : Matrix (Fin 2) (Fin 2) R)).trace := by
    exact det_mul_trace_eq_of_mul_eq (qTwistCountMatrix_mul_eq s n g)
  rw [h1, h2]
  exact (mul_left_cancel₀ hdet h3).symm

/-- **For real `s = eᵗ` the trace is even in `t`**, for `n ≠ 0`. -/
theorem trace_qTwistCountRep_exp_neg {n : ℝ} (hn : n ≠ 0) (t : ℝ) (g : FreeGroup (Fin 2)) :
    ((qTwistCountRep (Units.mk0 (Real.exp (-t)) (Real.exp_pos _).ne') n g :
        Matrix (Fin 2) (Fin 2) ℝ)).trace =
      ((qTwistCountRep (Units.mk0 (Real.exp t) (Real.exp_pos _).ne') n g :
        Matrix (Fin 2) (Fin 2) ℝ)).trace := by
  have hinv : Units.mk0 (Real.exp (-t)) (Real.exp_pos _).ne' =
      (Units.mk0 (Real.exp t) (Real.exp_pos _).ne')⁻¹ := by
    ext; simp [Real.exp_neg]
  rw [hinv]
  refine trace_qTwistCountRep_inv _ _ ?_ g
  have : 0 < n ^ 2 := by positivity
  nlinarith [sq_nonneg ((Units.mk0 (Real.exp t) (Real.exp_pos _).ne' : ℝ) -
    ((Units.mk0 (Real.exp t) (Real.exp_pos _).ne')⁻¹ : ℝˣ))]

end Matrix
