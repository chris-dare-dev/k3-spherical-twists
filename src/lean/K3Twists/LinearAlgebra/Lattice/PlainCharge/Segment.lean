/-
Copyright (c) 2026 Chris Dare. All rights reserved.
Released under the MIT license.
-/
import K3Twists.LinearAlgebra.Lattice.PlainCharge.Dense
import Mathlib.Algebra.Polynomial.Roots

/-!
# Segments meet the walls of a finite set of planes finitely often

In the coordinates `z : ι → ℂ` of the charges on `ℤ^ι` (`AddMonoidHom.piCharge`), a plane spanned
by `a, b : ι → ℤ` is sent into a real line through the origin exactly when the cross term
`Im(Z(a) · conj Z(b))` vanishes (`AddMonoidHom.crossIm`). Along a straight segment `t ↦ z + t w`
this cross term is a real polynomial of degree at most two in `t`:

* `AddMonoidHom.crossIm_add_smul`: `F(z + t w) = F(z) + t c + t² F(w)` with
  `c = Im(Z(a) conj W(b) + W(a) conj Z(b))`;
* `AddMonoidHom.finite_setOf_crossIm_eq_zero`: so if the segment starts off the wall, `F(z) ≠ 0`,
  it meets the wall for at most finitely many (in fact two) parameters `t`;
* `AddMonoidHom.finite_setOf_exists_crossIm_eq_zero`: for a finite set of planes, a segment
  starting off all their walls meets their union at finitely many parameters.

This is the part of the statement on transverse paths which concerns finiteness. That the
direction `w` can be chosen so that, at each crossing, only one plane is involved, the charge does
not vanish on it and the crossing is transverse (a simple root of the quadratic) is not proved
here.

## Tags

central charge, wall, segment, piecewise linear path, transversality
-/

open Polynomial

variable {ι : Type*} [Fintype ι]

namespace AddMonoidHom

/-- **The cross term along a segment is quadratic**:
`F(z + t w) = F(z) + t Im(Z(a) conj W(b) + W(a) conj Z(b)) + t² F(w)`. -/
theorem crossIm_add_smul (a b : ι → ℤ) (z w : ι → ℂ) (t : ℝ) :
    crossIm a b (z + t • w) = crossIm a b z +
      t * (piCharge z a * (starRingEnd ℂ) (piCharge w b) +
        piCharge w a * (starRingEnd ℂ) (piCharge z b)).im + t ^ 2 * crossIm a b w := by
  simp only [crossIm, piCharge_add_smul, Complex.mul_im, Complex.conj_re, Complex.conj_im,
    Complex.add_re, Complex.add_im, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    map_add, map_mul, Complex.conj_ofReal]
  ring

/-- The polynomial `F(z) + c X + F(w) X²` which computes the cross term along the segment. -/
noncomputable def crossImPoly (a b : ι → ℤ) (z w : ι → ℂ) : ℝ[X] :=
  C (crossIm a b z) +
    C (piCharge z a * (starRingEnd ℂ) (piCharge w b) +
      piCharge w a * (starRingEnd ℂ) (piCharge z b)).im * X + C (crossIm a b w) * X ^ 2

theorem eval_crossImPoly (a b : ι → ℤ) (z w : ι → ℂ) (t : ℝ) :
    (crossImPoly a b z w).eval t = crossIm a b (z + t • w) := by
  rw [crossIm_add_smul, crossImPoly]
  simp only [eval_add, eval_mul, eval_C, eval_X, eval_pow]
  ring

theorem crossImPoly_ne_zero {a b : ι → ℤ} {z : ι → ℂ} (hz : crossIm a b z ≠ 0) (w : ι → ℂ) :
    crossImPoly a b z w ≠ 0 := by
  intro h
  apply hz
  have := congrArg (fun p : ℝ[X] ↦ p.eval 0) h
  simpa [eval_crossImPoly] using this

/-- **A segment from a point off a wall meets the wall finitely often**: if `Z(a)` and `Z(b)` are
not on one real line at `z`, the parameters `t` at which they are on one real line at `z + t w`
form a finite set. -/
theorem finite_setOf_crossIm_eq_zero {a b : ι → ℤ} {z : ι → ℂ} (hz : crossIm a b z ≠ 0)
    (w : ι → ℂ) : {t : ℝ | crossIm a b (z + t • w) = 0}.Finite := by
  refine (Polynomial.finite_setOfPred_isRoot (crossImPoly_ne_zero hz w)).subset fun t ht ↦ ?_
  simpa [IsRoot, eval_crossImPoly] using ht

/-- **A segment from a point off the walls of finitely many planes meets their union finitely
often**: for a finite set `Γ` of pairs `(a, b)`, if `z` lies on none of the walls
`crossIm a b = 0`, the parameters `t` at which `z + t w` lies on one of them form a finite set. -/
theorem finite_setOf_exists_crossIm_eq_zero (Γ : Finset ((ι → ℤ) × (ι → ℤ))) {z : ι → ℂ}
    (hz : ∀ P ∈ Γ, crossIm P.1 P.2 z ≠ 0) (w : ι → ℂ) :
    {t : ℝ | ∃ P ∈ Γ, crossIm P.1 P.2 (z + t • w) = 0}.Finite := by
  have : {t : ℝ | ∃ P ∈ Γ, crossIm P.1 P.2 (z + t • w) = 0} =
      ⋃ P ∈ Γ, {t : ℝ | crossIm P.1 P.2 (z + t • w) = 0} := by
    ext t
    simp
  rw [this]
  exact Γ.finite_toSet.biUnion fun P hP ↦ finite_setOf_crossIm_eq_zero (hz P hP) w

/-- **A segment between two points off the walls**: on the segment from `z₀` to `z₁`, written
`z₀ + t (z₁ - z₀)`, the parameters at which one of finitely many walls is met form a finite set,
as soon as `z₀` lies on none of them. -/
theorem finite_setOf_exists_crossIm_eq_zero_segment (Γ : Finset ((ι → ℤ) × (ι → ℤ)))
    {z₀ : ι → ℂ} (hz : ∀ P ∈ Γ, crossIm P.1 P.2 z₀ ≠ 0) (z₁ : ι → ℂ) :
    {t : ℝ | t ∈ Set.Icc (0 : ℝ) 1 ∧
      ∃ P ∈ Γ, crossIm P.1 P.2 (z₀ + t • (z₁ - z₀)) = 0}.Finite :=
  (finite_setOf_exists_crossIm_eq_zero Γ hz (z₁ - z₀)).subset fun _ ht ↦ ht.2

end AddMonoidHom
