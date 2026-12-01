/-
Copyright (c) 2026 Chris Dare. All rights reserved.
Released under the MIT license.
-/
import K3Twists.LinearAlgebra.Lattice.Arithmetic.Orthogonal
import K3Twists.LinearAlgebra.QuadraticForm.SignatureSum

/-!
# The signatures over the splitting of `κ^⊥`

With the notation of `LinearAlgebra/Lattice/Arithmetic/Orthogonal.lean`: a lattice `L` maps to a
finite-dimensional real space `V` with a symmetric form, `κ ∈ V`, `N_κ = κ^⊥ ∩ L` is spanned by a
family with nonzero Gram determinant, `M_κ = N_κ^⊥` and `K = κ^⊥ ∩ span_ℝ M_κ`. Then
`κ^⊥ = span_ℝ N_κ ⊕ K` orthogonally (`IntegralLattice.sup_kahlerK_eq`), and both indices of the
form add over it (`sigPos_ker_eq_add`):

  `sigPos (κ^⊥) = sigPos (span_ℝ N_κ) + sigPos K`, `sigNeg (κ^⊥) = sigNeg (span_ℝ N_κ) + sigNeg K`.

For the mirror of a K3 surface (`L = H²(Y, ℤ)` of signature `(3, 19)` and `κ² > 0`), `κ^⊥` has
signature `(2, 19)` and `N_κ` signature `(2, ρ)`, so `K` is negative definite of dimension
`19 - ρ`. That arithmetic is not repeated here.

The statements for a saturated sublattice with a degenerate form (by ranks over `ℚ`) are in
`LinearAlgebra/Lattice/Arithmetic/RationalModel.lean`.
-/

open QuadraticForm

namespace IntegralLattice

variable {L : Type*} [AddCommGroup L] {B : LinearMap.BilinForm ℤ L}
variable {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
  {BV : LinearMap.BilinForm ℝ V} {ι : L →+ V} {κ : V} {k : ℕ} {n : Fin k → L}

/-- **The signatures add over `κ^⊥ = span_ℝ N_κ ⊕ K`.** -/
theorem sigPos_ker_eq_add (hBV : ∀ x y, BV x y = BV y x) (hι : ∀ x y, BV (ι x) (ι y) = B x y)
    (hN : kahlerN BV ι κ = Submodule.span ℤ (Set.range n))
    (hdet : (BilinearForm.gram B n).det ≠ 0) (hspan : Submodule.span ℝ (Set.range ι) = ⊤) :
    sigPos (BV.toQuadraticMap.restrict (LinearMap.ker (BV κ))) =
        sigPos (BV.toQuadraticMap.restrict (realSpan ι (kahlerN BV ι κ))) +
          sigPos (BV.toQuadraticMap.restrict (kahlerK B BV ι κ)) ∧
      sigNeg (BV.toQuadraticMap.restrict (LinearMap.ker (BV κ))) =
        sigNeg (BV.toQuadraticMap.restrict (realSpan ι (kahlerN BV ι κ))) +
          sigNeg (BV.toQuadraticMap.restrict (kahlerK B BV ι κ)) :=
  sigPos_restrict_eq_add (sup_kahlerK_eq hN hdet hspan) (inf_kahlerK_eq_bot hι hN hdet)
    fun a ha b hb => by
      rw [LinearMap.BilinMap.polar_toQuadraticMap, hBV b a, bilin_kahlerN_kahlerK hι ha hb,
        add_zero]

end IntegralLattice
