/-
Copyright (c) 2026 Chris Dare. All rights reserved.
Released under the MIT license.
-/
import K3Twists.LinearAlgebra.ExteriorPower.PluckerFourLattice
import K3Twists.LinearAlgebra.ExteriorPower.PluckerFourSignature
import K3Twists.LinearAlgebra.Lattice.Arithmetic.RationalModel
import K3Twists.LinearAlgebra.Lattice.Mukai.ExponentialCharge
import K3Twists.LinearAlgebra.Lattice.Mukai.TensorLineDiscriminant

/-!
# The integral flat four-torus, degenerate sublattices and exponential charges: examples

Regression tests for `LinearAlgebra/ExteriorPower/PluckerFourLattice.lean`,
`LinearAlgebra/ExteriorPower/PluckerFourSignature.lean`,
`LinearAlgebra/Lattice/Arithmetic/RationalModel.lean`,
`LinearAlgebra/Lattice/Mukai/ExponentialCharge.lean` and
`LinearAlgebra/Lattice/Mukai/TensorLineDiscriminant.lean`.

* **`2 e₁ ∧ e₂` is isotropic and decomposable over `ℤ`, but not primitive**, while `e₁ ∧ e₂` is
  primitive, so it is the class of a saturated plane.
* **`PD(e₁ ∧ e₂) = e³ ∧ e⁴`**, and the plane of `e₁, e₂` is Lagrangian for `e¹³ + e²⁴` and not for
  `e¹² + e³⁴`.
* **The wedge form has signature `(3, 3)`.**
* **A degenerate sublattice**: in the hyperbolic plane `U` the isotropic line `ℤ e₁` has Gram
  determinant zero, and still `(ℤ e₁)^⊥⊥ = ℤ e₁`.
* **Exponential charges without a B-field or a transcendental part** are `e^{iω}`.
* **Tensoring with a line bundle** fixes the transcendental classes `(0, t, 0)`, `t ⊥ D`.

Built by `lake test`.
-/

namespace K3TwistsTest.IntegralTorusExamples

open Plucker

/-- `2 e₁ ∧ e₂` is isotropic, hence decomposable over `ℤ`. -/
example : ∃ a b : Fin 4 → ℤ, (![2, 0, 0, 0, 0, 0] : Fin 6 → ℤ) = wedge a b :=
  exists_wedge_eq_of_pairing_self_eq_zero_int (by simp [pairing])

/-- `2 e₁ ∧ e₂` is not primitive. -/
example : ¬ IsPrimitive ![2, 0, 0, 0, 0, 0] := by
  intro h
  have := h 2 ![1, 0, 0, 0, 0, 0] (by ext i; fin_cases i <;> simp)
  exact absurd (Int.isUnit_iff.mp this) (by decide)

/-- `e₁ ∧ e₂` is primitive. -/
theorem isPrimitive_e12 : IsPrimitive ![1, 0, 0, 0, 0, 0] := by
  intro k y h
  have h0 := congrFun h 0
  simp only [Matrix.cons_val_zero, Pi.smul_apply, smul_eq_mul] at h0
  exact IsUnit.of_mul_eq_one (y 0) h0.symm

/-- So `e₁ ∧ e₂` is the class of a saturated plane. -/
example : ∃ a b : Fin 4 → ℤ, (![1, 0, 0, 0, 0, 0] : Fin 6 → ℤ) = wedge a b ∧
    LinearIndependent ℤ ![a, b] ∧ IsSaturatedPlane a b :=
  exists_wedge_eq_of_isPrimitive isPrimitive_e12 (by simp [pairing])

/-- `PD(e₁ ∧ e₂) = e³ ∧ e⁴`. -/
example : pd (R := ℤ) ![1, 0, 0, 0, 0, 0] = ![0, 0, 0, 0, 0, 1] := by
  ext i; fin_cases i <;> simp [pd]

/-- The plane of `e₁, e₂` is Lagrangian for `e¹³ + e²⁴`. -/
example : ∀ x ∈ Submodule.span ℚ {(![1, 0, 0, 0] : Fin 4 → ℚ), ![0, 1, 0, 0]},
    ∀ y ∈ Submodule.span ℚ {(![1, 0, 0, 0] : Fin 4 → ℚ), ![0, 1, 0, 0]},
      formApply ![0, 1, 0, 0, 1, 0] x y = 0 := by
  rw [isLagrangian_iff]
  simp [pairing, pd, wedge]

/-- It is not Lagrangian for `e¹² + e³⁴`. -/
example : ¬ ∀ x ∈ Submodule.span ℚ {(![1, 0, 0, 0] : Fin 4 → ℚ), ![0, 1, 0, 0]},
    ∀ y ∈ Submodule.span ℚ {(![1, 0, 0, 0] : Fin 4 → ℚ), ![0, 1, 0, 0]},
      formApply ![1, 0, 0, 0, 0, 1] x y = 0 := by
  rw [isLagrangian_iff]
  simp [pairing, pd, wedge]

/-- The wedge form on `Λ² ℝ⁴` has signature `(3, 3)`. -/
example : sigPos (pairingBilin (R := ℝ)).toQuadraticMap = 3 ∧
    sigNeg (pairingBilin (R := ℝ)).toQuadraticMap = 3 :=
  ⟨sigPos_pairingBilin, sigNeg_pairingBilin⟩

/-! ### A degenerate sublattice of the hyperbolic plane -/

/-- The hyperbolic plane `U`: `⟪x, y⟫ = x₀ y₁ + x₁ y₀`. -/
noncomputable def hyp : LinearMap.BilinForm ℤ (Fin 2 → ℤ) :=
  Matrix.toBilin' !![0, 1; 1, 0]

theorem hyp_apply (x y : Fin 2 → ℤ) : hyp x y = x 0 * y 1 + x 1 * y 0 := by
  simp [hyp, Matrix.toBilin'_apply, Fin.sum_univ_two]

/-- The isotropic line `ℤ e₁` has Gram determinant zero, and still `(ℤ e₁)^⊥⊥ = ℤ e₁`. -/
example : hyp.orthogonal (hyp.orthogonal (Submodule.span ℤ {![1, 0]})) =
    Submodule.span ℤ {![1, 0]} := by
  refine IntegralLattice.orthogonal_orthogonal_eq_of_isSaturated hyp
    (fun x y => by rw [hyp_apply, hyp_apply]; ring) (fun x hx => ?_) ?_
  · have h0 := hx ![1, 0]
    have h1 := hx ![0, 1]
    simp [hyp_apply] at h0 h1
    ext i; fin_cases i <;> simp [h0, h1]
  · intro m x hm hx
    obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp hx
    have h1 := congrFun ha 1
    simp at h1
    have hx1 : x 1 = 0 := by tauto
    refine Submodule.mem_span_singleton.mpr ⟨x 0, ?_⟩
    ext i; fin_cases i <;> simp [hx1]

/-! ### Exponential charges -/

/-- Without a B-field and a transcendental part, the real and imaginary parts of the converse are
those of `e^{iω} = (1, iω, -ω²/2)`. -/
example {E : Type*} [AddCommGroup E] [Module ℝ E] (b : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) (ω : E) :
    Mukai.expRe b 0 ω + ((b 0 0 - b 0 0) / 2) • Mukai.corankUnit = (1, 0, -(b ω ω) / 2) ∧
      Mukai.expIm b 0 ω + b 0 0 • Mukai.corankUnit = (0, ω, 0) := by
  simp [Mukai.expRe, Mukai.expIm, neg_div]

/-! ### Tensoring with a line bundle -/

/-- Tensoring with `𝒪(D)` fixes a class `(0, t, 0)` with `t ⊥ D`. -/
example {K E : Type*} [Field K] [AddCommGroup E] [Module K E] (b : E →ₗ[K] E →ₗ[K] K)
    (hb : ∀ x y, b x y = b y x) {D t : E} (ht : b D t = 0) (q : K) :
    Mukai.tensorLine b D q (0, t, 0) = (0, t, 0) :=
  Mukai.tensorLine_apply_eq_self b hb D q (by simp [Mukai.corankUnit]) (by simp [ht])

end K3TwistsTest.IntegralTorusExamples
