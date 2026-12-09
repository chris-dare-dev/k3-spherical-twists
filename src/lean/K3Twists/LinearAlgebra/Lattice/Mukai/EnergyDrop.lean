/-
Copyright (c) 2026 Chris Dare. All rights reserved.
Released under the MIT license.
-/
import K3Twists.LinearAlgebra.Lattice.Mukai.ThreeRootGap
import Mathlib.Analysis.Complex.Basic

/-!
# The energy of three roots drops at a degenerate period

Let `B` be a symmetric form on a real vector space `V`, `Z` a real-linear charge `V → ℂ` whose
kernel `K` is nonzero and negative definite, and `W` a second charge. Fix roots `a, b₁, b₃` with
`|B(a, b₁)| > 2` whose span together with `K` is `V`, and put `b₂ = b₁ + B(a, b₁) a`. The
*energy* of a charge is `E(W) = |W(b₁)|² + |W(b₂)|² + |W(b₃)|²`.

If `|W| ≤ |Z|` on the null vectors and on `a, b₁, b₂, b₃`, and `W` kills a nonzero vector of
nonnegative square, then `E(W) < E(Z)` (`Mukai.energy_lt_of_vanishing`).

The proof applies `Mukai.threeRootSum_pos` to the form `A = Re(Z ⊗ conj Z) - Re(W ⊗ conj W)`,
whose square is `|Z|² - |W|²`: it is nonpositive on `K`, nonnegative on the null vectors and the
roots, and nonzero at the vector killed by `W`, since `Z` kills no nonzero vector of nonnegative
square.

On the real Mukai lattice of a projective K3 surface, `Z` is the period at a point `q` of the
distinguished component and `W` a limiting period along a sequence which leaves every compact set
while its masses return to those of `q`: `|W| ≤ |Z|` on roots and on the nonnegative cone is
`Mukai.norm_le_of_norm_le_on_roots`, and `W` kills a root or a nonzero null vector by
`OrdinaryMassMapData.exists_vanishing_class_of_escape`.
-/

open ComplexConjugate

namespace Mukai

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- The real symmetric form `(u, v) ↦ Re(Z(u) · conj Z(v))` of a real-linear charge. -/
noncomputable def chargeForm (Z : V →ₗ[ℝ] ℂ) : LinearMap.BilinForm ℝ V :=
  LinearMap.mk₂ ℝ (fun u v => (Z u * conj (Z v)).re)
    (fun u u' v => by simp [add_mul])
    (fun c u v => by simp [mul_assoc])
    (fun u v v' => by simp [mul_add])
    (fun c u v => by
      simp only [map_smul, Complex.real_smul, map_mul, Complex.conj_ofReal, smul_eq_mul]
      simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.mul_im]
      ring)

@[simp] theorem chargeForm_apply (Z : V →ₗ[ℝ] ℂ) (u v : V) :
    chargeForm Z u v = (Z u * conj (Z v)).re := rfl

theorem chargeForm_self (Z : V →ₗ[ℝ] ℂ) (u : V) : chargeForm Z u u = ‖Z u‖ ^ 2 := by
  rw [chargeForm_apply, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]

theorem chargeForm_isSymm (Z : V →ₗ[ℝ] ℂ) : (chargeForm Z).IsSymm := by
  refine ⟨fun u v => ?_⟩
  simp only [chargeForm_apply]
  rw [← Complex.conj_re, map_mul, Complex.conj_conj, mul_comm]

/-- **The energy drops at a degenerate period.** Under the hypotheses of the module docstring,
`|W(b₁)|² + |W(b₂)|² + |W(b₃)|² < |Z(b₁)|² + |Z(b₂)|² + |Z(b₃)|²`. -/
theorem energy_lt_of_vanishing {B : LinearMap.BilinForm ℝ V} (hB : B.IsSymm)
    (Z W : V →ₗ[ℝ] ℂ) (hK : ∀ v, Z v = 0 → v ≠ 0 → B v v < 0) (hK0 : LinearMap.ker Z ≠ ⊥)
    (hpos : ∃ u, 0 < B u u) {a b₁ b₃ : V} (ha : B a a = -2) (hb₁ : B b₁ b₁ = -2)
    (hb₃ : B b₃ b₃ = -2) (hk : 2 < |B a b₁|)
    (hspan : Submodule.span ℝ {a, b₁, b₃} ⊔ LinearMap.ker Z = ⊤)
    (hnull : ∀ n, B n n = 0 → ‖W n‖ ≤ ‖Z n‖)
    (hroots : ∀ r ∈ ({a, b₁, b₁ + B a b₁ • a, b₃} : Set V), ‖W r‖ ≤ ‖Z r‖)
    (hvan : ∃ v, v ≠ 0 ∧ 0 ≤ B v v ∧ W v = 0) :
    ‖W b₁‖ ^ 2 + ‖W (b₁ + B a b₁ • a)‖ ^ 2 + ‖W b₃‖ ^ 2 <
      ‖Z b₁‖ ^ 2 + ‖Z (b₁ + B a b₁ • a)‖ ^ 2 + ‖Z b₃‖ ^ 2 := by
  set A := chargeForm Z - chargeForm W
  have hAapp : ∀ u, A u u = ‖Z u‖ ^ 2 - ‖W u‖ ^ 2 := fun u => by
    simp only [A, LinearMap.sub_apply, chargeForm_self]
  have hA : A.IsSymm := ⟨fun u v => by
    simp only [A, LinearMap.sub_apply]
    rw [(chargeForm_isSymm Z).eq u v, (chargeForm_isSymm W).eq u v]⟩
  have hnonneg : ∀ u, ‖W u‖ ≤ ‖Z u‖ → 0 ≤ A u u := fun u h => by
    rw [hAapp]; nlinarith [norm_nonneg (W u)]
  have hroot : ∀ r ∈ ({a, b₁, b₁ + B a b₁ • a, b₃} : Set V), 0 ≤ A r r :=
    fun r hr => hnonneg r (hroots r hr)
  have hK' : ∀ v ∈ LinearMap.ker Z, v ≠ 0 → B v v < 0 := fun v hv hv0 => hK v hv hv0
  have hAK : ∀ v ∈ LinearMap.ker Z, A v v ≤ 0 := fun v hv => by
    rw [hAapp, LinearMap.mem_ker.1 hv, norm_zero]; nlinarith [norm_nonneg (W v)]
  have hA0 : A ≠ 0 := by
    obtain ⟨v, hv0, hvB, hWv⟩ := hvan
    intro h
    have hZv : Z v ≠ 0 := fun hz => (hK v hz hv0).not_ge hvB
    have := hAapp v
    rw [h, hWv, norm_zero, LinearMap.zero_apply, LinearMap.zero_apply] at this
    have hn : 0 < ‖Z v‖ := norm_pos_iff.2 hZv
    nlinarith
  have := threeRootSum_pos hB hA (fun n hn => hnonneg n (hnull n hn)) hK' hK0 hAK hpos ha hb₁
    hb₃ hk hspan (hroot a (by simp)) (hroot b₁ (by simp)) (hroot _ (by simp))
    (hroot b₃ (by simp)) hA0
  unfold threeRootSum at this
  rw [hAapp, hAapp, hAapp] at this
  linarith

end Mukai
