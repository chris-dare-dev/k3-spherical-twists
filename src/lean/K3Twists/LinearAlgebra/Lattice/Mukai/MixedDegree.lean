/-
Copyright (c) 2026 Chris Dare. All rights reserved.
Released under the MIT license.
-/
import K3Twists.LinearAlgebra.Lattice.Mukai.CentralCharge
import Mathlib.Analysis.Complex.Basic

/-!
# Classes of mixed degree and exponential charges with a transcendental part

Two computations with the Mukai pairing `⟪(r, c, s), (r', c', s')⟫ = b(c, c') - rs' - r's` over
`ℂ`.

## A class of mixed degree

Let `κ` have `b(κ, κ) = k > 0`, let `Ω'` be orthogonal to `κ`, with `c = b(Ω', Ω')`, and let
`ζ² = c/k`, `ζ ≠ 0`. The class `φ = ζ exp(Ω'/ζ) = (ζ, Ω', c/2ζ)` has degree-two part `Ω'` and

* `selfPairing_mixedDegree`: `⟪φ, φ⟫ = 0`;
* `pairing_mixedDegree_expIKappa`: `⟪φ, e^{±iκ}⟫ = 0` for `e^{±iκ} = (1, ±iκ, -k/2)`;
* `pairing_mixedDegree_conj`: `⟪φ, φ̄⟫ = A - |c|` with `A = b(Ω', Ω̄')`, where `φ̄` is
  `(ζ̄, Ω̄', c̄/2ζ̄)` for any `Ω̄'` (the conjugate in a real structure).

So `φ` has the numerical properties of the period of a generalized Calabi–Yau structure
orthogonal to `e^{iκ}`, positive when `|c| < A` (`Mukai.norm_periodC_lt` for a positive pair).

## Exponential charges with a transcendental part

Let `E = NS ⊕ T` be an orthogonal splitting and `τ = τ_N + τ_T`. On classes whose middle part
lies in `NS`:

* `pairing_exp_eq`: `⟪exp τ, v⟫ = ⟪exp τ_N + (b(τ_T, τ_T)/2) pt, v⟫`, with
  `exp τ = (1, τ, b(τ, τ)/2)` and `pt = (0, 0, 1)`;
* `selfPairing_exp_add_smul_corankUnit`: that vector has square `-b(τ_T, τ_T)`.

So the charge of a B-field and Kähler class with a transcendental part is the charge of a vector
of the Mukai lattice of `NS` that is not isotropic. The converse (every positive charge with
nonzero value on `pt` arises this way when `T` is negative definite and nonzero) is
`Mukai.exists_eq_expRe_of_isPosPlane` in `LinearAlgebra/Lattice/Mukai/ExponentialCharge.lean`; the
statement about the component `P⁺` is not here.
-/

namespace Mukai

open Complex

variable {E : Type*} [AddCommGroup E] [Module ℂ E] (b : E →ₗ[ℂ] E →ₗ[ℂ] ℂ)

/-! ### A class of mixed degree -/

/-- The class `φ = ζ exp(Ω'/ζ) = (ζ, Ω', c/2ζ)` of mixed degree, `c = b(Ω', Ω')`. -/
noncomputable def mixedDegree (ζ : ℂ) (Ω' : E) : MukaiLattice ℂ E :=
  (ζ, Ω', b Ω' Ω' / (2 * ζ))

/-- The class `e^{iκ} = (1, iκ, -k/2)` with `k = b(κ, κ)`, and `e^{-iκ}` for `-κ`. -/
noncomputable def expIKappa (κ : E) : MukaiLattice ℂ E :=
  (1, I • κ, -(b κ κ) / 2)

/-- **The class of mixed degree is isotropic.** -/
theorem selfPairing_mixedDegree {ζ : ℂ} (hζ : ζ ≠ 0) (Ω' : E) :
    selfPairing b (mixedDegree b ζ Ω') = 0 := by
  simp only [mixedDegree, selfPairing_mk]
  field_simp
  ring

/-- **The class of mixed degree is orthogonal to `e^{±iκ}`** when `Ω' ⊥ κ` and
`ζ² = b(Ω', Ω')/b(κ, κ)`. -/
theorem pairing_mixedDegree_expIKappa {ζ : ℂ} {Ω' κ : E} (hb : b Ω' κ = 0)
    (hk : b κ κ ≠ 0) (hζ2 : ζ ^ 2 = b Ω' Ω' / b κ κ) (ε : ℂ) (hε : ε = 1 ∨ ε = -1) :
    pairing b (mixedDegree b ζ Ω') (expIKappa b (ε • κ)) = 0 := by
  have hεε : ε * ε = 1 := by rcases hε with rfl | rfl <;> norm_num
  simp only [mixedDegree, expIKappa, pairing_mk, map_smul, LinearMap.smul_apply, smul_eq_mul, hb,
    mul_zero]
  have hc : b Ω' Ω' = ζ ^ 2 * b κ κ := by rw [hζ2]; field_simp
  rw [hc]
  field_simp
  linear_combination (ζ * b κ κ) * hεε

/-- **`⟪φ, φ̄⟫ = A - |c|`.** For `c = b(Ω', Ω') = kζ²` with `k > 0` real, and any `Ω̄'`, the class
`φ̄ = (ζ̄, Ω̄', c̄/2ζ̄)` pairs with `φ` to `b(Ω', Ω̄') - |c|`. -/
theorem pairing_mixedDegree_conj {ζ : ℂ} (hζ : ζ ≠ 0) {Ω' Ωbar : E} {k : ℝ} (hk : 0 < k)
    (hc : b Ω' Ω' = k * ζ ^ 2) :
    pairing b (mixedDegree b ζ Ω') (starRingEnd ℂ ζ, Ωbar,
        starRingEnd ℂ (b Ω' Ω') / (2 * starRingEnd ℂ ζ)) =
      b Ω' Ωbar - ‖b Ω' Ω'‖ := by
  have hζ' : starRingEnd ℂ ζ ≠ 0 := (map_ne_zero _).mpr hζ
  have hnorm : (‖b Ω' Ω'‖ : ℂ) = k * ζ * starRingEnd ℂ ζ := by
    rw [hc, norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hk.le, mul_assoc,
      Complex.mul_conj, Complex.normSq_eq_norm_sq]
    push_cast; ring
  rw [hnorm]
  simp only [mixedDegree, pairing_mk, hc, map_mul, map_pow, Complex.conj_ofReal]
  field_simp
  ring

/-! ### Exponential charges with a transcendental part -/

/-- `exp τ = (1, τ, b(τ, τ)/2)`. -/
noncomputable def expVector (τ : E) : MukaiLattice ℂ E :=
  (1, τ, b τ τ / 2)

/-- **The charge of `exp(τ_N + τ_T)` on `NS`.** For `τ_N ∈ NS`, `τ_T ⊥ NS`, and `v` with middle
part in `NS`: `⟪exp τ, v⟫ = ⟪exp τ_N + (b(τ_T, τ_T)/2) pt, v⟫`. -/
theorem pairing_exp_eq {NS : Submodule ℂ E} (hsymm : ∀ x y, b x y = b y x) {τN τT : E}
    (hN : τN ∈ NS) (hT : ∀ x ∈ NS, b τT x = 0) {v : MukaiLattice ℂ E} (hv : v.2.1 ∈ NS) :
    pairing b (expVector b (τN + τT)) v =
      pairing b (expVector b τN + (b τT τT / 2) • corankUnit) v := by
  have h1 : b τT τN = 0 := hT τN hN
  have h2 : b τN τT = 0 := by rw [hsymm]; exact h1
  have h3 : b τT v.2.1 = 0 := hT _ hv
  obtain ⟨r, c, s⟩ := v
  simp only [expVector, corankUnit, pairing_mk, Prod.smul_mk, Prod.mk_add_mk, smul_zero,
    add_zero, smul_eq_mul, mul_one, zero_add, map_add, LinearMap.add_apply, h1, h2, h3] at *
  ring

/-- **That vector is not isotropic**: `⟪exp τ_N + (b(τ_T, τ_T)/2) pt⟫² = -b(τ_T, τ_T)`. -/
theorem selfPairing_exp_add_smul_corankUnit (τN τT : E) :
    selfPairing b (expVector b τN + (b τT τT / 2) • corankUnit) = -b τT τT := by
  simp only [expVector, corankUnit, Prod.smul_mk, Prod.mk_add_mk, smul_zero, add_zero,
    smul_eq_mul, mul_one, selfPairing_mk]
  ring

end Mukai
