/-
Copyright (c) 2026 Chris Dare. All rights reserved.
Released under the MIT license.
-/
import K3Twists.Order.IntervalClass.Splitting
import Mathlib.LinearAlgebra.Isomorphisms

/-!
# Lifting a flag across a submodule

Let `E` be a module, `K ≤ E` a submodule (the kernel of `E → Q = E / K`), `D ≤ K` and `J ≤ Q`,
written as `j ≥ K` with `J = j / K`. A **lift** of `(D, j)` is a submodule `X ≤ E` with
`X ⊓ K = D` and `X ⊔ K = j` (`IsFlagLift`): it meets `K` in `D` and has image `J` in `Q`. The
lifts correspond to the splittings of the extension `0 → K/D → j/D → J → 0`, the extension
`0 → K → E → Q → 0` pushed out along `K → K/D` and restricted to `J`, through `X ↦ X/D`; any two
differ by a map `J → K/D`.

* `Submodule.le_of_isFlagLift`: **two lifts `X`, `X'` of one flag are comparable through
  `Hom(J, K/D)`**: the map `X → K/D`, `x ↦ (x - x')` for `x - x' ∈ K` with `x' ∈ X'`, factors
  through `X / D ≅ J`; if it vanishes then `X ≤ X'`;
* `Submodule.flagLift_eq_of_forall_eq_zero`: **if `Hom(J, K/D) = 0` a lift is unique**.

Here `J` is the module `j / K`, isomorphic to the image of `j` in `Q`. The corollary for a
radical, the splitting law by which the image of `t(R)` in `t(B)` is the greatest `J` over which
the extension pushed out to `A / t(A)` splits, is `IntervalClass.isGreatest_splitting`.

## Scope

Uniqueness is the part of the flag-lifting law that the splitting law uses. That a lift exists
exactly when the class of the pushed-out, restricted extension vanishes, and the action of
`Hom(J, K/D)` on the set of lifts, are not formalized here.

## Tags

extension, splitting, submodule, flag, second isomorphism theorem
-/

namespace Submodule

variable {R E : Type*} [Ring R] [AddCommGroup E] [Module R E]

/-- **Two lifts of one flag are comparable through `Hom(J, K/D)`.** If `X` and `X'` lift
`(D, j)` and every map `J → K/D` vanishes, `J = j/K`, then `X ≤ X'`. -/
theorem le_of_isFlagLift {K D j X X' : Submodule R E} (hX : IsFlagLift K D j X)
    (hX' : IsFlagLift K D j X')
    (hHom : ∀ h : (j ⧸ K.comap j.subtype) →ₗ[R] (K ⧸ D.comap K.subtype), h = 0) : X ≤ X' := by
  obtain ⟨rfl, rfl⟩ := hX
  obtain ⟨hinf, hsup⟩ := hX'
  have hle : X ≤ K ⊔ X' := by rw [sup_comm, hsup]; exact le_sup_left
  -- `g : X → K/(K ⊓ X')`, through `K ⊔ X' → (K ⊔ X')/X' ≅ K/(K ⊓ X')`
  let e := LinearMap.quotientInfEquivSupQuotient K X'
  let g : X →ₗ[R] K ⧸ (K.comap K.subtype ⊓ X'.comap K.subtype) :=
    e.symm.toLinearMap ∘ₗ (X'.comap (K ⊔ X').subtype).mkQ ∘ₗ inclusion hle
  have hg : ∀ x : X, g x = 0 ↔ (x : E) ∈ X' := fun x => by
    show e.symm ((X'.comap (K ⊔ X').subtype).mkQ (inclusion hle x)) = 0 ↔ _
    rw [LinearEquiv.map_eq_zero_iff, mkQ_apply, Quotient.mk_eq_zero, mem_comap]
    rfl
  have hker : X.comap X.subtype ⊓ K.comap X.subtype ≤ LinearMap.ker g := fun x hx => by
    rw [LinearMap.mem_ker, hg]
    have hxK : (x : E) ∈ X ⊓ K := ⟨x.2, hx.2⟩
    rw [← hinf] at hxK
    exact hxK.1
  -- `X/(X ⊓ K) ≅ (X ⊔ K)/K`, and `K ⊓ X' = X ⊓ K`
  let φ := LinearMap.quotientInfEquivSupQuotient X K
  have hKX : K.comap K.subtype ⊓ X'.comap K.subtype = (X ⊓ K).comap K.subtype := by
    rw [← comap_inf, inf_comm, hinf]
  let h : (↥(X ⊔ K) ⧸ K.comap (X ⊔ K).subtype) →ₗ[R] (↥K ⧸ (X ⊓ K).comap K.subtype) :=
    (quotEquivOfEq _ _ hKX).toLinearMap ∘ₗ
      (X.comap X.subtype ⊓ K.comap X.subtype).liftQ g hker ∘ₗ φ.symm.toLinearMap
  have h0 := hHom h
  intro x hx
  have hgx : g ⟨x, hx⟩ = 0 := by
    have := LinearMap.congr_fun h0 (φ ((X.comap X.subtype ⊓ K.comap X.subtype).mkQ ⟨x, hx⟩))
    simp only [h, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearMap.zero_apply,
      LinearEquiv.symm_apply_apply, LinearEquiv.map_eq_zero_iff, mkQ_apply, liftQ_apply] at this
    exact this
  exact (hg ⟨x, hx⟩).1 hgx

/-- **The flag-lifting law, uniqueness.** If every map `J → K/D` vanishes, `J = j/K`, a lift of
`(D, j)` across `K` is unique. -/
theorem flagLift_eq_of_forall_eq_zero {K D j X X' : Submodule R E} (hX : IsFlagLift K D j X)
    (hX' : IsFlagLift K D j X')
    (hHom : ∀ h : (j ⧸ K.comap j.subtype) →ₗ[R] (K ⧸ D.comap K.subtype), h = 0) : X = X' :=
  le_antisymm (le_of_isFlagLift hX hX' hHom) (le_of_isFlagLift hX' hX hHom)

end Submodule
