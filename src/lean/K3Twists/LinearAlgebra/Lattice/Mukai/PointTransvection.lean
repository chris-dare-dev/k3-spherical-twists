/-
Copyright (c) 2026 Chris Dare. All rights reserved.
Released under the MIT license.
-/
import K3Twists.LinearAlgebra.Lattice.Mukai.Eichler
import K3Twists.LinearAlgebra.Lattice.Mukai.MixedDegree

/-!
# Transvections along the point class

Three identities for the Eichler transvection `E(e, x, q)(v) = v + ⟪v, e⟫x - ⟪v, x⟫e - q⟪v, e⟫e`
of `BilinearForm.eichler`, at an isotropic vector `e` that will be the class `pt = (0, 0, 1)` of a
point:

* `eichler_neg_apply_of_apply_eq_neg_one`: **a vector pairing to `-1` with `e`** and orthogonal to
  `x` goes to `E(e, -x, q)(v) = v + x + q e`. On the Mukai lattice every exponential class
  `exp(β + iω) = (1, β + iω, (β + iω)²/2)` pairs to `-1` with `pt`
  (`Mukai.mukaiForm_apply_corankUnit`), so `E(pt, -b, b²/2) exp(β + iω) = exp(β + iω) - t pt + b`
  for `b ⊥ exp(β + iω)` with `b² = -2t` (`Mukai.eichler_corankUnit_expVector`);
* `eichler_apply_eq_self_iff`: for `κ ⊥ e`, `E(e, a, q) κ = κ ↔ ⟪κ, a⟫ = 0`, over a ring where
  `e` is not a torsion vector;
* `eichler_mapsTo_of_even`: **the transvection of an even lattice preserves it.** For an even
  integral lattice `L` in a vector space over a field of characteristic zero and `e, a ∈ L`,
  `E(e, a, a²/2)` maps `L` to `L`, although it is defined with a denominator two.

The statements are about the transvection at one isotropic vector. Which group the transvections
at the point class generate together with other isometries is not claimed.

The action of `⊗𝒪(D)` on the discriminant group of a sublattice is not here: it needs the
discriminant group of a sublattice of the Mukai lattice of a K3 surface.
-/

namespace BilinearForm

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
variable (B : M →ₗ[R] M →ₗ[R] R)

/-- **A vector pairing to `-1` with `e`.** If `⟪v, e⟫ = -1` and `⟪v, x⟫ = 0`, then
`E(e, -x, q)(v) = v + x + q e`. No other hypothesis. -/
theorem eichler_neg_apply_of_apply_eq_neg_one {e x v : M} (q : R) (he : B v e = -1)
    (hx : B v x = 0) : eichler B e (-x) q v = v + x + q • e := by
  rw [eichler_apply, he, map_neg, hx, neg_zero, zero_smul, sub_zero, neg_one_smul, neg_neg,
    mul_neg_one, neg_smul, sub_neg_eq_add]

/-- On a vector orthogonal to `e` the transvection is `E(e, a, q) κ = κ - ⟪κ, a⟫ e`. -/
theorem eichler_apply_of_apply_eq_zero {e a κ : M} (q : R) (hκ : B κ e = 0) :
    eichler B e a q κ = κ - B κ a • e := by
  rw [eichler_apply, hκ, zero_smul, add_zero, mul_zero, zero_smul, sub_zero]

/-- **The fixed vectors orthogonal to `e`.** For `κ ⊥ e` and `e` not a torsion vector,
`E(e, a, q) κ = κ ↔ ⟪κ, a⟫ = 0`. -/
theorem eichler_apply_eq_self_iff [IsDomain R] [Module.IsTorsionFree R M] {e a κ : M} (q : R)
    (he : e ≠ 0) (hκ : B κ e = 0) : eichler B e a q κ = κ ↔ B κ a = 0 := by
  rw [eichler_apply_of_apply_eq_zero B q hκ, sub_eq_self, smul_eq_zero]
  exact or_iff_left he

/-- **The transvection of an even lattice preserves it.** Let `L` be a subgroup of a vector space
over a field of characteristic zero on which the form takes integral values and even values on the
diagonal. For `e, a ∈ L`, the transvection `E(e, a, ⟪a, a⟫/2)` maps `L` into `L`. -/
theorem eichler_mapsTo_of_even {K V : Type*} [Field K] [CharZero K] [AddCommGroup V] [Module K V]
    (B : V →ₗ[K] V →ₗ[K] K) (L : AddSubgroup V)
    (hint : ∀ x ∈ L, ∀ y ∈ L, ∃ n : ℤ, B x y = n) (heven : ∀ x ∈ L, ∃ n : ℤ, B x x = 2 * n)
    {e a : V} (he : e ∈ L) (ha : a ∈ L) :
    Set.MapsTo (eichler B e a (B a a / 2)) L L := by
  intro v hv
  obtain ⟨m, hm⟩ := heven a ha
  obtain ⟨n₁, h₁⟩ := hint v hv e he
  obtain ⟨n₂, h₂⟩ := hint v hv a ha
  have hq : B a a / 2 = (m : K) := by rw [hm]; field_simp
  have hzs : ∀ (n : ℤ) {w : V}, w ∈ L → (n : K) • w ∈ L := fun n w hw => by
    rw [Int.cast_smul_eq_zsmul]; exact L.zsmul_mem hw n
  rw [SetLike.mem_coe, eichler_apply, h₁, h₂, hq, ← Int.cast_mul]
  exact L.sub_mem (L.sub_mem (L.add_mem hv (hzs _ ha)) (hzs _ he)) (hzs _ he)

end BilinearForm

namespace Mukai

open BilinearForm

section CommRing

variable {R N : Type*} [CommRing R] [AddCommGroup N] [Module R N]
variable (b : N →ₗ[R] N →ₗ[R] R)

/-- `⟪v, pt⟫ = -r` for `v = (r, c, s)`. -/
theorem mukaiForm_apply_corankUnit (v : MukaiLattice R N) : mukaiForm b v corankUnit = -v.1 := by
  obtain ⟨r, c, s⟩ := v
  simp [mukaiForm_apply, corankUnit, pairing]

/-- **A class of rank one under the transvection along `pt`.** For `v` of rank one and `x ⊥ v`,
`E(pt, -x, q)(v) = v + x + q pt`. -/
theorem eichler_corankUnit_neg_apply {v x : MukaiLattice R N} (q : R) (hv : v.1 = 1)
    (hx : mukaiForm b v x = 0) :
    eichler (mukaiForm b) corankUnit (-x) q v = v + x + q • corankUnit :=
  eichler_neg_apply_of_apply_eq_neg_one _ q (by rw [mukaiForm_apply_corankUnit, hv]) hx

end CommRing

variable {E : Type*} [AddCommGroup E] [Module ℂ E] (b : E →ₗ[ℂ] E →ₗ[ℂ] ℂ)

/-- **The exponential class under the transvection along `pt`.** For `Ω = exp(β + iω)` and a
class `x` orthogonal to `Ω` with `⟪x, x⟫ = -2t`:
`E(pt, -x, ⟪x, x⟫/2) Ω = Ω - t pt + x`. -/
theorem eichler_corankUnit_expVector (τ : E) {x : MukaiLattice ℂ E} {t : ℂ}
    (hx : mukaiForm b (expVector b τ) x = 0) (ht : mukaiForm b x x = -2 * t) :
    eichler (mukaiForm b) corankUnit (-x) (mukaiForm b x x / 2) (expVector b τ) =
      expVector b τ - t • corankUnit + x := by
  rw [eichler_corankUnit_neg_apply b _ rfl hx, ht,
    show -2 * t / 2 = -t by ring, neg_smul]
  abel

end Mukai
