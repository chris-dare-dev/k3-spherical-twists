/-
Copyright (c) 2026 Chris Dare. All rights reserved.
Released under the MIT license.
-/
import K3Twists.AlgebraicGeometry.Surface.K3.PicardRankOne.CentralCharge
import K3Twists.CategoryTheory.Triangulated.StabilityCondition.Mass.TwistPowers

/-!
# The powers of the twist by the structure sheaf at the opening point

On a K3 surface `X` with `Pic X = ℤH` and `H² = 2` (a double plane), let `B = 𝒪_X`, `S = 𝒪_X[1]`,
`P = 𝒪_x` a skyscraper sheaf and `T = T_B` the twist. At the geometric stability condition over
`z₀ = (1 + 4i)/3` the central charges are `Z(𝒪_x) = -1` and `Z(S) = -2/3 + 8i/9`, with
`|Z(S)| = 10/9` (`AlgebraicGeometry.K3.PicardRankOne.opening_norm_S`). If `𝒪_x` is semistable of
phase `1` and `S` of a phase `ψ` with `0 < ψ < 1`, the theorems on powers of a twist give:

* `T 𝒪_x` has the HN factors `𝒪_x`, `S` (`AlgebraicGeometry.K3.PicardRankOne.opening_hn_twist`);
* `T 𝒪_x` and `T⁻¹ 𝒪_x` have the same charge `Z(𝒪_x) + Z(S)`, so their mass polygons end at the
  same point (`AlgebraicGeometry.K3.PicardRankOne.opening_charge_twist_eq_inverse`);
* `m(T^{n+1} 𝒪_x) = 1 + 10(n + 1)/9` (`AlgebraicGeometry.K3.PicardRankOne.opening_mass_twist_pow`);
* if moreover `T⁻¹ 𝒪_x` is semistable, `m(T^{-(n+1)} 𝒪_x) = 7/9 + 10(n + 1)/9`
  (`AlgebraicGeometry.K3.PicardRankOne.opening_mass_inverse_pow`), and the difference is `2/9`.

The HN factors of all the powers are those of
`CategoryTheory.Triangulated.SphericalTwist.TwistFunctor.exists_hnFiltration_pow` and
`CategoryTheory.Triangulated.SphericalTwist.TwistFunctor.exists_hnFiltration_powInv`.

The semistability of `𝒪_x` and `S` at this point, and the stability of `T⁻¹ 𝒪_x`, are hypotheses:
they are what the visibility theorem for the geometric stability conditions of Bayer–Bridgeland
(arXiv:1310.8266) gives at this point, which Lean does not derive. The category is any
triangulated category with a twist functor and a stability condition with these charges; no K3
surface is constructed.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated Complex
open CategoryTheory.Triangulated CategoryTheory.Triangulated.SphericalTwist

universe w u v u'

namespace AlgebraicGeometry.K3.PicardRankOne

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [HasZeroObject C] [HasShift C ℤ] [∀ m : ℤ, (shiftFunctor C m).Additive] [Pretriangulated C]
  [HomFiniteBounded k C] [IsTriangulated C]
  {B P : C} (X : TwistFunctor k C 2 B) (e : X.copower.obj P ≅ B)
  {Λ : Type u'} [AddCommGroup Λ] {v : K₀ C →+ Λ} (σ : PreStabilityCondition.WithClassMap C v)
  {ψ : ℝ} (hP : σ.slicing.P 1 P) (hS : σ.slicing.P ψ (B⟦(1 : ℤ)⟧)) (hψ₀ : 0 < ψ) (hψ₁ : ψ < 1)
  (hZP : σ.charge P = charge 1 ζ MukaiVector.point)
  (hZS : σ.charge (B⟦(1 : ℤ)⟧) = charge 1 ζ classS)

include e

omit [IsTriangulated C] in
/-- **The two polygons end at the same point**: `Z(T 𝒪_x) = Z(T⁻¹ 𝒪_x) = Z(𝒪_x) + Z(S)`. -/
theorem opening_charge_twist_eq_inverse :
    σ.charge (X.T.obj P) = σ.charge P + σ.charge (B⟦(1 : ℤ)⟧) ∧
      σ.charge (X.equiv.e.inverse.obj P) = σ.charge P + σ.charge (B⟦(1 : ℤ)⟧) :=
  ⟨X.charge_twist e σ, (X.charge_inverse e σ).trans (add_comm _ _)⟩

include hP hS hψ₁

/-- **The HN factors of `T 𝒪_x`** at the opening point are `𝒪_x` and `S`, at the phases `1`
and `ψ`. -/
theorem opening_hn_twist :
    ∃ (F : HNFiltration C σ.slicing.P (X.T.obj P)) (hn : F.n = 2),
      F.φ ⟨0, by omega⟩ = 1 ∧ Nonempty (F.factor ⟨0, by omega⟩ ≅ P) ∧
        F.φ ⟨1, by omega⟩ = ψ ∧ Nonempty (F.factor ⟨1, by omega⟩ ≅ B⟦(1 : ℤ)⟧) :=
  X.exists_hnFiltration_twist_of_lt e σ hP hS hψ₁

include hψ₀ hZP hZS

/-- **The masses of the positive powers at the opening point**:
`m(T^{n+1} 𝒪_x) = 1 + 10(n + 1)/9`. -/
theorem opening_mass_twist_pow (n : ℕ) :
    σ.mass ((X.pow (n + 1)).obj P) = 1 + 10 * ((n + 1 : ℕ) : ℝ) / 9 := by
  rw [X.mass_pow e σ hP hS (by linarith) n, X.mass_twist_of_le e σ hP hS hψ₁.le, hZP, hZS]
  have := opening_mass_Tpow (n + 1)
  push_cast at this ⊢
  linarith

omit hψ₁ in
/-- **The masses of the negative powers at the opening point**: if `T⁻¹ 𝒪_x` is semistable,
`m(T^{-(n+1)} 𝒪_x) = 7/9 + 10(n + 1)/9`. -/
theorem opening_mass_inverse_pow {φ' : ℝ} (hinv : σ.slicing.P φ' (X.equiv.e.inverse.obj P))
    (n : ℕ) : σ.mass ((X.powInv (n + 1)).obj P) = 7 / 9 + 10 * ((n + 1 : ℕ) : ℝ) / 9 := by
  rw [X.mass_powInv e σ hP hS (by linarith) n, σ.mass_eq_norm_charge_of_semistable hinv,
    X.charge_inverse e σ, hZP, hZS, add_comm (charge 1 ζ classS),
    show ((n : ℕ) : ℝ) = (((n + 1 : ℕ) : ℝ) - 1) by push_cast; ring, opening_mass_Tinv_pow]

/-- **The difference `2/9`**: `m(T^{n+1} 𝒪_x) - m(T^{-(n+1)} 𝒪_x) = 2/9` when `T⁻¹ 𝒪_x` is
semistable. -/
theorem opening_mass_twist_pow_sub_inverse_pow {φ' : ℝ}
    (hinv : σ.slicing.P φ' (X.equiv.e.inverse.obj P)) (n : ℕ) :
    σ.mass ((X.pow (n + 1)).obj P) - σ.mass ((X.powInv (n + 1)).obj P) = 2 / 9 := by
  rw [opening_mass_twist_pow X e σ hP hS hψ₀ hψ₁ hZP hZS,
    opening_mass_inverse_pow X e σ hP hS hψ₀ hZP hZS hinv]
  ring

end AlgebraicGeometry.K3.PicardRankOne
