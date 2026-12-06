/-
Copyright (c) 2026 Chris Dare. All rights reserved.
Released under the MIT license.
-/
import DerivedAlgGeo.CategoryTheory.Triangulated.SphericalTwist.Basic
import DerivedAlgGeo.CategoryTheory.Triangulated.SphericalTwist.Definition
import DerivedAlgGeo.CategoryTheory.Triangulated.StabilityCondition.Symmetry.Autoequivalence.Stability.ClassMap
import K3Twists.LinearAlgebra.BilinearForm.Reflection

/-!
# The twist functor of a spherical object

Let `k` be a field and `C` a `k`-linear triangulated category with bounded, finite-dimensional
graded `Hom` spaces. For an `n`-spherical object `S` the **twist functor** `T_S` comes with the
natural triangle

  `Hom^•(S, E) ⊗ S → E → T_S E → (Hom^•(S, E) ⊗ S)⟦1⟧`,

is an exact autoequivalence of `C`, and sends `S` to `S⟦1 - n⟧`, so `T_S S ≅ S⟦-1⟧` for `n = 2`
(Seidel–Thomas, *Braid group actions on derived categories of coherent sheaves*, Duke Math. J. 108
(2001), arXiv:math/0001043, Proposition 2.10; Huybrechts, *Fourier–Mukai transforms in algebraic
geometry*, Proposition 8.6; for spherical functors, Anno–Logvinenko, *Spherical DG-functors*,
J. Eur. Math. Soc. 19 (2017), arXiv:1309.5035). The last is the evaluation triangle at `S`, whose
first map is the projection `S ⊞ S⟦-n⟧ → S`. `TwistFunctor k C n S` is that package. On classes
the twist is
`[T_S E] = [E] - χ(S, E)[S]`, which is the reflection in the class of `S` once the Euler form is
minus a bilinear form on the class lattice, as the Mukai pairing is on a K3 surface; so for
`n = 2` a twist functor gives an element of the group acting on stability conditions, an
autoequivalence together with an automorphism of the lattice compatible with the class map.

## Main definitions

* `SphericalTwist.TwistFunctor k C n S`: `SphericalTwistData k C S` (the functor `T_S`, the
  natural evaluation triangle, the unit `𝟭 ⟶ T_S` and the class of the copower), a triangulated
  autoequivalence with functor isomorphic to `T_S`, and `T_S S ≅ S⟦1 - n⟧`. The sphericity of `S`
  (`IsSphericalObject`) is a hypothesis of the theorems that use it.
* `TwistFunctor.pow X m`: the power `T_S^m`.
* `TwistFunctor.toAutPair X v B hB`: for `n = 2`, the pair of the autoequivalence and the reflection
  `ρ_{v[S]}` of the class lattice, which acts on stability conditions with class map `v`.

## Main results

* `TwistFunctor.map_functor_eq`, `TwistFunctor.map_inverse_eq`: `T_S` and, for `n = 2`, its inverse
  act on `K₀` by `x ↦ x - χ(S, x)[S]`.
* `TwistFunctor.class_twist`: `[T_S E] = [E] - χ(S, E)[S]`.
* `TwistFunctor.map_twistK₀_eq_reflect`: the action on a class lattice is the reflection.
* `TwistFunctor.smul_Z`: `T_S` acts on stability conditions by precomposing the central charge with
  the reflection.

## Implementation notes

The functor, the triangle and the class of `Hom^•(S, E) ⊗ S` are those of `DerivedAlgGeo`'s
`SphericalTwistData`, whose copower is supplied with its `K₀` class rather than built as a tensor
product; `T_S` is the twist only when the copower and the evaluation are the genuine ones. The
autoequivalence and `T_S S ≅ S⟦1 - n⟧` are fields, quoted from the sources above: Lean does not yet
construct the twist of a dg enhancement as an equivalence. Sphericity is not a field, so that
`K3TwistsTest/TwistFunctorModel.lean` can inhabit the structure with `S = 0` (the identity functor
and the triangles `0 → E → E → 0⟦1⟧`) in every such category; it is a hypothesis where it is used.

The structures of this library that carry a twist through the triangles or counts they use are tied
to this one in `SphericalTwist/Realizes.lean`.

## Tags

spherical object, spherical twist, autoequivalence, Seidel–Thomas, reflection, stability condition
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open CategoryTheory.Triangulated.WeakStabilityCondition.StabilityCondition.GroupAction

universe w v u

namespace CategoryTheory.Triangulated.SphericalTwist

variable (k : Type w) [Field k] (C : Type u) [Category.{v} C] [Preadditive C] [Linear k C]
  [HasZeroObject C] [HasShift C ℤ] [∀ m : ℤ, (shiftFunctor C m).Additive] [Pretriangulated C]
  [HomFiniteBounded k C]

/-- **The twist functor of an `n`-spherical object `S`**: the functor `T_S` with its natural
evaluation triangle `Hom^•(S, E) ⊗ S → E → T_S E → ·⟦1⟧` and its unit `E → T_S E`
(`SphericalTwistData`), as an exact autoequivalence with `T_S S ≅ S⟦1 - n⟧`. The equivalence is
Seidel–Thomas' Proposition 2.10 (arXiv:math/0001043; Huybrechts, *Fourier–Mukai transforms in
algebraic geometry*, Proposition 8.6), and `T_S S ≅ S⟦1 - n⟧` is the evaluation triangle at `S`. -/
structure TwistFunctor (n : ℤ) (S : C) extends SphericalTwistData k C S where
  /-- The exact autoequivalence, with its inverse and the instances of both. -/
  equiv : TriEquiv C
  /-- Its functor is `T_S`. -/
  equivIso : equiv.e.functor ≅ T
  /-- `T_S S ≅ S⟦1 - n⟧`. -/
  twistSelf : T.obj S ≅ S⟦(1 - n : ℤ)⟧

namespace TwistFunctor

variable {k C} {n : ℤ} {S : C} (X : TwistFunctor k C n S)

/-- The power `T_S^m`. -/
def pow : ℕ → C ⥤ C
  | 0 => 𝟭 C
  | m + 1 => pow m ⋙ X.T

@[simp] theorem pow_zero : X.pow 0 = 𝟭 C := rfl

theorem pow_succ (m : ℕ) : X.pow (m + 1) = X.pow m ⋙ X.T := rfl

/-- The unit `E → T_S E` is the second map of the evaluation triangle. -/
theorem triangle_mor₂ (E : C) : (X.triangleFunctor.obj E).mor₂ = X.π.app E := rfl

/-- **The class of `T_S E`**: `[T_S E] = [E] - χ(S, E)[S]`. -/
theorem class_twist (E : C) :
    K₀.of C (X.T.obj E) = K₀.of C E - chiRight k C S (K₀.of C E) • K₀.of C S :=
  X.class_T_eq_sub_chiRight_smul E

section Classes

variable [∀ m : ℤ, (shiftFunctor C m).Linear k]

/-- The autoequivalence acts on `K₀` by `x ↦ x - χ(S, x)[S]`. -/
theorem map_functor_eq : K₀.map X.equiv.e.functor = twistK₀ k C S :=
  (K₀.map_congr X.equivIso).trans X.map_eq_twistK₀

/-- **For `n = 2` the inverse acts on `K₀` by the twist too**, `x ↦ x - χ(S, x)[S]` being an
involution. -/
theorem map_inverse_eq (X : TwistFunctor k C 2 S) (hS : IsSphericalObject k 2 S) :
    K₀.map X.equiv.e.inverse = twistK₀ k C S := by
  have hid : (K₀.map X.equiv.e.inverse).comp (K₀.map X.equiv.e.functor) =
      AddMonoidHom.id (K₀ C) := by
    rw [← K₀.map_comp, K₀.map_congr X.equiv.e.unitIso.symm, K₀.map_id]
  refine AddMonoidHom.ext fun x ↦ ?_
  have hx : K₀.map X.equiv.e.inverse (twistK₀ k C S (twistK₀ k C S x)) = twistK₀ k C S x := by
    have := DFunLike.congr_fun hid (twistK₀ k C S x)
    rwa [AddMonoidHom.coe_comp, Function.comp_apply, X.map_functor_eq] at this
  rwa [twistK₀_twistK₀ k C (chiK₀_of_self_eq_two hS) x] at hx

variable {Λ : Type*} [AddCommGroup Λ]

/-- **On a class lattice the twist is the reflection in the class of `S`.** If the Euler form is
minus a bilinear form `B` on `Λ` along the class map `v`, as the Mukai pairing is on a K3 surface,
then `v(x - χ(S, x)[S]) = ρ_{v[S]}(v x)` with `ρ_s(y) = y + B(y, s) s`. -/
theorem map_twistK₀_eq_reflect (v : K₀ C →+ Λ) (B : LinearMap.BilinForm ℤ Λ)
    (hB : ∀ x, B (v x) (v (K₀.of C S)) = -chiK₀ k C (K₀.of C S) x) (x : K₀ C) :
    v (twistK₀ k C S x) = BilinearForm.reflect B (v (K₀.of C S)) (v x) := by
  rw [twistK₀_apply, BilinearForm.reflect_apply, map_sub, map_zsmul, hB, neg_smul,
    sub_eq_add_neg]

/-- For `n = 2` the class `v[S]` is a root of `B`: `B(v[S], v[S]) = -2`. -/
theorem apply_self_eq_neg_two (hS : IsSphericalObject k 2 S) (v : K₀ C →+ Λ)
    (B : LinearMap.BilinForm ℤ Λ)
    (hB : ∀ x, B (v x) (v (K₀.of C S)) = -chiK₀ k C (K₀.of C S) x) :
    B (v (K₀.of C S)) (v (K₀.of C S)) = -2 := by
  rw [hB, chiK₀_of_self_eq_two hS]

/-- The reflection `ρ_{v[S]}` as an automorphism of the class lattice. -/
def latticeAut (hS : IsSphericalObject k 2 S) (v : K₀ C →+ Λ) (B : LinearMap.BilinForm ℤ Λ)
    (hB : ∀ x, B (v x) (v (K₀.of C S)) = -chiK₀ k C (K₀.of C S) x) : Λ ≃+ Λ :=
  (BilinearForm.reflectEquiv B (v (K₀.of C S)) (apply_self_eq_neg_two hS v B hB)).toAddEquiv

theorem latticeAut_apply (hS : IsSphericalObject k 2 S) (v : K₀ C →+ Λ)
    (B : LinearMap.BilinForm ℤ Λ)
    (hB : ∀ x, B (v x) (v (K₀.of C S)) = -chiK₀ k C (K₀.of C S) x) (y : Λ) :
    latticeAut hS v B hB y = BilinearForm.reflect B (v (K₀.of C S)) y :=
  BilinearForm.reflectEquiv_apply B _ (apply_self_eq_neg_two hS v B hB) y

/-- **The twist acting on stability conditions**: for `n = 2`, the autoequivalence `T_S` with the
reflection `ρ_{v[S]}` of the class lattice, compatible with the class map `v`. -/
def toAutPair (X : TwistFunctor k C 2 S) (hS : IsSphericalObject k 2 S) (v : K₀ C →+ Λ)
    (B : LinearMap.BilinForm ℤ Λ)
    (hB : ∀ x, B (v x) (v (K₀.of C S)) = -chiK₀ k C (K₀.of C S) x) : AutPair v where
  Φ := X.equiv
  lam := latticeAut hS v B hB
  compat x := by
    rw [X.map_inverse_eq hS, latticeAut_apply]
    exact map_twistK₀_eq_reflect v B hB x

/-- `T_S` moves the central charge of a stability condition by the reflection:
`Z_{T_S σ}(y) = Z_σ(ρ_{v[S]} y)`. -/
theorem smul_Z (X : TwistFunctor k C 2 S) (hS : IsSphericalObject k 2 S) (v : K₀ C →+ Λ)
    (B : LinearMap.BilinForm ℤ Λ)
    (hB : ∀ x, B (v x) (v (K₀.of C S)) = -chiK₀ k C (K₀.of C S) x)
    [IsTriangulated C] (σ : StabilityCondition.WithClassMap C v) (y : Λ) :
    (AutPairQuot.mk (X.toAutPair hS v B hB) • σ).Z y =
      σ.Z (BilinearForm.reflect B (v (K₀.of C S)) y) := by
  rw [AutPairQuot.mk_smul_Z]
  exact congrArg σ.Z (latticeAut_apply hS v B hB y)

end Classes

end TwistFunctor

end CategoryTheory.Triangulated.SphericalTwist
