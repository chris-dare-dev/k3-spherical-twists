/-
Copyright (c) 2026 Chris Dare. All rights reserved.
Released under the MIT license.
-/
import Mathlib.RingTheory.GradedAlgebra.Basic

/-!
# Scaling a graded algebra by a character of the grading

Let `A` be an `R`-algebra graded by `𝒜 : ι → Submodule R A` over an additive monoid `ι`, and let
`c : Multiplicative ι →* R` be a character of the grading monoid, so `c(0) = 1` and
`c(i + j) = c(i) c(j)`. Multiplying the homogeneous part of degree `i` by `c(i)` is an algebra map
`GradedAlgebra.scale 𝒜 c : A →ₐ[R] A` (`GradedAlgebra.scale_of_mem`), the composite of the
decomposition `A ≃ ⨁ 𝒜 i` with the algebra map out of the direct sum that scales each summand.

A linear map between graded algebras that preserves degrees commutes with scaling by the same
character (`GradedAlgebra.map_scale`). In the application, `A` is a Hall algebra graded by classes,
the character is `x^α ↦ e^{-u ε ℓZ(α)} x^α`, and the degree-preserving map is the integration map
to a quantum torus: the character respects Hall multiplication and integration.

## Main definitions

* `GradedAlgebra.scale 𝒜 c`: scaling by the character `c`.

## Main results

* `GradedAlgebra.scale_of_mem`: `scale 𝒜 c a = c(i) • a` for `a ∈ 𝒜 i`.
* `GradedAlgebra.scale_mul_scale`: `scale 𝒜 c ∘ scale 𝒜 d = scale 𝒜 (c d)`, and `scale 𝒜 1 = id`.
* `GradedAlgebra.map_scale`: degree-preserving linear maps commute with scaling.
-/

namespace GradedAlgebra

variable {ι R A B : Type*} [DecidableEq ι] [AddMonoid ι] [CommSemiring R] [Semiring A]
  [Algebra R A] (𝒜 : ι → Submodule R A) [GradedAlgebra 𝒜]

private lemma scale_one_aux (c : Multiplicative ι →* R) :
    (c (Multiplicative.ofAdd 0) • (𝒜 0).subtype)
      (@GradedMonoid.GOne.one ι (fun i ↦ ↥(𝒜 i)) _ _) = 1 := by
  change c (Multiplicative.ofAdd 0) • (1 : A) = 1
  rw [ofAdd_zero, map_one, one_smul]

private lemma scale_mul_aux (c : Multiplicative ι →* R) {i j : ι} (ai : (fun i ↦ ↥(𝒜 i)) i)
    (aj : (fun i ↦ ↥(𝒜 i)) j) :
    (c (Multiplicative.ofAdd (i + j)) • (𝒜 (i + j)).subtype)
        (@GradedMonoid.GMul.mul ι (fun i ↦ ↥(𝒜 i)) _ _ i j ai aj) =
      (c (Multiplicative.ofAdd i) • (𝒜 i).subtype) ai *
        (c (Multiplicative.ofAdd j) • (𝒜 j).subtype) aj := by
  change c (Multiplicative.ofAdd (i + j)) • ((ai : A) * aj) =
    (c (Multiplicative.ofAdd i) • (ai : A)) * (c (Multiplicative.ofAdd j) • (aj : A))
  rw [ofAdd_add, map_mul, smul_mul_smul_comm]

/-- **Scaling by a character of the grading.** For `c : Multiplicative ι →* R`, the algebra map
that multiplies the homogeneous part of degree `i` by `c(i)`. -/
noncomputable def scale (c : Multiplicative ι →* R) : A →ₐ[R] A :=
  (DirectSum.toAlgebra R (fun i ↦ 𝒜 i) (fun i ↦ c (Multiplicative.ofAdd i) • (𝒜 i).subtype)
    (scale_one_aux 𝒜 c) (scale_mul_aux 𝒜 c)).comp (DirectSum.decomposeAlgEquiv 𝒜).toAlgHom

variable {𝒜}

/-- On the homogeneous part of degree `i`, scaling is multiplication by `c(i)`. -/
theorem scale_of_mem (c : Multiplicative ι →* R) {i : ι} {a : A} (ha : a ∈ 𝒜 i) :
    scale 𝒜 c a = c (Multiplicative.ofAdd i) • a := by
  have h : (DirectSum.decomposeAlgEquiv 𝒜).toAlgHom a = DirectSum.of (fun i ↦ 𝒜 i) i ⟨a, ha⟩ :=
    DirectSum.decompose_of_mem 𝒜 ha
  rw [scale, AlgHom.comp_apply, h]
  exact DirectSum.toSemiring_of
    (fun i ↦ (c (Multiplicative.ofAdd i) • (𝒜 i).subtype).toAddMonoidHom) (scale_one_aux 𝒜 c)
    (fun ai aj ↦ scale_mul_aux 𝒜 c ai aj) i ⟨a, ha⟩

variable (𝒜) in
/-- Scaling by the trivial character is the identity. -/
theorem scale_one : scale 𝒜 (1 : Multiplicative ι →* R) = AlgHom.id R A := by
  refine AlgHom.ext fun a ↦ ?_
  induction a using DirectSum.Decomposition.inductionOn 𝒜 with
  | zero => simp
  | homogeneous m => simp [scale_of_mem _ m.2]
  | add m m' hm hm' => simp only [map_add, hm, hm']

/-- Scalings compose: `scale 𝒜 c (scale 𝒜 d a) = scale 𝒜 (c * d) a`. -/
theorem scale_mul_scale (c d : Multiplicative ι →* R) (a : A) :
    scale 𝒜 c (scale 𝒜 d a) = scale 𝒜 (c * d) a := by
  induction a using DirectSum.Decomposition.inductionOn 𝒜 with
  | zero => simp
  | homogeneous m =>
    rw [scale_of_mem _ m.2, map_smul, scale_of_mem _ m.2, scale_of_mem _ m.2, smul_smul,
      MonoidHom.mul_apply, mul_comm]
  | add m m' hm hm' => simp only [map_add, hm, hm']

variable [Semiring B] [Algebra R B] {ℬ : ι → Submodule R B} [GradedAlgebra ℬ]

/-- **Degree-preserving maps commute with scaling.** If the linear map `g : A → B` sends each
`𝒜 i` into `ℬ i`, then `g (scale 𝒜 c a) = scale ℬ c (g a)`. -/
theorem map_scale (g : A →ₗ[R] B) (hg : ∀ i, ∀ a ∈ 𝒜 i, g a ∈ ℬ i)
    (c : Multiplicative ι →* R) (a : A) : g (scale 𝒜 c a) = scale ℬ c (g a) := by
  induction a using DirectSum.Decomposition.inductionOn 𝒜 with
  | zero => simp
  | homogeneous m =>
    rw [scale_of_mem _ m.2, map_smul, scale_of_mem _ (hg _ _ m.2)]
  | add m m' hm hm' => simp only [map_add, hm, hm']

end GradedAlgebra
