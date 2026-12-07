/-
Copyright (c) 2026 Chris Dare. All rights reserved.
Released under the MIT license.
-/
import K3Twists.RepresentationTheory.Quiver.Kronecker.Preprojective
import K3Twists.Combinatorics.Quiver.Kronecker.RootReflection

/-!
# The reflection at vertex zero of a preprojective representation

Let `M` be a representation of the doubled Kronecker quiver with a finite arrow set `ι`
(`A_i : V₀ → V₁`, `B_i : V₁ → V₀`) satisfying the preprojective relations. Write
`out : V₁^ι → V₀`, `(w_i) ↦ ∑ B_i w_i`, and `inc : V₀ → V₁^ι`, `x ↦ (A_i x)_i`; the relation
`∑ B_i A_i = 0` says `out ∘ inc = 0`.

* `DoubledRep.reflect₀ M`: the **reflection at vertex zero**. It replaces `V₀` by the kernel
  `K = ker out` and keeps `V₁`; the new arrows are the coordinate projections `A'_i : K → V₁`
  and `B'_i = inc ∘ B_i : V₁ → K`.
* `DoubledRep.isPreprojective_reflect₀`: the reflection again satisfies the preprojective
  relations.
* `DoubledRep.finrank_reflect₀`: **when `out` is surjective**, which for a representation of
  the preprojective algebra says that it has no quotient isomorphic to the simple module at
  vertex zero, the new dimension vector is `(g d₁ - d₀, d₁) = s₀(d)` with `g = |ι|`
  (`Quiver.Kronecker.reflect₀`).

This is the reflection functor of Baumann–Kamnitzer–Tingley (Affine Mirković–Vilonen polytopes,
Section 5.1) on objects, with the signs of the relations absorbed into the choice of `B`.
Its exactness on the subcategories of modules without the simple quotient, and its effect on
Harder–Narasimhan filtrations (their Theorem 5.17), are not formalized here.

## Tags

preprojective algebra, reflection functor, Kronecker quiver, dimension vector
-/

namespace Quiver.Kronecker.DoubledRep

open Module

variable {k : Type*} [Field k] {ι : Type*} [Fintype ι] {V₀ V₁ : Type*} [AddCommGroup V₀]
  [Module k V₀] [AddCommGroup V₁] [Module k V₁]

/-- `out : V₁^ι → V₀`, `(w_i) ↦ ∑ B_i w_i`. -/
def reflOut (M : DoubledRep k ι V₀ V₁) : (ι → V₁) →ₗ[k] V₀ :=
  ∑ i, M.B i ∘ₗ LinearMap.proj i

/-- `inc : V₀ → V₁^ι`, `x ↦ (A_i x)_i`. -/
def reflIn (M : DoubledRep k ι V₀ V₁) : V₀ →ₗ[k] (ι → V₁) :=
  LinearMap.pi fun i ↦ M.A i

@[simp] lemma reflOut_apply (M : DoubledRep k ι V₀ V₁) (w : ι → V₁) :
    M.reflOut w = ∑ i, M.B i (w i) := by
  simp [reflOut, LinearMap.sum_apply]

omit [Fintype ι] in
@[simp] lemma reflIn_apply (M : DoubledRep k ι V₀ V₁) (x : V₀) (i : ι) :
    M.reflIn x i = M.A i x := rfl

/-- The relation `∑ B_i A_i = 0` is `out ∘ inc = 0`. -/
lemma reflOut_reflIn (M : DoubledRep k ι V₀ V₁) (hM : M.IsPreprojective) (x : V₀) :
    M.reflOut (M.reflIn x) = 0 := by
  have := congrArg (fun f : V₀ →ₗ[k] V₀ ↦ f x) hM.1
  simpa [LinearMap.sum_apply] using this

/-- The new space at vertex zero, `ker out`. -/
abbrev ReflSpace (M : DoubledRep k ι V₀ V₁) := LinearMap.ker M.reflOut

/-- **The reflection at vertex zero** of a preprojective representation: the space `ker out` at
vertex zero, the coordinate projections as the arrows `0 → 1`, and `inc ∘ B_i` as the arrows
`1 → 0`. -/
def reflect₀ (M : DoubledRep k ι V₀ V₁) (hM : M.IsPreprojective) :
    DoubledRep k ι M.ReflSpace V₁ where
  A i := LinearMap.proj i ∘ₗ M.ReflSpace.subtype
  B i := LinearMap.codRestrict M.ReflSpace (M.reflIn ∘ₗ M.B i) fun w ↦
    M.reflOut_reflIn hM (M.B i w)

@[simp] lemma reflect₀_A_apply (M : DoubledRep k ι V₀ V₁) (hM : M.IsPreprojective) (i : ι)
    (x : M.ReflSpace) : (M.reflect₀ hM).A i x = (x : ι → V₁) i := rfl

@[simp] lemma reflect₀_B_apply (M : DoubledRep k ι V₀ V₁) (hM : M.IsPreprojective) (i : ι)
    (w : V₁) : ((M.reflect₀ hM).B i w : ι → V₁) = M.reflIn (M.B i w) := rfl

/-- **The reflection is again preprojective.** -/
theorem isPreprojective_reflect₀ (M : DoubledRep k ι V₀ V₁) (hM : M.IsPreprojective) :
    (M.reflect₀ hM).IsPreprojective := by
  constructor
  · ext x j
    simp only [LinearMap.zero_apply, ZeroMemClass.coe_zero, Pi.zero_apply]
    rw [LinearMap.sum_apply]
    have hx : M.reflOut (x : ι → V₁) = 0 := x.2
    rw [reflOut_apply] at hx
    have : ((∑ i, (M.reflect₀ hM).B i ((M.reflect₀ hM).A i x) : M.ReflSpace) : ι → V₁) j =
        M.A j (∑ i, M.B i ((x : ι → V₁) i)) := by
      rw [Submodule.coe_sum, Finset.sum_apply, map_sum]
      rfl
    simpa [hx] using this
  · ext w
    simp only [LinearMap.zero_apply]
    rw [LinearMap.sum_apply]
    have := congrArg (fun f : V₁ →ₗ[k] V₁ ↦ f w) hM.2
    simpa [LinearMap.sum_apply] using this

/-- **The dimension vector of the reflection.** If `out` is surjective (no quotient of `M` is
the simple module at vertex zero) and `V₁` is finite-dimensional, the space at vertex zero
of the reflection has dimension `g d₁ - d₀`, `g = |ι|`: the dimension vector is `s₀(d)`. -/
theorem finrank_reflect₀ [FiniteDimensional k V₁]
    (M : DoubledRep k ι V₀ V₁) (hsurj : Function.Surjective M.reflOut) :
    (finrank k M.ReflSpace : ℤ) = Fintype.card ι * finrank k V₁ - finrank k V₀ := by
  have h := LinearMap.finrank_range_add_finrank_ker M.reflOut
  rw [LinearMap.range_eq_top.2 hsurj, finrank_top, Module.finrank_pi_fintype] at h
  simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul] at h
  have h' : ((finrank k V₀ : ℤ) + finrank k M.ReflSpace) = Fintype.card ι * finrank k V₁ := by
    exact_mod_cast h
  linarith

/-- The dimension vector of the reflection, as the simple reflection `s₀` of the root lattice. -/
theorem dimVec_reflect₀ [FiniteDimensional k V₁]
    (M : DoubledRep k ι V₀ V₁) (hsurj : Function.Surjective M.reflOut) :
    ((finrank k M.ReflSpace : ℤ), (finrank k V₁ : ℤ)) =
      Quiver.Kronecker.reflect₀ (Fintype.card ι) (finrank k V₀, finrank k V₁) := by
  simp only [Quiver.Kronecker.reflect₀, finrank_reflect₀ M hsurj]

end Quiver.Kronecker.DoubledRep
