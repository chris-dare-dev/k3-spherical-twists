/-
Copyright (c) 2026 Chris Dare. All rights reserved.
Released under the MIT license.
-/
import K3Twists.CategoryTheory.Triangulated.StabilityCondition.Mass.TwistLadder
import K3Twists.Combinatorics.DT.FrozenFlag

/-!
# The mass increment `4q` of a curvilinear scheme per full meridian

Let `C ⊂ X` be a smooth rational `(-2)`-curve on a K3 surface, `A = 𝒪_C(-1)` its spherical curve
sheaf, and `Z` a curvilinear scheme of length `m` at a point, with algebra `R = k[s]/(s^m)` and
`v ∈ R` the image of a local equation of `C`. The contact order `q = dim_k R/(v)`
(`Polynomial.Truncated.contactOrder`) is the length of `Z ∩ C`.

The Cartier resolution of `C` computes `RHom(A, 𝒪_Z)` by multiplication by `v` on `R`, after a
local trivialization of the line bundle: `Ext⁰(A, 𝒪_Z) = ker(v·)` and `Ext¹(A, 𝒪_Z) = R/(v)`, and
there is no other cohomology. Both have dimension `q`
(`Polynomial.Truncated.finrank_ker_mulLeft`). The endomorphism algebra of `A` is formal,
`k[δ]/(δ²)` with `δ` of degree two, and a higher operation of a minimal module structure on two
consecutive degrees would raise the degree by at least two, so the module `RHom(A, 𝒪_Z)` is `q`
copies of the augmentation in each of the two degrees. So the cone of the full meridian
`𝒪_Z → T_A² 𝒪_Z` is a sum of `2q` ladders of two cells, one for each dimension of
`Ext⁰ ⊕ Ext¹` (Bapat–Deopurkar–Licata, *Spherical objects and stability conditions on 2-CY quiver
categories*, arXiv:2011.07908, §4; Lemma 4.11 for the ladder shape).

`PreStabilityCondition.WithClassMap.ContactLadderHypotheses σ f v` is a twist ladder
(`PreStabilityCondition.WithClassMap.TwistLadderHypotheses`) on `f : 𝒪_Z → T_A² 𝒪_Z` with two
fields: `N_eq`, the number of ladders is `dim ker(v·) + dim R/(v)`, and `k_eq`, each ladder has
two cells. The count of ladders by the two Ext groups and the formality argument come from an
argument that has been reviewed by AI only, with no published proof and no human review. Then:

* there are `2q` ladders (`ContactLadderHypotheses.N_eq_two_mul`), and the cone has mass `4q a`
  (`ContactLadderHypotheses.mass_cone_eq`);
* **the increment per full meridian** (`ContactLadderHypotheses.mass_eq_add`): when the ladders
  start at most at a lower phase bound of `𝒪_Z`, as for finite-length sheaves at the point phase on
  geometric stability paths, `m(T_A² 𝒪_Z) = m(𝒪_Z) + 4q · m(A)`;
* **the frozen flags give that integer** (`ContactLadderHypotheses.mass_eq_add_of_frozenFlags`):
  with the frozen coefficients `c_j` of `Polynomial.Truncated.FrozenFlagHypotheses`,
  `m(T_A² 𝒪_Z) = m(𝒪_Z) + 4 (∑_j c_j) · m(A)`.

For the two length-two schemes `(u², v)` and `(u, v²)` on a curve `C = (v)`, with the same point,
length and abstract algebra, the increments are `8 m(A)` and `4 m(A)`.

## Real objects

Mathlib has no twist functors, so `ContactLadderHypotheses` has no instance from real objects, as
for `TwistLadderHypotheses`: the missing input is the 2-Calabi–Yau category `D^b(X)` of a K3
surface with its spherical twists and stability conditions. The contact order is computed in the
algebra of the scheme, not assumed. `K3TwistsTest/FramedFieldsModel.lean` builds the consistency
model at a unit `v` (a scheme off the curve, `q = 0`) on the empty ladder.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated Module

universe u v u'

namespace CategoryTheory.Triangulated.PreStabilityCondition.WithClassMap

variable {C : Type u} [Category.{v} C] [HasZeroObject C] [HasShift C ℤ]
  [Preadditive C] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]
  {Λ : Type u'} [AddCommGroup Λ] {v : K₀ C →+ Λ} (σ : WithClassMap C v)

/-- **The full meridian of a curve sheaf on a curvilinear scheme.** A twist ladder on
`f : 𝒪_Z → T_A² 𝒪_Z` with one two-cell ladder for each dimension of `Ext⁰(A, 𝒪_Z) = ker(w·)` and
of `Ext¹(A, 𝒪_Z) = R/(w)`, where `w` is the image of a local equation of the curve in the algebra
`R = K[s]/(s^m)` of `Z`. See the module docstring for the source of the fields. -/
structure ContactLadderHypotheses {E F : C} (f : E ⟶ F) {K : Type*} [Field K] {m : ℕ}
    (w : Polynomial.Truncated K m) extends σ.TwistLadderHypotheses f where
  /-- **One ladder for each dimension of `Ext⁰ ⊕ Ext¹`**: `RHom(A, 𝒪_Z)` is multiplication by `w`
  on `R`, a formal module over `Ext*(A, A)`. **Reviewed by AI only: no published proof and no
  human review.** -/
  N_eq : N = finrank K (LinearMap.ker (LinearMap.mulLeft K w)) +
    Polynomial.Truncated.contactOrder w
  /-- **Each ladder has two cells**, one for each of the two twists of the full meridian. -/
  k_eq : k = 2

namespace ContactLadderHypotheses

variable {σ} {E F : C} {f : E ⟶ F} {K : Type*} [Field K] {m : ℕ}
  {w : Polynomial.Truncated K m} (T : σ.ContactLadderHypotheses f w)

/-- **There are `2q` ladders.** Uses the field `N_eq`. -/
theorem N_eq_two_mul : T.N = 2 * Polynomial.Truncated.contactOrder w := by
  rw [T.N_eq, Polynomial.Truncated.finrank_ker_mulLeft]
  ring

variable [IsTriangulated C]

/-- **The cone has mass `4q a`.** Uses the fields `N_eq` and `k_eq`. -/
theorem mass_cone_eq : σ.mass T.cone = 4 * Polynomial.Truncated.contactOrder w * T.a := by
  rw [T.mass_cone, T.N_eq_two_mul, T.k_eq]
  push_cast
  ring

/-- **The increment `4q` per full meridian.** If the ladders start at most at a lower phase bound
`s` of `E = 𝒪_Z`, then `m(T_A² 𝒪_Z) = m(𝒪_Z) + 4q a`. Uses the fields `N_eq`, `k_eq` and the
ladder field `TwistLadderHypotheses.iso`. -/
theorem mass_eq_add {s : ℝ} (hE : σ.slicing.geProp C s E) (hψ : ∀ c, T.ψ c ≤ s) :
    σ.mass F = σ.mass E + 4 * Polynomial.Truncated.contactOrder w * T.a := by
  rw [T.zero_loss hE hψ, T.N_eq_two_mul, T.k_eq]
  push_cast
  ring

/-- **The frozen flags give the integer of the increment**:
`m(T_A² 𝒪_Z) = m(𝒪_Z) + 4 (∑_{j=1}^m c_j) a`. Uses the fields of `ContactLadderHypotheses`, the
ladder field `TwistLadderHypotheses.iso`, and the fields `eulerFibre_eq` and `weight_eq` of
`Polynomial.Truncated.FrozenFlagHypotheses`. -/
theorem mass_eq_add_of_frozenFlags (Φ : Polynomial.Truncated.FrozenFlagHypotheses w) {s : ℝ}
    (hE : σ.slicing.geProp C s E) (hψ : ∀ c, T.ψ c ≤ s) :
    σ.mass F = σ.mass E + 4 * (∑ j ∈ Finset.Icc 1 m, Φ.coeff j : ℤ) * T.a := by
  rw [T.mass_eq_add hE hψ, Φ.sum_coeff]
  push_cast
  ring

end ContactLadderHypotheses

end CategoryTheory.Triangulated.PreStabilityCondition.WithClassMap
