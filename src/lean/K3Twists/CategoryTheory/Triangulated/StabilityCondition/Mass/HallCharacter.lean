/-
Copyright (c) 2026 Chris Dare. All rights reserved.
Released under the MIT license.
-/
import K3Twists.RingTheory.GradedAlgebra.Scaling
import K3Twists.CategoryTheory.Triangulated.StabilityCondition.Mass.Directional

/-!
# The Hall character on a one-sign sector

Let `ℬ` be a finite marked wall block, a finite-length category of semistable objects of one
wall phase with a stability function `Z`, and `H` its Hall algebra modulo the terms of length
greater than `N`, graded by classes. For each ray `ℓ` of charges and each weight `w` on classes put

  `S_ℓ(w) = 1 + Σ_{Z(v) ∈ ℓ} w(v) 1_{ss,v}`,

with `1_{ss,v}` the function of the semistable objects of class `v` of length at most `N`. The
product of the `S_ℓ(w)` in decreasing phase, evaluated at an object `E` of length at most `N`, is
the product of the weights of the classes of the HN factors of `E`: the Hall product integrates
over flags of `E`, and only the HN flag has semistable quotients of decreasing phases. This is the
field `HallEvaluationHypotheses.ev_prod`. With the weight `w(v) = e^{-u|ℓZ(v)|}` for a real linear
form `ℓ`, the value is `e^{-u ν_ℓ(E)}`, with `ν_ℓ(E) = Σ_j |ℓZ(E_j)|` the directional profile over
the HN factors (`HallEvaluationHypotheses.ev_stokesProduct_exp`,
`PreStabilityCondition.WithClassMap.ev_stokesProduct_directional`); with `w(v) = e^{-u|Z(v)|}` it is
`e^{-u m(E)}`, and differentiating at `u = 0` gives the mass.

**One-sign sectors.** If `ℓZ` has the weak sign `ε` on every class of the block, the weight is the
character `x^v ↦ e^{-uεℓZ(v)} x^v` of the grading (`HallEvaluationHypotheses.sectorCharacter`),
which respects Hall multiplication (`GradedAlgebra.scale`). So the weighted product is the
character applied to the unweighted one (`HallEvaluationHypotheses.stokesProduct_eq_scale`), and
every degree-preserving linear map, such as the integration map to a quantum torus, carries it to
the character applied to the image of the unweighted product
(`HallEvaluationHypotheses.map_stokesProduct_eq_scale`). On an object whose HN classes are all in
the sector the value is the character evaluated on the class of the object
(`HallEvaluationHypotheses.ev_stokesProduct_of_sector`).

**Opposite signs.** Across opposite signs no function of the class recovers `ν_ℓ`. If `E` is
semistable and `X` has the same class with two HN factors on which `ℓZ` has opposite strict signs,
then `ν_ℓ(E) = |ℓZ(E)| < ν_ℓ(X)` (`directional_lt_of_classOf_eq`), so `ν_ℓ` is not a function of
the class (`not_exists_directional_eq_comp_classOf`). This is the case of a nonsplit extension `E`
of `B` by `A`, stable on the side `φ(A) < φ(B)`, and the split object `A ⊕ B`.

## Real objects

Hall algebras are not in Mathlib, so `HallEvaluationHypotheses` has no instance from the wall
blocks of a K3 surface: the missing input is the Hall algebra of a finite marked wall block, and
the block itself, a category of nilpotent modules over a preprojective algebra inside the
2-Calabi–Yau category `D^b(X)`. `K3TwistsTest/HallCharacterModel.lean` builds the Euler
characteristic Hall algebra of a semisimple block with one simple object as a model.

## Main definitions

* `HallEvaluationHypotheses 𝒜 Obj`: the evaluation of weighted HN products.
* `HallEvaluationHypotheses.stokesProduct w`: the product of the `S_ℓ(w)` in decreasing phase.
* `HallEvaluationHypotheses.sectorCharacter χ ε u`: the character `v ↦ e^{-uεχ(v)}`.

## References

* M. Reineke, *The Harder-Narasimhan system in quantum groups and cohomology of quiver moduli*,
  arXiv:math/0204059, Lemma 4.7 and Proposition 4.8.
* T. Bridgeland, V. Toledano Laredo, *Stability conditions and Stokes factors*, arXiv:0801.3974,
  §6.6.
-/

noncomputable section

open Real

/-! ### The weighted HN product -/

/-- **The inputs of the Hall evaluation** of a finite marked wall block. `H` is its Hall algebra
modulo the terms of length greater than `N`, graded by classes through `𝒜`, `Obj` stands for its
objects of length at most `N`, `ss v ∈ 𝒜 v` for the function of the semistable objects of class
`v`, and `rays` for the rays of charges in decreasing phase, each with the finitely many classes of
length at most `N` on it. -/
structure HallEvaluationHypotheses {Λ H : Type*} [AddCommGroup Λ] [Ring H] [Algebra ℝ H]
    (𝒜 : Λ → Submodule ℝ H) (Obj : Type*) where
  /-- The value at an object of a function in the Hall algebra. -/
  ev : Obj → H →ₗ[ℝ] ℝ
  /-- The function `1_{ss,v}` of the semistable objects of class `v`. -/
  ss : Λ → H
  /-- `1_{ss,v}` has degree `v`. -/
  ss_mem : ∀ v, ss v ∈ 𝒜 v
  /-- The rays in decreasing phase, each with its classes. -/
  rays : List (Finset Λ)
  /-- The classes of the HN factors of an object, in decreasing phase. -/
  hnClasses : Obj → List Λ
  /-- **The weighted HN product.** For every weight `w` on classes, the product in decreasing phase
  of the `S_ℓ(w) = 1 + Σ_{v ∈ ℓ} w(v) 1_{ss,v}`, evaluated at `E`, is the product of the weights
  of the classes of the HN factors of `E`: the Hall product integrates over the flags of `E`, and
  the flags with semistable quotients of decreasing phases, merging equal phases, are the HN flag
  alone, of Euler characteristic one.

  For the unweighted products this is the Harder–Narasimhan recursion in the Hall algebra
  (Reineke, arXiv:math/0204059, Lemma 4.7 and Proposition 4.8, for quiver representations, with
  the first factor recording the subobject and the phases decreasing). The weighted evaluation on a
  specified object has no published proof and no human review. -/
  ev_prod : ∀ (w : Λ → ℝ) (E : Obj),
    ev E ((rays.map fun ℓ ↦ 1 + ∑ v ∈ ℓ, w v • ss v).prod) = ((hnClasses E).map w).prod

namespace HallEvaluationHypotheses

variable {Λ H : Type*} [AddCommGroup Λ] [Ring H] [Algebra ℝ H] {𝒜 : Λ → Submodule ℝ H}
  {Obj : Type*} (I : HallEvaluationHypotheses 𝒜 Obj)

/-- The product `∏_ℓ S_ℓ(w)` in decreasing phase, for a weight `w` on classes. -/
def stokesProduct (w : Λ → ℝ) : H :=
  (I.rays.map fun ℓ ↦ 1 + ∑ v ∈ ℓ, w v • I.ss v).prod

omit [AddCommGroup Λ] in
/-- A product of exponentials over a list is the exponential of the sum. -/
private lemma prod_map_exp (u : ℝ) (w : Λ → ℝ) (l : List Λ) :
    (l.map fun v ↦ exp (-(u * w v))).prod = exp (-(u * (l.map w).sum)) := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.map_cons, List.prod_cons, ih, List.map_cons, List.sum_cons, ← exp_add]
    ring_nf

/-- **The value of the decorated product**: with the weight `e^{-u w(v)}`, the product evaluated
at `E` is `e^{-u Σ_j w(v_j)}` over the classes `v_j` of the HN factors of `E`. -/
theorem ev_stokesProduct_exp (u : ℝ) (w : Λ → ℝ) (E : Obj) :
    I.ev E (I.stokesProduct fun v ↦ exp (-(u * w v))) =
      exp (-(u * ((I.hnClasses E).map w).sum)) := by
  rw [stokesProduct, I.ev_prod, prod_map_exp]

/-- **The sector character** `v ↦ e^{-uεχ(v)}` of the grading, for an additive `χ`: a monoid map
from `Multiplicative Λ`. -/
def sectorCharacter (χ : Λ →+ ℝ) (ε u : ℝ) : Multiplicative Λ →* ℝ where
  toFun v := exp (-(u * (ε * χ (Multiplicative.toAdd v))))
  map_one' := by simp
  map_mul' a b := by
    rw [toAdd_mul, map_add, ← exp_add]
    ring_nf

@[simp]
lemma sectorCharacter_ofAdd (χ : Λ →+ ℝ) (ε u : ℝ) (v : Λ) :
    sectorCharacter χ ε u (Multiplicative.ofAdd v) = exp (-(u * (ε * χ v))) := rfl

variable [DecidableEq Λ] [GradedAlgebra 𝒜]

/-- **The weighted product on a one-sign sector is the character of the unweighted one.** If
`|χ(v)| = ε χ(v)` on every class of every ray, then `∏_ℓ S_ℓ(e^{-u|χ|})` is the sector character
applied to `∏_ℓ S_ℓ(1)`. -/
theorem stokesProduct_eq_scale (χ : Λ →+ ℝ) {ε : ℝ} (u : ℝ)
    (hsign : ∀ ℓ ∈ I.rays, ∀ v ∈ ℓ, |χ v| = ε * χ v) :
    I.stokesProduct (fun v ↦ exp (-(u * |χ v|))) =
      GradedAlgebra.scale 𝒜 (sectorCharacter χ ε u) (I.stokesProduct fun _ ↦ 1) := by
  rw [stokesProduct, stokesProduct, map_list_prod, List.map_map]
  congr 1
  refine List.map_congr_left fun ℓ hℓ ↦ ?_
  simp only [Function.comp_apply, one_smul, map_add, map_one, map_sum,
    GradedAlgebra.scale_of_mem _ (I.ss_mem _), sectorCharacter_ofAdd]
  refine congrArg _ (Finset.sum_congr rfl fun v hv ↦ ?_)
  rw [hsign ℓ hℓ v hv]

/-- **Integration on a one-sign sector.** A linear map preserving degrees, such as the integration
map to a quantum torus, carries the weighted product to the sector character applied to the image
of the unweighted product. -/
theorem map_stokesProduct_eq_scale {T : Type*} [Ring T] [Algebra ℝ T] {ℬ : Λ → Submodule ℝ T}
    [GradedAlgebra ℬ] (g : H →ₗ[ℝ] T) (hg : ∀ i, ∀ a ∈ 𝒜 i, g a ∈ ℬ i) (χ : Λ →+ ℝ) {ε : ℝ}
    (u : ℝ) (hsign : ∀ ℓ ∈ I.rays, ∀ v ∈ ℓ, |χ v| = ε * χ v) :
    g (I.stokesProduct fun v ↦ exp (-(u * |χ v|))) =
      GradedAlgebra.scale ℬ (sectorCharacter χ ε u) (g (I.stokesProduct fun _ ↦ 1)) := by
  rw [I.stokesProduct_eq_scale χ u hsign, GradedAlgebra.map_scale g hg]

omit [DecidableEq Λ] [GradedAlgebra 𝒜] in
/-- **The evaluation on a one-sign sector.** If `|χ(v_j)| = ε χ(v_j)` on the classes of the HN
factors of `E`, the weighted product evaluated at `E` is the sector character on the sum of those
classes: `e^{-u Σ_j |χ(v_j)|} = e^{-uεχ(Σ_j v_j)}`. -/
theorem ev_stokesProduct_of_sector (χ : Λ →+ ℝ) {ε : ℝ} (u : ℝ) (E : Obj)
    (hE : ∀ v ∈ I.hnClasses E, |χ v| = ε * χ v) :
    I.ev E (I.stokesProduct fun v ↦ exp (-(u * |χ v|))) =
      sectorCharacter χ ε u (Multiplicative.ofAdd (I.hnClasses E).sum) := by
  rw [I.ev_stokesProduct_exp u (fun v ↦ |χ v|), sectorCharacter_ofAdd, map_list_sum,
    List.map_congr_left hE, List.sum_map_mul_left]

end HallEvaluationHypotheses

/-! ### Directional profiles -/

namespace CategoryTheory.Triangulated

universe u v u'

variable {C : Type u} [Category.{v} C] [Limits.HasZeroObject C] [HasShift C ℤ]
  [Preadditive C] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]
variable {Λ : Type u'} [AddCommGroup Λ] {v : K₀ C →+ Λ}

namespace PreStabilityCondition.WithClassMap

variable (σ : WithClassMap C v)

/-- **The Hall evaluation of a directional profile.** If the HN classes of `E` recorded by a Hall
evaluation are the classes of the factors of an HN filtration of `E` for `σ`, the product weighted
by `e^{-u|Re(e^{-iθ} Z(v))|}` evaluated at `E` is `e^{-u ν_{σ,θ}(E)}`. -/
theorem ev_stokesProduct_directional {H : Type*} [Ring H] [Algebra ℝ H]
    {𝒜 : Λ → Submodule ℝ H} (I : HallEvaluationHypotheses 𝒜 C) (θ u : ℝ) {E : C}
    (F : HNFiltration C σ.slicing.P E)
    (hF : I.hnClasses E = List.ofFn fun j ↦ classOf C v (F.factor j)) :
    I.ev E (I.stokesProduct fun γ ↦ exp (-(u * directionalSeminorm θ (σ.Z γ)))) =
      exp (-(u * σ.directional θ E)) := by
  rw [I.ev_stokesProduct_exp, hF, List.map_ofFn, List.sum_ofFn, σ.directional_eq_sum θ F]
  simp [charge_def]

/-- **Opposite signs lose directional mass.** Let `E` be semistable and `X` an object of the same
class with an HN filtration having factors `i`, `j` on which `Re(e^{-iθ} Z)` has opposite strict
signs. Then `ν_{σ,θ}(E) < ν_{σ,θ}(X)`. -/
theorem directional_lt_of_classOf_eq (θ : ℝ) {φ : ℝ} {E X : C} (hE : σ.slicing.P φ E)
    (hcls : classOf C v E = classOf C v X) (F : HNFiltration C σ.slicing.P X) {i j : Fin F.n}
    (hi : (Complex.exp (-(θ * Complex.I)) * σ.charge (F.factor i)).re < 0)
    (hj : 0 < (Complex.exp (-(θ * Complex.I)) * σ.charge (F.factor j)).re) :
    σ.directional θ E < σ.directional θ X := by
  set x : Fin F.n → ℝ := fun k ↦ (Complex.exp (-(θ * Complex.I)) * σ.charge (F.factor k)).re
    with hx
  have hEX : σ.directional θ E = |∑ k, x k| := by
    rw [directional, σ.massBy_of_semistable _ hE, directionalSeminorm_apply, charge_def, hcls,
      ← charge_def, σ.charge_postnikovTower_eq_sum F.toPostnikovTower, Finset.mul_sum,
      Complex.re_sum]
  rw [hEX, σ.directional_eq_sum θ F]
  change |∑ k, x k| < ∑ k, |x k|
  refine abs_lt.2 ⟨?_, ?_⟩
  · have h := Finset.sum_lt_sum (s := Finset.univ) (f := fun k ↦ -x k) (g := fun k ↦ |x k|)
      (fun k _ ↦ neg_le_abs (x k)) ⟨j, Finset.mem_univ j, by
        rw [abs_of_pos hj]; linarith⟩
    simp only [Finset.sum_neg_distrib] at h
    linarith
  · exact Finset.sum_lt_sum (fun k _ ↦ le_abs_self (x k)) ⟨i, Finset.mem_univ i, by
      rw [abs_of_neg hi]; linarith⟩

/-- **No charge-only insertion recovers the directional profile across opposite signs**: under the
hypotheses of `directional_lt_of_classOf_eq`, `ν_{σ,θ}` is not a function of the class. -/
theorem not_exists_directional_eq_comp_classOf (θ : ℝ) {φ : ℝ} {E X : C}
    (hE : σ.slicing.P φ E) (hcls : classOf C v E = classOf C v X)
    (F : HNFiltration C σ.slicing.P X) {i j : Fin F.n}
    (hi : (Complex.exp (-(θ * Complex.I)) * σ.charge (F.factor i)).re < 0)
    (hj : 0 < (Complex.exp (-(θ * Complex.I)) * σ.charge (F.factor j)).re) :
    ¬ ∃ f : Λ → ℝ, ∀ Y, σ.directional θ Y = f (classOf C v Y) := by
  rintro ⟨f, hf⟩
  have := σ.directional_lt_of_classOf_eq θ hE hcls F hi hj
  rw [hf E, hf X, hcls] at this
  exact lt_irrefl _ this

end PreStabilityCondition.WithClassMap

end CategoryTheory.Triangulated
