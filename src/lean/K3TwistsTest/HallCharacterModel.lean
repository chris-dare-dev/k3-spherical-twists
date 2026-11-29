/-
Copyright (c) 2026 Chris Dare. All rights reserved.
Released under the MIT license.
-/
import Mathlib.Algebra.MonoidAlgebra.Grading
import K3Twists.CategoryTheory.Triangulated.StabilityCondition.Mass.HallCharacter

/-!
# The inputs of the Hall evaluation are consistent

A theorem proved from inconsistent hypotheses says nothing. This file builds a model of
`HallEvaluationHypotheses` from the Euler characteristic Hall algebra of a semisimple block with
one simple object `A` of class `1`, cut off at length `N`. Its objects are `Aⁿ`, `n ≤ N`, all
semistable of class `n` on one ray. In the Hall algebra `[Aᵃ] * [Aᵇ] = C(a + b, a) [A^{a+b}]`, the
Euler characteristic of the Grassmannian of `a`-dimensional subspaces, so `[Aⁿ] ↦ xⁿ / n!` embeds it
in the group algebra `ℝ[ℤ]` graded by degree, and the value at `Aⁿ` of a function is `n!` times its
coefficient of `xⁿ`. The HN filtration of `Aⁿ` has one factor, of class `n` (none for `n = 0`), and
the weighted product evaluates at `Aⁿ` to the weight of `n`.

On this model the projected charge `χ(v) = v` has one sign on the ray, so the weighted product is
the sector character of the unweighted one, and its value at `Aⁿ` is `e^{-un}`. The last example
is the numerical part of the opposite-sign obstruction: for `Z(A) = 1 + i`, `Z(B) = -1 + i` and
`θ = 0`, `|Re(Z(A) + Z(B))| = 0 < 2 = |Re Z(A)| + |Re Z(B)|`.

The model says nothing about wall blocks of K3 surfaces; it only shows that the inputs can be met.

Built by `lake test`.
-/

noncomputable section

namespace HallCharacterModel

open AddMonoidAlgebra Real

/-- The function of the semistable objects of class `v`: `[Aᵛ] = xᵛ / v!` for `v ≥ 1`, and `0`
otherwise. -/
def ss (v : ℤ) : AddMonoidAlgebra ℝ ℤ :=
  if 0 < v then single v ((v.toNat).factorial : ℝ)⁻¹ else 0

/-- The value at `Aⁿ`: `n!` times the coefficient of `xⁿ`. -/
def ev (n : ℕ) : AddMonoidAlgebra ℝ ℤ →ₗ[ℝ] ℝ where
  toFun f := n.factorial * f.coeff n
  map_add' f g := by rw [coeff_add, Finsupp.add_apply, mul_add]
  map_smul' r f := by
    rw [coeff_smul, Finsupp.smul_apply, smul_eq_mul, RingHom.id_apply, smul_eq_mul]
    ring

/-- The value at `Aⁿ` of `1 + Σ_{1 ≤ v ≤ N} w(v) [Aᵛ]`. -/
lemma ev_one_add_sum (N : ℕ) (w : ℤ → ℝ) {n : ℕ} (hn : n ≤ N) :
    ev n (1 + ∑ v ∈ Finset.Icc 1 (N : ℤ), w v • ss v) = if n = 0 then 1 else w n := by
  have hcoeff : ∀ v ∈ Finset.Icc 1 (N : ℤ), (w v • ss v).coeff n =
      if v = n then w n * ((n.factorial : ℝ))⁻¹ else 0 := by
    intro v hv
    have hv0 : 0 < v := (Finset.mem_Icc.1 hv).1
    simp only [ss, hv0, ↓reduceIte, coeff_smul, coeff_single, Finsupp.smul_apply,
      Finsupp.single_apply]
    split_ifs with h
    · subst h
      simp
    · simp
  simp only [ev, LinearMap.coe_mk, AddHom.coe_mk, coeff_add, coeff_sum, Finsupp.add_apply,
    Finsupp.finsetSum_apply]
  rw [Finset.sum_congr rfl hcoeff, Finset.sum_ite_eq']
  rcases Nat.eq_zero_or_pos n with rfl | hpos
  · have h0 : ((0 : ℕ) : ℤ) ∉ Finset.Icc 1 (N : ℤ) := by simp
    simp only [h0, ↓reduceIte]
    rw [one_def, coeff_single, Finsupp.single_apply]
    simp
  · have hmem : (n : ℤ) ∈ Finset.Icc 1 (N : ℤ) := Finset.mem_Icc.2 ⟨by omega, by omega⟩
    have hn0 : (0 : ℤ) ≠ n := by omega
    simp only [hmem, hpos.ne', hn0, ↓reduceIte, one_def, coeff_single, Finsupp.single_apply,
      zero_add]
    have : (n.factorial : ℝ) ≠ 0 := by positivity
    field_simp

/-- **The model**: the semisimple block with one simple object, cut off at length `N`. -/
def model (N : ℕ) :
    HallEvaluationHypotheses (grade ℝ : ℤ → Submodule ℝ (AddMonoidAlgebra ℝ ℤ)) (Fin (N + 1)) where
  ev n := ev n
  ss := ss
  ss_mem v := by
    unfold ss
    split_ifs
    · exact single_mem_grade _ _
    · exact zero_mem _
  rays := [Finset.Icc 1 (N : ℤ)]
  hnClasses n := if (n : ℕ) = 0 then [] else [((n : ℕ) : ℤ)]
  ev_prod w n := by
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
    rw [ev_one_add_sum N w (Nat.lt_succ_iff.1 n.2)]
    split_ifs <;> simp

/-- On the model the projected charge `χ(v) = v` has one sign on the ray, so the weighted product
is the sector character applied to the unweighted one. -/
example (N : ℕ) (u : ℝ) :
    (model N).stokesProduct (fun v ↦ exp (-(u * |(Int.castAddHom ℝ) v|))) =
      GradedAlgebra.scale (grade ℝ : ℤ → Submodule ℝ (AddMonoidAlgebra ℝ ℤ))
        (HallEvaluationHypotheses.sectorCharacter (Int.castAddHom ℝ) 1 u)
        ((model N).stokesProduct fun _ ↦ 1) :=
  (model N).stokesProduct_eq_scale _ u fun ℓ hℓ v hv ↦ by
    simp only [model, List.mem_singleton] at hℓ
    subst hℓ
    have h1 := (Finset.mem_Icc.1 hv).1
    have : (0 : ℝ) ≤ v := by exact_mod_cast (by omega : (0 : ℤ) ≤ v)
    simp [abs_of_nonneg this]

/-- On the model the weighted product evaluated at `Aⁿ` is `e^{-un}`. -/
example (N : ℕ) (u : ℝ) (n : Fin (N + 1)) :
    (model N).ev n ((model N).stokesProduct fun v ↦ exp (-(u * |(Int.castAddHom ℝ) v|))) =
      exp (-(u * ((n : ℕ) : ℝ))) := by
  rw [(model N).ev_stokesProduct_exp]
  simp only [model]
  split_ifs with h
  · simp [h]
  · simp

/-- The numbers of the opposite-sign obstruction: `|Re(Z(A) + Z(B))| < |Re Z(A)| + |Re Z(B)|` for
`Z(A) = 1 + i`, `Z(B) = -1 + i`. -/
example :
    |((1 + Complex.I) + (-1 + Complex.I)).re| < |(1 + Complex.I).re| + |(-1 + Complex.I).re| := by
  norm_num

end HallCharacterModel
