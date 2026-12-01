/-
Copyright (c) 2026 Chris Dare. All rights reserved.
Released under the MIT license.
-/
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Polynomial.Eval.Irreducible
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Algebra.Polynomial.SpecificDegree
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.RingTheory.Polynomial.RationalRoot
import Mathlib.Tactic.ComputeDegree
import Mathlib.Tactic.NormNum.Prime

/-!
# Irreducibility of the fitted quintics and cubics

For several words of four letters in the twists along `𝒪, 𝒪(H), 𝒪(2H)` on a double plane, the
growth of the lists of their powers was fitted by linear recurrences whose polynomials are the
quintics

  `x⁵ - 53x⁴ + 381x³ - 293x² + 79x - 3`, `x⁵ - 269x⁴ + 2109x³ - 2021x² + 295x - 3`,
  `x⁵ - 80x⁴ + 597x³ - 509x² + 106x - 3`

and the cubics `x³ - 30x² + 18x - 5`, `x³ - 111x² + 99x - 5`. This file proves, from Mathlib
alone, that all five are irreducible over `ℚ`: a monic integer polynomial that is irreducible
modulo a prime is irreducible, and the quintics are irreducible modulo `17`, `13` and `5`, the
cubics modulo `7`. So a root of any of them is an algebraic integer of degree five, respectively
three, and none of the three quintics has a root that is the Perron root of an integer matrix of
size three. That the growth rates *are* roots of these polynomials is a fit, not a theorem, and is
not stated here.

## Main results

* `Polynomial.irreducible_monicQuintic`: over a field, a monic quintic with no root and no monic
  quadratic factor is irreducible; the quadratic factors are excluded by the two coefficient
  equations that remain once the cofactor is solved for;
* `Polynomial.FittedQuintics.irreducible_quinticOne`, `irreducible_quinticTwo`,
  `irreducible_quinticThree`: the three quintics are irreducible over `ℚ`;
* `Polynomial.FittedQuintics.irreducible_cubicOne`, `irreducible_cubicTwo`: the two cubics are
  irreducible over `ℚ`.
-/

namespace Polynomial

section General

variable {R : Type*} [CommRing R]

/-- The monic quintic `X⁵ + a₄X⁴ + a₃X³ + a₂X² + a₁X + a₀`. -/
noncomputable def monicQuintic (a₄ a₃ a₂ a₁ a₀ : R) : R[X] :=
  X ^ 5 + C a₄ * X ^ 4 + C a₃ * X ^ 3 + C a₂ * X ^ 2 + C a₁ * X + C a₀

variable (a₄ a₃ a₂ a₁ a₀ : R)

lemma coeff_monicQuintic_four : (monicQuintic a₄ a₃ a₂ a₁ a₀).coeff 4 = a₄ := by
  simp [monicQuintic, coeff_X_pow]

lemma coeff_monicQuintic_three : (monicQuintic a₄ a₃ a₂ a₁ a₀).coeff 3 = a₃ := by
  simp [monicQuintic, coeff_X_pow]

lemma coeff_monicQuintic_two : (monicQuintic a₄ a₃ a₂ a₁ a₀).coeff 2 = a₂ := by
  simp [monicQuintic, coeff_X_pow]

lemma coeff_monicQuintic_one : (monicQuintic a₄ a₃ a₂ a₁ a₀).coeff 1 = a₁ := by
  simp [monicQuintic, coeff_X_pow]

lemma coeff_monicQuintic_zero : (monicQuintic a₄ a₃ a₂ a₁ a₀).coeff 0 = a₀ := by
  simp [monicQuintic, coeff_X_pow]

lemma natDegree_monicQuintic [Nontrivial R] : (monicQuintic a₄ a₃ a₂ a₁ a₀).natDegree = 5 := by
  unfold monicQuintic
  compute_degree!

lemma monic_monicQuintic [Nontrivial R] : (monicQuintic a₄ a₃ a₂ a₁ a₀).Monic := by
  unfold monicQuintic
  monicity!

lemma eval_monicQuintic (x : R) :
    (monicQuintic a₄ a₃ a₂ a₁ a₀).eval x =
      x ^ 5 + a₄ * x ^ 4 + a₃ * x ^ 3 + a₂ * x ^ 2 + a₁ * x + a₀ := by
  simp [monicQuintic]

lemma map_monicQuintic {S : Type*} [CommRing S] (f : R →+* S) :
    (monicQuintic a₄ a₃ a₂ a₁ a₀).map f = monicQuintic (f a₄) (f a₃) (f a₂) (f a₁) (f a₀) := by
  simp [monicQuintic, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow]

/-- The product of a monic quadratic and a monic cubic. -/
lemma quadratic_mul_cubic (a b c d e : R) :
    (X ^ 2 + C a * X + C b) * (X ^ 3 + C c * X ^ 2 + C d * X + C e) =
      monicQuintic (c + a) (d + a * c + b) (e + a * d + b * c) (a * e + b * d) (b * e) := by
  simp only [monicQuintic, map_add, map_mul]
  ring

end General

variable {K : Type*} [Field K]

/-- **A monic quintic with no root and no monic quadratic factor is irreducible.** Given the
quadratic factor `X² + aX + b`, the cubic cofactor `X³ + cX² + dX + e` is determined by the three
top coefficients, and the hypothesis `hquad` says that the last two coefficients then fail. -/
theorem irreducible_monicQuintic (a₄ a₃ a₂ a₁ a₀ : K)
    (hroot : ∀ x : K, x ^ 5 + a₄ * x ^ 4 + a₃ * x ^ 3 + a₂ * x ^ 2 + a₁ * x + a₀ ≠ 0)
    (hquad : ∀ a b : K,
      a₁ ≠ a * (a₂ - a * (a₃ - b - a * (a₄ - a)) - b * (a₄ - a)) + b * (a₃ - b - a * (a₄ - a)) ∨
        a₀ ≠ b * (a₂ - a * (a₃ - b - a * (a₄ - a)) - b * (a₄ - a))) :
    Irreducible (monicQuintic a₄ a₃ a₂ a₁ a₀) := by
  have hm := monic_monicQuintic a₄ a₃ a₂ a₁ a₀
  have hdeg := natDegree_monicQuintic a₄ a₃ a₂ a₁ a₀
  have hne : monicQuintic a₄ a₃ a₂ a₁ a₀ ≠ 1 := fun h => by
    rw [h, natDegree_one] at hdeg
    exact absurd hdeg (by norm_num)
  rw [hm.irreducible_iff_lt_natDegree_lt hne]
  intro q hq hqdeg ⟨r, hr⟩
  rw [hdeg, Finset.mem_Ioc] at hqdeg
  have hrm : r.Monic := hq.of_mul_monic_left (hr ▸ hm)
  have hrdeg : q.natDegree + r.natDegree = 5 := by
    rw [← hq.natDegree_mul hrm, ← hr, hdeg]
  rcases (show q.natDegree = 1 ∨ q.natDegree = 2 by omega) with h1 | h2
  · -- a linear factor gives a root
    obtain ⟨t, rfl⟩ : ∃ t, q = X + C t := ⟨_, hq.eq_X_add_C h1⟩
    apply hroot (-t)
    have := congrArg (eval (-t)) hr
    rw [eval_mul, eval_add, eval_X, eval_C, neg_add_cancel, zero_mul, eval_monicQuintic] at this
    exact this
  · -- a quadratic factor: compare coefficients
    have hq2 : q = X ^ 2 + C (q.coeff 1) * X + C (q.coeff 0) := by
      conv_lhs => rw [hq.as_sum, h2]
      simp [Finset.sum_range_succ]
      ring
    have hr3 : r = X ^ 3 + C (r.coeff 2) * X ^ 2 + C (r.coeff 1) * X + C (r.coeff 0) := by
      conv_lhs => rw [hrm.as_sum, show r.natDegree = 3 by omega]
      simp [Finset.sum_range_succ]
      ring
    rw [hq2, hr3, quadratic_mul_cubic] at hr
    set a := q.coeff 1
    set b := q.coeff 0
    set c := r.coeff 2
    set d := r.coeff 1
    set e := r.coeff 0
    have e4 := congrArg (fun p : K[X] => p.coeff 4) hr
    have e3 := congrArg (fun p : K[X] => p.coeff 3) hr
    have e2 := congrArg (fun p : K[X] => p.coeff 2) hr
    have e1 := congrArg (fun p : K[X] => p.coeff 1) hr
    have e0 := congrArg (fun p : K[X] => p.coeff 0) hr
    simp only [coeff_monicQuintic_four, coeff_monicQuintic_three, coeff_monicQuintic_two,
      coeff_monicQuintic_one, coeff_monicQuintic_zero] at e4 e3 e2 e1 e0
    have hc : c = a₄ - a := by rw [e4]; ring
    have hd : d = a₃ - b - a * (a₄ - a) := by rw [e3, hc]; ring
    have he : e = a₂ - a * (a₃ - b - a * (a₄ - a)) - b * (a₄ - a) := by rw [e2, hd, hc]; ring
    rcases hquad a b with h | h
    · exact h (by linear_combination e1 + a * he + b * hd)
    · exact h (by linear_combination e0 + b * he)

namespace FittedQuintics

/-- `x⁵ - 53x⁴ + 381x³ - 293x² + 79x - 3`. -/
noncomputable def quinticOne : ℤ[X] := monicQuintic (-53) 381 (-293) 79 (-3)

/-- `x⁵ - 269x⁴ + 2109x³ - 2021x² + 295x - 3`. -/
noncomputable def quinticTwo : ℤ[X] := monicQuintic (-269) 2109 (-2021) 295 (-3)

/-- `x⁵ - 80x⁴ + 597x³ - 509x² + 106x - 3`. -/
noncomputable def quinticThree : ℤ[X] := monicQuintic (-80) 597 (-509) 106 (-3)

/-- A monic integer polynomial irreducible modulo a prime is irreducible over `ℚ`. -/
lemma irreducible_rat_of_zmod {p : ℕ} [Fact p.Prime] {f : ℤ[X]} (hf : f.Monic)
    (h : Irreducible (f.map (Int.castRingHom (ZMod p)))) :
    Irreducible (f.map (Int.castRingHom ℚ)) := by
  have hZ : Irreducible f :=
    hf.irreducible_of_irreducible_map (Int.castRingHom (ZMod p)) f h
  rw [← algebraMap_int_eq]
  exact (hf.irreducible_iff_irreducible_map_fraction_map (K := ℚ)).1 hZ

lemma quinticOne_noRoot :
    ∀ x : ZMod 17, x ^ 5 + -53 * x ^ 4 + 381 * x ^ 3 + -293 * x ^ 2 + 79 * x + -3 ≠ 0 := by
  decide

lemma quinticOne_noQuad : ∀ a b : ZMod 17,
    79 ≠ a * (-293 - a * (381 - b - a * (-53 - a)) - b * (-53 - a)) +
        b * (381 - b - a * (-53 - a)) ∨
      -3 ≠ b * (-293 - a * (381 - b - a * (-53 - a)) - b * (-53 - a)) := by
  decide

lemma quinticTwo_noRoot :
    ∀ x : ZMod 13, x ^ 5 + -269 * x ^ 4 + 2109 * x ^ 3 + -2021 * x ^ 2 + 295 * x + -3 ≠ 0 := by
  decide

lemma quinticTwo_noQuad : ∀ a b : ZMod 13,
    295 ≠ a * (-2021 - a * (2109 - b - a * (-269 - a)) - b * (-269 - a)) +
        b * (2109 - b - a * (-269 - a)) ∨
      -3 ≠ b * (-2021 - a * (2109 - b - a * (-269 - a)) - b * (-269 - a)) := by
  decide

lemma quinticThree_noRoot :
    ∀ x : ZMod 5, x ^ 5 + -80 * x ^ 4 + 597 * x ^ 3 + -509 * x ^ 2 + 106 * x + -3 ≠ 0 := by
  decide

lemma quinticThree_noQuad : ∀ a b : ZMod 5,
    106 ≠ a * (-509 - a * (597 - b - a * (-80 - a)) - b * (-80 - a)) +
        b * (597 - b - a * (-80 - a)) ∨
      -3 ≠ b * (-509 - a * (597 - b - a * (-80 - a)) - b * (-80 - a)) := by
  decide

lemma irreducible_quinticOne_mod : Irreducible (quinticOne.map (Int.castRingHom (ZMod 17))) := by
  have : Fact (Nat.Prime 17) := ⟨by norm_num⟩
  rw [quinticOne, map_monicQuintic]
  simp only [eq_intCast, Int.cast_neg, Int.cast_ofNat]
  exact irreducible_monicQuintic _ _ _ _ _ quinticOne_noRoot quinticOne_noQuad

lemma irreducible_quinticTwo_mod : Irreducible (quinticTwo.map (Int.castRingHom (ZMod 13))) := by
  have : Fact (Nat.Prime 13) := ⟨by norm_num⟩
  rw [quinticTwo, map_monicQuintic]
  simp only [eq_intCast, Int.cast_neg, Int.cast_ofNat]
  exact irreducible_monicQuintic _ _ _ _ _ quinticTwo_noRoot quinticTwo_noQuad

lemma irreducible_quinticThree_mod :
    Irreducible (quinticThree.map (Int.castRingHom (ZMod 5))) := by
  have : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  rw [quinticThree, map_monicQuintic]
  simp only [eq_intCast, Int.cast_neg, Int.cast_ofNat]
  exact irreducible_monicQuintic _ _ _ _ _ quinticThree_noRoot quinticThree_noQuad

/-- **`x⁵ - 53x⁴ + 381x³ - 293x² + 79x - 3` is irreducible over `ℚ`**, by reduction modulo `17`. -/
theorem irreducible_quinticOne : Irreducible (quinticOne.map (Int.castRingHom ℚ)) := by
  have : Fact (Nat.Prime 17) := ⟨by norm_num⟩
  exact irreducible_rat_of_zmod (monic_monicQuintic _ _ _ _ _) irreducible_quinticOne_mod

/-- **`x⁵ - 269x⁴ + 2109x³ - 2021x² + 295x - 3` is irreducible over `ℚ`**, by reduction modulo
`13`. -/
theorem irreducible_quinticTwo : Irreducible (quinticTwo.map (Int.castRingHom ℚ)) := by
  have : Fact (Nat.Prime 13) := ⟨by norm_num⟩
  exact irreducible_rat_of_zmod (monic_monicQuintic _ _ _ _ _) irreducible_quinticTwo_mod

/-- **`x⁵ - 80x⁴ + 597x³ - 509x² + 106x - 3` is irreducible over `ℚ`**, by reduction modulo `5`. -/
theorem irreducible_quinticThree : Irreducible (quinticThree.map (Int.castRingHom ℚ)) := by
  have : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  exact irreducible_rat_of_zmod (monic_monicQuintic _ _ _ _ _) irreducible_quinticThree_mod

/-! ### The cubics -/

/-- `x³ + a₂x² + a₁x + a₀`. -/
noncomputable def monicCubic (a₂ a₁ a₀ : ℤ) : ℤ[X] := X ^ 3 + C a₂ * X ^ 2 + C a₁ * X + C a₀

lemma monic_monicCubic (a₂ a₁ a₀ : ℤ) : (monicCubic a₂ a₁ a₀).Monic := by
  unfold monicCubic
  monicity!

lemma natDegree_monicCubic (a₂ a₁ a₀ : ℤ) : (monicCubic a₂ a₁ a₀).natDegree = 3 := by
  unfold monicCubic
  compute_degree!

/-- A monic integer cubic with no root modulo a prime is irreducible over `ℚ`. -/
lemma irreducible_monicCubic_of_zmod (p : ℕ) [Fact p.Prime] (a₂ a₁ a₀ : ℤ)
    (h : ∀ x : ZMod p, x ^ 3 + (a₂ : ZMod p) * x ^ 2 + (a₁ : ZMod p) * x + (a₀ : ZMod p) ≠ 0) :
    Irreducible ((monicCubic a₂ a₁ a₀).map (Int.castRingHom ℚ)) := by
  refine irreducible_rat_of_zmod (p := p) (monic_monicCubic a₂ a₁ a₀) ?_
  have hm := (monic_monicCubic a₂ a₁ a₀).map (Int.castRingHom (ZMod p))
  have hdeg : ((monicCubic a₂ a₁ a₀).map (Int.castRingHom (ZMod p))).natDegree = 3 := by
    rw [(monic_monicCubic a₂ a₁ a₀).natDegree_map, natDegree_monicCubic]
  rw [irreducible_iff_roots_eq_zero_of_degree_le_three (by omega) (by omega)]
  refine Multiset.eq_zero_of_forall_notMem fun x hx => ?_
  rw [mem_roots hm.ne_zero, IsRoot.def, eval_map] at hx
  apply h x
  simp only [monicCubic, eval₂_add, eval₂_mul, eval₂_X_pow, eval₂_C, eval₂_X] at hx
  simpa only [eq_intCast] using hx

/-- `x³ - 30x² + 18x - 5`. -/
noncomputable def cubicOne : ℤ[X] := monicCubic (-30) 18 (-5)

lemma cubicOne_noRoot :
    ∀ x : ZMod 7, x ^ 3 + ((-30 : ℤ) : ZMod 7) * x ^ 2 + ((18 : ℤ) : ZMod 7) * x +
      ((-5 : ℤ) : ZMod 7) ≠ 0 := by
  decide

lemma cubicTwo_noRoot :
    ∀ x : ZMod 7, x ^ 3 + ((-111 : ℤ) : ZMod 7) * x ^ 2 + ((99 : ℤ) : ZMod 7) * x +
      ((-5 : ℤ) : ZMod 7) ≠ 0 := by
  decide

/-- `x³ - 111x² + 99x - 5`. -/
noncomputable def cubicTwo : ℤ[X] := monicCubic (-111) 99 (-5)

/-- **`x³ - 30x² + 18x - 5` is irreducible over `ℚ`**: it has no root modulo `7`. -/
theorem irreducible_cubicOne : Irreducible (cubicOne.map (Int.castRingHom ℚ)) := by
  have : Fact (Nat.Prime 7) := ⟨by norm_num⟩
  exact irreducible_monicCubic_of_zmod 7 _ _ _ cubicOne_noRoot

/-- **`x³ - 111x² + 99x - 5` is irreducible over `ℚ`**: it has no root modulo `7`. -/
theorem irreducible_cubicTwo : Irreducible (cubicTwo.map (Int.castRingHom ℚ)) := by
  have : Fact (Nat.Prime 7) := ⟨by norm_num⟩
  exact irreducible_monicCubic_of_zmod 7 _ _ _ cubicTwo_noRoot

end FittedQuintics

end Polynomial
