/-
Copyright (c) 2026 Chris Dare. All rights reserved.
Released under the MIT license.
-/
import K3Twists.AlgebraicGeometry.Surface.K3.PicardRankOne.CentralCharge
import K3Twists.AlgebraicGeometry.Surface.K3.PicardRankOne.ThetaWords
import K3Twists.GroupTheory.FreeGroup.CyclicConjugacy
import Mathlib.Topology.Compactification.OnePoint.ProjectiveLine

/-!
# The tiles and the cusp element in degrees `d = 1` and `d = 2`

Let `X` be a K3 surface with `Pic X = ℤH`, `H² = 2d`. The twist along a spherical object of class
`δ = (r, c, s)` acts on the upper half-plane by the half-turn

  `s_δ(z) = (dcz - s)/(drz - dc) = c/r - 1/(dr²(z - c/r))`

about the hole `c/r + i/(r√d)` of `δ` (`halfTurn`, `halfTurn_eq_div`, `halfTurn_hole`). Its matrix
`!![dc, -s; dr, -dc]` (`halfTurnMatrix`) has determinant `d` and square `-d`
(`det_halfTurnMatrix`, `halfTurnMatrix_mul_self`), so it acts on the projective line `OnePoint ℚ`
as an involution.

For `d = 1` the roots `(1, k, k² + 1)` of `𝒪, 𝒪(H), 𝒪(2H)` (`k = 0, 1, 2`), and for `d = 2` the
roots `(1, k, 2k² + 1)` of `𝒪, …, 𝒪(3H)`, are the free generators of the group of twists found by
Nordskova and Van den Bergh (arXiv:2412.06023, Theorems 6.6 and 6.7). Their holes lie on the sides
of an ideal polygon, the *tile*:

* `d = 1`: the ideal triangle `0, 2, ∞`, with the sides `Re z = 0`, `|z - 1| = 1`, `Re z = 2`;
* `d = 2`: the ideal quadrilateral `0, 3/2, 3, ∞`, with the sides `Re z = 0`, `|z - 3/4| = 3/4`,
  `|z - 9/4| = 3/4`, `Re z = 3`.

This file checks the data of the two tiles in exact arithmetic:

* each half-turn exchanges the two ends of its side (`tileOne_ends`, `tileTwo_ends`) and fixes the
  hole on it (`tileOne_halfTurn_hole`, `tileTwo_halfTurn_hole`, with `tileOne_hole_mem_side`,
  `tileTwo_hole_mem_side` for the half circles);
* the product of the half-turns is the translation `z ↦ z - 3` for `d = 1` and `z ↦ z - 4` for
  `d = 2`, as matrices up to a scalar (`tileOne_prod`, `tileTwo_prod`), on the projective line
  (`tileOneGamma_cusp_smul`, `tileTwo_prod_smul`) and on the upper half-plane
  (`tileOne_halfTurn_comp`, `tileTwo_halfTurn_comp`);
* on Mukai vectors the product of the reflections is `(-1)^(m-1)` times the tensor product with
  `𝒪(-(m+1)H)`, `m + 1` the number of sides: `ρ₀ρ₁ρ₂ = -(⊗𝒪(-3H))` for `d = 1`
  (`reflect_tileOne_prod`) and `ρ₀ρ₁ρ₂ρ₃ = ⊗𝒪(-4H)` for `d = 2` (`reflect_tileTwo_prod`), with
  `⊗𝒪(mH)` the map `tensorLineBundle`;
* the lattice shadow of the normal form of a twist: `ρ_{𝒪(3H)} = ρ₂ρ₁ρ₀ρ₁ρ₂` and
  `ρ_{𝒪(-H)} = ρ₀ρ₁ρ₂ρ₁ρ₀` for `d = 1` (`reflect_lineBundle_three`,
  `reflect_lineBundle_neg_one`), the conjugation `ρ_{𝒪((k+n)H)} = τ_n ρ_{𝒪(kH)} τ_{-n}` by
  `τ_n = ⊗𝒪(nH)` in every degree (`reflect_lineBundle_add`), the four bundles of rank two of a
  double plane
  (`reflect_tileOne_rankTwo`), and for `d = 2` the line bundles `𝒪(4H)`, `𝒪(-H)` and the three
  bundles of rank three (`reflect_tileTwo_lineBundle`, `reflect_tileTwo_rankThree`);
* the cusp element `c = t₀t₁⋯t_m` (`cuspWord`) has `c^n t₀` reduced of length `(m + 1)n + 1`
  (`length_toWord_cuspWord_pow_mul`), `3n + 1` for `d = 1` and `4n + 1` for `d = 2`; its image in
  the group of half-turns is the translation, and the squares of the generators act trivially
  (`tileOneGamma_sq_smul`, `tileTwoGamma_sq_smul`).

That the tiles are fundamental domains of the group of half-turns needs Poincaré's polygon theorem,
which is not in Mathlib, and is not stated here.
-/

namespace AlgebraicGeometry.K3.PicardRankOne

open Matrix Complex MukaiVector OnePoint

/-! ### The half-turn as a matrix -/

/-- The matrix `!![dc, -s; dr, -dc]` of the half-turn `z ↦ (dcz - s)/(drz - dc)` about the hole
of `δ = (r, c, s)`. -/
def halfTurnMatrix {R : Type*} [CommRing R] (d : R) (δ : MukaiVector R) :
    Matrix (Fin 2) (Fin 2) R :=
  !![d * δ.c, -δ.s; d * δ.r, -(d * δ.c)]

section Matrix

variable {R : Type*} [CommRing R] {d : R} {δ : MukaiVector R}

/-- The half-turn matrix of a root has determinant `d`. -/
theorem det_halfTurnMatrix (h : δ.r * δ.s = d * δ.c ^ 2 + 1) : (halfTurnMatrix d δ).det = d := by
  rw [halfTurnMatrix, det_fin_two_of]
  linear_combination d * h

/-- The half-turn matrix of a root squares to `-d`: an involution of the projective line. -/
theorem halfTurnMatrix_mul_self (h : δ.r * δ.s = d * δ.c ^ 2 + 1) :
    halfTurnMatrix d δ * halfTurnMatrix d δ = -(d • (1 : Matrix (Fin 2) (Fin 2) R)) := by
  rw [halfTurnMatrix, mul_fin_two]
  ext i j
  fin_cases i <;> fin_cases j <;> simp <;>
    first | ring1 | linear_combination (-d) * h

end Matrix

/-- **The half-turn is the Möbius map of its matrix.** For a root `δ` with `r ≠ 0` and `z` off
its slope, `halfTurn d δ z = (dcz - s)/(drz - dc)`. -/
theorem halfTurn_eq_div {d : ℂ} {δ : MukaiVector ℂ} (hd : d ≠ 0) (hr : δ.r ≠ 0)
    (hδ : δ.r * δ.s = d * δ.c ^ 2 + 1) {z : ℂ} (hz : z ≠ δ.c / δ.r) :
    halfTurn d δ z = (d * δ.c * z - δ.s) / (d * δ.r * z - d * δ.c) := by
  have hs : δ.s = (d * δ.c ^ 2 + 1) / δ.r := by
    field_simp
    linear_combination hδ
  obtain ⟨w, rfl⟩ : ∃ w, z = δ.c / δ.r + w := ⟨z - δ.c / δ.r, by ring⟩
  have hw : w ≠ 0 := by rintro rfl; exact hz (add_zero _)
  have hden : d * δ.r * (δ.c / δ.r + w) - d * δ.c = d * δ.r * w := by field_simp; ring
  rw [halfTurn, hden, hs, add_sub_cancel_left]
  field_simp
  ring

/-- A point `z` with `(z - c/r)² = -1/(dr²)` is fixed by the half-turn of `δ`. -/
theorem halfTurn_eq_self_of_sq {d : ℂ} {δ : MukaiVector ℂ} {z : ℂ} (hz : z ≠ δ.c / δ.r)
    (h : (z - δ.c / δ.r) ^ 2 = -(1 / (d * δ.r ^ 2))) : halfTurn d δ z = z := by
  have hw : z - δ.c / δ.r ≠ 0 := sub_ne_zero.2 hz
  rw [halfTurn, ← neg_neg (1 / (d * δ.r ^ 2)), ← h]
  field_simp
  ring

/-- **The half-turn fixes the hole.** For `d > 0` and `r ≠ 0` the hole `c/r + i/(r√d)` of `δ` is
a fixed point of its half-turn. -/
theorem halfTurn_hole {d : ℝ} (hd : 0 < d) {δ : MukaiVector ℂ} (hr : δ.r ≠ 0) :
    halfTurn d δ (δ.c / δ.r + I / (δ.r * Real.sqrt d)) = δ.c / δ.r + I / (δ.r * Real.sqrt d) := by
  have hs : ((Real.sqrt d : ℝ) : ℂ) ^ 2 = d := by rw [← ofReal_pow, Real.sq_sqrt hd.le]
  have hs0 : ((Real.sqrt d : ℝ) : ℂ) ≠ 0 := by
    rw [ofReal_ne_zero]; exact (Real.sqrt_pos.2 hd).ne'
  apply halfTurn_eq_self_of_sq
  · intro h
    have : I / (δ.r * Real.sqrt d) = 0 := by linear_combination h
    simp [hr, hs0, I_ne_zero] at this
  · rw [add_sub_cancel_left, div_pow, mul_pow, hs, I_sq]
    ring

/-- The half-turn of the line bundle `𝒪(kH)`, of class `(1, k, dk² + 1)`:
`z ↦ k - 1/(d(z - k))`. -/
theorem halfTurn_lineBundle (d k z : ℂ) :
    halfTurn d (lineBundle d k) z = k - 1 / (d * (z - k)) := by
  simp only [halfTurn, lineBundle, div_one, one_pow, mul_one, div_div]

/-! ### Half-turns of line bundles on the projective line -/

/-- The half-turn about the hole of the line bundle `𝒪(kH)`, of class `(1, k, dk² + 1)`, as an
element of `GL(2, ℚ)`: `z ↦ k - 1/(d(z - k))`. -/
def lineHalfTurn (d : ℚ) (hd : d ≠ 0) (k : ℚ) : GL (Fin 2) ℚ :=
  GeneralLinearGroup.mkOfDetNeZero (halfTurnMatrix d (lineBundle d k)) (by
    rw [det_halfTurnMatrix (by simp [lineBundle])]; exact hd)

lemma coe_lineHalfTurn (d : ℚ) (hd : d ≠ 0) (k : ℚ) :
    (lineHalfTurn d hd k : Matrix (Fin 2) (Fin 2) ℚ) =
      !![d * k, -(d * k ^ 2 + 1); d, -(d * k)] := by
  simp [lineHalfTurn, GeneralLinearGroup.mkOfDetNeZero, halfTurnMatrix, lineBundle]

/-- The half-turn of `𝒪(kH)` sends the cusp `∞` to `k`. -/
theorem lineHalfTurn_smul_infty (d : ℚ) (hd : d ≠ 0) (k : ℚ) :
    lineHalfTurn d hd k • (∞ : OnePoint ℚ) = (k : OnePoint ℚ) := by
  rw [smul_infty_eq_ite]
  simp [coe_lineHalfTurn, hd]

/-- The half-turn of `𝒪(kH)` on a rational point `q`: `∞` for `q = k`, else `k - 1/(d(q - k))`. -/
theorem lineHalfTurn_smul_coe (d : ℚ) (hd : d ≠ 0) (k q : ℚ) :
    lineHalfTurn d hd k • (q : OnePoint ℚ) =
      if q = k then ∞ else ((k - 1 / (d * (q - k)) : ℚ) : OnePoint ℚ) := by
  rw [smul_some_eq_ite]
  simp only [coe_lineHalfTurn, of_apply, cons_val', cons_val_zero, cons_val_one,
    empty_val', cons_val_fin_one]
  by_cases hq : q = k
  · subst hq; simp
  · have hqk : q - k ≠ 0 := sub_ne_zero.2 hq
    have h : d * q + -(d * k) ≠ 0 := by
      rw [← mul_neg, ← mul_add, ← sub_eq_add_neg]
      exact mul_ne_zero hd hqk
    simp only [h, hq, ↓reduceIte]
    congr 1
    rw [show d * q + -(d * k) = d * (q - k) by ring]
    field_simp
    ring

/-- The translation `z ↦ z + ω`. -/
def translation (ω : ℚ) : GL (Fin 2) ℚ :=
  GeneralLinearGroup.mkOfDetNeZero !![1, ω; 0, 1] (by simp [det_fin_two_of])

lemma coe_translation (ω : ℚ) :
    (translation ω : Matrix (Fin 2) (Fin 2) ℚ) = !![1, ω; 0, 1] := rfl

theorem translation_smul_infty (ω : ℚ) : translation ω • (∞ : OnePoint ℚ) = ∞ := by
  rw [smul_infty_eq_self_iff]; simp [coe_translation]

theorem translation_smul_coe (ω q : ℚ) :
    translation ω • (q : OnePoint ℚ) = ((q + ω : ℚ) : OnePoint ℚ) := by
  rw [smul_some_eq_ite]; simp [coe_translation]

/-- Two elements of `GL(2, ℚ)` whose matrices differ by a nonzero scalar act alike on the
projective line. -/
theorem smul_eq_of_coe_eq_smul {g h : GL (Fin 2) ℚ} {a : ℚ} (ha : a ≠ 0)
    (hgh : (g : Matrix (Fin 2) (Fin 2) ℚ) = a • (h : Matrix (Fin 2) (Fin 2) ℚ))
    (x : OnePoint ℚ) : g • x = h • x := by
  have e : ∀ i j, (g : Matrix (Fin 2) (Fin 2) ℚ) i j = a * (h : Matrix (Fin 2) (Fin 2) ℚ) i j :=
    fun i j => by rw [hgh]; rfl
  induction x using OnePoint.rec with
  | infty =>
    rw [smul_infty_eq_ite, smul_infty_eq_ite]
    rw [show g 1 0 = a * h 1 0 from e 1 0, show g 0 0 = a * h 0 0 from e 0 0]
    simp [ha, mul_div_mul_left _ _ ha]
  | coe q =>
    rw [smul_some_eq_ite, smul_some_eq_ite, show g 1 0 = a * h 1 0 from e 1 0,
      show g 1 1 = a * h 1 1 from e 1 1, show g 0 0 = a * h 0 0 from e 0 0,
      show g 0 1 = a * h 0 1 from e 0 1]
    have h1 : a * h 1 0 * q + a * h 1 1 = a * (h 1 0 * q + h 1 1) := by ring
    have h2 : a * h 0 0 * q + a * h 0 1 = a * (h 0 0 * q + h 0 1) := by ring
    rw [h1, h2, mul_div_mul_left _ _ ha]
    simp [ha]

/-! ### The tile for `d = 1` -/

/-- The half-turn about the hole `k + i` of `𝒪(kH)` on a double plane: `z ↦ k - 1/(z - k)`. -/
abbrev tileOneHalfTurn (k : ℚ) : GL (Fin 2) ℚ := lineHalfTurn 1 one_ne_zero k

/-- **The ends of the sides, `d = 1`.** `s₀` exchanges `0, ∞`, `s₁` exchanges `0, 2` and `s₂`
exchanges `2, ∞`: the ends of `Re z = 0`, `|z - 1| = 1` and `Re z = 2`. -/
theorem tileOne_ends :
    tileOneHalfTurn 0 • ((0 : ℚ) : OnePoint ℚ) = ∞ ∧
    tileOneHalfTurn 0 • (∞ : OnePoint ℚ) = ((0 : ℚ) : OnePoint ℚ) ∧
    tileOneHalfTurn 1 • ((0 : ℚ) : OnePoint ℚ) = ((2 : ℚ) : OnePoint ℚ) ∧
    tileOneHalfTurn 1 • ((2 : ℚ) : OnePoint ℚ) = ((0 : ℚ) : OnePoint ℚ) ∧
    tileOneHalfTurn 2 • ((2 : ℚ) : OnePoint ℚ) = ∞ ∧
    tileOneHalfTurn 2 • (∞ : OnePoint ℚ) = ((2 : ℚ) : OnePoint ℚ) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp only [lineHalfTurn_smul_infty, lineHalfTurn_smul_coe] <;> norm_num

/-- **The holes, `d = 1`.** The half-turn of `𝒪(kH)` fixes its hole `k + i`. -/
theorem tileOne_halfTurn_hole (k : ℂ) : halfTurn 1 (lineBundle 1 k) (k + I) = k + I := by
  apply halfTurn_eq_self_of_sq
  · simp [lineBundle, I_ne_zero]
  · simp [lineBundle, I_sq]

/-- The hole `1 + i` of `𝒪(H)` lies on the side `|z - 1| = 1`. -/
theorem tileOne_hole_mem_side : ‖(1 + I : ℂ) - 1‖ = 1 := by simp

/-- **The cusp element, `d = 1`.** The product `s₀s₁s₂` is `-1` times the translation by `-3`. -/
theorem tileOne_prod :
    ((tileOneHalfTurn 0 * tileOneHalfTurn 1 * tileOneHalfTurn 2 : GL (Fin 2) ℚ) :
      Matrix (Fin 2) (Fin 2) ℚ) = (-1 : ℚ) • (translation (-3) : Matrix (Fin 2) (Fin 2) ℚ) := by
  simp only [Units.val_mul, coe_lineHalfTurn, coe_translation, mul_fin_two]
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num

/-- **The cusp element on the upper half-plane, `d = 1`.** `s₀(s₁(s₂(z))) = z - 3`. -/
theorem tileOne_halfTurn_comp {z : ℂ} (hz : 0 < z.im) :
    halfTurn 1 (lineBundle 1 0) (halfTurn 1 (lineBundle 1 1) (halfTurn 1 (lineBundle 1 2) z)) =
      z - 3 := by
  have hne : ∀ x : ℝ, z - x ≠ 0 := fun x h => by
    have := congrArg Complex.im h; simp at this; linarith
  have h2 : z - 2 ≠ 0 := by simpa using hne 2
  have h3 : z - 3 ≠ 0 := by simpa using hne 3
  rw [halfTurn_lineBundle, halfTurn_lineBundle, halfTurn_lineBundle]
  have e1 : (2 : ℂ) - 1 / (1 * (z - 2)) - 1 = (z - 3) / (z - 2) := by field_simp; ring
  rw [e1]
  have e2 : (1 : ℂ) - 1 / (1 * ((z - 3) / (z - 2))) - 0 = -1 / (z - 3) := by field_simp; ring
  rw [e2]
  field_simp
  ring

/-! ### The tile for `d = 2` -/

/-- The half-turn about the hole `k + i/√2` of `𝒪(kH)` on a quartic: `z ↦ k - 1/(2(z - k))`. -/
abbrev tileTwoHalfTurn (k : ℚ) : GL (Fin 2) ℚ := lineHalfTurn 2 two_ne_zero k

/-- **The ends of the sides, `d = 2`.** `s₀` exchanges `0, ∞`, `s₁` exchanges `0, 3/2`, `s₂`
exchanges `3/2, 3` and `s₃` exchanges `3, ∞`: the ends of `Re z = 0`, `|z - 3/4| = 3/4`,
`|z - 9/4| = 3/4` and `Re z = 3`. -/
theorem tileTwo_ends :
    tileTwoHalfTurn 0 • ((0 : ℚ) : OnePoint ℚ) = ∞ ∧
    tileTwoHalfTurn 0 • (∞ : OnePoint ℚ) = ((0 : ℚ) : OnePoint ℚ) ∧
    tileTwoHalfTurn 1 • ((0 : ℚ) : OnePoint ℚ) = ((3 / 2 : ℚ) : OnePoint ℚ) ∧
    tileTwoHalfTurn 1 • ((3 / 2 : ℚ) : OnePoint ℚ) = ((0 : ℚ) : OnePoint ℚ) ∧
    tileTwoHalfTurn 2 • ((3 / 2 : ℚ) : OnePoint ℚ) = ((3 : ℚ) : OnePoint ℚ) ∧
    tileTwoHalfTurn 2 • ((3 : ℚ) : OnePoint ℚ) = ((3 / 2 : ℚ) : OnePoint ℚ) ∧
    tileTwoHalfTurn 3 • ((3 : ℚ) : OnePoint ℚ) = ∞ ∧
    tileTwoHalfTurn 3 • (∞ : OnePoint ℚ) = ((3 : ℚ) : OnePoint ℚ) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp only [lineHalfTurn_smul_infty, lineHalfTurn_smul_coe] <;> norm_num

/-- **The holes, `d = 2`.** The half-turn of `𝒪(kH)` fixes its hole `k + i/√2`. -/
theorem tileTwo_halfTurn_hole (k : ℂ) :
    halfTurn 2 (lineBundle 2 k) (k + I / Real.sqrt 2) = k + I / Real.sqrt 2 := by
  have hs : ((Real.sqrt 2 : ℝ) : ℂ) ^ 2 = 2 := by
    rw [← ofReal_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have hs0 : ((Real.sqrt 2 : ℝ) : ℂ) ≠ 0 := by
    rw [ofReal_ne_zero]; positivity
  apply halfTurn_eq_self_of_sq
  · simp [lineBundle, I_ne_zero, hs0]
  · simp only [lineBundle, div_one, add_sub_cancel_left, div_pow, hs, I_sq]
    ring

/-- The holes `1 + i/√2` and `2 + i/√2` lie on the sides `|z - 3/4| = 3/4` and `|z - 9/4| = 3/4`:
`(1/4)² + (1/√2)² = (3/4)²`. -/
theorem tileTwo_hole_mem_side :
    (1 - 3 / 4 : ℝ) ^ 2 + (1 / Real.sqrt 2) ^ 2 = (3 / 4) ^ 2 ∧
      (2 - 9 / 4 : ℝ) ^ 2 + (1 / Real.sqrt 2) ^ 2 = (3 / 4) ^ 2 := by
  rw [div_pow, Real.sq_sqrt (by norm_num)]
  constructor <;> norm_num

/-- **The cusp element, `d = 2`.** The product `s₀s₁s₂s₃` is `-4` times the translation by
`-4`. -/
theorem tileTwo_prod :
    ((tileTwoHalfTurn 0 * tileTwoHalfTurn 1 * tileTwoHalfTurn 2 * tileTwoHalfTurn 3 :
      GL (Fin 2) ℚ) : Matrix (Fin 2) (Fin 2) ℚ) =
      (-4 : ℚ) • (translation (-4) : Matrix (Fin 2) (Fin 2) ℚ) := by
  simp only [Units.val_mul, coe_lineHalfTurn, coe_translation, mul_fin_two]
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num

/-- On the projective line `s₀s₁s₂s₃` is the translation `z ↦ z - 4`. -/
theorem tileTwo_prod_smul (x : OnePoint ℚ) :
    (tileTwoHalfTurn 0 * tileTwoHalfTurn 1 * tileTwoHalfTurn 2 * tileTwoHalfTurn 3) • x =
      translation (-4) • x :=
  smul_eq_of_coe_eq_smul (by norm_num) tileTwo_prod x

/-- **The cusp element on the upper half-plane, `d = 2`.** `s₀(s₁(s₂(s₃(z)))) = z - 4`. -/
theorem tileTwo_halfTurn_comp {z : ℂ} (hz : 0 < z.im) :
    halfTurn 2 (lineBundle 2 0) (halfTurn 2 (lineBundle 2 1)
      (halfTurn 2 (lineBundle 2 2) (halfTurn 2 (lineBundle 2 3) z))) = z - 4 := by
  have hne : ∀ x : ℝ, z - x ≠ 0 := fun x h => by
    have := congrArg Complex.im h; simp at this; linarith
  have h3 : z - 3 ≠ 0 := by simpa using hne 3
  have h4 : z - 4 ≠ 0 := by simpa using hne 4
  have h72 : 2 * z - 7 ≠ 0 := by
    have := hne (7 / 2)
    intro h; apply this; push_cast; linear_combination h / 2
  rw [halfTurn_lineBundle, halfTurn_lineBundle, halfTurn_lineBundle, halfTurn_lineBundle]
  have e1 : (3 : ℂ) - 1 / (2 * (z - 3)) - 2 = (2 * z - 7) / (2 * (z - 3)) := by
    field_simp; ring
  rw [e1]
  have e2 : (2 : ℂ) - 1 / (2 * ((2 * z - 7) / (2 * (z - 3)))) - 1 = (z - 4) / (2 * z - 7) := by
    field_simp; ring
  rw [e2]
  have e3 : (1 : ℂ) - 1 / (2 * ((z - 4) / (2 * z - 7))) - 0 = -1 / (2 * (z - 4)) := by
    field_simp; ring
  rw [e3]
  field_simp
  ring

/-! ### The group of half-turns and the cusp element -/

/-- The cusp element `c = t₀t₁⋯t_{m-1}` of the free group on `m` twists, the product of the
generators in order. -/
def cuspWord (m : ℕ) : FreeGroup (Fin m) := FreeGroup.mk (List.ofFn fun i => (i, true))

/-- `c^n t₀ = (t₀t₁⋯t_m)^n t₀` as a word of `(m + 1)n + 1` positive letters. -/
theorem cuspWord_pow_mul_of (m n : ℕ) :
    cuspWord (m + 1) ^ n * FreeGroup.of 0 =
      FreeGroup.mk ((List.replicate n (List.ofFn fun i : Fin (m + 1) => (i, true))).flatten ++
        [(0, true)]) := by
  rw [cuspWord, FreeGroup.mk_pow, FreeGroup.of, FreeGroup.mul_mk]

/-- **The word `c^n t₀` is reduced, of length `(m + 1)n + 1`.** Its letters are all positive, so
it is its own normal form; for `d = 1` (`m + 1 = 3`) the length is `3n + 1`, for `d = 2`
(`m + 1 = 4`) it is `4n + 1`. -/
theorem length_toWord_cuspWord_pow_mul (m n : ℕ) :
    (cuspWord (m + 1) ^ n * FreeGroup.of 0).toWord.length = (m + 1) * n + 1 := by
  rw [cuspWord_pow_mul_of, FreeGroup.toWord_mk_of_forall_snd]
  · simp [List.length_flatten, List.map_replicate, List.sum_replicate, mul_comm]
  · intro p hp
    simp only [List.mem_append, List.mem_flatten, List.mem_replicate, List.mem_singleton] at hp
    rcases hp with ⟨l, ⟨_, rfl⟩, hl⟩ | rfl
    · simp only [List.mem_ofFn] at hl
      obtain ⟨i, rfl⟩ := hl
      rfl
    · rfl

/-- The representation of the free group on the three generators of a double plane by the
half-turns of the tile. -/
def tileOneGamma : FreeGroup (Fin 3) →* GL (Fin 2) ℚ :=
  FreeGroup.lift fun i => tileOneHalfTurn i

/-- The representation of the free group on the four generators of a quartic by the half-turns
of the tile. -/
def tileTwoGamma : FreeGroup (Fin 4) →* GL (Fin 2) ℚ :=
  FreeGroup.lift fun i => tileTwoHalfTurn i

/-- **The image of the cusp element, `d = 1`.** `c = t₀t₁t₂` acts on the projective line by
`z ↦ z - 3`. -/
theorem tileOneGamma_cusp_smul (x : OnePoint ℚ) :
    tileOneGamma (cuspWord 3) • x = translation (-3) • x := by
  have : cuspWord 3 = FreeGroup.of 0 * FreeGroup.of 1 * FreeGroup.of 2 := rfl
  have h : tileOneGamma (cuspWord 3) =
      tileOneHalfTurn 0 * tileOneHalfTurn 1 * tileOneHalfTurn 2 := by
    rw [this, map_mul, map_mul]
    simp [tileOneGamma]
  rw [h]
  exact smul_eq_of_coe_eq_smul (a := -1) (by norm_num) tileOne_prod x

/-- **The image of the cusp element, `d = 2`.** `c = t₀t₁t₂t₃` acts on the projective line by
`z ↦ z - 4`. -/
theorem tileTwoGamma_cusp_smul (x : OnePoint ℚ) :
    tileTwoGamma (cuspWord 4) • x = translation (-4) • x := by
  have : cuspWord 4 = FreeGroup.of 0 * FreeGroup.of 1 * FreeGroup.of 2 * FreeGroup.of 3 := rfl
  have h : tileTwoGamma (cuspWord 4) =
      tileTwoHalfTurn 0 * tileTwoHalfTurn 1 * tileTwoHalfTurn 2 * tileTwoHalfTurn 3 := by
    rw [this, map_mul, map_mul, map_mul]
    simp [tileTwoGamma]
  rw [h]
  exact tileTwo_prod_smul x

/-- The square of a line-bundle half-turn acts trivially on the projective line. -/
theorem lineHalfTurn_sq_smul (d : ℚ) (hd : d ≠ 0) (k : ℚ) (x : OnePoint ℚ) :
    (lineHalfTurn d hd k ^ 2) • x = x := by
  have hm : ((lineHalfTurn d hd k ^ 2 : GL (Fin 2) ℚ) : Matrix (Fin 2) (Fin 2) ℚ) =
      (-d) • ((1 : GL (Fin 2) ℚ) : Matrix (Fin 2) (Fin 2) ℚ) := by
    rw [sq, Units.val_mul]
    change halfTurnMatrix d (lineBundle d k) * halfTurnMatrix d (lineBundle d k) = _
    rw [halfTurnMatrix_mul_self (by simp [lineBundle])]
    simp
  rw [smul_eq_of_coe_eq_smul (neg_ne_zero.2 hd) hm x, one_smul]

/-- The squares `t_i²` of the generators act trivially on the half-plane, `d = 1`. -/
theorem tileOneGamma_sq_smul (i : Fin 3) (x : OnePoint ℚ) :
    tileOneGamma (FreeGroup.of i ^ 2) • x = x := by
  rw [map_pow, tileOneGamma, FreeGroup.lift_apply_of]
  exact lineHalfTurn_sq_smul _ _ _ x

/-- The squares `t_i²` of the generators act trivially on the half-plane, `d = 2`. -/
theorem tileTwoGamma_sq_smul (i : Fin 4) (x : OnePoint ℚ) :
    tileTwoGamma (FreeGroup.of i ^ 2) • x = x := by
  rw [map_pow, tileTwoGamma, FreeGroup.lift_apply_of]
  exact lineHalfTurn_sq_smul _ _ _ x

/-! ### Reflections on Mukai vectors -/

section Lattice

variable {R : Type*} [CommRing R]

/-- The reflection `ρ_δ = T_δ` on Mukai vectors in degree `d`. -/
local notation "ρ" d:max δ:max => BilinearForm.reflect (mukaiForm d) δ

/-- **The cusp element on classes, `d = 1`.** `ρ₀ρ₁ρ₂ = -(⊗𝒪(-3H))`: the product of the
reflections of `𝒪, 𝒪(H), 𝒪(2H)` is `(-1)^1` times the tensor product with `𝒪(-3H)`. -/
theorem reflect_tileOne_prod (v : MukaiVector R) :
    (ρ (1 : R) (lineBundle 1 0)) ((ρ (1 : R) (lineBundle 1 1)) ((ρ (1 : R) (lineBundle 1 2)) v)) =
      -tensorLineBundle 1 (-3) v := by
  ext <;> simp [bilinearFormReflect_apply, pairing, lineBundle] <;> ring

/-- **The cusp element on classes, `d = 2`.** `ρ₀ρ₁ρ₂ρ₃ = ⊗𝒪(-4H)`: the product of the
reflections of `𝒪, …, 𝒪(3H)` is `(-1)^2` times the tensor product with `𝒪(-4H)`. -/
theorem reflect_tileTwo_prod (v : MukaiVector R) :
    (ρ (2 : R) (lineBundle 2 0)) ((ρ (2 : R) (lineBundle 2 1))
      ((ρ (2 : R) (lineBundle 2 2)) ((ρ (2 : R) (lineBundle 2 3)) v))) =
      tensorLineBundle 2 (-4) v := by
  ext <;> simp [bilinearFormReflect_apply, pairing, lineBundle] <;> ring

/-- **The normal form of `T_{𝒪(3H)}` on classes, `d = 1`.** `T_{𝒪(3H)} = T₂⁻¹T₁⁻¹T₀T₁T₂`, so
`ρ_{𝒪(3H)} = ρ₂ρ₁ρ₀ρ₁ρ₂`. -/
theorem reflect_lineBundle_three (v : MukaiVector R) :
    (ρ (1 : R) (lineBundle 1 3)) v =
      (ρ (1 : R) (lineBundle 1 2)) ((ρ (1 : R) (lineBundle 1 1)) ((ρ (1 : R) (lineBundle 1 0))
        ((ρ (1 : R) (lineBundle 1 1)) ((ρ (1 : R) (lineBundle 1 2)) v)))) := by
  ext <;> simp [bilinearFormReflect_apply, pairing, lineBundle] <;> ring

/-- **The normal form of `T_{𝒪(-H)}` on classes, `d = 1`.** `T_{𝒪(-H)} = T₀T₁T₂T₁⁻¹T₀⁻¹`, so
`ρ_{𝒪(-H)} = ρ₀ρ₁ρ₂ρ₁ρ₀`. -/
theorem reflect_lineBundle_neg_one (v : MukaiVector R) :
    (ρ (1 : R) (lineBundle 1 (-1))) v =
      (ρ (1 : R) (lineBundle 1 0)) ((ρ (1 : R) (lineBundle 1 1)) ((ρ (1 : R) (lineBundle 1 2))
        ((ρ (1 : R) (lineBundle 1 1)) ((ρ (1 : R) (lineBundle 1 0)) v)))) := by
  ext <;> simp [bilinearFormReflect_apply, pairing, lineBundle] <;> ring

/-- **Line bundles move by the tensor product.** `τ_n ρ_{𝒪(kH)} τ_{-n} = ρ_{𝒪((k+n)H)}` with
`τ_n = ⊗𝒪(nH)`, in every degree: the lattice shadow of `T_{𝒪(kH)} = c^{-j} T_r c^j` for
`k = r + (m + 1)j`, since `c` acts as `±τ_{-(m+1)}` (`reflect_tileOne_prod`,
`reflect_tileTwo_prod`). -/
theorem reflect_lineBundle_add (d k n : R) (v : MukaiVector R) :
    tensorLineBundle d n ((ρ d (lineBundle d k)) (tensorLineBundle d (-n) v)) =
      (ρ d (lineBundle d (k + n))) v := by
  ext <;> simp [bilinearFormReflect_apply, pairing, lineBundle] <;> ring

/-- **The four bundles of rank two on a double plane.** The kernels and cokernels of the
evaluation maps between `𝒪, 𝒪(H), 𝒪(2H)` have classes `(2, -1, 1)`, `(2, 1, 1)`, `(2, 3, 5)`,
`(2, 5, 13)` and twists `T₀T₁T₀⁻¹`, `T₁T₂T₁⁻¹`, `T₁⁻¹T₀T₁`, `T₂⁻¹T₁T₂`; on classes, the
reflection in each is the conjugate reflection. -/
theorem reflect_tileOne_rankTwo (v : MukaiVector R) :
    (ρ (1 : R) ⟨2, -1, 1⟩) v = (ρ (1 : R) (lineBundle 1 0)) ((ρ (1 : R) (lineBundle 1 1))
      ((ρ (1 : R) (lineBundle 1 0)) v)) ∧
    (ρ (1 : R) ⟨2, 1, 1⟩) v = (ρ (1 : R) (lineBundle 1 1)) ((ρ (1 : R) (lineBundle 1 2))
      ((ρ (1 : R) (lineBundle 1 1)) v)) ∧
    (ρ (1 : R) ⟨2, 3, 5⟩) v = (ρ (1 : R) (lineBundle 1 1)) ((ρ (1 : R) (lineBundle 1 0))
      ((ρ (1 : R) (lineBundle 1 1)) v)) ∧
    (ρ (1 : R) ⟨2, 5, 13⟩) v = (ρ (1 : R) (lineBundle 1 2)) ((ρ (1 : R) (lineBundle 1 1))
      ((ρ (1 : R) (lineBundle 1 2)) v)) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> ext <;> simp [bilinearFormReflect_apply, pairing, lineBundle] <;>
    ring

/-- **Line bundles on a quartic.** `T_{𝒪(4H)} = T₃⁻¹T₂⁻¹T₁⁻¹T₀T₁T₂T₃` and
`T_{𝒪(-H)} = T₀T₁T₂T₃T₂⁻¹T₁⁻¹T₀⁻¹`, read on classes. -/
theorem reflect_tileTwo_lineBundle (v : MukaiVector R) :
    (ρ (2 : R) (lineBundle 2 4)) v =
      (ρ (2 : R) (lineBundle 2 3)) ((ρ (2 : R) (lineBundle 2 2)) ((ρ (2 : R) (lineBundle 2 1))
        ((ρ (2 : R) (lineBundle 2 0)) ((ρ (2 : R) (lineBundle 2 1)) ((ρ (2 : R) (lineBundle 2 2))
          ((ρ (2 : R) (lineBundle 2 3)) v)))))) ∧
    (ρ (2 : R) (lineBundle 2 (-1))) v =
      (ρ (2 : R) (lineBundle 2 0)) ((ρ (2 : R) (lineBundle 2 1)) ((ρ (2 : R) (lineBundle 2 2))
        ((ρ (2 : R) (lineBundle 2 3)) ((ρ (2 : R) (lineBundle 2 2)) ((ρ (2 : R) (lineBundle 2 1))
          ((ρ (2 : R) (lineBundle 2 0)) v)))))) := by
  have hb := mukaiForm_comm (2 : R)
  have hr : ∀ k : R, mukaiForm 2 (lineBundle 2 k) (lineBundle 2 k) = -2 :=
    fun k => isRoot_lineBundle 2 k
  constructor
  · rw [← BilinearForm.reflect_reflect_conj _ hb _ (hr 1),
      ← BilinearForm.reflect_reflect_conj _ hb _ (hr 2),
      ← BilinearForm.reflect_reflect_conj _ hb _ (hr 3)]
    have : (ρ (2 : R) (lineBundle 2 3)) ((ρ (2 : R) (lineBundle 2 2))
        ((ρ (2 : R) (lineBundle 2 1)) (lineBundle 2 0))) = -lineBundle 2 4 := by
      ext <;> simp [bilinearFormReflect_apply, pairing, lineBundle] <;> ring
    rw [this, BilinearForm.reflect_neg_left]
  · rw [← BilinearForm.reflect_reflect_conj _ hb _ (hr 2),
      ← BilinearForm.reflect_reflect_conj _ hb _ (hr 1),
      ← BilinearForm.reflect_reflect_conj _ hb _ (hr 0)]
    have : (ρ (2 : R) (lineBundle 2 0)) ((ρ (2 : R) (lineBundle 2 1))
        ((ρ (2 : R) (lineBundle 2 2)) (lineBundle 2 3))) = -lineBundle 2 (-1) := by
      ext <;> simp [bilinearFormReflect_apply, pairing, lineBundle] <;> ring
    rw [this, BilinearForm.reflect_neg_left]

/-- **The three bundles of rank three on a quartic**, of classes `(3, -1, 1)`, `(3, 2, 3)`,
`(3, 4, 11)`, with twists `T₀T₁T₀⁻¹`, `T₁T₂T₁⁻¹`, `T₁⁻¹T₀T₁`, read on classes. -/
theorem reflect_tileTwo_rankThree (v : MukaiVector R) :
    (ρ (2 : R) ⟨3, -1, 1⟩) v = (ρ (2 : R) (lineBundle 2 0)) ((ρ (2 : R) (lineBundle 2 1))
      ((ρ (2 : R) (lineBundle 2 0)) v)) ∧
    (ρ (2 : R) ⟨3, 2, 3⟩) v = (ρ (2 : R) (lineBundle 2 1)) ((ρ (2 : R) (lineBundle 2 2))
      ((ρ (2 : R) (lineBundle 2 1)) v)) ∧
    (ρ (2 : R) ⟨3, 4, 11⟩) v = (ρ (2 : R) (lineBundle 2 1)) ((ρ (2 : R) (lineBundle 2 0))
      ((ρ (2 : R) (lineBundle 2 1)) v)) := by
  refine ⟨?_, ?_, ?_⟩ <;> ext <;> simp [bilinearFormReflect_apply, pairing, lineBundle] <;> ring

end Lattice

end AlgebraicGeometry.K3.PicardRankOne
