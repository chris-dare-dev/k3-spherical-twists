/-
Copyright (c) 2026 Chris Dare. All rights reserved.
Released under the MIT license.
-/
import K3Twists.AlgebraicGeometry.Surface.K3.PicardRankOne.BundleTile
import K3Twists.AlgebraicGeometry.Surface.K3.PicardRankOne.CentralCharge

/-!
# The numbers of the double plane

A K3 surface with `Pic X = ℤH` and `H² = 2` (`d = 1`, a double plane). Its Mukai vectors are
triples `(r, c, s)` with `⟨v, w⟩ = 2cc' - rs' - r's`, a root has `⟨v, v⟩ = -2`, and the twist by
a spherical object of class `δ` acts on classes by the reflection `v ↦ v + ⟨δ, v⟩ δ`
(`BundleTile.reflectTriple 1`). The central charge at `z` is `Z_z(r, c, s) = 2cz - s - rz²`
(`charge 1 z`), and the hole of a root `(r, c, s)` with `r ≠ 0` is `(c + i)/r`.

Each statement below is a certified computation: the class arithmetic is checked by `decide`, the
complex arithmetic by `norm_num`. What these numbers are the masses, holes or walls *of* (stability
of the objects, their Harder–Narasimhan filtrations) is not asserted here.

* **Base point `z₀ = (1 + 4i)/3`.** The charges of `𝒪_X`, `𝒪_X(H)`, the bundle of class
  `(2, 1, 1)`, a point, and the bundle `M` of class `(2, -1, 1)`, with the moduli `√265/9`
  and `5√73/9`.
* **Two words.** `T_S T_L⁻¹` and `T_S⁻¹ T_L⁻¹` (`S = 𝒪_X[1]`, `L = 𝒪_X(H)`) both send `v(𝒪_x)` to
  `(1, -1, 1)`, `v(L[1]) = 3 v(S) + v(M[2])`, and the two masses `(19 + 5√73)/9` and
  `(47 + √265)/9`.
* **The hole of `M`.** It is `(-1 + i)/2`; in the chart `(Re z, |z|²)`, in which geodesics are
  straight lines, the line from `z' = 1/2 + 4i/5` to it meets `Re z = 0` at `|z|² = 139/200 < 1`,
  below the hole `i` of `𝒪_X`; at `z'` the charge of `𝒪_X(H)` is anticlockwise of that of `M[1]`.
* **Four twists.** The classes `(10, 23, 53)`, `(2, 5, 13)`, `(13, 31, 74)` of three spherical
  bundles and the isotropic `(9, 21, 49)` are images under reflections; the word sends `v(𝒪_x)` to
  the isotropic class `(576, 1320, 3025)`; the classes of the listed factors in each of the four
  chambers add up to it; `⟨v(L₃), T_{L₃}⁻¹(9, 21, 49)⟩ = 13`; and the walls `h = 1, 5/6, 5/7`
  pass through the hole of `(2, 5, 13)`, the cusp `7/3` and the hole of `(10, 23, 53)`.
* **The hole `i` of `𝒪_X`.** `|Z_i(v(𝒪_X(jH)))| = √5, √32` for `j = 1, 2`, and
  `-⟨v(𝒪_X), v(𝒪_X(jH))⟩ = 3, 6`.

Built by `lake test`.
-/

open Complex

namespace AlgebraicGeometry.K3.PicardRankOne.DoublePlaneExamples

/-! ### Charges at the base point -/

theorem charge_structureSheaf : charge 1 ζ ⟨1, 0, 1⟩ = 2 / 3 - 8 / 9 * I := by
  simp only [charge, ζ]; linear_combination (-16 / 9 : ℂ) * I_sq

theorem charge_lineBundle_one : charge 1 ζ ⟨1, 1, 2⟩ = 3 / 9 + 16 / 9 * I := by
  simp only [charge, ζ]; linear_combination (-16 / 9 : ℂ) * I_sq

theorem charge_rankTwo : charge 1 ζ ⟨2, 1, 1⟩ = 3 + 8 / 9 * I := by
  simp only [charge, ζ]; linear_combination (-32 / 9 : ℂ) * I_sq

theorem charge_M : charge 1 ζ ⟨2, -1, 1⟩ = 15 / 9 - 40 / 9 * I := by
  simp only [charge, ζ]; linear_combination (-32 / 9 : ℂ) * I_sq

theorem norm_charge_lineBundle_one : ‖charge 1 ζ ⟨1, 1, 2⟩‖ = Real.sqrt 265 / 9 := by
  rw [charge_lineBundle_one,
    show (3 / 9 + 16 / 9 * I : ℂ) = ((3 / 9 : ℝ) : ℂ) + ((16 / 9 : ℝ) : ℂ) * I by push_cast; ring,
    norm_add_mul_I, show (3 / 9 : ℝ) ^ 2 + (16 / 9) ^ 2 = 265 / 9 ^ 2 by norm_num,
    Real.sqrt_div' _ (by norm_num), Real.sqrt_sq (by norm_num)]

theorem norm_charge_M : ‖charge 1 ζ ⟨2, -1, 1⟩‖ = 5 * Real.sqrt 73 / 9 := by
  rw [charge_M,
    show (15 / 9 - 40 / 9 * I : ℂ) = ((15 / 9 : ℝ) : ℂ) + ((-40 / 9 : ℝ) : ℂ) * I by
      push_cast; ring,
    norm_add_mul_I, show (15 / 9 : ℝ) ^ 2 + (-40 / 9) ^ 2 = 5 ^ 2 * 73 / 9 ^ 2 by norm_num,
    Real.sqrt_div' _ (by norm_num), Real.sqrt_mul' _ (by norm_num), Real.sqrt_sq (by norm_num),
    Real.sqrt_sq (by norm_num)]

/-! ### Two words with the same action on the class of a point -/

/-- `T_S T_L⁻¹` and `T_S⁻¹ T_L⁻¹` act on classes as `ρ_S ρ_L`, with `v(S) = -(1, 0, 1)` and
`v(L) = (1, 1, 2)`; they send `(0, 0, 1)` to `(1, -1, 1)`. -/
theorem twoWords_class :
    BundleTile.reflectTriple 1 (-1, 0, -1) (BundleTile.reflectTriple 1 (1, 1, 2) (0, 0, 1)) = (1, -1, 1) := by
  decide

/-- The class identity of `0 → S^{⊕3} → L[1] → M[2] → 0`. -/
theorem twoWords_sequence_class :
    -((1, 1, 2) : ℤ × ℤ × ℤ) = (3 : ℤ) • ((-1, 0, -1) : ℤ × ℤ × ℤ) + (2, -1, 1) := by decide

/-- `M[2] = T_S(L[1])` on classes: the reflection of `v(L[1])` in `v(S)` is `v(M)`. -/
theorem twoWords_M_class : BundleTile.reflectTriple 1 (-1, 0, -1) (-1, -1, -2) = (2, -1, 1) := by decide

/-- The masses of the two images of `𝒪_x`: with factors `(M[2], 𝒪_x, S)` the mass is
`(19 + 5√73)/9`, and with factors `(S[1]^{⊕3}, L[1], T_S⁻¹(𝒪_x))` it is `(47 + √265)/9`. -/
theorem twoWords_masses :
    ‖charge 1 ζ ⟨2, -1, 1⟩‖ + (‖charge 1 ζ MukaiVector.point‖ + ‖charge 1 ζ classS‖) =
        (19 + 5 * Real.sqrt 73) / 9 ∧
      3 * ‖charge 1 ζ classS‖ + ‖charge 1 ζ ⟨1, 1, 2⟩‖ +
          ‖charge 1 ζ MukaiVector.point + charge 1 ζ classS‖ = (47 + Real.sqrt 265) / 9 := by
  constructor
  · rw [opening_mass_T, norm_charge_M]; ring
  · rw [opening_norm_S, norm_charge_lineBundle_one, opening_mass_Tinv]; ring

/-! ### The hole of `M` and the cut of `𝒪_X` -/

/-- `(-1 + i)/2` is the hole of `M`: `Z` vanishes there on `(2, -1, 1)`. -/
theorem charge_M_hole : charge 1 ((-1 + I) / 2) ⟨2, -1, 1⟩ = 0 := by
  simp only [charge]; linear_combination (-1 / 2 : ℂ) * I_sq

/-- In the chart `(Re z, |z|²)` the line from `z' = 1/2 + 4i/5`, at `(1/2, 89/100)`, to the hole
`(-1 + i)/2`, at `(-1/2, 1/2)`, meets `Re z = 0` at height `139/200 < 1`. -/
theorem visible_cut_crossing :
    let p : ℝ × ℝ := (1 / 2, 89 / 100)
    let h : ℝ × ℝ := (-1 / 2, 1 / 2)
    p.1 + (1 / 2) * (h.1 - p.1) = 0 ∧ p.2 + (1 / 2) * (h.2 - p.2) = 139 / 200 ∧
      (139 / 200 : ℝ) < 1 := by
  norm_num

theorem normSq_z' : normSq (1 / 2 + 4 / 5 * I) = 89 / 100 := by
  rw [normSq_apply]; simp; norm_num

theorem normSq_hole_M : normSq ((-1 + I) / 2) = 1 / 2 := by
  rw [normSq_apply]; simp; norm_num

/-- At `z' = 1/2 + 4i/5` the charges of `L = 𝒪_X(H)` and of `M[1]`, of class `(-2, 1, -1)`, both
lie in the upper half-plane, and `Z(L)` is anticlockwise of `Z(M[1])`:
`Re Z(M[1]) Im Z(L) - Im Z(M[1]) Re Z(L) = 366/125 > 0`. So the subobject `L` of `M[1]` from the
twist triangle has the larger phase. -/
theorem visible_phase_compare :
    charge 1 (1 / 2 + 4 / 5 * I) ⟨1, 1, 2⟩ = -61 / 100 + 4 / 5 * I ∧
      charge 1 (1 / 2 + 4 / 5 * I) ⟨-2, 1, -1⟩ = 61 / 50 + 16 / 5 * I ∧
      (61 / 50 : ℝ) * (4 / 5) - 16 / 5 * (-61 / 100) = 366 / 125 := by
  refine ⟨?_, ?_, by norm_num⟩ <;> simp only [charge]
  · linear_combination (-16 / 25 : ℂ) * I_sq
  · linear_combination (32 / 25 : ℂ) * I_sq

/-! ### Four twists -/

/-- `v(𝒪_X(mH)) = (1, m, m² + 1)`. -/
def lb (m : ℤ) : ℤ × ℤ × ℤ := (1, m, m ^ 2 + 1)

/-- The pairing `2cc' - rs' - r's`. -/
def pair (v w : ℤ × ℤ × ℤ) : ℤ := 2 * v.2.1 * w.2.1 - v.1 * w.2.2 - w.1 * v.2.2

theorem fourTwists_classes :
    -BundleTile.reflectTriple 1 (lb 2) (lb (-1)) = ((10, 23, 53) : ℤ × ℤ × ℤ) ∧
      -BundleTile.reflectTriple 1 (lb 2) (lb 1) = ((2, 5, 13) : ℤ × ℤ × ℤ) ∧
      BundleTile.reflectTriple 1 (lb 2) (BundleTile.reflectTriple 1 (lb (-1)) (lb (-2))) = (13, 31, 74) ∧
      BundleTile.reflectTriple 1 (lb 2) (BundleTile.reflectTriple 1 (lb (-1)) (0, 0, 1)) = (9, 21, 49) ∧
      lb 3 = (1, 3, 10) := by
  decide

theorem fourTwists_roots :
    pair (10, 23, 53) (10, 23, 53) = -2 ∧ pair (2, 5, 13) (2, 5, 13) = -2 ∧
      pair (13, 31, 74) (13, 31, 74) = -2 ∧ pair (1, 3, 10) (1, 3, 10) = -2 ∧
      pair (9, 21, 49) (9, 21, 49) = 0 := by
  decide

/-- `W = T₂⁻¹ T₋₁⁻¹ T₁⁻¹ T₋₂` sends `v(𝒪_x)` to the isotropic class `(576, 1320, 3025)`. -/
theorem fourTwists_word :
    BundleTile.reflectTriple 1 (lb 2) (BundleTile.reflectTriple 1 (lb (-1)) (BundleTile.reflectTriple 1 (lb 1)
      (BundleTile.reflectTriple 1 (lb (-2)) (0, 0, 1)))) = (576, 1320, 3025) ∧
      pair (576, 1320, 3025) (576, 1320, 3025) = 0 := by
  decide

/-- `g = ⟨v(L), v(U)⟩ = 13` for `U = T_L⁻¹(F_x)`. -/
theorem fourTwists_g : pair (1, 3, 10) (BundleTile.reflectTriple 1 (1, 3, 10) (9, 21, 49)) = 13 := by
  decide

/-- `Ḡ = T_L⁻¹ G` on classes. -/
def bar (v : ℤ × ℤ × ℤ) : ℤ × ℤ × ℤ := BundleTile.reflectTriple 1 (1, 3, 10) v

/-- In each of the four chambers the classes of the listed factors, with multiplicities and
shifts, add up to `v(E) = (576, 1320, 3025)`. -/
theorem fourTwists_chamber_sums :
    let A : ℤ × ℤ × ℤ := (10, 23, 53)
    let B : ℤ × ℤ × ℤ := (2, 5, 13)
    let K : ℤ × ℤ × ℤ := (13, 31, 74)
    let F : ℤ × ℤ × ℤ := (9, 21, 49)
    let L : ℤ × ℤ × ℤ := (1, 3, 10)
    (-6 : ℤ) • A + B + F + (66 : ℤ) • A + (-11 : ℤ) • B - K = (576, 1320, 3025) ∧
      (-6 : ℤ) • A + bar B + (3 : ℤ) • L + F + (66 : ℤ) • A + (-11 : ℤ) • bar B - bar K + (-51 : ℤ) • L =
        (576, 1320, 3025) ∧
      (-6 : ℤ) • A + bar B + bar F + (16 : ℤ) • L + (66 : ℤ) • A + (-11 : ℤ) • bar B - bar K + (-51 : ℤ) • L =
        (576, 1320, 3025) ∧
      (-6 : ℤ) • bar A + (-90 : ℤ) • L + bar B + bar F + (66 : ℤ) • bar A + (1006 : ℤ) • L + (-11 : ℤ) • bar B - bar K +
        (-51) • L = (576, 1320, 3025) := by
  decide

/-- The wall function `h(u + ia) = ((u - 3)² + a² - 1)/(u - 3)`. -/
noncomputable def wallH (u a : ℝ) : ℝ := ((u - 3) ^ 2 + a ^ 2 - 1) / (u - 3)

/-- The walls `h = 1, 5/6, 5/7` pass through the hole `(5 + i)/2` of `(2, 5, 13)`, the cusp
`21/9 = 7/3` of `(9, 21, 49)` and the hole `(23 + i)/10` of `(10, 23, 53)`. -/
theorem fourTwists_walls :
    wallH (5 / 2) (1 / 2) = 1 ∧ wallH (7 / 3) 0 = 5 / 6 ∧ wallH (23 / 10) (1 / 10) = 5 / 7 := by
  refine ⟨?_, ?_, ?_⟩ <;> norm_num [wallH]

theorem fourTwists_holes :
    charge 1 ((5 + I) / 2) ⟨2, 5, 13⟩ = 0 ∧ charge 1 ((23 + I) / 10) ⟨10, 23, 53⟩ = 0 ∧
      charge 1 (3 + I) ⟨1, 3, 10⟩ = 0 ∧ charge 1 (7 / 3) ⟨9, 21, 49⟩ = 0 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [charge]
  · linear_combination (-1 / 2 : ℂ) * I_sq
  · linear_combination (-1 / 10 : ℂ) * I_sq
  · linear_combination (-1 : ℂ) * I_sq
  · ring

/-! ### At the hole `i` of `𝒪_X` -/

theorem charge_I_structureSheaf : charge 1 I ⟨1, 0, 1⟩ = 0 := by
  simp only [charge]; linear_combination (-1 : ℂ) * I_sq

theorem norm_charge_I_lineBundle_one : ‖charge 1 I ⟨1, 1, 2⟩‖ = Real.sqrt 5 := by
  have : charge 1 I ⟨1, 1, 2⟩ = ((-1 : ℝ) : ℂ) + ((2 : ℝ) : ℂ) * I := by
    simp only [charge]; push_cast; linear_combination (-1 : ℂ) * I_sq
  rw [this, norm_add_mul_I]; norm_num

theorem norm_charge_I_lineBundle_two : ‖charge 1 I ⟨1, 2, 5⟩‖ = Real.sqrt 32 := by
  have : charge 1 I ⟨1, 2, 5⟩ = ((-4 : ℝ) : ℂ) + ((4 : ℝ) : ℂ) * I := by
    simp only [charge]; push_cast; linear_combination (-1 : ℂ) * I_sq
  rw [this, norm_add_mul_I]; norm_num

/-- `-⟨v(𝒪_X), v(𝒪_X(jH))⟩ = 2 + j²` is `3` and `6` for `j = 1, 2`. -/
theorem neg_pairing_structureSheaf_lineBundle :
    -MukaiVector.pairing (1 : ℤ) (MukaiVector.lineBundle 1 0) (MukaiVector.lineBundle 1 1) = 3 ∧
      -MukaiVector.pairing (1 : ℤ) (MukaiVector.lineBundle 1 0) (MukaiVector.lineBundle 1 2) =
        6 := by
  simp [MukaiVector.pairing_lineBundle]

end AlgebraicGeometry.K3.PicardRankOne.DoublePlaneExamples
