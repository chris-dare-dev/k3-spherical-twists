/-
Copyright (c) 2026 Chris Dare. All rights reserved.
Released under the MIT license.
-/
import K3Twists.Combinatorics.DT.OneVertex
import K3Twists.Combinatorics.DT.Quivers
import K3Twists.Combinatorics.Enumerative.PlanePartition

/-!
# The Jordan quiver against plane partitions

The framed multiplier of the Jordan quiver (`jordanBPS`, `Ω_n = -1` in every degree) with
framing `1` has exponents `-n`, so it is MacMahon's function `M(x) = ∏_{n ≥ 1} (1 - x^n)^{-n}`,
and in the geometric variables `Z_1(y) = M(-y)`. The coefficient of `y^n` should therefore be
`(-1)^n pp(n)`, with `pp(n)` the number of plane partitions of `n`. That is the degree-zero
Donaldson–Thomas series of a point of a threefold, with the Behrend weight of the Hilbert scheme
(Behrend–Fantechi, *Symmetric obstruction theories and Hilbert schemes of points on threefolds*,
Algebra Number Theory 2 (2008), Theorem 4.11), and it tests the sign conventions of
`Combinatorics/DT/FramedMultiplier.lean` independently of the quiver computations of
`Combinatorics/DT/Quivers.lean`.

This file checks the coefficient in degrees `n ≤ 6` against the verified enumerator of plane
partitions (`coeff_Z_jordan_eq_count`): both sides are computed by `decide`. MacMahon's
generating function in all degrees is cited, not formalized, and that the series counts the
Hilbert scheme of points stays a citation.

## Main results

* `coeff_Z_jordan_eq_count`: `[y^n] Z_1 = (-1)^n pp(n)` for `n ≤ 6`;
* `Z_neg_const_eq_pow`: for constant invariants `Ω = -χ`, `Z_w = (Z_w^{Ω = -1})^χ`; for the
  Jordan quiver `Z_1(y)^χ` is the series of a support of Euler characteristic `χ`, with cyclic
  BPS exponents `-χ` in every degree;
* `jordan_specified_zero_cycle`: the weighted values `6` and `9` of the specified zero-cycles
  `3p + q` and `2p + 2q` at two distinct points, `(-1)^{Σ m_j} ∏_j pp(m_j)`, as products of the
  coefficients of `Z_1`.
-/

open Finset

namespace MvPowerSeries.FramedMultiplier

variable {R : Type*} [CommRing R]

/-- **Constant invariants.** If `Ω = -χ` in every degree, the framed series is the `χ`-th power
of the series with `Ω = -1`. -/
theorem Z_neg_const_eq_pow {σ : Type*} (w : σ → ℕ) (χ : ℕ) :
    Z (R := R) w (fun _ => -(χ : ℤ)) = Z w (fun _ => -1) ^ χ := by
  rw [Z, Z, ← map_pow]
  congr 1
  rw [framedS, framedS, ← S_nsmul]
  congr 1
  funext α
  simp only [Pi.smul_apply, nsmul_eq_mul]
  ring

/-- For the Jordan quiver, `Z_1(y)^χ` is the framed series with `Ω_n = -χ` in every degree. -/
theorem Z_neg_const_eq_jordan_pow (χ : ℕ) :
    Z (R := R) (σ := Unit) 1 (fun _ => -(χ : ℤ)) = Z 1 jordanBPS ^ χ :=
  Z_neg_const_eq_pow 1 χ

/-- The exponents of the Jordan multiplier with framing `1` are `-n`. -/
theorem jordan_exponent (u : ℕ) :
    pair (fun _ => ((1 : Unit → ℕ) () : ℤ)) (mk1 u) * jordanBPS (mk1 u) = -(u : ℤ) := by
  simp [pair_mk1, jordanBPS]

/-- The coefficient of `y^n` in `Z_1` is `(-1)^n` times that of `x^n` in the framed series. -/
theorem coeff_Z_one (Ω : (Unit →₀ ℕ) → ℤ) (n : ℕ) :
    coeff (mk1 n) (Z (R := R) 1 Ω) =
      (-1) ^ n * coeff (mk1 n) (framedS (R := R) (fun _ => 1) Ω) := by
  rw [Z, coeff_rescale, Finsupp.prod_single_index (by simp)]
  simp [eps]

/-- The first seven coefficients of MacMahon's function `∏_{n ≥ 1} (1 - x^n)^{-n}`, computed from
the exponents. -/
theorem boxModel_jordan :
    Trunc.boxModel (R := ℤ) (fun u => -(u : ℤ)) 6 =
      (List.range 7).map fun n => (PlanePartition.count n : ℤ) := by
  decide +kernel

/-- **The Jordan quiver against plane partitions.** The coefficient of `y^n` in the geometric
framed series of the Jordan quiver with framing `1` is `(-1)^n pp(n)` for `n ≤ 6`, where `pp(n)`
is the number of plane partitions of `n` (`PlanePartition.count`, a verified enumerator of the
lower sets of `ℕ³`). -/
theorem coeff_Z_jordan_eq_count {n : ℕ} (hn : n ≤ 6) :
    coeff (mk1 n) (Z (R := ℤ) 1 jordanBPS) = (-1) ^ n * PlanePartition.count n := by
  rw [coeff_Z_one, framedS, coeff_S_mk1 _ _ jordan_exponent hn, boxModel_jordan,
    List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range (by omega)]
  rfl

/-- The coefficients of `Z_1` in degrees `0, …, 6`: `1, -1, 3, -6, 13, -24, 48`. -/
theorem coeff_Z_jordan_le_six :
    (List.range 7).map (fun n => coeff (mk1 n) (Z (R := ℤ) 1 jordanBPS)) =
      [1, -1, 3, -6, 13, -24, 48] := by
  have h : ∀ n ∈ List.range 7, coeff (mk1 n) (Z (R := ℤ) 1 jordanBPS) =
      (-1) ^ n * PlanePartition.count n := fun n hn =>
    coeff_Z_jordan_eq_count (by have := List.mem_range.1 hn; omega)
  rw [List.map_congr_left h]
  decide +kernel

/-- **The specified zero-cycles `3p + q` and `2p + 2q`.** At a zero-cycle `∑_j m_j p_j` with
distinct points the weighted Euler value is `(-1)^{Σ m_j} ∏_j pp(m_j)`, the product of the
coefficients of `Z_1` in the degrees `m_j`; at `3p + q` and `2p + 2q` it is `6` and `9`. -/
theorem jordan_specified_zero_cycle :
    coeff (mk1 3) (Z (R := ℤ) 1 jordanBPS) * coeff (mk1 1) (Z (R := ℤ) 1 jordanBPS) = 6 ∧
      coeff (mk1 2) (Z (R := ℤ) 1 jordanBPS) * coeff (mk1 2) (Z (R := ℤ) 1 jordanBPS) = 9 := by
  rw [coeff_Z_jordan_eq_count (by norm_num), coeff_Z_jordan_eq_count (by norm_num),
    coeff_Z_jordan_eq_count (by norm_num)]
  decide +kernel

end MvPowerSeries.FramedMultiplier
