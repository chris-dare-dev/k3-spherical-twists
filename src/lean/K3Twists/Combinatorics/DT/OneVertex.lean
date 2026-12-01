/-
Copyright (c) 2026 Chris Dare. All rights reserved.
Released under the MIT license.
-/
import K3Twists.Combinatorics.DT.TwoVertex

/-!
# Coefficients of the framed multiplier on one vertex

On one vertex the exponent vectors are the natural numbers `n`, written `mk1 n`. The truncation
`trunc N f` is the list of the coefficients of `f` in degrees `0, …, N`. Multiplying by
`1 - x^u` or by its inverse acts on these lists by an explicit recursion (`trunc_mul_one_sub`,
`trunc_mul_inv_unitX`), so the first `N + 1` coefficients of the framed multiplier are a
computable list of the exponents in degrees at most `N` (`trunc_S`). It is the one-vertex
analogue of `coeff_S_mk2`; the coefficients are lists rather than functions, so that a closed
term is evaluated by `decide` without recomputing the inner factors at every degree.

## Main results

* `trunc_mul_factor`: the action of one factor `(1 - x^u)^{e_u}` on truncations;
* `trunc_S`, `coeff_S_mk1`: the coefficients of `S_e` in degrees at most `N` are the entries of
  the computable list `Trunc.boxModel ε N`, where `ε` gives the exponents;
* `S_nsmul`: `S_{n e} = (S_e)^n`.
-/

open Finset

namespace MvPowerSeries.FramedMultiplier

variable {R : Type*} [CommRing R]

/-- `S_{n e} = (S_e)^n` for a natural number `n`. -/
theorem S_nsmul {σ : Type*} (n : ℕ) (e : (σ →₀ ℕ) → ℤ) : S (R := R) (n • e) = S e ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [succ_nsmul, S_add, ih, pow_succ]

section OneVertex

/-- The exponent `n` on one vertex. -/
noncomputable abbrev mk1 (n : ℕ) : Unit →₀ ℕ := Finsupp.single () n

theorem mk1_le_mk1 {m n : ℕ} : mk1 m ≤ mk1 n ↔ m ≤ n :=
  Finsupp.single_le_single

theorem mk1_sub_mk1 (m n : ℕ) : mk1 n - mk1 m = mk1 (n - m) :=
  (Finsupp.single_tsub).symm

theorem nsmul_mk1 (k u : ℕ) : k • mk1 u = mk1 (k * u) := by
  simp [mk1, Finsupp.smul_single]

theorem eq_mk1 (d : Unit →₀ ℕ) : d = mk1 (d ()) :=
  Finsupp.ext fun i => by cases i; simp

theorem mk1_eq_zero_iff {n : ℕ} : mk1 n = 0 ↔ n = 0 :=
  Finsupp.single_eq_zero

theorem pair_mk1 (p : Unit → ℤ) (n : ℕ) : pair p (mk1 n) = p () * n :=
  pair_single p () n

/-- The coefficients of a one-variable series in degrees `0, …, N`. -/
noncomputable def trunc (N : ℕ) (f : MvPowerSeries Unit R) : List R :=
  (List.range (N + 1)).map fun n => coeff (mk1 n) f

theorem getD_trunc {N n : ℕ} (hn : n ≤ N) (f : MvPowerSeries Unit R) :
    (trunc N f).getD n 0 = coeff (mk1 n) f := by
  simp [trunc, List.getD_eq_getElem?_getD, List.getElem?_range (by omega : n < N + 1)]

theorem trunc_congr {N : ℕ} {f g : MvPowerSeries Unit R}
    (h : ∀ n ≤ N, coeff (mk1 n) f = coeff (mk1 n) g) : trunc N f = trunc N g := by
  refine List.map_congr_left fun n hn => h n ?_
  have := List.mem_range.1 hn
  omega

namespace Trunc

/-- The truncation of `1`. -/
def one (N : ℕ) : List R := (List.range (N + 1)).map fun n => if n = 0 then 1 else 0

/-- Multiplication by `1 - x^u`. -/
def mulOneSub (N u : ℕ) (L : List R) : List R :=
  (List.range (N + 1)).map fun n => L.getD n 0 - if u ≤ n then L.getD (n - u) 0 else 0

/-- Multiplication by `(1 - x^u)⁻¹`, for `u ≠ 0`. -/
def divOneSub (N u : ℕ) (L : List R) : List R :=
  (List.range (N + 1)).map fun n => ((List.range (n + 1)).map fun k =>
    if k * u ≤ n then L.getD (n - k * u) 0 else 0).sum

/-- Multiplication by `(1 - x^u)^m` for an integer `m`. -/
def mulFactor (N u : ℕ) : ℤ → List R → List R
  | .ofNat m => (mulOneSub N u)^[m]
  | .negSucc m => (divOneSub N u)^[m + 1]

/-- The truncation of the product of all factors `(1 - x^u)^{ε u}` with `1 ≤ u ≤ N`. -/
def boxModel (ε : ℕ → ℤ) (N : ℕ) : List R :=
  (List.range (N + 1)).foldr (fun u L => mulFactor N u (if u = 0 then 0 else ε u) L) (one N)

end Trunc

theorem trunc_one (N : ℕ) : trunc N (1 : MvPowerSeries Unit R) = Trunc.one N := by
  classical
  refine List.map_congr_left fun n _ => ?_
  simp [coeff_one]

theorem trunc_mul_one_sub (N : ℕ) (f : MvPowerSeries Unit R) (u : ℕ) :
    trunc N (f * (1 - monomial (mk1 u) 1)) = Trunc.mulOneSub N u (trunc N f) := by
  refine List.map_congr_left fun n hn => ?_
  have hn : n ≤ N := by have := List.mem_range.1 hn; omega
  simp only [mul_sub, mul_one, map_sub, coeff_mul_monomial, mk1_le_mk1, mk1_sub_mk1,
    getD_trunc hn]
  split_ifs with h
  · rw [getD_trunc (by omega)]
  · rfl

theorem trunc_mul_inv_unitX (N : ℕ) (f : MvPowerSeries Unit R) {u : ℕ} (α : Pos Unit)
    (hα : α.1 = mk1 u) :
    trunc N (f * (↑(unitX (R := R) α)⁻¹ : MvPowerSeries Unit R)) =
      Trunc.divOneSub N u (trunc N f) := by
  have hu : u ≠ 0 := fun h => α.2 (by rw [hα, h]; exact mk1_eq_zero_iff.2 rfl)
  refine List.map_congr_left fun n hn => ?_
  have hn : n ≤ N := by have := List.mem_range.1 hn; omega
  have hN : ¬(n + 1) • α.1 ≤ mk1 n := by
    rw [hα, nsmul_mk1, mk1_le_mk1]
    have : n + 1 ≤ (n + 1) * u := Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero hu)
    omega
  rw [coeff_mul_inv_unitX f α (mk1 n) hN, ← sum_range_eq_list_sum]
  refine sum_congr rfl fun k _ => ?_
  simp only [hα, nsmul_mk1, mk1_le_mk1, mk1_sub_mk1]
  split_ifs with h
  · rw [getD_trunc (by omega)]
  · rfl

/-- The action of one factor `(1 - x^α)^{e_α}`, `α = u`, on truncations. -/
theorem trunc_mul_factor (N : ℕ) (f : MvPowerSeries Unit R) (e : (Unit →₀ ℕ) → ℤ) {u : ℕ}
    (α : Pos Unit) (hα : α.1 = mk1 u) :
    trunc N (f * factor e α) = Trunc.mulFactor N u (e α.1) (trunc N f) := by
  rw [factor]
  generalize e α.1 = n
  cases n with
  | ofNat n =>
    induction n generalizing f with
    | zero => simp [Trunc.mulFactor]
    | succ n ih =>
      have : ((unitX (R := R) α ^ (Int.ofNat (n + 1)) : (MvPowerSeries Unit R)ˣ) :
          MvPowerSeries Unit R) =
          (↑(unitX (R := R) α ^ (Int.ofNat n)) : MvPowerSeries Unit R) *
            (1 - monomial (mk1 u) (1 : R)) := by
        rw [← hα, ← unitX_val (R := R), ← Units.val_mul, ← zpow_add_one]
        rfl
      rw [this, ← mul_assoc, trunc_mul_one_sub, ih]
      simp only [Trunc.mulFactor, Function.iterate_succ_apply']
  | negSucc n =>
    induction n generalizing f with
    | zero => simp [Trunc.mulFactor, trunc_mul_inv_unitX N f α hα]
    | succ n ih =>
      have : ((unitX (R := R) α ^ (Int.negSucc (n + 1)) : (MvPowerSeries Unit R)ˣ) :
          MvPowerSeries Unit R) =
          (↑(unitX (R := R) α ^ (Int.negSucc n)) : MvPowerSeries Unit R) *
            (↑(unitX (R := R) α)⁻¹ : MvPowerSeries Unit R) := by
        rw [← Units.val_mul, ← zpow_sub_one]
        rfl
      rw [this, ← mul_assoc, trunc_mul_inv_unitX N _ α hα, ih]
      simp only [Trunc.mulFactor, Function.iterate_succ_apply']

/-- The truncation of `f` times a list product, by folding the actions of the factors. -/
theorem trunc_mul_list_prod (N : ℕ) {ι : Type*} (L : List ι) (G : ι → MvPowerSeries Unit R)
    (op : ι → List R → List R) (hop : ∀ c g, trunc N (g * G c) = op c (trunc N g))
    (f : MvPowerSeries Unit R) :
    trunc N (f * (L.map G).prod) = L.foldr op (trunc N f) := by
  induction L generalizing f with
  | nil => simp
  | cons c L ih =>
    have h : f * (G c * (L.map G).prod) = f * (L.map G).prod * G c := by ring
    rw [List.map_cons, List.prod_cons, List.foldr_cons, h, hop, ih]

/-- **Coefficients of the multiplier on one vertex.** If `ε` gives the exponents,
`e (mk1 u) = ε u`, the coefficients of `S_e` in degrees `0, …, N` are the computable list
`Trunc.boxModel ε N`. -/
theorem trunc_S (e : (Unit →₀ ℕ) → ℤ) (ε : ℕ → ℤ) (he : ∀ u, e (mk1 u) = ε u) (N : ℕ) :
    trunc N (S (R := R) e) = Trunc.boxModel ε N := by
  classical
  -- the factor of the exponent `u`, `1` at `0`
  let F : ℕ → MvPowerSeries Unit R := fun u =>
    if h : u = 0 then 1 else factor e ⟨mk1 u, fun h' => h (mk1_eq_zero_iff.1 h')⟩
  have hF : ∀ u g, trunc N (g * F u) =
      Trunc.mulFactor N u (if u = 0 then 0 else ε u) (trunc N g) := by
    intro u g
    by_cases h : u = 0
    · subst h
      simp [F, Trunc.mulFactor]
    · simp only [F, h, dite_false, ↓reduceIte]
      rw [trunc_mul_factor N g e _ rfl, he]
  have hbox : ∏ α ∈ box (mk1 N), factor (R := R) e α = ∏ u ∈ range (N + 1), F u := by
    refine prod_bij_ne_one (fun α _ _ => α.1 ()) ?_ ?_ ?_ ?_
    · intro α hα _
      have := mem_box.1 hα
      rw [eq_mk1 α.1, mk1_le_mk1] at this
      simp only [mem_range]
      omega
    · intro α _ _ β _ _ h
      exact Subtype.ext ((eq_mk1 α.1).trans (h ▸ (eq_mk1 β.1).symm))
    · intro u hu hne
      have h : u ≠ 0 := fun h => hne (by simp [F, h])
      refine ⟨⟨mk1 u, fun h' => h (mk1_eq_zero_iff.1 h')⟩, ?_, ?_, by simp⟩
      · exact mem_box.2 (mk1_le_mk1.2 (by simp only [mem_range] at hu; omega))
      · simpa [F, h] using hne
    · intro α _ _
      have h : α.1 () ≠ 0 := fun h => α.2 (by rw [eq_mk1 α.1, h]; exact mk1_eq_zero_iff.2 rfl)
      simp only [F, h, dite_false]
      congr 1
      exact Subtype.ext (eq_mk1 α.1)
  have hcoeff := S_coeffEqOn_prod (R := R) e (mk1 N) (box (mk1 N)) subset_rfl
  rw [trunc_congr fun n hn => hcoeff (mk1 n) (Set.mem_Iic.2 (mk1_le_mk1.2 hn)), hbox,
    prod_range_eq_list_prod]
  have := trunc_mul_list_prod N (List.range (N + 1)) F
    (fun u T => Trunc.mulFactor N u (if u = 0 then 0 else ε u) T) (fun u g => hF u g) 1
  rw [one_mul, trunc_one] at this
  exact this

/-- The coefficient of `S_e` in degree `n ≤ N` is the `n`-th entry of `Trunc.boxModel ε N`. -/
theorem coeff_S_mk1 (e : (Unit →₀ ℕ) → ℤ) (ε : ℕ → ℤ) (he : ∀ u, e (mk1 u) = ε u) {n N : ℕ}
    (hn : n ≤ N) : coeff (mk1 n) (S (R := R) e) = (Trunc.boxModel ε N).getD n 0 := by
  rw [← trunc_S e ε he N, getD_trunc hn]

end OneVertex

end MvPowerSeries.FramedMultiplier
