/-
Copyright (c) 2026 Chris Dare. All rights reserved.
Released under the MIT license.
-/
import K3Twists.GroupTheory.Coxeter.GeometricRepresentation
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# The row series of a transported point and its transition under a deep tilt

On a K3 surface with a chain of `(-2)`-curves `C₁, C₂, C_B` and the threefold `X × T`, the
charges of the curve sheaves `𝒪_{C₁}(-1)`, `𝒪_{C₂}(-1)`, `𝒪_{C_B}(-1)` and of a point are
`a, b, c, f`, the standard basis of `ℤ⁴` here, and `d = a + b`. For the word
`W = z^k T₂^m`, `z = (T₁T₂T₁)²`, the ordinary cohomology sheaves of `W k_x` form **rows**: in
degree `-1` one summand of charge `d - f`; in degrees `0, …, 2k - 2` two summands of charge `d`;
in degree `2k - 1` summands of charges `d` and `b`; in degrees `2k, …, 2k + m - 2` two of charge
`b`; in degree `2k + m - 1` one of charge `b`. A row with `r` summands and charge `γ` contributes
`r X^{c + γ}` to the framed Hall series. This file takes that row rule as the definition
(`rows`, `rowSeries`) and proves the arithmetic that is read off it:

* the closed form `X^c (X^{d - f} + (4k - 2) X^{2d} + 2 X^{d + b} + (2m - 2) X^{2b} + X^b)`
  (`rowSeries_eq`);
* the alternating sum of the row charges is `f`, the class of the point (`alternating_class`);
* the unsigned sum of the curve cycles is `4k (C₁ + C₂) + 2m C₂` (`cycle_sum`);
* **the transition under the deep tilt** (`mapDomain_rowSeries`): with `s_b` the reflection in
  `b` (`sb`, the simple reflection of `CoxeterMatrix.stdReflect`),
  `(s_b)_* S(k, 2ℓ - ε) = (s_b)_* S(k, 2ℓ) - 2ε X^{c - b}`;
* the coefficient changes `(-4p, -2r)` of a change of winding origin, and their additivity
  (`winding_change`, `winding_change_add`);
* the normalized limits `t (4k - 2) → 4κ` and `t² (4ℓ - 2) → 4η` when `kt → κ`, `ℓt² → η`
  and `t → 0` (`tendsto_first`, `tendsto_second`).

The series is a finitely supported function of the charge: the coefficients of an element of the
group algebra `ℤ[ℤ⁴]`. Only the arithmetic of the row rule is formalized. That the rows are the
cohomology sheaves of `W k_x`, that a row with `r` summands integrates to `r`, and the mass limits
these coefficients are compared with are not statements of this file.
-/

open Filter Topology

namespace RowSeries

/-- The charge lattice `ℤ⁴`, with basis `a, b, c, f`. -/
abbrev Charge := Fin 4 → ℤ

/-- The charge of `𝒪_{C₁}(-1)`. -/
def a : Charge := ![1, 0, 0, 0]

/-- The charge of `𝒪_{C₂}(-1)`, the deep simple. -/
def b : Charge := ![0, 1, 0, 0]

/-- The charge of `𝒪_{C_B}(-1)`, the kernel of the framed extensions. -/
def c : Charge := ![0, 0, 1, 0]

/-- The charge of a point. -/
def f : Charge := ![0, 0, 0, 1]

/-- `d = a + b`. -/
def d : Charge := a + b

/-- **The row rule**: the rows of `z^k T₂^m k_x`, each a degree and the charges of its summands. -/
def rows (k m : ℕ) : List (ℤ × List Charge) :=
  [(-1, [d - f])] ++ (List.range (2 * k - 1)).map (fun i : ℕ => ((i : ℤ), [d, d])) ++
    [(2 * (k : ℤ) - 1, [d, b])] ++
    (List.range (m - 1)).map (fun i : ℕ => (2 * (k : ℤ) + i, [b, b])) ++
    [(2 * (k : ℤ) + m - 1, [b])]

/-- **The row series** `S(k, m)`: a row with `r` summands of total charge `γ` contributes
`r X^{c + γ}`. -/
noncomputable def rowSeries (k m : ℕ) : Charge →₀ ℤ :=
  ((rows k m).map fun r => Finsupp.single (c + r.2.sum) (r.2.length : ℤ)).sum

theorem sum_map_range_const {M : Type*} [AddCommMonoid M] (n : ℕ) (x : M) :
    ((List.range n).map fun _ : ℕ => x).sum = n • x := by
  simp

/-- **The closed form** of the row series, for `k, m ≥ 1`. -/
theorem rowSeries_eq {k m : ℕ} (hk : 1 ≤ k) (hm : 1 ≤ m) :
    rowSeries k m = Finsupp.single (c + (d - f)) (1 : ℤ) +
      Finsupp.single (c + 2 • d) (4 * (k : ℤ) - 2) + Finsupp.single (c + (d + b)) (2 : ℤ) +
      Finsupp.single (c + 2 • b) (2 * (m : ℤ) - 2) + Finsupp.single (c + b) (1 : ℤ) := by
  simp only [rowSeries, rows, List.map_append, List.sum_append, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil, List.map_map, Function.comp_def, add_zero, sum_map_range_const,
    Finsupp.smul_single, List.length_cons, List.length_nil]
  have h1 : (2 * k - 1) • (((0 + 1 + 1 : ℕ)) : ℤ) = 4 * (k : ℤ) - 2 := by
    rw [nsmul_eq_mul, Nat.cast_sub (by omega)]
    push_cast
    ring
  have h2 : (m - 1) • (((0 + 1 + 1 : ℕ)) : ℤ) = 2 * (m : ℤ) - 2 := by
    rw [nsmul_eq_mul, Nat.cast_sub (by omega)]
    push_cast
    ring
  rw [h1, h2, two_nsmul, two_nsmul]
  norm_num

/-! ### The alternating class and the cycles -/

/-- The sign `(-1)^j` of a degree. -/
def sgn (j : ℤ) : ℤ := if Even j then 1 else -1

theorem sgn_add_nat (j : ℤ) (n : ℕ) : sgn (j + n) = if Even n then sgn j else -sgn j := by
  unfold sgn
  by_cases hn : Even n <;> by_cases hj : Even j <;>
    simp [hn, hj, Int.even_add, parity_simps]

theorem sum_range_sgn (n : ℕ) (j : ℤ) (v : Charge) :
    ((List.range n).map fun i : ℕ => sgn (j + i) • v).sum = (if Even n then 0 else sgn j) • v := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.sum_append, ih, List.map_singleton,
      List.sum_singleton, sgn_add_nat]
    by_cases hn : Even n
    · have : ¬Even (n + 1) := by simp [Nat.even_add_one, hn]
      simp [hn, this]
    · have : Even (n + 1) := by simp [Nat.even_add_one, hn]
      simp [hn, this, neg_smul]

/-- **The alternating class is the point class**: `∑_j (-1)^j [R_j] = f`. -/
theorem alternating_class {k m : ℕ} (hk : 1 ≤ k) (hm : 1 ≤ m) :
    ((rows k m).map fun r => sgn r.1 • r.2.sum).sum = f := by
  simp only [rows, List.map_append, List.sum_append, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil, List.map_map, Function.comp_def, add_zero]
  have e1 := sum_range_sgn (2 * k - 1) 0 (d + d)
  have e2 := sum_range_sgn (m - 1) (2 * k) (b + b)
  simp only [zero_add] at e1
  rw [e1, e2]
  have hodd : ¬Even (2 * k - 1) := by
    rw [Nat.not_even_iff_odd]; exact ⟨k - 1, by omega⟩
  have hs1 : sgn (-1) = -1 := by decide
  have hs2 : sgn (2 * k - 1) = -1 := by
    simp only [sgn]
    rw [ite_eq_right_of_eq_false _ _ (eq_false ?_)]
    rw [Int.not_even_iff_odd]
    exact ⟨(k : ℤ) - 1, by ring⟩
  have hs3 : sgn (2 * k) = 1 := by
    simp only [sgn]
    rw [ite_eq_left_of_eq_true _ _ (eq_true ⟨(k : ℤ), by ring⟩)]
  have hs4 : sgn (2 * k + m - 1) = if Even m then -1 else 1 := by
    have : (2 * (k : ℤ) + m - 1) = 2 * k + ((m - 1 : ℕ) : ℤ) := by push_cast [Nat.cast_sub hm]; ring
    rw [this, sgn_add_nat, hs3]
    by_cases he : Even m
    · have : ¬Even (m - 1) := by
        rw [Nat.not_even_iff_odd]; obtain ⟨r, hr⟩ := he; exact ⟨r - 1, by omega⟩
      simp [he, this]
    · have : Even (m - 1) := by
        rw [Nat.not_even_iff_odd] at he; obtain ⟨r, hr⟩ := he; exact ⟨r, by omega⟩
      simp [he, this]
  rw [hs1, hs2, hs3, hs4, ite_eq_right_of_eq_false _ _ (eq_false hodd)]
  by_cases he : Even m
  · have : ¬Even (m - 1) := by
      rw [Nat.not_even_iff_odd]; obtain ⟨r, hr⟩ := he; exact ⟨r - 1, by omega⟩
    simp only [he, this, ↓reduceIte]
    decide
  · have : Even (m - 1) := by
      rw [Nat.not_even_iff_odd] at he; obtain ⟨r, hr⟩ := he; exact ⟨r, by omega⟩
    simp only [he, this, ↓reduceIte]
    decide

/-- The curve cycle of a charge, in the basis `C₁, C₂, C_B`: the charge with its point part
removed. -/
def cycle : Charge →+ Charge where
  toFun γ := γ - γ 3 • f
  map_zero' := by simp
  map_add' γ γ' := by
    ext i
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    ring

/-- **The unsigned sum of the curve cycles** is `4k (C₁ + C₂) + 2m C₂`. -/
theorem cycle_sum {k m : ℕ} (hk : 1 ≤ k) (hm : 1 ≤ m) :
    ((rows k m).map fun r => cycle r.2.sum).sum = (4 * k : ℤ) • d + (2 * m : ℤ) • b := by
  simp only [rows, List.map_append, List.sum_append, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil, List.map_map, Function.comp_def, add_zero, List.map_const',
    List.sum_replicate, List.length_range, map_add, map_sub]
  ext i
  fin_cases i <;>
    simp [cycle, a, b, d, f, Nat.cast_sub (by omega : 1 ≤ 2 * k), Nat.cast_sub hm] <;> ring

/-! ### The transition under the deep tilt -/

/-- The `Ext`-quiver of `𝒪_{C₁}(-1)`, `𝒪_{C₂}(-1)`, `𝒪_{C_B}(-1)` (a chain) and a point (an
isolated vertex). -/
def wallExt (i j : Fin 4) : ℕ :=
  if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) ∨ (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1) then 1 else 0

/-- **The reflection `s_b`** in the deep simple, the simple reflection at `b`. -/
def sb : Charge → Charge := CoxeterMatrix.stdReflect wallExt 1

theorem sb_apply (γ : Charge) : sb γ = γ + (γ 0 - 2 * γ 1 + γ 2) • b := by
  ext i
  simp only [sb, CoxeterMatrix.stdReflect, Fin.sum_univ_four, CoxeterMatrix.rootMatrix,
    wallExt, Matrix.of_apply]
  fin_cases i <;> simp [b]
  ring

/-- `s_b` sends the deep charge label `c + 2b` to `c - b` and the shallow one `c + 2d` to
`c + 2a + b`. -/
theorem sb_labels : sb (c + 2 • b) = c - b ∧ sb (c + 2 • d) = c + 2 • a + b := by
  constructor <;> (rw [sb_apply]; decide)

/-- **The transition under the deep tilt**: for `m = 2ℓ - ε`,
`(s_b)_* S(k, m) = (s_b)_* S(k, 2ℓ) - 2ε X^{c - b}`. -/
theorem mapDomain_rowSeries {k ℓ m : ℕ} (hk : 1 ≤ k) (hℓ : 1 ≤ ℓ) (hm : 1 ≤ m) (ε : ℤ)
    (hmε : (m : ℤ) = 2 * ℓ - ε) :
    Finsupp.mapDomain sb (rowSeries k m) =
      Finsupp.mapDomain sb (rowSeries k (2 * ℓ)) - Finsupp.single (c - b) (2 * ε) := by
  have h : rowSeries k m = rowSeries k (2 * ℓ) + Finsupp.single (c + 2 • b) (-(2 * ε)) := by
    rw [rowSeries_eq hk hm, rowSeries_eq hk (by omega)]
    have : (2 * m - 2 : ℤ) = 2 * ((2 * ℓ : ℕ) : ℤ) - 2 + -(2 * ε) := by push_cast; linarith
    rw [this, Finsupp.single_add]
    abel
  rw [h, Finsupp.mapDomain_add, Finsupp.mapDomain_single, sb_labels.1, Finsupp.single_neg]
  abel

/-! ### Coefficients, changes of winding origin and limits -/

theorem rowSeries_apply_first {k m : ℕ} (hk : 1 ≤ k) (hm : 1 ≤ m) :
    rowSeries k m (c + 2 • d) = 4 * k - 2 := by
  have h1 : c + (d - f) = c + 2 • d ↔ False := by decide
  have h2 : c + (d + b) = c + 2 • d ↔ False := by decide
  have h3 : c + 2 • b = c + 2 • d ↔ False := by decide
  have h4 : c + b = c + 2 • d ↔ False := by decide
  rw [rowSeries_eq hk hm]
  simp only [Finsupp.add_apply, Finsupp.single_apply, h1, h2, h3, h4, ↓reduceIte]
  ring

theorem rowSeries_apply_second {k m : ℕ} (hk : 1 ≤ k) (hm : 1 ≤ m) :
    rowSeries k m (c + 2 • b) = 2 * m - 2 := by
  have h1 : c + (d - f) = c + 2 • b ↔ False := by decide
  have h2 : c + 2 • d = c + 2 • b ↔ False := by decide
  have h3 : c + (d + b) = c + 2 • b ↔ False := by decide
  have h4 : c + b = c + 2 • b ↔ False := by decide
  rw [rowSeries_eq hk hm]
  simp only [Finsupp.add_apply, Finsupp.single_apply, h1, h2, h3, h4, ↓reduceIte]
  ring

/-- The two coefficients `([X^{c + 2d}] S, [X^{c + 2b}] S)` of a row series. -/
noncomputable def coeffPair (k m : ℕ) : ℤ × ℤ :=
  (rowSeries k m (c + 2 • d), rowSeries k m (c + 2 • b))

/-- **The change of winding origin** `g = z^p T₂^r`: from `(k, m)` to `(k - p, m - r)` the two
coefficients change by `(-4p, -2r)`. -/
theorem winding_change {k m k' m' : ℕ} (hk : 1 ≤ k) (hm : 1 ≤ m) (hk' : 1 ≤ k') (hm' : 1 ≤ m')
    (p r : ℤ) (hp : (k' : ℤ) = k - p) (hr : (m' : ℤ) = m - r) :
    coeffPair k' m' - coeffPair k m = (-4 * p, -2 * r) := by
  simp only [coeffPair, rowSeries_apply_first hk hm, rowSeries_apply_second hk hm,
    rowSeries_apply_first hk' hm', rowSeries_apply_second hk' hm', Prod.mk_sub_mk, hp, hr]
  ext <;> ring

/-- **The changes add** under composition of changes of winding origin. -/
theorem winding_change_add {k m k' m' k'' m'' : ℕ} (hk : 1 ≤ k) (hm : 1 ≤ m)
    (hk'' : 1 ≤ k'') (hm'' : 1 ≤ m'') (p r p' r' : ℤ) (hp : (k' : ℤ) = k - p)
    (hr : (m' : ℤ) = m - r) (hp' : (k'' : ℤ) = k' - p') (hr' : (m'' : ℤ) = m' - r') :
    coeffPair k'' m'' - coeffPair k m = (-4 * (p + p'), -2 * (r + r')) := by
  rw [winding_change hk hm hk'' hm'' (p + p') (r + r') (by rw [hp', hp]; ring)
    (by rw [hr', hr]; ring)]

/-- **The first normalized limit**: if `t → 0` and `k t → κ`, then `t (4k - 2) → 4κ`. -/
theorem tendsto_first {ι : Type*} {l : Filter ι} {t : ι → ℝ} {k m : ι → ℕ}
    (hk : ∀ n, 1 ≤ k n) (hm : ∀ n, 1 ≤ m n) {κ : ℝ} (ht : Tendsto t l (𝓝 0))
    (hκ : Tendsto (fun n => (k n : ℝ) * t n) l (𝓝 κ)) :
    Tendsto (fun n => t n * (rowSeries (k n) (m n) (c + 2 • d) : ℝ)) l (𝓝 (4 * κ)) := by
  have h : (fun n => t n * (rowSeries (k n) (m n) (c + 2 • d) : ℝ)) =
      fun n => 4 * ((k n : ℝ) * t n) - 2 * t n := by
    funext n
    rw [rowSeries_apply_first (hk n) (hm n)]
    push_cast
    ring
  rw [h]
  simpa using (hκ.const_mul 4).sub (ht.const_mul 2)

/-- **The second normalized limit**: if `t → 0` and `ℓ t² → η`, then `t² (4ℓ - 2) → 4η`, read at
`m = 2ℓ`. -/
theorem tendsto_second {ι : Type*} {l : Filter ι} {t : ι → ℝ} {k ℓ : ι → ℕ}
    (hk : ∀ n, 1 ≤ k n) (hℓ : ∀ n, 1 ≤ ℓ n) {η : ℝ} (ht : Tendsto t l (𝓝 0))
    (hη : Tendsto (fun n => (ℓ n : ℝ) * t n ^ 2) l (𝓝 η)) :
    Tendsto (fun n => t n ^ 2 * (rowSeries (k n) (2 * ℓ n) (c + 2 • b) : ℝ)) l (𝓝 (4 * η)) := by
  have h : (fun n => t n ^ 2 * (rowSeries (k n) (2 * ℓ n) (c + 2 • b) : ℝ)) =
      fun n => 4 * ((ℓ n : ℝ) * t n ^ 2) - 2 * t n ^ 2 := by
    funext n
    rw [rowSeries_apply_second (hk n) (by have := hℓ n; omega)]
    push_cast
    ring
  rw [h]
  simpa using (hη.const_mul 4).sub ((ht.pow 2).const_mul 2)

end RowSeries
