/-
Copyright (c) 2026 Chris Dare. All rights reserved.
Released under the MIT license.
-/
import K3Twists.CategoryTheory.Triangulated.TStructure.StaircaseTower
import K3Twists.Combinatorics.DT.RowSeries

/-!
# The rows of a transported point: the cohomology sheaves of `z^k T₂^m k_x`

On a K3 surface `X` with a chain of `(-2)`-curves `C₁, C₂, C_B`, let `A₁ = 𝒪_{C₁}(-1)`,
`A₂ = 𝒪_{C₂}(-1)`, `T_i` the spherical twists, `z = (T₁T₂T₁)²`, `D = C₁ + C₂`, and `x ∈ C₂ ∖ C₁`.
Let `U = T₁A₂` and `U' = T₂A₁`, line bundles on `D`, and `U(-x)` the kernel of the evaluation of
`U` at `x`. For `k, m ≥ 1` the coherent cohomology sheaves of `W k_x`, `W = z^k T₂^m`, form the
**rows**: `U(-x)` in degree `-1`, `U ⊕ U'` in degrees `0, …, 2k - 2`, `U' ⊕ A₂` in degree
`2k - 1`, `A₂ ⊕ A₂` in degrees `2k, …, 2k + m - 2` and `A₂` in degree `2k + m - 1`.

They are read off the comparison triangles of the prefixes of the word on `k_x`. Writing the
full twist as the positive word `121121`, only the letters at positions `2` and `5` have nonzero
evaluation; the first active letter gives `U(-x)` in degree `-1` and `U` in degree `0`, since the
evaluation `U → k_x` is onto at `x`; each later active letter adds a cone with the same sheaf
(`U'`, `U`, alternately, then `A₂` for the inner letters) in two consecutive degrees just above the
old ones; and the extensions in the shared degrees split, by the vanishing of `Ext¹` between `U`,
`U'` and `A₂`, which is Riemann–Roch on the surface. This is a staircase tower
(`StaircaseTower.lean`).

`CategoryTheory.Triangulated.TwistWordRowHypotheses F k m` takes these inputs as fields, for a
homological functor `F` with cohomology `H^j = F.shift j` (for `D^b(X)`, `F` is `H⁰` of the
standard t-structure, `CategoryTheory.Triangulated.TStructure.homology₀`):

* the tower of prefixes `X₀ → X₁ → ⋯` with its distinguished triangles (`dist`);
* the cohomology of the first prefix (`isZero_initial`, `initial_neg_one`, `initial_zero`);
* the cohomology of the cones (`isZero_cone`, `cone_low`, `cone_high`): the cone `N_i` has the
  sheaf `twistCell k U U' A₂ i` in the degrees `i` and `i + 1`;
* the `Ext¹` vanishings (`ext_U'_U`, `ext_U_U'`, `ext_A₂_U'`, `ext_A₂_A₂`).

The derivation of the cones from the twist triangles `Hom•(A, E) ⊗ A → E → T_A E` and the
evaluation at `x` comes from an argument with no published proof and no human review; the
`Ext¹` vanishings are classical. From the fields, the cohomology of `W k_x = X_{2k+m-1}` is the
row table (`TwistWordRowHypotheses.rows`): every row is the cohomology in its degree
(`TwistWordRowHypotheses.isRow_rows`), with the two summands of a double row a split extension,
and the cohomology vanishes in the other degrees (`TwistWordRowHypotheses.isZero_of_not_mem`).
For any assignment of the charges `d - f`, `d`, `d`, `b` to `U(-x)`, `U`, `U'`, `A₂`, the
charges of the rows are the row rule `RowSeries.rows k m` (`TwistWordRowHypotheses.map_rows`):
the rows of `RowSeries` are derived from the twist-word inputs.

## Real objects

Mathlib has no twist functors and no derived category of a K3 surface with its t-structure, so
`TwistWordRowHypotheses` has no instance from real objects. The missing input is the 2-Calabi–Yau
category `D^b(X)` with its spherical twists: the comparison triangles of the prefixes and their
cones need the twist functors. `K3TwistsTest/FramedFieldsModel.lean` gives a consistency model.
-/

universe v u v' u'

open CategoryTheory Category Limits Pretriangulated

namespace CategoryTheory.Triangulated

variable {C : Type u} [Category.{v} C] [HasZeroObject C] [HasShift C ℤ] [Preadditive C]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]
  {A : Type u'} [Category.{v'} A]

/-- **The sheaf of the `i`-th cone** of the prefix tower of `z^k T₂^m k_x`, after the first active
letter: `U'` and `U` alternately for the `2k - 1` outer letters, then `A₂` for the inner ones. -/
def twistCell (k : ℕ) (U U' A₂ : A) (i : ℕ) : A :=
  if i + 1 < 2 * k then (if Even i then U' else U) else A₂

variable [Abelian A] (F : C ⥤ A) [F.ShiftSequence ℤ]

/-- **The twist-word inputs of the rows of `z^k T₂^m k_x`.** The tower of the prefixes after the
first active letter, with the cohomology of the first prefix and of the cones, and the `Ext¹`
vanishings between `U`, `U'` and `A₂`. See the module docstring for the sources. -/
structure TwistWordRowHypotheses (k m : ℕ) where
  /-- `U(-x)`, the kernel of the evaluation of `U` at `x`. -/
  Ux : A
  /-- `U = T₁A₂`. -/
  U : A
  /-- `U' = T₂A₁`. -/
  U' : A
  /-- `A₂ = 𝒪_{C₂}(-1)`. -/
  A₂ : A
  /-- The prefixes of the word on `k_x`, from the first active letter on. -/
  X : ℕ → C
  /-- The cones of the comparisons of successive prefixes. -/
  N : ℕ → C
  /-- The comparison `X_i → X_{i+1}`. -/
  f : ∀ i, X i ⟶ X (i + 1)
  /-- The second map of the comparison triangle. -/
  p : ∀ i, X (i + 1) ⟶ N i
  /-- The connecting map of the comparison triangle. -/
  δ : ∀ i, N i ⟶ (X i)⟦(1 : ℤ)⟧
  /-- **The comparison triangles** are distinguished. -/
  dist : ∀ i, Triangle.mk (f i) (p i) (δ i) ∈ distTriang C
  /-- **The first prefix** has cohomology in degrees `-1` and `0` only. -/
  isZero_initial : ∀ j : ℤ, j ≠ -1 → j ≠ 0 → IsZero ((F.shift j).obj (X 0))
  /-- In degree `-1`, the first prefix has cohomology `U(-x)`: the evaluation `U → k_x` is onto. -/
  initial_neg_one : Nonempty ((F.shift (-1 : ℤ)).obj (X 0) ≅ Ux)
  /-- In degree `0`, the first prefix has cohomology `U`. -/
  initial_zero : Nonempty ((F.shift (0 : ℤ)).obj (X 0) ≅ U)
  /-- **The cones live in two consecutive degrees**: `N_i` has cohomology in degrees `i` and
  `i + 1` only. -/
  isZero_cone : ∀ (i : ℕ) (j : ℤ), j ≠ i → j ≠ i + 1 → IsZero ((F.shift j).obj (N i))
  /-- The cohomology of `N_i` in degree `i` is its sheaf. -/
  cone_low : ∀ i : ℕ, Nonempty ((F.shift (i : ℤ)).obj (N i) ≅ twistCell k U U' A₂ i)
  /-- The cohomology of `N_i` in degree `i + 1` is its sheaf. -/
  cone_high : ∀ i : ℕ, Nonempty ((F.shift ((i : ℤ) + 1)).obj (N i) ≅ twistCell k U U' A₂ i)
  /-- `Ext¹(U', U) = 0` (Riemann–Roch on the surface). -/
  ext_U'_U : ExtOneVanishing U' U
  /-- `Ext¹(U, U') = 0` (Riemann–Roch on the surface). -/
  ext_U_U' : ExtOneVanishing U U'
  /-- `Ext¹(A₂, U') = 0` (Riemann–Roch on the surface). -/
  ext_A₂_U' : ExtOneVanishing A₂ U'
  /-- `Ext¹(A₂, A₂) = 0`: `A₂` is spherical (the structure sheaf of a smooth rational curve on a
  K3 surface, twisted by a line bundle, is spherical: Huybrechts, *Fourier–Mukai transforms in
  algebraic geometry*, Chapter 8). -/
  ext_A₂_A₂ : ExtOneVanishing A₂ A₂

namespace TwistWordRowHypotheses

variable {F} {k m : ℕ} (T : TwistWordRowHypotheses F k m)

/-- The number of cones, `2k + m - 1`: the object `W k_x` is `X_{2k+m-1}`. -/
def length (_ : TwistWordRowHypotheses F k m) : ℕ := 2 * k + m - 1

/-- The transported point `z^k T₂^m k_x`. -/
def obj : C := T.X T.length

/-- The sheaf of the `i`-th cone. -/
def cell (i : ℕ) : A := twistCell k T.U T.U' T.A₂ i

/-- The first summand of the row in degree `j ≥ 0`: `U` in degree `0`, the sheaf of the previous
cone above. -/
def rowPrev (j : ℕ) : A := if j = 0 then T.U else T.cell (j - 1)

/-- **The row table**: the degrees with their summands. -/
def rows : List (ℤ × List A) :=
  [(-1, [T.Ux])] ++ (List.range T.length).map (fun j : ℕ => ((j : ℤ), [T.rowPrev j, T.cell j])) ++
    [((T.length : ℤ), [T.A₂])]

/-- **The cohomology `Y` is the row with summands `L`**: isomorphic to `P` for `L = [P]`, a split
extension of `Q` by `P` for `L = [P, Q]`. -/
def IsRow (Y : A) : List A → Prop
  | [P] => Nonempty (Y ≅ P)
  | [P, Q] => IsSplitExtension P Y Q
  | _ => False

theorem h₀ : ∀ j > (0 : ℤ), IsZero ((F.shift j).obj (T.X 0)) := fun j hj =>
  T.isZero_initial j (by omega) (by omega)

theorem hlo : ∀ i : ℕ, ∀ j < (i : ℤ), IsZero ((F.shift j).obj (T.N i)) := fun i j hj =>
  T.isZero_cone i j (by omega) (by omega)

theorem hhi : ∀ i : ℕ, ∀ j > (i : ℤ) + 1, IsZero ((F.shift j).obj (T.N i)) := fun i j hj =>
  T.isZero_cone i j (by omega) (by omega)

variable [F.IsHomological]

/-- `H^j(W k_x) = 0` above the top degree `2k + m - 1`. -/
theorem isZero_of_gt {j : ℤ} (hj : (T.length : ℤ) < j) : IsZero ((F.shift j).obj T.obj) :=
  F.staircase_isZero_of_gt T.f T.p T.δ T.dist T.h₀ T.hhi T.length hj

/-- `H^j(W k_x) = 0` below degree `-1`. -/
theorem isZero_of_lt {j : ℤ} (hj : j < -1) : IsZero ((F.shift j).obj T.obj) := by
  obtain ⟨e⟩ := F.staircase_iso_of_neg T.f T.p T.δ T.dist T.hlo (j := j) (by omega) T.length
  exact (T.isZero_initial j (by omega) (by omega)).of_iso e

/-- **The row in degree `-1`**: `H^{-1}(W k_x) ≅ U(-x)`. -/
theorem iso_neg_one : Nonempty ((F.shift (-1 : ℤ)).obj T.obj ≅ T.Ux) := by
  obtain ⟨e⟩ := F.staircase_iso_of_neg T.f T.p T.δ T.dist T.hlo (j := -1) (by omega) T.length
  obtain ⟨e'⟩ := T.initial_neg_one
  exact ⟨e ≪≫ e'⟩

omit [F.IsHomological] in
theorem cell_eq (i : ℕ) : T.cell i = if i + 1 < 2 * k then (if Even i then T.U' else T.U)
    else T.A₂ := rfl

/-- The cohomology of the prefix `X_j` in its top degree `j` is the first summand of the row. -/
theorem iso_rowPrev (j : ℕ) : Nonempty ((F.shift (j : ℤ)).obj (T.X j) ≅ T.rowPrev j) := by
  rcases j with _ | j
  · simpa [rowPrev] using T.initial_zero
  · obtain ⟨e⟩ := F.staircase_nonempty_iso_top T.f T.p T.δ T.dist T.h₀ T.hhi j
    obtain ⟨e'⟩ := T.cone_high j
    have : ((j + 1 : ℕ) : ℤ) = (j : ℤ) + 1 := by push_cast; rfl
    refine ⟨e ≪≫ (eqToIso (by rw [this])) ≪≫ e' ≪≫ eqToIso ?_⟩
    simp [rowPrev, cell]

omit [F.IsHomological] in
/-- The `Ext¹` vanishing at the join of degree `j`. -/
theorem extOneVanishing_row (hk : 1 ≤ k) (j : ℕ) : ExtOneVanishing (T.cell j) (T.rowPrev j) := by
  rcases j with _ | j
  · simpa [rowPrev, cell, twistCell, show 1 < 2 * k by omega] using T.ext_U'_U
  · simp only [rowPrev, Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel, cell, twistCell]
    by_cases h1 : j + 1 + 1 < 2 * k
    · have h0 : j + 1 < 2 * k := by omega
      rw [ite_eq_left_of_eq_true _ _ (eq_true h1), ite_eq_left_of_eq_true _ _ (eq_true h0)]
      rcases Nat.even_or_odd j with he | ho
      · have : ¬Even (j + 1) := by simpa [Nat.even_add_one] using he
        simpa [he, this] using T.ext_U_U'
      · have : Even (j + 1) := by simpa [Nat.even_add_one, Nat.not_even_iff_odd] using ho
        have hne : ¬Even j := Nat.not_even_iff_odd.2 ho
        simpa [hne, this] using T.ext_U'_U
    · rw [ite_eq_right_of_eq_false _ _ (eq_false h1)]
      by_cases h0 : j + 1 < 2 * k
      · rw [ite_eq_left_of_eq_true _ _ (eq_true h0)]
        have hj : j + 2 = 2 * k := by omega
        have he : Even j := ⟨k - 1, by omega⟩
        simpa [he] using T.ext_A₂_U'
      · rw [ite_eq_right_of_eq_false _ _ (eq_false h0)]
        exact T.ext_A₂_A₂

/-- **The double rows**: for `0 ≤ j < 2k + m - 1`, `H^j(W k_x)` is a split extension of the sheaf
of the `j`-th cone by the first summand of the row. -/
theorem isSplitExtension_row (hk : 1 ≤ k) {j : ℕ} (hj : j < T.length) :
    IsSplitExtension (T.rowPrev j) ((F.shift (j : ℤ)).obj T.obj) (T.cell j) :=
  F.staircase_isSplitExtension T.f T.p T.δ T.dist T.h₀ T.hlo T.hhi hj (T.iso_rowPrev j)
    (T.cone_low j) (T.extOneVanishing_row hk j)

/-- **The top row**: `H^{2k+m-1}(W k_x) ≅ A₂`. -/
theorem iso_top (hk : 1 ≤ k) (hm : 1 ≤ m) :
    Nonempty ((F.shift (T.length : ℤ)).obj T.obj ≅ T.A₂) := by
  obtain ⟨e⟩ := T.iso_rowPrev T.length
  refine ⟨e ≪≫ eqToIso ?_⟩
  have h1 : T.length ≠ 0 := by simp only [length]; omega
  have h2 : ¬(T.length - 1 + 1 < 2 * k) := by simp only [length]; omega
  simp only [rowPrev, cell, twistCell, h1, h2, ↓reduceIte]

/-- **Every row is the cohomology in its degree.** -/
theorem isRow_rows (hk : 1 ≤ k) (hm : 1 ≤ m) :
    ∀ r ∈ T.rows, IsRow ((F.shift r.1).obj T.obj) r.2 := by
  intro r hr
  simp only [rows, List.mem_append, List.mem_cons, List.mem_map, List.mem_range,
    List.not_mem_nil, or_false] at hr
  rcases hr with (rfl | ⟨j, hj, rfl⟩) | rfl
  · exact T.iso_neg_one
  · exact T.isSplitExtension_row hk hj
  · exact T.iso_top hk hm

/-- **The cohomology vanishes outside the rows.** -/
theorem isZero_of_not_mem {j : ℤ} (hj : ∀ r ∈ T.rows, r.1 ≠ j) :
    IsZero ((F.shift j).obj T.obj) := by
  by_cases h1 : j < -1
  · exact T.isZero_of_lt h1
  by_cases h2 : (T.length : ℤ) < j
  · exact T.isZero_of_gt h2
  exfalso
  by_cases h3 : j = -1
  · exact hj (-1, [T.Ux]) (by simp [rows]) h3.symm
  by_cases h4 : j = T.length
  · exact hj ((T.length : ℤ), [T.A₂]) (by simp [rows]) h4.symm
  obtain ⟨n, rfl⟩ : ∃ n : ℕ, j = n := ⟨j.toNat, by omega⟩
  exact hj ((n : ℤ), [T.rowPrev n, T.cell n])
    (by simp only [rows, List.mem_append, List.mem_map, List.mem_range]; left; right
        exact ⟨n, by omega, rfl⟩) rfl

omit [F.IsHomological] in
/-- **The charges of the rows are the row rule.** For any assignment of the charges `d - f`, `d`,
`d`, `b` to `U(-x)`, `U`, `U'`, `A₂`, the charges of the rows are `RowSeries.rows k m`. -/
theorem map_rows (hk : 1 ≤ k) (hm : 1 ≤ m) (cl : A → RowSeries.Charge)
    (hUx : cl T.Ux = RowSeries.d - RowSeries.f) (hU : cl T.U = RowSeries.d)
    (hU' : cl T.U' = RowSeries.d) (hA : cl T.A₂ = RowSeries.b) :
    T.rows.map (fun r => (r.1, r.2.map cl)) = RowSeries.rows k m := by
  have hcell : ∀ i, cl (T.cell i) = if i + 1 < 2 * k then RowSeries.d else RowSeries.b := by
    intro i
    simp only [cell, twistCell]
    split_ifs <;> simp [hU, hU', hA]
  have hlen : T.length = (2 * k - 1) + (1 + (m - 1)) := by simp only [length]; omega
  have hpre : ∀ j, j ≠ 0 → cl (T.rowPrev j) = if j < 2 * k then RowSeries.d else RowSeries.b := by
    intro j hj
    simp only [rowPrev, hj, ↓reduceIte, hcell, Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.2 hj)]
  simp only [rows, RowSeries.rows, List.map_append, List.map_cons, List.map_nil, List.map_map,
    Function.comp_def, hlen, List.range_add, List.range_one, List.append_assoc, List.cons_append,
    List.nil_append, hUx, hA, hcell]
  refine congrArg₂ List.cons rfl
    (congrArg₂ (· ++ ·) ?_ (congrArg₂ List.cons ?_ (congrArg₂ (· ++ ·) ?_ ?_)))
  · refine List.map_congr_left fun i hi => ?_
    rw [List.mem_range] at hi
    rcases i with _ | i
    · simp [rowPrev, hU, show 1 < 2 * k by omega]
    · rw [hpre _ (by omega)]
      simp [show i + 1 < 2 * k by omega, show i + 1 + 1 < 2 * k by omega]
  · rw [hpre _ (by omega)]
    simp only [show 2 * k - 1 + 0 < 2 * k by omega, show ¬(2 * k - 1 + 0 + 1 < 2 * k) by omega,
      ↓reduceIte, Prod.mk.injEq, and_true]
    push_cast [Nat.cast_sub (show 1 ≤ 2 * k by omega)]
    ring
  · refine List.map_congr_left fun i hi => ?_
    rw [hpre _ (by omega)]
    simp only [show ¬(2 * k - 1 + (1 + i) < 2 * k) by omega,
      show ¬(2 * k - 1 + (1 + i) + 1 < 2 * k) by omega, ↓reduceIte, Prod.mk.injEq, and_true]
    push_cast [Nat.cast_sub (show 1 ≤ 2 * k by omega)]
    ring
  · simp only [List.cons.injEq, Prod.mk.injEq, and_true]
    push_cast [Nat.cast_sub (show 1 ≤ 2 * k by omega), Nat.cast_sub hm]
    ring

end TwistWordRowHypotheses

end CategoryTheory.Triangulated
