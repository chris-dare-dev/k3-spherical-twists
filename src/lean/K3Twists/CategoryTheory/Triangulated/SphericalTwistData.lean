/-
Copyright (c) 2026 Chris Dare. All rights reserved.
Released under the MIT license.
-/
import K3Twists.CategoryTheory.Triangulated.HomDefect

/-!
# The twist count with its rank defect

Let `k` be a field and `C` a `k`-linear pretriangulated category whose graded `Hom` spaces are
finite-dimensional and bounded. Write `h(E, X) = Σ_j dim Hom(E, X⟦j⟧)`. For a spherical object
`S` with twist `T = T_S` and an object `D` whose `Hom^*(S, D)` is a sum of trivial modules over
`Ext^*(S, S) = k[u]/u²`, the power `Tⁿ` comes with a distinguished triangle

  `P_n → D → TⁿD → P_n⟦1⟧`

whose first term is filtered by `n` blocks of shifts of `S` glued by `u`. `SphericalTwistData`
holds these triangles and the count `h(E, P_n) = n h(E, S) h(S, D)` of their first terms as
fields. The defect identity for `Hom(E, -)` on the triangle
(`Triangle.poincareOne_homDim_add_two_mul`)
then gives the **twist count with its rank defect**

  `h(E, TⁿD) = h(E, D) + n h(E, S) h(S, D) - 2 r_n` (`SphericalTwistData.totalHom_twistPow`),

with `r_n = h(E, P_n) - Σ_j rk δ_j` the rank of `Hom^*(E, P_n) → Hom^*(E, D)`, and
`r_n ≤ h(E, D)` (`SphericalTwistData.rankDefect_le`). Total dimensions and Euler characteristics
have the same parity, so `h(E, TⁿD) ≡ h(E, D) + n h(E, S) h(S, D) (mod 2)`
(`SphericalTwistData.totalHom_twistPow_modEq`). When the rank is one, as for `E = D` with
`Hom^*(D, S)` in one degree, `h(D, TⁿD) = h(D, D) + n h(D, S) h(S, D) - 2`
(`SphericalTwistData.totalHom_twistPow_of_rankDefect_eq_one`).

## Status of the fields

The library has no spherical twist functor: the missing input is a 2-Calabi–Yau triangulated
category such as `D^b(X)` of a K3 surface with its twist functors. The triangle with its cells is
the filtration of the cone of `D → T_SⁿD` by strings of copies of `S`, and the count
`h(E, P_n) = n h(E, S) h(S, D)` comes from the notes: it has no published proof and no human
review. The monotonicity of `r_n` in `n` follows from the units of the twist
(`CategoryTheory/Triangulated/SphericalTwistData/Units.lean`).
`K3TwistsTest/HempelChainModel.lean` gives the consistency model with `S = 0`, in any such
category.
-/

noncomputable section

open CategoryTheory Limits Module

namespace CategoryTheory.Pretriangulated

variable (k : Type*) [Field k] (C : Type*) [Category C] [Preadditive C] [HasShift C ℤ]
  [Linear k C] [HasZeroObject C] [∀ n : ℤ, (CategoryTheory.shiftFunctor C n).Additive]
  [Pretriangulated C] [∀ (X Y : C) (j : ℤ), FiniteDimensional k (ShiftedHom X Y j)]

/-- **Twist data for a spherical object.** The powers `TⁿD` of the twist on the admissible objects
`D` (those with `Hom^*(S, D)` a sum of trivial modules), each with a distinguished triangle
`P_n → D → TⁿD → P_n⟦1⟧`, and the count `h(E, P_n) = n h(E, S) h(S, D)`. -/
structure SphericalTwistData where
  /-- Graded `Hom` spaces are bounded. -/
  support_finite : ∀ X Y : C, (Function.support fun j : ℤ ↦ finrank k (ShiftedHom X Y j)).Finite
  /-- The spherical object. -/
  S : C
  /-- The objects `D` with `Hom^*(S, D)` a sum of trivial modules. -/
  Admissible : C → Prop
  /-- `TⁿD`. -/
  twistPow : ℕ → C → C
  /-- `P_n`, the object filtered by the cells `S⟦-1⟧, …, S⟦-n⟧`. -/
  cone : ℕ → C → C
  /-- `P_n → D`. -/
  coneMap : ∀ n D, cone n D ⟶ D
  /-- `D → TⁿD`. -/
  twistMap : ∀ n D, D ⟶ twistPow n D
  /-- `TⁿD → P_n⟦1⟧`. -/
  connecting : ∀ n D, twistPow n D ⟶ (cone n D)⟦(1 : ℤ)⟧
  /-- The twist triangle. -/
  distinguished : ∀ n D, Admissible D →
    Triangle.mk (coneMap n D) (twistMap n D) (connecting n D) ∈ distTriang C
  /-- `h(E, P_n) = n h(E, S) h(S, D)`, from the cells of `P_n`. No published proof and no human
  review. -/
  cell_count : ∀ n D E, Admissible D →
    (homDim k E (cone n D) (support_finite _ _)).poincareOne =
      n * (homDim k E S (support_finite _ _)).poincareOne *
        (homDim k S D (support_finite _ _)).poincareOne

namespace SphericalTwistData

variable {k C} (Z : SphericalTwistData k C)

/-- The total dimension `h(X, Y) = Σ_j dim Hom(X, Y⟦j⟧)`. -/
def totalHom (X Y : C) : ℕ := (homDim k X Y (Z.support_finite X Y)).poincareOne

/-- The twist triangle of `TⁿD`. -/
abbrev triangle (n : ℕ) (D : C) : Triangle C :=
  Triangle.mk (Z.coneMap n D) (Z.twistMap n D) (Z.connecting n D)

/-- `Σ_j rk δ_j` for the connecting maps `Hom(E, TⁿD⟦j⟧) → Hom(E, P_n⟦j + 1⟧)`. -/
def connectingTotal (n : ℕ) (D E : C) : ℕ :=
  ((Z.triangle n D).connectingRank k E (Z.support_finite E (Z.twistPow n D))).poincareOne

/-- The rank `r_n = h(E, P_n) - Σ_j rk δ_j` of `Hom^*(E, P_n) → Hom^*(E, D)`. -/
def rankDefect (n : ℕ) (D E : C) : ℤ := Z.totalHom E (Z.cone n D) - Z.connectingTotal n D E

lemma totalHom_add_two_mul {n : ℕ} {D : C} (hD : Z.Admissible D) (E : C) :
    Z.totalHom E D + 2 * Z.connectingTotal n D E =
      Z.totalHom E (Z.cone n D) + Z.totalHom E (Z.twistPow n D) :=
  Triangle.poincareOne_homDim_add_two_mul k E (T := Z.triangle n D)
    (Z.support_finite E (Z.cone n D)) (Z.support_finite E D)
    (Z.support_finite E (Z.twistPow n D)) (Z.distinguished n D hD)

/-- **The twist count with its rank defect.**
`h(E, TⁿD) = h(E, D) + n h(E, S) h(S, D) - 2 r_n`. -/
theorem totalHom_twistPow {n : ℕ} {D : C} (hD : Z.Admissible D) (E : C) :
    (Z.totalHom E (Z.twistPow n D) : ℤ) =
      Z.totalHom E D + n * Z.totalHom E Z.S * Z.totalHom Z.S D - 2 * Z.rankDefect n D E := by
  have h : (Z.totalHom E D : ℤ) + 2 * Z.connectingTotal n D E =
      Z.totalHom E (Z.cone n D) + Z.totalHom E (Z.twistPow n D) := by
    exact_mod_cast Z.totalHom_add_two_mul hD (n := n) E
  have hc : (Z.totalHom E (Z.cone n D) : ℤ) = n * Z.totalHom E Z.S * Z.totalHom Z.S D := by
    exact_mod_cast Z.cell_count n D E hD
  simp only [rankDefect]
  linarith

lemma poincareOne_le_of_le {f g : ℤ →₀ ℕ} (h : ∀ j, f j ≤ g j) :
    f.poincareOne ≤ g.poincareOne := by
  have hs : f.support ⊆ g.support := fun j hj => by
    rw [Finsupp.mem_support_iff] at hj ⊢
    exact fun h0 => hj (Nat.eq_zero_of_le_zero (h0 ▸ h j))
  unfold Finsupp.poincareOne
  rw [Finsupp.sum_of_support_subset f hs _ (fun _ _ => rfl)]
  exact Finset.sum_le_sum fun j _ => h j

/-- `Σ_j rk δ_j ≤ h(E, TⁿD)`: each `δ_j` has source `Hom(E, TⁿD⟦j⟧)`. -/
lemma connectingTotal_le (n : ℕ) (D E : C) :
    Z.connectingTotal n D E ≤ Z.totalHom E (Z.twistPow n D) :=
  poincareOne_le_of_le fun j => by
    simp only [Triangle.connectingRank_apply, homDim_apply]
    exact LinearMap.finrank_range_le _

/-- **`r_n ≤ h(E, D)`.** -/
theorem rankDefect_le {n : ℕ} {D : C} (hD : Z.Admissible D) (E : C) :
    Z.rankDefect n D E ≤ Z.totalHom E D := by
  have h := Z.totalHom_add_two_mul hD (n := n) E
  have h2 := Z.connectingTotal_le n D E
  simp only [rankDefect]
  have : (Z.totalHom E D : ℤ) + 2 * Z.connectingTotal n D E =
      Z.totalHom E (Z.cone n D) + Z.totalHom E (Z.twistPow n D) := by exact_mod_cast h
  have h2' : (Z.connectingTotal n D E : ℤ) ≤ Z.totalHom E (Z.twistPow n D) := by exact_mod_cast h2
  linarith

/-- **The parity count:** `h(E, TⁿD) ≡ h(E, D) + n h(E, S) h(S, D) (mod 2)`. -/
theorem totalHom_twistPow_modEq {n : ℕ} {D : C} (hD : Z.Admissible D) (E : C) :
    (Z.totalHom E (Z.twistPow n D) : ℤ) ≡
      Z.totalHom E D + n * Z.totalHom E Z.S * Z.totalHom Z.S D [ZMOD 2] := by
  rw [Z.totalHom_twistPow hD E, Int.modEq_iff_dvd]
  exact ⟨Z.rankDefect n D E, by ring⟩

/-- When the rank defect is one, `h(D, TⁿD) = h(D, D) + n h(D, S) h(S, D) - 2`; for a spherical
`D` with `Hom^*(D, S)` in one degree, `h(D, D) = 2` and this is `n h(S, D)²`. -/
theorem totalHom_twistPow_of_rankDefect_eq_one {n : ℕ} {D : C} (hD : Z.Admissible D)
    (h1 : Z.rankDefect n D D = 1) :
    (Z.totalHom D (Z.twistPow n D) : ℤ) =
      Z.totalHom D D + n * Z.totalHom D Z.S * Z.totalHom Z.S D - 2 := by
  rw [Z.totalHom_twistPow hD D, h1]; ring

end SphericalTwistData

end CategoryTheory.Pretriangulated
