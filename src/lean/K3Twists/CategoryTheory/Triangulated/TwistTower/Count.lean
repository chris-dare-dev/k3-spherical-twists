/-
Copyright (c) 2026 Chris Dare. All rights reserved.
Released under the MIT license.
-/
import K3Twists.CategoryTheory.Triangulated.TwistTower

/-!
# The twist count for both signs

For a tower `F_m = T_S^m F` of a spherical twist with test object `E` (`TwistTower`), write
`a_N = h(E, T_S^N F)` and `g = h(E, S) h(S, F)`. For every integer `N`,

  `h(E, T_S^N F) = |N| g + h(E, F) - 2 r_N`,  `0 ≤ r_N ≤ h(E, F)`
  (`TwistTower.a_eq_twistDefect`, `TwistTower.twistDefect_nonneg`, `TwistTower.twistDefect_le`),

and `r_N` does not decrease as `|N|` grows, for each sign of `N`
(`TwistTower.twistDefect_le_succ`, `TwistTower.twistDefect_neg_le_succ`). The defect has a
meaning in each sign:

* for `N = n ≥ 0`, `r_n` is the rank of `Hom^*(E, P_n(F)) → Hom^*(E, F)`, that is the total
  dimension of the kernel of `Hom^*(E, F) → Hom^*(E, T^n F)`;
* for `N = -n < 0`, `r_{-n}` is the total rank of the connecting maps
  `Hom^*(E, F) → Hom^*(E, P_n(T^{-n}F)⟦1⟧)`, that is the total dimension of the cokernel of
  `Hom^*(E, T^{-n} F) → Hom^*(E, F)`.

The positive sign is also `SphericalTwistData.totalHom_twistPow`. Both are deductions from the
fields of `TwistTower`, whose count `h(E, P_n(F_m)) = n g` is the formula for the cone of
`F_m → F_{m+n}`.
-/

noncomputable section

open CategoryTheory Limits Module

namespace CategoryTheory.Pretriangulated

namespace TwistTower

variable {k : Type*} [Field k] {C : Type*} [Category C] [Preadditive C] [HasShift C ℤ]
  [Linear k C] [HasZeroObject C] [∀ n : ℤ, (CategoryTheory.shiftFunctor C n).Additive]
  [Pretriangulated C] [∀ (X Y : C) (j : ℤ), FiniteDimensional k (ShiftedHom X Y j)]
  (Z : TwistTower k C)

/-- The connecting total `R(m, n) = Σ_j rk(Hom(E, F_{m+n}⟦j⟧) → Hom(E, P_n(F_m)⟦j+1⟧))` of the
fibre triangle of `F_m → F_{m+n}`: the total dimension of the cokernel of
`Hom^*(E, F_m) → Hom^*(E, F_{m+n})`. -/
def fibreConnTotal (m : ℤ) (n : ℕ) : ℕ :=
  ((Z.fibreTriangle m n).connectingRank k Z.E (Z.support_finite _ _)).poincareOne

lemma fibreConnTotal_le (m : ℤ) (n : ℕ) : Z.fibreConnTotal m n ≤ Z.a (m + n) :=
  TwistTowerAux.poincareOne_le_of_le fun j => by
    simp only [Triangle.connectingRank_apply, homDim_apply]
    exact LinearMap.finrank_range_le _

lemma fibreConnTotal_le_mul (m : ℤ) (n : ℕ) : Z.fibreConnTotal m n ≤ n * Z.g := by
  have h := Triangle.connectingTotal_le_obj₁ k Z.E (T := Z.fibreTriangle m n)
    (Z.support_finite _ _) (Z.support_finite _ _) (Z.fibre_distinguished m n)
  have hP := Z.count_P' m n
  simp only [totalHom] at hP
  simp only [Triangle.mk_obj₁] at h
  rw [hP] at h
  exact h

lemma mul_le_fibreConnTotal_add (m : ℤ) (n : ℕ) : n * Z.g ≤ Z.fibreConnTotal m n + Z.a m := by
  have h := Triangle.obj₁_le_connectingTotal_add k Z.E (T := Z.fibreTriangle m n)
    (Z.support_finite _ _) (Z.support_finite _ _) (Z.support_finite _ _)
    (Z.fibre_distinguished m n)
  have hP := Z.count_P' m n
  simp only [totalHom] at hP
  simp only [Triangle.mk_obj₁, Triangle.mk_obj₂] at h
  rw [hP] at h
  exact h

/-- **The rank defect of `T_S^N`.** For `N = n ≥ 0`, `n g - R(0, n)`, the rank of
`Hom^*(E, P_n(F)) → Hom^*(E, F)`; for `N = -n < 0`, `R(-n, n)`, the total rank of the connecting
maps out of `Hom^*(E, F)`. -/
def twistDefect (N : ℤ) : ℤ :=
  if 0 ≤ N then (N.toNat * Z.g : ℕ) - (Z.fibreConnTotal 0 N.toNat : ℤ)
  else (Z.fibreConnTotal N N.natAbs : ℤ)

omit [∀ (X Y : C) (j : ℤ), FiniteDimensional k (ShiftedHom X Y j)] in
lemma a_cast_eq {m m' : ℤ} (h : m = m') : Z.a m = Z.a m' := by rw [h]

/-- **The twist count for every power**: `h(E, T_S^N F) = |N| g + h(E, F) - 2 r_N`. -/
theorem a_eq_twistDefect (N : ℤ) :
    (Z.a N : ℤ) = |N| * Z.g + Z.a 0 - 2 * Z.twistDefect N := by
  have hfib := Z.a_add_two_mul_fibre
  simp only [twistDefect]
  split_ifs with hN
  · have h := hfib 0 N.toNat
    have e : (0 : ℤ) + (N.toNat : ℤ) = N := by omega
    rw [Z.a_cast_eq e] at h
    have : ((Z.fibreTriangle 0 N.toNat).connectingRank k Z.E (Z.support_finite _ _)).poincareOne =
      Z.fibreConnTotal 0 N.toNat := rfl
    rw [this] at h
    rw [abs_of_nonneg hN]
    have hN' : ((N.toNat : ℕ) : ℤ) = N := Int.toNat_of_nonneg hN
    push_cast
    rw [hN']
    have h' : (Z.a 0 : ℤ) + 2 * Z.fibreConnTotal 0 N.toNat = N.toNat * Z.g + Z.a N := by
      exact_mod_cast h
    rw [hN'] at h'
    linarith
  · have h := hfib N N.natAbs
    have e : N + (N.natAbs : ℤ) = 0 := by omega
    rw [Z.a_cast_eq e] at h
    have : ((Z.fibreTriangle N N.natAbs).connectingRank k Z.E (Z.support_finite _ _)).poincareOne =
      Z.fibreConnTotal N N.natAbs := rfl
    rw [this] at h
    have h' : (Z.a N : ℤ) + 2 * Z.fibreConnTotal N N.natAbs = N.natAbs * Z.g + Z.a 0 := by
      exact_mod_cast h
    rw [abs_of_neg (not_le.1 hN)]
    have : (N.natAbs : ℤ) = -N := by omega
    rw [this] at h'
    linarith

/-- `0 ≤ r_N`. -/
theorem twistDefect_nonneg (N : ℤ) : 0 ≤ Z.twistDefect N := by
  simp only [twistDefect]
  split_ifs
  · have := Z.fibreConnTotal_le_mul 0 N.toNat
    have : ((Z.fibreConnTotal 0 N.toNat : ℕ) : ℤ) ≤ ((N.toNat * Z.g : ℕ) : ℤ) := by
      exact_mod_cast this
    linarith
  · positivity

/-- `r_N ≤ h(E, F)`. -/
theorem twistDefect_le (N : ℤ) : Z.twistDefect N ≤ Z.a 0 := by
  simp only [twistDefect]
  split_ifs
  · have := Z.mul_le_fibreConnTotal_add 0 N.toNat
    have : ((N.toNat * Z.g : ℕ) : ℤ) ≤ (Z.fibreConnTotal 0 N.toNat : ℤ) + (Z.a 0 : ℤ) := by
      exact_mod_cast this
    linarith
  · have := Z.fibreConnTotal_le N N.natAbs
    have e : N + (N.natAbs : ℤ) = 0 := by omega
    rw [Z.a_cast_eq e] at this
    exact_mod_cast this

/-- **The count with its defect**, in the form `∃ r`: for every integer `N`,
`h(E, T_S^N F) = |N| g + h(E, F) - 2 r` with `0 ≤ r ≤ h(E, F)`. -/
theorem exists_a_eq (N : ℤ) :
    ∃ r : ℤ, 0 ≤ r ∧ r ≤ Z.a 0 ∧ (Z.a N : ℤ) = |N| * Z.g + Z.a 0 - 2 * r :=
  ⟨Z.twistDefect N, Z.twistDefect_nonneg N, Z.twistDefect_le N, Z.a_eq_twistDefect N⟩

/-- **`r_n ≤ r_{n+1}`** for `n ≥ 0`: the increment is the number `e_n` of classes that end at
`n`. -/
theorem twistDefect_succ_eq (n : ℕ) :
    Z.twistDefect (n + 1) = Z.twistDefect n + Z.endCount n := by
  have h1 := Z.a_eq_twistDefect (n + 1)
  have h0 := Z.a_eq_twistDefect n
  have hs := Z.a_succ_sub n
  rw [abs_of_nonneg (by positivity)] at h1 h0
  linarith

theorem twistDefect_le_succ (n : ℕ) : Z.twistDefect n ≤ Z.twistDefect (n + 1) := by
  rw [Z.twistDefect_succ_eq]; linarith [(Z.endCount n).zero_le]

/-- **`r_{-n} ≤ r_{-(n+1)}`** for `n ≥ 0`: the increment is `g - e_{-(n+1)}`, the number `s_{-n}`
of classes that start at `-n`. -/
theorem twistDefect_neg_succ_eq (n : ℕ) :
    Z.twistDefect (-(n + 1)) = Z.twistDefect (-n) + (Z.g - Z.endCount (-(n + 1))) := by
  have h1 := Z.a_eq_twistDefect (-(n + 1))
  have h0 := Z.a_eq_twistDefect (-n)
  have hs := Z.a_succ_sub (-(n + 1))
  rw [show -((n : ℤ) + 1) + 1 = -n by ring] at hs
  rw [abs_neg, abs_of_nonneg (by positivity)] at h1 h0
  linarith

theorem twistDefect_neg_le_succ (n : ℕ) :
    Z.twistDefect (-n) ≤ Z.twistDefect (-(n + 1)) := by
  rw [Z.twistDefect_neg_succ_eq]
  have := Z.endCount_le_g (-(n + 1))
  have : (Z.endCount (-(n + 1)) : ℤ) ≤ Z.g := by exact_mod_cast this
  linarith

/-- **Monotonicity in `|N|`, each sign**: `r_N ≤ r_{N'}` whenever `N, N'` have the same sign and
`|N| ≤ |N'|`. -/
theorem twistDefect_mono {N N' : ℤ} (hsign : 0 ≤ N * N') (hle : |N| ≤ |N'|) :
    Z.twistDefect N ≤ Z.twistDefect N' := by
  have pos : ∀ a b : ℕ, a ≤ b → Z.twistDefect a ≤ Z.twistDefect b := by
    intro a b hab
    induction b, hab using Nat.le_induction with
    | base => exact le_rfl
    | succ b _ ih => exact ih.trans (by exact_mod_cast Z.twistDefect_le_succ b)
  have neg : ∀ a b : ℕ, a ≤ b → Z.twistDefect (-a) ≤ Z.twistDefect (-b) := by
    intro a b hab
    induction b, hab using Nat.le_induction with
    | base => exact le_rfl
    | succ b _ ih => exact ih.trans (by exact_mod_cast Z.twistDefect_neg_le_succ b)
  rcases le_total 0 N with hN | hN
  · rcases eq_or_lt_of_le hN with rfl | hN'
    · -- `N = 0`, where `r_0 = 0`
      have h0 := Z.a_eq_twistDefect 0
      have hz : Z.twistDefect 0 = 0 := by simp at h0; linarith
      rw [hz]; exact Z.twistDefect_nonneg N'
    have hN'' : 0 ≤ N' := by
      by_contra h; have h := not_le.1 h; nlinarith
    rw [abs_of_nonneg hN, abs_of_nonneg hN''] at hle
    have := pos N.toNat N'.toNat (by omega)
    rwa [Int.toNat_of_nonneg hN, Int.toNat_of_nonneg hN''] at this
  · rcases eq_or_lt_of_le hN with h | hN'
    · rw [h] at hle hsign ⊢
      have h0 := Z.a_eq_twistDefect 0
      have hz : Z.twistDefect 0 = 0 := by simp at h0; linarith
      rw [hz]; exact Z.twistDefect_nonneg N'
    have hN'' : N' ≤ 0 := by
      by_contra h; have h := not_le.1 h; nlinarith
    rw [abs_of_nonpos hN, abs_of_nonpos hN''] at hle
    have := neg N.natAbs N'.natAbs (by omega)
    rwa [show -(N.natAbs : ℤ) = N by omega, show -(N'.natAbs : ℤ) = N' by omega] at this

end TwistTower

end CategoryTheory.Pretriangulated
