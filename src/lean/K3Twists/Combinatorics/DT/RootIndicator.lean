/-
Copyright (c) 2026 Chris Dare. All rights reserved.
Released under the MIT license.
-/
import K3Twists.Combinatorics.DT.BPS

/-!
# The root indicator at a wall of finite type

Let `e` be the `Ext`-quiver of the simples of a wall block (symmetric, loopless) whose root form
is negative definite: the wall has finite (ADE) type. Then the local BPS invariant of a positive
class `v` is the **root indicator**

  `Ω_v = -1` if `⟨v, v⟩ = -2`, and `Ω_v = 0` otherwise

(`BPSHypotheses.omega_eq_indicator`), because the root form is even (`even_rootForm_self`), so a
positive class has `⟨v, v⟩ = -2` or `⟨v, v⟩ ≤ -4` (`rootForm_self_eq_neg_two_or_le`), and in
finite type every positive class of norm `-2` is a real root (`isRealRoot_iff`). The indicator
tests every effective class, nonreduced ones included; on pairs of distinct vertices it is `-1`
exactly when they are joined by one arrow (`rootForm_pair_eq_neg_two_iff`), so it recovers the
quiver when `e ≤ 1` (`ext_eq_of_omega_pair`), and it vanishes at twice a class
(`BPSHypotheses.omega_two_smul`).

For an ADE configuration of `(-2)`-curves on a K3 surface `X` and the threefold `X × T` with `T`
an elliptic curve, the same indicator is the genus-zero local count of the cycle `v`; that
identification adapts a published proof for another threefold (Bryan–Gholampour, *The quantum
McKay correspondence for polyhedral singularities*, Invent. Math. 178 (2009), §2) and is not a
statement of this file.

The theorems about `Ω` use the CY3 local model `BPSHypotheses.localModel`, which has no published
proof and no human review.
-/

open MvPowerSeries.FramedMultiplier CoxeterMatrix

namespace Quiver

variable {σ : Type*} [Fintype σ] [DecidableEq σ] {e : σ → σ → ℕ}

/-- **Finite type**: the root form is negative definite. -/
def IsFiniteType (e : σ → σ → ℕ) : Prop :=
  ∀ v : σ → ℤ, v ≠ 0 → rootForm e v v < 0

/-- **The root form is even.** -/
theorem even_rootForm_self (he : ∀ i j, e i j = e j i) (v : σ → ℤ) : Even (rootForm e v v) := by
  rw [rootForm_apply_self]
  refine Matrix.IsSymm.even_dotProduct_mulVec ?_ (fun i => by simp [rootMatrix]) v
  ext i j
  simp only [Matrix.transpose_apply, rootMatrix, Matrix.of_apply, eq_comm, he j i]

/-- In finite type a nonzero vector has norm `-2` or at most `-4`. -/
theorem rootForm_self_eq_neg_two_or_le (he : ∀ i j, e i j = e j i) (hfin : IsFiniteType e)
    {v : σ → ℤ} (hv : v ≠ 0) : rootForm e v v = -2 ∨ rootForm e v v ≤ -4 := by
  obtain ⟨m, hm⟩ := even_rootForm_self he v
  have := hfin v hv
  omega

/-- A negative definite root form is sign coherent. -/
theorem IsFiniteType.isSignCoherent (he : ∀ i j, e i j = e j i) (hfin : IsFiniteType e) :
    IsSignCoherent e :=
  isSignCoherent_of_posSemidef e he
    (fun v => by
      by_cases hv : v = 0
      · subst hv; simp
      · exact (hfin v hv).le)
    (fun v hv => Or.inl (by_contra fun h => (hfin v h).ne hv))

/-- **In finite type the positive real roots are the positive vectors of norm `-2`.** -/
theorem isRealRoot_iff (he : ∀ i j, e i j = e j i) (hfin : IsFiniteType e) {v : σ → ℤ}
    (hv : IsPositiveVector v) : IsRealRoot e v ↔ rootForm e v v = -2 :=
  ⟨fun h => h.rootForm_self e he, fun h =>
    (exists_eq_stdRoot_of_reflect_invariant e he (hfin.isSignCoherent he) (fun _ => ())
      (fun _ _ _ _ _ => rfl) v hv h).choose_spec.2⟩

/-- The norm of the sum of two distinct simple roots is `-4 + 2 e_{ij}`. -/
theorem rootForm_pair (he : ∀ i j, e i j = e j i) {i j : σ} (hij : i ≠ j) :
    rootForm e (stdRoot i + stdRoot j) (stdRoot i + stdRoot j) = -4 + 2 * e i j := by
  simp only [map_add, LinearMap.add_apply, rootForm_stdRoot, hij, Ne.symm hij, ite_true, ite_false,
    he j i]
  ring

/-- **The pair test**: `e_i + e_j` has norm `-2` iff `i` and `j` are joined by one arrow. -/
theorem rootForm_pair_eq_neg_two_iff (he : ∀ i j, e i j = e j i) {i j : σ} (hij : i ≠ j) :
    rootForm e (stdRoot i + stdRoot j) (stdRoot i + stdRoot j) = -2 ↔ e i j = 1 := by
  rw [rootForm_pair he hij]
  omega

omit [Fintype σ] in
theorem dimVec_pair {i j : σ} :
    dimVec (Finsupp.single i 1 + Finsupp.single j 1) = stdRoot i + stdRoot j := by
  ext k
  simp [Finsupp.single_apply, Pi.single_apply, eq_comm]

namespace BPSHypotheses

variable (H : BPSHypotheses e)

/-- **The root indicator.** At a wall of finite type the local BPS invariant of a positive class
is `-1` if its norm is `-2` and `0` otherwise. Uses the CY3 local model `localModel`. -/
theorem omega_eq_indicator (he : ∀ i j, e i j = e j i) (hfin : IsFiniteType e) (α : Pos σ) :
    H.Ω α.1 = if rootForm e (dimVec α.1) (dimVec α.1) = -2 then -1 else 0 := by
  have hpos := isPositiveVector_dimVec α
  split_ifs with h
  · exact H.omega_eq_neg_one_of_isRealRoot α ((isRealRoot_iff he hfin hpos).2 h)
  · refine H.omega_eq_zero α ?_
    rcases rootForm_self_eq_neg_two_or_le he hfin hpos.2 with h' | h'
    · exact absurd h' h
    · exact h'

/-- **The pair test on `Ω`.** For distinct vertices, `Ω_{e_i + e_j} = -1` if `i` and `j` are
joined by one arrow and `0` otherwise. Uses the CY3 local model `localModel`. -/
theorem omega_pair (he : ∀ i j, e i j = e j i) (hfin : IsFiniteType e) {i j : σ} (hij : i ≠ j) :
    H.Ω (Finsupp.single i 1 + Finsupp.single j 1) = if e i j = 1 then -1 else 0 := by
  have hne : Finsupp.single i 1 + Finsupp.single j 1 ≠ 0 := by simp
  have := H.omega_eq_indicator he hfin ⟨_, hne⟩
  simp only [dimVec_pair, rootForm_pair_eq_neg_two_iff he hij] at this
  exact this

/-- **The indicator recovers the quiver** when every pair of vertices is joined by at most one
arrow, as for an ADE configuration of `(-2)`-curves. Uses the CY3 local model `localModel`. -/
theorem ext_eq_of_omega_pair (he : ∀ i j, e i j = e j i) (hfin : IsFiniteType e)
    (hle : ∀ i j, e i j ≤ 1) {i j : σ} (hij : i ≠ j) :
    e i j = if H.Ω (Finsupp.single i 1 + Finsupp.single j 1) = -1 then 1 else 0 := by
  rw [H.omega_pair he hfin hij]
  have := hle i j
  by_cases h : e i j = 1
  · simp [h]
  · simp only [h, ↓reduceIte]
    norm_num
    omega

/-- **The indicator vanishes at twice a class.** Uses the CY3 local model `localModel`. -/
theorem omega_two_smul (he : ∀ i j, e i j = e j i) (hfin : IsFiniteType e) (α : Pos σ) :
    H.Ω (α.1 + α.1) = 0 := by
  have hpos := isPositiveVector_dimVec α
  have h2 : dimVec (α.1 + α.1) = dimVec α.1 + dimVec α.1 := by
    ext i; simp [dimVec]
  have hne : α.1 + α.1 ≠ 0 := by simpa using α.2
  refine H.omega_eq_zero ⟨_, hne⟩ ?_
  simp only [h2, map_add, LinearMap.add_apply]
  have := hfin _ hpos.2
  obtain ⟨m, hm⟩ := even_rootForm_self he (dimVec α.1)
  omega

end BPSHypotheses

end Quiver
