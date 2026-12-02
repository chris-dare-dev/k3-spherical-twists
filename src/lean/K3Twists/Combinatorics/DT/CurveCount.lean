/-
Copyright (c) 2026 Chris Dare. All rights reserved.
Released under the MIT license.
-/
import K3Twists.Combinatorics.DT.RootIndicator

/-!
# The local genus-zero count of an exceptional cycle is the root indicator

Let `X` be a K3 surface with an exceptional configuration of smooth rational `(-2)`-curves
`C_i`, `i ∈ σ`, with intersection numbers `C_i · C_j = e i j` for `i ≠ j` (`0` or `1`) and
negative definite intersection matrix (finite ADE type, `Quiver.IsFiniteType`). Let `T` be an
elliptic curve and `Y = X × T`. For a nonzero effective cycle `D = ∑ m_i C_i` placed in one fibre
`X × {o}`, the **local genus-zero integer** `n_D` is the Maulik–Toda integral of the Behrend
function of the coarse moduli scheme of stable pure one-dimensional sheaves on `Y` of class `D`
and Euler characteristic one over the sheaves with fundamental cycle `D × {o}` (Maulik–Toda,
*Gopakumar–Vafa invariants via vanishing cycles*, arXiv:1610.07303, Lemma 2.6, Remark 3.2,
Definition 3.9).

`Quiver.LocalCurveCountHypotheses e` takes these integers with one field,
`n_eq_indicator`: `n_D = -1` if `D² = -2` and `n_D = 0` otherwise. The argument adapts the
structure-sheaf argument of Bryan–Gholampour (*The quantum McKay correspondence for polyhedral
singularities*, Invent. Math. 178 (2009), §2, Lemmas 2.2–2.4), proved there for a different
threefold: a stable sheaf over `D × {o}` is the push-forward of `𝒪_D`, which exists exactly when
`D² = -2`, and its moduli space is a translate family isomorphic to `T`, smooth of dimension one
with Behrend weight `-1`. **The field has no published proof and no human review.** A theorem over
it is only as good as the field.

With the field, the curve counts read what the root indicator reads
(`Combinatorics/DT/RootIndicator.lean`):

* the nonzero values on effective cycles are exactly the positive roots
  (`LocalCurveCountHypotheses.n_eq_neg_one_iff`, `n_eq_zero_iff`), nonreduced roots included;
* on a pair of distinct curves the count is `-1` exactly when they meet (`n_pair`), so the
  counts on pairs recover the intersection numbers (`ext_eq_of_n_pair`);
* the count vanishes at twice a cycle (`n_two_smul`);
* **the curve count is the local BPS invariant of the wall** (`n_eq_omega`): for the BPS
  interface `Quiver.BPSHypotheses e` of a wall whose `Ext`-quiver is `e`, `n_D = Ω_D`. This uses
  the CY3 local model `Quiver.BPSHypotheses.localModel` through
  `Quiver.BPSHypotheses.omega_eq_indicator`, so the pair test on `Ω`
  (`Quiver.BPSHypotheses.ext_eq_of_omega_pair`) is a test on the curve counts.

## Real objects

The moduli schemes of sheaves on `X × T`, the Behrend function and the Maulik–Toda integral are
not in Mathlib or in the library, so `n_eq_indicator` has no geometric instance. The instance on
the elliptic K3 surface with a section, whose only `(-2)`-curve is the section `C`
(`AlgebraicGeometry.K3.EllipticWithSection.sectionCurveCount`), computes the intersection data
from the Néron–Severi lattice and meets the field by the indicator; it is an `A₁` configuration.
`K3TwistsTest/FramedFieldsModel.lean` gives the `A₂` chain as a consistency model.
-/

open MvPowerSeries.FramedMultiplier CoxeterMatrix

namespace Quiver

variable {σ : Type*} [Fintype σ] [DecidableEq σ]

/-- **The local genus-zero counts of an exceptional configuration.** For an exceptional
configuration of `(-2)`-curves with intersection numbers `e`, the local genus-zero integers
`n_D` of the effective cycles `D` on `X × T`, with the field that they are the root indicator.
See the module docstring for the definition of `n_D` and the source of the field. -/
structure LocalCurveCountHypotheses (e : σ → σ → ℕ) where
  /-- The intersection numbers are symmetric. -/
  symm : ∀ i j, e i j = e j i
  /-- Distinct curves of the configuration meet at most once (`C_i · C_j ≤ 1`). -/
  le_one : ∀ i j, e i j ≤ 1
  /-- The intersection matrix is negative definite: the configuration is exceptional. -/
  finiteType : IsFiniteType e
  /-- The local genus-zero integer `n_D` of the effective cycle `D = ∑ m_i C_i`, `m = D`. -/
  n : (σ →₀ ℕ) → ℤ
  /-- **The local genus-zero count is the root indicator**: `n_D = -1` if `D² = -2` and
  `n_D = 0` otherwise. The argument adapts Bryan–Gholampour (Invent. Math. 178 (2009), §2) to the
  product of a K3 surface with an elliptic curve. **This statement has no published proof and no
  human review.** -/
  n_eq_indicator : ∀ α : Pos σ,
    n α.1 = if rootForm e (dimVec α.1) (dimVec α.1) = -2 then -1 else 0

namespace LocalCurveCountHypotheses

variable {e : σ → σ → ℕ} (N : LocalCurveCountHypotheses e)

/-- **The nonzero counts are the positive roots**: `n_D = -1` iff `D` is a real root. Uses the
field `n_eq_indicator`. -/
theorem n_eq_neg_one_iff (α : Pos σ) : N.n α.1 = -1 ↔ IsRealRoot e (dimVec α.1) := by
  rw [N.n_eq_indicator, isRealRoot_iff N.symm N.finiteType (isPositiveVector_dimVec α)]
  split_ifs with h <;> simp [h]

/-- `n_D = 0` iff `D` is not a real root. Uses the field `n_eq_indicator`. -/
theorem n_eq_zero_iff (α : Pos σ) : N.n α.1 = 0 ↔ ¬IsRealRoot e (dimVec α.1) := by
  rw [← N.n_eq_neg_one_iff, N.n_eq_indicator]
  split_ifs <;> simp

/-- **The pair test on curve counts**: for distinct curves, `n_{C_i + C_j} = -1` if they meet and
`0` otherwise. Uses the field `n_eq_indicator`. -/
theorem n_pair {i j : σ} (hij : i ≠ j) :
    N.n (Finsupp.single i 1 + Finsupp.single j 1) = if e i j = 1 then -1 else 0 := by
  have hne : Finsupp.single i 1 + Finsupp.single j 1 ≠ 0 := by simp
  have := N.n_eq_indicator ⟨_, hne⟩
  simp only [dimVec_pair, rootForm_pair_eq_neg_two_iff N.symm hij] at this
  exact this

/-- **The counts on pairs recover the intersection numbers.** Uses the field `n_eq_indicator`. -/
theorem ext_eq_of_n_pair {i j : σ} (hij : i ≠ j) :
    e i j = if N.n (Finsupp.single i 1 + Finsupp.single j 1) = -1 then 1 else 0 := by
  rw [N.n_pair hij]
  have := N.le_one i j
  by_cases h : e i j = 1
  · simp [h]
  · simp only [h, ↓reduceIte]
    norm_num
    omega

/-- **The count vanishes at twice a cycle.** Uses the field `n_eq_indicator`. -/
theorem n_two_smul (α : Pos σ) : N.n (α.1 + α.1) = 0 := by
  have hne : α.1 + α.1 ≠ 0 := by simpa using α.2
  rw [N.n_eq_indicator ⟨_, hne⟩, ite_eq_right_of_eq_false]
  refine eq_false fun h => ?_
  have h2 : dimVec (α.1 + α.1) = dimVec α.1 + dimVec α.1 := by
    ext i; simp [dimVec]
  simp only [h2, map_add, LinearMap.add_apply] at h
  have := N.finiteType _ (isPositiveVector_dimVec α).2
  obtain ⟨m, hm⟩ := even_rootForm_self N.symm (dimVec α.1)
  omega

/-- **The curve count is the local BPS invariant** of a wall with `Ext`-quiver `e`:
`n_D = Ω_D`. Uses the field `n_eq_indicator` and the CY3 local model
`Quiver.BPSHypotheses.localModel`. -/
theorem n_eq_omega (H : BPSHypotheses e) (α : Pos σ) : N.n α.1 = H.Ω α.1 := by
  rw [N.n_eq_indicator, H.omega_eq_indicator N.symm N.finiteType]

/-- **The consistency model**: the root indicator itself, on any symmetric configuration of finite
type with intersection numbers at most one. -/
noncomputable def ofIndicator (he : ∀ i j, e i j = e j i) (hle : ∀ i j, e i j ≤ 1)
    (hfin : IsFiniteType e) : LocalCurveCountHypotheses e where
  symm := he
  le_one := hle
  finiteType := hfin
  n α := if α = 0 then 0 else if rootForm e (dimVec α) (dimVec α) = -2 then -1 else 0
  n_eq_indicator α := by simp [α.2]

end LocalCurveCountHypotheses

end Quiver
