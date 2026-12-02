/-
Copyright (c) 2026 Chris Dare. All rights reserved.
Released under the MIT license.
-/
import K3Twists.RingTheory.Polynomial.ContactOrder
import Mathlib.Algebra.BigOperators.Intervals

/-!
# Frozen flags measure the order of contact

Let `X` be a K3 surface, `C ⊂ X` a smooth rational `(-2)`-curve with local equation `v` at a point
`p`, `A = 𝒪_C(-1)`, `T` an elliptic curve, `Y = X × T` and `K` the push-forward of `A` to the fibre
`X × {o}`. Let `Z` be a curvilinear subscheme of `X` of length `m` at `p`, with algebra
`R = k[s]/(s^m)` (`Polynomial.Truncated k m`) and truncations `Z_j`, `1 ≤ j ≤ m`, of algebra
`k[s]/(s^j)`. The image of `v` in `R` is again written `v`. Then `Z_j ⊂ C` iff `v ∈ (s^j)`.

For each `j`, freeze `F_j`, the push-forward of `𝒪_{Z_j}` to the fibre, as a quotient, and count
the epimorphisms `H ↠ F_j` with pure one-dimensional middle and kernel isomorphic to `K`, modulo
the isomorphisms that fix the quotient (the *flag fibre* over `Z_j`). The **frozen coefficient**
`c_j` is the Euler integral, with compact supports, of the Behrend function of the stack
`Coh(Y)` pulled back along the middle-sheaf map (a numerical Hall integral in the sense of
Bridgeland, *An introduction to motivic Hall algebras*, arXiv:1002.4372, §§5–6).

`Polynomial.Truncated.FrozenFlagHypotheses v` takes two fields:

* `eulerFibre_eq`: the flag fibre over `Z_j` is the affine space `𝔸^{j-1}` when `Z_j ⊂ C`, the
  units of `k[s]/(s^j)` modulo scalars, and empty otherwise; so its Euler characteristic with
  compact supports is `1` or `0`;
* `weight_eq`: on a nonempty fibre the Behrend weight is `+1`: the middle sheaf is the push-forward
  of the line bundle `A(jp)` on `C`, whose only deformation is the translation along `T`, and the
  stack of such sheaves is smooth of dimension `1 - 1 = 0`.

**Both fields have no published proof and no human review.** A theorem over them is only as good
as the fields. With them, the coefficient is `c_j = 1_{j ≤ q}` for the contact order
`q = dim_k R/(v)` (`FrozenFlagHypotheses.coeff_eq`), from
`Polynomial.Truncated.mem_span_pow_iff`, and `∑_{j=1}^m c_j = q`
(`FrozenFlagHypotheses.sum_coeff`): the frozen integrals recover the order of contact of `Z`
with `C`. The mass increment `4q` per full meridian that this integer multiplies is
`PreStabilityCondition.WithClassMap.ContactLadderHypotheses.mass_eq_add_of_frozenFlags`.

## Real objects

The moduli stacks of sheaves on `Y`, the Behrend function and Hall integration are not in Mathlib
or in the library, so neither field has a geometric instance. The instance `ofContact` meets them
by the values they assert, for every `v`: on the algebras of the two length-two schemes of
`K3TwistsTest/FramedFieldsModel.lean`, the quotients by `(u², v)` and `(u, v²)`, it gives the
coefficients `(1, 1)` and `(1, 0)`.
-/

open Polynomial Module

namespace Polynomial.Truncated

variable {k : Type*} [Field k] {m : ℕ}

open scoped Classical in
/-- **The frozen flags of a curvilinear scheme against a curve.** For the image `v` of a local
equation of the curve `C` in the algebra `k[s]/(s^m)` of the scheme `Z`, the Euler characteristic
with compact supports of the flag fibre over each truncation `Z_j` and the Behrend weight on it.
See the module docstring for the moduli problem and the source of the fields. -/
structure FrozenFlagHypotheses (v : Truncated k m) where
  /-- The Euler characteristic with compact supports of the flag fibre over `Z_j`. -/
  eulerFibre : ℕ → ℤ
  /-- The Behrend weight on the flag fibre over `Z_j`, constant on the fibre. -/
  weight : ℕ → ℤ
  /-- **The flag fibre** over `Z_j` is `𝔸^{j-1}` if `Z_j ⊂ C`, that is `v ∈ (s^j)`, and empty
  otherwise. **This statement has no published proof and no human review.** -/
  eulerFibre_eq : ∀ j, 1 ≤ j → j ≤ m →
    eulerFibre j = if v ∈ Ideal.span {(s : Truncated k m) ^ j} then 1 else 0
  /-- **The Behrend weight is `+1`** on a nonempty flag fibre. **This statement has no published
  proof and no human review.** -/
  weight_eq : ∀ j, 1 ≤ j → j ≤ m → v ∈ Ideal.span {(s : Truncated k m) ^ j} → weight j = 1

namespace FrozenFlagHypotheses

variable {v : Truncated k m} (Φ : FrozenFlagHypotheses v)

/-- The frozen coefficient `c_j`: the Behrend weight integrated over the flag fibre. -/
def coeff (j : ℕ) : ℤ :=
  Φ.weight j * Φ.eulerFibre j

open scoped Classical in
/-- **The frozen coefficient is the indicator of `Z_j ⊂ C`.** Uses the fields `eulerFibre_eq` and
`weight_eq`. -/
theorem coeff_eq_ite_mem {j : ℕ} (h1 : 1 ≤ j) (hm : j ≤ m) :
    Φ.coeff j = if v ∈ Ideal.span {(s : Truncated k m) ^ j} then 1 else 0 := by
  rw [coeff, Φ.eulerFibre_eq j h1 hm]
  split_ifs with h
  · rw [Φ.weight_eq j h1 hm h, mul_one]
  · rw [mul_zero]

/-- **`c_j = 1_{j ≤ q}`** for the contact order `q`. Uses the fields `eulerFibre_eq` and
`weight_eq`. -/
theorem coeff_eq {j : ℕ} (h1 : 1 ≤ j) (hm : j ≤ m) :
    Φ.coeff j = if j ≤ contactOrder v then 1 else 0 := by
  classical
  rw [Φ.coeff_eq_ite_mem h1 hm, if_congr (mem_span_pow_iff v hm) rfl rfl]

open scoped Classical in
/-- **The frozen integrals recover the order of contact**: `∑_{j=1}^m c_j = q`. Uses the fields
`eulerFibre_eq` and `weight_eq`. -/
theorem sum_coeff : ∑ j ∈ Finset.Icc 1 m, Φ.coeff j = contactOrder v := by
  have h : ∀ j ∈ Finset.Icc 1 m, Φ.coeff j =
      ((if v ∈ Ideal.span {(s : Truncated k m) ^ j} then 1 else 0 : ℕ) : ℤ) := fun j hj => by
    rw [Φ.coeff_eq_ite_mem (Finset.mem_Icc.1 hj).1 (Finset.mem_Icc.1 hj).2]
    split_ifs <;> simp
  rw [Finset.sum_congr rfl h, ← Nat.cast_sum, sum_indicator_mem_span_pow]

open scoped Classical in
/-- **The consistency model**: the values the fields assert, for every `v`. -/
noncomputable def ofContact (v : Truncated k m) : FrozenFlagHypotheses v where
  eulerFibre j := if v ∈ Ideal.span {(s : Truncated k m) ^ j} then 1 else 0
  weight _ := 1
  eulerFibre_eq _ _ _ := rfl
  weight_eq _ _ _ _ := rfl

end FrozenFlagHypotheses

end Polynomial.Truncated
