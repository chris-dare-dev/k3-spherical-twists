/-
Copyright (c) 2026 Chris Dare. All rights reserved.
Released under the MIT license.
-/
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.RingTheory.Nilpotent.Basic

/-!
# Contact order in a truncated polynomial ring

Let `k` be a field and `R = k[s]/(s^m)`, the algebra of a curvilinear scheme of length `m` at a
point (`Polynomial.Truncated k m`). For `v ∈ R`, its **contact order** is
`q = dim_k R/(v)` (`Polynomial.Truncated.contactOrder`). For a local equation `v` of a curve `C`
through the point, `R/(v)` is the algebra of the scheme-theoretic intersection with `C`, and `q`
is its length. Then:

* `dim_k ker(v·) = q` (`finrank_ker_mulLeft`): multiplication by `v` has kernel and cokernel of
  the same dimension, by rank–nullity;
* `v = s^q u` with `u` a unit and `q ≤ m` (`exists_eq_pow_mul_unit`, `contactOrder_le`);
* `v ∈ (s^j) ↔ j ≤ q` for `j ≤ m` (`mem_span_pow_iff`): the truncation of length `j` lies on `C`
  exactly for `j ≤ q`;
* `∑_{j = 1}^m 1_{v ∈ (s^j)} = q` (`sum_indicator_mem_span_pow`).

These are the algebraic statements behind the frozen-quotient count of the order of contact of a
curvilinear scheme with a curve; the flag spaces and their Behrend weights are not formalized.
-/

open Polynomial Module

namespace Polynomial

/-- **The truncated polynomial ring** `k[s]/(s^m)`. -/
abbrev Truncated (k : Type*) [Field k] (m : ℕ) : Type _ := AdjoinRoot (X ^ m : k[X])

namespace Truncated

variable {k : Type*} [Field k] {m : ℕ}

instance (k : Type*) [Field k] (m : ℕ) : FiniteDimensional k (Truncated k m) :=
  (AdjoinRoot.powerBasis' (monic_X_pow m)).finite

/-- The generator `s`. -/
noncomputable abbrev s : Truncated k m := AdjoinRoot.root (X ^ m)

theorem finrank_eq (k : Type*) [Field k] (m : ℕ) : finrank k (Truncated k m) = m :=
  (AdjoinRoot.powerBasis' (monic_X_pow m)).finrank.trans (natDegree_X_pow m)

theorem s_pow_eq_mk (q : ℕ) : (s : Truncated k m) ^ q = AdjoinRoot.mk _ (X ^ q) := by
  rw [map_pow, AdjoinRoot.mk_X]

theorem s_pow_self : (s : Truncated k m) ^ m = 0 := by
  rw [s_pow_eq_mk, AdjoinRoot.mk_self]

/-- **Every element is a power of `s` times a unit**: `v = s^q u` with `q ≤ m`. -/
theorem exists_eq_pow_mul_unit (v : Truncated k m) :
    ∃ q ≤ m, ∃ u : (Truncated k m)ˣ, v = s ^ q * (u : Truncated k m) := by
  obtain ⟨p, rfl⟩ := AdjoinRoot.mk_surjective v
  by_cases hp : X ^ m ∣ p
  · refine ⟨m, le_rfl, 1, ?_⟩
    rw [Units.val_one, mul_one, s_pow_self, AdjoinRoot.mk_eq_zero]
    exact hp
  have hp0 : p ≠ 0 := fun h => hp (h ▸ dvd_zero _)
  obtain ⟨g, hpg, hg⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd p hp0 0
  simp only [map_zero, sub_zero] at hpg hg
  set q := rootMultiplicity 0 p
  have hqm : q < m := by
    by_contra h
    exact hp (((pow_dvd_pow X (not_lt.1 h)).trans (dvd_mul_right _ g)).trans hpg.symm.dvd)
  have hc : g.coeff 0 ≠ 0 := fun h => hg (X_dvd_iff.2 h)
  have hunit : IsUnit (AdjoinRoot.mk (X ^ m) g) := by
    have hsplit : AdjoinRoot.mk (X ^ m) g =
        algebraMap k (Truncated k m) (g.coeff 0) + s * AdjoinRoot.mk (X ^ m) (divX g) := by
      conv_lhs => rw [← X_mul_divX_add g]
      rw [map_add, map_mul, AdjoinRoot.mk_X, AdjoinRoot.mk_C, add_comm]
      rfl
    rw [hsplit]
    refine IsNilpotent.isUnit_add_left_of_commute ⟨m, ?_⟩
      ((isUnit_iff_ne_zero.2 hc).map _) (Commute.all _ _)
    rw [mul_pow, s_pow_self, zero_mul]
  refine ⟨q, hqm.le, hunit.unit, ?_⟩
  rw [IsUnit.unit_spec, hpg, map_mul, s_pow_eq_mk]

/-- **Powers of `s` and the ideals `(s^j)`**: for `q, j ≤ m`, `s^q ∈ (s^j)` iff `j ≤ q`. -/
theorem pow_mem_span_pow_iff {q j : ℕ} (hq : q ≤ m) (hj : j ≤ m) :
    (s : Truncated k m) ^ q ∈ Ideal.span {(s : Truncated k m) ^ j} ↔ j ≤ q := by
  rw [Ideal.mem_span_singleton]
  refine ⟨fun h => ?_, fun h => pow_dvd_pow _ h⟩
  by_contra hjq
  obtain ⟨w, hw⟩ := h
  obtain ⟨w', rfl⟩ := AdjoinRoot.mk_surjective w
  rw [s_pow_eq_mk, s_pow_eq_mk, ← map_mul, AdjoinRoot.mk_eq_mk] at hw
  have := X_pow_dvd_iff.1 hw q (by omega)
  rw [coeff_sub, coeff_X_pow_self, coeff_X_pow_mul'] at this
  simp [show ¬j ≤ q by omega] at this

/-- The quotient by `(s^q)` has dimension `q`, for `q ≤ m`. -/
theorem finrank_quotient_span_pow {q : ℕ} (hq : q ≤ m) :
    finrank k (Truncated k m ⧸ Ideal.span {(s : Truncated k m) ^ q}) = q := by
  have hle : Ideal.span {(X ^ m : k[X])} ≤ Ideal.span {X ^ q} :=
    Ideal.span_singleton_le_span_singleton.2 (pow_dvd_pow X hq)
  let I := Ideal.span {(X ^ m : k[X])}
  have hmap : Ideal.span {Ideal.Quotient.mk I (X ^ q)} =
      (Ideal.span {(X ^ q : k[X])}).map (Ideal.Quotient.mkₐ k I) := by
    rw [Ideal.map_span, Set.image_singleton]
    rfl
  have key : finrank k ((k[X] ⧸ I) ⧸ Ideal.span {Ideal.Quotient.mk I (X ^ q)}) = q := by
    rw [(Ideal.quotientEquivAlgOfEq k hmap).toLinearEquiv.finrank_eq,
      (DoubleQuot.quotQuotEquivQuotOfLEₐ k hle).toLinearEquiv.finrank_eq]
    exact finrank_eq k q
  rw [s_pow_eq_mk]
  exact key

/-- **The contact order** `q = dim_k R/(v)`. -/
noncomputable def contactOrder (v : Truncated k m) : ℕ :=
  finrank k (Truncated k m ⧸ Ideal.span {v})

theorem contactOrder_eq {v : Truncated k m} {q : ℕ} (hq : q ≤ m) (u : (Truncated k m)ˣ)
    (hv : v = s ^ q * (u : Truncated k m)) : contactOrder v = q := by
  rw [contactOrder, hv, Ideal.span_singleton_mul_right_unit u.isUnit, finrank_quotient_span_pow hq]

/-- `v = s^q u` with `q` its contact order and `u` a unit. -/
theorem exists_eq_pow_contactOrder_mul_unit (v : Truncated k m) :
    ∃ u : (Truncated k m)ˣ, v = s ^ contactOrder v * (u : Truncated k m) := by
  obtain ⟨q, hq, u, hv⟩ := exists_eq_pow_mul_unit v
  exact ⟨u, by rw [contactOrder_eq hq u hv, hv]⟩

theorem contactOrder_le (v : Truncated k m) : contactOrder v ≤ m := by
  obtain ⟨q, hq, u, hv⟩ := exists_eq_pow_mul_unit v
  rw [contactOrder_eq hq u hv]
  exact hq

/-- **Kernel and cokernel of multiplication by `v`**: `dim_k ker(v·) = dim_k R/(v) = q`. -/
theorem finrank_ker_mulLeft (v : Truncated k m) :
    finrank k (LinearMap.ker (LinearMap.mulLeft k v)) = contactOrder v := by
  have h1 := LinearMap.finrank_range_add_finrank_ker (LinearMap.mulLeft k v)
  have hrange : LinearMap.range (LinearMap.mulLeft k v) =
      (Ideal.span {v}).restrictScalars k := by
    ext x
    simp only [LinearMap.mem_range, LinearMap.mulLeft_apply, Submodule.restrictScalars_mem,
      Ideal.mem_span_singleton']
    exact ⟨fun ⟨y, hy⟩ => ⟨y, by rw [mul_comm, hy]⟩, fun ⟨y, hy⟩ => ⟨y, by rw [mul_comm, hy]⟩⟩
  have h2 := Submodule.finrank_quotient_add_finrank ((Ideal.span {v}).restrictScalars k)
  rw [contactOrder, ← (Submodule.Quotient.restrictScalarsEquiv k (Ideal.span {v})).finrank_eq]
  rw [hrange] at h1
  omega

/-- **The truncations on the curve**: for `j ≤ m`, `v ∈ (s^j)` iff `j` is at most the contact
order. -/
theorem mem_span_pow_iff (v : Truncated k m) {j : ℕ} (hj : j ≤ m) :
    v ∈ Ideal.span {(s : Truncated k m) ^ j} ↔ j ≤ contactOrder v := by
  obtain ⟨u, hv⟩ := exists_eq_pow_contactOrder_mul_unit v
  conv_lhs => rw [hv]
  rw [← pow_mem_span_pow_iff (k := k) (contactOrder_le v) hj]
  exact ⟨fun h => by simpa using Ideal.mul_mem_right (↑u⁻¹ : Truncated k m) _ h,
    fun h => Ideal.mul_mem_right _ _ h⟩

open scoped Classical in
/-- **The sum of the indicators** `∑_{j = 1}^m 1_{v ∈ (s^j)}` is the contact order. -/
theorem sum_indicator_mem_span_pow (v : Truncated k m) :
    ∑ j ∈ Finset.Icc 1 m, (if v ∈ Ideal.span {(s : Truncated k m) ^ j} then 1 else 0) =
      contactOrder v := by
  have h : ∀ j ∈ Finset.Icc 1 m, (if v ∈ Ideal.span {(s : Truncated k m) ^ j} then 1 else 0) =
      if j ≤ contactOrder v then 1 else 0 := fun j hj => by
    rw [if_congr (mem_span_pow_iff v (Finset.mem_Icc.1 hj).2) rfl rfl]
  rw [Finset.sum_congr rfl h, Finset.sum_boole, Nat.cast_id]
  have : (Finset.Icc 1 m).filter (· ≤ contactOrder v) = Finset.Icc 1 (contactOrder v) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_Icc]
    have := contactOrder_le v
    omega
  rw [this, Nat.card_Icc]
  omega

end Truncated

end Polynomial
