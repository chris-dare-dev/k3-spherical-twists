/-
Copyright (c) 2026 Chris Dare. All rights reserved.
Released under the MIT license.
-/
import K3Twists.GroupTheory.GroupAction.TwistSystem
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp

/-!
# The run bound on a twist system

On a K3 surface, a run of `N` twists along a spherical object `S` applied to `F` and tested
against `E`, both with no summand built from `S`, cancels at most `h(E, F)`:

  `|h(E, T_S^N F) - |N| h(E, S) h(S, F)| ≤ h(E, F)`  for all `N ∈ ℤ`.

`RunTwistSystem` adds this **run bound** to a twist system, together with a predicate
`IsShift U i` ("`U` is a shift of the centre `S_i`") on which it is not asked, and the two
properties of shifts that a count sees: a shift of `S_i` has the counts of `S_i`, and the powers
of a twist along `S_i` keep the shifts of `S_i` and only them.

With `X(g)_{kc} = h(S_k, g S_c)`, the **centre norm** `H(g) = Σ_{k,c} X(g)_{kc}`
(`RunTwistSystem.centreNorm`), the column mass `μ_b(x) = Σ_k X(x)_{kb}` over the `k` with
`x⁻¹ S_k` not a shift of `S_b` (`RunTwistSystem.colMass`), and the row mass
`μ^b(y) = Σ_c X(y)_{bc}` over the `c` with `y S_c` not a shift of `S_b` (`RunTwistSystem.rowMass`),
the run bound gives, for every letter `T_b`,

  `|H(x T_b^N y) - |N| μ_b(x) μ^b(y)| ≤ H(xy)`  (`RunTwistSystem.abs_centreNorm_run_sub_le`).

## Status of the fields

The run bound comes from the notes: it rests on the computation of `Ext^*(S, F)` as a module over
`k[u]/u²` for an object with no summand built from `S`, which has no published proof and no human
review; it is a field. In a 2-Calabi–Yau triangulated category the same bound follows from the
count `h(E, P_N) = N h(E, S) h(S, F)` of the fibre of `F → T_S^N F`
(`CategoryTheory.Pretriangulated.TwistTower.abs_a_add_sub_le`). The properties of shifts are
elementary for spherical objects. The real-object instance needs a 2-Calabi–Yau category; the
consistency model is the skew model on `ℤ²` (`K3TwistsTest/SkewTwistModel.lean`). The instance
`AlgebraicGeometry.K3.PicardRankOne.eulerTwistSystem` does not satisfy the run bound: its letters
are reflections, so its counts stay bounded along a run.

## Main results

* `RunTwistSystem.abs_centreNorm_run_sub_le`: **a run of a twist**;
* `RunTwistSystem.abs_entry_run_sub_le`, `RunTwistSystem.entry_run_centre`,
  `RunTwistSystem.entry_zpow_of_isShift`: **one syllable**, `X(x T_a^n)_{ka} = X(x)_{ka}` and
  `|X(x T_a^n)_{kb} - |n| p_{ab} X(x)_{ka}| ≤ X(x)_{kb}` when `x⁻¹ S_k` is not a shift of `S_a`;
  otherwise row `k` is that of `T_a^n`;
* `RunTwistSystem.both_directions`: **both directions together**,
  `H(x T_b^n y) + H(x T_b^{-j} y) ≥ (n + j) μ_b(x) μ^b(y)`;
* `RunTwistSystem.centreNorm_run_ge`, `RunTwistSystem.law_at_cut`: **the law next to a long run.**
  If `μ_b(x) ≥ c₁ H(x)` and `μ^b(y) ≥ c₁ H(y)` and `H(gh) ≤ K H(g) H(h)`, then
  `H(x T_b^N y) ≥ (N c₁² / 2) H(x) H(y)` for `N ≥ 2K / c₁²`, and at every cut `g₁ g₂` of
  `x T_b^N y` with `H(g₁) H(g₂) ≤ B N H(x) H(y)`, `H(g₁ g₂) ≥ c₁² / (2B) · H(g₁) H(g₂)`;
  `RunTwistSystem.law_at_cut_before`, `RunTwistSystem.law_at_cut_one` give `B = AK` and
  `B = A²K²` for the cuts before the run and one letter into it, when `H(T_b^m) ≤ A |m|`.
-/

open Finset

/-- **A twist system with the run bound.** -/
structure RunTwistSystem (G Obj ι α : Type*) [Group G] [MulAction G Obj]
    extends HomTwistSystem G Obj ι α where
  /-- `IsShift U i`: the object `U` is a shift of the centre `S_i`. -/
  IsShift : Obj → ι → Prop
  /-- A centre is a shift of itself. -/
  isShift_centre : ∀ i, IsShift (S i) i
  /-- A shift of `S_i` has the counts of `S_i`, as a source. -/
  h_shift_left : ∀ {U : Obj} {i : ι} (W : Obj), IsShift U i → h U W = h (S i) W
  /-- A shift of `S_i` has the counts of `S_i`, as a target. -/
  h_shift_right : ∀ {U : Obj} {i : ι} (W : Obj), IsShift U i → h W U = h W (S i)
  /-- A power of the twist along `S_{c(a)}` keeps the shifts of `S_{c(a)}` and only them. -/
  isShift_zpow_smul_iff : ∀ (a : α) (N : ℤ) (U : Obj), IsShift (T a ^ N • U) (c a) ↔ IsShift U (c a)
  /-- **The run bound**: `|h(U, T_a^N V) - |N| h(U, S) h(S, V)| ≤ h(U, V)`, `S = S_{c(a)}`, for
  `U`, `V` not shifts of `S`. From the notes: no published proof and no human review. -/
  run_bound : ∀ (a : α) (N : ℤ) (U V : Obj), ¬ IsShift U (c a) → ¬ IsShift V (c a) →
    |(h U (T a ^ N • V) : ℤ) - N.natAbs * (h U (S (c a)) * h (S (c a)) V)| ≤ h U V

namespace RunTwistSystem

variable {G Obj ι α : Type*} [Group G] [MulAction G Obj] (H : RunTwistSystem G Obj ι α)

/-- A run only shifts a shift of its centre: `h(U, T_a^N V) = h(U, V)` if `V` is a shift of
`S_{c(a)}`. -/
theorem h_zpow_of_isShift_right {a : α} (N : ℤ) (U : Obj) {V : Obj} (hV : H.IsShift V (H.c a)) :
    H.h U (H.T a ^ N • V) = H.h U V := by
  rw [H.h_shift_right U ((H.isShift_zpow_smul_iff a N V).2 hV), H.h_shift_right U hV]

/-- `h(U, T_a^N V) = h(U, V)` if `U` is a shift of `S_{c(a)}`. -/
theorem h_zpow_of_isShift_left {a : α} (N : ℤ) {U : Obj} (V : Obj) (hU : H.IsShift U (H.c a)) :
    H.h U (H.T a ^ N • V) = H.h U V := by
  have hU' : H.IsShift ((H.T a ^ N)⁻¹ • U) (H.c a) := by
    rw [← zpow_neg]
    exact (H.isShift_zpow_smul_iff a (-N) U).2 hU
  rw [← H.h_inv_smul, H.h_shift_left _ hU', H.h_shift_left _ hU]

open Classical in
/-- The run bound in the form used below, with no hypothesis: the excluded entries are not
moved by the run. -/
theorem abs_run_sub_le (a : α) (N : ℤ) (U V : Obj) :
    |(H.h U (H.T a ^ N • V) : ℤ) -
      (if H.IsShift U (H.c a) ∨ H.IsShift V (H.c a) then 0 else
        N.natAbs * (H.h U (H.S (H.c a)) * H.h (H.S (H.c a)) V))| ≤ H.h U V := by
  by_cases hU : H.IsShift U (H.c a)
  · simp only [hU, true_or, ite_true, H.h_zpow_of_isShift_left N V hU]
    simp
  by_cases hV : H.IsShift V (H.c a)
  · simp only [hV, or_true, ite_true, H.h_zpow_of_isShift_right N U hV]
    simp
  simp only [hU, hV, or_self, ite_false]
  exact_mod_cast H.run_bound a N U V hU hV

/-! ### Centre norms and masses -/

section Norms

variable [Fintype ι]

/-- `X(g)_{kc} = h(S_k, g S_c)`. -/
def entry (g : G) (k c : ι) : ℕ := H.h (H.S k) (g • H.S c)

/-- The centre norm `H(g) = Σ_{k,c} h(S_k, g S_c)`. -/
def centreNorm (g : G) : ℕ := ∑ k, ∑ c, H.entry g k c

open Classical in
/-- The column mass `μ_b(x) = Σ_k h(S_k, x S_b)` over the `k` with `x⁻¹ S_k` not a shift of
`S_b`. -/
noncomputable def colMass (b : ι) (x : G) : ℕ :=
  ∑ k, if H.IsShift (x⁻¹ • H.S k) b then 0 else H.entry x k b

open Classical in
/-- The row mass `μ^b(y) = Σ_c h(S_b, y S_c)` over the `c` with `y S_c` not a shift of `S_b`. -/
noncomputable def rowMass (b : ι) (y : G) : ℕ :=
  ∑ c, if H.IsShift (y • H.S c) b then 0 else H.entry y b c

omit [Fintype ι] in
lemma entry_mul (x y : G) (k c : ι) :
    H.entry (x * y) k c = H.h (x⁻¹ • H.S k) (y • H.S c) := by
  rw [entry, mul_smul, ← H.h_smul_inv, inv_inv]

/-- **A run of a twist.** `|H(x T_a^N y) - |N| μ_b(x) μ^b(y)| ≤ H(xy)`, `b = c(a)`. -/
theorem abs_centreNorm_run_sub_le (x y : G) (a : α) (N : ℤ) :
    |(H.centreNorm (x * H.T a ^ N * y) : ℤ) -
      N.natAbs * (H.colMass (H.c a) x * H.rowMass (H.c a) y)| ≤ H.centreNorm (x * y) := by
  classical
  -- the product of the masses, entry by entry
  have hprod : (N.natAbs : ℤ) * ((H.colMass (H.c a) x : ℤ) * (H.rowMass (H.c a) y : ℤ)) =
      ∑ k, ∑ c, ((if H.IsShift (x⁻¹ • H.S k) (H.c a) ∨ H.IsShift (y • H.S c) (H.c a) then 0 else
        N.natAbs * (H.h (x⁻¹ • H.S k) (H.S (H.c a)) *
          H.h (H.S (H.c a)) (y • H.S c)) : ℕ) : ℤ) := by
    rw [← Nat.cast_mul, colMass, rowMass, Finset.sum_mul_sum, Nat.cast_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Nat.cast_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    have e1 : H.h (H.S k) (x • H.S (H.c a)) = H.h (x⁻¹ • H.S k) (H.S (H.c a)) := by
      rw [← H.h_smul_inv, inv_inv]
    by_cases hk : H.IsShift (x⁻¹ • H.S k) (H.c a) <;>
      by_cases hc : H.IsShift (y • H.S c) (H.c a) <;> simp [hk, hc, e1, entry]
  rw [hprod, centreNorm, centreNorm]
  push_cast
  rw [← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ => ?_)
  rw [← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun c _ => ?_)
  have e2 : H.entry (x * H.T a ^ N * y) k c = H.h (x⁻¹ • H.S k) (H.T a ^ N • y • H.S c) := by
    rw [mul_assoc, entry_mul, mul_smul]
  rw [e2, entry_mul]
  have := H.abs_run_sub_le a N (x⁻¹ • H.S k) (y • H.S c)
  split_ifs at this ⊢ <;> push_cast at this ⊢ <;> exact this

/-! ### One syllable -/

omit [Fintype ι] in
/-- A power of a letter does not move the column of its centre: `X(x T_a^n)_{k,c(a)} =
X(x)_{k,c(a)}`. -/
theorem entry_run_centre (x : G) (a : α) (n : ℤ) (k : ι) :
    H.entry (x * H.T a ^ n) k (H.c a) = H.entry x k (H.c a) := by
  rw [entry_mul, H.h_zpow_of_isShift_right n _ (H.isShift_centre _), entry, ← H.h_smul_inv,
    inv_inv]

omit [Fintype ι] in
/-- **One syllable.** If `x⁻¹ S_k` is not a shift of `S_a` and `S_b` is not either, then
`|X(x T_a^n)_{kb} - |n| p_{ab} X(x)_{ka}| ≤ X(x)_{kb}`, `p_{ab} = h(S_a, S_b)`. -/
theorem abs_entry_run_sub_le (x : G) (a : α) (n : ℤ) (k b : ι)
    (hk : ¬ H.IsShift (x⁻¹ • H.S k) (H.c a)) (hb : ¬ H.IsShift (H.S b) (H.c a)) :
    |(H.entry (x * H.T a ^ n) k b : ℤ) -
      n.natAbs * (H.h (H.S (H.c a)) (H.S b) * H.entry x k (H.c a))| ≤ H.entry x k b := by
  have h1 := H.run_bound a n (x⁻¹ • H.S k) (H.S b) hk hb
  have e1 : H.entry (x * H.T a ^ n) k b = H.h (x⁻¹ • H.S k) (H.T a ^ n • H.S b) := by
    rw [entry_mul]
  have e2 : H.entry x k (H.c a) = H.h (x⁻¹ • H.S k) (H.S (H.c a)) := by
    rw [entry, ← H.h_smul_inv, inv_inv]
  have e3 : H.entry x k b = H.h (x⁻¹ • H.S k) (H.S b) := by
    rw [entry, ← H.h_smul_inv, inv_inv]
  rw [e1, e2, e3, mul_comm ((H.h (H.S (H.c a)) (H.S b) : ℕ) : ℤ)]
  exact h1

omit [Fintype ι] in
/-- **The exceptional row.** If `x⁻¹ S_k` is a shift of `S_a`, row `k` of `X(x T_a^n)` is that of
`X(x)`: the run only shifts the test object. -/
theorem entry_zpow_of_isShift (x : G) (a : α) (n : ℤ) (k b : ι)
    (hk : H.IsShift (x⁻¹ • H.S k) (H.c a)) :
    H.entry (x * H.T a ^ n) k b = H.entry x k b := by
  rw [entry_mul, H.h_zpow_of_isShift_left n _ hk, entry, ← H.h_smul_inv, inv_inv]

/-! ### Both directions -/

/-- A run in front does not change the row mass: `μ^b(T_a^j y) = μ^b(y)`, `b = c(a)`. -/
theorem rowMass_zpow_mul (a : α) (j : ℤ) (y : G) :
    H.rowMass (H.c a) (H.T a ^ j * y) = H.rowMass (H.c a) y := by
  classical
  unfold rowMass
  refine Finset.sum_congr rfl fun c _ => ?_
  have hiff : H.IsShift ((H.T a ^ j * y) • H.S c) (H.c a) ↔ H.IsShift (y • H.S c) (H.c a) := by
    rw [mul_smul]
    exact H.isShift_zpow_smul_iff a j _
  have he : H.entry (H.T a ^ j * y) (H.c a) c = H.entry y (H.c a) c := by
    rw [entry, entry, mul_smul, ← H.h_inv_smul, ← zpow_neg,
      H.h_shift_left _ ((H.isShift_zpow_smul_iff a (-j) _).2 (H.isShift_centre _))]
  simp only [hiff, he]

/-- **Both directions together.** `H(x T_a^n y) + H(x T_a^{-j} y) ≥ (n + j) μ_b(x) μ^b(y)`: next to
a run of a twist, a loss in one direction is paid back in the other. -/
theorem both_directions (x y : G) (a : α) (n j : ℕ) :
    ((n + j) * (H.colMass (H.c a) x * H.rowMass (H.c a) y) : ℤ) ≤
      H.centreNorm (x * H.T a ^ (n : ℤ) * y) + H.centreNorm (x * H.T a ^ (-(j : ℤ)) * y) := by
  have h := H.abs_centreNorm_run_sub_le x (H.T a ^ (-(j : ℤ)) * y) a ((n + j : ℕ) : ℤ)
  rw [H.rowMass_zpow_mul] at h
  have e1 : x * H.T a ^ (((n + j : ℕ) : ℤ)) * (H.T a ^ (-(j : ℤ)) * y) =
      x * H.T a ^ (n : ℤ) * y := by
    rw [← mul_assoc, mul_assoc x, ← zpow_add]
    push_cast
    ring_nf
  have e2 : x * (H.T a ^ (-(j : ℤ)) * y) = x * H.T a ^ (-(j : ℤ)) * y := by rw [mul_assoc]
  rw [e1, e2, Int.natAbs_natCast, abs_le] at h
  push_cast at h ⊢
  linarith [h.1]

/-! ### The law next to a long run -/

/-- **A long run.** If `μ_b(x) ≥ c₁ H(x)`, `μ^b(y) ≥ c₁ H(y)`, `H(xy) ≤ K H(x) H(y)` and
`N c₁² ≥ 2K`, then `H(x T_a^N y) ≥ (N c₁² / 2) H(x) H(y)`. -/
theorem centreNorm_run_ge (x y : G) (a : α) (N : ℕ) {c₁ K : ℝ} (hc₁ : 0 ≤ c₁)
    (hx : c₁ * H.centreNorm x ≤ H.colMass (H.c a) x)
    (hy : c₁ * H.centreNorm y ≤ H.rowMass (H.c a) y)
    (hK : (H.centreNorm (x * y) : ℝ) ≤ K * H.centreNorm x * H.centreNorm y)
    (hN : 2 * K ≤ N * c₁ ^ 2) :
    N * c₁ ^ 2 / 2 * H.centreNorm x * H.centreNorm y ≤ H.centreNorm (x * H.T a ^ (N : ℤ) * y) := by
  have h := H.abs_centreNorm_run_sub_le x y a N
  rw [Int.natAbs_natCast, abs_le] at h
  have h1 : ((N * (H.colMass (H.c a) x * H.rowMass (H.c a) y) : ℤ) : ℝ) -
      H.centreNorm (x * y) ≤ H.centreNorm (x * H.T a ^ (N : ℤ) * y) := by
    have := h.1
    have : ((N * (H.colMass (H.c a) x * H.rowMass (H.c a) y) : ℤ)) -
        H.centreNorm (x * y) ≤ H.centreNorm (x * H.T a ^ (N : ℤ) * y) := by linarith
    exact_mod_cast this
  push_cast at h1
  have hHx : (0 : ℝ) ≤ H.centreNorm x := by positivity
  have hHy : (0 : ℝ) ≤ H.centreNorm y := by positivity
  have hm : c₁ * H.centreNorm x * (c₁ * H.centreNorm y) ≤
      (H.colMass (H.c a) x : ℝ) * H.rowMass (H.c a) y :=
    mul_le_mul hx hy (by positivity) (by positivity)
  have hNn : (0 : ℝ) ≤ N := by positivity
  have hxy : (0 : ℝ) ≤ H.centreNorm x * H.centreNorm y := by positivity
  nlinarith [mul_le_mul_of_nonneg_left hm hNn, mul_le_mul_of_nonneg_right hN hxy]

/-- **The law at a cut of a long run.** Under the hypotheses of `centreNorm_run_ge`, every cut
`g₁ g₂ = x T_a^N y` with `H(g₁) H(g₂) ≤ B N H(x) H(y)`, `B > 0`, satisfies
`H(g₁ g₂) ≥ c₁² / (2B) · H(g₁) H(g₂)`. -/
theorem law_at_cut (x y g₁ g₂ : G) (a : α) (N : ℕ) {c₁ K B : ℝ} (hc₁ : 0 ≤ c₁) (hB : 0 < B)
    (hx : c₁ * H.centreNorm x ≤ H.colMass (H.c a) x)
    (hy : c₁ * H.centreNorm y ≤ H.rowMass (H.c a) y)
    (hK : (H.centreNorm (x * y) : ℝ) ≤ K * H.centreNorm x * H.centreNorm y)
    (hN : 2 * K ≤ N * c₁ ^ 2) (hcut : g₁ * g₂ = x * H.T a ^ (N : ℤ) * y)
    (hg : (H.centreNorm g₁ : ℝ) * H.centreNorm g₂ ≤ B * N * H.centreNorm x * H.centreNorm y) :
    c₁ ^ 2 / (2 * B) * H.centreNorm g₁ * H.centreNorm g₂ ≤ H.centreNorm (g₁ * g₂) := by
  have h := H.centreNorm_run_ge x y a N hc₁ hx hy hK hN
  rw [hcut]
  have hc2 : 0 ≤ c₁ ^ 2 / (2 * B) := by positivity
  calc c₁ ^ 2 / (2 * B) * H.centreNorm g₁ * H.centreNorm g₂
      = c₁ ^ 2 / (2 * B) * (H.centreNorm g₁ * H.centreNorm g₂) := by ring
    _ ≤ c₁ ^ 2 / (2 * B) * (B * N * H.centreNorm x * H.centreNorm y) :=
        mul_le_mul_of_nonneg_left hg hc2
    _ = N * c₁ ^ 2 / 2 * H.centreNorm x * H.centreNorm y := by field_simp
    _ ≤ _ := h

/-- **The cut before a long run**, `g₁ = x`, `g₂ = T_a^N y`: the law with `c₁² / (2AK)` when
`H(T_a^N) ≤ A N` and `H(gh) ≤ K H(g) H(h)`. -/
theorem law_at_cut_before (x y : G) (a : α) (N : ℕ) {c₁ K A : ℝ} (hc₁ : 0 ≤ c₁)
    (hA : 0 < A) (hK0 : 0 < K)
    (hx : c₁ * H.centreNorm x ≤ H.colMass (H.c a) x)
    (hy : c₁ * H.centreNorm y ≤ H.rowMass (H.c a) y)
    (hK : ∀ g g', (H.centreNorm (g * g') : ℝ) ≤ K * H.centreNorm g * H.centreNorm g')
    (hrun : (H.centreNorm (H.T a ^ (N : ℤ)) : ℝ) ≤ A * N)
    (hN : 2 * K ≤ N * c₁ ^ 2) :
    c₁ ^ 2 / (2 * (A * K)) * H.centreNorm x * H.centreNorm (H.T a ^ (N : ℤ) * y) ≤
      H.centreNorm (x * (H.T a ^ (N : ℤ) * y)) := by
  refine H.law_at_cut x y x (H.T a ^ (N : ℤ) * y) a N hc₁ (by positivity) hx hy (hK x y) hN
    (by rw [mul_assoc]) ?_
  have h1 := hK (H.T a ^ (N : ℤ)) y
  have hHx : (0 : ℝ) ≤ H.centreNorm x := by positivity
  have hHy : (0 : ℝ) ≤ H.centreNorm y := by positivity
  calc (H.centreNorm x : ℝ) * H.centreNorm (H.T a ^ (N : ℤ) * y)
      ≤ H.centreNorm x * (K * (A * N) * H.centreNorm y) := by
        refine mul_le_mul_of_nonneg_left (h1.trans ?_) hHx
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hrun hK0.le) hHy
    _ = A * K * N * H.centreNorm x * H.centreNorm y := by ring

/-- **The cut one letter into a long run**, `g₁ = x T_a`, `g₂ = T_a^{N-1} y`: the law with
`c₁² / (2A²K²)` when `H(T_a^m) ≤ A m` for `m ≥ 1` and `H(gh) ≤ K H(g) H(h)`. -/
theorem law_at_cut_one (x y : G) (a : α) (N : ℕ) (hN1 : 1 ≤ N) {c₁ K A : ℝ} (hc₁ : 0 ≤ c₁)
    (hA : 0 < A) (hK0 : 0 < K)
    (hx : c₁ * H.centreNorm x ≤ H.colMass (H.c a) x)
    (hy : c₁ * H.centreNorm y ≤ H.rowMass (H.c a) y)
    (hK : ∀ g g', (H.centreNorm (g * g') : ℝ) ≤ K * H.centreNorm g * H.centreNorm g')
    (hrun : ∀ m : ℕ, (H.centreNorm (H.T a ^ (m : ℤ)) : ℝ) ≤ A * max (m : ℝ) 1)
    (hN : 2 * K ≤ N * c₁ ^ 2) :
    c₁ ^ 2 / (2 * (A ^ 2 * K ^ 2)) * H.centreNorm (x * H.T a) *
        H.centreNorm (H.T a ^ ((N - 1 : ℕ) : ℤ) * y) ≤
      H.centreNorm (x * H.T a * (H.T a ^ ((N - 1 : ℕ) : ℤ) * y)) := by
  refine H.law_at_cut x y (x * H.T a) (H.T a ^ ((N - 1 : ℕ) : ℤ) * y) a N hc₁ (by positivity)
    hx hy (hK x y) hN ?_ ?_
  · rw [mul_assoc x, ← mul_assoc (H.T a), ← zpow_one_add, mul_assoc]
    congr 3
    push_cast [Nat.cast_sub hN1]
    ring
  have h1 := hK x (H.T a)
  have h2 := hK (H.T a ^ ((N - 1 : ℕ) : ℤ)) y
  have r1 := hrun 1
  have r2 := hrun (N - 1)
  simp only [Nat.cast_one, max_self, mul_one, zpow_one] at r1
  have hmax : (max ((N - 1 : ℕ) : ℝ) 1) ≤ N := by
    rcases max_cases ((N - 1 : ℕ) : ℝ) 1 with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h]
    · exact_mod_cast Nat.sub_le N 1
    · exact_mod_cast hN1
  have hHx : (0 : ℝ) ≤ H.centreNorm x := by positivity
  have hHy : (0 : ℝ) ≤ H.centreNorm y := by positivity
  have r2' : (H.centreNorm (H.T a ^ ((N - 1 : ℕ) : ℤ)) : ℝ) ≤ A * N :=
    r2.trans (mul_le_mul_of_nonneg_left hmax hA.le)
  have e1 : (H.centreNorm (x * H.T a) : ℝ) ≤ K * A * H.centreNorm x := by
    calc _ ≤ K * H.centreNorm x * H.centreNorm (H.T a) := h1
      _ ≤ K * H.centreNorm x * A := mul_le_mul_of_nonneg_left r1 (by positivity)
      _ = K * A * H.centreNorm x := by ring
  have e2 : (H.centreNorm (H.T a ^ ((N - 1 : ℕ) : ℤ) * y) : ℝ) ≤ K * (A * N) * H.centreNorm y := by
    calc _ ≤ K * H.centreNorm (H.T a ^ ((N - 1 : ℕ) : ℤ)) * H.centreNorm y := h2
      _ ≤ K * (A * N) * H.centreNorm y :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left r2' hK0.le) hHy
  calc (H.centreNorm (x * H.T a) : ℝ) * H.centreNorm (H.T a ^ ((N - 1 : ℕ) : ℤ) * y)
      ≤ (K * A * H.centreNorm x) * (K * (A * N) * H.centreNorm y) :=
        mul_le_mul e1 e2 (by positivity) (by positivity)
    _ = A ^ 2 * K ^ 2 * N * H.centreNorm x * H.centreNorm y := by ring

end Norms

end RunTwistSystem
