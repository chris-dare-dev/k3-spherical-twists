/-
Copyright (c) 2026 Chris Dare. All rights reserved.
Released under the MIT license.
-/
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Certificates that remember two centres

On a K3 surface of Picard rank one and degree `d`, take line bundles `L^s`, `s ∈ S`, for a finite
set `S ⊆ ℤ`, with the counts `p(a, b) = h(L^a, L^b) = 2 + d (a - b)²` for `a ≠ b`, and the weights
`P(a, b) = p(a, b)` for `a ≠ b`, `P(a, a) = 2`. A word in the twists `T_{L^s}` acts by syllables
`T_{c_i}^{e_i}`, `e_i ≠ 0`, `c_{i+1} ≠ c_i`, on a start `X₀ = L^{c₀}` with `c₀ ≠ c₁`:
`X_i = T_{c_i}^{e_i} X_{i-1}`, with the block `C_i` of the twist triangle of length `a_i` (and
`a₀ = 1`). Put

  `η_i(z) = h(L^z, X_i) / a_i`, `R_i(z) = Σ_{j < i} P(z, c_j) a_j`,
  `ρ_i(z) = R_i(z) / (P(z, c_i) a_i)`.

The state after syllable `i` is `σ_i = (c_{i-1}, c_i)`.

A **certificate** (`TwoCentreCertificate`) is a family of rationals `U_σ(z)`, `L_σ(z)`, `ρ_σ(z)` for
the states `σ = (a', a)`, `a' ≠ a` in `S`, and `z ∈ S`, with `U_σ(a) = 1` and the decidable
conditions (C1) (the first syllable), (C2) (the transition), (C3) (the join factor `κ < 1`) and
(C4) (growth `L_σ(b) > 2`). The word with its counts and blocks is a `BlockWord`, whose fields are
the three statements about one syllable: if `X_{i-1}` is not a shift of `L^{c_i}`, then
`a_i = |e_i| h(L^{c_i}, X_{i-1})`, `h(L^{c_i}, X_i) = h(L^{c_i}, X_{i-1})` and
`|h(L^z, X_i) - p(z, c_i) a_i| ≤ h(L^z, X_{i-1})` for `z ≠ c_i`.

## Main results

* `BlockWord.propagation`: **the propagation lemma.** Given a certificate, for every `i ≥ 1`:
  `η_i(z) ∈ [L_{σ_i}(z), U_{σ_i}(z)]` for `z ≠ c_i`, `η_i(c_i) ≤ 1`, `ρ_i(z) ≤ ρ_{σ_i}(z)`, and
  `a_i ≥ 1`;
* `BlockWord.block_succ_ge`: `a_{i+1} ≥ L_{σ_i}(c_{i+1}) a_i`, so the blocks grow at least by the
  factor `min L_σ(b) > 2` at each syllable.

The sign of the exponents does not enter, and every bound is worst at `|e_i| = 1`: one certificate
covers all exponents.

## Status of the fields

The fields of `BlockWord` are the lemma on one syllable of the notes on line-bundle words above
degree two, read by an AI reviewer; the first of them extends a count in the notes on Ext bounds
from twist powers, which has no published proof and no human review. The real-object instance needs
a 2-Calabi–Yau triangulated category with its twist functors. Not formalized here: the join of two
words at a cut between different centres, which needs the block filtrations of the two objects,
the growth theorem `λⁿ / c₊ ≤ L_n ≤ λⁿ / c₋` that follows from it by Fekete's lemma
(`Real.fekete_sandwich`), and the exact certificates of the notes, which are data of several
thousand rational inequalities. `K3TwistsTest/TwoCentreCertificateModel.lean` is the consistency
model of `BlockWord` and checks a certificate for two centres.
-/

open Finset

namespace TwoCentreCertificate

/-- `p(a, b) = 2 + d (a - b)²`, the count `h(L^a, L^b)` for `a ≠ b` in degree `d`. -/
def p (d : ℕ) (a b : ℤ) : ℚ := 2 + d * (a - b) ^ 2

/-- The weights `P(a, b) = p(a, b)` for `a ≠ b` and `P(a, a) = 2`. -/
def P (d : ℕ) (a b : ℤ) : ℚ := if a = b then 2 else p d a b

lemma two_le_p (d : ℕ) (a b : ℤ) : 2 ≤ p d a b := by
  unfold p; have : (0 : ℚ) ≤ d * (a - b) ^ 2 := by positivity
  linarith

lemma two_le_P (d : ℕ) (a b : ℤ) : 2 ≤ P d a b := by
  unfold P; split_ifs
  · exact le_rfl
  · exact two_le_p d a b

lemma two_lt_p {d : ℕ} (hd : 1 ≤ d) {a b : ℤ} (h : a ≠ b) : 2 < p d a b := by
  unfold p
  have h1 : (1 : ℚ) ≤ d := by exact_mod_cast hd
  have h2 : (1 : ℚ) ≤ (a - b) ^ 2 := by
    have : (1 : ℤ) ≤ (a - b) ^ 2 := by
      have : a - b ≠ 0 := sub_ne_zero.2 h
      nlinarith [sq_pos_of_ne_zero this, Int.one_le_abs this, sq_abs (a - b)]
    exact_mod_cast this
  nlinarith

lemma P_of_ne {d : ℕ} {a b : ℤ} (h : a ≠ b) : P d a b = p d a b := by simp [P, h]

lemma p_symm (d : ℕ) (a b : ℤ) : p d a b = p d b a := by unfold p; ring

lemma P_pos (d : ℕ) (z b : ℤ) : (0 : ℝ) < P d z b := by
  have := two_le_P d z b
  have : (0 : ℚ) < P d z b := by linarith
  exact_mod_cast this

lemma P_symm (d : ℕ) (a b : ℤ) : P d a b = P d b a := by
  unfold P; simp only [eq_comm (a := a)]; split_ifs <;> simp [p_symm]

end TwoCentreCertificate

open TwoCentreCertificate

/-- **A certificate for `(S, d)`.** Rationals `U_σ(z)`, `L_σ(z)`, `ρ_σ(z)` for the states
`σ = (a', a)`, `a' ≠ a` in `S`, and `z ∈ S`, with `U_{(a', a)}(a) = 1` and the conditions (C1)–(C4).
Every condition is a finite conjunction of rational inequalities, hence decidable. -/
structure TwoCentreCertificate (S : Finset ℤ) (d : ℕ) where
  /-- Upper bounds for `η`. -/
  U : ℤ × ℤ → ℤ → ℚ
  /-- Lower bounds for `η`. -/
  L : ℤ × ℤ → ℤ → ℚ
  /-- Upper bounds for `ρ`. -/
  ρ : ℤ × ℤ → ℤ → ℚ
  /-- `U_{(a', a)}(a) = 1`. -/
  U_last : ∀ a' ∈ S, ∀ a ∈ S, a' ≠ a → U (a', a) a = 1
  /-- (C1) **The first syllable.** -/
  C1 : ∀ c₀ ∈ S, ∀ c₁ ∈ S, c₀ ≠ c₁ →
    (∀ z ∈ S, z ≠ c₁ →
      p d z c₁ + P d z c₀ / p d c₁ c₀ ≤ U (c₀, c₁) z ∧
        L (c₀, c₁) z ≤ p d z c₁ - P d z c₀ / p d c₁ c₀) ∧
    ∀ z ∈ S, P d z c₀ / (P d z c₁ * p d c₁ c₀) ≤ ρ (c₀, c₁) z
  /-- (C2) **The transition** from the state `(a', a)` to `(a, b)`, with `g = L_{(a', a)}(b)`. -/
  C2 : ∀ a' ∈ S, ∀ a ∈ S, ∀ b ∈ S, a' ≠ a → b ≠ a →
    (∀ z ∈ S, z ≠ b →
      p d z b + U (a', a) z / L (a', a) b ≤ U (a, b) z ∧
        L (a, b) z ≤ p d z b - U (a', a) z / L (a', a) b) ∧
    ∀ z ∈ S, P d z a * (1 + ρ (a', a) z) / (P d z b * L (a', a) b) ≤ ρ (a, b) z
  /-- (C3) **The join factor.** For final states `σ_F = (·, C)` and `σ_E = (·, A)` with `A ≠ C`,
  `κ = ρ_{σ_F}(A) + ρ_{σ_E}(C) + min(ρ̂_{σ_F} ρ_{σ_E}(C), ρ̂_{σ_E} ρ_{σ_F}(A)) < 1`, where
  `ρ̂_σ = max(0, max_z ρ_σ(z))`. -/
  C3 : ∀ f ∈ S, ∀ C ∈ S, ∀ e ∈ S, ∀ A ∈ S, f ≠ C → e ≠ A → A ≠ C →
    ρ (f, C) A + ρ (e, A) C +
      min (S.fold max 0 (ρ (f, C)) * ρ (e, A) C) (S.fold max 0 (ρ (e, A)) * ρ (f, C) A) < 1
  /-- (C4) **Growth.** `L_{(a', a)}(b) > 2` for every state and every `b ≠ a`. -/
  C4 : ∀ a' ∈ S, ∀ a ∈ S, ∀ b ∈ S, a' ≠ a → b ≠ a → 2 < L (a', a) b

/-- **A word by syllables with its counts and blocks.** The centres `c₀, …, c_r` in `S` (`c₀` the
start, `c_{i+1} ≠ c_i`), the exponents `e₁, …, e_r ≠ 0`, the counts `h_i(z) = h(L^z, X_i)` and the
block lengths `a_i`, with the three statements about one syllable as fields. They apply when
`X_{i-1}` is not a shift of `L^{c_i}`, which holds when `h(L^{c_i}, X_{i-1}) > 2`. From the notes
on line-bundle words above degree two: no published proof and no human review. -/
structure BlockWord (S : Finset ℤ) (d : ℕ) where
  /-- The number of syllables. -/
  len : ℕ
  /-- The centres; `c 0` is the start. -/
  c : ℕ → ℤ
  /-- The exponents; `e (i + 1)` is that of syllable `i + 1`. -/
  e : ℕ → ℤ
  /-- `h i z = h(L^z, X_i)`. -/
  h : ℕ → ℤ → ℝ
  /-- The block lengths. -/
  a : ℕ → ℝ
  c_mem : ∀ i ≤ len, c i ∈ S
  c_succ_ne : ∀ i < len, c (i + 1) ≠ c i
  e_ne : ∀ i < len, e (i + 1) ≠ 0
  h_nonneg : ∀ i z, 0 ≤ h i z
  a_nonneg : ∀ i, 0 ≤ a i
  a_zero : a 0 = 1
  /-- `X₀ = L^{c₀}`. -/
  h_zero : ∀ z, h 0 z = P d z (c 0)
  /-- (1) `a_i = |e_i| h(L^{c_i}, X_{i-1})`. From the notes; it extends a count with no published
  proof and no human review. -/
  block : ∀ i < len, 2 < h i (c (i + 1)) → a (i + 1) = |(e (i + 1) : ℝ)| * h i (c (i + 1))
  /-- (2) `h(L^{c_i}, X_i) = h(L^{c_i}, X_{i-1})`. -/
  h_centre : ∀ i < len, 2 < h i (c (i + 1)) → h (i + 1) (c (i + 1)) = h i (c (i + 1))
  /-- (3) `|h(L^z, X_i) - p(z, c_i) a_i| ≤ h(L^z, X_{i-1})` for `z ≠ c_i`. From the notes: no
  published proof and no human review. -/
  h_interval : ∀ i < len, 2 < h i (c (i + 1)) → ∀ z, z ≠ c (i + 1) →
    |h (i + 1) z - p d z (c (i + 1)) * a (i + 1)| ≤ h i z

namespace BlockWord

variable {S : Finset ℤ} {d : ℕ} (W : BlockWord S d)

/-- `η_i(z) = h(L^z, X_i) / a_i`. -/
noncomputable def eta (i : ℕ) (z : ℤ) : ℝ := W.h i z / W.a i

/-- `R_i(z) = Σ_{j < i} P(z, c_j) a_j`. -/
noncomputable def R (i : ℕ) (z : ℤ) : ℝ := ∑ j ∈ range i, (P d z (W.c j) : ℝ) * W.a j

/-- `ρ_i(z) = R_i(z) / (P(z, c_i) a_i)`. -/
noncomputable def rho (i : ℕ) (z : ℤ) : ℝ := W.R i z / ((P d z (W.c i) : ℝ) * W.a i)

/-- The state after syllable `i`. -/
def state (i : ℕ) : ℤ × ℤ := (W.c (i - 1), W.c i)

/-- The invariant of the propagation lemma at syllable `i`. -/
def Inv (K : TwoCentreCertificate S d) (i : ℕ) : Prop :=
  1 ≤ W.a i ∧
    (∀ z ∈ S, z ≠ W.c i →
      (K.L (W.state i) z : ℝ) ≤ W.eta i z ∧ W.eta i z ≤ K.U (W.state i) z) ∧
    W.eta i (W.c i) ≤ 1 ∧
    ∀ z ∈ S, W.rho i z ≤ K.ρ (W.state i) z


lemma R_succ (i : ℕ) (z : ℤ) : W.R (i + 1) z = W.R i z + P d z (W.c i) * W.a i := by
  simp [R, Finset.sum_range_succ]

/-- **One step of the propagation.** -/
lemma inv_succ (K : TwoCentreCertificate S d) {i : ℕ} (hi1 : 1 ≤ i) (hi : i < W.len)
    (hinv : W.Inv K i) : W.Inv K (i + 1) ∧ (K.L (W.state i) (W.c (i + 1)) : ℝ) * W.a i ≤
      W.a (i + 1) := by
  obtain ⟨ha, hη, hηc, hρ⟩ := hinv
  set a' := W.c (i - 1)
  set a := W.c i
  set b := W.c (i + 1)
  have hst : W.state i = (a', a) := rfl
  have hst' : W.state (i + 1) = (a, b) := by simp [state, a, b]
  have hS : ∀ j ≤ W.len, W.c j ∈ S := W.c_mem
  have ha'S : a' ∈ S := hS _ (by omega)
  have haS : a ∈ S := hS _ hi.le
  have hbS : b ∈ S := hS _ hi
  have ha'a : a' ≠ a := by
    have := W.c_succ_ne (i - 1) (by omega)
    rw [Nat.sub_add_cancel hi1] at this
    exact Ne.symm this
  have hba : b ≠ a := W.c_succ_ne i hi
  have hapos : 0 < W.a i := by linarith
  -- the growth bound `g = L_σ(b) > 2`
  set g : ℝ := (K.L (a', a) b : ℝ)
  have hg : 2 < g := by
    have := K.C4 a' ha'S a haS b hbS ha'a hba
    simp only [g]; exact_mod_cast this
  have hηb : g ≤ W.eta i b := (hη b hbS hba).1
  have hhb : g * W.a i ≤ W.h i b := by
    have : W.eta i b * W.a i = W.h i b := by simp [eta, hapos.ne']
    nlinarith
  have hh2 : 2 < W.h i b := by nlinarith
  have hblock := W.block i hi hh2
  have hcentre := W.h_centre i hi hh2
  have he : (1 : ℝ) ≤ |(W.e (i + 1) : ℝ)| := by
    have := W.e_ne i hi
    have : (1 : ℤ) ≤ |W.e (i + 1)| := Int.one_le_abs this
    exact_mod_cast this
  have hhbpos : 0 < W.h i b := by linarith
  have hanext : W.h i b ≤ W.a (i + 1) := by rw [hblock]; nlinarith
  have hgrow : g * W.a i ≤ W.a (i + 1) := hhb.trans hanext
  have hanext_pos : 0 < W.a (i + 1) := by nlinarith
  refine ⟨⟨by nlinarith, ?_, ?_, ?_⟩, by simpa [hst] using hgrow⟩
  · -- the interval
    intro z hz hzb
    rw [hst']
    obtain ⟨hC2a, -⟩ := K.C2 a' ha'S a haS b hbS ha'a hba
    obtain ⟨hU, hL⟩ := hC2a z hz hzb
    have hU' : (p d z b : ℝ) + K.U (a', a) z / g ≤ K.U (a, b) z := by
      simp only [g]; exact_mod_cast hU
    have hL' : (K.L (a, b) z : ℝ) ≤ p d z b - K.U (a', a) z / g := by
      simp only [g]; exact_mod_cast hL
    -- `η_i(z) ≤ U_σ(z)`, also at `z = a`
    have hηz : W.eta i z ≤ K.U (a', a) z := by
      by_cases hza : z = a
      · rw [hza, K.U_last a' ha'S a haS ha'a]; push_cast; exact hηc
      · exact (hη z hz hza).2
    have hηz0 : 0 ≤ W.eta i z := div_nonneg (W.h_nonneg _ _) hapos.le
    have hint := W.h_interval i hi hh2 z hzb
    -- the error term is at most `η_i(z) / g`
    have herr : W.h i z / W.a (i + 1) ≤ K.U (a', a) z / g := by
      have e1 : W.h i z = W.eta i z * W.a i := by simp [eta, hapos.ne']
      rw [e1, div_le_div_iff₀ hanext_pos (by linarith)]
      have hU0 : (0 : ℝ) ≤ K.U (a', a) z := hηz0.trans hηz
      calc W.eta i z * W.a i * g ≤ K.U (a', a) z * (g * W.a i) := by
            have h := mul_le_mul_of_nonneg_right hηz (mul_nonneg (by linarith : (0 : ℝ) ≤ g)
              hapos.le)
            linarith [h]
        _ ≤ K.U (a', a) z * W.a (i + 1) := mul_le_mul_of_nonneg_left hgrow hU0
    have hdiff : |W.eta (i + 1) z - p d z b| ≤ W.h i z / W.a (i + 1) := by
      have e2 : W.eta (i + 1) z - p d z b =
          (W.h (i + 1) z - p d z b * W.a (i + 1)) / W.a (i + 1) := by
        simp only [eta]; field_simp
      rw [e2, abs_div, abs_of_pos hanext_pos]
      exact div_le_div_of_nonneg_right hint hanext_pos.le
    rw [abs_le] at hdiff
    constructor <;> linarith
  · -- the centre just used
    show W.eta (i + 1) b ≤ 1
    simp only [eta]
    rw [div_le_one hanext_pos, hcentre]
    exact hanext
  · -- `ρ`
    intro z hz
    rw [hst']
    obtain ⟨-, hC2b⟩ := K.C2 a' ha'S a haS b hbS ha'a hba
    have hρ' : (P d z a : ℝ) * (1 + K.ρ (a', a) z) / (P d z b * g) ≤ K.ρ (a, b) z := by
      have := hC2b z hz
      simp only [g]; exact_mod_cast this
    have hPa := P_pos d z a
    have hPb := P_pos d z b
    have hρz := hρ z hz
    rw [hst] at hρz
    have hR : W.R i z = W.rho i z * (P d z a * W.a i) := by
      rw [rho, div_mul_cancel₀]
      exact (mul_pos hPa hapos).ne'
    have hR0 : 0 ≤ W.rho i z := by
      simp only [rho, R]
      refine div_nonneg (Finset.sum_nonneg fun j _ => ?_) (by positivity)
      have := P_pos d z (W.c j)
      have := W.a_nonneg j
      positivity
    show W.R (i + 1) z / ((P d z b : ℝ) * W.a (i + 1)) ≤ K.ρ (a, b) z
    rw [W.R_succ, hR, div_le_iff₀ (by positivity)]
    calc W.rho i z * (P d z a * W.a i) + P d z a * W.a i
        = P d z a * (1 + W.rho i z) * W.a i := by ring
      _ ≤ P d z a * (1 + K.ρ (a', a) z) * W.a i := by gcongr
      _ = (P d z a * (1 + K.ρ (a', a) z) / (P d z b * g)) * (P d z b * (g * W.a i)) := by
          field_simp
      _ ≤ K.ρ (a, b) z * (P d z b * W.a (i + 1)) := by
          gcongr
          have : (0 : ℝ) ≤ P d z a * (1 + K.ρ (a', a) z) / (P d z b * g) := by
            have : (0 : ℝ) ≤ 1 + K.ρ (a', a) z := by linarith
            positivity
          linarith

/-- **The first syllable.** -/
lemma inv_one (K : TwoCentreCertificate S d) (hd : 1 ≤ d) (h1 : 1 ≤ W.len) : W.Inv K 1 := by
  set c₀ := W.c 0
  set c₁ := W.c 1
  have hst : W.state 1 = (c₀, c₁) := rfl
  have h0S : c₀ ∈ S := W.c_mem 0 (by omega)
  have h1S : c₁ ∈ S := W.c_mem 1 h1
  have h10 : c₁ ≠ c₀ := W.c_succ_ne 0 h1
  have hp : (2 : ℝ) < p d c₁ c₀ := by exact_mod_cast two_lt_p hd h10
  have hh : W.h 0 c₁ = p d c₁ c₀ := by rw [W.h_zero, P_of_ne h10]
  have hh2 : 2 < W.h 0 (W.c (0 + 1)) := by rw [zero_add]; rw [hh]; exact hp
  have hblock := W.block 0 h1 hh2
  have hcentre := W.h_centre 0 h1 hh2
  simp only [zero_add] at hblock hcentre
  have he : (1 : ℝ) ≤ |(W.e 1 : ℝ)| := by
    have : (1 : ℤ) ≤ |W.e 1| := Int.one_le_abs (W.e_ne 0 h1)
    exact_mod_cast this
  have ha1 : (p d c₁ c₀ : ℝ) ≤ W.a 1 := by rw [hblock, hh]; nlinarith
  have ha1pos : 0 < W.a 1 := by linarith
  obtain ⟨hC1a, hC1b⟩ := K.C1 c₀ h0S c₁ h1S (Ne.symm h10)
  refine ⟨by linarith, ?_, ?_, ?_⟩
  · intro z hz hz1
    rw [hst]
    obtain ⟨hU, hL⟩ := hC1a z hz hz1
    have hU' : (p d z c₁ : ℝ) + P d z c₀ / p d c₁ c₀ ≤ K.U (c₀, c₁) z := by exact_mod_cast hU
    have hL' : (K.L (c₀, c₁) z : ℝ) ≤ p d z c₁ - P d z c₀ / p d c₁ c₀ := by exact_mod_cast hL
    have hint := W.h_interval 0 h1 hh2 z hz1
    simp only [zero_add, W.h_zero] at hint
    have hPz : (0 : ℝ) ≤ P d z c₀ := (P_pos d z c₀).le
    have herr : (P d z c₀ : ℝ) / W.a 1 ≤ P d z c₀ / p d c₁ c₀ :=
      div_le_div_of_nonneg_left hPz (by linarith) ha1
    have hdiff : |W.eta 1 z - p d z c₁| ≤ (P d z c₀ : ℝ) / W.a 1 := by
      have e2 : W.eta 1 z - p d z c₁ = (W.h 1 z - p d z c₁ * W.a 1) / W.a 1 := by
        simp only [eta]; field_simp
      rw [e2, abs_div, abs_of_pos ha1pos]
      exact div_le_div_of_nonneg_right hint ha1pos.le
    rw [abs_le] at hdiff
    constructor <;> linarith
  · show W.eta 1 c₁ ≤ 1
    simp only [eta]
    rw [div_le_one ha1pos, hcentre, hblock]
    have := W.h_nonneg 0 c₁
    nlinarith
  · intro z hz
    rw [hst]
    have hρ' : (P d z c₀ : ℝ) / (P d z c₁ * p d c₁ c₀) ≤ K.ρ (c₀, c₁) z := by
      exact_mod_cast hC1b z hz
    have hPa := P_pos d z c₀
    have hPb := P_pos d z c₁
    show W.R 1 z / ((P d z c₁ : ℝ) * W.a 1) ≤ K.ρ (c₀, c₁) z
    have hR : W.R 1 z = P d z c₀ := by simp [R, W.a_zero, c₀]
    rw [hR]
    refine le_trans ?_ hρ'
    exact div_le_div_of_nonneg_left hPa.le (by positivity) (mul_le_mul_of_nonneg_left ha1 hPb.le)

/-- **The propagation lemma.** Given a certificate, at every syllable `i ≥ 1` of a block word in
degree `d ≥ 1`: `a_i ≥ 1`, `η_i(z) ∈ [L_{σ_i}(z), U_{σ_i}(z)]` for `z ≠ c_i`, `η_i(c_i) ≤ 1` and
`ρ_i(z) ≤ ρ_{σ_i}(z)`. -/
theorem propagation (K : TwoCentreCertificate S d) (hd : 1 ≤ d) :
    ∀ i, 1 ≤ i → i ≤ W.len → W.Inv K i := by
  intro i hi1 hi
  induction i with
  | zero => omega
  | succ i ih =>
    rcases Nat.eq_zero_or_pos i with rfl | hpos
    · exact W.inv_one K hd hi
    · exact (W.inv_succ K hpos (by omega) (ih hpos (by omega))).1

/-- **The blocks grow.** `a_{i+1} ≥ L_{σ_i}(c_{i+1}) a_i`, and `L_{σ_i}(c_{i+1}) > 2`. -/
theorem block_succ_ge (K : TwoCentreCertificate S d) (hd : 1 ≤ d) {i : ℕ} (hi1 : 1 ≤ i)
    (hi : i < W.len) : (K.L (W.state i) (W.c (i + 1)) : ℝ) * W.a i ≤ W.a (i + 1) :=
  (W.inv_succ K hi1 hi (W.propagation K hd i hi1 hi.le)).2

end BlockWord
