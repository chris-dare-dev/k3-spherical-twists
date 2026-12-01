/-
Copyright (c) 2026 Chris Dare. All rights reserved.
Released under the MIT license.
-/
import K3Twists.GroupTheory.GroupAction.TwistSystem.TwoCentreCertificate

/-!
# A consistency model of block words, and a certificate for two centres

`exactWord` is a `BlockWord` for any centres and exponents: the counts are defined syllable by
syllable so that every interval of the one-syllable lemma is met with no error,
`h(L^z, X_i) = p(z, c_i) a_i` for `z ≠ c_i`. So the fields of `BlockWord` are consistent.

`twoCertificate` is a certificate for the two centres `S = {0, 1}` in degree `10`
(`p(0, 1) = 12`), with `U = 25/2`, `L = 23/2` and `ρ ∈ {3/100, 3/5}`; its conditions (C1)–(C4) are
checked by `decide`. The propagation lemma then applies to every block word in these two twists,
for instance to the exact word of the alternating word `T₁ T₀ T₁ ⋯`.

Built by `lake test`.
-/

open TwoCentreCertificate

namespace K3TwistsTest.TwoCentreCertificateModel

/-- The counts and blocks of the exact word, syllable by syllable. -/
noncomputable def exactData (d : ℕ) (c : ℕ → ℤ) (e : ℕ → ℤ) : ℕ → (ℤ → ℝ) × ℝ
  | 0 => (fun z => (P d z (c 0) : ℝ), 1)
  | i + 1 =>
    let a' := |(e (i + 1) : ℝ)| * (exactData d c e i).1 (c (i + 1))
    (fun z => if z = c (i + 1) then (exactData d c e i).1 z else (p d z (c (i + 1)) : ℝ) * a', a')

lemma exactData_nonneg (d : ℕ) (c e : ℕ → ℤ) (i : ℕ) :
    (∀ z, 0 ≤ (exactData d c e i).1 z) ∧ 0 ≤ (exactData d c e i).2 := by
  induction i with
  | zero =>
    refine ⟨fun z => (P_pos d z (c 0)).le, zero_le_one⟩
  | succ i ih =>
    have ha : 0 ≤ |(e (i + 1) : ℝ)| * (exactData d c e i).1 (c (i + 1)) :=
      mul_nonneg (abs_nonneg _) (ih.1 _)
    refine ⟨fun z => ?_, ha⟩
    simp only [exactData]
    split_ifs
    · exact ih.1 z
    · have : (0 : ℝ) ≤ p d z (c (i + 1)) := by
        have := two_le_p d z (c (i + 1)); exact_mod_cast (by linarith : (0 : ℚ) ≤ _)
      positivity

/-- **The exact word**: a block word for any centres in `S` with `c_{i+1} ≠ c_i` and nonzero
exponents. -/
noncomputable def exactWord (S : Finset ℤ) (d : ℕ) (len : ℕ) (c e : ℕ → ℤ)
    (hc : ∀ i ≤ len, c i ∈ S) (hne : ∀ i < len, c (i + 1) ≠ c i) (he : ∀ i < len, e (i + 1) ≠ 0) :
    BlockWord S d where
  len := len
  c := c
  e := e
  h i := (exactData d c e i).1
  a i := (exactData d c e i).2
  c_mem := hc
  c_succ_ne := hne
  e_ne := he
  h_nonneg i z := (exactData_nonneg d c e i).1 z
  a_nonneg i := (exactData_nonneg d c e i).2
  a_zero := rfl
  h_zero _ := rfl
  block _ _ _ := rfl
  h_centre i _ _ := by simp [exactData]
  h_interval i _ _ z hz := by
    simp only [exactData, hz, ↓reduceIte, sub_self, abs_zero]
    exact (exactData_nonneg d c e i).1 z

/-- The two centres. -/
def S₂ : Finset ℤ := {0, 1}

/-- **A certificate for two centres in degree `10`.** -/
def twoCertificate : TwoCentreCertificate S₂ 10 where
  U σ z := if z = σ.2 then 1 else 25 / 2
  L σ z := if z = σ.2 then 0 else 23 / 2
  ρ σ z := if z = σ.2 then 3 / 5 else 3 / 100
  U_last := by decide +kernel
  C1 := by decide +kernel
  C2 := by decide +kernel
  C3 := by decide +kernel
  C4 := by decide +kernel

/-- The alternating word `⋯ T₀ T₁` on the start `L⁰`, with exact counts. -/
noncomputable def alternating (n : ℕ) : BlockWord S₂ 10 :=
  exactWord S₂ 10 n (fun i => (i % 2 : ℕ)) (fun _ => 1)
    (fun i _ => by rcases Nat.mod_two_eq_zero_or_one i with h | h <;> simp [S₂, h])
    (fun i _ => by
      rcases Nat.mod_two_eq_zero_or_one i with h | h <;>
        simp [Nat.add_mod, h])
    (fun _ _ => one_ne_zero)

/-- The propagation lemma along the alternating word. -/
example (n i : ℕ) (hi1 : 1 ≤ i) (hi : i ≤ n) : (alternating n).Inv twoCertificate i :=
  (alternating n).propagation twoCertificate (by norm_num) i hi1 hi

end K3TwistsTest.TwoCentreCertificateModel
