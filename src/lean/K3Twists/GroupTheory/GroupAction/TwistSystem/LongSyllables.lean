/-
Copyright (c) 2026 Chris Dare. All rights reserved.
Released under the MIT license.
-/
import K3Twists.GroupTheory.GroupAction.TwistSystem.RunBound
import K3Twists.GroupTheory.GroupAction.TwistSystem.Syllables
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.GCongr

/-!
# The law at shallow cuts for words whose syllables are long

Three spherical objects `S₀, S₁, S₂` of a 2-Calabi–Yau category with the counts
`p_{ab} = h(S_a, S_b)` of the line bundles `𝒪, L, L²` of a double plane (`p_{aa} = 2`,
`p₀₁ = p₁₂ = 3`, `p₀₂ = 6`), the group of their twists `T₀, T₁, T₂` acting, and the run bound of
`RunTwistSystem`. Write `X(g)_{kc} = h(S_k, g S_c)` and `H(g) = Σ_{k,c} X(g)_{kc}`. A word is
written by syllables (`Syllables`); it *ends at* the letter of its last syllable.

`DoublePlaneRunSystem` adds to `RunTwistSystem` on three centres the counts `p_{ab}`, symmetry of
the count, and one consequence of freeness: for a reduced word `x` that does not end at `b`,
`x⁻¹ S_k` is a shift of `S_b` only if `x` is empty and `k = b`.

A word `x` satisfies the **cone condition** `C_θ` (`DoublePlaneRunSystem.Cone`) if
`X(x)_{kc} ≤ θ_{bc} p_{bc} X(x)_{kb}` for every `k`, every centre `b` at which `x` does not end and
every `c ≠ b`. With `θ⁽³⁾` (`thetaThree`: `θ₀₁ = θ₂₁ = θ₀₂ = θ₂₀ = 1/2`, `θ₁₀ = θ₁₂ = 1`) and
`θ⁽²⁾` (`thetaTwo`: `θ₀₁ = θ₂₁ = 1/2`, `θ₀₂ = θ₂₀ = 1`, `θ₁₀ = θ₁₂ = 4/3`):

* `DoublePlaneRunSystem.cone_thetaThree`, `cone_thetaTwo`: **the cone conditions.** A word whose
  syllables have at least three letters satisfies `C_{θ⁽³⁾}`; at least two, `C_{θ⁽²⁾}`;
* `DoublePlaneRunSystem.centreNorm_le_seven_mul_colMass`, `centreNorm_le_nine_mul_colMass`:
  **the column share.** For such a word `x ≠ 1` and a centre `b` at which it does not end,
  `μ_b(x) ≥ H(x)/7`, respectively `H(x)/9`;
* `DoublePlaneRunSystem.entry_mul_le`: **a weak reverse triangle inequality.** With
  `Θ = (7/6, 5/3, 7/6)` (`capTheta`), for words `x`, `y` with syllables of at least three letters
  (or empty) and a centre `b` at which `x` does not end and `y` does not start,
  `X(xy)_{kc} ≤ Θ_b X(x)_{kb} X(y)_{bc}`, where `xy` is the product in the group and need not be
  reduced;
* `DoublePlaneRunSystem.law_between_syllables`, `law_one_letter_inside`: **the law for long
  syllables.** In a word `x T_b^m y` whose syllables all have at least three letters,
  `H(g₁ g₂) ≥ H(g₁) H(g₂) / 331` at the cut between two syllables (`g₁ = x ≠ 1`,
  `g₂ = T_b^m y`) and at the cuts one letter inside a syllable (`g₁ = x T_b^{n₁}`,
  `g₂ = T_b^{n₂} y`, `n₁ n₂ > 0`, `min(|n₁|, |n₂|) = 1`). These are the shallow cuts of such a
  word.

The one-syllable estimate behind all of this is `DoublePlaneRunSystem.entry_run_le` and
`entry_run_ge`: `X(x T_a^N y)_{kc}` lies within `X(xy)_{kc}` of `|N| X(x)_{ka} X(y)_{ac}`, the lower
bound when neither `x⁻¹ S_k` nor `y S_c` is a shift of `S_a`.

## Status of the fields

The run bound is a field of `RunTwistSystem`: it rests on the computation of `Ext^*(S, F)` as a
module over `k[u]/u²` in the notes, which has no published proof and no human review. The counts
of the three line bundles, the symmetry of the count (Serre duality) and the properties of shifts
are standard. The freeness field follows from the freeness of the group of the three twists of a
double plane: if `x⁻¹ S_k` is a shift of `S_b` then `T_k = x T_b x⁻¹` in that free group, so
`k = b` and `x` is a power of `T_b`. That group is free because its image in `SL(2, ℤ)` under the
deck representation is free on the images of the twists (`DoublePlaneDeck.rep_injective`), and the
deck representation factors through the twists by the identity `D = ι^*(-) ⊗ L^{-3}[1]` of the
notes, which has no published proof and no human review. The real-object instance needs a
2-Calabi–Yau triangulated category with its twist functors. The consistency model is the spherical
skew model `K3TwistsTest/SphericalSkewModel.lean`.

The constants and the proofs follow the notes on twisting along a spherical object, §5, whose
statements have no published proof and no human review.
-/

open Finset Syllables

/-- The counts `h(L^a, L^b)` of the line bundles `𝒪, L, L²` of a double plane. -/
def doublePlaneCount : Fin 3 → Fin 3 → ℕ := ![![2, 3, 6], ![3, 2, 3], ![6, 3, 2]]

/-- **A run twist system on three centres with the counts of a double plane.** -/
structure DoublePlaneRunSystem (G Obj : Type*) [Group G] [MulAction G Obj]
    extends RunTwistSystem G Obj (Fin 3) (Fin 3) where
  /-- The letter `a` is the twist along the centre `S_a`. -/
  c_eq : ∀ a, c a = a
  /-- Symmetry of the count: Serre duality in a 2-Calabi–Yau category. -/
  h_symm : ∀ U V, h U V = h V U
  /-- The counts between the centres are those of `𝒪, L, L²` on a double plane. -/
  h_centres : ∀ a b, h (S a) (S b) = doublePlaneCount a b
  /-- **Freeness.** For a reduced word `x` that does not end at `b`, `x⁻¹ S_k` is a shift of
  `S_b` only if `x` is empty and `k = b`. On a double plane this follows from the freeness of the
  group of the three twists, which rests on the identity `D = ι^*(-) ⊗ L^{-3}[1]` of the notes:
  no published proof and no human review. -/
  isShift_free : ∀ (w : List (Fin 3 × ℤ)) (b k : Fin 3), IsReduced w → ¬ EndsAt w b →
    IsShift ((w.map fun s => T s.1 ^ s.2).prod⁻¹ • S k) b → w = [] ∧ k = b

namespace DoublePlaneRunSystem

/-! ### The numbers -/

/-- The cone weights `θ⁽³⁾`, for syllables of at least three letters. -/
noncomputable def thetaThree : Fin 3 → Fin 3 → ℝ := ![![0, 1/2, 1/2], ![1, 0, 1], ![1/2, 1/2, 0]]

/-- The cone weights `θ⁽²⁾`, for syllables of at least two letters. -/
noncomputable def thetaTwo : Fin 3 → Fin 3 → ℝ := ![![0, 1/2, 1], ![4/3, 0, 4/3], ![1, 1/2, 0]]

/-- The constants `Θ = (7/6, 5/3, 7/6)` of the weak reverse triangle inequality. -/
noncomputable def capTheta : Fin 3 → ℝ := ![7/6, 5/3, 7/6]

/-- The row factor `τ_b = 1 + Σ_{c ≠ b} θ_{bc} p_{bc}` of a cone condition. -/
noncomputable def tau (θ : Fin 3 → Fin 3 → ℝ) (b : Fin 3) : ℝ :=
  1 + ∑ c, if c = b then 0 else θ b c * doublePlaneCount b c

lemma doublePlaneCount_symm (a b : Fin 3) : doublePlaneCount a b = doublePlaneCount b a := by
  fin_cases a <;> fin_cases b <;> rfl

@[simp] lemma doublePlaneCount_self (a : Fin 3) : doublePlaneCount a a = 2 := by
  fin_cases a <;> rfl

lemma three_le_doublePlaneCount {a b : Fin 3} (h : a ≠ b) : (3 : ℝ) ≤ doublePlaneCount a b := by
  fin_cases a <;> fin_cases b <;> simp_all [doublePlaneCount] <;> norm_num

lemma thetaThree_nonneg (b c : Fin 3) : 0 ≤ thetaThree b c := by
  fin_cases b <;> fin_cases c <;> simp [thetaThree]

lemma thetaThree_le_one (b c : Fin 3) : thetaThree b c ≤ 1 := by
  fin_cases b <;> fin_cases c <;> simp [thetaThree] <;> norm_num

lemma thetaThree_le_capTheta (b c : Fin 3) : thetaThree b c ≤ capTheta b := by
  fin_cases b <;> fin_cases c <;> simp [thetaThree, capTheta] <;> norm_num

lemma one_le_two_mul_capTheta (b : Fin 3) : 1 ≤ 2 * capTheta b := by
  fin_cases b <;> simp [capTheta] <;> norm_num

lemma capTheta_le (b : Fin 3) : capTheta b ≤ 5 / 3 := by
  fin_cases b <;> simp [capTheta] <;> norm_num

lemma capTheta_nonneg (b : Fin 3) : 0 ≤ capTheta b := by
  fin_cases b <;> simp [capTheta] <;> norm_num

lemma tau_thetaThree : tau thetaThree = ![11/2, 7, 11/2] := by
  funext b
  fin_cases b <;> simp [tau, thetaThree, doublePlaneCount, Fin.sum_univ_three] <;> norm_num

lemma tau_thetaTwo : tau thetaTwo = ![17/2, 9, 17/2] := by
  funext b
  fin_cases b <;> simp [tau, thetaTwo, doublePlaneCount, Fin.sum_univ_three] <;> norm_num

variable {G Obj : Type*} [Group G] [MulAction G Obj] (R : DoublePlaneRunSystem G Obj)

/-! ### Entries -/

lemma sylWord_eq_prod (w : List (Fin 3 × ℤ)) :
    R.sylWord w = (w.map fun s => R.T s.1 ^ s.2).prod := by
  induction w with
  | nil => rfl
  | cons s w ih => rw [HomTwistSystem.sylWord_cons, ih, List.map_cons, List.prod_cons]

lemma sylWord_append_singleton (w : List (Fin 3 × ℤ)) (a : Fin 3) (n : ℤ) :
    R.sylWord (w ++ [(a, n)]) = R.sylWord w * R.T a ^ n := by
  rw [HomTwistSystem.sylWord_append, HomTwistSystem.sylWord_singleton]

lemma sylWord_cons' (w : List (Fin 3 × ℤ)) (a : Fin 3) (n : ℤ) :
    R.sylWord ((a, n) :: w) = R.T a ^ n * R.sylWord w := rfl

lemma entry_eq_inv_smul (x : G) (k c : Fin 3) :
    R.entry x k c = R.h (x⁻¹ • R.S k) (R.S c) := by
  rw [RunTwistSystem.entry, ← R.h_inv_smul]

@[simp] lemma entry_one (k c : Fin 3) : R.entry 1 k c = doublePlaneCount k c := by
  rw [RunTwistSystem.entry, one_smul, R.h_centres]

/-- `X(g⁻¹)` is the transpose of `X(g)`. -/
lemma entry_inv (g : G) (k c : Fin 3) : R.entry g⁻¹ k c = R.entry g c k := by
  rw [RunTwistSystem.entry, R.h_smul_inv, R.h_symm, RunTwistSystem.entry]

lemma isShift_centre_iff (k b : Fin 3) : R.IsShift (R.S k) b ↔ k = b := by
  refine ⟨fun h => (R.isShift_free [] b k isReduced_nil (not_endsAt_nil b) (by simpa using h)).2,
    fun h => h ▸ R.isShift_centre k⟩

/-- `x⁻¹ S_k` is not a shift of `S_b` for a reduced word `x` that does not end at `b`, unless `x` is
empty and `k = b`. -/
lemma not_isShift_col {w : List (Fin 3 × ℤ)} {b k : Fin 3} (hw : IsReduced w) (hb : ¬ EndsAt w b)
    (hne : ¬ (w = [] ∧ k = b)) : ¬ R.IsShift ((R.sylWord w)⁻¹ • R.S k) b := by
  intro h
  rw [sylWord_eq_prod] at h
  exact hne (R.isShift_free w b k hw hb h)

/-- `y S_c` is not a shift of `S_b` for a reduced word `y` that does not start at `b`, unless `y`
is empty and `c = b`. -/
lemma not_isShift_row {w : List (Fin 3 × ℤ)} {b c : Fin 3} (hw : IsReduced w)
    (hb : ¬ StartsAt w b) (hne : ¬ (w = [] ∧ c = b)) : ¬ R.IsShift (R.sylWord w • R.S c) b := by
  have h := R.not_isShift_col (w := inv w) (b := b) (k := c) ((isReduced_inv w).2 hw)
    (by rwa [endsAt_inv]) (by rwa [inv_eq_nil_iff])
  rwa [HomTwistSystem.sylWord_inv, inv_inv] at h

/-- **A run, from above.** `X(x T_a^N y)_{kc} ≤ |N| X(x)_{ka} X(y)_{ac} + X(xy)_{kc}`. -/
theorem entry_run_le (x y : G) (a : Fin 3) (N : ℤ) (k c : Fin 3) :
    (R.entry (x * R.T a ^ N * y) k c : ℝ) ≤
      N.natAbs * R.entry x k a * R.entry y a c + R.entry (x * y) k c := by
  have h := R.abs_run_sub_le a N (x⁻¹ • R.S k) (y • R.S c)
  rw [R.c_eq] at h
  have e1 : R.entry (x * R.T a ^ N * y) k c = R.h (x⁻¹ • R.S k) (R.T a ^ N • y • R.S c) := by
    rw [mul_assoc, R.entry_mul, mul_smul]
  have e3 : R.entry y a c = R.h (R.S a) (y • R.S c) := rfl
  rw [e1, R.entry_eq_inv_smul x k a, e3, R.entry_mul x y k c]
  generalize R.h (x⁻¹ • R.S k) (R.T a ^ N • y • R.S c) = V at h ⊢
  generalize hP : N.natAbs * (R.h (x⁻¹ • R.S k) (R.S a) * R.h (R.S a) (y • R.S c)) = P at h
  have h2 : V ≤ P + R.h (x⁻¹ • R.S k) (y • R.S c) := by
    rw [abs_le] at h
    split_ifs at h <;> omega
  have h3 := (Nat.cast_le (α := ℝ)).2 h2
  rw [← hP] at h3
  simp only [Nat.cast_add, Nat.cast_mul] at h3
  linarith

/-- **A run, from below.** If neither `x⁻¹ S_k` nor `y S_c` is a shift of `S_a`, then
`X(x T_a^N y)_{kc} ≥ |N| X(x)_{ka} X(y)_{ac} - X(xy)_{kc}`. -/
theorem entry_run_ge (x y : G) (a : Fin 3) (N : ℤ) (k c : Fin 3)
    (hk : ¬ R.IsShift (x⁻¹ • R.S k) a) (hc : ¬ R.IsShift (y • R.S c) a) :
    (N.natAbs : ℝ) * R.entry x k a * R.entry y a c - R.entry (x * y) k c ≤
      R.entry (x * R.T a ^ N * y) k c := by
  have h := R.run_bound a N (x⁻¹ • R.S k) (y • R.S c) (by rwa [R.c_eq]) (by rwa [R.c_eq])
  rw [R.c_eq] at h
  have e1 : R.entry (x * R.T a ^ N * y) k c = R.h (x⁻¹ • R.S k) (R.T a ^ N • y • R.S c) := by
    rw [mul_assoc, R.entry_mul, mul_smul]
  have e3 : R.entry y a c = R.h (R.S a) (y • R.S c) := rfl
  rw [e1, R.entry_eq_inv_smul x k a, e3, R.entry_mul x y k c]
  rw [← Nat.cast_mul, ← Nat.cast_mul] at h
  generalize R.h (x⁻¹ • R.S k) (R.T a ^ N • y • R.S c) = V at h ⊢
  generalize hP : N.natAbs * (R.h (x⁻¹ • R.S k) (R.S a) * R.h (R.S a) (y • R.S c)) = P at h
  have h2 : P ≤ V + R.h (x⁻¹ • R.S k) (y • R.S c) := by
    rw [abs_le] at h
    omega
  have h3 := (Nat.cast_le (α := ℝ)).2 h2
  rw [← hP] at h3
  simp only [Nat.cast_add, Nat.cast_mul] at h3
  linarith

/-- If `x⁻¹ S_k` or `y S_c` is a shift of `S_a`, the run does not change the entry:
`X(x T_a^N y)_{kc} ≤ X(xy)_{kc}`. -/
theorem entry_run_le_of_isShift (x y : G) (a : Fin 3) (N : ℤ) (k c : Fin 3)
    (hs : R.IsShift (x⁻¹ • R.S k) a ∨ R.IsShift (y • R.S c) a) :
    R.entry (x * R.T a ^ N * y) k c ≤ R.entry (x * y) k c := by
  have h := R.abs_run_sub_le a N (x⁻¹ • R.S k) (y • R.S c)
  simp only [R.c_eq, hs, ↓reduceIte, Nat.cast_zero, sub_zero, Nat.abs_cast] at h
  have e1 : R.entry (x * R.T a ^ N * y) k c = R.h (x⁻¹ • R.S k) (R.T a ^ N • y • R.S c) := by
    rw [mul_assoc, R.entry_mul, mul_smul]
  rw [e1, R.entry_mul x y k c]
  exact_mod_cast h

/-- A run does not change the column of its centre: `X(x T_a^n)_{ka} = X(x)_{ka}`. -/
lemma entry_mul_zpow_col (x : G) (a : Fin 3) (n : ℤ) (k : Fin 3) :
    R.entry (x * R.T a ^ n) k a = R.entry x k a := by
  have := R.entry_run_centre x a n k
  rwa [R.c_eq] at this

/-- A run does not change the row of its centre: `X(T_a^m y)_{ac} = X(y)_{ac}`. -/
lemma entry_zpow_mul_row (y : G) (a : Fin 3) (m : ℤ) (c : Fin 3) :
    R.entry (R.T a ^ m * y) a c = R.entry y a c := by
  have h := R.h_zpow_of_isShift_left (a := a) m (y • R.S c) (U := R.S a)
    (by rw [R.c_eq]; exact R.isShift_centre a)
  rw [RunTwistSystem.entry, mul_smul, h, RunTwistSystem.entry]

/-! ### One syllable at the end of a word -/

/-- **One syllable** (from above). For `x = x'' T_a^n` and every `k`, `b`:
`X(x)_{kb} ≤ |n| p_{ab} X(x'')_{ka} + X(x'')_{kb}`. -/
lemma entry_append_le (x : List (Fin 3 × ℤ)) (a : Fin 3) (n : ℤ) (k b : Fin 3) :
    (R.entry (R.sylWord (x ++ [(a, n)])) k b : ℝ) ≤
      n.natAbs * doublePlaneCount a b * R.entry (R.sylWord x) k a +
        R.entry (R.sylWord x) k b := by
  have h := R.entry_run_le (R.sylWord x) 1 a n k b
  rw [mul_one, mul_one, entry_one] at h
  rw [sylWord_append_singleton]
  linarith

/-- **One syllable** (from below). For `x = x'' T_a^n` with `x''` reduced and not ending at `a`,
`b ≠ a`, and `(x'', k) ≠ (1, a)`: `X(x)_{kb} ≥ |n| p_{ab} X(x'')_{ka} - X(x'')_{kb}`. -/
lemma entry_append_ge {x : List (Fin 3 × ℤ)} {a : Fin 3} (n : ℤ) {k b : Fin 3}
    (hx : IsReduced x) (hxa : ¬ EndsAt x a) (hk : ¬ (x = [] ∧ k = a)) (hb : b ≠ a) :
    (n.natAbs : ℝ) * doublePlaneCount a b * R.entry (R.sylWord x) k a -
        R.entry (R.sylWord x) k b ≤ R.entry (R.sylWord (x ++ [(a, n)])) k b := by
  have h := R.entry_run_ge (R.sylWord x) 1 a n k b (R.not_isShift_col hx hxa hk)
    (by rw [one_smul, R.isShift_centre_iff]; exact hb)
  rw [mul_one, mul_one, entry_one] at h
  rw [sylWord_append_singleton]
  linarith

/-- **The exceptional row.** Row `a` of `X(T_a^n)` is row `a` of `X(1)`. -/
lemma entry_zpow_row (a : Fin 3) (n : ℤ) (c : Fin 3) :
    R.entry (R.T a ^ n) a c = doublePlaneCount a c := by
  have := R.entry_zpow_mul_row 1 a n c
  rwa [mul_one, entry_one] at this

/-! ### The cone conditions -/

/-- The **cone condition** `C_θ`: `X(x)_{kc} ≤ θ_{bc} p_{bc} X(x)_{kb}` for every `k`, every
centre `b` at which `x` does not end and every `c ≠ b`. -/
def Cone (θ : Fin 3 → Fin 3 → ℝ) (x : List (Fin 3 × ℤ)) : Prop :=
  ∀ k b c, ¬ EndsAt x b → c ≠ b →
    (R.entry (R.sylWord x) k c : ℝ) ≤ θ b c * doublePlaneCount b c * R.entry (R.sylWord x) k b

/-- The trivial word satisfies `C_θ` when `p_{kc} ≤ θ_{bc} p_{bc} p_{kb}` for all `k` and
`c ≠ b`. -/
lemma cone_nil {θ : Fin 3 → Fin 3 → ℝ}
    (hbase : ∀ k b c, c ≠ b →
      (doublePlaneCount k c : ℝ) ≤ θ b c * doublePlaneCount b c * doublePlaneCount k b) :
    R.Cone θ [] := by
  intro k b c _ hcb
  simp only [HomTwistSystem.sylWord_nil, entry_one]
  exact hbase k b c hcb

/-- **The induction step of the cone condition**: one more syllable of at least `L` letters keeps
`C_θ`, given the inequalities `(2)` and `(3)` of the notes for `|n| ≥ L`. -/
theorem cone_append {θ : Fin 3 → Fin 3 → ℝ} {L : ℕ} (hθ : ∀ b c, 0 ≤ θ b c)
    (hbase : ∀ k b c, c ≠ b →
      (doublePlaneCount k c : ℝ) ≤ θ b c * doublePlaneCount b c * doublePlaneCount k b)
    (hA : ∀ a b, b ≠ a → ∀ t : ℝ, (L : ℝ) ≤ t →
      1 ≤ θ b a * doublePlaneCount b a * ((t - θ a b) * doublePlaneCount a b))
    (hB : ∀ a b c, b ≠ a → c ≠ a → c ≠ b → ∀ t : ℝ, (L : ℝ) ≤ t →
      (t + θ a c) * doublePlaneCount a c ≤
        θ b c * doublePlaneCount b c * ((t - θ a b) * doublePlaneCount a b))
    {x : List (Fin 3 × ℤ)} {a : Fin 3} {n : ℤ} (hx : IsReduced x) (hxa : ¬ EndsAt x a)
    (hn : L ≤ n.natAbs) (hcone : R.Cone θ x) : R.Cone θ (x ++ [(a, n)]) := by
  intro k b' c hb' hcb'
  rw [endsAt_append_singleton] at hb'
  have hnL : (L : ℝ) ≤ n.natAbs := by exact_mod_cast hn
  by_cases hex : x = [] ∧ k = a
  · obtain ⟨rfl, rfl⟩ := hex
    simp only [List.nil_append, HomTwistSystem.sylWord_singleton, entry_zpow_row]
    exact hbase k b' c hcb'
  set α := (R.entry (R.sylWord x) k a : ℝ)
  have hα : 0 ≤ α := by positivity
  -- the two-sided bound (2) for `b ≠ a`
  have lo : ∀ b, b ≠ a →
      (n.natAbs - θ a b) * doublePlaneCount a b * α ≤ R.entry (R.sylWord (x ++ [(a, n)])) k b := by
    intro b hb
    have h1 := R.entry_append_ge n hx hxa hex hb
    have h2 := hcone k a b hxa hb
    nlinarith
  have hi : ∀ b, b ≠ a →
      (R.entry (R.sylWord (x ++ [(a, n)])) k b : ℝ) ≤
        (n.natAbs + θ a b) * doublePlaneCount a b * α := by
    intro b hb
    have h1 := R.entry_append_le x a n k b
    have h2 := hcone k a b hxa hb
    nlinarith
  have hcol : (R.entry (R.sylWord (x ++ [(a, n)])) k a : ℝ) = α := by
    rw [sylWord_append_singleton, entry_mul_zpow_col]
  have hb'a : b' ≠ a := fun h => hb' h.symm
  have hl := lo b' hb'a
  have hpb : (0 : ℝ) ≤ θ b' c * doublePlaneCount b' c := mul_nonneg (hθ _ _) (by positivity)
  by_cases hca : c = a
  · subst hca
    rw [hcol]
    have hA' := hA c b' hb'a _ hnL
    calc α ≤ θ b' c * doublePlaneCount b' c * ((n.natAbs - θ c b') * doublePlaneCount c b') * α :=
          le_mul_of_one_le_left hα hA'
      _ = θ b' c * doublePlaneCount b' c * ((n.natAbs - θ c b') * doublePlaneCount c b' * α) := by
          ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hl hpb
  · have hB' := hB a b' c hb'a hca hcb' _ hnL
    calc (R.entry (R.sylWord (x ++ [(a, n)])) k c : ℝ)
        ≤ (n.natAbs + θ a c) * doublePlaneCount a c * α := hi c hca
      _ ≤ θ b' c * doublePlaneCount b' c * ((n.natAbs - θ a b') * doublePlaneCount a b') * α :=
          mul_le_mul_of_nonneg_right hB' hα
      _ = θ b' c * doublePlaneCount b' c * ((n.natAbs - θ a b') * doublePlaneCount a b' * α) := by
          ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hl hpb

/-- Every word whose syllables have at least `L` letters satisfies `C_θ`, given the inequalities of
`cone_append`. -/
theorem cone_of_isLong {θ : Fin 3 → Fin 3 → ℝ} {L : ℕ} (hθ : ∀ b c, 0 ≤ θ b c)
    (hbase : ∀ k b c, c ≠ b →
      (doublePlaneCount k c : ℝ) ≤ θ b c * doublePlaneCount b c * doublePlaneCount k b)
    (hA : ∀ a b, b ≠ a → ∀ t : ℝ, (L : ℝ) ≤ t →
      1 ≤ θ b a * doublePlaneCount b a * ((t - θ a b) * doublePlaneCount a b))
    (hB : ∀ a b c, b ≠ a → c ≠ a → c ≠ b → ∀ t : ℝ, (L : ℝ) ≤ t →
      (t + θ a c) * doublePlaneCount a c ≤
        θ b c * doublePlaneCount b c * ((t - θ a b) * doublePlaneCount a b))
    (x : List (Fin 3 × ℤ)) (hx : IsLong L x) : R.Cone θ x := by
  induction x using List.reverseRecOn with
  | nil => exact R.cone_nil hbase
  | append_singleton x s ih =>
    obtain ⟨a, n⟩ := s
    rw [isLong_append_singleton] at hx
    exact R.cone_append hθ hbase hA hB hx.1.1 hx.2.1 hx.2.2.2 (ih hx.1)

/-- **The cone condition `C_{θ⁽³⁾}`** for words whose syllables have at least three letters. -/
theorem cone_thetaThree {x : List (Fin 3 × ℤ)} (hx : IsLong 3 x) : R.Cone thetaThree x := by
  refine R.cone_of_isLong (L := 3) thetaThree_nonneg ?_ ?_ ?_ x hx
  · intro k b c hcb
    fin_cases k <;> fin_cases b <;> fin_cases c <;>
      simp_all [thetaThree, doublePlaneCount] <;> norm_num
  · intro a b hba t ht
    fin_cases a <;> fin_cases b <;> simp_all [thetaThree, doublePlaneCount] <;> nlinarith
  · intro a b c hba hca hcb t ht
    fin_cases a <;> fin_cases b <;> fin_cases c <;>
      simp_all [thetaThree, doublePlaneCount] <;> nlinarith

/-- **The cone condition `C_{θ⁽²⁾}`** for words whose syllables have at least two letters. -/
theorem cone_thetaTwo {x : List (Fin 3 × ℤ)} (hx : IsLong 2 x) : R.Cone thetaTwo x := by
  refine R.cone_of_isLong (L := 2) ?_ ?_ ?_ ?_ x hx
  · intro b c
    fin_cases b <;> fin_cases c <;> simp [thetaTwo] <;> norm_num
  · intro k b c hcb
    fin_cases k <;> fin_cases b <;> fin_cases c <;>
      simp_all [thetaTwo, doublePlaneCount] <;> norm_num
  · intro a b hba t ht
    fin_cases a <;> fin_cases b <;> simp_all [thetaTwo, doublePlaneCount] <;> nlinarith
  · intro a b c hba hca hcb t ht
    fin_cases a <;> fin_cases b <;> fin_cases c <;>
      simp_all [thetaTwo, doublePlaneCount] <;> nlinarith

/-- **The transposed cone condition.** If `y` has syllables of at least three letters and does not
start at `b`, then `X(y)_{kc} ≤ θ⁽³⁾_{bk} p_{bk} X(y)_{bc}` for every `k ≠ b` and every `c`. -/
theorem cone_thetaThree_row {y : List (Fin 3 × ℤ)} (hy : IsLong 3 y) {b : Fin 3}
    (hb : ¬ StartsAt y b) {k : Fin 3} (hk : k ≠ b) (c : Fin 3) :
    (R.entry (R.sylWord y) k c : ℝ) ≤
      thetaThree b k * doublePlaneCount b k * R.entry (R.sylWord y) b c := by
  have h := R.cone_thetaThree ((isLong_inv 3 y).2 hy) c b k (by rwa [endsAt_inv]) hk
  rwa [HomTwistSystem.sylWord_inv, entry_inv, entry_inv] at h

/-! ### The columns -/

/-- The full column sum `C_b(g) = Σ_k X(g)_{kb}`. -/
def colSum (b : Fin 3) (g : G) : ℕ := ∑ k, R.entry g k b

/-- The full row sum `R_b(g) = Σ_c X(g)_{bc}`. -/
def rowSum (b : Fin 3) (g : G) : ℕ := ∑ c, R.entry g b c

lemma sum_ite_eq_aux (f : Fin 3 → ℝ) (A : ℝ) (b : Fin 3) :
    ∑ c, (if c = b then A else f c * A) = (1 + ∑ c, if c = b then 0 else f c) * A := by
  fin_cases b <;> simp [Fin.sum_univ_three] <;> ring

/-- Under `C_θ`, a row is bounded by its entry at a centre where the word does not end:
`Σ_c X(x)_{kc} ≤ τ_b X(x)_{kb}`. -/
theorem rowSum_le_tau {θ : Fin 3 → Fin 3 → ℝ} {x : List (Fin 3 × ℤ)} (hc : R.Cone θ x)
    {b : Fin 3} (hb : ¬ EndsAt x b) (k : Fin 3) :
    ∑ c, (R.entry (R.sylWord x) k c : ℝ) ≤ tau θ b * R.entry (R.sylWord x) k b := by
  set A := (R.entry (R.sylWord x) k b : ℝ)
  calc ∑ c, (R.entry (R.sylWord x) k c : ℝ)
      ≤ ∑ c, (if c = b then A else θ b c * doublePlaneCount b c * A) := by
        refine Finset.sum_le_sum fun c _ => ?_
        split_ifs with h
        · rw [h]
        · exact hc k b c hb h
    _ = tau θ b * A := sum_ite_eq_aux (fun c => θ b c * doublePlaneCount b c) A b

/-- `H(x) ≤ τ_b C_b(x)` under `C_θ`, for a centre `b` at which `x` does not end. -/
theorem centreNorm_le_tau_colSum {θ : Fin 3 → Fin 3 → ℝ} {x : List (Fin 3 × ℤ)}
    (hc : R.Cone θ x) {b : Fin 3} (hb : ¬ EndsAt x b) :
    (R.centreNorm (R.sylWord x) : ℝ) ≤ tau θ b * R.colSum b (R.sylWord x) := by
  rw [RunTwistSystem.centreNorm, colSum]
  push_cast
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun k _ => R.rowSum_le_tau hc hb k

lemma colMass_le_colSum (b : Fin 3) (g : G) : R.colMass b g ≤ R.colSum b g := by
  unfold RunTwistSystem.colMass colSum
  refine Finset.sum_le_sum fun k _ => ?_
  split_ifs <;> simp

lemma rowMass_le_rowSum (b : Fin 3) (g : G) : R.rowMass b g ≤ R.rowSum b g := by
  unfold RunTwistSystem.rowMass rowSum
  refine Finset.sum_le_sum fun k _ => ?_
  split_ifs <;> simp

/-- For a reduced word `x ≠ 1` that does not end at `b`, no entry of column `b` is left out:
`μ_b(x) = C_b(x)`. -/
lemma colMass_eq_colSum {x : List (Fin 3 × ℤ)} (hx : IsReduced x) {b : Fin 3}
    (hb : ¬ EndsAt x b) (hne : x ≠ []) :
    R.colMass b (R.sylWord x) = R.colSum b (R.sylWord x) := by
  unfold RunTwistSystem.colMass colSum
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [R.not_isShift_col hx hb fun h => hne h.1, ↓reduceIte]

lemma colMass_one (b : Fin 3) :
    R.colMass b 1 = ∑ k, if k = b then 0 else doublePlaneCount k b := by
  unfold RunTwistSystem.colMass
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [inv_one, one_smul, R.isShift_centre_iff, entry_one]

/-- `μ_b(x) ≥ (3/4) C_b(x)` for every reduced word `x` that does not end at `b`. -/
lemma colSum_le_colMass {x : List (Fin 3 × ℤ)} (hx : IsReduced x) {b : Fin 3}
    (hb : ¬ EndsAt x b) :
    3 * (R.colSum b (R.sylWord x) : ℝ) ≤ 4 * R.colMass b (R.sylWord x) := by
  rcases eq_or_ne x [] with rfl | hne
  · simp only [HomTwistSystem.sylWord_nil, colMass_one, colSum, entry_one]
    fin_cases b <;> simp [doublePlaneCount, Fin.sum_univ_three] <;> norm_num
  · rw [R.colMass_eq_colSum hx hb hne]
    have : (0 : ℝ) ≤ R.colSum b (R.sylWord x) := by positivity
    linarith

/-- **The column share, three letters.** For a word `x ≠ 1` whose syllables have at least three
letters and a centre `b` at which it does not end, `H(x) ≤ 7 μ_b(x)`. -/
theorem centreNorm_le_seven_mul_colMass {x : List (Fin 3 × ℤ)} (hx : IsLong 3 x) {b : Fin 3}
    (hb : ¬ EndsAt x b) (hne : x ≠ []) :
    (R.centreNorm (R.sylWord x) : ℝ) ≤ 7 * R.colMass b (R.sylWord x) := by
  have h := R.centreNorm_le_tau_colSum (R.cone_thetaThree hx) hb
  rw [R.colMass_eq_colSum hx.1 hb hne]
  have ht : tau thetaThree b ≤ 7 := by
    rw [tau_thetaThree]; fin_cases b <;> simp <;> norm_num
  have : (0 : ℝ) ≤ R.colSum b (R.sylWord x) := by positivity
  nlinarith

/-- **The column share, two letters.** For a word `x ≠ 1` whose syllables have at least two letters
and a centre `b` at which it does not end, `H(x) ≤ 9 μ_b(x)`. -/
theorem centreNorm_le_nine_mul_colMass {x : List (Fin 3 × ℤ)} (hx : IsLong 2 x) {b : Fin 3}
    (hb : ¬ EndsAt x b) (hne : x ≠ []) :
    (R.centreNorm (R.sylWord x) : ℝ) ≤ 9 * R.colMass b (R.sylWord x) := by
  have h := R.centreNorm_le_tau_colSum (R.cone_thetaTwo hx) hb
  rw [R.colMass_eq_colSum hx.1 hb hne]
  have ht : tau thetaTwo b ≤ 9 := by
    rw [tau_thetaTwo]; fin_cases b <;> simp <;> norm_num
  have : (0 : ℝ) ≤ R.colSum b (R.sylWord x) := by positivity
  nlinarith

/-! ### A weak reverse triangle inequality -/

lemma caseA_num {b b' : Fin 3} (h : b ≠ b') {t : ℝ} (ht : 3 ≤ t) :
    thetaThree b b' * (t + capTheta b') ≤ capTheta b * (t - thetaThree b' b) := by
  fin_cases b <;> fin_cases b' <;> simp_all [thetaThree, capTheta] <;> linarith

lemma caseB_shift_num {a b : Fin 3} (h : a ≠ b) :
    capTheta a ≤
      capTheta b * ((doublePlaneCount a b : ℝ) / 2) * ((doublePlaneCount a b : ℝ) / 2) := by
  fin_cases a <;> fin_cases b <;> simp_all [capTheta, doublePlaneCount] <;> norm_num

lemma caseB_num {a b : Fin 3} (h : a ≠ b) {s t : ℝ} (hs : 3 ≤ s) (ht : 3 ≤ t) :
    s + t + capTheta a ≤
      capTheta b * (((s - 1) * doublePlaneCount a b) * ((t - 1) * doublePlaneCount a b)) := by
  fin_cases a <;> fin_cases b <;> simp_all [capTheta, doublePlaneCount] <;> nlinarith

/-- One syllable at the end, from below, with the cone weights: for `x = x'' T_a^n`, `x''` with
syllables of at least three letters not ending at `a`, `b ≠ a` and `(x'', k) ≠ (1, a)`,
`X(x)_{kb} ≥ (|n| - θ⁽³⁾_{ab}) p_{ab} X(x'')_{ka}`. -/
lemma entry_append_ge_theta {x : List (Fin 3 × ℤ)} {a : Fin 3} (n : ℤ) {k b : Fin 3}
    (hx : IsLong 3 x) (hxa : ¬ EndsAt x a) (hk : ¬ (x = [] ∧ k = a)) (hb : b ≠ a) :
    (n.natAbs - thetaThree a b) * doublePlaneCount a b * R.entry (R.sylWord x) k a ≤
      R.entry (R.sylWord (x ++ [(a, n)])) k b := by
  have h1 := R.entry_append_ge n hx.1 hxa hk hb
  have h2 := R.cone_thetaThree hx k a b hxa hb
  nlinarith

/-- One syllable at the end, from below, in every case: `X(x)_{kb} ≥ (p_{ab} / 2) X(x'')_{ka}` for
`|n| ≥ 3`. -/
lemma entry_append_ge_half {x : List (Fin 3 × ℤ)} {a : Fin 3} {n : ℤ} {k b : Fin 3}
    (hx : IsLong 3 x) (hxa : ¬ EndsAt x a) (hn : 3 ≤ n.natAbs) (hb : b ≠ a) :
    ((doublePlaneCount a b : ℝ) / 2) * R.entry (R.sylWord x) k a ≤
      R.entry (R.sylWord (x ++ [(a, n)])) k b := by
  by_cases hex : x = [] ∧ k = a
  · obtain ⟨rfl, rfl⟩ := hex
    simp only [List.nil_append, HomTwistSystem.sylWord_singleton, entry_zpow_row,
      HomTwistSystem.sylWord_nil, entry_one, doublePlaneCount_self]
    norm_num
  · have h := R.entry_append_ge_theta n hx hxa hex hb
    have hn' : (3 : ℝ) ≤ n.natAbs := by exact_mod_cast hn
    have hθ := thetaThree_le_one a b
    have hp : (0 : ℝ) ≤ doublePlaneCount a b := by positivity
    have hα : (0 : ℝ) ≤ R.entry (R.sylWord x) k a := by positivity
    have : ((doublePlaneCount a b : ℝ) / 2) ≤
        (n.natAbs - thetaThree a b) * doublePlaneCount a b := by
      nlinarith
    nlinarith

/-- One syllable at the start, from below: for `y = T_a^m y''`, `y''` with syllables of at least
three letters not starting at `a`, `b ≠ a` and `(y'', c) ≠ (1, a)`,
`X(y)_{bc} ≥ (|m| - θ⁽³⁾_{ab}) p_{ab} X(y'')_{ac}`. -/
lemma entry_cons_ge_theta {y : List (Fin 3 × ℤ)} {a : Fin 3} (m : ℤ) {b c : Fin 3}
    (hy : IsLong 3 y) (hya : ¬ StartsAt y a) (hc : ¬ (y = [] ∧ c = a)) (hb : b ≠ a) :
    (m.natAbs - thetaThree a b) * doublePlaneCount a b * R.entry (R.sylWord y) a c ≤
      R.entry (R.sylWord ((a, m) :: y)) b c := by
  have h := R.entry_append_ge_theta (x := inv y) (-m) (k := c) ((isLong_inv 3 y).2 hy)
    (by rwa [endsAt_inv]) (by rwa [inv_eq_nil_iff]) hb
  have e : inv y ++ [(a, -m)] = inv ((a, m) :: y) := (inv_cons (a, m) y).symm
  rwa [e, HomTwistSystem.sylWord_inv, HomTwistSystem.sylWord_inv, entry_inv, entry_inv,
    Int.natAbs_neg] at h

/-- One syllable at the start, from below, in every case: `X(y)_{bc} ≥ (p_{ab} / 2) X(y'')_{ac}`. -/
lemma entry_cons_ge_half {y : List (Fin 3 × ℤ)} {a : Fin 3} {m : ℤ} {b c : Fin 3}
    (hy : IsLong 3 y) (hya : ¬ StartsAt y a) (hm : 3 ≤ m.natAbs) (hb : b ≠ a) :
    ((doublePlaneCount a b : ℝ) / 2) * R.entry (R.sylWord y) a c ≤
      R.entry (R.sylWord ((a, m) :: y)) b c := by
  have h := R.entry_append_ge_half (x := inv y) (n := -m) (k := c) ((isLong_inv 3 y).2 hy)
    (by rwa [endsAt_inv]) (by rwa [Int.natAbs_neg]) hb
  have e : inv y ++ [(a, -m)] = inv ((a, m) :: y) := (inv_cons (a, m) y).symm
  rwa [e, HomTwistSystem.sylWord_inv, HomTwistSystem.sylWord_inv, entry_inv,
    entry_inv] at h

/-- **A weak reverse triangle inequality.** Let `x`, `y` be words whose syllables have at least
three letters (or empty) and `b` a centre at which `x` does not end and `y` does not start. Then
`X(xy)_{kc} ≤ Θ_b X(x)_{kb} X(y)_{bc}` with `Θ = (7/6, 5/3, 7/6)`, where `xy` is the product in the
group. -/
theorem entry_mul_le (x y : List (Fin 3 × ℤ)) (b k c : Fin 3) (hx : IsLong 3 x)
    (hy : IsLong 3 y) (hxb : ¬ EndsAt x b) (hyb : ¬ StartsAt y b) :
    (R.entry (R.sylWord x * R.sylWord y) k c : ℝ) ≤
      capTheta b * R.entry (R.sylWord x) k b * R.entry (R.sylWord y) b c := by
  suffices H : ∀ n : ℕ, ∀ x y : List (Fin 3 × ℤ), x.length + y.length ≤ n → ∀ b k c : Fin 3,
      IsLong 3 x → IsLong 3 y → ¬ EndsAt x b → ¬ StartsAt y b →
      (R.entry (R.sylWord x * R.sylWord y) k c : ℝ) ≤
        capTheta b * R.entry (R.sylWord x) k b * R.entry (R.sylWord y) b c from
    H _ x y le_rfl b k c hx hy hxb hyb
  intro n
  induction n with
  | zero =>
    intro x y hn b k c _ _ _ _
    have hx : x = [] := List.eq_nil_of_length_eq_zero (by omega)
    have hy : y = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst hx hy
    simp only [HomTwistSystem.sylWord_nil, mul_one, entry_one]
    rcases eq_or_ne c b with rfl | hcb
    · have := one_le_two_mul_capTheta c
      rw [doublePlaneCount_self]
      have : (0 : ℝ) ≤ doublePlaneCount k c := by positivity
      push_cast; nlinarith
    · have h1 := R.cone_thetaThree (isLong_nil 3) k b c (not_endsAt_nil b) hcb
      simp only [HomTwistSystem.sylWord_nil, entry_one] at h1
      have h2 := thetaThree_le_capTheta b c
      have : (0 : ℝ) ≤ doublePlaneCount b c * doublePlaneCount k b := by positivity
      nlinarith
  | succ n ih =>
    intro x y hn b k c hx hy hxb hyb
    -- `y = 1`
    rcases eq_or_ne y [] with rfl | hy0
    · simp only [HomTwistSystem.sylWord_nil, mul_one, entry_one]
      have hA : (0 : ℝ) ≤ R.entry (R.sylWord x) k b := by positivity
      rcases eq_or_ne c b with rfl | hcb
      · have := one_le_two_mul_capTheta c
        rw [doublePlaneCount_self]; push_cast; nlinarith
      · have h1 := R.cone_thetaThree hx k b c hxb hcb
        have h2 := thetaThree_le_capTheta b c
        have : (0 : ℝ) ≤ doublePlaneCount b c * R.entry (R.sylWord x) k b := by positivity
        nlinarith
    -- `x = 1`
    rcases eq_or_ne x [] with rfl | hx0
    · simp only [HomTwistSystem.sylWord_nil, one_mul, entry_one]
      have hB : (0 : ℝ) ≤ R.entry (R.sylWord y) b c := by positivity
      rcases eq_or_ne k b with rfl | hkb
      · have := one_le_two_mul_capTheta k
        rw [doublePlaneCount_self]; push_cast; nlinarith
      · have h1 := R.cone_thetaThree_row hy hyb hkb c
        have h2 := thetaThree_le_capTheta b k
        rw [doublePlaneCount_symm b k] at h1
        have : (0 : ℝ) ≤ doublePlaneCount k b * R.entry (R.sylWord y) b c := by positivity
        nlinarith
    -- both non-trivial
    obtain ⟨x'', ⟨a, nx⟩, rfl⟩ := List.eq_nil_or_concat x |>.resolve_left hx0
    obtain ⟨⟨b', m⟩, y'', rfl⟩ := List.exists_cons_of_ne_nil hy0
    rw [List.concat_eq_append] at hx hxb hn ⊢
    rw [isLong_append_singleton] at hx
    obtain ⟨hx'', hx''a, -, hnx⟩ := hx
    rw [isLong_cons] at hy
    obtain ⟨hy''b', -, hm, hy''⟩ := hy
    dsimp only at hx''a hnx hy''b' hm
    rw [endsAt_append_singleton] at hxb
    rw [startsAt_cons] at hyb
    simp only [List.length_append, List.length_cons, List.length_nil] at hn
    have hab : b ≠ a := fun h => hxb h.symm
    have hb'b : b ≠ b' := fun h => hyb h.symm
    have hm' : (3 : ℝ) ≤ m.natAbs := by exact_mod_cast hm
    have hnx' : (3 : ℝ) ≤ nx.natAbs := by exact_mod_cast hnx
    have hxlong : IsLong 3 (x'' ++ [(a, nx)]) :=
      (isLong_append_singleton 3 x'' (a, nx)).2 ⟨hx'', hx''a, by omega, hnx⟩
    rcases eq_or_ne a b' with rfl | hab'
    · -- Case B: the two syllables at the cut merge
      set α := (R.entry (R.sylWord x'') k a : ℝ)
      set β := (R.entry (R.sylWord y'') a c : ℝ)
      have hα : 0 ≤ α := by positivity
      have hβ : 0 ≤ β := by positivity
      have hprod : R.sylWord (x'' ++ [(a, nx)]) * R.sylWord ((a, m) :: y'') =
          R.sylWord x'' * R.T a ^ (nx + m) * R.sylWord y'' := by
        rw [sylWord_append_singleton, sylWord_cons', zpow_add]; group
      have hIH := ih x'' y'' (by omega) a k c hx'' hy'' hx''a hy''b'
      have hlo1 := R.entry_append_ge_half (k := k) hx'' hx''a hnx hab
      have hlo2 := R.entry_cons_ge_half (c := c) hy'' hy''b' hm hab
      rw [hprod]
      set A := (R.entry (R.sylWord (x'' ++ [(a, nx)])) k b : ℝ)
      set B := (R.entry (R.sylWord ((a, m) :: y'')) b c : ℝ)
      have hpab : (0 : ℝ) ≤ (doublePlaneCount a b : ℝ) / 2 := by positivity
      have hΘb := capTheta_nonneg b
      by_cases hs : R.IsShift ((R.sylWord x'')⁻¹ • R.S k) a ∨ R.IsShift (R.sylWord y'' • R.S c) a
      · have h1 := R.entry_run_le_of_isShift (R.sylWord x'') (R.sylWord y'') a (nx + m) k c hs
        have h1' : (R.entry (R.sylWord x'' * R.T a ^ (nx + m) * R.sylWord y'') k c : ℝ) ≤
            R.entry (R.sylWord x'' * R.sylWord y'') k c := by exact_mod_cast h1
        have hnum := caseB_shift_num (Ne.symm hab)
        calc (R.entry (R.sylWord x'' * R.T a ^ (nx + m) * R.sylWord y'') k c : ℝ)
            ≤ capTheta a * α * β := h1'.trans hIH
          _ ≤ capTheta b * ((doublePlaneCount a b : ℝ) / 2) * ((doublePlaneCount a b : ℝ) / 2) *
                α * β := by
              gcongr
          _ = capTheta b * (((doublePlaneCount a b : ℝ) / 2) * α) *
                (((doublePlaneCount a b : ℝ) / 2) * β) := by
              ring
          _ ≤ capTheta b * A * B := by gcongr
      · push Not at hs
        have hk : ¬ (x'' = [] ∧ k = a) := by
          rintro ⟨rfl, rfl⟩
          exact hs.1 (by simpa using R.isShift_centre k)
        have hc : ¬ (y'' = [] ∧ c = a) := by
          rintro ⟨rfl, rfl⟩
          exact hs.2 (by simpa using R.isShift_centre c)
        have h1 := R.entry_run_le (R.sylWord x'') (R.sylWord y'') a (nx + m) k c
        have hlo1' := R.entry_append_ge_theta nx hx'' hx''a hk hab
        have hlo2' := R.entry_cons_ge_theta m hy'' hy''b' hc hab
        have hθ1 := thetaThree_le_one a b
        have hnm : ((nx + m).natAbs : ℝ) ≤ nx.natAbs + m.natAbs := by
          exact_mod_cast Int.natAbs_add_le nx m
        have hnum := caseB_num (Ne.symm hab) hnx' hm'
        have hp := three_le_doublePlaneCount (Ne.symm hab)
        have hA : ((nx.natAbs : ℝ) - 1) * doublePlaneCount a b * α ≤ A := by
          refine le_trans ?_ hlo1'
          gcongr
        have hB : ((m.natAbs : ℝ) - 1) * doublePlaneCount a b * β ≤ B := by
          refine le_trans ?_ hlo2'
          gcongr
        calc (R.entry (R.sylWord x'' * R.T a ^ (nx + m) * R.sylWord y'') k c : ℝ)
            ≤ (nx + m).natAbs * α * β + capTheta a * α * β := h1.trans (by linarith)
          _ = (nx + m).natAbs * (α * β) + capTheta a * (α * β) := by ring
          _ ≤ nx.natAbs * (α * β) + m.natAbs * (α * β) + capTheta a * (α * β) := by
              nlinarith [mul_nonneg hα hβ]
          _ = (nx.natAbs + m.natAbs + capTheta a) * (α * β) := by ring
          _ ≤ capTheta b * (((nx.natAbs - 1) * doublePlaneCount a b) *
                ((m.natAbs - 1) * doublePlaneCount a b)) * (α * β) :=
              mul_le_mul_of_nonneg_right hnum (mul_nonneg hα hβ)
          _ = capTheta b * (((nx.natAbs - 1) * doublePlaneCount a b * α) *
                ((m.natAbs - 1) * doublePlaneCount a b * β)) := by ring
          _ ≤ capTheta b * (A * B) := by
              gcongr
              · exact mul_nonneg (mul_nonneg (by linarith) (by positivity)) hβ
          _ = capTheta b * A * B := by ring
    · -- Case A: the cut is between syllables at different letters
      have hxb' : ¬ EndsAt (x'' ++ [(a, nx)]) b' := by
        rw [endsAt_append_singleton]; exact hab'
      have hcone := R.cone_thetaThree hxlong k b b'
        (by rw [endsAt_append_singleton]; exact hab.symm)
        (Ne.symm hb'b)
      set A := (R.entry (R.sylWord (x'' ++ [(a, nx)])) k b : ℝ)
      set X' := (R.entry (R.sylWord (x'' ++ [(a, nx)])) k b' : ℝ)
      have hA0 : 0 ≤ A := by positivity
      have hprod : R.sylWord (x'' ++ [(a, nx)]) * R.sylWord ((b', m) :: y'') =
          R.sylWord (x'' ++ [(a, nx)]) * R.T b' ^ m * R.sylWord y'' := by
        rw [sylWord_cons', mul_assoc]
      rw [hprod]
      by_cases hex : y'' = [] ∧ c = b'
      · obtain ⟨rfl, rfl⟩ := hex
        simp only [HomTwistSystem.sylWord_nil, mul_one, entry_mul_zpow_col]
        have hyc : R.entry (R.sylWord [(c, m)]) b c = doublePlaneCount b c := by
          rw [HomTwistSystem.sylWord_singleton]
          have := R.entry_mul_zpow_col 1 c m b
          rwa [one_mul, entry_one] at this
        rw [hyc]
        have h2 := thetaThree_le_capTheta b c
        have : (0 : ℝ) ≤ doublePlaneCount b c * A := by positivity
        nlinarith
      · set Z := (R.entry (R.sylWord y'') b' c : ℝ)
        have hZ : 0 ≤ Z := by positivity
        have h1 := R.entry_run_le (R.sylWord (x'' ++ [(a, nx)])) (R.sylWord y'') b' m k c
        have hIH := ih (x'' ++ [(a, nx)]) y'' (by simp; omega) b' k c hxlong hy'' hxb' hy''b'
        have hlo := R.entry_cons_ge_theta m hy'' hy''b' hex hb'b
        have hnum := caseA_num hb'b hm'
        have hp : (0 : ℝ) ≤ doublePlaneCount b b' := by positivity
        rw [doublePlaneCount_symm b' b] at hlo
        have hΘ := capTheta_nonneg b'
        have hX' : 0 ≤ X' := by positivity
        calc (R.entry (R.sylWord (x'' ++ [(a, nx)]) * R.T b' ^ m * R.sylWord y'') k c : ℝ)
            ≤ m.natAbs * X' * Z + capTheta b' * X' * Z := h1.trans (by linarith)
          _ = (m.natAbs + capTheta b') * (X' * Z) := by ring
          _ ≤ (m.natAbs + capTheta b') * ((thetaThree b b' * doublePlaneCount b b' * A) * Z) := by
              gcongr
          _ = (thetaThree b b' * (m.natAbs + capTheta b')) * (doublePlaneCount b b' * A * Z) := by
              ring
          _ ≤ (capTheta b * (m.natAbs - thetaThree b' b)) * (doublePlaneCount b b' * A * Z) :=
              mul_le_mul_of_nonneg_right hnum (by positivity)
          _ = capTheta b * A * ((m.natAbs - thetaThree b' b) * doublePlaneCount b b' * Z) := by
              ring
          _ ≤ capTheta b * A * R.entry (R.sylWord ((b', m) :: y'')) b c := by
              gcongr
              exact mul_nonneg (capTheta_nonneg b) hA0

/-! ### The law for long syllables -/

/-- `σ_b - 2 = Σ_{c ≠ b} p_{bc}`: `9, 6, 9`. -/
def sigmaTwo (b : Fin 3) : ℕ := ∑ c, if c = b then 0 else doublePlaneCount b c

lemma sigmaTwo_eq : (fun b => (sigmaTwo b : ℝ)) = ![9, 6, 9] := by
  funext b
  fin_cases b <;> simp [sigmaTwo, doublePlaneCount, Fin.sum_univ_three]

lemma rowMass_eq_colMass_inv (b : Fin 3) (g : G) : R.rowMass b g = R.colMass b g⁻¹ := by
  unfold RunTwistSystem.rowMass RunTwistSystem.colMass
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [inv_inv, entry_inv]

lemma rowSum_eq_colSum_inv (b : Fin 3) (g : G) : R.rowSum b g = R.colSum b g⁻¹ := by
  unfold rowSum colSum
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [entry_inv]

lemma centreNorm_inv (g : G) : R.centreNorm g⁻¹ = R.centreNorm g := by
  unfold RunTwistSystem.centreNorm
  simp_rw [entry_inv]
  exact Finset.sum_comm

lemma rowMass_one (b : Fin 3) : R.rowMass b 1 = sigmaTwo b := by
  rw [rowMass_eq_colMass_inv, inv_one, colMass_one, sigmaTwo]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [doublePlaneCount_symm]

/-- `H(y) ≤ τ_b R_b(y)` for a word `y` with syllables of at least three letters that does not start
at `b`. -/
lemma centreNorm_le_tau_rowSum {y : List (Fin 3 × ℤ)} (hy : IsLong 3 y) {b : Fin 3}
    (hb : ¬ StartsAt y b) :
    (R.centreNorm (R.sylWord y) : ℝ) ≤ tau thetaThree b * R.rowSum b (R.sylWord y) := by
  have h := R.centreNorm_le_tau_colSum (R.cone_thetaThree ((isLong_inv 3 y).2 hy))
    (b := b) (by rwa [endsAt_inv])
  rwa [HomTwistSystem.sylWord_inv, centreNorm_inv, ← rowSum_eq_colSum_inv] at h

/-- `μ^b(y) ≥ (3/4) R_b(y)` for a reduced word `y` that does not start at `b`. -/
lemma rowSum_le_rowMass {y : List (Fin 3 × ℤ)} (hy : IsReduced y) {b : Fin 3}
    (hb : ¬ StartsAt y b) :
    3 * (R.rowSum b (R.sylWord y) : ℝ) ≤ 4 * R.rowMass b (R.sylWord y) := by
  have h := R.colSum_le_colMass ((isReduced_inv y).2 hy) (b := b) (by rwa [endsAt_inv])
  rwa [HomTwistSystem.sylWord_inv, ← rowSum_eq_colSum_inv, ← rowMass_eq_colMass_inv] at h

/-- **A run at the end.** `H(x T_b^N) ≤ H(x) + |N| (σ_b - 2) C_b(x)`. -/
lemma centreNorm_mul_zpow_le (x : G) (b : Fin 3) (N : ℤ) :
    (R.centreNorm (x * R.T b ^ N) : ℝ) ≤
      R.centreNorm x + N.natAbs * sigmaTwo b * R.colSum b x := by
  have h := R.abs_centreNorm_run_sub_le x 1 b N
  rw [R.c_eq, mul_one, mul_one, R.rowMass_one] at h
  rw [← Nat.cast_mul, ← Nat.cast_mul] at h
  generalize R.centreNorm (x * R.T b ^ N) = V at h ⊢
  generalize hP : N.natAbs * (R.colMass b x * sigmaTwo b) = P at h
  have h2 : V ≤ P + R.centreNorm x := by
    rw [abs_le] at h
    omega
  have h3 := (Nat.cast_le (α := ℝ)).2 h2
  rw [← hP] at h3
  simp only [Nat.cast_add, Nat.cast_mul] at h3
  have h4 : (R.colMass b x : ℝ) ≤ R.colSum b x := by exact_mod_cast R.colMass_le_colSum b x
  have h5 : (0 : ℝ) ≤ N.natAbs * sigmaTwo b := by positivity
  nlinarith

/-- **A run at the start.** `H(T_b^N y) ≤ H(y) + |N| (σ_b - 2) R_b(y)`. -/
lemma centreNorm_zpow_mul_le (y : G) (b : Fin 3) (N : ℤ) :
    (R.centreNorm (R.T b ^ N * y) : ℝ) ≤
      R.centreNorm y + N.natAbs * sigmaTwo b * R.rowSum b y := by
  have h := R.centreNorm_mul_zpow_le y⁻¹ b (-N)
  have e : y⁻¹ * R.T b ^ (-N) = (R.T b ^ N * y)⁻¹ := by rw [mul_inv_rev, zpow_neg]
  rwa [e, centreNorm_inv, centreNorm_inv, ← rowSum_eq_colSum_inv, Int.natAbs_neg] at h

/-- **The run in the middle**, from below. For words `x`, `y` with syllables of at least three
letters, `x` not ending and `y` not starting at `b`, and `|m| ≥ 3`:
`H(x T_b^m y) ≥ (|m| - Θ_b) μ_b(x) μ^b(y)`. -/
theorem centreNorm_run_ge {x y : List (Fin 3 × ℤ)} (hx : IsLong 3 x) (hy : IsLong 3 y)
    {b : Fin 3} (hxb : ¬ EndsAt x b) (hyb : ¬ StartsAt y b) (m : ℤ) :
    ((m.natAbs : ℝ) - capTheta b) * R.colMass b (R.sylWord x) * R.rowMass b (R.sylWord y) ≤
      R.centreNorm (R.sylWord x * R.T b ^ m * R.sylWord y) := by
  unfold RunTwistSystem.colMass RunTwistSystem.rowMass RunTwistSystem.centreNorm
  push_cast
  rw [mul_assoc, Finset.sum_mul_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun k _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun c _ => ?_
  by_cases hk : R.IsShift ((R.sylWord x)⁻¹ • R.S k) b
  · simp only [hk, ↓reduceIte, zero_mul, mul_zero]
    positivity
  by_cases hc : R.IsShift (R.sylWord y • R.S c) b
  · simp only [hc, ↓reduceIte, mul_zero]
    positivity
  simp only [hk, hc, ↓reduceIte]
  have h1 := R.entry_run_ge (R.sylWord x) (R.sylWord y) b m k c hk hc
  have h2 := R.entry_mul_le x y b k c hx hy hxb hyb
  nlinarith

lemma between_num (b : Fin 3) {t : ℝ} (ht : 3 ≤ t) :
    tau thetaThree b * (tau thetaThree b + t * sigmaTwo b) ≤ 331 * (3 / 4 * (t - capTheta b)) := by
  have hs := congrFun sigmaTwo_eq b
  rw [hs, tau_thetaThree]
  fin_cases b <;> simp [capTheta] <;> nlinarith

lemma inside_num (b : Fin 3) {u : ℝ} (hu : 2 ≤ u) :
    (tau thetaThree b + 1 * sigmaTwo b) * (tau thetaThree b + u * sigmaTwo b) ≤
      331 * (9 / 16 * (1 + u - capTheta b)) := by
  have hs := congrFun sigmaTwo_eq b
  rw [hs, tau_thetaThree]
  fin_cases b <;> simp [capTheta] <;> nlinarith

/-- **The law for long syllables, at a cut between two syllables.** Let `x T_b^m y` be a word whose
syllables all have at least three letters, with `x ≠ 1` not ending and `y` not starting at `b`.
Then `H(g₁) H(g₂) ≤ 331 H(g₁ g₂)` for `g₁ = x` and `g₂ = T_b^m y`. -/
theorem law_between_syllables {x y : List (Fin 3 × ℤ)} (hx : IsLong 3 x) (hy : IsLong 3 y)
    {b : Fin 3} (hxb : ¬ EndsAt x b) (hyb : ¬ StartsAt y b) (hx0 : x ≠ []) {m : ℤ}
    (hm : 3 ≤ m.natAbs) :
    (R.centreNorm (R.sylWord x) : ℝ) * R.centreNorm (R.sylWord ((b, m) :: y)) ≤
      331 * R.centreNorm (R.sylWord x * R.sylWord ((b, m) :: y)) := by
  have hm' : (3 : ℝ) ≤ m.natAbs := by exact_mod_cast hm
  set C := (R.colSum b (R.sylWord x) : ℝ)
  set Rr := (R.rowSum b (R.sylWord y) : ℝ)
  have hC : 0 ≤ C := by positivity
  have hR : 0 ≤ Rr := by positivity
  have h1 := R.centreNorm_le_tau_colSum (R.cone_thetaThree hx) hxb
  have h2 : (R.centreNorm (R.sylWord ((b, m) :: y)) : ℝ) ≤
      (tau thetaThree b + m.natAbs * sigmaTwo b) * Rr := by
    have := R.centreNorm_zpow_mul_le (R.sylWord y) b m
    have := R.centreNorm_le_tau_rowSum hy hyb
    rw [sylWord_cons']
    nlinarith
  have hμ : (R.colMass b (R.sylWord x) : ℝ) = C := by
    rw [R.colMass_eq_colSum hx.1 hxb hx0]
  have hρ := R.rowSum_le_rowMass hy.1 hyb
  have h3 := R.centreNorm_run_ge hx hy hxb hyb m
  have hΘ : 0 ≤ (m.natAbs : ℝ) - capTheta b := by
    linarith [capTheta_le b]
  have hprod : R.sylWord x * R.sylWord ((b, m) :: y) = R.sylWord x * R.T b ^ m * R.sylWord y := by
    rw [sylWord_cons', mul_assoc]
  rw [hprod]
  have hnum := between_num b hm'
  have hτ : 0 ≤ tau thetaThree b := by
    rw [tau_thetaThree]; fin_cases b <;> simp <;> norm_num
  have hH1 : (0 : ℝ) ≤ R.centreNorm (R.sylWord x) := by positivity
  calc (R.centreNorm (R.sylWord x) : ℝ) * R.centreNorm (R.sylWord ((b, m) :: y))
      ≤ (tau thetaThree b * C) * ((tau thetaThree b + m.natAbs * sigmaTwo b) * Rr) :=
        mul_le_mul h1 h2 (by positivity) (by positivity)
    _ = (tau thetaThree b * (tau thetaThree b + m.natAbs * sigmaTwo b)) * (C * Rr) := by ring
    _ ≤ (331 * (3 / 4 * (m.natAbs - capTheta b))) * (C * Rr) :=
        mul_le_mul_of_nonneg_right hnum (by positivity)
    _ = 331 * (((m.natAbs : ℝ) - capTheta b) * C * (3 / 4 * Rr)) := by ring
    _ ≤ 331 * (((m.natAbs : ℝ) - capTheta b) * C * R.rowMass b (R.sylWord y)) := by
        gcongr; linarith
    _ ≤ 331 * R.centreNorm (R.sylWord x * R.T b ^ m * R.sylWord y) := by
        rw [← hμ]; gcongr

/-- **The law for long syllables, one letter inside a syllable.** Let `x T_b^{n₁ + n₂} y` be a word
whose syllables all have at least three letters, with `x` not ending and `y` not starting at `b`,
`n₁ n₂ > 0` and `|n₁| = 1` or `|n₂| = 1`. Then `H(g₁) H(g₂) ≤ 331 H(g₁ g₂)` for
`g₁ = x T_b^{n₁}` and `g₂ = T_b^{n₂} y`. -/
theorem law_one_letter_inside {x y : List (Fin 3 × ℤ)} (hx : IsLong 3 x) (hy : IsLong 3 y)
    {b : Fin 3} (hxb : ¬ EndsAt x b) (hyb : ¬ StartsAt y b) {n₁ n₂ : ℤ} (h12 : 0 < n₁ * n₂)
    (hone : n₁.natAbs = 1 ∨ n₂.natAbs = 1) (hm : 3 ≤ (n₁ + n₂).natAbs) :
    (R.centreNorm (R.sylWord (x ++ [(b, n₁)])) : ℝ) * R.centreNorm (R.sylWord ((b, n₂) :: y)) ≤
      331 * R.centreNorm (R.sylWord (x ++ [(b, n₁)]) * R.sylWord ((b, n₂) :: y)) := by
  have habs : (n₁ + n₂).natAbs = n₁.natAbs + n₂.natAbs := by
    rcases pos_and_pos_or_neg_and_neg_of_mul_pos h12 with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega
  set t₁ := (n₁.natAbs : ℝ)
  set t₂ := (n₂.natAbs : ℝ)
  have ht : ((n₁ + n₂).natAbs : ℝ) = t₁ + t₂ := by rw [habs]; push_cast; rfl
  have hm' : (3 : ℝ) ≤ t₁ + t₂ := by rw [← ht]; exact_mod_cast hm
  set C := (R.colSum b (R.sylWord x) : ℝ)
  set Rr := (R.rowSum b (R.sylWord y) : ℝ)
  have hC : 0 ≤ C := by positivity
  have hR : 0 ≤ Rr := by positivity
  have hs : (0 : ℝ) ≤ sigmaTwo b := by positivity
  have h1 : (R.centreNorm (R.sylWord (x ++ [(b, n₁)])) : ℝ) ≤
      (tau thetaThree b + t₁ * sigmaTwo b) * C := by
    have := R.centreNorm_mul_zpow_le (R.sylWord x) b n₁
    have := R.centreNorm_le_tau_colSum (R.cone_thetaThree hx) hxb
    rw [sylWord_append_singleton]
    nlinarith
  have h2 : (R.centreNorm (R.sylWord ((b, n₂) :: y)) : ℝ) ≤
      (tau thetaThree b + t₂ * sigmaTwo b) * Rr := by
    have := R.centreNorm_zpow_mul_le (R.sylWord y) b n₂
    have := R.centreNorm_le_tau_rowSum hy hyb
    rw [sylWord_cons']
    nlinarith
  have hμ := R.colSum_le_colMass hx.1 hxb
  have hρ := R.rowSum_le_rowMass hy.1 hyb
  have h3 := R.centreNorm_run_ge hx hy hxb hyb (n₁ + n₂)
  rw [ht] at h3
  have hΘ : 0 ≤ t₁ + t₂ - capTheta b := by
    linarith [capTheta_le b]
  have hprod : R.sylWord (x ++ [(b, n₁)]) * R.sylWord ((b, n₂) :: y) =
      R.sylWord x * R.T b ^ (n₁ + n₂) * R.sylWord y := by
    rw [sylWord_append_singleton, sylWord_cons', zpow_add]; group
  rw [hprod]
  have hnum : (tau thetaThree b + t₁ * sigmaTwo b) * (tau thetaThree b + t₂ * sigmaTwo b) ≤
      331 * (9 / 16 * (t₁ + t₂ - capTheta b)) := by
    rcases hone with h | h
    · have e : t₁ = 1 := by simp only [t₁, h, Nat.cast_one]
      rw [e]
      have := inside_num b (u := t₂) (by linarith)
      linarith
    · have e : t₂ = 1 := by simp only [t₂, h, Nat.cast_one]
      rw [e]
      have := inside_num b (u := t₁) (by linarith)
      nlinarith
  have hτ : 0 ≤ tau thetaThree b := by
    rw [tau_thetaThree]; fin_cases b <;> simp <;> norm_num
  have hcm : (0 : ℝ) ≤ R.colMass b (R.sylWord x) := by positivity
  calc (R.centreNorm (R.sylWord (x ++ [(b, n₁)])) : ℝ) * R.centreNorm (R.sylWord ((b, n₂) :: y))
      ≤ ((tau thetaThree b + t₁ * sigmaTwo b) * C) * ((tau thetaThree b + t₂ * sigmaTwo b) * Rr) :=
        mul_le_mul h1 h2 (by positivity) (by positivity)
    _ = ((tau thetaThree b + t₁ * sigmaTwo b) * (tau thetaThree b + t₂ * sigmaTwo b)) *
          (C * Rr) := by
        ring
    _ ≤ (331 * (9 / 16 * (t₁ + t₂ - capTheta b))) * (C * Rr) :=
        mul_le_mul_of_nonneg_right hnum (by positivity)
    _ = 331 * ((t₁ + t₂ - capTheta b) * (3 / 4 * C) * (3 / 4 * Rr)) := by ring
    _ ≤ 331 * ((t₁ + t₂ - capTheta b) * R.colMass b (R.sylWord x) * R.rowMass b (R.sylWord y)) := by
        gcongr
        · linarith
        · linarith
    _ ≤ 331 * R.centreNorm (R.sylWord x * R.T b ^ (n₁ + n₂) * R.sylWord y) := by
        gcongr

end DoublePlaneRunSystem
