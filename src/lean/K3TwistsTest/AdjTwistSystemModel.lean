/-
Copyright (c) 2026 Chris Dare. All rights reserved.
Released under the MIT license.
-/
import K3Twists.GroupTheory.GroupAction.TwistSystem.Adjoint
import K3Twists.Combinatorics.Quiver.Kronecker.RealRoots

/-!
# Twist systems over a monoid: two models from exceptional objects

In the derived category of the `g`-Kronecker quiver the exceptional objects are, up to shift, a
sequence `E_n`, `n ∈ ℤ`, in which consecutive objects form exceptional pairs. Their total Hom
counts are `h(E_n, E_m) = |u_{m-n+1}|`, with `u` the Chebyshev sequence `u₀ = 0`, `u₁ = 1`,
`u_{k+1} = g u_k - u_{k-1}` (`Quiver.Kronecker.u`). The twist along `E_a` sends `E_b` into the
orthogonal `⟨E_{a-1}⟩` and its left adjoint, the dual twist, sends `E_c` into `⟨E_{a+1}⟩`; on
classes, `T_{E_a} E_b = E_{a-1}^{⊕|u_{b-a}|}` and `T'_{E_a} E_c = E_{a+1}^{⊕|u_{a-c}|}`, up to
shift. For `g = 2` this is `D^b(ℙ¹)` with `E_n = 𝒪(n)`.

This file takes these formulas as a formal model, `kroneckerModel g A`, on the set `ℕ × ℤ` of
pairs `(m, n)` standing for `E_n^{⊕m}`, with a letter for each centre `E_{A i}`. The model
satisfies every axiom of `AdjTwistSystem₀` with `c_U = 1`, the lower bound (L) with `c_L = 1`
and positivity: (U) and (L) are the two triangle inequalities for the addition formula
`u_{x+1} u_{y+1} - u_x u_y = u_{x+y+1}` (`u_add_one_mul`). The identification of the model with
objects of the derived category is not formalized; the model is a consistency check of the
axioms.

* **Directed connectivity cannot be weakened to an undirected diameter.** For the exceptional
  pair `E₀, E₁` and `g ≥ 1`, `P_q = g` for every `q`, so `η = 0` (`pairModel_maxCount`,
  `pairModel_homExponent`), and every hypothesis of the exponent theorem but directed
  connectivity holds (`pairModel_not_directedConnected`), with both centres joined by an edge
  `h(E₀, E₁) = g ≥ 1`. For `g ≥ 5` the lower certificate with `d = 1` would give
  `η ≥ log(g/4)/2 > 0` (`pairModel_not_lower_certificate`).
* **A positive exponent from exceptional objects.** On `ℙ¹` with centres `𝒪` and `𝒪(2)`,
  `P_{2N} ≥ 4 · 3^N` and `P_q² ≤ 36 · 3^q`, and the exponent is `η = ½ log 3`
  (`lineModel_homExponent`).

Built by `lake test`.
-/

namespace K3TwistsTest.AdjTwistSystemModel

open Quiver.Kronecker Filter Topology Real

noncomputable section

/-! ### The model -/

/-- The **addition formula** `u_{x+1} u_{y+1} - u_x u_y = u_{x+y+1}`. -/
lemma u_add_one_mul (g x y : ℤ) :
    u g (x + 1) * u g (y + 1) - u g x * u g y = u g (x + y + 1) := by
  have h := det_R g (-(x + 1)) y
  simp only [det2, R] at h
  rw [show -(x + 1) + 1 = -x by ring, u_neg, u_neg, show y - -(x + 1) = x + y + 1 by ring] at h
  linarith

/-- (U) for the counts of the model: `|u_x| |u_y| ≤ |u_{x+y+1}| + |u_{x+1}| |u_{y+1}|`. -/
lemma natAbs_u_upper (g x y : ℤ) :
    (u g y).natAbs * (u g x).natAbs ≤
      (u g (x + y + 1)).natAbs + (u g (x + 1)).natAbs * (u g (y + 1)).natAbs := by
  rw [← u_add_one_mul, ← Int.natAbs_mul, ← Int.natAbs_mul, mul_comm (u g y)]
  have := Int.natAbs_sub_le (u g (x + 1) * u g (y + 1)) (u g (x + 1) * u g (y + 1) - u g x * u g y)
  rw [sub_sub_cancel] at this
  omega

/-- (L) for the counts of the model: `|u_{x+1}| |u_{y+1}| ≤ |u_{x+y+1}| + |u_y| |u_x|`. -/
lemma natAbs_u_lower (g x y : ℤ) :
    (u g (x + 1)).natAbs * (u g (y + 1)).natAbs ≤
      (u g (x + y + 1)).natAbs + (u g y).natAbs * (u g x).natAbs := by
  rw [← u_add_one_mul, ← Int.natAbs_mul, ← Int.natAbs_mul, mul_comm (u g y)]
  have := Int.natAbs_add_le (u g (x + 1) * u g (y + 1) - u g x * u g y) (u g x * u g y)
  rw [sub_add_cancel] at this
  omega

/-- The count `h((m, n), (m', n')) = m m' |u_{n'-n+1}|` of `E_n^{⊕m}` and `E_{n'}^{⊕m'}`. -/
def kH (g : ℤ) (U V : ℕ × ℤ) : ℕ := U.1 * V.1 * (u g (V.2 - U.2 + 1)).natAbs

/-- The twist along `E_a`: `E_b^{⊕m} ↦ E_{a-1}^{⊕m|u_{b-a}|}`. -/
def kT (g a : ℤ) : Function.End (ℕ × ℤ) := fun V => (V.1 * (u g (V.2 - a)).natAbs, a - 1)

/-- The dual twist along `E_a`: `E_c^{⊕m} ↦ E_{a+1}^{⊕m|u_{a-c}|}`. -/
def kAdj (g a : ℤ) (U : ℕ × ℤ) : ℕ × ℤ := (U.1 * (u g (a - U.2)).natAbs, a + 1)

lemma kH_kT (g a : ℤ) (U V : ℕ × ℤ) :
    kH g U (kT g a • V) = U.1 * V.1 * ((u g (V.2 - a)).natAbs * (u g (a - U.2)).natAbs) := by
  simp only [kH, kT, Function.End.smul_def]
  rw [show a - 1 - U.2 + 1 = a - U.2 by ring]
  ring

/-- **The `g`-Kronecker model**, with centres `E_{A i}` and their twists as letters. -/
def kroneckerModel {ι : Type*} (g : ℤ) (A : ι → ℤ) :
    AdjTwistSystem₀ (Function.End (ℕ × ℤ)) (ℕ × ℤ) ι ι where
  S i := (1, A i)
  T i := kT g (A i)
  c i := i
  h := kH g
  adj i := kAdj g (A i)
  h_adj i U V := by
    rw [kH_kT]
    simp only [kH, kAdj]
    rw [show V.2 - (A i + 1) + 1 = V.2 - A i by ring]
    ring
  cU := 1
  cU_nonneg := zero_le_one
  upper i U V := by
    rw [kH_kT, one_mul]
    simp only [kH]
    have key := natAbs_u_upper g (A i - U.2) (V.2 - A i)
    rw [show A i - U.2 + (V.2 - A i) + 1 = V.2 - U.2 + 1 by ring,
      show A i - U.2 + 1 = A i - U.2 + 1 by ring] at key
    have : U.1 * V.1 * ((u g (V.2 - A i)).natAbs * (u g (A i - U.2)).natAbs) ≤
        U.1 * V.1 * (u g (V.2 - U.2 + 1)).natAbs +
          U.1 * 1 * (u g (A i - U.2 + 1)).natAbs *
            (1 * V.1 * (u g (V.2 - A i + 1)).natAbs) := by
      calc _ ≤ U.1 * V.1 * ((u g (V.2 - U.2 + 1)).natAbs +
              (u g (A i - U.2 + 1)).natAbs * (u g (V.2 - A i + 1)).natAbs) :=
            Nat.mul_le_mul_left _ key
        _ = _ := by ring
    exact_mod_cast this

variable {ι : Type*} (g : ℤ) (A : ι → ℤ)

theorem kroneckerModel_lowerBound : (kroneckerModel g A).LowerBound 1 := fun i U Y => by
  simp only [kroneckerModel, one_mul]
  rw [kH_kT]
  simp only [kH]
  have key := natAbs_u_lower g (A i - U.2) (Y.2 - A i)
  rw [show A i - U.2 + (Y.2 - A i) + 1 = Y.2 - U.2 + 1 by ring] at key
  have : U.1 * 1 * (u g (A i - U.2 + 1)).natAbs * (1 * Y.1 * (u g (Y.2 - A i + 1)).natAbs) ≤
      U.1 * Y.1 * (u g (Y.2 - U.2 + 1)).natAbs +
        U.1 * Y.1 * ((u g (Y.2 - A i)).natAbs * (u g (A i - U.2)).natAbs) := by
    calc _ = U.1 * Y.1 * ((u g (A i - U.2 + 1)).natAbs * (u g (Y.2 - A i + 1)).natAbs) := by
          ring
      _ ≤ U.1 * Y.1 * ((u g (Y.2 - U.2 + 1)).natAbs +
            (u g (Y.2 - A i)).natAbs * (u g (A i - U.2)).natAbs) :=
          Nat.mul_le_mul_left _ key
      _ = _ := by ring
  exact_mod_cast this

theorem kroneckerModel_isPositive : (kroneckerModel g A).IsPositive := fun i => by
  simp [kroneckerModel, kH]

/-! ### The exceptional pair: directed connectivity is needed -/

/-- The exceptional pair `E₀` (`false`), `E₁` (`true`) of the `g`-Kronecker quiver. -/
def pairModel (g : ℕ) := kroneckerModel (g : ℤ) fun b : Bool => if b then 1 else 0

/-- The states reached from the pair: `E₁`, `E_{-1}^{⊕m}` with `m ≤ 1`, and `E₀^{⊕m}` with
`m ≤ g`. -/
def PairInv (g : ℕ) (V : ℕ × ℤ) : Prop :=
  (V.2 = 1 ∧ V.1 = 1) ∨ (V.2 = -1 ∧ V.1 ≤ 1) ∨ (V.2 = 0 ∧ V.1 ≤ g)

lemma pairInv_word {g : ℕ} (hg : 1 ≤ g) (j : Bool) (w : List Bool) :
    PairInv g ((pairModel g).word w • (pairModel g).S j) := by
  induction w with
  | nil =>
    cases j
    · exact Or.inr (Or.inr ⟨rfl, by simpa [pairModel, kroneckerModel] using hg⟩)
    · exact Or.inl ⟨rfl, rfl⟩
  | cons a w ih =>
    rw [AdjTwistSystem₀.word_cons, mul_smul]
    generalize (pairModel g).word w • (pairModel g).S j = V at ih
    obtain ⟨m, b⟩ := V
    simp only [PairInv] at ih ⊢
    rcases ih with ⟨rfl, rfl⟩ | ⟨rfl, hm⟩ | ⟨rfl, hm⟩
    · cases a <;> simp [pairModel, kroneckerModel, kT]
    · obtain rfl | rfl : m = 0 ∨ m = 1 := by omega
      all_goals cases a <;> simp [pairModel, kroneckerModel, kT, u_neg]
    · cases a
      · simp [pairModel, kroneckerModel, kT]
      · simp [pairModel, kroneckerModel, kT, u_neg]
        omega

lemma pairModel_h_le {g : ℕ} (hg : 1 ≤ g) (i j : Bool) (w : List Bool) :
    (pairModel g).h ((pairModel g).S i) ((pairModel g).word w • (pairModel g).S j) ≤ g := by
  have hinv := pairInv_word hg j w
  generalize (pairModel g).word w • (pairModel g).S j = V at hinv
  obtain ⟨m, b⟩ := V
  simp only [PairInv] at hinv
  rcases hinv with ⟨rfl, rfl⟩ | ⟨rfl, hm⟩ | ⟨rfl, hm⟩ <;> cases i <;>
    simp [pairModel, kroneckerModel, kH, u_neg] <;> omega

/-- **`P_q = g` for every `q`.** -/
theorem pairModel_maxCount {g : ℕ} (hg : 1 ≤ g) (q : ℕ) : (pairModel g).maxCount q = g := by
  refine le_antisymm ?_ ?_
  · obtain ⟨i, j, w, -, h⟩ := (pairModel g).exists_maxCount_eq q
    rw [h]
    exact pairModel_h_le hg i j w
  · have := (pairModel g).le_maxCount (q := q) false true [] (Nat.zero_le _)
    simpa [pairModel, kroneckerModel, kH] using this

/-- **`η = 0`** for the exceptional pair. -/
theorem pairModel_homExponent {g : ℕ} (hg : 1 ≤ g) : (pairModel g).homExponent = 0 := by
  unfold AdjTwistSystem₀.homExponent
  simp_rw [pairModel_maxCount hg]
  exact (tendsto_const_div_atTop_nhds_zero_nat _).limUnder_eq

theorem pairModel_lowerBound (g : ℕ) : (pairModel g).LowerBound 1 :=
  kroneckerModel_lowerBound _ _

theorem pairModel_isPositive (g : ℕ) : (pairModel g).IsPositive :=
  kroneckerModel_isPositive _ _

/-- The centres are joined by an edge: `h(E₀, E₁) = g ≥ 1`. -/
theorem pairModel_one_le_h {g : ℕ} (hg : 1 ≤ g) :
    1 ≤ (pairModel g).h ((pairModel g).S false) ((pairModel g).S true) := by
  simpa [pairModel, kroneckerModel, kH] using hg

/-- **The pair is not directedly connected**: `h(E₁, E₀) = 0`, so no chain leads from the centre
`E₁` to the centre `E₀`. -/
theorem pairModel_not_directedConnected (g d : ℕ) : ¬ (pairModel g).DirectedConnected d := by
  intro h
  obtain ⟨a, as, ha, hlast, -, hchain⟩ := h false true
  simp only [pairModel, kroneckerModel] at ha hlast hchain
  subst ha
  have key : ∀ l : List Bool, List.IsChain (fun a b : Bool =>
      1 ≤ kH (g : ℤ) (1, if a then 1 else 0) (1, if b then 1 else 0)) (true :: l) →
      (true :: l).getLast (List.cons_ne_nil _ _) = true := by
    intro l
    induction l with
    | nil => simp
    | cons b l ih =>
      intro hc
      rw [List.isChain_cons_cons] at hc
      cases b
      · simp [kH] at hc
      · rw [List.getLast_cons]
        exact ih hc.2
  rw [key as hchain] at hlast
  simp at hlast

/-- **The lower certificate fails without directed connectivity.** For `g ≥ 5`, the inequality
`log(P_q / 2^{d+1})/(q + d + 1) ≤ η` of the exponent theorem, with `d = 1` (the undirected
diameter of the pair) and `q = 0`, is false: it would give `η ≥ log(g/4)/2 > 0`. -/
theorem pairModel_not_lower_certificate {g : ℕ} (hg : 5 ≤ g) :
    ¬ log ((pairModel g).maxCount 0 / (2 * 1) ^ (1 + 1)) / (((0 : ℕ) : ℝ) + (1 + 1 : ℕ)) ≤
      (pairModel g).homExponent := by
  rw [pairModel_homExponent (by omega), pairModel_maxCount (by omega)]
  have hg' : (5 : ℝ) ≤ g := by exact_mod_cast hg
  have : 0 < log ((g : ℝ) / (2 * 1) ^ (1 + 1)) :=
    log_pos (by rw [lt_div_iff₀ (by norm_num)]; norm_num; linarith)
  push Not
  positivity

/-! ### `𝒪` and `𝒪(2)` on `ℙ¹`: `η = ½ log 3` -/

/-- The centres `𝒪` (`false`) and `𝒪(2)` (`true`) on `ℙ¹`, the case `g = 2`. -/
def lineModel := kroneckerModel 2 fun b : Bool => if b then 2 else 0

theorem lineModel_directedConnected : lineModel.DirectedConnected 1 := fun i j =>
  ⟨j, [i], rfl, rfl, le_rfl, by
    cases i <;> cases j <;> simp [lineModel, kroneckerModel, kH, u_two_eq]⟩

/-- The weight `ψ` of a reached state: one letter multiplies `m² ψ(n)` by at most `3`. -/
def psi : ℤ → ℕ
  | -1 => 3
  | 0 => 2
  | 1 => 1
  | 2 => 4
  | _ => 0

lemma lineModel_step (a : Bool) (V : ℕ × ℤ) (hV : V.2 ∈ ({-1, 0, 1, 2} : Finset ℤ)) :
    (lineModel.T a • V).2 ∈ ({-1, 0, 1, 2} : Finset ℤ) ∧
      (lineModel.T a • V).1 ^ 2 * psi (lineModel.T a • V).2 ≤ 3 * (V.1 ^ 2 * psi V.2) := by
  obtain ⟨m, b⟩ := V
  simp only [Finset.mem_insert, Finset.mem_singleton] at hV
  rcases hV with rfl | rfl | rfl | rfl <;> cases a <;>
    simp [lineModel, kroneckerModel, kT, u_two_eq, psi] <;> nlinarith [sq_nonneg m]

lemma lineModel_word (j : Bool) (w : List Bool) :
    (lineModel.word w • lineModel.S j).2 ∈ ({-1, 0, 1, 2} : Finset ℤ) ∧
      (lineModel.word w • lineModel.S j).1 ^ 2 * psi (lineModel.word w • lineModel.S j).2 ≤
        4 * 3 ^ w.length := by
  induction w with
  | nil => cases j <;> simp [lineModel, kroneckerModel, psi]
  | cons a w ih =>
    rw [AdjTwistSystem₀.word_cons, mul_smul]
    obtain ⟨h1, h2⟩ := lineModel_step a _ ih.1
    refine ⟨h1, h2.trans ?_⟩
    rw [List.length_cons, pow_succ 3 w.length]
    have := Nat.mul_le_mul_left 3 ih.2
    linarith

/-- **The upper bound** `P_q² ≤ 36 · 3^q`. -/
theorem lineModel_maxCount_sq_le (q : ℕ) : lineModel.maxCount q ^ 2 ≤ 36 * 3 ^ q := by
  obtain ⟨i, j, w, hw, h⟩ := lineModel.exists_maxCount_eq q
  rw [h]
  obtain ⟨h1, h2⟩ := lineModel_word j w
  generalize lineModel.word w • lineModel.S j = V at h1 h2
  obtain ⟨m, b⟩ := V
  have h3 : 3 ^ w.length ≤ 3 ^ q := Nat.pow_le_pow_right (by norm_num) hw
  simp only [Finset.mem_insert, Finset.mem_singleton] at h1
  simp only [lineModel, kroneckerModel, kH, u_two_eq]
  rcases h1 with rfl | rfl | rfl | rfl <;> cases i <;> simp [psi] at h2 ⊢ <;> nlinarith

/-- The word `(T_{𝒪(2)} T_𝒪)^N`. -/
def lineWord (N : ℕ) : List Bool := (List.replicate N [true, false]).flatten

lemma lineWord_smul (N : ℕ) :
    lineModel.word (lineWord (N + 1)) • lineModel.S true = (2 * 3 ^ (N + 1), 1) := by
  induction N with
  | zero =>
    simp [lineWord, AdjTwistSystem₀.word_cons, mul_smul, lineModel, kroneckerModel, kT, u_two_eq]
  | succ N ih =>
    have e : lineWord (N + 1 + 1) = [true, false] ++ lineWord (N + 1) := by
      simp [lineWord, List.replicate_succ]
    rw [e, AdjTwistSystem₀.word_append, mul_smul, ih]
    simp [AdjTwistSystem₀.word_cons, mul_smul, lineModel, kroneckerModel, kT, u_two_eq]
    ring

/-- **The lower bound** `P_{2N} ≥ 4 · 3^N` for `N ≥ 1`. -/
theorem lineModel_le_maxCount (N : ℕ) : 4 * 3 ^ (N + 1) ≤ lineModel.maxCount (2 * (N + 1)) := by
  have := lineModel.le_maxCount (q := 2 * (N + 1)) false true (lineWord (N + 1))
    (by simp [lineWord]; ring_nf; rfl)
  have h2 : lineModel.h (lineModel.S false) (2 * 3 ^ (N + 1), 1) = 4 * 3 ^ (N + 1) := by
    simp [lineModel, kroneckerModel, kH]
    ring
  rwa [lineWord_smul, h2] at this

/-- **`η = ½ log 3`** for the centres `𝒪`, `𝒪(2)` on `ℙ¹`. -/
theorem lineModel_homExponent : lineModel.homExponent = log 3 / 2 := by
  have hlim := lineModel.tendsto_homExponent (cL := 1) (by norm_num)
    (kroneckerModel_lowerBound _ _) (kroneckerModel_isPositive _ _) lineModel_directedConnected
  have hP : ∀ q, (1 : ℝ) ≤ lineModel.maxCount q := fun q => by
    exact_mod_cast lineModel.one_le_maxCount (kroneckerModel_isPositive _ _) q
  refine le_antisymm ?_ ?_
  · -- `log P_N / N ≤ log 36 / (2N) + ½ log 3`
    have hR : Tendsto (fun N : ℕ => log 36 / 2 / N + log 3 / 2) atTop (𝓝 (0 + log 3 / 2)) :=
      (tendsto_const_div_atTop_nhds_zero_nat _).add tendsto_const_nhds
    rw [zero_add] at hR
    refine le_of_tendsto_of_tendsto hlim hR ?_
    filter_upwards [eventually_gt_atTop 0] with N hN
    have hN' : (0 : ℝ) < N := by exact_mod_cast hN
    have hsq : ((lineModel.maxCount N : ℝ)) ^ 2 ≤ 36 * 3 ^ N := by
      exact_mod_cast lineModel_maxCount_sq_le N
    have hlog : 2 * log (lineModel.maxCount N : ℝ) ≤ log 36 + N * log 3 := by
      have := log_le_log (by have := hP N; positivity) hsq
      rw [log_pow, log_mul (by norm_num) (by positivity), log_pow] at this
      push_cast at this
      linarith
    rw [div_le_iff₀ hN']
    have : log 36 / 2 / N * N = log 36 / 2 := by field_simp
    nlinarith
  · -- along `2(N + 1)`, `log P / (2(N + 1)) ≥ ½ log 3`
    have hsub : Tendsto (fun N : ℕ => log (lineModel.maxCount (2 * (N + 1))) /
        ((2 * (N + 1) : ℕ) : ℝ)) atTop (𝓝 lineModel.homExponent) :=
      hlim.comp (tendsto_atTop_atTop.2 fun b => ⟨b, fun N hN => by omega⟩)
    refine ge_of_tendsto hsub (Eventually.of_forall fun N => ?_)
    have h1 : ((4 * 3 ^ (N + 1) : ℕ) : ℝ) ≤ lineModel.maxCount (2 * (N + 1)) := by
      exact_mod_cast lineModel_le_maxCount N
    have h2 : (N + 1) * log 3 ≤ log (lineModel.maxCount (2 * (N + 1)) : ℝ) := by
      have h3 : (3 : ℝ) ^ (N + 1) ≤ lineModel.maxCount (2 * (N + 1)) := by
        refine le_trans ?_ h1
        push_cast
        nlinarith [pow_pos (by norm_num : (0 : ℝ) < 3) (N + 1)]
      have := log_le_log (by positivity) h3
      rw [log_pow] at this
      push_cast at this
      linarith
    have hpos : (0 : ℝ) < ((2 * (N + 1) : ℕ) : ℝ) := by positivity
    rw [le_div_iff₀ hpos]
    push_cast
    nlinarith

end

end K3TwistsTest.AdjTwistSystemModel
