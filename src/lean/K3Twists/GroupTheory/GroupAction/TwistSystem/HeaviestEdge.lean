/-
Copyright (c) 2026 Chris Dare. All rights reserved.
Released under the MIT license.
-/
import K3Twists.GroupTheory.GroupAction.TwistSystem.Bipartite
import K3Twists.GroupTheory.GroupAction.TwistSystem.TightSeed
import Mathlib.Algebra.FreeMonoid.Basic
import Mathlib.NumberTheory.Real.GoldenRatio

/-!
# `e^η = ρ_s` on a heaviest edge with letters of both signs

Let `H` be a twist system whose centres form a bipartite configuration with counts at most `s`
between distinct centres, so that `e^η ≤ ρ_s = (s + √(s² + 4))/2`
(`HomTwistSystem.exp_homExponent_le_of_bipartite`). This file proves the equality when some edge
`S_i, S_j` carries a letter `T_a` at `S_i` and a letter `T_b` at `S_j` that act on parity-graded
classes as `T_{S_i}` and `T_{S_j}⁻¹`.

The input is `HomTwistSystem₀.HeaviestEdgeHypotheses`: a class `[Y] ∈ ℝ²` of the objects of the
orbit of `S_i` under the two letters, in the basis `[S_i]`, `[S_j]`, with

* `[S_i] = e_0`;
* `[T_a Y] = E_0(1) [Y]` and `[T_b Y] = E_1(-1) [Y]`, the signed letters
  (`Matrix.signedLetter`) of the parity-graded form `K = [[0, -s], [s, 0]]` (`edgeForm`), that is
  the unipotent pair `U_s = [[1, s], [0, 1]]`, `V_s = [[1, 0], [s, 1]]`;
* `|(K [Y])_k| ≤ h(S_k, Y)`: the parity-signed Euler pairing with a centre is bounded by the
  count.

Through the sign rule (`Matrix.signRule_letter`) the signed letters are the count letters of the
coupling `[[0, s], [s, 0]]` with the sign diagonal `1`, so the orbit is a count cocycle on the words
in the two letters with a tight seed, and `HomTwistSystem₀.gelfandRadius_countWord_le_exp` bounds
`η` from below by the rate `ρ(U_s V_s)^{1/2} = ρ_s` of the word `T_a T_b`.

## Real objects

The fields `cls_smul_left`, `cls_smul_right` and `abs_pairing_le` have no geometric instance in the
library. They need a 2-Calabi–Yau triangulated category with spherical twist functors, in which two
stable spheres of one phase have a formal `Ext`-algebra, and an auxiliary parity grading of that
algebra, which has no published proof. The library has neither. The model-level instance is the
skew lattice twist system of `K3TwistsTest/HeaviestEdgeModel.lean`, where the skew form plays the
role of the parity-graded Euler form.

## Main definitions

* `HomTwistSystem₀.edgeForm s`, `HomTwistSystem₀.edgeCoupling s`: the parity-graded form and the
  coupling of an edge of multiplicity `s`;
* `HomTwistSystem₀.pairOrbit H i a b`: the objects `W S_i` for words `W` in `T_a`, `T_b`;
* `HomTwistSystem₀.HeaviestEdgeHypotheses`.

## Main results

* `HomTwistSystem₀.le_exp_homExponent_of_heaviestEdge`: `ρ_s ≤ e^η`, for every `s > 0`;
* `HomTwistSystem.exp_homExponent_eq_of_heaviestEdge`: **`e^η = ρ_s`** on a bipartite
  configuration with counts at most `s ≥ 1` and a heaviest edge with letters of both signs;
* `HomTwistSystem.exp_homExponent_eq_goldenRatio`: a simply laced bipartite configuration (every
  finite ADE diagram is a tree, hence bipartite) with such an edge has `e^η = (1 + √5)/2`;
* `HomTwistSystem.homExponent_eq_zero_of_subsingleton`: a single centre has `η = 0`, multiplier
  one.
-/

open Filter Topology Real Matrix
open scoped Matrix.Norms.Operator

namespace HomTwistSystem₀

variable {G Obj ι α : Type*} [Group G] [MulAction G Obj] (H : HomTwistSystem₀ G Obj ι α)

/-- The parity-graded form of an edge of multiplicity `s`, with rows `(0, -s)` and `(s, 0)`. -/
def edgeForm (s : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := !![0, -s; s, 0]

/-- The coupling of an edge of multiplicity `s`. -/
def edgeCoupling (s : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := !![0, s; s, 0]

/-- The signed letter `E_0(1)` of the edge form is `U_s = [[1, s], [0, 1]]`. -/
lemma signedLetter_edgeForm_zero (s : ℝ) : signedLetter (edgeForm s) 0 1 = !![1, s; 0, 1] := by
  ext a b
  fin_cases a <;> fin_cases b <;> simp [signedLetter_apply, edgeForm]

/-- The signed letter `E_1(-1)` of the edge form is `V_s = [[1, 0], [s, 1]]`. -/
lemma signedLetter_edgeForm_one (s : ℝ) : signedLetter (edgeForm s) 1 (-1) = !![1, 0; s, 1] := by
  ext a b
  fin_cases a <;> fin_cases b <;> simp [signedLetter_apply, edgeForm]

/-- The count letter `P_0(1)` of the edge coupling is `U_s`. -/
lemma countLetter_edgeCoupling_zero (s : ℝ) :
    countLetter (edgeCoupling s) 0 1 = !![1, s; 0, 1] := by
  ext a b
  fin_cases a <;> fin_cases b <;> simp [countLetter_apply, edgeCoupling]

/-- The count letter `P_1(-1)` of the edge coupling is `V_s`. -/
lemma countLetter_edgeCoupling_one (s : ℝ) :
    countLetter (edgeCoupling s) 1 (-1) = !![1, 0; s, 1] := by
  ext a b
  fin_cases a <;> fin_cases b <;> simp [countLetter_apply, edgeCoupling]

/-- **The sign rule on the edge** with the sign diagonal `1`: `E_0(1)` and `E_1(-1)` are the count
letters of the coupling. -/
lemma signRule_edge (s : ℝ) :
    diagonal (fun _ => (1 : ℝ)) * signedLetter (edgeForm s) 0 1 * diagonal (fun _ => 1) =
        countLetter (edgeCoupling s) 0 1 ∧
      diagonal (fun _ => (1 : ℝ)) * signedLetter (edgeForm s) 1 (-1) * diagonal (fun _ => 1) =
        countLetter (edgeCoupling s) 1 (-1) := by
  have hd : IsSign (fun _ : Fin 2 => (1 : ℝ)) := fun _ => Or.inl rfl
  refine ⟨(signRule_letter hd _ _ 0 1).2 fun b => ?_, (signRule_letter hd _ _ 1 (-1)).2 fun b => ?_⟩
  · fin_cases b <;> simp [edgeForm, edgeCoupling]
  · fin_cases b <;> simp [edgeForm, edgeCoupling]

/-- The letter of the pair: `true` for `a`, `false` for `b`. -/
def pairLetter (a b : α) (e : Bool) : α := cond e a b

/-- The orbit of `S_i` under the words in the two letters `T_a`, `T_b`. -/
def pairOrbit (i : ι) (a b : α) : Set Obj :=
  {Y | ∃ w : List Bool, Y = H.word (w.map (pairLetter a b)) • H.S i}

/-- **Heaviest-edge hypotheses** for an edge `S_i, S_j` of multiplicity `s`, a letter `T_a` at
`S_i` and a letter `T_b` at `S_j`: a class `[Y] ∈ ℝ²` of the objects of the orbit of `S_i` under
`T_a` and `T_b`, in the basis `[S_i]`, `[S_j]` of the parity-graded Grothendieck group of the full
subcategory of the two centres, on which `T_a` and `T_b` act as `T_{S_i}` and `T_{S_j}⁻¹`, and
whose parity-signed Euler pairings with the centres are bounded by the counts.

The intended instance: `S_i`, `S_j` are stable of one phase, so their `Ext`-algebra is formal
(Davison, arXiv:2106.07692, Proposition 7.8); an auxiliary parity grading of that algebra (the
`s` arrows from `S_i` to `S_j` even, their duals and the two degree-two classes odd) is respected
by the products, and Euler characteristic with the sign `(-1)^{degree + parity}` has rows
`(0, -s)`, `(s, 0)`. -/
structure HeaviestEdgeHypotheses (i j : ι) (a b : α) (s : ℝ) where
  /-- The parity-graded class of an object of the orbit, in the basis `[S_i]`, `[S_j]`. -/
  cls : Obj → Fin 2 → ℝ
  /-- `[S_i]` is the first basis vector. -/
  cls_centre : cls (H.S i) = Pi.single 0 1
  /-- `T_a` acts on classes as `T_{S_i}`, `[T_{S_i} Y] = [Y] - χ_p(S_i, Y) [S_i]`: the signed letter
  `E_0(1) = 1 - e_0 K_{0*}` of the parity-graded form `K`. The ungraded identity is the class of
  the twist triangle (Seidel–Thomas, arXiv:math/0001043); the parity-graded one uses the
  auxiliary parity grading, which **has no published proof and no human review**. -/
  cls_smul_left : ∀ Y ∈ H.pairOrbit i a b, cls (H.T a • Y) = signedLetter (edgeForm s) 0 1 *ᵥ cls Y
  /-- `T_b` acts on classes as `T_{S_j}⁻¹`, `[T_{S_j}⁻¹ Y] = [Y] + χ_p(S_j, Y) [S_j]`: the signed
  letter `E_1(-1) = 1 + e_1 K_{1*}`. It uses the auxiliary parity grading, which **has no
  published proof and no human review**. -/
  cls_smul_right : ∀ Y ∈ H.pairOrbit i a b,
    cls (H.T b • Y) = signedLetter (edgeForm s) 1 (-1) *ᵥ cls Y
  /-- The parity-signed Euler pairing `χ_p(S_k, Y) = (K [Y])_k` with the centre `S_i` (`k = 0`) or
  `S_j` (`k = 1`) is a signed sum of the dimensions of `Ext^*(S_k, Y)`, so it is at most the count
  in absolute value. It uses the auxiliary parity grading, which **has no published proof and no
  human review**. -/
  abs_pairing_le : ∀ Y ∈ H.pairOrbit i a b, ∀ k : Fin 2,
    |(edgeForm s *ᵥ cls Y) k| ≤ H.h (H.S (![i, j] k)) Y

namespace HeaviestEdgeHypotheses

variable {H} {i j : ι} {a b : α} {s : ℝ} (E : H.HeaviestEdgeHypotheses i j a b s)

include E in
/-- The edge has multiplicity at least `s`: `s ≤ h(S_j, S_i)`. -/
lemma le_h (hs : 0 ≤ s) : s ≤ H.h (H.S j) (H.S i) := by
  have h := E.abs_pairing_le (H.S i) ⟨[], by simp⟩ 1
  rw [E.cls_centre] at h
  simpa [edgeForm, abs_of_nonneg hs] using h

end HeaviestEdgeHypotheses

lemma word_smul_mem_pairOrbit (i : ι) (a b : α) (w : List Bool) :
    H.word (w.map (pairLetter a b)) • H.S i ∈ H.pairOrbit i a b := ⟨w, rfl⟩

variable [Fintype ι] [Fintype α] [Nonempty ι]

/-- **The tight lower bound `ρ_s ≤ e^η`.** Under the hypotheses of the exponent theorem, an edge
with heaviest-edge hypotheses of multiplicity `s > 0` has `ρ_s = (s + √(s² + 4))/2 ≤ e^η`: the
classes of the orbit of `S_i` are a count cocycle on the words in `T_a`, `T_b`, with the sign
diagonal `1` and the tight seed `T_b S_i` of class `(1, s)`, and the word `T_a T_b` has count
matrix `U_s V_s` of rate `ρ_s²`. -/
theorem le_exp_homExponent_of_heaviestEdge (hL : H.LowerBound) (hsph : H.IsSpherical) {d : ℕ}
    (hconn : H.DirectedConnected d) {i j : ι} {a b : α} {s : ℝ} (hs : 0 < s)
    (E : H.HeaviestEdgeHypotheses i j a b s) :
    (s + √(s ^ 2 + 4)) / 2 ≤ exp H.homExponent := by
  -- the orbit of `S_i`, indexed by the words in the two letters
  set f : FreeMonoid Bool → Obj := fun w =>
    H.word ((FreeMonoid.toList w).map (pairLetter a b)) • H.S i with hfdef
  have hmem : ∀ w, f w ∈ H.pairOrbit i a b := fun w => ⟨FreeMonoid.toList w, rfl⟩
  have hf : ∀ (e : Bool) (w : FreeMonoid Bool),
      f (FreeMonoid.of e • w) = H.T (pairLetter a b e) • f w := by
    intro e w
    simp only [hfdef, smul_eq_mul, FreeMonoid.toList_mul, FreeMonoid.toList_of,
      List.singleton_append, List.map_cons, word_cons, mul_smul]
  set P : Bool → Matrix (Fin 2) (Fin 2) ℝ := fun e =>
    cond e (countLetter (edgeCoupling s) 0 1) (countLetter (edgeCoupling s) 1 (-1)) with hPdef
  set Em : Bool → Matrix (Fin 2) (Fin 2) ℝ := fun e =>
    cond e (signedLetter (edgeForm s) 0 1) (signedLetter (edgeForm s) 1 (-1)) with hEdef
  have hsr := signRule_edge s
  have hone : diagonal (fun _ : Fin 2 => (1 : ℝ)) = 1 := diagonal_one
  have hEP : ∀ e, Em e = P e := by
    rintro (_ | _)
    · simpa [hEdef, hPdef, hone] using hsr.2
    · simpa [hEdef, hPdef, hone] using hsr.1
  have hP0 : ∀ e x y, 0 ≤ P e x y := by
    rintro (_ | _) x y <;> fin_cases x <;> fin_cases y <;>
      simp [hPdef, countLetter_apply, edgeCoupling, hs.le]
  have hcls : ∀ (e : Bool) (w : FreeMonoid Bool),
      E.cls (f (FreeMonoid.of e • w)) = Em e *ᵥ E.cls (f w) := by
    rintro (_ | _) w
    · rw [hf]; exact E.cls_smul_right _ (hmem w)
    · rw [hf]; exact E.cls_smul_left _ (hmem w)
  let C : CountCocycleHypotheses (FreeMonoid Bool) (FreeMonoid Bool) (Fin 2) Bool :=
    { T := FreeMonoid.of
      count := fun w k => |s * E.cls (f w) k|
      signed := fun w k => s * E.cls (f w) k
      P := P
      E := Em
      count_nonneg := fun _ _ => abs_nonneg _
      abs_signed_le := fun _ _ => le_rfl
      P_nonneg := hP0
      count_smul_le := fun e w k => by
        show |s * E.cls (f (FreeMonoid.of e • w)) k| ≤ (P e *ᵥ fun l => |s * E.cls (f w) l|) k
        rw [hcls, hEP]
        have : s * (P e *ᵥ E.cls (f w)) k = (P e *ᵥ fun l => s * E.cls (f w) l) k := by
          simp only [mulVec, dotProduct, Finset.mul_sum]
          exact Finset.sum_congr rfl fun l _ => by ring
        rw [this]
        simp only [mulVec, dotProduct]
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun l _ => ?_)
        rw [abs_mul, abs_of_nonneg (hP0 e k l)]
      signed_smul := fun e w => by
        funext k
        show s * E.cls (f (FreeMonoid.of e • w)) k = (Em e *ᵥ fun l => s * E.cls (f w) l) k
        rw [hcls]
        simp only [mulVec, dotProduct, Finset.mul_sum]
        exact Finset.sum_congr rfl fun l _ => by ring }
  -- the sign diagonal `1` is sign-coherent
  have hcoh : C.SignCoherent fun _ => 1 :=
    ⟨fun _ => Or.inl rfl, fun e => by
      show diagonal (fun _ => (1 : ℝ)) * Em e * diagonal (fun _ => 1) = P e
      rw [hone, one_mul, mul_one, hEP]⟩
  -- the seed `T_b S_i` has class `(1, s)`
  set Y₀ : FreeMonoid Bool := FreeMonoid.of false
  have hY₀cls : E.cls (f Y₀) = ![1, s] := by
    have h1 : f Y₀ = H.T b • H.S i := by
      simp [Y₀, hfdef, pairLetter, word_cons]
    rw [h1, E.cls_smul_right _ ⟨[], by simp⟩, E.cls_centre, signedLetter_edgeForm_one]
    ext k
    fin_cases k <;> simp [mulVec, dotProduct, Fin.sum_univ_two]
  have hY₀ : C.IsTight (fun _ => 1) Y₀ := by
    funext k
    show s * E.cls (f Y₀) k = 1 * |s * E.cls (f Y₀) k|
    rw [hY₀cls, one_mul]
    fin_cases k <;> simp [abs_of_pos hs]
  have hm : 0 < min s (s * s) := lt_min hs (mul_pos hs hs)
  have hcnt : ∀ k, C.count Y₀ k = ![s, s * s] k := by
    intro k
    show |s * E.cls (f Y₀) k| = _
    rw [hY₀cls]
    fin_cases k <;> simp [abs_of_pos hs]
  have hc : ∀ k, min s (s * s) ≤ C.count Y₀ k := by
    intro k
    rw [hcnt]
    fin_cases k
    · exact min_le_left _ _
    · exact min_le_right _ _
  -- detection: `|s x| ≤ h(S_j, Y)` and `|s y| ≤ h(S_i, Y)`
  have hcmp : ∀ (w : FreeMonoid Bool) (k : Fin 2),
      |C.signed w k| ≤ H.h (H.S (![j, i] k)) (f w) := by
    intro w k
    show |s * E.cls (f w) k| ≤ _
    have h0 := E.abs_pairing_le _ (hmem w) 0
    have h1 := E.abs_pairing_le _ (hmem w) 1
    simp only [edgeForm, mulVec, dotProduct, Fin.sum_univ_two] at h0 h1
    fin_cases k
    · simpa using h1
    · simpa [abs_mul, abs_neg] using h0
  have hfY₀ : f Y₀ = H.word [b] • H.S i := by simp [Y₀, hfdef, pairLetter]
  have hbound := H.gelfandRadius_countWord_le_exp hL hsph hconn C f (pairLetter a b)
    (fun e w => hf e w) ![j, i] hcmp hcoh hY₀ hm hc [b] i hfY₀ [true, false]
  -- the count matrix of `T_a T_b` is `U_s V_s`, of rate `ρ_s²`
  have hword : C.countWord [true, false] = thurstonA 1 s * thurstonB 1 s := by
    show (List.map P [true, false]).prod = _
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, hPdef,
      Bool.cond_true, Bool.cond_false, countLetter_edgeCoupling_zero,
      countLetter_edgeCoupling_one, thurstonA, thurstonB, one_mul]
  set ρ := (s + √(s ^ 2 + 4)) / 2 with hρdef
  have hsq : √(s ^ 2 + 4) ^ 2 = s ^ 2 + 4 := Real.sq_sqrt (by positivity)
  have hρ1 : 1 < ρ := by
    have : 2 ≤ √(s ^ 2 + 4) := by
      rw [show (2 : ℝ) = √(2 ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
      exact Real.sqrt_le_sqrt (by nlinarith)
    rw [hρdef]; linarith
  have hρsq : ρ ^ 2 = s * ρ + 1 := by rw [hρdef]; nlinarith [hsq]
  have hρ0 : 0 < ρ := by linarith
  have hinv : (ρ ^ 2)⁻¹ = (ρ - s) ^ 2 := by
    have h1 : ρ * (ρ - s) = 1 := by nlinarith [hρsq]
    rw [← inv_pow, inv_eq_of_mul_eq_one_right h1]
  have hrate : gelfandRadius (thurstonA 1 s * thurstonB 1 s) = ρ ^ 2 :=
    gelfandRadius_thurston (by nlinarith) (by rw [hinv]; nlinarith [hρsq])
  rw [hword, hrate] at hbound
  have h2 : ρ ^ 2 ≤ exp H.homExponent ^ 2 := by
    rw [← exp_nat_mul]
    simpa using hbound
  exact (pow_le_pow_iff_left₀ hρ0.le (exp_pos _).le two_ne_zero).1 h2

end HomTwistSystem₀

namespace HomTwistSystem

variable {G Obj ι α : Type*} [Group G] [MulAction G Obj] (H : HomTwistSystem G Obj ι α)
variable [Fintype ι] [Fintype α]

/-- **`e^η = ρ_s` on a heaviest edge with letters of both signs.** Under the hypotheses of the
exponent theorem, a twist system on a bipartite configuration of centres with counts at most
`s ≥ 1` between distinct centres, and an edge `S_i, S_j` whose letters `T_a`, `T_b` act on
parity-graded classes as `T_{S_i}`, `T_{S_j}⁻¹` (`HomTwistSystem₀.HeaviestEdgeHypotheses`), has
`e^η = ρ_s = (s + √(s² + 4))/2`. The upper bound is
`HomTwistSystem.exp_homExponent_le_of_bipartite`, the lower bound
`HomTwistSystem₀.le_exp_homExponent_of_heaviestEdge`. -/
theorem exp_homExponent_eq_of_heaviestEdge [DecidableEq ι] [Nonempty ι] (hL : H.LowerBound)
    (hsph : H.IsSpherical) {d : ℕ} (hconn : H.DirectedConnected d) (p : ι → Bool)
    (hbip : ∀ i k, i ≠ k → p i = p k → H.h (H.S i) (H.S k) = 0) {s : ℝ} (hs : 1 ≤ s)
    (hle : ∀ i k, i ≠ k → (H.h (H.S i) (H.S k) : ℝ) ≤ s) {i j : ι} {a b : α}
    (E : H.HeaviestEdgeHypotheses i j a b s) :
    exp H.homExponent = (s + √(s ^ 2 + 4)) / 2 :=
  le_antisymm (H.exp_homExponent_le_of_bipartite hL hsph hconn p hbip hs hle)
    (H.le_exp_homExponent_of_heaviestEdge hL hsph hconn (by linarith) E)

/-- **The ADE corollary.** A simply laced bipartite configuration of centres (counts at most one
between distinct centres; every finite ADE diagram is a tree, hence bipartite) with an edge whose
letters act on parity-graded classes as `T_{S_i}`, `T_{S_j}⁻¹` has `e^η = (1 + √5)/2`, at every
valence. -/
theorem exp_homExponent_eq_goldenRatio [DecidableEq ι] [Nonempty ι] (hL : H.LowerBound)
    (hsph : H.IsSpherical) {d : ℕ} (hconn : H.DirectedConnected d) (p : ι → Bool)
    (hbip : ∀ i k, i ≠ k → p i = p k → H.h (H.S i) (H.S k) = 0)
    (hle : ∀ i k, i ≠ k → H.h (H.S i) (H.S k) ≤ 1) {i j : ι} {a b : α}
    (E : H.HeaviestEdgeHypotheses i j a b 1) :
    exp H.homExponent = goldenRatio := by
  rw [H.exp_homExponent_eq_of_heaviestEdge hL hsph hconn p hbip le_rfl
    (fun i k hik => by exact_mod_cast hle i k hik) E, goldenRatio]
  norm_num

omit [Fintype ι] [Fintype α] in
/-- With a single centre, every word fixes the counts from the centre:
`h(U, W S) = h(U, S)`. -/
lemma h_word_centre_of_subsingleton [Subsingleton ι] (w : List α) (k : ι) (U : Obj) :
    H.h U (H.word w • H.S k) = H.h U (H.S k) := by
  induction w generalizing U with
  | nil => simp
  | cons a w ih =>
    rw [HomTwistSystem₀.word_cons, mul_smul, ← H.h_inv_smul, ih, H.h_inv_smul,
      Subsingleton.elim k (H.c a), H.h_twist_centre]

/-- **A single vertex has multiplier one.** With one centre, `P_q = P_0` for every `q`, so
`η = 0` and `e^η = 1`. -/
theorem homExponent_eq_zero_of_subsingleton [Subsingleton ι] : H.homExponent = 0 := by
  have hconst : ∀ q, H.maxCount q = H.maxCount 0 := fun q => by
    refine le_antisymm (Finset.sup_le fun x _ => ?_) (H.maxCount_mono (Nat.zero_le q))
    have := H.le_maxCount (q := 0) x.1 x.2.1 [] le_rfl
    simp only [HomTwistSystem₀.word_nil, one_smul] at this
    simpa [HomTwistSystem₀.wordOf, H.h_word_centre_of_subsingleton] using this
  have hlim : Tendsto (fun N : ℕ => log (H.maxCount N) / N) atTop (𝓝 0) := by
    simp_rw [hconst]
    exact tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  rw [HomTwistSystem₀.homExponent, hlim.limUnder_eq]

end HomTwistSystem
