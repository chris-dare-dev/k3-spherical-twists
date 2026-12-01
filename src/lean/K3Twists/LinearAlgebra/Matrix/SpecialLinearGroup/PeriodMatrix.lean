/-
Copyright (c) 2026 Chris Dare. All rights reserved.
Released under the MIT license.
-/
import K3Twists.Analysis.Matrix.SLTwoRate
import K3Twists.GroupTheory.FreeGroup.ShiftNumber
import K3Twists.LinearAlgebra.Matrix.SpecialLinearGroup.QTwistCountRep

/-!
# The matrix of one period of a two-twist word

On the wall where two spherical objects `S₁`, `S₂` with `n = dim Ext*(S₁, S₂)` have one phase,
the layers of an object of the subcategory they generate form a pair `t = (t₁, t₂)` of Laurent
polynomials in `q`, `q` marking the shift. A letter `h = T_i^{±1}` acts on the layers by the matrix

  `X_{T₁^{±1}}(ε) = [[ε, n], [0, 1]]`, `X_{T₂^{±1}}(ε) = [[1, 0], [n, ε]]` (`Matrix.layerMatrix`),

where `ε` depends on `h` and on the letter `g` that acted just before it
(`Matrix.layerEps`): `ε = -1` if `g` and `h` lie in different classes, `ε = q⁻¹` if they lie in one
class and `h` is a twist, and `ε = q` if they lie in one class and `h` is an inverse twist. The
classes are those of `FreeGroup.letterSide`. That this rule gives the layers of the images of
`S₁`, `S₂` is a statement about the category (the layer recursion of the wall); here the matrices
are the model.

For a cyclically reduced word `u` the **matrix of one period** `M_u(q)` (`Matrix.periodMatrix`) is
the product of the matrices of its letters, each with its cyclic predecessor. This file proves:

* `Matrix.det_periodMatrix`: `det M_u(q) = q^{c⁺(u) - c⁻(u)}`, over any commutative ring with `q` a
  unit, for every word (the number of changes of class around a cyclic word is even);
* `Matrix.periodMatrix_mul_eq`, `Matrix.periodMatrix_eq_conj`: over a field with a fourth root `r`
  of `q`, `M_u(q) P = ±q^{τ(u)} P ψ_q(u)` for an invertible diagonal `P`, where
  `q^{τ} = (r²)^{c⁺ - c⁻}` and `ψ_q = Matrix.qTwistCountRep (r²)`: `M_u(q)` is conjugate to
  `±q^{τ(u)} ψ_q(u)`;
* `Matrix.gelfandRadius_periodMatrix`: for real `q > 0` and `|tr ψ_q(u)| > 2`, the Gelfand radius
  of `M_u(q)` is `q^{τ(u)} · sl2Rate |tr ψ_q(u)|`, with `τ` the shifting number.

The proof of the conjugacy needs no bookkeeping of runs of one class: for every pair of letters
that do not cancel, `X_h(ε(h, g)) E(g) = c(h, g) E(h) ψ_q(h)` with `E` depending only on the class
of a letter (`diag(r, r⁻¹)` or `diag(r⁻¹, -r)`) and `c(h, g) = ±(r²)^{e(h, g)}`, `e` the
contribution of the pair to `c⁺ - c⁻` (`Matrix.layerMatrix_mul_classDiag`). The product over a
cyclic word telescopes.

## References

* Y.-W. Fan, S. Filip, *Asymptotic shifting numbers in triangulated categories*, Adv. Math. 428
  (2023) (the shifting numbers of an autoequivalence).
-/

open FreeGroup

namespace Matrix

variable {R : Type*} [CommRing R]

/-! ### The letter matrices and the matrix of one period -/

/-- The matrix `X_h(ε)` of a letter `h`: `[[ε, n], [0, 1]]` for `T₁^{±1}`, `[[1, 0], [n, ε]]` for
`T₂^{±1}`. -/
def layerMatrix (n ε : R) (x : Fin 2 × Bool) : Matrix (Fin 2) (Fin 2) R :=
  if x.1 = 0 then !![ε, n; 0, 1] else !![1, 0; n, ε]

/-- The parameter `ε(h, g)` for the letter `h` acting just after `g`: `-1` for two classes, `q⁻¹`
for one class and a twist `h`, `q` for one class and an inverse twist `h`. -/
def layerEps (q : Rˣ) (x y : Fin 2 × Bool) : R :=
  if letterSide x = letterSide y then (if x.2 then ((q⁻¹ : Rˣ) : R) else q) else -1

/-- The product `X_{l_m}(ε(l_m, l_{m-1})) ⋯ X_{l_1}(ε(l_1, b))` over a word `l_m ⋯ l_1`, written
as `toWord` writes it (the left letter acts later), with `b` taken as the predecessor of the letter
that acts first. -/
def layerChain (q : Rˣ) (n : R) : List (Fin 2 × Bool) → Fin 2 × Bool → Matrix (Fin 2) (Fin 2) R
  | [], _ => 1
  | [x], b => layerMatrix n (layerEps q x b) x
  | x :: y :: L, b => layerMatrix n (layerEps q x y) x * layerChain q n (y :: L) b

/-- **The matrix of one period** `M_u(q)` of a cyclic word: each letter with its cyclic
predecessor. -/
def periodMatrix (q : Rˣ) (n : R) : List (Fin 2 × Bool) → Matrix (Fin 2) (Fin 2) R
  | [] => 1
  | x :: L => layerChain q n (x :: L) x

@[simp] lemma layerChain_singleton (q : Rˣ) (n : R) (x b : Fin 2 × Bool) :
    layerChain q n [x] b = layerMatrix n (layerEps q x b) x := rfl

lemma layerChain_cons_cons (q : Rˣ) (n : R) (x y : Fin 2 × Bool) (L : List (Fin 2 × Bool))
    (b : Fin 2 × Bool) :
    layerChain q n (x :: y :: L) b = layerMatrix n (layerEps q x y) x * layerChain q n (y :: L) b :=
  rfl

/-- The chain of a concatenation: the first part takes the first letter of the second part as the
predecessor of its first-acting letter. -/
theorem layerChain_append (q : Rˣ) (n : R) (x : Fin 2 × Bool) (L₁ : List (Fin 2 × Bool))
    (y : Fin 2 × Bool) (L₂ : List (Fin 2 × Bool)) (b : Fin 2 × Bool) :
    layerChain q n (x :: L₁ ++ y :: L₂) b =
      layerChain q n (x :: L₁) y * layerChain q n (y :: L₂) b := by
  induction L₁ generalizing x with
  | nil => rfl
  | cons z L₁ ih =>
    rw [List.cons_append, List.cons_append, layerChain_cons_cons, ← List.cons_append, ih,
      layerChain_cons_cons, Matrix.mul_assoc]

lemma det_layerMatrix (n ε : R) (x : Fin 2 × Bool) : (layerMatrix n ε x).det = ε := by
  unfold layerMatrix
  split_ifs <;> simp [det_fin_two]

/-! ### The determinant -/

/-- `1` on a pair of two classes. -/
def classChange (x y : Fin 2 × Bool) : ℤ := if letterSide x = letterSide y then 0 else 1

/-- `ε(h, g) = (-1)^{[two classes]} q^{e(h, g)}` with `e` the contribution to `c⁺ - c⁻`. -/
lemma layerEps_eq (q : Rˣ) (x y : Fin 2 × Bool) :
    layerEps q x y =
      (((-1 : Rˣ) ^ classChange x y * q ^ (cPlusSign x y - cMinusSign x y) : Rˣ) : R) := by
  rcases x with ⟨i, u⟩
  rcases y with ⟨j, v⟩
  fin_cases i <;> fin_cases j <;> cases u <;> cases v <;>
    simp [layerEps, classChange, cPlusSign, cMinusSign, letterSide]

/-- The determinant of a chain: the product of the `ε` of its pairs. -/
theorem det_layerChain (q : Rˣ) (n : R) (x : Fin 2 × Bool) (L : List (Fin 2 × Bool))
    (b : Fin 2 × Bool) :
    (layerChain q n (x :: L) b).det =
      (((-1 : Rˣ) ^ wordPairSum classChange (x :: L ++ [b]) *
        q ^ wordPairSum (fun x y ↦ cPlusSign x y - cMinusSign x y) (x :: L ++ [b]) : Rˣ) : R) := by
  induction L generalizing x with
  | nil => simp [det_layerMatrix, layerEps_eq]
  | cons y L ih =>
    rw [layerChain_cons_cons, det_mul, det_layerMatrix, ih, layerEps_eq, ← Units.val_mul]
    congr 1
    simp only [List.cons_append, wordPairSum_cons_cons]
    rw [_root_.zpow_add, _root_.zpow_add, mul_mul_mul_comm]

lemma classChange_eq : ∀ x y : Fin 2 × Bool, classChange x y =
    ((if letterSide x then 1 else 0) - (if letterSide y then 1 else 0)) +
      2 * (if letterSide x = false ∧ letterSide y = true then 1 else 0) := by
  decide

/-- The number of changes of class around a cyclic word is even. -/
lemma even_cyclicPairSum_classChange (L : List (Fin 2 × Bool)) :
    Even (cyclicPairSum classChange L) := by
  have h := cyclicPairSum_add (fun x y ↦ (if letterSide x then (1 : ℤ) else 0) -
    (if letterSide y then 1 else 0))
    (fun x y ↦ 2 * (if letterSide x = false ∧ letterSide y = true then 1 else 0)) L
  rw [cyclicPairSum_sub_eq_zero, zero_add] at h
  have hc : cyclicPairSum classChange L = cyclicPairSum (fun x y ↦
      ((if letterSide x then (1 : ℤ) else 0) - (if letterSide y then 1 else 0)) +
      2 * (if letterSide x = false ∧ letterSide y = true then 1 else 0)) L := by
    congr 1
    funext x y
    exact classChange_eq x y
  rw [hc, h]
  refine ⟨cyclicPairSum (fun x y ↦ if letterSide x = false ∧ letterSide y = true then 1 else 0) L,
    ?_⟩
  have h2 := cyclicPairSum_add (fun x y ↦ if letterSide x = false ∧ letterSide y = true then
    (1 : ℤ) else 0) (fun x y ↦ if letterSide x = false ∧ letterSide y = true then 1 else 0) L
  rw [← h2]
  congr 1
  funext x y
  ring

lemma wordPairSum_append_singleton (F : Fin 2 × Bool → Fin 2 × Bool → ℤ) (x : Fin 2 × Bool)
    (L : List (Fin 2 × Bool)) : wordPairSum F (x :: L ++ [x]) = cyclicPairSum F (x :: L) := by
  rw [wordPairSum_append, cyclicPairSum]
  simp

/-- **`det M_u(q) = q^{c⁺(u) - c⁻(u)}`**, for every word, over any commutative ring. -/
theorem det_periodMatrix (q : Rˣ) (n : R) (L : List (Fin 2 × Bool)) :
    (periodMatrix q n L).det = ((q ^ (cPlus L - cMinus L) : Rˣ) : R) := by
  rcases L with _ | ⟨x, L⟩
  · simp [periodMatrix, cPlus, cMinus, cyclicPairSum]
  rw [periodMatrix, det_layerChain, wordPairSum_append_singleton, wordPairSum_append_singleton,
    cyclicPairSum_sub]
  rw [(even_cyclicPairSum_classChange (x :: L)).neg_one_zpow, one_mul, cPlus, cMinus]

/-! ### The letter matrices of `ψ_q` -/

/-- The matrix `ψ_s(h)` of a letter: `ψ_s(T₁^{±1})`, `ψ_s(T₂^{±1})`. -/
def qLetter (s : Rˣ) (n : R) (x : Fin 2 × Bool) : Matrix (Fin 2) (Fin 2) R :=
  match x with
  | (0, true) => !![((s⁻¹ : Rˣ) : R), n; 0, s]
  | (0, false) => !![(s : R), -n; 0, ((s⁻¹ : Rˣ) : R)]
  | (1, true) => !![(s : R), 0; -n, ((s⁻¹ : Rˣ) : R)]
  | (1, false) => !![((s⁻¹ : Rˣ) : R), 0; n, s]

/-- `ψ_s` of a word is the product of the letter matrices. -/
theorem coe_qTwistCountRep_mk (s : Rˣ) (n : R) (L : List (Fin 2 × Bool)) :
    (qTwistCountRep s n (mk L) : Matrix (Fin 2) (Fin 2) R) = (L.map (qLetter s n)).prod := by
  rw [qTwistCountRep, lift_mk]
  induction L with
  | nil => simp
  | cons x L ih =>
    rw [List.map_cons, List.prod_cons, SpecialLinearGroup.coe_mul, ih, List.map_cons,
      List.prod_cons]
    congr 1
    rcases x with ⟨i, u⟩
    fin_cases i <;> cases u <;>
      simp [qLetter, SpecialLinearGroup.coe_inv, adjugate_fin_two]

/-! ### The conjugacy over a field with a fourth root of `q` -/

section Field

variable {K : Type*} [Field K]

/-- The diagonal matrix of the class of a letter: `diag(r, r⁻¹)` on `T₁`, `T₂⁻¹` and
`diag(r⁻¹, -r)` on `T₂`, `T₁⁻¹`. -/
def classDiag (r : K) (x : Fin 2 × Bool) : Matrix (Fin 2) (Fin 2) K :=
  if letterSide x then !![r, 0; 0, r⁻¹] else !![r⁻¹, 0; 0, -r]

/-- The inverse of `classDiag`. -/
def classDiagInv (r : K) (x : Fin 2 × Bool) : Matrix (Fin 2) (Fin 2) K :=
  if letterSide x then !![r⁻¹, 0; 0, r] else !![r, 0; 0, -r⁻¹]

lemma classDiag_mul_classDiagInv {r : K} (hr : r ≠ 0) (x : Fin 2 × Bool) :
    classDiag r x * classDiagInv r x = 1 := by
  unfold classDiag classDiagInv
  split_ifs <;> ext i j <;> fin_cases i <;> fin_cases j <;> simp [hr]

lemma classDiagInv_mul_classDiag {r : K} (hr : r ≠ 0) (x : Fin 2 × Bool) :
    classDiagInv r x * classDiag r x = 1 := by
  unfold classDiag classDiagInv
  split_ifs <;> ext i j <;> fin_cases i <;> fin_cases j <;> simp [hr]

/-- `1` on a pair of two classes whose later letter is `T₁^{±1}`: the sign of the pair. -/
def pairSignExp (x y : Fin 2 × Bool) : ℤ :=
  if letterSide x ≠ letterSide y ∧ x.1 = 0 then 1 else 0

/-- **One letter.** For letters `h`, `g` that do not cancel,
`X_h(ε(h, g)) E(g) = (-1)^{σ(h, g)} (r²)^{e(h, g)} E(h) ψ_{r²}(h)` with `q = r⁴`. -/
theorem layerMatrix_mul_classDiag {r : K} (hr : r ≠ 0) (n : K) :
    ∀ x y : Fin 2 × Bool, (x.1 = y.1 → x.2 = y.2) →
      layerMatrix n (layerEps (Units.mk0 (r ^ 4) (pow_ne_zero 4 hr)) x y) x * classDiag r y =
        ((-1 : K) ^ pairSignExp x y * (r ^ 2) ^ (cPlusSign x y - cMinusSign x y)) •
          (classDiag r x * qLetter (Units.mk0 (r ^ 2) (pow_ne_zero 2 hr)) n x) := by
  rintro ⟨i, u⟩ ⟨j, v⟩ h
  fin_cases i <;> fin_cases j <;> cases u <;> cases v <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, true_implies,
      Bool.false_eq_true, imp_false, not_true_eq_false, reduceCtorEq] at h <;>
    ext a b <;> fin_cases a <;> fin_cases b <;>
    simp [layerMatrix, layerEps, letterSide, classDiag, qLetter, pairSignExp, cPlusSign,
      cMinusSign, Matrix.mul_apply, Fin.sum_univ_two] <;>
    field_simp

/-- **The chain of a word.** For a reduced word `x :: L` followed by `b`,
`X ⋯ X · E(b) = c · E(x) ψ_{r²}(x :: L)` with `c = (-1)^{∑σ} (r²)^{∑e}` over the pairs. -/
theorem layerChain_mul_classDiag {r : K} (hr : r ≠ 0) (n : K) (x : Fin 2 × Bool)
    (L : List (Fin 2 × Bool)) (b : Fin 2 × Bool) (hL : FreeGroup.IsReduced (x :: L ++ [b])) :
    layerChain (Units.mk0 (r ^ 4) (pow_ne_zero 4 hr)) n (x :: L) b * classDiag r b =
      ((-1 : K) ^ wordPairSum pairSignExp (x :: L ++ [b]) *
        (r ^ 2) ^ wordPairSum (fun x y ↦ cPlusSign x y - cMinusSign x y) (x :: L ++ [b])) •
        (classDiag r x *
          (qTwistCountRep (Units.mk0 (r ^ 2) (pow_ne_zero 2 hr)) n (mk (x :: L)) :
            Matrix (Fin 2) (Fin 2) K)) := by
  have hr2 : r ^ 2 ≠ 0 := pow_ne_zero 2 hr
  induction L generalizing x with
  | nil =>
    have hxb := (List.isChain_cons_cons.1 hL).1
    rw [layerChain_singleton, layerMatrix_mul_classDiag hr n x b hxb, coe_qTwistCountRep_mk]
    simp
  | cons y L ih =>
    have hL2 : FreeGroup.IsReduced (x :: y :: (L ++ [b])) := by simpa using hL
    have hxy := (isReduced_cons_cons.1 hL2).1
    have hL' : FreeGroup.IsReduced (y :: L ++ [b]) := by simpa using (isReduced_cons_cons.1 hL2).2
    rw [layerChain_cons_cons, Matrix.mul_assoc, ih y hL', Matrix.mul_smul,
      ← Matrix.mul_assoc, layerMatrix_mul_classDiag hr n x y hxy,
      Matrix.smul_mul, smul_smul]
    simp only [coe_qTwistCountRep_mk, List.map_cons, List.prod_cons, Matrix.mul_assoc]
    congr 1
    simp only [List.cons_append, wordPairSum_cons_cons]
    rw [_root_.zpow_add₀ (by norm_num : (-1 : K) ≠ 0), _root_.zpow_add₀ hr2]
    ring

/-- **The matrix of one period intertwines `±q^τ ψ_q(u)`**: for a cyclically reduced word `u`,
over a field with `q = r⁴`, `M_u(q) E = ±(r²)^{c⁺ - c⁻} E ψ_{r²}(u)` with `E` the diagonal matrix
of the class of the first letter of `u`. -/
theorem periodMatrix_mul_eq {r : K} (hr : r ≠ 0) (n : K) {x : Fin 2 × Bool}
    {L : List (Fin 2 × Bool)} (hL : IsCyclicallyReduced (x :: L)) :
    periodMatrix (Units.mk0 (r ^ 4) (pow_ne_zero 4 hr)) n (x :: L) * classDiag r x =
      ((-1 : K) ^ cyclicPairSum pairSignExp (x :: L) *
        (r ^ 2) ^ (cPlus (x :: L) - cMinus (x :: L))) •
        (classDiag r x *
          (qTwistCountRep (Units.mk0 (r ^ 2) (pow_ne_zero 2 hr)) n (mk (x :: L)) :
            Matrix (Fin 2) (Fin 2) K)) := by
  have hred : FreeGroup.IsReduced (x :: L ++ [x]) := by
    rw [FreeGroup.IsReduced, List.isChain_append]
    refine ⟨hL.1, List.isChain_singleton _, fun a ha b hb ↦ hL.2 a ha b ?_⟩
    simpa using hb
  rw [periodMatrix, layerChain_mul_classDiag hr n x L x hred, wordPairSum_append_singleton,
    wordPairSum_append_singleton, cyclicPairSum_sub, cPlus, cMinus]

/-- **`M_u(q)` is conjugate to `±q^{τ(u)} ψ_q(u)`** over a field with a fourth root `r` of `q`:
`M_u(q) = σ (r²)^{c⁺ - c⁻} P ψ_{r²}(u) P⁻¹` with `σ = ±1` and `P` invertible, and
`(r²)^{c⁺ - c⁻} = q^{τ(u)}` since `τ = ½(c⁺ - c⁻)` (`FreeGroup.shiftNumber_eq_cPlus_sub_cMinus`). -/
theorem periodMatrix_eq_conj {r : K} (hr : r ≠ 0) (n : K) {x : Fin 2 × Bool}
    {L : List (Fin 2 × Bool)} (hL : IsCyclicallyReduced (x :: L)) :
    ∃ σ : K, (σ = 1 ∨ σ = -1) ∧
      periodMatrix (Units.mk0 (r ^ 4) (pow_ne_zero 4 hr)) n (x :: L) =
        (σ * (r ^ 2) ^ (cPlus (x :: L) - cMinus (x :: L))) •
          (classDiag r x *
            (qTwistCountRep (Units.mk0 (r ^ 2) (pow_ne_zero 2 hr)) n (mk (x :: L)) :
              Matrix (Fin 2) (Fin 2) K) * classDiagInv r x) := by
  refine ⟨(-1 : K) ^ cyclicPairSum pairSignExp (x :: L), ?_, ?_⟩
  · rcases Int.even_or_odd (cyclicPairSum pairSignExp (x :: L)) with h | h
    · exact Or.inl (h.neg_one_zpow)
    · exact Or.inr (h.neg_one_zpow)
  · have h := congrArg (· * classDiagInv r x) (periodMatrix_mul_eq hr n hL)
    simp only [Matrix.mul_assoc, classDiag_mul_classDiagInv hr, Matrix.mul_one,
      Matrix.smul_mul] at h
    rw [h, Matrix.mul_assoc]

end Field

/-! ### The Gelfand radius -/

open scoped Matrix.Norms.Operator

lemma gelfandRadius_conj {P Q A : Matrix (Fin 2) (Fin 2) ℝ} (hPQ : Q * P = 1) :
    gelfandRadius (P * A * Q) = gelfandRadius A := by
  rw [Matrix.mul_assoc, gelfandRadius_mul_comm, Matrix.mul_assoc, hPQ, Matrix.mul_one]

/-- **The Gelfand radius of the matrix of one period**: for real `q > 0`, a cyclically reduced word
`u` with `|tr ψ_q(u)| > 2` has `gelfandRadius M_u(q) = q^{τ(u)} · sl2Rate |tr ψ_q(u)|`, where
`ψ_q = Matrix.qTwistCountRep √q` and `τ` is the shifting number. -/
theorem gelfandRadius_periodMatrix {q : ℝ} (hq : 0 < q) (n : ℝ) {x : Fin 2 × Bool}
    {L : List (Fin 2 × Bool)} (hL : IsCyclicallyReduced (x :: L))
    (htr : 2 < |(qTwistCountRep (Units.mk0 √q (Real.sqrt_pos.2 hq).ne') n (mk (x :: L)) :
      Matrix (Fin 2) (Fin 2) ℝ).trace|) :
    gelfandRadius (periodMatrix (Units.mk0 q hq.ne') n (x :: L)) =
      q ^ shiftNumber (mk (x :: L)) *
        sl2Rate |(qTwistCountRep (Units.mk0 √q (Real.sqrt_pos.2 hq).ne') n (mk (x :: L)) :
          Matrix (Fin 2) (Fin 2) ℝ).trace| := by
  set r : ℝ := q ^ (1 / 4 : ℝ) with hr_def
  have hr : 0 < r := Real.rpow_pos_of_pos hq _
  have hr4 : r ^ 4 = q := by
    rw [hr_def, ← Real.rpow_natCast, ← Real.rpow_mul hq.le]; norm_num
  have hr2 : r ^ 2 = √q := by
    rw [hr_def, ← Real.rpow_natCast, ← Real.rpow_mul hq.le, Real.sqrt_eq_rpow]; norm_num
  have hq' : Units.mk0 q hq.ne' = Units.mk0 (r ^ 4) (pow_ne_zero 4 hr.ne') := by
    ext; simp [hr4]
  have hs' : Units.mk0 √q (Real.sqrt_pos.2 hq).ne' = Units.mk0 (r ^ 2) (pow_ne_zero 2 hr.ne') := by
    ext; simp [hr2]
  obtain ⟨σ, hσ, h⟩ := periodMatrix_eq_conj hr.ne' n hL
  rw [hs'] at htr
  rw [hq', h, gelfandRadius_smul, gelfandRadius_conj (classDiagInv_mul_classDiag hr.ne' x), hs']
  set M := (qTwistCountRep (Units.mk0 (r ^ 2) (pow_ne_zero 2 hr.ne')) n (mk (x :: L)) :
    Matrix (Fin 2) (Fin 2) ℝ)
  have hdet : M.det = 1 := (qTwistCountRep _ n _).2
  have hred : (mk (x :: L)).toWord = x :: L := by rw [toWord_mk, hL.isReduced.reduce_eq]
  have hτ := shiftNumber_eq_cPlus_sub_cMinus (g := mk (x :: L)) (by rw [hred]; exact hL)
  rw [hred] at hτ
  have hnorm : ‖σ * (r ^ 2) ^ (cPlus (x :: L) - cMinus (x :: L))‖ =
      q ^ shiftNumber (mk (x :: L)) := by
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (zpow_pos (pow_pos hr 2) _), hτ, hr2,
      Real.sqrt_eq_rpow, ← Real.rpow_intCast, ← Real.rpow_mul hq.le]
    rcases hσ with rfl | rfl <;> simp only [abs_one, abs_neg, one_mul] <;> push_cast <;> ring_nf
  rw [hnorm]
  congr 1
  rcases le_or_gt 0 M.trace with h0 | h0
  · rw [abs_of_nonneg h0] at htr ⊢
    exact gelfandRadius_eq_sl2Rate M hdet htr
  · rw [abs_of_neg h0] at htr ⊢
    rw [← gelfandRadius_neg, ← trace_neg]
    exact gelfandRadius_eq_sl2Rate (-M) (by simp [hdet, det_neg]) (by rw [trace_neg]; exact htr)

end Matrix
