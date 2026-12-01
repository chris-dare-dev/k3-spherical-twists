/-
Copyright (c) 2026 Chris Dare. All rights reserved.
Released under the MIT license.
-/
import Mathlib.LinearAlgebra.QuadraticForm.Signature
import Mathlib.LinearAlgebra.QuadraticForm.Radical
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Basic.Real.Basic

/-!
# The signature is additive over an orthogonal sum

For a real quadratic form `Q` on a finite-dimensional space `M = U ⊕ W` with `U` and `W`
orthogonal for the polar form of `Q`,

  `sigPos Q = sigPos Q|_U + sigPos Q|_W` and `sigNeg Q = sigNeg Q|_U + sigNeg Q|_W`

(`sigPos_eq_add_of_isCompl`, `sigNeg_eq_add_of_isCompl`). Mathlib's `sigPos` is the
largest dimension of a positive definite subspace. The proof compares positive definite and
negative semidefinite subspaces:

* two positive definite subspaces of `U` and of `W` span a positive definite subspace of `M`;
* every real quadratic form has a negative semidefinite subspace of dimension `dim M - sigPos Q`,
  a maximal negative definite subspace plus the radical
  (`exists_finrank_add_sigPos_eq_and_nonpos`), and two of them in `U` and `W` span one in `M`,
  which bounds `sigPos Q` by Mathlib's `QuadraticForm.sigPos_add_finrank_le_of_nonpos`.

`sigPos_restrict_eq_add` is the same statement, for both indices, for a subspace `T = U ⊕ W` of a
larger space.
-/

open Module QuadraticMap

namespace QuadraticForm

variable {M : Type*} [AddCommGroup M] [Module ℝ M] [FiniteDimensional ℝ M]

/-- **A negative semidefinite subspace of dimension `dim M - sigPos Q`**: a maximal negative
definite subspace plus the radical. -/
theorem exists_finrank_add_sigPos_eq_and_nonpos (Q : QuadraticForm ℝ M) :
    ∃ S : Submodule ℝ M, finrank ℝ S + sigPos Q = finrank ℝ M ∧ ∀ x ∈ S, Q x ≤ 0 := by
  obtain ⟨Nn, hNn, hpos⟩ := exists_finrank_eq_sigPos_and_posDef (-Q)
  rw [sigPos_neg] at hNn
  have hneg : ∀ x ∈ Nn, Q x ≤ 0 := by
    intro x hx
    by_cases h0 : x = 0
    · simp [h0]
    · have := hpos ⟨x, hx⟩ (by simpa using h0)
      simp only [QuadraticMap.restrict_apply, neg_apply] at this
      linarith
  have hinf : Nn ⊓ Q.radical = ⊥ := by
    rw [eq_bot_iff]
    rintro x ⟨hx, hr⟩
    rw [Submodule.mem_bot]
    by_contra h0
    have := hpos ⟨x, hx⟩ (by simpa using h0)
    simp only [QuadraticMap.restrict_apply, neg_apply,
      (mem_radical_iff'.mp hr).1, neg_zero, lt_self_iff_false] at this
  refine ⟨Nn ⊔ Q.radical, ?_, ?_⟩
  · have h1 := Submodule.finrank_sup_add_finrank_inf_eq Nn Q.radical
    rw [hinf, finrank_bot, add_zero] at h1
    have h2 := sigPos_add_sigNeg_add_radical (Q := Q)
    omega
  · intro x hx
    obtain ⟨n, hn, r, hr, rfl⟩ := Submodule.mem_sup.mp hx
    rw [add_comm, (mem_radical_iff'.mp hr).2]
    exact hneg n hn

variable {Q : QuadraticForm ℝ M} {U W : Submodule ℝ M}

omit [FiniteDimensional ℝ M] in
/-- On an orthogonal sum `Q(u + w) = Q u + Q w`. -/
lemma apply_add_of_polar_eq_zero {u w : M} (h : polar Q u w = 0) : Q (u + w) = Q u + Q w := by
  rw [polar] at h
  linarith

omit [FiniteDimensional ℝ M] in
/-- A subspace of `U` as a subspace of `M`, of the same dimension. -/
lemma finrank_map_subtype (P : Submodule ℝ U) : finrank ℝ (P.map U.subtype) = finrank ℝ P :=
  (P.equivMapOfInjective U.subtype U.injective_subtype).finrank_eq.symm

/-- **The positive index is additive over an orthogonal sum.** -/
theorem sigPos_eq_add_of_isCompl (h : IsCompl U W) (horth : ∀ u ∈ U, ∀ w ∈ W, polar Q u w = 0) :
    sigPos Q = sigPos (Q.restrict U) + sigPos (Q.restrict W) := by
  have hdisj : ∀ {A B : Submodule ℝ M}, A ≤ U → B ≤ W → A ⊓ B = ⊥ := fun hA hB =>
    eq_bot_iff.mpr fun x hx => h.inf_eq_bot ▸ ⟨hA hx.1, hB hx.2⟩
  have hsplit : ∀ {A B : Submodule ℝ M}, A ≤ U → B ≤ W →
      finrank ℝ ↥(A ⊔ B) = finrank ℝ A + finrank ℝ B := fun {A B} hA hB => by
    have := Submodule.finrank_sup_add_finrank_inf_eq A B
    rw [hdisj hA hB, finrank_bot, add_zero] at this
    exact this
  apply le_antisymm
  · -- negative semidefinite subspaces of `U` and `W`
    obtain ⟨Su, hSu, hSun⟩ := exists_finrank_add_sigPos_eq_and_nonpos (Q.restrict U)
    obtain ⟨Sw, hSw, hSwn⟩ := exists_finrank_add_sigPos_eq_and_nonpos (Q.restrict W)
    have hle := sigPos_add_finrank_le_of_nonpos (Q := Q)
      (V := Su.map U.subtype ⊔ Sw.map W.subtype) (by
        intro x hx
        obtain ⟨u, hu, w, hw, rfl⟩ := Submodule.mem_sup.mp hx
        obtain ⟨u', hu', rfl⟩ := Submodule.mem_map.mp hu
        obtain ⟨w', hw', rfl⟩ := Submodule.mem_map.mp hw
        simp only [Submodule.subtype_apply]
        rw [apply_add_of_polar_eq_zero (horth _ u'.2 _ w'.2)]
        exact add_nonpos (hSun u' hu') (hSwn w' hw'))
    rw [hsplit (Submodule.map_subtype_le _ _) (Submodule.map_subtype_le _ _), finrank_map_subtype,
      finrank_map_subtype] at hle
    have := Submodule.finrank_add_eq_of_isCompl h
    omega
  · -- positive definite subspaces of `U` and `W`
    obtain ⟨Pu, hPu, hPun⟩ := exists_finrank_eq_sigPos_and_posDef (Q.restrict U)
    obtain ⟨Pw, hPw, hPwn⟩ := exists_finrank_eq_sigPos_and_posDef (Q.restrict W)
    have hnn : ∀ {V : Submodule ℝ M} (P : Submodule ℝ V), ((Q.restrict V).restrict P).PosDef →
        ∀ x ∈ P.map V.subtype, 0 ≤ Q x ∧ (Q x = 0 → x = 0) := by
      intro V P hP x hx
      obtain ⟨y, hy, rfl⟩ := Submodule.mem_map.mp hx
      by_cases h0 : y = 0
      · simp [h0]
      · have := hP ⟨y, hy⟩ (by simpa using h0)
        simp only [QuadraticMap.restrict_apply] at this
        exact ⟨this.le, fun h' => absurd h' this.ne'⟩
    have hP : (Q.restrict (Pu.map U.subtype ⊔ Pw.map W.subtype)).PosDef := by
      rintro ⟨x, hx⟩ hx0
      obtain ⟨u, hu, w, hw, rfl⟩ := Submodule.mem_sup.mp hx
      simp only [QuadraticMap.restrict_apply]
      obtain ⟨u', -, rfl⟩ := Submodule.mem_map.mp hu
      obtain ⟨w', -, rfl⟩ := Submodule.mem_map.mp hw
      simp only [Submodule.subtype_apply] at hx0 hu hw ⊢
      rw [apply_add_of_polar_eq_zero (horth _ u'.2 _ w'.2)]
      obtain ⟨hu1, hu2⟩ := hnn Pu hPun _ hu
      obtain ⟨hw1, hw2⟩ := hnn Pw hPwn _ hw
      by_contra hle
      have h1 : Q u' = 0 := by linarith
      have h2 : Q w' = 0 := by linarith
      apply hx0
      simp [hu2 h1, hw2 h2]
    have := le_sigPos_of_posDef Q hP
    rwa [hsplit (Submodule.map_subtype_le _ _) (Submodule.map_subtype_le _ _),
      finrank_map_subtype, finrank_map_subtype, hPu, hPw] at this

/-- **The negative index is additive over an orthogonal sum.** -/
theorem sigNeg_eq_add_of_isCompl (h : IsCompl U W) (horth : ∀ u ∈ U, ∀ w ∈ W, polar Q u w = 0) :
    sigNeg Q = sigNeg (Q.restrict U) + sigNeg (Q.restrict W) := by
  have := sigPos_eq_add_of_isCompl (Q := -Q) h fun u hu w hw => by
    rw [show ⇑(-Q) = -⇑Q from rfl, QuadraticMap.polar_neg, horth u hu w hw, neg_zero]
  rw [← sigPos_neg, ← sigPos_neg, ← sigPos_neg, this]
  rfl

omit [FiniteDimensional ℝ M] in
/-- `Q|_U` is equivalent to the restriction of `Q|_T` to `U` seen inside `T`, for `U ≤ T`. -/
lemma equivalent_restrict_comap {T U : Submodule ℝ M} (hUT : U ≤ T) :
    ((Q.restrict T).restrict (U.comap T.subtype)).Equivalent (Q.restrict U) :=
  ⟨{ toLinearEquiv := Submodule.comapSubtypeEquivOfLe hUT
     map_app' := fun _ => rfl }⟩

/-- **Additivity for a subspace `T = U ⊕ W`** with `U ⊥ W`:
`sigPos Q|_T = sigPos Q|_U + sigPos Q|_W` and the same for `sigNeg`. -/
theorem sigPos_restrict_eq_add {T : Submodule ℝ M} (hsup : U ⊔ W = T) (hinf : U ⊓ W = ⊥)
    (horth : ∀ u ∈ U, ∀ w ∈ W, polar Q u w = 0) :
    sigPos (Q.restrict T) = sigPos (Q.restrict U) + sigPos (Q.restrict W) ∧
      sigNeg (Q.restrict T) = sigNeg (Q.restrict U) + sigNeg (Q.restrict W) := by
  have hUT : U ≤ T := hsup ▸ le_sup_left
  have hWT : W ≤ T := hsup ▸ le_sup_right
  have hc : IsCompl (U.comap T.subtype) (W.comap T.subtype) := by
    constructor
    · rw [disjoint_iff, eq_bot_iff]
      rintro x ⟨hxU, hxW⟩
      have : (x : M) ∈ U ⊓ W := ⟨hxU, hxW⟩
      rw [hinf, Submodule.mem_bot] at this
      simpa using this
    · rw [codisjoint_iff, eq_top_iff]
      rintro ⟨x, hx⟩ -
      rw [← hsup] at hx
      obtain ⟨u, hu, w, hw, rfl⟩ := Submodule.mem_sup.mp hx
      exact Submodule.mem_sup.mpr ⟨⟨u, hUT hu⟩, hu, ⟨w, hWT hw⟩, hw, rfl⟩
  have horth' : ∀ u ∈ U.comap T.subtype, ∀ w ∈ W.comap T.subtype,
      polar (Q.restrict T) u w = 0 := fun u hu w hw => horth _ hu _ hw
  constructor
  · rw [sigPos_eq_add_of_isCompl hc horth', (equivalent_restrict_comap hUT).sigPos_eq,
      (equivalent_restrict_comap hWT).sigPos_eq]
  · rw [sigNeg_eq_add_of_isCompl hc horth', (equivalent_restrict_comap hUT).sigNeg_eq,
      (equivalent_restrict_comap hWT).sigNeg_eq]

end QuadraticForm
