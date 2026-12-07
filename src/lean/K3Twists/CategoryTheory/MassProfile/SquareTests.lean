/-
Copyright (c) 2026 Chris Dare. All rights reserved.
Released under the MIT license.
-/
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Tests on the squares of twists

Let `p` and `q` be normalized mass profiles, positive on the spherical objects `𝒮`, and fix
`S ∈ 𝒮`. Let `𝓑_S = {T_C² S : C ∈ 𝒮}`. Then the infimum and the supremum of `p(A)/q(A)` over
`A ∈ 𝒮` are those over `𝓑_S`: every value `p(A)/q(A)` is a limit of values on `𝓑_S`
(`SquareTests.ratio_mem_closure`), so a bound on `𝓑_S` is a bound on `𝒮`
(`SquareTests.forall_le_ratio_iff`, `SquareTests.forall_ratio_le_iff`).

The objects of `𝓑_S` approaching `A` are `T_C² S` with `C = T_A^{2j} L` for a spherical `L` with
`h̄_A(L) ≥ 1` and `h̄_C(S) ≥ 1`; with `d = 4j h̄_A(L) h̄_C(S)`, the signed twist estimate
`|p(T_B^k U) - |k| p(B) h̄_B(U)| ≤ p(U)`, applied to `T_C² S` and to `C`, gives

  `|p(T_C² S)/d - p(A)| ≤ (p(L) + p(S)) / (2j)` (`SquareTests.abs_div_sub_le`).

On a K3 surface `L` is one of three consecutive powers of a very ample line bundle, chosen so
that `(v(L), v(S)) ≠ 0` and `v(L) ≠ ±v(S)`; since `T_A²` acts trivially on the Mukai lattice,
`v(C) = v(L)` and `h̄_C(S) ≥ |χ(C, S)| ≥ 1`. The choice of `L` is a hypothesis here
(`SquareTests.ratio_mem_closure`, `hL`).
-/

open Filter Topology Set

namespace SquareTests

variable {Obj : Type*}

/-- **The estimate for one square.** If `|p(T_C² S) - 2 p(C) h_C| ≤ p(S)` and
`|p(C) - 2j p(A) h_A| ≤ p(L)` with `h_A, h_C ≥ 1` and `j ≥ 1`, then with `d = 4j h_A h_C`,
`|p(T_C² S)/d - p(A)| ≤ (p(L) + p(S))/(2j)`. -/
theorem abs_div_sub_le {pTS pC pA pL pS hA hC j : ℝ} (hj : 1 ≤ j) (hhA : 1 ≤ hA) (hhC : 1 ≤ hC)
    (hpL : 0 ≤ pL) (hpS : 0 ≤ pS) (h₁ : |pTS - 2 * pC * hC| ≤ pS)
    (h₂ : |pC - 2 * j * pA * hA| ≤ pL) :
    |pTS / (4 * j * hA * hC) - pA| ≤ (pL + pS) / (2 * j) := by
  have hd : 0 < 4 * j * hA * hC := by positivity
  have e : pTS / (4 * j * hA * hC) - pA =
      ((pTS - 2 * pC * hC) + 2 * hC * (pC - 2 * j * pA * hA)) / (4 * j * hA * hC) := by
    field_simp; ring
  rw [e, abs_div, abs_of_pos hd, div_le_div_iff₀ hd (by positivity)]
  have h₃ : |(pTS - 2 * pC * hC) + 2 * hC * (pC - 2 * j * pA * hA)| ≤ pS + 2 * hC * pL := by
    refine (abs_add_le _ _).trans (add_le_add h₁ ?_)
    rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * hC)]
    exact mul_le_mul_of_nonneg_left h₂ (by positivity)
  have hAC : 1 ≤ hA * hC := one_le_mul_of_one_le_of_one_le hhA hhC
  have hj0 : 0 ≤ j := by linarith
  have k₁ := mul_le_mul_of_nonneg_left hhA (by positivity : (0 : ℝ) ≤ 4 * j * hC * pL)
  have k₂ := mul_le_mul_of_nonneg_left hAC (by positivity : (0 : ℝ) ≤ 4 * j * pS)
  calc |(pTS - 2 * pC * hC) + 2 * hC * (pC - 2 * j * pA * hA)| * (2 * j)
      ≤ (pS + 2 * hC * pL) * (2 * j) := by gcongr
    _ ≤ (pL + pS) * (4 * j * hA * hC) := by nlinarith

/-- **Every ratio is a limit of ratios on the squares.** Let `p, q` satisfy the signed twist
estimate `|r(T_B^k U) - |k| r(B) h̄_B(U)| ≤ r(U)` for spherical `B, U` (`r ∈ {p, q}`), with `q`
positive on `𝒮`. Suppose every `A ∈ 𝒮` has a spherical `L` with `h̄_A(L) ≥ 1` such that
`C_j = T_A^{2j} L` is spherical with `h̄_{C_j}(S) ≥ 1`. Then `p(A)/q(A)` lies in the closure of
the values of `p/q` on `{T_C² S : C ∈ 𝒮}`. -/
theorem ratio_mem_closure (𝒮 : Set Obj) (tw : Obj → ℤ → Obj → Obj) (hbar : Obj → Obj → ℕ)
    (p q : Obj → ℝ) (hp0 : ∀ U, 0 ≤ p U) (hq0 : ∀ U, 0 ≤ q U)
    (hest : ∀ r ∈ ({p, q} : Set (Obj → ℝ)), ∀ B ∈ 𝒮, ∀ U ∈ 𝒮, ∀ k : ℤ,
      |r (tw B k U) - |(k : ℝ)| * r B * hbar B U| ≤ r U)
    (hq : ∀ A ∈ 𝒮, 0 < q A) {S : Obj} (hS : S ∈ 𝒮)
    (hL : ∀ A ∈ 𝒮, ∃ L ∈ 𝒮, 1 ≤ hbar A L ∧ ∀ j : ℕ, 1 ≤ j →
      tw A (2 * j) L ∈ 𝒮 ∧ 1 ≤ hbar (tw A (2 * j) L) S)
    {A : Obj} (hA : A ∈ 𝒮) :
    p A / q A ∈ closure ((fun B => p B / q B) '' ((fun C => tw C 2 S) '' 𝒮)) := by
  obtain ⟨L, hL𝒮, hAL, hC⟩ := hL A hA
  set C : ℕ → Obj := fun j => tw A (2 * (j + 1 : ℕ)) L
  set d : ℕ → ℝ := fun j => 4 * (j + 1 : ℕ) * hbar A L * hbar (C j) S
  -- `r(T_{C_j}² S)/d_j → r(A)` for `r ∈ {p, q}`
  have hlim : ∀ r ∈ ({p, q} : Set (Obj → ℝ)), (∀ U, 0 ≤ r U) →
      Tendsto (fun j => r (tw (C j) 2 S) / d j) atTop (𝓝 (r A)) := by
    intro r hr hr0
    have hbound : ∀ j : ℕ, |r (tw (C j) 2 S) / d j - r A| ≤ (r L + r S) / (2 * (j + 1 : ℕ)) := by
      intro j
      obtain ⟨hC𝒮, hCS⟩ := hC (j + 1) (by omega)
      have h₁ := hest r hr (C j) hC𝒮 S hS 2
      have h₂ := hest r hr A hA L hL𝒮 (2 * (j + 1 : ℕ))
      simp only [Int.cast_ofNat, abs_two] at h₁
      rw [show ((2 * ((j + 1 : ℕ) : ℤ) : ℤ) : ℝ) = 2 * ((j + 1 : ℕ) : ℝ) by push_cast; ring,
        abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2 * ((j + 1 : ℕ) : ℝ))] at h₂
      have h₂' : |r (C j) - 2 * ((j + 1 : ℕ) : ℝ) * r A * hbar A L| ≤ r L := h₂
      have := abs_div_sub_le (pTS := r (tw (C j) 2 S)) (pC := r (C j)) (pA := r A) (pL := r L)
        (pS := r S) (hA := hbar A L) (hC := hbar (C j) S) (j := ((j + 1 : ℕ) : ℝ))
        (by exact_mod_cast (by omega : 1 ≤ j + 1)) (by exact_mod_cast hAL)
        (by exact_mod_cast hCS) (hr0 L) (hr0 S) h₁ h₂'
      simpa [d] using this
    have h0 : Tendsto (fun j : ℕ => (r L + r S) / (2 * (j + 1 : ℕ))) atTop (𝓝 0) := by
      have := (tendsto_natCast_atTop_atTop (R := ℝ)).comp (tendsto_add_atTop_nat 1)
      have := (this.const_mul_atTop (by norm_num : (0 : ℝ) < 2)).inv_tendsto_atTop
      simpa [div_eq_mul_inv] using this.const_mul (r L + r S)
    have := (tendsto_zero_iff_abs_tendsto_zero _).2
      (squeeze_zero (fun j => abs_nonneg _) hbound h0)
    simpa using this.add_const (r A)
  have hp := hlim p (by simp) hp0
  have hq' := hlim q (by simp) hq0
  have hrat := hp.div hq' (hq A hA).ne'
  refine mem_closure_of_tendsto hrat (Eventually.of_forall fun j => ?_)
  refine ⟨tw (C j) 2 S, ⟨C j, (hC (j + 1) (by omega)).1, rfl⟩, ?_⟩
  have hd : d j ≠ 0 := by
    have := (hC (j + 1) (by omega)).2
    simp only [d]
    have : (1 : ℝ) ≤ hbar (C j) S := by exact_mod_cast this
    have : (1 : ℝ) ≤ hbar A L := by exact_mod_cast hAL
    positivity
  simp only [Pi.div_apply]
  rw [div_div_div_cancel_right₀ hd]

/-- **Lower bounds on the squares suffice.** Under the hypotheses of `ratio_mem_closure`, and
with `T_C² S` spherical for spherical `C`, `c ≤ p/q` on all of `𝒮` exactly when `c ≤ p/q` on
`{T_C² S : C ∈ 𝒮}`. -/
theorem forall_le_ratio_iff (𝒮 : Set Obj) (tw : Obj → ℤ → Obj → Obj) (hbar : Obj → Obj → ℕ)
    (p q : Obj → ℝ) (hp0 : ∀ U, 0 ≤ p U) (hq0 : ∀ U, 0 ≤ q U)
    (hest : ∀ r ∈ ({p, q} : Set (Obj → ℝ)), ∀ B ∈ 𝒮, ∀ U ∈ 𝒮, ∀ k : ℤ,
      |r (tw B k U) - |(k : ℝ)| * r B * hbar B U| ≤ r U)
    (hq : ∀ A ∈ 𝒮, 0 < q A) {S : Obj} (hS : S ∈ 𝒮) (htw : ∀ C ∈ 𝒮, tw C 2 S ∈ 𝒮)
    (hL : ∀ A ∈ 𝒮, ∃ L ∈ 𝒮, 1 ≤ hbar A L ∧ ∀ j : ℕ, 1 ≤ j →
      tw A (2 * j) L ∈ 𝒮 ∧ 1 ≤ hbar (tw A (2 * j) L) S) (c : ℝ) :
    (∀ A ∈ 𝒮, c ≤ p A / q A) ↔ ∀ C ∈ 𝒮, c ≤ p (tw C 2 S) / q (tw C 2 S) := by
  refine ⟨fun h C hC => h _ (htw C hC), fun h A hA => ?_⟩
  have hmem := ratio_mem_closure 𝒮 tw hbar p q hp0 hq0 hest hq hS hL hA
  have hcl : closure ((fun B => p B / q B) '' ((fun C => tw C 2 S) '' 𝒮)) ⊆ Ici c :=
    closure_minimal (by rintro _ ⟨_, ⟨C, hC, rfl⟩, rfl⟩; exact h C hC) isClosed_Ici
  exact hcl hmem

/-- **Upper bounds on the squares suffice.** Under the hypotheses of `forall_le_ratio_iff`,
`p/q ≤ c` on all of `𝒮` exactly when `p/q ≤ c` on `{T_C² S : C ∈ 𝒮}`. -/
theorem forall_ratio_le_iff (𝒮 : Set Obj) (tw : Obj → ℤ → Obj → Obj) (hbar : Obj → Obj → ℕ)
    (p q : Obj → ℝ) (hp0 : ∀ U, 0 ≤ p U) (hq0 : ∀ U, 0 ≤ q U)
    (hest : ∀ r ∈ ({p, q} : Set (Obj → ℝ)), ∀ B ∈ 𝒮, ∀ U ∈ 𝒮, ∀ k : ℤ,
      |r (tw B k U) - |(k : ℝ)| * r B * hbar B U| ≤ r U)
    (hq : ∀ A ∈ 𝒮, 0 < q A) {S : Obj} (hS : S ∈ 𝒮) (htw : ∀ C ∈ 𝒮, tw C 2 S ∈ 𝒮)
    (hL : ∀ A ∈ 𝒮, ∃ L ∈ 𝒮, 1 ≤ hbar A L ∧ ∀ j : ℕ, 1 ≤ j →
      tw A (2 * j) L ∈ 𝒮 ∧ 1 ≤ hbar (tw A (2 * j) L) S) (c : ℝ) :
    (∀ A ∈ 𝒮, p A / q A ≤ c) ↔ ∀ C ∈ 𝒮, p (tw C 2 S) / q (tw C 2 S) ≤ c := by
  refine ⟨fun h C hC => h _ (htw C hC), fun h A hA => ?_⟩
  have hmem := ratio_mem_closure 𝒮 tw hbar p q hp0 hq0 hest hq hS hL hA
  have hcl : closure ((fun B => p B / q B) '' ((fun C => tw C 2 S) '' 𝒮)) ⊆ Iic c :=
    closure_minimal (by rintro _ ⟨_, ⟨C, hC, rfl⟩, rfl⟩; exact h C hC) isClosed_Iic
  exact hcl hmem

end SquareTests
