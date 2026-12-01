/-
Copyright (c) 2026 Chris Dare. All rights reserved.
Released under the MIT license.
-/
import Mathlib.Analysis.Subadditive
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Fekete's lemma between two linear bounds

A subadditive sequence `λ_k` with `s (k - w) ≤ λ_k ≤ k m` has a limit `c = lim λ_k / k` in
`[s, m]` (`Subadditive.exists_tendsto_div_of_le`): the lower bound makes `λ_k / k` bounded below,
so Mathlib's `Subadditive.tendsto_lim` applies, and the two bounds pass to the limit.

This is the limit of the twist masses: for a spherical twist `T` and an object `E`, the masses
`λ_k = m(T^k E)` along the powers of the twist are subadditive in the mass of the twist cone,
bounded above by `k` times the mass of the centre plus a constant and below by the ladder
estimate, and `m(T^k E)/k` converges.
-/

open Filter Topology Set

/-- **Fekete's lemma between two linear bounds.** A subadditive sequence with
`s (k - w) ≤ λ_k ≤ k m` for every `k` has `λ_k / k → c` for some `c ∈ [s, m]`. -/
theorem Subadditive.exists_tendsto_div_of_le {u : ℕ → ℝ} (h : Subadditive u) {s m w : ℝ}
    (hlow : ∀ k : ℕ, s * (k - w) ≤ u k) (hup : ∀ k : ℕ, u k ≤ k * m) :
    ∃ c ∈ Icc s m, Tendsto (fun k => u k / k) atTop (𝓝 c) := by
  -- the lower bound `s - s w / k`
  have hge : ∀ k : ℕ, 1 ≤ k → s - s * w / k ≤ u k / k := by
    intro k hk
    have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
    rw [le_div_iff₀ hk0, sub_mul, div_mul_cancel₀ _ hk0.ne']
    linarith [hlow k]
  have hle : ∀ k : ℕ, 1 ≤ k → u k / k ≤ m := by
    intro k hk
    have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
    rw [div_le_iff₀ hk0]; linarith [hup k]
  have hbdd : BddBelow (range fun k => u k / k) := by
    refine ⟨min 0 (s - |s * w|), ?_⟩
    rintro _ ⟨k, rfl⟩
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp
    · refine (min_le_right _ _).trans ((sub_le_sub_left ?_ s).trans (hge k hk))
      have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
      calc s * w / k ≤ |s * w| / k := div_le_div_of_nonneg_right (le_abs_self _) (by linarith)
        _ ≤ |s * w| := div_le_self (abs_nonneg _) hk1
  have ht := h.tendsto_lim hbdd
  refine ⟨h.lim, ⟨?_, ?_⟩, ht⟩
  · have hlim : Tendsto (fun k : ℕ => s - s * w / k) atTop (𝓝 (s - 0)) :=
      tendsto_const_nhds.sub (tendsto_const_div_atTop_nhds_zero_nat _)
    rw [sub_zero] at hlim
    exact le_of_tendsto_of_tendsto hlim ht
      (eventually_atTop.2 ⟨1, fun k hk => hge k hk⟩)
  · exact le_of_tendsto ht (eventually_atTop.2 ⟨1, fun k hk => hle k hk⟩)
