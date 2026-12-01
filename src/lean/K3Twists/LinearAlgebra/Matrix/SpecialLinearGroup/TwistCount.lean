/-
Copyright (c) 2026 Chris Dare. All rights reserved.
Released under the MIT license.
-/
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.NumberTheory.Harmonic.Bounds
import K3Twists.LinearAlgebra.Matrix.SpecialLinearGroup.TwistDescent

/-!
# The count of the vectors of two twists grows at least like `X log X`

For `n ≥ 2` let `ρ` be the count representation of two twists (`Matrix.countRep`). The vectors
`±ρ(g) e_j` (`Matrix.countOrbit`) are, on a K3 surface of Picard rank one, the classes of the
spherical objects in the orbit of `𝒪[1]` and `𝒪(H)` under the two twists, written in the basis of
the two spherical objects; on the wall at the parameter `b ∈ (0, 1)` the mass of the object of
`(x, y)` is `√(n² - 4) (b|x| + (1 - b)|y|)` (`Matrix.countWeight`). This file proves that the
number of these vectors of weight at most `X` grows at least like `X log X`:

* `Matrix.countRep_zpow_mul_zpow_smul`: `ρ(T₁ᵏ T₂ˡ) e₁ = (1 - kln², -ln)`;
* `Matrix.card_pairs_le_orbitCount`: the pairs `k, l ≥ 1` with `kl ≤ M` give distinct vectors of
  weight at most `n² M`;
* `Matrix.mul_log_sub_le_orbitCount`: so `M log M - M ≤ N(n² M)`, by the harmonic sum;
* `Matrix.exists_mul_log_le_orbitCount`: **`c X log X ≤ N(X)`** for all large `X`, with
  `c = 1/(4n²)`.

That the vectors are the spherical objects of the orbit, with this mass, is a statement about the
K3 surface and is not formalized.
-/

open Filter

namespace Matrix

/-- The vectors `±ρ(g) e_j` of the count representation. -/
def countOrbit (n : ℤ) : Set (Fin 2 → ℤ) :=
  {v | ∃ (g : FreeGroup (Fin 2)) (j : Fin 2),
    v = countRep n g • basisVec j ∨ v = -(countRep n g • basisVec j)}

/-- The weight `b|x| + (1 - b)|y|` of a vector `(x, y)`. -/
noncomputable def countWeight (b : ℝ) (v : Fin 2 → ℤ) : ℝ :=
  b * |(v 0 : ℝ)| + (1 - b) * |(v 1 : ℝ)|

/-- The number of vectors `±ρ(g) e_j` of weight at most `X`. -/
noncomputable def orbitCount (n : ℤ) (b X : ℝ) : ℕ :=
  {v | v ∈ countOrbit n ∧ countWeight b v ≤ X}.ncard

/-- `ρ(T₁ᵏ T₂ˡ) e₁ = (1 - kln², -ln)`. -/
theorem countRep_zpow_mul_zpow_smul (n k l : ℤ) :
    countRep n (FreeGroup.of 0 ^ k * FreeGroup.of 1 ^ l) • basisVec 0 =
      ![1 - k * l * n ^ 2, -(l * n)] := by
  rw [_root_.map_mul, mul_smul, countGen_one_zpow_smul, countGen_zero_zpow_smul]
  ext i
  fin_cases i
  · simp
    ring
  · simp

/-- The set of vectors of weight at most `X` is finite, for `0 < b < 1`. -/
theorem finite_setOf_countWeight_le {b : ℝ} (hb0 : 0 < b) (hb1 : b < 1) (X : ℝ) :
    {v : Fin 2 → ℤ | countWeight b v ≤ X}.Finite := by
  set A : ℤ := ⌈X / b⌉
  set B : ℤ := ⌈X / (1 - b)⌉
  have hfin := ((Set.finite_Icc (-A) A).prod (Set.finite_Icc (-B) B)).preimage
    (f := fun v : Fin 2 → ℤ ↦ (v 0, v 1)) (fun v _ w _ h ↦ by
      simp only [Prod.mk.injEq] at h
      ext i; fin_cases i
      · exact h.1
      · exact h.2)
  refine hfin.subset fun v hv ↦ ?_
  simp only [Set.mem_ofPred_eq, countWeight] at hv
  have h0 : b * |(v 0 : ℝ)| ≤ X := by nlinarith [abs_nonneg (v 1 : ℝ)]
  have h1 : (1 - b) * |(v 1 : ℝ)| ≤ X := by nlinarith [abs_nonneg (v 0 : ℝ)]
  have h0' : |(v 0 : ℝ)| ≤ A := by
    rw [← le_div_iff₀' hb0] at h0
    exact h0.trans (Int.le_ceil _)
  have h1' : |(v 1 : ℝ)| ≤ B := by
    rw [← le_div_iff₀' (by linarith)] at h1
    exact h1.trans (Int.le_ceil _)
  rw [← Int.cast_abs] at h0' h1'
  have h0'' := abs_le.1 (Int.cast_le.1 h0')
  have h1'' := abs_le.1 (Int.cast_le.1 h1')
  simp only [Set.mem_preimage, Set.mem_prod, Set.mem_Icc]
  exact ⟨h0'', h1''⟩

/-- The pairs `1 ≤ k, l` with `kl ≤ M`. -/
def hyperbolaPairs (M : ℕ) : Finset (ℕ × ℕ) :=
  (Finset.Icc 1 M ×ˢ Finset.Icc 1 M).filter fun p ↦ p.1 * p.2 ≤ M

/-- **The pairs give distinct vectors of weight at most `n² M`.** -/
theorem card_pairs_le_orbitCount {n : ℤ} (hn : 2 ≤ n) {b : ℝ} (hb0 : 0 < b) (hb1 : b < 1)
    (M : ℕ) : (hyperbolaPairs M).card ≤ orbitCount n b (n ^ 2 * M) := by
  let f : ℕ × ℕ → Fin 2 → ℤ := fun p ↦ ![1 - p.1 * p.2 * n ^ 2, -(p.2 * n)]
  have hinj : Set.InjOn f (hyperbolaPairs M) := by
    intro p hp p' hp' h
    simp only [hyperbolaPairs, Finset.coe_filter, Finset.mem_product, Finset.mem_Icc,
      Set.mem_ofPred_eq] at hp hp'
    have h0 := congrFun h 0
    have h1 := congrFun h 1
    simp only [f, Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
    have hn0 : (n : ℤ) ≠ 0 := by omega
    have hl : (p.2 : ℤ) = p'.2 := by
      have : (p.2 : ℤ) * n = p'.2 * n := by linarith
      exact mul_right_cancel₀ hn0 this
    have hk : (p.1 : ℤ) = p'.1 := by
      rw [hl] at h0
      have hl0 : (p'.2 : ℤ) * n ^ 2 ≠ 0 := mul_ne_zero (by omega) (pow_ne_zero 2 hn0)
      have : (p.1 : ℤ) * (p'.2 * n ^ 2) = p'.1 * (p'.2 * n ^ 2) := by linarith
      exact mul_right_cancel₀ hl0 this
    exact Prod.ext (by exact_mod_cast hk) (by exact_mod_cast hl)
  rw [orbitCount, ← Set.ncard_coe_finset, ← hinj.ncard_image]
  refine Set.ncard_le_ncard (fun v hv ↦ ?_) ((finite_setOf_countWeight_le hb0 hb1 _).subset
    fun _ hv ↦ hv.2)
  obtain ⟨⟨k, l⟩, hp, rfl⟩ := hv
  simp only [hyperbolaPairs, Finset.coe_filter, Finset.mem_product, Finset.mem_Icc,
    Set.mem_ofPred_eq] at hp
  obtain ⟨⟨⟨hk1, -⟩, ⟨hl1, -⟩⟩, hkl⟩ := hp
  refine ⟨⟨FreeGroup.of 0 ^ (k : ℤ) * FreeGroup.of 1 ^ (l : ℤ), 0, Or.inl ?_⟩, ?_⟩
  · rw [countRep_zpow_mul_zpow_smul]
  · have hn2 : (4 : ℝ) ≤ (n : ℝ) ^ 2 := by
      have : (2 : ℝ) ≤ n := by exact_mod_cast hn
      nlinarith
    have hk : (1 : ℝ) ≤ k := by exact_mod_cast hk1
    have hl : (1 : ℝ) ≤ l := by exact_mod_cast hl1
    have hklM : (k : ℝ) * l ≤ M := by exact_mod_cast hkl
    have hnpos : (0 : ℝ) < n := by exact_mod_cast (show (0 : ℤ) < n by omega)
    simp only [countWeight, f, Matrix.cons_val_zero, Matrix.cons_val_one]
    push_cast
    have h1 : (1 : ℝ) ≤ k * l := by nlinarith
    have h2 : (4 : ℝ) ≤ k * l * n ^ 2 := by nlinarith
    have ha : |(1 : ℝ) - k * l * n ^ 2| = k * l * n ^ 2 - 1 := by
      rw [abs_of_nonpos (by linarith)]; ring
    have hb' : |-((l : ℝ) * n)| = l * n := by
      rw [abs_neg, abs_of_pos (by positivity)]
    rw [ha, hb']
    have hn' : (n : ℝ) ≤ n ^ 2 := by nlinarith
    have hln1 : (l : ℝ) * n ≤ l * n ^ 2 := mul_le_mul_of_nonneg_left hn' (by positivity)
    have hln2 : (l : ℝ) * n ^ 2 ≤ k * l * n ^ 2 := by
      have : 0 ≤ ((k : ℝ) - 1) * (l * n ^ 2) := mul_nonneg (by linarith) (by positivity)
      nlinarith
    have hln : (l : ℝ) * n ≤ k * l * n ^ 2 := hln1.trans hln2
    nlinarith

/-- The number of pairs `1 ≤ k, l` with `kl ≤ M` is `∑_{l ≤ M} ⌊M / l⌋`. -/
theorem card_hyperbolaPairs (M : ℕ) :
    (hyperbolaPairs M).card = ∑ l ∈ Finset.Icc 1 M, M / l := by
  rw [hyperbolaPairs, Finset.card_filter, Finset.sum_product_right]
  refine Finset.sum_congr rfl fun l hl ↦ ?_
  rw [Finset.mem_Icc] at hl
  rw [← Finset.card_filter]
  have : (Finset.Icc 1 M).filter (fun k ↦ (k, l).1 * (k, l).2 ≤ M) = Finset.Icc 1 (M / l) := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_Icc]
    rw [Nat.le_div_iff_mul_le hl.1]
    constructor
    · rintro ⟨⟨h1, -⟩, h2⟩
      exact ⟨h1, h2⟩
    · rintro ⟨h1, h2⟩
      exact ⟨⟨h1, by nlinarith⟩, h2⟩
  rw [this, Nat.card_Icc, Nat.add_sub_cancel]

/-- **`M log M - M ≤ N(n² M)`**, from the pairs `T₁ᵏ T₂ˡ` and the harmonic sum. -/
theorem mul_log_sub_le_orbitCount {n : ℤ} (hn : 2 ≤ n) {b : ℝ} (hb0 : 0 < b) (hb1 : b < 1)
    (M : ℕ) : (M : ℝ) * Real.log M - M ≤ orbitCount n b (n ^ 2 * M) := by
  rcases Nat.eq_zero_or_pos M with rfl | hM
  · simp
  have hcard := card_pairs_le_orbitCount hn hb0 hb1 M
  rw [card_hyperbolaPairs] at hcard
  have hcard' : (∑ l ∈ Finset.Icc 1 M, ((M / l : ℕ) : ℝ)) ≤ orbitCount n b (n ^ 2 * M) := by
    exact_mod_cast hcard
  have hterm : ∀ l ∈ Finset.Icc 1 M, (M : ℝ) * (l : ℝ)⁻¹ - 1 ≤ ((M / l : ℕ) : ℝ) := by
    intro l _
    rw [← Nat.floor_div_eq_div (K := ℝ), ← div_eq_mul_inv]
    exact (Nat.sub_one_lt_floor _).le
  have hsum := Finset.sum_le_sum hterm
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, Nat.card_Icc,
    Nat.add_sub_cancel] at hsum
  have hharm : Real.log (M + 1 : ℕ) ≤ ∑ l ∈ Finset.Icc 1 M, (l : ℝ)⁻¹ := by
    have := log_add_one_le_harmonic M
    rw [harmonic_eq_sum_Icc] at this
    push_cast at this ⊢
    exact this
  have hlog : Real.log M ≤ Real.log (M + 1 : ℕ) :=
    Real.log_le_log (by exact_mod_cast hM) (by push_cast; linarith)
  have hM' : (0 : ℝ) ≤ M := by positivity
  simp only [nsmul_eq_mul, mul_one] at hsum
  nlinarith

lemma orbitCount_mono {n : ℤ} {b : ℝ} (hb0 : 0 < b) (hb1 : b < 1) {X Y : ℝ} (h : X ≤ Y) :
    orbitCount n b X ≤ orbitCount n b Y :=
  Set.ncard_le_ncard (fun _ hv ↦ ⟨hv.1, hv.2.trans h⟩)
    ((finite_setOf_countWeight_le hb0 hb1 Y).subset fun _ hv ↦ hv.2)

/-- **The count grows at least like `X log X`**: for `n ≥ 2` and `0 < b < 1`, eventually
`X log X / (4n²) ≤ N(X)`, where `N(X)` is the number of vectors `±ρ(g) e_j` with
`b|x| + (1 - b)|y| ≤ X`. -/
theorem exists_mul_log_le_orbitCount {n : ℤ} (hn : 2 ≤ n) {b : ℝ} (hb0 : 0 < b) (hb1 : b < 1) :
    ∀ᶠ X in atTop, X * Real.log X / (4 * (n : ℝ) ^ 2) ≤ orbitCount n b X := by
  set N2 : ℝ := (n : ℝ) ^ 2 with hN2
  have hN2' : 4 ≤ N2 := by
    have : (2 : ℝ) ≤ n := by exact_mod_cast hn
    nlinarith
  refine eventually_atTop.2 ⟨Real.exp (2 * Real.log (2 * N2) + 2), fun X hX ↦ ?_⟩
  have hX0 : 0 < X := (Real.exp_pos _).trans_le hX
  have hlogX : 2 * Real.log (2 * N2) + 2 ≤ Real.log X := by
    rw [← Real.log_exp (2 * Real.log (2 * N2) + 2)]
    exact Real.log_le_log (Real.exp_pos _) hX
  have hlog2 : 0 < Real.log (2 * N2) := Real.log_pos (by linarith)
  set M : ℕ := ⌊X / N2⌋₊ with hM
  set Y : ℝ := X / (2 * N2) with hY
  have hYpos : 0 < Y := by positivity
  have hlogY : Real.log Y = Real.log X - Real.log (2 * N2) := by
    rw [hY, Real.log_div hX0.ne' (by positivity)]
  have hY1 : 1 ≤ Real.log Y := by rw [hlogY]; linarith
  have hYge : Real.exp 1 ≤ Y := by
    rw [← Real.exp_log hYpos]; exact Real.exp_le_exp.2 hY1
  have hY2 : 2 ≤ Y := le_trans (by linarith [Real.add_one_le_exp (1 : ℝ)]) hYge
  have hMY : Y ≤ M := by
    have h1 := Nat.sub_one_lt_floor (X / N2)
    rw [← hM] at h1
    have : X / N2 = 2 * Y := by rw [hY]; field_simp
    linarith
  have hMpos : (0 : ℝ) < M := hYpos.trans_le hMY
  have hlogM : Real.log Y ≤ Real.log M := Real.log_le_log hYpos hMY
  have hmono := orbitCount_mono (n := n) hb0 hb1 (show N2 * M ≤ X by
    have := Nat.floor_le (show 0 ≤ X / N2 by positivity)
    rw [← hM] at this
    rw [le_div_iff₀ (by positivity)] at this
    linarith)
  have hbound := mul_log_sub_le_orbitCount hn hb0 hb1 M
  rw [← hN2] at hbound
  have hcast : ((orbitCount n b (N2 * M) : ℕ) : ℝ) ≤ orbitCount n b X := by exact_mod_cast hmono
  have hkey : X * Real.log X / (4 * N2) ≤ Y * (Real.log Y - 1) := by
    rw [hY, hlogY, div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity)]
    have : X * Real.log X * (2 * N2) ≤ X * (Real.log X - Real.log (2 * N2) - 1) * (4 * N2) := by
      have h := mul_le_mul_of_nonneg_left (show Real.log X ≤ 2 * (Real.log X -
        Real.log (2 * N2) - 1) by linarith) (show 0 ≤ X * (2 * N2) by positivity)
      nlinarith
    linarith
  have hYM : Y * (Real.log Y - 1) ≤ M * (Real.log M - 1) :=
    mul_le_mul hMY (by linarith) (by linarith) hMpos.le
  calc X * Real.log X / (4 * N2) ≤ M * (Real.log M - 1) := hkey.trans hYM
    _ = M * Real.log M - M := by ring
    _ ≤ orbitCount n b (N2 * M) := hbound
    _ ≤ orbitCount n b X := hcast

end Matrix
