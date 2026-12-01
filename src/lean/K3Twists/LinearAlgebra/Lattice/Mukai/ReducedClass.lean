/-
Copyright (c) 2026 Chris Dare. All rights reserved.
Released under the MIT license.
-/
import K3Twists.LinearAlgebra.Lattice.Mukai.Eichler
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic.LinearCombination

/-!
# Reduced classes, the support inequality and shifts of the B-field

Let `b` be a symmetric real bilinear form on `N` (the Néron–Severi space with the intersection
form), `ω ∈ N` with `ω² > 0` and `β ∈ N`. The **reduced class** of `v = (r, D, s)` is
`(r, δ_β, ς_β)` with

  `δ_β(v) = ω·D - r β·ω`,    `ς_β(v) = s - β·D + ½β² r`

(`Mukai.reducedDelta`, `Mukai.reducedVarsigma`). The central charge of `σ_{β, tω}` is
`a r - ς_β + itδ_β` with `a = ½t²ω²`.

* `Mukai.selfPairing_eq_reduced`: `v² = (D - rβ)² - 2rς_β`.
* `Mukai.mul_reducedVarsigma_le`, **the support inequality**: if `N` satisfies the Hodge index
  inequality at `ω` (`x² ω² ≤ (x·ω)²`, which holds when the form has signature `(1, ρ - 1)`), then
  `v² ≥ -2` implies `r ς_β(v) ≤ 1 + ¼κ δ_β(v)²` for every real `β`, with `κ = 2/ω²`. Every stable
  object of a stability condition on a K3 surface has `v² ≥ -2` (Bridgeland,
  arXiv:math/0307164, Lemma 5.1).
* `Mukai.reducedDelta_add_smul` and `Mukai.reducedVarsigma_add_smul`, **the shift along `ω`**:
  `δ_{β+ηω} = δ_β - 2ηr/κ` and `ς_{β+ηω} = ς_β - ηδ_β + η²r/κ`.
* **Shifts orthogonal to a polarization.** For `γ` with `γ·H = 0` and `2q = γ²`, the shifted class
  `v·e^{-γ} = tensorLine (-γ) q v` has the same rank, the same degree `D·H` and the same square
  (`Mukai.tensorLine_neg_fst`, `Mukai.tensorLine_neg_degree`, `Mukai.mukaiForm_tensorLine_neg`),
  and `(e^γ Ω, v) = (Ω, v·e^{-γ})` for every `Ω` (`Mukai.pairing_tensorLine_left`): the charge
  at `β + γ` is the charge at `β` of the shifted class. The discrepancy
  `e(v) = rs - (D·H)²/(2H²)` of the shifted class is `½(D^⊥ - rγ)² - ½v²`, where
  `D^⊥ = D - (D·H/H²)H` (`Mukai.discrepancy_tensorLine_neg`); with `⟨x, y⟩ = -x·y` on `H^⊥`
  and `m = D^⊥/r`, this is `e^γ(v) = -½r²|m - γ|² - ½v²`.
* In an inner product space (`H^⊥` with `⟨x, y⟩ = -x·y`): `-½|m - γ|² = -½|m|² + ⟨m, γ⟩ - ½|γ|²`,
  so the differences `ε^γ_G - ε^γ_{G'}` are `ε_G - ε_{G'} + ⟨m_G - m_{G'}, γ⟩`
  (`Mukai.shiftEps_sub_shiftEps`), and the bounds `-e^γ ≤ ½ρ²(|m| + |γ|)² + ½ max(v², 0)` and
  `|s + ⟨γ, ρm⟩| ≤ |s| + ρ|m||γ|` (`Mukai.neg_shiftDiscrepancy_le`, `Mukai.abs_add_inner_le`).
-/

namespace Mukai

variable {N : Type*} [AddCommGroup N] [Module ℝ N] (b : N →ₗ[ℝ] N →ₗ[ℝ] ℝ)

/-- `δ_β(v) = ω·D - r β·ω`. -/
def reducedDelta (ω β : N) (v : MukaiLattice ℝ N) : ℝ := b ω v.2.1 - v.1 * b β ω

/-- `ς_β(v) = s - β·D + ½β² r`. -/
noncomputable def reducedVarsigma (β : N) (v : MukaiLattice ℝ N) : ℝ :=
  v.2.2 - b β v.2.1 + b β β / 2 * v.1

variable {b}

/-- `v² = (D - rβ)² - 2rς_β`. -/
theorem selfPairing_eq_reduced (hb : ∀ x y, b x y = b y x) (β : N) (v : MukaiLattice ℝ N) :
    selfPairing b v = b (v.2.1 - v.1 • β) (v.2.1 - v.1 • β) - 2 * v.1 * reducedVarsigma b β v := by
  simp only [selfPairing, pairing, reducedVarsigma, map_sub, map_smul, LinearMap.sub_apply,
    LinearMap.smul_apply, smul_eq_mul, hb v.2.1 β]
  ring

/-- **The support inequality.** If `ω² > 0` and `x²ω² ≤ (x·ω)²` for all `x` (the Hodge index
theorem), then `v² ≥ -2` implies `r ς_β(v) ≤ 1 + ¼κδ_β(v)²` with `κ = 2/ω²`. -/
theorem mul_reducedVarsigma_le (hb : ∀ x y, b x y = b y x) {ω : N} (hω : 0 < b ω ω)
    (hodge : ∀ x, b x x * b ω ω ≤ b x ω ^ 2) (β : N) {v : MukaiLattice ℝ N}
    (hv : -2 ≤ selfPairing b v) :
    v.1 * reducedVarsigma b β v ≤ 1 + (2 / b ω ω) * reducedDelta b ω β v ^ 2 / 4 := by
  rw [selfPairing_eq_reduced hb β] at hv
  set x := v.2.1 - v.1 • β
  have hx : b x ω = reducedDelta b ω β v := by
    simp only [x, reducedDelta, map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply,
      smul_eq_mul, hb v.2.1 ω]
  have h := hodge x
  rw [hx] at h
  have h2 : b x x ≤ reducedDelta b ω β v ^ 2 / b ω ω := by rwa [le_div_iff₀ hω]
  have e : (2 / b ω ω) * reducedDelta b ω β v ^ 2 / 4 = reducedDelta b ω β v ^ 2 / b ω ω / 2 := by
    field_simp
    ring
  rw [e]
  linarith

/-- **The shift along `ω`, for `δ`:** `δ_{β+ηω} = δ_β - 2ηr/κ`, with `2/κ = ω²`. -/
theorem reducedDelta_add_smul (ω β : N) (η : ℝ)
    (v : MukaiLattice ℝ N) :
    reducedDelta b ω (β + η • ω) v = reducedDelta b ω β v - η * v.1 * b ω ω := by
  simp only [reducedDelta, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
    smul_eq_mul]
  ring

/-- **The shift along `ω`, for `ς`:** `ς_{β+ηω} = ς_β - ηδ_β + η²r/κ`, with `1/κ = ω²/2`. -/
theorem reducedVarsigma_add_smul (hb : ∀ x y, b x y = b y x) (ω β : N) (η : ℝ)
    (v : MukaiLattice ℝ N) :
    reducedVarsigma b (β + η • ω) v =
      reducedVarsigma b β v - η * reducedDelta b ω β v + η ^ 2 * v.1 * b ω ω / 2 := by
  simp only [reducedVarsigma, reducedDelta, map_add, map_smul, LinearMap.add_apply,
    LinearMap.smul_apply, smul_eq_mul, hb ω β]
  ring

/-! ### Shifts orthogonal to a polarization -/

/-- The shifted class `v·e^{-γ}` has the rank of `v`. -/
@[simp] lemma tensorLine_neg_fst (γ : N) (q : ℝ) (v : MukaiLattice ℝ N) :
    (tensorLine b (-γ) q v).1 = v.1 := rfl

/-- For `γ·H = 0`, the shifted class has the degree `D·H` of `v`. -/
theorem tensorLine_neg_degree {H γ : N} (hγ : b γ H = 0) (q : ℝ) (v : MukaiLattice ℝ N) :
    b (tensorLine b (-γ) q v).2.1 H = b v.2.1 H := by
  simp [hγ]

/-- For `2q = γ²`, the shifted class has the square of `v`. -/
theorem mukaiForm_tensorLine_neg (hb : ∀ x y, b x y = b y x) {γ : N} {q : ℝ}
    (hq : 2 * q = b γ γ) (v w : MukaiLattice ℝ N) :
    mukaiForm b (tensorLine b (-γ) q v) (tensorLine b (-γ) q w) = mukaiForm b v w :=
  mukaiForm_tensorLine b hb (by simpa using hq) v w

/-- `e^{-γ} e^γ = 1` on the Mukai lattice, for `2q = γ²`. -/
lemma tensorLine_neg_tensorLine (hb : ∀ x y, b x y = b y x) {γ : N} {q : ℝ}
    (hq : 2 * q = b γ γ) (v : MukaiLattice ℝ N) :
    tensorLine b γ q (tensorLine b (-γ) q v) = v := by
  have h := tensorLine_mul b hb γ (-γ) q q
  rw [add_neg_cancel, show q + q + b γ (-γ) = 0 by simp; linarith, tensorLine_zero] at h
  exact (LinearMap.congr_fun h v)

/-- **The charge at `β + γ` is the charge at `β` of the shifted class:**
`(e^γ Ω, v) = (Ω, v·e^{-γ})`, for `2q = γ²`. -/
theorem pairing_tensorLine_left (hb : ∀ x y, b x y = b y x) {γ : N} {q : ℝ}
    (hq : 2 * q = b γ γ) (Ω v : MukaiLattice ℝ N) :
    pairing b (tensorLine b γ q Ω) v = pairing b Ω (tensorLine b (-γ) q v) := by
  conv_lhs => rw [← tensorLine_neg_tensorLine hb hq v]
  exact mukaiForm_tensorLine b hb hq Ω _

variable (b) in
/-- The discrepancy `e(v) = rs - (D·H)²/(2H²)`; in Picard rank one, `rs - dc²`. -/
noncomputable def discrepancy (H : N) (v : MukaiLattice ℝ N) : ℝ :=
  v.1 * v.2.2 - b v.2.1 H ^ 2 / (2 * b H H)

variable (b) in
/-- The component `D^⊥ = D - (D·H/H²)H` of `D` orthogonal to `H`. -/
noncomputable def orthogonalPart (H D : N) : N := D - (b D H / b H H) • H

/-- **The discrepancy of the shifted class.** For `γ·H = 0`, `H² ≠ 0` and `2q = γ²`,
`e(v·e^{-γ}) = ½(D^⊥ - rγ)² - ½v²`. -/
theorem discrepancy_tensorLine_neg (hb : ∀ x y, b x y = b y x) {H γ : N} (hH : b H H ≠ 0)
    (hγ : b γ H = 0) {q : ℝ} (hq : 2 * q = b γ γ) (v : MukaiLattice ℝ N) :
    discrepancy b H (tensorLine b (-γ) q v) =
      b (orthogonalPart b H v.2.1 - v.1 • γ) (orthogonalPart b H v.2.1 - v.1 • γ) / 2 -
        selfPairing b v / 2 := by
  have hγ' : b H γ = 0 := by rw [hb]; exact hγ
  simp only [discrepancy, orthogonalPart, tensorLine_apply, selfPairing, pairing, map_sub, map_smul,
    map_add, map_neg, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.add_apply,
    LinearMap.neg_apply, smul_eq_mul, hγ, hγ', hb H v.2.1, hb γ v.2.1]
  field_simp
  linear_combination (v.1 ^ 2 * b H H) * hq

/-! ### The shift lemma in an inner product space -/

section Inner

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- `ε^γ(m, v²) = -½|m - γ|² - v²/(2ρ²)`, the normalized discrepancy of a shifted bundle of
slope vector `m` and rank `ρ`. -/
noncomputable def shiftEps (ρ vsq : ℝ) (m γ : E) : ℝ := -‖m - γ‖ ^ 2 / 2 - vsq / (2 * ρ ^ 2)

/-- `ε^γ = ε^0 + ⟨m, γ⟩ - ½|γ|²`. -/
theorem shiftEps_eq (ρ vsq : ℝ) (m γ : E) :
    shiftEps ρ vsq m γ = shiftEps ρ vsq m 0 + inner ℝ m γ - ‖γ‖ ^ 2 / 2 := by
  simp only [shiftEps, sub_zero, norm_sub_sq_real]
  ring

/-- **Differences of shifted discrepancies.**
`ε^γ_G - ε^γ_{G'} = ε_G - ε_{G'} + ⟨m_G - m_{G'}, γ⟩`. -/
theorem shiftEps_sub_shiftEps (ρ ρ' vsq vsq' : ℝ) (m m' γ : E) :
    shiftEps ρ vsq m γ - shiftEps ρ' vsq' m' γ =
      shiftEps ρ vsq m 0 - shiftEps ρ' vsq' m' 0 + inner ℝ (m - m') γ := by
  rw [shiftEps_eq, shiftEps_eq ρ', inner_sub_left]
  ring

/-- `-e^γ = ½ρ²|m - γ|² + ½v²`, the negative of the discrepancy of the shifted class. -/
noncomputable def negShiftDiscrepancy (ρ vsq : ℝ) (m γ : E) : ℝ :=
  ρ ^ 2 * ‖m - γ‖ ^ 2 / 2 + vsq / 2

omit [InnerProductSpace ℝ E] in
/-- **The bound on the shifted discrepancy:** `-e^γ ≤ ½ρ²(|m| + |γ|)² + ½ max(v², 0)`. -/
theorem neg_shiftDiscrepancy_le (ρ vsq : ℝ) (m γ : E) :
    negShiftDiscrepancy ρ vsq m γ ≤ ρ ^ 2 * (‖m‖ + ‖γ‖) ^ 2 / 2 + max vsq 0 / 2 := by
  unfold negShiftDiscrepancy
  have h1 : ‖m - γ‖ ^ 2 ≤ (‖m‖ + ‖γ‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le m γ) 2
  have h2 : vsq ≤ max vsq 0 := le_max_left _ _
  have h3 : ρ ^ 2 * ‖m - γ‖ ^ 2 ≤ ρ ^ 2 * (‖m‖ + ‖γ‖) ^ 2 :=
    mul_le_mul_of_nonneg_left h1 (sq_nonneg ρ)
  linarith

/-- **The bound on the shifted third coordinate:** `|s + ⟨γ, ρm⟩| ≤ |s| + ρ|m||γ|` for `ρ ≥ 0`. -/
theorem abs_add_inner_le {ρ : ℝ} (hρ : 0 ≤ ρ) (s : ℝ) (m γ : E) :
    |s + inner ℝ γ (ρ • m)| ≤ |s| + ρ * ‖m‖ * ‖γ‖ := by
  refine (abs_add_le _ _).trans (add_le_add le_rfl ?_)
  rw [inner_smul_right, abs_mul, abs_of_nonneg hρ, mul_assoc, mul_comm ‖m‖]
  exact mul_le_mul_of_nonneg_left (abs_real_inner_le_norm γ m) hρ

end Inner

end Mukai
