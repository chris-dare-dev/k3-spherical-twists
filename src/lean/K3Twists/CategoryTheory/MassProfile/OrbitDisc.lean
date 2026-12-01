/-
Copyright (c) 2026 Chris Dare. All rights reserved.
Released under the MIT license.
-/
import K3Twists.CategoryTheory.MassProfile.Basic
import K3Twists.LinearAlgebra.Matrix.QuadraticPencil

/-!
# The mass metric on an orbit disc is half the hyperbolic metric

Fix a stability condition `σ`. An element `G ∈ GL⁺₂(ℝ)` acting on `σ` replaces the central charge
`Z` by `G Z` and keeps every Harder–Narasimhan filtration, so modulo rotations and scaling the
orbit of `σ` is the disc of positive definite `2 × 2` matrices `Q = Gᵀ G` up to scale, and an
object `E` with central charges `z_1, …, z_k ∈ ℝ²` of its semistable factors at `σ` has mass
`m_Q(E) = Σ_j √(z_jᵀ Q z_j)` at the point `Q` (`Profile.discMass`).

**Theorem** (`Profile.halfHilbertEDist_discMass`). Let `S` be a set of objects, each with a
nonempty list of nonzero edges, and suppose that `S` contains objects with one edge in a dense set
of directions (on a K3 surface: a semistable spherical object in each root class, whose central
charges have dense directions). Then the half-Hilbert pseudometric over `S` between the masses at
`Q` and `Q'` is

  `d_S(Q, Q') = ¼ log (λ_max / λ_min)`,

with `λ_min ≤ λ_max` the eigenvalues of `Q⁻¹ Q'`. This is half the hyperbolic distance of the disc
in the curvature `-1` normalization `½ log (λ_max / λ_min)`.

The proof is the linear algebra of `LinearAlgebra/Matrix/QuadraticPencil.lean`: every quotient
`m_{Q'}(E)/m_Q(E)` lies in `[√λ_min, √λ_max]` (a quotient of sums lies between the extreme
quotients), and the objects with one edge approach both ends. The general step, that the Hilbert
pseudometric is `log M - log m` when the ratios fill `[m, M]` up to its ends, is
`hilbertEDist_eq_ofReal_log_sub`.

The statement about stability conditions needs the existence of a semistable spherical object in
every root class (published for K3 surfaces by Kikuta, Koseki and Ouchi) and the density of the
directions of the central charges of roots; neither is formalized, so they enter as the hypothesis
`hsingle` and `Matrix.DenseDirections`.
-/

open Real Set
open scoped NNReal ENNReal Matrix

variable {ι : Type*}

/-- **The Hilbert pseudometric from the range of the ratios.** For functions positive on `s`, if
the ratios `y/x` lie in `[m, M]` with `m > 0` and come arbitrarily close to both ends, then
`d_H(x, y) = log M - log m`. -/
theorem hilbertEDist_eq_ofReal_log_sub {s : Set ι} {x y : ι → ℝ} (hx : ∀ i ∈ s, 0 < x i)
    (hy : ∀ i ∈ s, 0 < y i) {m M : ℝ} (hm : 0 < m)
    (hle : ∀ i ∈ s, m ≤ y i / x i ∧ y i / x i ≤ M) (hM : ∀ a < M, ∃ i ∈ s, a < y i / x i)
    (hm' : ∀ b, m < b → ∃ i ∈ s, y i / x i < b) :
    hilbertEDist s x y = ENNReal.ofReal (log M - log m) := by
  have hterm : ∀ i ∈ s, ∀ j ∈ s, (log (x i) - log (y i)) - (log (x j) - log (y j)) =
      log (y j / x j) - log (y i / x i) := by
    intro i hi j hj
    rw [log_div (hy j hj).ne' (hx j hj).ne', log_div (hy i hi).ne' (hx i hi).ne']
    ring
  have hrpos : ∀ i ∈ s, 0 < y i / x i := fun i hi ↦ div_pos (hy i hi) (hx i hi)
  refine le_antisymm (hilbertEDist_le_iff.2 fun i hi j hj ↦ ?_) ?_
  · rw [hterm i hi j hj]
    refine ENNReal.ofReal_le_ofReal (sub_le_sub ?_ ?_)
    · exact log_le_log (hrpos j hj) (hle j hj).2
    · exact log_le_log hm (hle i hi).1
  · by_contra hlt
    rw [not_le] at hlt
    set H := hilbertEDist s x y
    have htop : H ≠ ⊤ := ne_top_of_lt hlt
    have hHL : H.toReal < log M - log m := by
      rw [← ENNReal.ofReal_toReal htop] at hlt
      exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg ENNReal.toReal_nonneg).1 hlt
    set δ := (log M - log m - H.toReal) / 2
    have hδ : 0 < δ := by simp only [δ]; linarith
    obtain ⟨j₀, hj₀, -⟩ := hM (M - 1) (by linarith)
    have hMpos : 0 < M := (hrpos j₀ hj₀).trans_le (hle j₀ hj₀).2
    obtain ⟨j, hj, hjM⟩ := hM (exp (log M - δ)) (by
      rw [exp_sub, exp_log hMpos]; exact div_lt_self hMpos (one_lt_exp_iff.2 hδ))
    obtain ⟨i, hi, him⟩ := hm' (exp (log m + δ)) (by
      rw [exp_add, exp_log hm]; exact lt_mul_of_one_lt_right hm (one_lt_exp_iff.2 hδ))
    have h1 : log M - δ < log (y j / x j) := by
      rw [← log_exp (log M - δ)]; exact log_lt_log (exp_pos _) hjM
    have h2 : log (y i / x i) < log m + δ := by
      rw [← log_exp (log m + δ)]; exact log_lt_log (hrpos i hi) him
    have hle' := le_hilbertEDist (x := x) (y := y) hi hj
    rw [hterm i hi j hj, ENNReal.ofReal_le_iff_le_toReal htop] at hle'
    simp only [δ] at h1 h2
    linarith

namespace Profile

variable {Obj : Type*}

/-- **The mass on an orbit disc**: an object `E` with central charges `z E j ∈ ℝ²`,
`j < n E`, of its semistable factors has mass `Σ_j √(z_jᵀ Q z_j)` at the point `Q` of the
disc. -/
noncomputable def discMass (n : Obj → ℕ) (z : (E : Obj) → Fin (n E) → Fin 2 → ℝ)
    (Q : Matrix (Fin 2) (Fin 2) ℝ) : Profile Obj :=
  ofFun fun E ↦ ⟨∑ j, √(z E j ⬝ᵥ Q *ᵥ z E j), Finset.sum_nonneg fun _ _ ↦ sqrt_nonneg _⟩

@[simp]
lemma coe_discMass_apply (n : Obj → ℕ) (z : (E : Obj) → Fin (n E) → Fin 2 → ℝ)
    (Q : Matrix (Fin 2) (Fin 2) ℝ) (E : Obj) :
    (discMass n z Q E : ℝ) = ∑ j, √(z E j ⬝ᵥ Q *ᵥ z E j) :=
  rfl

variable {n : Obj → ℕ} {z : (E : Obj) → Fin (n E) → Fin 2 → ℝ} {Q Q' : Matrix (Fin 2) (Fin 2) ℝ}

/-- **The quotient of masses lies in `[√λ_min, √λ_max]`** for an object with a nonempty list of
nonzero edges. -/
theorem discMass_ratio_mem (hQ : Q.PosDef) (hQ' : Q'.PosDef) {E : Obj} (hn : 0 < n E)
    (hz : ∀ j, z E j ≠ 0) :
    √(Q.pencilMin Q') ≤ (discMass n z Q' E : ℝ) / discMass n z Q E ∧
      (discMass n z Q' E : ℝ) / discMass n z Q E ≤ √(Q.pencilMax Q') := by
  have hs : (Finset.univ : Finset (Fin (n E))).Nonempty := ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  rw [coe_discMass_apply, coe_discMass_apply]
  exact ⟨Matrix.sqrt_pencilMin_le_sum_div_sum hQ hQ' hs fun j _ ↦ hz j,
    Matrix.sum_div_sum_le_sqrt_pencilMax hQ hQ' hs fun j _ ↦ hz j⟩

lemma discMass_pos (hQ : Q.PosDef) {E : Obj} (hn : 0 < n E) (hz : ∀ j, z E j ≠ 0) :
    (0 : ℝ) < discMass n z Q E := by
  rw [coe_discMass_apply]
  exact Finset.sum_pos (fun j _ ↦ sqrt_pos.2 (hQ.quad_pos (hz j))) ⟨⟨0, hn⟩, Finset.mem_univ _⟩

/-- **The mass metric on an orbit disc is half the hyperbolic metric.** Over a set `S` of objects
with nonempty lists of nonzero edges, containing objects with one edge `w k` for a family `w` of
dense directions, `d_S(m_Q, m_{Q'}) = ¼ log (λ_max / λ_min)` for the roots `λ_min ≤ λ_max` of
`det (Q' - t Q)`, the eigenvalues of `Q⁻¹ Q'`. -/
theorem halfHilbertEDist_discMass (hQ : Q.PosDef) (hQ' : Q'.PosDef) {S : Set Obj}
    (hn : ∀ E ∈ S, 0 < n E) (hz : ∀ E ∈ S, ∀ j, z E j ≠ 0) {κ : Type*} {w : κ → Fin 2 → ℝ}
    (hw : ∀ k, w k ≠ 0) (hd : Matrix.DenseDirections w)
    (hsingle : ∀ k, ∃ E ∈ S, ∀ P : Matrix (Fin 2) (Fin 2) ℝ,
      (discMass n z P E : ℝ) = √(w k ⬝ᵥ P *ᵥ w k)) :
    halfHilbertEDist S (discMass n z Q) (discMass n z Q') =
      ENNReal.ofReal (1 / 4 * log (Q.pencilMax Q' / Q.pencilMin Q')) := by
  have hmin := Matrix.pencilMin_pos hQ hQ'
  have hmax := hmin.trans_le (Matrix.pencilMin_le_pencilMax hQ hQ')
  -- the single-edge objects realize the single quotients
  have hratio : ∀ k, ∃ E ∈ S, (discMass n z Q' E : ℝ) / discMass n z Q E =
      √(Q.ratio Q' (w k)) := by
    intro k
    obtain ⟨E, hE, hEm⟩ := hsingle k
    exact ⟨E, hE, by rw [hEm, hEm, Matrix.ratio, sqrt_div' _ (hQ.quad_pos (hw k)).le]⟩
  have hne : Nonempty κ := by
    obtain ⟨v, hv, -⟩ := Matrix.exists_ratio_eq_pencilMax hQ hQ'
    exact ⟨(hd v hv 1 one_pos).choose⟩
  have hbdd : BddAbove (range fun k ↦ √(Q.ratio Q' (w k))) :=
    ⟨√(Q.pencilMax Q'), by
      rintro _ ⟨k, rfl⟩; exact sqrt_le_sqrt (Matrix.ratio_le_pencilMax hQ hQ' (hw k))⟩
  have hbdd' : BddBelow (range fun k ↦ √(Q.ratio Q' (w k))) :=
    ⟨0, by rintro _ ⟨k, rfl⟩; exact sqrt_nonneg _⟩
  have hH := hilbertEDist_eq_ofReal_log_sub (s := S) (x := fun E ↦ (discMass n z Q E : ℝ))
    (y := fun E ↦ (discMass n z Q' E : ℝ)) (fun E hE ↦ discMass_pos hQ (hn E hE) (hz E hE))
    (fun E hE ↦ discMass_pos hQ' (hn E hE) (hz E hE)) (sqrt_pos.2 hmin)
    (fun E hE ↦ discMass_ratio_mem hQ hQ' (hn E hE) (hz E hE)) (fun a ha ↦ ?_) (fun b hb ↦ ?_)
  · rw [halfHilbertEDist, hH, log_sqrt hmax.le, log_sqrt hmin.le, log_div hmax.ne' hmin.ne',
      ← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_div_of_pos (by norm_num)]
    congr 1
    ring
  · rw [← Matrix.iSup_sqrt_ratio hw hd hQ hQ'] at ha
    obtain ⟨k, hk⟩ := exists_lt_of_lt_ciSup ha
    obtain ⟨E, hE, hEk⟩ := hratio k
    exact ⟨E, hE, hEk ▸ hk⟩
  · rw [← Matrix.iInf_sqrt_ratio hw hd hQ hQ'] at hb
    obtain ⟨k, hk⟩ := exists_lt_of_ciInf_lt hb
    obtain ⟨E, hE, hEk⟩ := hratio k
    exact ⟨E, hE, hEk ▸ hk⟩

end Profile
