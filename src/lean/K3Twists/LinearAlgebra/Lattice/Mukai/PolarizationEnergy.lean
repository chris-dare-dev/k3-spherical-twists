/-
Copyright (c) 2026 Chris Dare. All rights reserved.
Released under the MIT license.
-/
import K3Twists.LinearAlgebra.Lattice.Mukai.PeriodRecovery
import K3Twists.LinearAlgebra.Lattice.Mukai.Support

/-!
# The polarization triple and its energy

Let `(N, q)` be a real quadratic module and `D ∈ N` with `q(D) > 0`, the class `ℓ` of a very
ample line bundle `L` with `q(ℓ) = ℓ²/2`. On the Mukai lattice of `(N, q)` take the three roots

```
a = v(𝒪) = (1, 0, 1),   b₁ = v(L) = (1, D, q(D) + 1),   b₃ = v(L²) = (1, 2D, 4q(D) + 1).
```

* `pairing_lineBundle_zero_eq`, `pairing_lineBundle_zero_lt_neg_two` — `⟪a, b₁⟫ = -2 - q(D)`,
  which is `< -2`.
* `linearIndependent_polarizationTriple`, `det_polarizationTriple` — the three are linearly
  independent; their co-ordinate determinant is `2q(D) = ℓ²`.
* `mem_span_polarizationTriple_iff` — their span is `H⁰ ⊕ ℝD ⊕ H⁴`, the classes `(r, tD, s)`.
* `sigPos_restrict_span_polarizationTriple` — the Mukai form on the span has exactly two
  positive directions; with `⟪a, a⟫ = -2 < 0` and dimension three it has signature `(2, 1)`.
* `threeRootEnergy B Z a b₁ b₃ = ‖Z b₁‖² + ‖Z b₂‖² + ‖Z b₃‖²` with `b₂ = b₁ + ⟪a, b₁⟫ a` the
  reflection of `b₁` in `a`; `isSpherical_reflect_polarizationTriple` says `b₂` is a root, and
  `polarizationEnergy q D Z` is the energy of the triple.

The triple satisfies the standing hypotheses on three roots `a, b₁, b₃` with `|⟪a, b₁⟫| > 2`
spanning a subspace of signature `(2, 1)`.
-/

open Module

namespace Mukai

/-! ### The energy of three roots -/

section Energy

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- The energy `‖Z b₁‖² + ‖Z b₂‖² + ‖Z b₃‖²` of three roots, where `b₂ = b₁ + B(a, b₁) a` is the
reflection of `b₁` in the root `a`. -/
noncomputable def threeRootEnergy (B : LinearMap.BilinForm ℝ V) (Z : V →ₗ[ℝ] ℂ) (a b₁ b₃ : V) : ℝ :=
  ‖Z b₁‖ ^ 2 + ‖Z (b₁ + B a b₁ • a)‖ ^ 2 + ‖Z b₃‖ ^ 2

theorem threeRootEnergy_nonneg (B : LinearMap.BilinForm ℝ V) (Z : V →ₗ[ℝ] ℂ) (a b₁ b₃ : V) :
    0 ≤ threeRootEnergy B Z a b₁ b₃ := by
  unfold threeRootEnergy; positivity

end Energy

variable {N : Type*} [AddCommGroup N] [Module ℝ N] (q : QuadraticForm ℝ N)

/-- The triple `v(𝒪), v(L), v(L²)` for `c₁(L) = D`. -/
noncomputable def polarizationTriple (D : N) : Fin 3 → MukaiLattice ℝ N :=
  ![lineBundle q 0, lineBundle q D, lineBundle q ((2 : ℝ) • D)]

/-- The energy of the polarization triple at the charge `Z`. -/
noncomputable def polarizationEnergy (D : N) (Z : MukaiLattice ℝ N →ₗ[ℝ] ℂ) : ℝ :=
  threeRootEnergy (mukaiForm q.polarBilin) Z (lineBundle q 0) (lineBundle q D)
    (lineBundle q ((2 : ℝ) • D))

/-- `⟪v(𝒪), v(L)⟫ = -2 - q(D)`. -/
theorem pairing_lineBundle_zero_eq (D : N) :
    pairing q.polarBilin (lineBundle q 0) (lineBundle q D) = -2 - q D := by
  rw [pairing_lineBundle, zero_sub, QuadraticMap.map_neg]; ring

/-- `⟪v(𝒪), v(L)⟫ < -2` for an ample class. -/
theorem pairing_lineBundle_zero_lt_neg_two {D : N} (hD : 0 < q D) :
    pairing q.polarBilin (lineBundle q 0) (lineBundle q D) < -2 := by
  rw [pairing_lineBundle_zero_eq]; linarith

/-- The reflection `b₂ = b₁ + ⟪a, b₁⟫ a` of `v(L)` in `v(𝒪)` is a root. -/
theorem isSpherical_reflect_polarizationTriple (D : N) :
    IsSpherical q.polarBilin (lineBundle q D +
      mukaiForm q.polarBilin (lineBundle q 0) (lineBundle q D) • lineBundle q 0) := by
  have hB : ∀ x y, mukaiForm q.polarBilin x y = mukaiForm q.polarBilin y x :=
    mukaiForm_comm _ fun x y => QuadraticMap.polar_comm q x y
  have h := BilinearForm.apply_add_smul_self_eq_neg_two (mukaiForm q.polarBilin) hB
    (s := lineBundle q 0) (v := lineBundle q D) (isSpherical_lineBundle q 0)
    (isSpherical_lineBundle q D)
  rw [IsSpherical, ← mukaiForm_self]; exact h

theorem quadraticForm_two_smul (D : N) : q ((2 : ℝ) • D) = 4 * q D := by
  rw [QuadraticMap.map_smul]; norm_num

/-- The three roots `v(𝒪), v(L), v(L²)` are linearly independent when `q(D) ≠ 0`. -/
theorem linearIndependent_polarizationTriple {D : N} (hD : q D ≠ 0) :
    LinearIndependent ℝ (polarizationTriple q D) := by
  have hD0 : D ≠ 0 := by rintro rfl; simp at hD
  rw [Fintype.linearIndependent_iff]
  intro g hg
  simp only [polarizationTriple, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, lineBundle_def,
    quadraticForm_two_smul, QuadraticMap.map_zero, Prod.smul_mk, smul_eq_mul, Prod.mk_add_mk,
    smul_zero, zero_add, Prod.mk_eq_zero, smul_smul, ← add_smul] at hg
  obtain ⟨h1, h2, h3⟩ := hg
  have h2' : g 1 + g 2 * 2 = 0 := by
    rcases smul_eq_zero.1 h2 with h | h
    · exact h
    · exact absurd h hD0
  have h4 : (g 1 + 4 * g 2) * q D = 0 := by linear_combination h3 - h1
  have h5 : g 1 + 4 * g 2 = 0 := by
    rcases mul_eq_zero.1 h4 with h | h
    · exact h
    · exact absurd h hD
  have hg2 : g 2 = 0 := by linarith
  have hg1 : g 1 = 0 := by linarith
  have hg0 : g 0 = 0 := by linarith
  intro i; fin_cases i <;> assumption

/-- The determinant of the co-ordinates of `v(𝒪), v(L), v(L²)` in the basis `(1, 0, 0)`,
`(0, D, 0)`, `(0, 0, 1)` is `2q(D) = ℓ²`. -/
theorem det_polarizationTriple (D : N) :
    Matrix.det !![(1 : ℝ), 0, 1; 1, 1, q D + 1; 1, 2, 4 * q D + 1] = 2 * q D := by
  rw [Matrix.det_fin_three]; simp; ring

/-- **The span of the triple is `H⁰ ⊕ ℝD ⊕ H⁴`.** -/
theorem mem_span_polarizationTriple_iff {D : N} (hD : q D ≠ 0) (v : MukaiLattice ℝ N) :
    v ∈ Submodule.span ℝ (Set.range (polarizationTriple q D)) ↔
      ∃ r t s : ℝ, v = (r, t • D, s) := by
  constructor
  · intro hv
    obtain ⟨g, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).1 hv
    refine ⟨g 0 + g 1 + g 2, g 1 + g 2 * 2, g 0 + g 1 * (q D + 1) + g 2 * (4 * q D + 1), ?_⟩
    simp only [polarizationTriple, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, lineBundle_def,
      quadraticForm_two_smul, QuadraticMap.map_zero, Prod.smul_mk, smul_eq_mul, Prod.mk_add_mk,
      smul_zero, zero_add, smul_smul, ← add_smul]
    ring_nf
  · rintro ⟨r, t, s, rfl⟩
    -- `(r, tD, s) = x a + y b₁ + z b₃`, solving the three linear equations.
    set z : ℝ := ((s - r) / q D - t) / 2
    rw [Submodule.mem_span_range_iff_exists_fun]
    refine ⟨![r - (t - 2 * z) - z, t - 2 * z, z], ?_⟩
    simp only [polarizationTriple, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, lineBundle_def,
      quadraticForm_two_smul, QuadraticMap.map_zero, Prod.smul_mk, smul_eq_mul, Prod.mk_add_mk,
      smul_zero, zero_add, smul_smul, ← add_smul]
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · simp only; ring
    · simp only; congr 1; ring
    · simp only [z]; field_simp; ring

/-- **The span of the triple has signature `(2, 1)`**: exactly two positive directions. -/
theorem sigPos_restrict_span_polarizationTriple {D : N} (hD : 0 < q D) :
    sigPos ((mukaiForm q.polarBilin).toQuadraticMap.restrict
      (Submodule.span ℝ (Set.range (polarizationTriple q D)))) = 2 := by
  set P := Submodule.span ℝ (Set.range (polarizationTriple q D))
  have hD' : q D ≠ 0 := hD.ne'
  have : FiniteDimensional ℝ P := FiniteDimensional.span_of_finite ℝ (Set.finite_range _)
  have hP : finrank ℝ P = 3 := by
    rw [finrank_span_eq_card (linearIndependent_polarizationTriple q hD'), Fintype.card_fin]
  have hmem := mem_span_polarizationTriple_iff q hD'
  set B := mukaiForm q.polarBilin
  have hrest : (B.restrict P).toQuadraticMap = B.toQuadraticMap.restrict P := rfl
  refine le_antisymm ?_ ?_
  · -- `(1, 0, 1)` spans a negative line.
    have ha : ((1 : ℝ), (0 : N), (1 : ℝ)) ∈ P := (hmem _).2 ⟨1, 0, 1, by simp⟩
    set n : P := ⟨_, ha⟩
    have hn : n ≠ 0 := fun h => by
      have := congrArg (fun x : P => (x : MukaiLattice ℝ N).1) h
      simp [n] at this
    have hneg : ∀ x ∈ Submodule.span ℝ {n}, B.toQuadraticMap.restrict P x ≤ 0 := by
      intro x hx
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hx
      simp only [QuadraticMap.restrict_apply, LinearMap.BilinMap.toQuadraticMap_apply,
        Submodule.coe_smul, B, mukaiForm_apply, n, Prod.smul_mk, smul_eq_mul, smul_zero,
        pairing_mk, map_zero]
      nlinarith [sq_nonneg c]
    have := QuadraticForm.sigPos_add_finrank_le_of_nonpos hneg
    rw [finrank_span_singleton hn, hP] at this
    omega
  · -- `(0, D, 0)` and `(1, 0, -1)` span a positive plane.
    have h1 : ((0 : ℝ), D, (0 : ℝ)) ∈ P := (hmem _).2 ⟨0, 1, 0, by simp⟩
    have h2 : ((1 : ℝ), (0 : N), (-1 : ℝ)) ∈ P := (hmem _).2 ⟨1, 0, -1, by simp⟩
    rw [← hrest]
    refine le_sigPos_of_forall_pos (B.restrict P) ![⟨_, h1⟩, ⟨_, h2⟩] fun g hg => ?_
    have hg' : g 0 ≠ 0 ∨ g 1 ≠ 0 := by
      by_contra h
      push Not at h
      exact hg (funext fun i => by fin_cases i <;> simp [h.1, h.2])
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      LinearMap.BilinForm.restrict_apply, LinearMap.domRestrict_apply, Submodule.coe_add,
      Submodule.coe_smul, B, mukaiForm_apply, Prod.smul_mk, smul_eq_mul, Prod.mk_add_mk,
      pairing_mk, smul_zero, add_zero, map_smul, LinearMap.smul_apply,
      QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar_self]
    have hq := hD
    simp only [nsmul_eq_mul, Nat.cast_ofNat, mul_zero, zero_add, mul_one, mul_neg]
    rcases hg' with h | h
    · have := sq_pos_of_ne_zero h
      nlinarith [sq_nonneg (g 1), mul_pos this hq]
    · have := sq_pos_of_ne_zero h
      nlinarith [sq_nonneg (g 0), mul_nonneg (sq_nonneg (g 0)) hq.le]

end Mukai
