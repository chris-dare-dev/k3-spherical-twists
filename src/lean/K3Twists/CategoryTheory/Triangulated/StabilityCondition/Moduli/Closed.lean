/-
Copyright (c) 2026 Chris Dare. All rights reserved.
Released under the MIT license.
-/
import K3Twists.CategoryTheory.Triangulated.StabilityCondition.Moduli.Local

/-!
# Semistability of a class is a closed condition

If stability conditions `σ_n` converge to `σ` and each `σ_n` has a nonzero semistable object `E_n`
of one class `w`, then `Z_σ(w) ≠ 0` and `E_n` is `σ`-semistable for all large `n`. So the set of
stability conditions at which some nonzero semistable object has class `w` is closed.

The proof uses the mass argument of `Moduli/Local.lean` at the top `σ`-phase of `E_n`. The phases
of the charges of `Z_σ(w)` agree only modulo `2`, so the phase gap is taken uniformly over all
the phases of a finite set of charges (`Complex.exists_phaseGap_of_finite`).

## Main results

* `Complex.exists_phaseGap_of_finite`: for a finite set `S` of charges there is `ε ∈ (0, 1/8)` such
  that two rays `m e^{iπψ}`, `m' e^{iπψ'}` through points of `S` with `|ψ - ψ'| < 2ε` have
  `ψ = ψ'`.
* `PreStabilityCondition.WithClassMap.exists_forall_isPhaseGap`: if the charges of the nonzero
  `σ`-semistable objects with `|Z| < R` lie in a finite set, one width serves as a phase gap below
  `R` at the phase of every such object.
* `PreStabilityCondition.WithClassMap.charge_ne_zero_of_phaseClose` and
  `PreStabilityCondition.WithClassMap.exists_semistable_of_phaseClose`: a nonzero `τ`-semistable
  object `E` with `τ` close enough to `σ` has `Z_σ(E) ≠ 0` and, if `|Z_σ(E)| ≤ m`, is
  `σ`-semistable.
* `StabilitySpaceHypotheses.isClosed_setOf_exists_semistable`: in a space of stability conditions
  whose class norm has finite sublevel sets, the stability conditions with a nonzero semistable
  object of class `w` form a closed set; `StabilitySpaceHypotheses.eventually_semistable_of_tendsto`
  is the form with sequences, and `StabilitySpaceHypotheses.isClosed_image_setOf_exists_semistable`
  the form on a quotient such as the quotient of a component by the action of `ℂ`.

## Tags

stability condition, semistable object, closed condition, moduli
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated Real Filter Topology

universe u v u'

namespace Complex

/-- **A uniform phase gap for a finite set of charges.** For a finite set `S` of complex numbers
there is `ε ∈ (0, 1/8)` such that two rays `z = m e^{iπψ}` and `z' = m' e^{iπψ'}` with
`z, z' ∈ S`, `m, m' > 0` and `|ψ - ψ'| < 2ε` have `ψ = ψ'`. -/
theorem exists_phaseGap_of_finite (S : Set ℂ) (hS : S.Finite) :
    ∃ ε : ℝ, 0 < ε ∧ ε < 1 / 8 ∧
      ∀ z ∈ S, ∀ z' ∈ S, ∀ m ψ m' ψ' : ℝ, 0 < m → 0 < m' →
        z = (m : ℂ) * exp ((π * ψ : ℝ) * I) → z' = (m' : ℂ) * exp ((π * ψ' : ℝ) * I) →
          |ψ - ψ'| < 2 * ε → ψ = ψ' := by
  classical
  obtain ⟨ε, hε, hε8, hgap, -⟩ :=
    exists_phaseGap S hS (hS.toFinset.image fun z => arg z / π)
  refine ⟨ε, hε, hε8, fun z hz z' hz' m ψ m' ψ' hm hm' hzψ hz'ψ hlt => ?_⟩
  -- `ψ' = arg z' / π + 2k`
  set k : ℤ := toIocDiv Real.two_pi_pos (-π) (π * ψ') with hk
  have harg : arg z' = toIocMod Real.two_pi_pos (-π) (π * ψ') := by
    rw [hz'ψ, arg_real_mul _ hm', arg_exp_mul_I]
  have hsplit := toIocMod_add_toIocDiv_zsmul Real.two_pi_pos (-π) (π * ψ')
  rw [← harg, ← hk, zsmul_eq_mul] at hsplit
  have hψ' : ψ' = arg z' / π + 2 * k := by
    field_simp
    linarith
  -- `z` lies on the ray of phase `ψ - 2k` as well
  have hz2 : z = (m : ℂ) * exp ((π * (ψ - 2 * k) : ℝ) * I) := by
    rw [hzψ]
    congr 1
    refine exp_eq_exp_iff_exists_int.mpr ⟨k, ?_⟩
    push_cast
    ring
  have hmem : arg z' / π ∈ hS.toFinset.image fun z => arg z / π :=
    Finset.mem_image.mpr ⟨z', hS.mem_toFinset.mpr hz', rfl⟩
  have := hgap z hz _ hmem m (ψ - 2 * k) hm hz2 (by
    rw [show ψ - 2 * (k : ℝ) - arg z' / π = ψ - ψ' by rw [hψ']; ring]; exact hlt)
  linarith

end Complex

namespace CategoryTheory.Triangulated

variable {C : Type u} [Category.{v} C] [HasZeroObject C] [HasShift C ℤ]
  [Preadditive C] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]

namespace PreStabilityCondition.WithClassMap

variable {Λ : Type u'} [AddCommGroup Λ] {v : K₀ C →+ Λ}

/-- **One width for every phase.** If the charges of the nonzero `σ`-semistable objects with
`|Z| < R` lie in a finite set, there is `ε ∈ (0, 1/8)` such that `σ` has a phase gap of width `2ε`
below `R` at the phase of every nonzero semistable object with `|Z| < R`. -/
theorem exists_forall_isPhaseGap (σ : WithClassMap C v) {R : ℝ} {S : Set ℂ} (hS : S.Finite)
    (hcls : ∀ ⦃ψ : ℝ⦄ ⦃G : C⦄, σ.slicing.P ψ G → ¬IsZero G → ‖σ.charge G‖ < R →
      σ.charge G ∈ S) :
    ∃ ε : ℝ, 0 < ε ∧ ε < 1 / 8 ∧ ∀ ⦃φ : ℝ⦄ ⦃A : C⦄, σ.slicing.P φ A → ¬IsZero A →
      ‖σ.charge A‖ < R → σ.IsPhaseGap φ R ε := by
  obtain ⟨ε, hε, hε8, hgap⟩ := Complex.exists_phaseGap_of_finite S hS
  refine ⟨ε, hε, hε8, fun φ A hA hA0 hAR ψ G hG hG0 hGR hψ => ?_⟩
  obtain ⟨mA, hmA, hZA⟩ := σ.compat φ A hA hA0
  obtain ⟨mG, hmG, hZG⟩ := σ.compat ψ G hG hG0
  exact hgap _ (hcls hG hG0 hGR) _ (hcls hA hA0 hAR) mG ψ mA φ hmG hmA hZG hZA hψ

variable (σ τ : WithClassMap C v)

/-- A nonzero `τ`-semistable object has nonzero `σ`-charge when the slicings are `1/2`-close: its
`σ`-phases lie in an open interval of length one. -/
theorem charge_ne_zero_of_phaseClose {ε : ℝ} (hε : ε ≤ 1 / 2)
    (hclose : σ.slicing.PhaseClose τ.slicing ε) {ψ : ℝ} {E : C} (hE : τ.slicing.P ψ E)
    (hE0 : ¬IsZero E) : σ.charge E ≠ 0 := by
  obtain ⟨hp, hm⟩ := hclose E hE0
  rw [(τ.slicing.phiPlus_eq_phiMinus_of_semistable' hE0 hE).1] at hp
  rw [(τ.slicing.phiPlus_eq_phiMinus_of_semistable' hE0 hE).2] at hm
  rw [abs_lt] at hp hm
  have hpos := σ.imPhase_pos (φ := ψ - 1 / 2) hE0
    (σ.slicing.gtProp_of_lt_phiMinus hE0 (by linarith))
    (σ.slicing.ltProp_of_phiPlus_lt' hE0 (by linarith))
  intro h0
  simp [imPhase, h0] at hpos

/-- **Semistable near `σ` means semistable at `σ`, for bounded charge.** Let `ε` be a width with a
phase gap below `2m` at the phase of every nonzero `σ`-semistable object with `|Z_σ| < 2m`, and let
the slicing of `τ` be `ε`-close to that of `σ`. Then every `τ`-semistable `E` with
`|Z_σ(E)| ≤ m` is `σ`-semistable: it lies in `P_σ(φ)` for its top `σ`-phase `φ`. -/
theorem exists_semistable_of_phaseClose {ε m : ℝ} (hε8 : ε ≤ 1 / 8)
    (hgap : ∀ ⦃φ : ℝ⦄ ⦃A : C⦄, σ.slicing.P φ A → ¬IsZero A → ‖σ.charge A‖ < 2 * m →
      σ.IsPhaseGap φ (2 * m) ε)
    (hclose : σ.slicing.PhaseClose τ.slicing ε) {ψ : ℝ} {E : C} (hE : τ.slicing.P ψ E)
    (hEm : ‖σ.charge E‖ ≤ m) : ∃ φ, σ.slicing.P φ E := by
  by_cases hE0 : IsZero E
  · exact ⟨0, σ.slicing.zero_mem_of_isZero C 0 _ hE0⟩
  obtain ⟨hp, hm⟩ := hclose E hE0
  rw [(τ.slicing.phiPlus_eq_phiMinus_of_semistable' hE0 hE).1] at hp
  rw [(τ.slicing.phiPlus_eq_phiMinus_of_semistable' hE0 hE).2] at hm
  set φ := σ.slicing.phiPlus C E hE0
  have hwidth : |σ.slicing.phiMinus C E hE0 - φ| < 2 * ε := by
    rw [abs_lt] at hp hm ⊢; constructor <;> linarith [hp.1, hp.2, hm.1, hm.2]
  have hφ0 : |φ - φ| < 2 * ε := by simp; linarith [hclose.pos hE0]
  -- the top `σ`-HN factor has charge of modulus less than `2m`
  obtain ⟨F, hn, hfirst, -, hpF, hmF, hb⟩ := σ.slicing.exists_hn_phase_bounds hE0
  have hnear : ∀ k, |F.φ k - φ| ≤ 1 / 4 := fun k => by
    obtain ⟨h₁, h₂⟩ := hb k
    rw [abs_lt] at hwidth
    rw [abs_le]; constructor <;> linarith [hwidth.1]
  have hterm := fun k => σ.imPhase_sub_half_of_semistable (F.semistable k) (hnear k)
  have hsum := σ.imPhase_eq_sum (φ - 1 / 2) F
  have hle : σ.imPhase (φ - 1 / 2) (F.factor ⟨0, hn⟩) ≤ m := by
    refine le_trans ?_ ((hsum ▸ σ.imPhase_le_norm _ E).trans hEm)
    exact Finset.single_le_sum (f := fun i => σ.imPhase (φ - 1 / 2) (F.factor i))
      (fun i _ => (hterm i).1) (Finset.mem_univ _)
  have hA := F.semistable ⟨0, hn⟩
  rw [hpF] at hA
  have hgapφ := hgap hA hfirst (by linarith [(hterm ⟨0, hn⟩).2 hfirst])
  exact ⟨φ, σ.semistable_of_imPhase_sub_half_le hε8 hgapφ hE0 hφ0 hwidth
    ((σ.imPhase_le_norm _ E).trans hEm)⟩

end PreStabilityCondition.WithClassMap

/-! ### In a space of stability conditions -/

namespace StabilitySpaceHypotheses

variable {Λ : Type u'} [AddCommGroup Λ] {v : K₀ C →+ Λ} {Stab : Type*} [PseudoMetricSpace Stab]
  {Γ : Type*} [Group Γ] [MulAction Γ Stab] (I : StabilitySpaceHypotheses C v Stab Γ)

/-- Near a point `σ`, every nonzero semistable object of class `w` is `σ`-semistable, and
`Z_σ(w) ≠ 0`: there is `ε > 0` such that for `d(σ, τ) < ε` every nonzero `τ`-semistable object
of class `w` is `σ`-semistable. -/
theorem exists_forall_dist_lt_semistable (hN : ∀ r : ℝ, {x | I.classNorm x ≤ r}.Finite)
    (σ : Stab) (w : Λ) :
    ∃ ε > 0, ∀ τ : Stab, dist σ τ < ε → ∀ ⦃ψ : ℝ⦄ ⦃E : C⦄, (I.cond τ).slicing.P ψ E →
      ¬IsZero E → classOf C v E = w → (I.cond σ).Z w ≠ 0 ∧ ∃ φ, (I.cond σ).slicing.P φ E := by
  obtain ⟨K, -, hK⟩ := I.support σ
  set m := ‖(I.cond σ).Z w‖
  obtain ⟨S, hS, hcls⟩ := (I.cond σ).finite_charges_of_hasSupport hK hN (2 * m)
  obtain ⟨ε, hε, hε8, hgap⟩ := (I.cond σ).exists_forall_isPhaseGap hS hcls
  refine ⟨ε, hε, fun τ hd ψ E hE hE0 hw => ?_⟩
  have hclose := I.phaseClose_of_dist_lt hd
  have hZ : (I.cond σ).charge E = (I.cond σ).Z w := by
    rw [PreStabilityCondition.WithClassMap.charge_def, hw]
  refine ⟨hZ ▸ (I.cond σ).charge_ne_zero_of_phaseClose (I.cond τ) (by linarith) hclose hE hE0,
    (I.cond σ).exists_semistable_of_phaseClose (I.cond τ) hε8.le hgap hclose hE
      (by rw [hZ])⟩

/-- **Semistability of a class is a closed condition**, with sequences. If `σ_n → σ` and each
`σ_n` has a nonzero semistable object `E_n` of class `w`, then `Z_σ(w) ≠ 0` and `E_n` is
`σ`-semistable for all large `n`. -/
theorem eventually_semistable_of_tendsto (hN : ∀ r : ℝ, {x | I.classNorm x ≤ r}.Finite)
    {σ : Stab} {w : Λ} {s : ℕ → Stab} (hs : Tendsto s atTop (𝓝 σ)) {E : ℕ → C} {ψ : ℕ → ℝ}
    (hE : ∀ n, (I.cond (s n)).slicing.P (ψ n) (E n)) (hE0 : ∀ n, ¬IsZero (E n))
    (hw : ∀ n, classOf C v (E n) = w) :
    (I.cond σ).Z w ≠ 0 ∧ ∀ᶠ n in atTop, ∃ φ, (I.cond σ).slicing.P φ (E n) := by
  obtain ⟨ε, hε, hnear⟩ := I.exists_forall_dist_lt_semistable hN σ w
  have hev : ∀ᶠ n in atTop, dist σ (s n) < ε := by
    simpa [dist_comm] using (Metric.tendsto_nhds.mp hs) ε hε
  obtain ⟨n, hn⟩ := hev.exists
  exact ⟨(hnear _ hn (hE n) (hE0 n) (hw n)).1,
    hev.mono fun n hn => (hnear _ hn (hE n) (hE0 n) (hw n)).2⟩

/-- **The stability conditions with a nonzero semistable object of class `w` form a closed set.** -/
theorem isClosed_setOf_exists_semistable (hN : ∀ r : ℝ, {x | I.classNorm x ≤ r}.Finite)
    (w : Λ) :
    IsClosed {σ : Stab | ∃ (ψ : ℝ) (E : C), (I.cond σ).slicing.P ψ E ∧ ¬IsZero E ∧
      classOf C v E = w} := by
  refine isClosed_iff_clusterPt.mpr fun σ hσ => ?_
  obtain ⟨ε, hε, hnear⟩ := I.exists_forall_dist_lt_semistable hN σ w
  obtain ⟨τ, ⟨ψ, E, hE, hE0, hw⟩, hτ⟩ :=
    (mem_closure_iff_clusterPt.mpr hσ |> Metric.mem_closure_iff.mp) ε hε
  obtain ⟨φ, hφ⟩ := (hnear τ hτ hE hE0 hw).2
  exact ⟨φ, E, hφ, hE0, hw⟩

/-- **Semistability of a class is a closed condition on a quotient.** Let `q : Stab → M` be a
quotient map, such as the quotient of a component by the action of `ℂ`, whose fibres do not change
whether a nonzero semistable object of class `w` exists. Then the points of `M` at which one exists
form a closed set. -/
theorem isClosed_image_setOf_exists_semistable (hN : ∀ r : ℝ, {x | I.classNorm x ≤ r}.Finite)
    (w : Λ) {M : Type*} [TopologicalSpace M] {q : Stab → M} (hq : Topology.IsQuotientMap q)
    (hsat : ∀ σ τ : Stab, q σ = q τ →
      (∃ (ψ : ℝ) (E : C), (I.cond σ).slicing.P ψ E ∧ ¬IsZero E ∧ classOf C v E = w) →
        ∃ (ψ : ℝ) (E : C), (I.cond τ).slicing.P ψ E ∧ ¬IsZero E ∧ classOf C v E = w) :
    IsClosed (q '' {σ : Stab | ∃ (ψ : ℝ) (E : C), (I.cond σ).slicing.P ψ E ∧ ¬IsZero E ∧
      classOf C v E = w}) := by
  rw [← hq.isClosed_preimage]
  convert I.isClosed_setOf_exists_semistable hN w using 1
  ext τ
  constructor
  · rintro ⟨σ, hσ, hστ⟩
    exact hsat σ τ hστ hσ
  · exact fun hτ => ⟨τ, hτ, rfl⟩

end StabilitySpaceHypotheses

end CategoryTheory.Triangulated
