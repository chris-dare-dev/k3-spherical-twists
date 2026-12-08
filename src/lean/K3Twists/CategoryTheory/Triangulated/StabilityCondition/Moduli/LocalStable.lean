/-
Copyright (c) 2026 Chris Dare. All rights reserved.
Released under the MIT license.
-/
import K3Twists.CategoryTheory.Triangulated.StabilityCondition.Moduli.Local
import DerivedAlgGeo.CategoryTheory.Triangulated.StabilityCondition.Foundation.Deformation.SlicingDistance

/-!
# Stability near a stability condition

Let `σ = (Z, P)` be a stability condition, `φ` a phase, `m > 0` and `η` a radius for `(σ, φ, m)`
(`PreStabilityCondition.WithClassMap.IsRadius`). `Moduli/Local.lean` shows that for `τ` with slicing
`η`-close to that of `σ`, an object `E ∈ P_σ(φ)` with `|Z_σ(E)| ≤ m` is `τ`-semistable exactly when
no subobject of `E` in the abelian category `P_σ(φ)` has larger `τ`-phase. This file adds the
stable case and the form with the distance of slicings.

* `PreStabilityCondition.WithClassMap.isStable_iff_forall_imPhase_lt`: `E` is `τ`-stable exactly
  when every proper nonzero subobject `V ⊂ E` in `P_σ(φ)` has `τ`-phase smaller than that of `E`,
  written with the rotated charge `w = e^{-iπφ} Z_τ` as `Im w(V) Re w(E) < Im w(E) Re w(V)`.
* `Slicing.phaseClose_of_slicingDist_lt`: slicings at distance less than `η` are `η`-close, so
  the results of `Moduli/Local.lean` and of this file hold for every `τ` with
  `d(P_σ, P_τ) < η`: `PreStabilityCondition.WithClassMap.semistable_of_slicingDist_lt`,
  `PreStabilityCondition.WithClassMap.semistable_iff_of_slicingDist_lt` and
  `PreStabilityCondition.WithClassMap.isStable_iff_of_slicingDist_lt`.

The proof of the stable case: if `E` is `τ`-stable of phase `ψ` and a subobject `V` in `P_σ(φ)`
has the same `τ`-phase, then `Im(e^{-iπψ} Z_τ)` vanishes on `V` and on the quotient `Q`; the
`τ`-phases of `V` lie in `(ψ - 1, ψ]` and those of `Q` in `[ψ, ψ + 1)`, so both are `τ`-semistable
of phase `ψ` (`PreStabilityCondition.WithClassMap.semistable_of_phiPlus_le_of_imPhase_eq_zero`),
and stability makes one of them zero. Conversely a triangle `N → E → Q` in `P_τ(ψ)` has both ends in
`P_σ(φ)` by the mass argument, and `N` then has the same `τ`-phase as `E`.

## Tags

stability condition, stable object, phase gap, moduli, slicing distance
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits ZeroObject
  CategoryTheory.Pretriangulated Real
open scoped ENNReal

universe u v u'

namespace CategoryTheory.Triangulated

variable {C : Type u} [Category.{v} C] [HasZeroObject C] [HasShift C ℤ]
  [Preadditive C] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]

/-- Slicings at distance less than `ε` are `ε`-close. -/
theorem Slicing.phaseClose_of_slicingDist_lt (s t : Slicing C) {ε : ℝ} (hε : 0 < ε)
    (hd : slicingDist C s t < ENNReal.ofReal ε) : s.PhaseClose t ε := fun E hE =>
  ⟨by rw [abs_sub_comm]; exact abs_phiPlus_sub_lt_of_slicingDist C s t hE hε hd,
    by rw [abs_sub_comm]; exact abs_phiMinus_sub_lt_of_slicingDist C s t hE hε hd⟩

namespace PreStabilityCondition.WithClassMap

variable {Λ : Type u'} [AddCommGroup Λ] {v : K₀ C →+ Λ}

/-! ### Rotating the charge -/

/-- `Im(e^{-iπψ} Z) = cos π(ψ - φ) Im(e^{-iπφ} Z) - sin π(ψ - φ) Re(e^{-iπφ} Z)`, where
`Re(e^{-iπφ} Z) = Im(e^{-iπ(φ - 1/2)} Z)`. -/
theorem imPhase_eq_cos_mul_sub_sin_mul (σ : WithClassMap C v) (φ ψ : ℝ) (X : C) :
    σ.imPhase ψ X = Real.cos (π * (ψ - φ)) * σ.imPhase φ X -
      Real.sin (π * (ψ - φ)) * σ.imPhase (φ - 1 / 2) X := by
  simp only [imPhase]
  have h₁ : Complex.exp (-(((π * ψ : ℝ) : ℂ) * Complex.I)) =
      Complex.exp (((-(π * (ψ - φ)) : ℝ) : ℂ) * Complex.I) *
        Complex.exp (-(((π * φ : ℝ) : ℂ) * Complex.I)) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  have h₂ : Complex.exp (-(((π * (φ - 1 / 2) : ℝ) : ℂ) * Complex.I)) =
      Complex.I * Complex.exp (-(((π * φ : ℝ) : ℂ) * Complex.I)) := by
    rw [show -(((π * (φ - 1 / 2) : ℝ) : ℂ) * Complex.I) =
        π / 2 * Complex.I + -(((π * φ : ℝ) : ℂ) * Complex.I) by push_cast; ring,
      Complex.exp_add, Complex.exp_pi_div_two_mul_I]
  rw [h₁, h₂, mul_assoc, mul_assoc, Complex.mul_im, Complex.exp_ofReal_mul_I_re,
    Complex.exp_ofReal_mul_I_im, Complex.I_mul_im, Real.cos_neg, Real.sin_neg]
  ring

/-- Two nonzero objects semistable of one phase `ψ` have proportional rotated charges:
`Im w(V) Re w(E) = Im w(E) Re w(V)` for `w = e^{-iπφ} Z`. -/
theorem imPhase_mul_eq_of_semistable (σ : WithClassMap C v) (φ : ℝ) {ψ : ℝ} {V E : C}
    (hV : σ.slicing.P ψ V) (hE : σ.slicing.P ψ E) :
    σ.imPhase φ V * σ.imPhase (φ - 1 / 2) E = σ.imPhase φ E * σ.imPhase (φ - 1 / 2) V := by
  have key : ∀ {X : C}, σ.slicing.P ψ X → ∃ M : ℝ,
      σ.imPhase φ X = M * Real.sin (π * (ψ - φ)) ∧
        σ.imPhase (φ - 1 / 2) X = M * Real.cos (π * (ψ - φ)) := fun {X} hX => by
    by_cases hX0 : IsZero X
    · exact ⟨0, by simp [σ.imPhase_isZero _ hX0]⟩
    obtain ⟨M, -, hZ⟩ := σ.compat ψ X hX hX0
    refine ⟨M, σ.imPhase_of_charge_eq φ hZ, ?_⟩
    rw [σ.imPhase_of_charge_eq (φ - 1 / 2) hZ,
      show π * (ψ - (φ - 1 / 2)) = π * (ψ - φ) + π / 2 by ring, Real.sin_add_pi_div_two]
  obtain ⟨MV, hV₁, hV₂⟩ := key hV
  obtain ⟨ME, hE₁, hE₂⟩ := key hE
  rw [hV₁, hV₂, hE₁, hE₂]
  ring

/-! ### Semistability from a vanishing rotated charge -/

/-- A nonzero object with phases in `(ψ - 1, ψ]` and `Im(e^{-iπψ} Z) = 0` is semistable of
phase `ψ`. -/
theorem semistable_of_phiPlus_le_of_imPhase_eq_zero (σ : WithClassMap C v) {ψ : ℝ} {X : C}
    (hX0 : ¬IsZero X) (h₁ : σ.slicing.phiPlus C X hX0 ≤ ψ)
    (h₂ : ψ - 1 < σ.slicing.phiMinus C X hX0) (h₀ : σ.imPhase ψ X = 0) : σ.slicing.P ψ X := by
  obtain ⟨F, hn, -, hlast, -, hm, hb⟩ := σ.slicing.exists_hn_phase_bounds hX0
  have hterm : ∀ k, σ.imPhase ψ (F.factor k) ≤ 0 := fun k => by
    obtain ⟨m, hm0, -, hk⟩ := σ.exists_imPhase_of_semistable ψ (F.semistable k)
    rw [hk]
    refine mul_nonpos_of_nonneg_of_nonpos hm0 (Real.sin_nonpos_of_nonpos_of_neg_pi_le ?_ ?_)
    · nlinarith [Real.pi_pos, (hb k).2]
    · nlinarith [Real.pi_pos, (hb k).1]
  have hsum := σ.imPhase_eq_sum ψ F
  rw [h₀] at hsum
  have hzero := (Finset.sum_eq_zero_iff_of_nonpos fun k _ => hterm k).1 hsum.symm
  set k : Fin F.n := ⟨F.n - 1, by omega⟩
  obtain ⟨m, -, hmpos, hk⟩ := σ.exists_imPhase_of_semistable ψ (F.semistable k)
  have hk0 := hzero k (Finset.mem_univ k)
  rw [hk] at hk0
  have hsin : Real.sin (π * (F.φ k - ψ)) = 0 :=
    (mul_eq_zero.mp hk0).resolve_left (hmpos hlast).ne'
  refine σ.slicing.semistable_of_phiPlus_le_of_le_phiMinus hX0 h₁ (not_lt.mp fun hlt => ?_)
  rw [← hm] at hlt h₂
  have := Real.sin_neg_of_neg_of_neg_pi_lt (x := π * (F.φ k - ψ))
    (by nlinarith [Real.pi_pos]) (by nlinarith [Real.pi_pos])
  linarith

/-- A nonzero object with phases in `[ψ, ψ + 1)` and `Im(e^{-iπψ} Z) = 0` is semistable of
phase `ψ`. -/
theorem semistable_of_le_phiMinus_of_imPhase_eq_zero (σ : WithClassMap C v) {ψ : ℝ} {X : C}
    (hX0 : ¬IsZero X) (h₁ : ψ ≤ σ.slicing.phiMinus C X hX0)
    (h₂ : σ.slicing.phiPlus C X hX0 < ψ + 1) (h₀ : σ.imPhase ψ X = 0) : σ.slicing.P ψ X := by
  obtain ⟨F, hn, hfirst, -, hp, -, hb⟩ := σ.slicing.exists_hn_phase_bounds hX0
  have hterm : ∀ k, 0 ≤ σ.imPhase ψ (F.factor k) := fun k => by
    obtain ⟨m, hm0, -, hk⟩ := σ.exists_imPhase_of_semistable ψ (F.semistable k)
    rw [hk]
    refine mul_nonneg hm0 (Real.sin_nonneg_of_nonneg_of_le_pi ?_ ?_)
    · nlinarith [Real.pi_pos, (hb k).1]
    · nlinarith [Real.pi_pos, (hb k).2]
  have hsum := σ.imPhase_eq_sum ψ F
  rw [h₀] at hsum
  have hzero := (Finset.sum_eq_zero_iff_of_nonneg fun k _ => hterm k).1 hsum.symm
  set k : Fin F.n := ⟨0, hn⟩
  obtain ⟨m, -, hmpos, hk⟩ := σ.exists_imPhase_of_semistable ψ (F.semistable k)
  have hk0 := hzero k (Finset.mem_univ k)
  rw [hk] at hk0
  have hsin : Real.sin (π * (F.φ k - ψ)) = 0 :=
    (mul_eq_zero.mp hk0).resolve_left (hmpos hfirst).ne'
  refine σ.slicing.semistable_of_phiPlus_le_of_le_phiMinus hX0 (not_lt.mp fun hlt => ?_) h₁
  rw [← hp] at hlt h₂
  have := Real.sin_pos_of_pos_of_lt_pi (x := π * (F.φ k - ψ))
    (by nlinarith [Real.pi_pos]) (by nlinarith [Real.pi_pos])
  linarith

/-! ### Stability near `σ` -/

section Near

variable (σ τ : WithClassMap C v) {φ m η : ℝ}

/-- **Stability near `σ` is tested in `P_σ(φ)`.** Let `η` be a radius for `(σ, φ, m)` and let the
slicing of `τ` be `η`-close to that of `σ`. A nonzero `E ∈ P_σ(φ)` with `|Z_σ(E)| ≤ m` is
`τ`-stable if and only if every proper nonzero subobject `V → E` in `P_σ(φ)` (a distinguished
triangle `V → E → Q` with `V, Q` nonzero in `P_σ(φ)`) has `τ`-phase smaller than that of `E`:
`Im w(V) Re w(E) < Im w(E) Re w(V)` for the rotated charge `w = e^{-iπφ} Z_τ`. -/
theorem isStable_iff_forall_imPhase_lt [IsTriangulated C] (hη : σ.IsRadius φ m η)
    (hclose : σ.slicing.PhaseClose τ.slicing η) {E : C} (hE : σ.slicing.P φ E)
    (hE0 : ¬IsZero E) (hEm : ‖σ.charge E‖ ≤ m) :
    (∃ ψ, τ.slicing.IsStable ψ E) ↔
      ∀ ⦃V Q : C⦄ {j : V ⟶ E} {q : E ⟶ Q} {δ : Q ⟶ V⟦(1 : ℤ)⟧},
        Triangle.mk j q δ ∈ distTriang C → σ.slicing.P φ V → σ.slicing.P φ Q → ¬IsZero V →
          ¬IsZero Q →
            τ.imPhase φ V * τ.imPhase (φ - 1 / 2) E < τ.imPhase φ E * τ.imPhase (φ - 1 / 2) V := by
  have hη8 := hη.2.1
  have hη2 : η ≤ 1 / 2 := hη8.trans (by norm_num)
  -- the `τ`-phase of a `τ`-semistable `E` is within `η` of `φ`
  have hnear : ∀ {ψ}, τ.slicing.P ψ E → |ψ - φ| < η := fun {ψ} hψ => by
    have h := (hclose E hE0).1
    rwa [(σ.slicing.phiPlus_eq_phiMinus_of_semistable' hE0 hE).1,
      (τ.slicing.phiPlus_eq_phiMinus_of_semistable' hE0 hψ).1] at h
  constructor
  · rintro ⟨ψ, hst⟩ V Q j q δ hT hV hQ hV0 hQ0
    have hle := (σ.semistable_iff_forall_imPhase_le τ hη hclose hE hE0 hEm).1 ⟨ψ, hst.1⟩ hT hV hQ
    refine lt_of_le_of_ne hle fun heq => ?_
    obtain ⟨hψl, hψr⟩ := abs_lt.mp (hnear hst.1)
    have haE := σ.imPhase_sub_half_pos τ hη2 hclose hE hE0
    -- `Im(e^{-iπψ} Z_τ)` vanishes on `E` and on `V`
    have hψE : τ.imPhase ψ E = 0 := by
      obtain ⟨mE, -, -, h⟩ := τ.exists_imPhase_of_semistable ψ hst.1
      simp [h]
    have hψV : τ.imPhase ψ V = 0 := by
      have hE' := τ.imPhase_eq_cos_mul_sub_sin_mul φ ψ E
      have hV' := τ.imPhase_eq_cos_mul_sub_sin_mul φ ψ V
      rw [hψE] at hE'
      have : τ.imPhase (φ - 1 / 2) E * τ.imPhase ψ V = 0 := by
        rw [hV']; linear_combination Real.cos (π * (ψ - φ)) * heq -
          (τ.imPhase (φ - 1 / 2) V) * hE'
      exact (mul_eq_zero.mp this).resolve_left haE.ne'
    have hψQ : τ.imPhase ψ Q = 0 := by
      have := τ.imPhase_triangle ψ _ hT
      simp only [Triangle.mk_obj₁, Triangle.mk_obj₂, Triangle.mk_obj₃] at this
      linarith
    -- `V` has `τ`-phases in `(ψ - 1, ψ]`
    have hQ1 : τ.slicing.leProp C ψ (Q⟦(-1 : ℤ)⟧) := by
      have h1 : σ.slicing.P (φ + ((-1 : ℤ) : ℝ)) (Q⟦(-1 : ℤ)⟧) :=
        (σ.slicing.shift_int C φ Q (-1)).mp hQ
      exact τ.slicing.leProp_of_ltProp C _ (τ.slicing.ltProp_mono C (by push_cast; linarith) _
        (hclose.ltProp_of_leProp (σ.slicing.leProp_of_semistable C h1 le_rfl)))
    have hVle : τ.slicing.leProp C ψ V :=
      τ.slicing.leProp_ext₂ (inv_rot_of_distTriang _ hT) hQ1
        (τ.slicing.leProp_of_semistable C hst.1 le_rfl)
    have hVτ : τ.slicing.P ψ V := by
      refine τ.semistable_of_phiPlus_le_of_imPhase_eq_zero hV0
        (τ.slicing.phiPlus_le_of_leProp' hV0 hVle) ?_ hψV
      have h := (abs_lt.mp (hclose V hV0).2).1
      rw [(σ.slicing.phiPlus_eq_phiMinus_of_semistable' hV0 hV).2] at h
      linarith
    -- `Q` has `τ`-phases in `[ψ, ψ + 1)`
    have hV1 : τ.slicing.geProp C ψ (V⟦(1 : ℤ)⟧) := by
      have h1 : τ.slicing.P (ψ + ((1 : ℤ) : ℝ)) (V⟦(1 : ℤ)⟧) :=
        (τ.slicing.shift_int C ψ V 1).mp hVτ
      by_cases h0 : IsZero (V⟦(1 : ℤ)⟧)
      · exact Or.inl h0
      refine τ.slicing.geProp_of_le_phiMinus h0 ?_
      rw [(τ.slicing.phiPlus_eq_phiMinus_of_semistable' h0 h1).2]
      push_cast; linarith
    have hQge : τ.slicing.geProp C ψ Q :=
      τ.slicing.geProp_ext₂ (rot_of_distTriang _ hT)
        (τ.slicing.geProp_of_semistable C hst.1) hV1
    have hQτ : τ.slicing.P ψ Q := by
      refine τ.semistable_of_le_phiMinus_of_imPhase_eq_zero hQ0
        (τ.slicing.le_phiMinus_of_geProp hQ0 hQge) ?_ hψQ
      have h := (abs_lt.mp (hclose Q hQ0).1).2
      rw [(σ.slicing.phiPlus_eq_phiMinus_of_semistable' hQ0 hQ).1] at h
      linarith
    rcases hst.2.2 j q δ hT hVτ hQτ with h | h
    · exact hV0 h
    · exact hQ0 h
  · intro hlt
    -- first, `E` is `τ`-semistable
    obtain ⟨ψ, hψ⟩ := (σ.semistable_iff_forall_imPhase_le τ hη hclose hE hE0
      hEm).2 fun V Q j q δ hT hV hQ => by
        by_cases hV0 : IsZero V
        · simp [τ.imPhase_isZero _ hV0]
        by_cases hQ0 : IsZero Q
        · have := τ.imPhase_triangle φ _ hT
          have h' := τ.imPhase_triangle (φ - 1 / 2) _ hT
          simp only [Triangle.mk_obj₁, Triangle.mk_obj₂, Triangle.mk_obj₃,
            τ.imPhase_isZero _ hQ0, add_zero] at this h'
          rw [this, h']
        exact (hlt hT hV hQ hV0 hQ0).le
    refine ⟨ψ, hψ, hE0, fun N Q' i p δ hT hN hQ' => ?_⟩
    by_contra hne
    push Not at hne
    obtain ⟨hN0, hQ'0⟩ := hne
    have hψφ := hnear hψ
    obtain ⟨hNσ, hQ'σ⟩ := σ.semistable_of_triangle_of_phaseClose τ hη hclose hT
      hE hEm hN hψφ (τ.slicing.ltProp_of_semistable hQ' (by linarith [abs_lt.mp hψφ]))
    have := hlt hT hNσ hQ'σ hN0 hQ'0
    rw [τ.imPhase_mul_eq_of_semistable φ hN hψ] at this
    exact lt_irrefl _ this

/-! ### The distance of slicings -/

variable [IsTriangulated C]

omit [IsTriangulated C] in
/-- **Semistable objects near `σ`.** For `τ` with `d(P_σ, P_τ) < η`, `η` a radius for
`(σ, φ, m)`, a `τ`-semistable object of phase within `η` of `φ` with `|Z_σ(E)| ≤ m` lies in
`P_σ(φ)`. -/
theorem semistable_of_slicingDist_lt (hη : σ.IsRadius φ m η)
    (hd : slicingDist C σ.slicing τ.slicing < ENNReal.ofReal η) {ψ : ℝ} {E : C}
    (hE : τ.slicing.P ψ E) (hψ : |ψ - φ| < η) (hEm : ‖σ.charge E‖ ≤ m) : σ.slicing.P φ E :=
  σ.semistable_of_phaseClose τ hη (Slicing.phaseClose_of_slicingDist_lt _ _ hη.1 hd) hE hψ hEm

/-- **Semistability near `σ`**, for `τ` with `d(P_σ, P_τ) < η`. -/
theorem semistable_iff_of_slicingDist_lt (hη : σ.IsRadius φ m η)
    (hd : slicingDist C σ.slicing τ.slicing < ENNReal.ofReal η) {E : C} (hE : σ.slicing.P φ E)
    (hE0 : ¬IsZero E) (hEm : ‖σ.charge E‖ ≤ m) :
    (∃ ψ, τ.slicing.P ψ E) ↔
      ∀ ⦃V Q : C⦄ {j : V ⟶ E} {q : E ⟶ Q} {δ : Q ⟶ V⟦(1 : ℤ)⟧},
        Triangle.mk j q δ ∈ distTriang C → σ.slicing.P φ V → σ.slicing.P φ Q →
          τ.imPhase φ V * τ.imPhase (φ - 1 / 2) E ≤ τ.imPhase φ E * τ.imPhase (φ - 1 / 2) V :=
  σ.semistable_iff_forall_imPhase_le τ hη (Slicing.phaseClose_of_slicingDist_lt _ _ hη.1 hd) hE
    hE0 hEm

/-- **Stability near `σ`**, for `τ` with `d(P_σ, P_τ) < η`. -/
theorem isStable_iff_of_slicingDist_lt (hη : σ.IsRadius φ m η)
    (hd : slicingDist C σ.slicing τ.slicing < ENNReal.ofReal η) {E : C} (hE : σ.slicing.P φ E)
    (hE0 : ¬IsZero E) (hEm : ‖σ.charge E‖ ≤ m) :
    (∃ ψ, τ.slicing.IsStable ψ E) ↔
      ∀ ⦃V Q : C⦄ {j : V ⟶ E} {q : E ⟶ Q} {δ : Q ⟶ V⟦(1 : ℤ)⟧},
        Triangle.mk j q δ ∈ distTriang C → σ.slicing.P φ V → σ.slicing.P φ Q → ¬IsZero V →
          ¬IsZero Q →
            τ.imPhase φ V * τ.imPhase (φ - 1 / 2) E < τ.imPhase φ E * τ.imPhase (φ - 1 / 2) V :=
  σ.isStable_iff_forall_imPhase_lt τ hη (Slicing.phaseClose_of_slicingDist_lt _ _ hη.1 hd) hE hE0
    hEm

end Near

end PreStabilityCondition.WithClassMap

end CategoryTheory.Triangulated
