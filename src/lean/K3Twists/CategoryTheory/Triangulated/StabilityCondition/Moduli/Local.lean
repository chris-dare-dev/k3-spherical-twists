/-
Copyright (c) 2026 Chris Dare. All rights reserved.
Released under the MIT license.
-/
import K3Twists.CategoryTheory.Triangulated.StabilityCondition.IntersectingWalls
import K3Twists.CategoryTheory.Triangulated.StabilityCondition.Weak.Foundation.Slicing.ConeHN
import K3Twists.CategoryTheory.Triangulated.StabilityCondition.Weak.Foundation.Slicing.Coreflection

/-!
# Semistability near a stability condition

Let `σ = (Z, P)` be a stability condition, `φ` a phase and `m > 0` a bound. This file shows that
semistability at a stability condition `τ` near `σ` can be tested inside the abelian category
`P_σ(φ)`, for objects whose `σ`-charge has modulus at most `m`. Unlike
`PreStabilityCondition.WithClassMap.greedy_rule_of_isPhaseGap`, nothing here compares the masses of
`σ` and `τ`: only the slicings are assumed to be close.

## The mass argument

Write `c(F) = Re(e^{-iπφ} Z_σ(F))`, which is `σ.imPhase (φ - 1/2) F`. If the `σ`-phases of `F` lie
within `2ε ≤ 1/4` of `φ`, then `c` is additive over the `σ`-HN factors of `F`, each term is
non-negative, and a nonzero factor `A` has `|Z_σ(A)| < 2 c(A)`.

* `imPhase_sub_half_nonneg`: `c(F) ≥ 0` for such `F`.
* `semistable_of_imPhase_sub_half_le`: **the mass argument.** If `σ` has a phase gap at `φ` below
  `2m` of width `2ε` and the `σ`-phases of a nonzero `F` lie within `2ε` of `φ` with `c(F) ≤ m`,
  then `F ∈ P_σ(φ)`.

## The radius

* `IsRadius σ φ m η`: `0 < η ≤ 1/8` and `σ` has a phase gap at `φ` below `2m` of width `2η`, which
  is how the choice `η = min(δ/2, 1/8)` enters: no class of a `σ`-semistable object of charge of
  modulus less than `2m` has a phase `ψ` with `0 < |ψ - φ| < 2η`.
* `exists_isRadius`: a radius exists when the charges of the `σ`-semistable objects of charge of
  modulus less than `2m` form a finite set, and `exists_isRadius_of_hasSupport` from the support
  property for a function with finite sublevel sets.

## Semistability near `σ`

Let `τ` have slicing `η`-close to that of `σ` (`Slicing.PhaseClose`), with `η` a radius.

* `semistable_of_phaseClose`: a `τ`-semistable object `E` of phase within `η` of `φ` with
  `|Z_σ(E)| ≤ m` lies in `P_σ(φ)`.
* `semistable_iff_forall_imPhase_le`: an object `E ∈ P_σ(φ)` with `|Z_σ(E)| ≤ m` is
  `τ`-semistable if and only if no subobject `V ⊂ E` in `P_σ(φ)` (a distinguished triangle
  `V → E → Q` with `V, Q ∈ P_σ(φ)`) has `τ`-phase larger than that of `E`. The comparison of
  phases is written with the rotated charge `w = e^{-iπφ} Z_τ` as
  `Im w(V) Re w(E) ≤ Im w(E) Re w(V)`; on `P_σ(φ)` the charge `w` lies in the open right
  half-plane (`imPhase_sub_half_pos`), where this inequality says that the argument of `w(V)` is at
  most the argument of `w(E)`.

## Tags

stability condition, semistable object, phase gap, moduli
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits ZeroObject
  CategoryTheory.Pretriangulated Real

universe u v u'

namespace CategoryTheory.Triangulated

variable {C : Type u} [Category.{v} C] [HasZeroObject C] [HasShift C ℤ]
  [Preadditive C] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]

namespace PreStabilityCondition.WithClassMap

variable {Λ : Type u'} [AddCommGroup Λ] {v : K₀ C →+ Λ}

/-! ### The mass argument -/

/-- `Im(e^{-iπφ} Z(E)) ≤ |Z(E)|`. -/
theorem imPhase_le_norm (σ : WithClassMap C v) (φ : ℝ) (E : C) :
    σ.imPhase φ E ≤ ‖σ.charge E‖ := by
  refine (Complex.im_le_norm _).trans_eq ?_
  rw [norm_mul, show -(((Real.pi * φ : ℝ) : ℂ) * Complex.I) = ((-(Real.pi * φ) : ℝ) : ℂ) *
    Complex.I by push_cast; ring, Complex.norm_exp_ofReal_mul_I, one_mul]

/-- `cos t > 1/2` for `|t| < π/3`. -/
theorem half_lt_cos_of_abs_lt {t : ℝ} (ht : |t| < Real.pi / 3) : 1 / 2 < Real.cos t := by
  rw [← Real.cos_abs, ← Real.cos_pi_div_three]
  exact Real.cos_lt_cos_of_nonneg_of_le_pi (abs_nonneg t)
    (by linarith [Real.pi_pos]) ht

/-- A semistable object `A` of phase `ψ` within `1/4` of `φ` has `c(A) = Re(e^{-iπφ} Z(A)) ≥ 0`,
and `|Z(A)| < 2 c(A)` when it is nonzero. -/
theorem imPhase_sub_half_of_semistable (σ : WithClassMap C v) {φ ψ : ℝ} {A : C}
    (hA : σ.slicing.P ψ A) (hψ : |ψ - φ| ≤ 1 / 4) :
    0 ≤ σ.imPhase (φ - 1 / 2) A ∧ (¬IsZero A → ‖σ.charge A‖ < 2 * σ.imPhase (φ - 1 / 2) A) := by
  by_cases hA0 : IsZero A
  · exact ⟨(σ.imPhase_isZero _ hA0).ge, fun h => absurd hA0 h⟩
  obtain ⟨mA, hmA, hZ⟩ := σ.compat ψ A hA hA0
  have hc := σ.imPhase_sub_half_of_charge_eq (φ := φ) hZ
  have hcos : 1 / 2 < Real.cos (Real.pi * (ψ - φ)) := by
    refine half_lt_cos_of_abs_lt ?_
    rw [abs_mul, abs_of_pos Real.pi_pos]
    nlinarith [Real.pi_pos]
  have hnorm : ‖σ.charge A‖ = mA := by
    rw [hZ, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
      Real.norm_of_nonneg hmA.le]
  refine ⟨?_, fun _ => ?_⟩
  · rw [hc]; nlinarith
  · rw [hc, hnorm]; nlinarith

/-- An object whose `σ`-phases lie within `1/4` of `φ` has `Re(e^{-iπφ} Z) ≥ 0`. -/
theorem imPhase_sub_half_nonneg (σ : WithClassMap C v) {φ : ℝ} {X : C} (hX0 : ¬IsZero X)
    (hplus : |σ.slicing.phiPlus C X hX0 - φ| ≤ 1 / 4)
    (hminus : |σ.slicing.phiMinus C X hX0 - φ| ≤ 1 / 4) :
    0 ≤ σ.imPhase (φ - 1 / 2) X := by
  obtain ⟨F, -, -, -, -, -, hb⟩ := σ.slicing.exists_hn_phase_bounds hX0
  rw [σ.imPhase_eq_sum _ F]
  refine Finset.sum_nonneg fun k _ => (σ.imPhase_sub_half_of_semistable (F.semistable k) ?_).1
  obtain ⟨h₁, h₂⟩ := hb k
  rw [abs_le] at hplus hminus ⊢
  constructor <;> linarith [hplus.1, hplus.2, hminus.1, hminus.2]

/-- **The mass argument.** Let `σ` have a phase gap at `φ` below `2m` of width `2ε`, `ε ≤ 1/8`.
A nonzero object `X` whose `σ`-phases lie within `2ε` of `φ` and which has
`Re(e^{-iπφ} Z_σ(X)) ≤ m` lies in `P_σ(φ)`: each `σ`-HN factor `A` has
`|Z_σ(A)| < 2 Re(e^{-iπφ} Z_σ(A)) ≤ 2m`, so its phase is `φ`. -/
theorem semistable_of_imPhase_sub_half_le (σ : WithClassMap C v) {φ m ε : ℝ} (hε : ε ≤ 1 / 8)
    (hgap : σ.IsPhaseGap φ (2 * m) ε) {X : C} (hX0 : ¬IsZero X)
    (hplus : |σ.slicing.phiPlus C X hX0 - φ| < 2 * ε)
    (hminus : |σ.slicing.phiMinus C X hX0 - φ| < 2 * ε)
    (hc : σ.imPhase (φ - 1 / 2) X ≤ m) : σ.slicing.P φ X := by
  obtain ⟨F, hn, hfirst, hlast, hp, hm', hb⟩ := σ.slicing.exists_hn_phase_bounds hX0
  have hnear : ∀ k, |F.φ k - φ| < 2 * ε := fun k => by
    obtain ⟨h₁, h₂⟩ := hb k
    rw [abs_lt] at hplus hminus ⊢
    constructor <;> linarith [hplus.1, hplus.2, hminus.1, hminus.2]
  have hterm := fun k => σ.imPhase_sub_half_of_semistable (F.semistable k)
    ((hnear k).le.trans (by linarith))
  have hsum := σ.imPhase_eq_sum (φ - 1 / 2) F
  have hle : ∀ k, σ.imPhase (φ - 1 / 2) (F.factor k) ≤ m := fun k => by
    refine le_trans ?_ (hsum ▸ hc)
    exact Finset.single_le_sum (f := fun i => σ.imPhase (φ - 1 / 2) (F.factor i))
      (fun i _ => (hterm i).1) (Finset.mem_univ k)
  have hphase : ∀ k, ¬IsZero (F.factor k) → F.φ k = φ := fun k hk =>
    hgap (F.semistable k) hk (by linarith [(hterm k).2 hk, hle k]) (hnear k)
  have h₁ : σ.slicing.phiPlus C X hX0 = φ := by rw [← hp]; exact hphase _ hfirst
  have h₂ : σ.slicing.phiMinus C X hX0 = φ := by rw [← hm']; exact hphase _ hlast
  exact σ.slicing.semistable_of_phiPlus_le_of_le_phiMinus hX0 h₁.le h₂.ge

/-! ### The radius -/

/-- `η` is a **radius** for `(σ, φ, m)`: `0 < η ≤ 1/8`, and no nonzero `σ`-semistable object
whose charge has modulus less than `2m` has a phase `ψ` with `0 < |ψ - φ| < 2η`. -/
def IsRadius (σ : WithClassMap C v) (φ m η : ℝ) : Prop :=
  0 < η ∧ η ≤ 1 / 8 ∧ σ.IsPhaseGap φ (2 * m) η

/-- A radius exists when the charges of the nonzero `σ`-semistable objects whose charge has
modulus less than `2m` lie in a finite set. -/
theorem exists_isRadius (σ : WithClassMap C v) {m : ℝ} {S : Set ℂ} (hS : S.Finite)
    (hcls : ∀ ⦃ψ : ℝ⦄ ⦃G : C⦄, σ.slicing.P ψ G → ¬IsZero G → ‖σ.charge G‖ < 2 * m →
      σ.charge G ∈ S) (φ : ℝ) : ∃ η, σ.IsRadius φ m η := by
  obtain ⟨ε, hε, hε8, hgap, -⟩ := σ.exists_isPhaseGap hS hcls {φ}
  exact ⟨ε, hε, hε8.le, hgap φ (Finset.mem_singleton_self φ)⟩

/-- A radius exists under the support property for a function with finite sublevel sets. -/
theorem exists_isRadius_of_hasSupport (σ : WithClassMap C v) {N : Λ → ℝ} {K : ℝ}
    (hK : σ.HasSupport N K) (hN : ∀ r : ℝ, {x | N x ≤ r}.Finite) (φ m : ℝ) :
    ∃ η, σ.IsRadius φ m η := by
  obtain ⟨S, hS, hcls⟩ := σ.finite_charges_of_hasSupport hK hN (2 * m)
  exact σ.exists_isRadius hS hcls φ

theorem IsRadius.mono {σ : WithClassMap C v} {φ m η η' : ℝ} (h : σ.IsRadius φ m η)
    (hη' : 0 < η') (hle : η' ≤ η) : σ.IsRadius φ m η' :=
  ⟨hη', hle.trans h.2.1, fun _ _ hP hG hR hψ => h.2.2 hP hG hR (by linarith)⟩

/-! ### Semistability near `σ` -/

section Near

variable (σ τ : WithClassMap C v) {φ m η : ℝ}

/-- **Semistable objects near `σ` of bounded charge lie in `P_σ(φ)`.** Let `η` be a radius for
`(σ, φ, m)` and let the slicing of `τ` be `η`-close to that of `σ`. A `τ`-semistable object `E` of
phase `ψ` with `|ψ - φ| < η` and `|Z_σ(E)| ≤ m` lies in `P_σ(φ)`. -/
theorem semistable_of_phaseClose (hη : σ.IsRadius φ m η)
    (hclose : σ.slicing.PhaseClose τ.slicing η) {ψ : ℝ} {E : C} (hE : τ.slicing.P ψ E)
    (hψ : |ψ - φ| < η) (hEm : ‖σ.charge E‖ ≤ m) : σ.slicing.P φ E := by
  by_cases hE0 : IsZero E
  · exact σ.slicing.zero_mem_of_isZero C φ _ hE0
  obtain ⟨hp, hm⟩ := σ.abs_phi_sub_lt_of_phaseClose τ hclose hE hE0 hψ
  exact σ.semistable_of_imPhase_sub_half_le hη.2.1 hη.2.2 hE0 hp hm
    ((σ.imPhase_le_norm _ E).trans hEm)

/-- The two ends of a distinguished triangle `U → B → Q` with `B ∈ P_σ(φ)`, `|Z_σ(B)| ≤ m`, `U`
`τ`-semistable of phase `ψ₁` within `η` of `φ` and `Q` of `τ`-phases in `(φ - η, ψ₁)`, lie in
`P_σ(φ)`: both have `σ`-phases within `2η` of `φ`, and `c(U) + c(Q) = c(B) ≤ m` with both terms
non-negative. -/
theorem semistable_of_triangle_of_phaseClose [IsTriangulated C] (hη : σ.IsRadius φ m η)
    (hclose : σ.slicing.PhaseClose τ.slicing η) {B U Q : C} {i : U ⟶ B} {p : B ⟶ Q}
    {δ : Q ⟶ U⟦(1 : ℤ)⟧} (hT : Triangle.mk i p δ ∈ distTriang C) (hB : σ.slicing.P φ B)
    (hBm : ‖σ.charge B‖ ≤ m) {ψ₁ : ℝ} (hUτ : τ.slicing.P ψ₁ U) (hψ₁ : |ψ₁ - φ| < η)
    (hQτ : τ.slicing.ltProp C ψ₁ Q) : σ.slicing.P φ U ∧ σ.slicing.P φ Q := by
  obtain ⟨hη0, hη8, hgap⟩ := hη
  obtain ⟨hψl, hψr⟩ := abs_lt.mp hψ₁
  -- `σ`-phases of `Q`
  have hQnear : ∀ hQ0 : ¬IsZero Q, |σ.slicing.phiPlus C Q hQ0 - φ| < 2 * η ∧
      |σ.slicing.phiMinus C Q hQ0 - φ| < 2 * η := fun hQ0 => by
    have hBgt : τ.slicing.gtProp C (φ - η) B :=
      hclose.gtProp_of_geProp (σ.slicing.geProp_of_semistable C hB)
    have hU1 : τ.slicing.gtProp C (φ - η) (U⟦(1 : ℤ)⟧) :=
      τ.slicing.gtProp_shift_one (τ.slicing.gtProp_of_semistable C hUτ (by linarith))
    have hQgt : τ.slicing.gtProp C (φ - η) Q :=
      τ.slicing.gtProp_ext₂ (rot_of_distTriang _ hT) hBgt hU1
    have hQlt : τ.slicing.ltProp C (φ + η) Q :=
      τ.slicing.ltProp_mono C (by linarith : ψ₁ ≤ φ + η) _ hQτ
    exact σ.abs_phi_sub_lt_of_mem_interval τ hclose hQ0 hQgt hQlt
  have hUnear : ∀ hU0 : ¬IsZero U, |σ.slicing.phiPlus C U hU0 - φ| < 2 * η ∧
      |σ.slicing.phiMinus C U hU0 - φ| < 2 * η := fun hU0 =>
    σ.abs_phi_sub_lt_of_phaseClose τ hclose hUτ hU0 hψ₁
  have hnn : ∀ (X : C), (∀ hX0 : ¬IsZero X, |σ.slicing.phiPlus C X hX0 - φ| < 2 * η ∧
      |σ.slicing.phiMinus C X hX0 - φ| < 2 * η) → 0 ≤ σ.imPhase (φ - 1 / 2) X := fun X hX => by
    by_cases hX0 : IsZero X
    · exact (σ.imPhase_isZero _ hX0).ge
    exact σ.imPhase_sub_half_nonneg hX0 ((hX hX0).1.le.trans (by linarith))
      ((hX hX0).2.le.trans (by linarith))
  have hsum := σ.imPhase_triangle (φ - 1 / 2) _ hT
  have hcB := (σ.imPhase_le_norm (φ - 1 / 2) B).trans hBm
  simp only [Triangle.mk_obj₁, Triangle.mk_obj₂, Triangle.mk_obj₃] at hsum
  have hcU := hnn U hUnear
  have hcQ := hnn Q hQnear
  constructor
  · by_cases hU0 : IsZero U
    · exact σ.slicing.zero_mem_of_isZero C φ _ hU0
    exact σ.semistable_of_imPhase_sub_half_le hη8 hgap hU0 (hUnear hU0).1 (hUnear hU0).2
      (by linarith)
  · by_cases hQ0 : IsZero Q
    · exact σ.slicing.zero_mem_of_isZero C φ _ hQ0
    exact σ.semistable_of_imPhase_sub_half_le hη8 hgap hQ0 (hQnear hQ0).1 (hQnear hQ0).2
      (by linarith)

/-- **Semistability near `σ` is tested in `P_σ(φ)`.** Let `η` be a radius for `(σ, φ, m)` and let
the slicing of `τ` be `η`-close to that of `σ`. A nonzero `E ∈ P_σ(φ)` with `|Z_σ(E)| ≤ m` is
`τ`-semistable if and only if every subobject `V → E` in `P_σ(φ)` (a distinguished triangle
`V → E → Q` with `V, Q ∈ P_σ(φ)`) has `τ`-phase at most that of `E`:
`Im w(V) Re w(E) ≤ Im w(E) Re w(V)` for the rotated charge `w = e^{-iπφ} Z_τ`. -/
theorem semistable_iff_forall_imPhase_le [IsTriangulated C] (hη : σ.IsRadius φ m η)
    (hclose : σ.slicing.PhaseClose τ.slicing η) {E : C} (hE : σ.slicing.P φ E)
    (hE0 : ¬IsZero E) (hEm : ‖σ.charge E‖ ≤ m) :
    (∃ ψ, τ.slicing.P ψ E) ↔
      ∀ ⦃V Q : C⦄ {j : V ⟶ E} {q : E ⟶ Q} {δ : Q ⟶ V⟦(1 : ℤ)⟧},
        Triangle.mk j q δ ∈ distTriang C → σ.slicing.P φ V → σ.slicing.P φ Q →
          τ.imPhase φ V * τ.imPhase (φ - 1 / 2) E ≤ τ.imPhase φ E * τ.imPhase (φ - 1 / 2) V := by
  have hη4 : η ≤ 1 / 4 := hη.2.1.trans (by norm_num)
  have h0 : ∀ ψ, τ.slicing.ltProp C ψ (0 : C) := fun ψ =>
    τ.slicing.ltProp_of_isZero C (isZero_zero C) ψ
  constructor
  · -- `E` is its own first `τ`-HN step
    rintro ⟨ψ, hψ⟩ V Q j q δ hT hV hQ
    exact (σ.greedy_rule τ hη4 hclose (contractible_distinguished E) hψ hE0 (h0 ψ) hE hT hV
      hQ).1
  · intro hsub
    by_contra hns
    push Not at hns
    -- the first `τ`-HN step `X → E → Y` at the top phase `ψ₁`
    set ψ₁ := τ.slicing.phiPlus C E hE0 with hψ₁def
    obtain ⟨X, Y, f, g, h, hT, hX, hY⟩ := τ.slicing.exists_split_geProp_ltProp ψ₁ E
    have hEle : τ.slicing.leProp C ψ₁ E := τ.slicing.leProp_of_phiPlus_le hE0 le_rfl
    have hXτ : τ.slicing.P ψ₁ X := τ.slicing.semistable_of_isCoreflection_geProp
      (τ.slicing.isCoreflection_geProp_of_top hT hX hY) hEle
    have hX0 : ¬IsZero X := fun hX0 => by
      have hElt : τ.slicing.ltProp C ψ₁ E := τ.slicing.ltProp_ext₂ hT (h0' hX0) hY
      exact lt_irrefl _ (τ.slicing.phiPlus_lt_of_ltProp hE0 hElt)
    have hY0 : ¬IsZero Y := fun hY0 =>
      hns ψ₁ (τ.slicing.semistable_of_geProp_of_leProp
        (τ.slicing.geProp_ext₂ hT hX (Or.inl hY0)) hEle)
    -- `ψ₁` is within `η` of `φ`
    have hψ₁ : |ψ₁ - φ| < η := by
      have h := (hclose E hE0).1
      rw [(σ.slicing.phiPlus_eq_phiMinus_of_semistable hE0 hE).1] at h
      exact h
    -- both ends lie in `P_σ(φ)`
    obtain ⟨hXσ, hYσ⟩ :=
      σ.semistable_of_triangle_of_phaseClose τ hη hclose hT hE hEm hXτ hψ₁ hY
    -- comparing `X` with `E` both ways forces `E` to factor through `X`
    have h₁ := hsub hT hXσ hYσ
    obtain ⟨h₂, heq⟩ := σ.greedy_rule τ hη4 hclose hT hXτ hX0 hY hXσ
      (contractible_distinguished E) hE (σ.slicing.zero_mem_of_isZero C φ _ (isZero_zero C))
    obtain ⟨s, hs⟩ := heq (le_antisymm h₂ h₁)
    -- so `g = 0`, and then `Y = 0`
    have hg : g = 0 := by
      have hcomp : f ≫ g = 0 := comp_distTriang_mor_zero₁₂ _ hT
      calc g = 𝟙 E ≫ g := (Category.id_comp g).symm
        _ = s ≫ f ≫ g := by rw [← Category.assoc, hs]
        _ = 0 := by rw [hcomp, comp_zero]
    obtain ⟨y, hy⟩ := Triangle.yoneda_exact₃ _ hT (𝟙 Y) (by simp [hg])
    have hX1 : τ.slicing.gtProp C ψ₁ (X⟦(1 : ℤ)⟧) :=
      τ.slicing.gtProp_anti C (by push_cast; linarith) _ (τ.slicing.gtProp_shift C (ψ₁ - 1 / 2) X 1
        (τ.slicing.gtProp_of_semistable C hXτ (by linarith : ψ₁ - 1 / 2 < ψ₁)))
    have hy0 : y = 0 := τ.slicing.hom_eq_zero_of_gtProp_leProp hX1
      (τ.slicing.leProp_of_ltProp C _ hY) y
    exact hY0 (IsZero.of_iso (isZero_zero C) (by
      refine ⟨0, 0, ?_, (isZero_zero C).eq_of_src _ _⟩
      simpa [hy0] using hy.symm))
where
  h0' {X : C} (hX0 : IsZero X) {ψ : ℝ} : τ.slicing.ltProp C ψ X := τ.slicing.ltProp_of_isZero C hX0 ψ

end Near

end PreStabilityCondition.WithClassMap

end CategoryTheory.Triangulated
