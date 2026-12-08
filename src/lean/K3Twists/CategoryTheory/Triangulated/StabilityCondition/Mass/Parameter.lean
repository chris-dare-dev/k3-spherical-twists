/-
Copyright (c) 2026 Chris Dare. All rights reserved.
Released under the MIT license.
-/
import K3Twists.CategoryTheory.Triangulated.StabilityCondition.Mass.CutLoss
import K3Twists.CategoryTheory.Triangulated.StabilityCondition.MassDefect

/-!
# The mass with a parameter

For a prestability condition `σ = (P, Z)` and a real number `t`, the **mass with parameter `t`**
of an object `E` with HN factors `A_i` of phases `φ_i` is

  `m_{σ,t}(E) = Σ_i |Z(A_i)| e^{t φ_i}`

(`PreStabilityCondition.WithClassMap.massParam`; Dimitrov–Haiden–Katzarkov–Kontsevich,
arXiv:1307.8418, §4.5, and Ikeda, arXiv:1612.00995, §3). At `t = 0` it is the mass. This file
extends the mass defect identity of `MassDefect.lean` to every `t`.

* **The average over hearts.** For `a ∈ ℝ` let `Hᵏ_a` be the cohomology functors of the heart
  `P((a, a + 1])` and `ℓ_a = Im(e^{-iπa} Z)`. Then
  `m_{σ,t}(E) = (π² + t²) / (π (1 + e^{-t})) ∫₀¹ Σ_k e^{t(a - k)} ℓ_a(Hᵏ_a E) da`
  (`PreStabilityCondition.WithClassMap.massParam_eq_integral`). The integral over `[0, 1]` with
  the sum over `k` is the integral over all hearts `P((s, s + 1])`, `s ∈ ℝ`, folded by
  `s = a - k`. The analytic input is `∫₀¹ e^{-tr} sin(πr) dr = π (1 + e^{-t}) / (π² + t²)`
  (`PreStabilityCondition.WithClassMap.integral_exp_neg_mul_sin`).
* **The defect formula.** For a distinguished triangle `T₁ → T₂ → T₃ → T₁⟦1⟧`,
  `m_{σ,t}(T₁) + m_{σ,t}(T₃) - m_{σ,t}(T₂) = ((π² + t²) / π) ∫₀¹ Σ_k e^{t(a - k)} ℓ_a(I^k_a) da`,
  where `I^k_a` is the image of the connecting morphism `Hᵏ_a T₃ → H^{k+1}_a T₁`
  (`PreStabilityCondition.WithClassMap.massParam_add_sub_eq_integral`). So the mass with
  parameter is subadditive on triangles
  (`PreStabilityCondition.WithClassMap.massParam_le_add_of_distTriang`).
* **Additivity does not depend on `t`.** The mass with parameter `t` is additive on a triangle
  for one `t` exactly when it is for all `t`, exactly when the cut composites vanish, with either
  kind of truncation (`PreStabilityCondition.WithClassMap.massParam_eq_add_tfae`,
  `CategoryTheory.Triangulated.Slicing.forall_cutVanishesGt_iff`).

The proof of the inequality uses neither the comparison of HN polygons of Ikeda's proof nor the
argument of Halpern-Leistner and Robotis: it weights the identity of one heart
(`PreStabilityCondition.WithClassMap.heartWeight_add_sub_eq`) by `e^{t(a - k)}`.

## Main definitions

* `PreStabilityCondition.WithClassMap.massParam`: the mass with parameter `t`.
* `PreStabilityCondition.WithClassMap.sinMassParam`: `Σ_k e^{t(a - k)} ℓ_a(Hᵏ_a E)`.
* `CategoryTheory.Triangulated.Slicing.CutVanishesGt`: the cut composite at a `(> t, ≤ t)` cut
  vanishes.

## Main results

* `PreStabilityCondition.WithClassMap.massParam_eq_integral`: the average over hearts.
* `PreStabilityCondition.WithClassMap.massParam_add_sub_eq_integral`: the defect formula.
* `PreStabilityCondition.WithClassMap.massParam_le_add_of_distTriang`: the triangle inequality.
* `PreStabilityCondition.WithClassMap.massParam_eq_add_tfae`: additivity for one `t`, for all
  `t`, and the vanishing of the cut composites, at the cuts `(≥ t, < t)` or at the cuts
  `(> s, ≤ s)`, are equivalent.
* `CategoryTheory.Triangulated.Slicing.forall_cutVanishesGt_iff`: the cut composites vanish at
  every cut `(> s, ≤ s)` exactly when they vanish at every cut `(≥ t, < t)`.
* `PreStabilityCondition.WithClassMap.massParam_shift`, `massParam_biprod`: the values at a shift
  and at a direct sum.

## References

* G. Dimitrov, F. Haiden, L. Katzarkov, M. Kontsevich, *Dynamical systems and categories*,
  arXiv:1307.8418, §4.5 (the mass with parameter).
* A. Ikeda, *Mass growth of objects and categorical entropy*, arXiv:1612.00995, Proposition 3.3
  (the inequality).
* A. Bapat, A. Deopurkar, A. Licata, *Spherical objects and stability conditions on 2-CY quiver
  categories*, arXiv:2006.15722, Appendix A (additivity and the cut composites).

## Tags

mass, mass with parameter, stability condition, heart, triangle inequality
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open scoped ZeroObject

universe u v u'

namespace CategoryTheory.Triangulated

variable {C : Type u} [Category.{v} C] [HasZeroObject C] [HasShift C ℤ]
  [Preadditive C] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]

/-! ### The cut composites at strict cuts -/

/-- The cut composite `Q_{>t} → Q → U⟦1⟧ → U_{≤t}⟦1⟧` of a map `δ : Q ⟶ U⟦1⟧` vanishes, for some
choice of the `(> t, ≤ t)` truncation of `U` and of the coreflection of `Q` into `P(> t)`: the
form of `Slicing.CutVanishes` for the `(> t, ≤ t)` truncations. -/
def Slicing.CutVanishesGt (s : Slicing C) (t : ℝ) {U Q : C} (δ : Q ⟶ U⟦(1 : ℤ)⟧) : Prop :=
  ∃ (U₁ U₂ : C) (ιU : U₁ ⟶ U) (πU : U ⟶ U₂) (εU : U₂ ⟶ U₁⟦(1 : ℤ)⟧) (Q₁ : C) (ιQ : Q₁ ⟶ Q),
    Triangle.mk ιU πU εU ∈ distTriang C ∧ s.gtProp C t U₁ ∧ s.leProp C t U₂ ∧
      (s.gtProp C t).IsCoreflection ιQ ∧ ιQ ≫ δ ≫ πU⟦(1 : ℤ)⟧' = 0

namespace Slicing

/-- A vanishing cut composite `ιQ ≫ δ ≫ πU⟦1⟧` stays zero when `ιQ` is replaced by a map that
factors through it and `πU` by a map killing the first map of the triangle of `πU`. -/
theorem cut_comp_eq_zero_of_factor {U Q U₁ U₂ U₂' Q₁ Q₁' : C} (δ : Q ⟶ U⟦(1 : ℤ)⟧)
    {ιU : U₁ ⟶ U} {πU : U ⟶ U₂} {εU : U₂ ⟶ U₁⟦(1 : ℤ)⟧}
    (hU : Triangle.mk ιU πU εU ∈ distTriang C) (πU' : U ⟶ U₂') (hπ : ιU ≫ πU' = 0)
    (ιQ : Q₁ ⟶ Q) (ιQ' : Q₁' ⟶ Q) (α : Q₁' ⟶ Q₁) (hα : α ≫ ιQ = ιQ')
    (h0 : ιQ ≫ δ ≫ πU⟦(1 : ℤ)⟧' = 0) : ιQ' ≫ δ ≫ πU'⟦(1 : ℤ)⟧' = 0 := by
  obtain ⟨φ, hφ⟩ := Triangle.yoneda_exact₂ _ hU πU' hπ
  change πU' = πU ≫ φ at hφ
  rw [hφ, Functor.map_comp, ← hα]
  simp only [Category.assoc]
  rw [reassoc_of% h0]
  simp

private lemma gtProp_of_geProp_of_lt (s : Slicing C) {r t : ℝ} (hrt : r < t) {X : C}
    (hX : s.geProp C t X) : s.gtProp C r X := by
  rcases hX with hX | ⟨F, hF, hge⟩
  · exact Or.inl hX
  · exact Or.inr ⟨F, hF, hrt.trans_le hge⟩

private lemma ltProp_of_leProp_of_lt_cut (s : Slicing C) {r t : ℝ} (hrt : r < t) {X : C}
    (hX : s.leProp C r X) : s.ltProp C t X := by
  rcases hX with hX | ⟨F, hF, hle⟩
  · exact Or.inl hX
  · exact Or.inr ⟨F, hF, hle.trans_lt hrt⟩

/-- **The two kinds of cut agree when all cuts are taken.** For `δ : Q ⟶ U⟦1⟧`, the composites
`Q_{>s} → Q → U⟦1⟧ → U_{≤s}⟦1⟧` vanish for every real `s` exactly when the composites
`Q_{≥t} → Q → U⟦1⟧ → U_{<t}⟦1⟧` vanish for every real `t`. A cut at `t` is compared with the strict
cut at some `s < t` below the phases of `U_{<t}`, and a strict cut at `s` with the cut at some
`t > s` below the phases of `Q_{>s}`. -/
theorem forall_cutVanishesGt_iff [IsTriangulated C] (s : Slicing C) {U Q : C}
    (δ : Q ⟶ U⟦(1 : ℤ)⟧) : (∀ t, s.CutVanishesGt t δ) ↔ ∀ t, s.CutVanishes t δ := by
  constructor
  · intro h t
    obtain ⟨U₁, U₂, ιU, πU, εU, hU, hU₁, hU₂⟩ := s.exists_split_geProp_ltProp t U
    obtain ⟨Q₁, ιQ, hQ⟩ := s.exists_isCoreflection_geProp t Q
    obtain ⟨r, hrt, hU₂r⟩ : ∃ r < t, s.leProp C r U₂ := by
      rcases hU₂ with hZ | ⟨F, hF, hlt⟩
      · exact ⟨t - 1, by linarith, Or.inl hZ⟩
      · exact ⟨_, hlt, Or.inr ⟨F, hF, le_rfl⟩⟩
    obtain ⟨V₁, V₂, ιV, πV, εV, Q₁', ιQ', hV, hV₁, -, hQ', h0⟩ := h r
    have hQ₁ : s.gtProp C r Q₁ := gtProp_of_geProp_of_lt s hrt hQ.prop
    exact ⟨U₁, U₂, ιU, πU, εU, Q₁, ιQ, hU, hU₁, hU₂, hQ,
      cut_comp_eq_zero_of_factor δ hV πU (s.hom_eq_zero_of_gtProp_leProp hV₁ hU₂r _) ιQ' ιQ
        (hQ'.lift hQ₁ ιQ) (hQ'.lift_comp hQ₁ ιQ) h0⟩
  · intro h t
    obtain ⟨U₁, U₂, ιU, πU, εU, hU, hU₁, hU₂⟩ := s.exists_split_gtProp_leProp t U
    obtain ⟨Q₁, ιQ, hQ⟩ := s.exists_isCoreflection_gtProp t Q
    obtain ⟨r, htr, hQ₁⟩ : ∃ r, t < r ∧ s.geProp C r Q₁ := by
      rcases hQ.prop with hZ | ⟨F, hF, hgt⟩
      · exact ⟨t + 1, by linarith, Or.inl hZ⟩
      · exact ⟨_, hgt, Or.inr ⟨F, hF, le_rfl⟩⟩
    obtain ⟨V₁, V₂, ιV, πV, εV, Q₁', ιQ', hV, hV₁, -, hQ', h0⟩ := h r
    exact ⟨U₁, U₂, ιU, πU, εU, Q₁, ιQ, hU, hU₁, hU₂, hQ,
      cut_comp_eq_zero_of_factor δ hV πU
        (s.zero_of_geProp_ltProp_at C r hV₁ (ltProp_of_leProp_of_lt_cut s htr hU₂) _) ιQ' ιQ
        (hQ'.lift hQ₁ ιQ) (hQ'.lift_comp hQ₁ ιQ) h0⟩

end Slicing

namespace PreStabilityCondition.WithClassMap

variable {Λ : Type u'} [AddCommGroup Λ] {v : K₀ C →+ Λ} (σ : WithClassMap C v)

/-! ### The analytic kernel -/

/-- **The kernel of the average**: `∫₀¹ e^{-tr} sin(πr) dr = π (1 + e^{-t}) / (π² + t²)`. -/
theorem integral_exp_neg_mul_sin (t : ℝ) :
    ∫ r in (0 : ℝ)..1, Real.exp (-(t * r)) * Real.sin (Real.pi * r) =
      Real.pi * (1 + Real.exp (-t)) / (Real.pi ^ 2 + t ^ 2) := by
  have hden : Real.pi ^ 2 + t ^ 2 ≠ 0 := by positivity
  let F : ℝ → ℝ := fun r ↦
    -(Real.exp (-(t * r)) * (t * Real.sin (Real.pi * r) + Real.pi * Real.cos (Real.pi * r))) /
      (Real.pi ^ 2 + t ^ 2)
  have hF : ∀ x, HasDerivAt F (Real.exp (-(t * x)) * Real.sin (Real.pi * x)) x := by
    intro x
    have h₁ : HasDerivAt (fun r ↦ Real.exp (-(t * r))) (Real.exp (-(t * x)) * (-(t * 1))) x :=
      ((hasDerivAt_id x).const_mul t).neg.exp
    have hs : HasDerivAt (fun r ↦ Real.sin (Real.pi * r))
        (Real.cos (Real.pi * x) * (Real.pi * 1)) x :=
      ((hasDerivAt_id x).const_mul Real.pi).sin
    have hc : HasDerivAt (fun r ↦ Real.cos (Real.pi * r))
        (-Real.sin (Real.pi * x) * (Real.pi * 1)) x :=
      ((hasDerivAt_id x).const_mul Real.pi).cos
    have h₂ := (hs.const_mul t).add (hc.const_mul Real.pi)
    have := ((h₁.mul h₂).neg).div_const (Real.pi ^ 2 + t ^ 2)
    convert this using 1
    simp only [Pi.add_apply]
    field_simp
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ hF x)
    (by apply Continuous.intervalIntegrable; fun_prop)]
  simp only [F, mul_one, mul_zero, neg_zero, Real.exp_zero, Real.sin_pi, Real.cos_pi,
    Real.sin_zero, Real.cos_zero]
  field_simp
  ring

/-- The weight of a factor of phase `φ` in the heart `P((a, a + 1])`, after folding the hearts
onto `a ∈ [0, 1]`: `e^{t(a - k)} |sin(π(φ - a))|` with `k = ⌊a + 1 - φ⌋` the degree in which the
factor appears. -/
def paramKernel (t φ a : ℝ) : ℝ :=
  Real.exp (t * (a - ⌊a + 1 - φ⌋)) * |Real.sin (Real.pi * (φ - a))|

lemma paramKernel_periodic (t φ : ℝ) : Function.Periodic (paramKernel t φ) 1 := fun a ↦ by
  simp only [paramKernel]
  rw [show a + 1 + 1 - φ = (a + 1 - φ) + 1 by ring, Int.floor_add_one,
    show Real.pi * (φ - (a + 1)) = Real.pi * (φ - a) - Real.pi by ring, Real.sin_sub_pi, abs_neg]
  push_cast
  ring_nf

lemma paramKernel_eqOn (t φ : ℝ) :
    Set.EqOn (paramKernel t φ) (fun a ↦ Real.exp (t * a) * Real.sin (Real.pi * (φ - a)))
      (Set.uIcc (φ - 1) φ) := by
  intro a ha
  rw [Set.uIcc_of_le (by linarith)] at ha
  simp only [paramKernel]
  rcases ha.2.lt_or_eq with h | h
  · have hfl : ⌊a + 1 - φ⌋ = 0 := Int.floor_eq_zero_iff.2 ⟨by linarith [ha.1], by linarith⟩
    rw [hfl, Int.cast_zero, sub_zero, abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi
      (by nlinarith [Real.pi_pos]) (by nlinarith [Real.pi_pos, ha.1]))]
  · subst h
    simp

lemma intervalIntegrable_paramKernel (t φ a₁ a₂ : ℝ) :
    IntervalIntegrable (paramKernel t φ) MeasureTheory.volume a₁ a₂ := by
  refine (paramKernel_periodic t φ).intervalIntegrable one_ne_zero (t := φ - 1) ?_ a₁ a₂
  rw [show φ - 1 + 1 = φ by ring]
  refine (intervalIntegrable_congr ((paramKernel_eqOn t φ).mono Set.uIoc_subset_uIcc)).2 ?_
  apply Continuous.intervalIntegrable
  fun_prop

/-- `∫₀¹ e^{t(a - k)} |sin(π(φ - a))| da = e^{tφ} π (1 + e^{-t}) / (π² + t²)`. -/
theorem integral_paramKernel (t φ : ℝ) :
    ∫ a in (0 : ℝ)..1, paramKernel t φ a =
      Real.exp (t * φ) * (Real.pi * (1 + Real.exp (-t)) / (Real.pi ^ 2 + t ^ 2)) := by
  have h₁ := (paramKernel_periodic t φ).intervalIntegral_add_eq 0 (φ - 1)
  rw [zero_add, show φ - 1 + 1 = φ by ring] at h₁
  rw [h₁, intervalIntegral.integral_congr (paramKernel_eqOn t φ), ← integral_exp_neg_mul_sin t,
    ← intervalIntegral.integral_const_mul]
  have h₂ := intervalIntegral.integral_comp_sub_left
    (fun r ↦ Real.exp (t * (φ - r)) * Real.sin (Real.pi * r)) (a := φ - 1) (b := φ) φ
  simp only [sub_sub_cancel, sub_self] at h₂
  rw [h₂]
  refine intervalIntegral.integral_congr fun r _ ↦ ?_
  rw [← mul_assoc, ← Real.exp_add]
  ring_nf

/-! ### The mass with parameter -/

/-- The **mass with parameter `t`**, `m_{σ,t}(E) = Σ_i |Z(A_i)| e^{t φ_i}` over the HN factors
`A_i` of `E`, of phases `φ_i`. Any HN filtration gives the same value (`massParam_eq_sum`). -/
def massParam (t : ℝ) (E : C) : ℝ :=
  ∑ i, ‖σ.charge ((σ.slicing.hn_exists E).some.factor i)‖ *
    Real.exp (t * (σ.slicing.hn_exists E).some.φ i)

/-- The mass with parameter is the sum over **any** HN filtration. -/
theorem massParam_eq_sum (t : ℝ) {E : C} (F : HNFiltration C σ.slicing.P E) :
    σ.massParam t E = ∑ i, ‖σ.charge (F.factor i)‖ * Real.exp (t * F.φ i) :=
  HNFiltration.sum_factor_eq σ.slicing (fun φ X ↦ ‖σ.charge X‖ * Real.exp (t * φ))
    (fun _ _ _ e ↦ by simp only [charge_def, classOf_iso C v e])
    (fun _ _ hX ↦ by simp [charge_isZero σ hX]) _ F

/-- At `t = 0` the mass with parameter is the mass. -/
@[simp]
theorem massParam_zero (E : C) : σ.massParam 0 E = σ.mass E := by
  obtain ⟨F⟩ := σ.slicing.hn_exists E
  simp [σ.massParam_eq_sum 0 F, σ.mass_eq_sum F]

theorem massParam_nonneg (t : ℝ) (E : C) : 0 ≤ σ.massParam t E :=
  Finset.sum_nonneg fun _ _ ↦ by positivity

/-- Isomorphic objects have the same mass with parameter. -/
theorem massParam_iso (t : ℝ) {E E' : C} (e : E ≅ E') : σ.massParam t E = σ.massParam t E' := by
  obtain ⟨F⟩ := σ.slicing.hn_exists E
  rw [σ.massParam_eq_sum t F, σ.massParam_eq_sum t (F.ofIso C e)]
  rfl

theorem massParam_of_isZero (t : ℝ) {E : C} (hE : IsZero E) : σ.massParam t E = 0 := by
  rw [σ.massParam_eq_sum t (HNFiltration.zero C E hE)]
  rfl

/-- A semistable object of phase `φ` has mass with parameter `|Z(E)| e^{tφ}`. -/
theorem massParam_eq_of_semistable (t : ℝ) {φ : ℝ} {E : C} (hP : σ.slicing.P φ E) :
    σ.massParam t E = ‖σ.charge E‖ * Real.exp (t * φ) := by
  rw [σ.massParam_eq_sum t (HNFiltration.single C E φ hP)]
  change ∑ _ : Fin 1, _ = _
  rw [Fin.sum_univ_one]
  rfl

/-- **The mass with parameter at a shift**: `m_{σ,t}(E⟦n⟧) = e^{tn} m_{σ,t}(E)`. -/
theorem massParam_shift (t : ℝ) (E : C) (n : ℤ) :
    σ.massParam t (E⟦n⟧) = Real.exp (t * n) * σ.massParam t E := by
  obtain ⟨F⟩ := σ.slicing.hn_exists E
  rw [σ.massParam_eq_sum t (F.shift C σ.slicing n), σ.massParam_eq_sum t F, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  change ‖σ.charge ((F.factor i)⟦n⟧)‖ * Real.exp (t * (F.φ i + n)) = _
  rw [σ.norm_charge_shift, mul_add, Real.exp_add]
  ring

/-! ### The average over hearts -/

variable [IsTriangulated C]

/-- The weighted sum `Σ_k e^{t(a - k)} ℓ_a(Hᵏ_a E)` over the cohomology objects of `E` in the
heart `P((a, a + 1])`. Its integral over `a ∈ [0, 1]` is the integral of `e^{ts} ℓ_s(H⁰_s E)` over
all `s ∈ ℝ`, folded by `s = a - k`. -/
def sinMassParam (t a : ℝ) (E : C) : ℝ :=
  ∑ᶠ k : ℤ, Real.exp (t * (a - k)) *
    σ.heartWeight a (K₀.of C (((σ.slicing.heartHomology C a).shift k).obj E).obj)

lemma finite_support_sinMassParam_term (t a : ℝ) (E : C) :
    (Function.support fun k : ℤ ↦ Real.exp (t * (a - k)) *
      σ.heartWeight a (K₀.of C (((σ.slicing.heartHomology C a).shift k).obj E).obj)).Finite :=
  (σ.finite_support_heartWeight_heartHomology_shift a E).subset
    (Function.support_mul_subset_right _ _)

/-- `Σ_k e^{t(a - k)} ℓ_a(Hᵏ_a E) = Σ_i |Z(A_i)| e^{t(a - k_i)} |sin(π(φ_i - a))|` over the HN
factors, `k_i = ⌊a + 1 - φ_i⌋` being the degree in which `A_i` appears. -/
theorem sinMassParam_eq_sum (t a : ℝ) {E : C} (F : HNFiltration C σ.slicing.P E) :
    σ.sinMassParam t a E = ∑ i, ‖σ.charge (F.factor i)‖ * paramKernel t (F.φ i) a := by
  classical
  let S : Finset ℤ := Finset.univ.image fun i ↦ ⌊a + 1 - F.φ i⌋
  have hsupp : (Function.support fun k : ℤ ↦ Real.exp (t * (a - k)) * σ.heartWeight a
      (K₀.of C (((σ.slicing.heartHomology C a).shift k).obj E).obj)) ⊆ S := by
    refine (Function.support_mul_subset_right _ _).trans fun k hk ↦ ?_
    rw [Function.mem_support, σ.heartWeight_heartHomology_shift a F k] at hk
    obtain ⟨i, -, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero hk
    rw [ne_eq, ite_eq_right_iff, not_forall] at hi
    obtain ⟨hw, -⟩ := hi
    exact Finset.mem_coe.2
      (Finset.mem_image.2 ⟨i, Finset.mem_univ _, (window_iff_eq_floor.1 hw).symm⟩)
  rw [sinMassParam, finsum_eq_sum_of_support_subset _ hsupp]
  simp only [σ.heartWeight_heartHomology_shift a F, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hmem : ⌊a + 1 - F.φ i⌋ ∈ S := Finset.mem_image.2 ⟨i, Finset.mem_univ _, rfl⟩
  rw [Finset.sum_eq_single_of_mem _ hmem]
  · rw [ite_eq_left (window_iff_eq_floor.2 rfl), sin_window_eq_abs (window_iff_eq_floor.2 rfl),
      paramKernel]
    ring
  · intro k _ hk
    rw [ite_eq_right (fun h ↦ hk (window_iff_eq_floor.1 h)), mul_zero]

lemma intervalIntegrable_sinMassParam (t : ℝ) (E : C) (a₁ a₂ : ℝ) :
    IntervalIntegrable (fun a ↦ σ.sinMassParam t a E) MeasureTheory.volume a₁ a₂ := by
  obtain ⟨F⟩ := σ.slicing.hn_exists E
  have h : (fun a ↦ σ.sinMassParam t a E) =
      ∑ i, fun a ↦ ‖σ.charge (F.factor i)‖ * paramKernel t (F.φ i) a := by
    funext a
    rw [σ.sinMassParam_eq_sum t a F, Finset.sum_apply]
  rw [h]
  exact IntervalIntegrable.sum _ fun i _ ↦
    (intervalIntegrable_paramKernel t (F.φ i) a₁ a₂).const_mul _

/-- `∫₀¹ Σ_k e^{t(a - k)} ℓ_a(Hᵏ_a E) da = π (1 + e^{-t}) / (π² + t²) · m_{σ,t}(E)`. -/
theorem integral_sinMassParam (t : ℝ) (E : C) :
    ∫ a in (0 : ℝ)..1, σ.sinMassParam t a E =
      Real.pi * (1 + Real.exp (-t)) / (Real.pi ^ 2 + t ^ 2) * σ.massParam t E := by
  obtain ⟨F⟩ := σ.slicing.hn_exists E
  simp only [σ.sinMassParam_eq_sum t _ F]
  rw [intervalIntegral.integral_finsetSum fun i _ ↦
    (intervalIntegrable_paramKernel t (F.φ i) 0 1).const_mul _]
  simp only [intervalIntegral.integral_const_mul, integral_paramKernel, σ.massParam_eq_sum t F,
    Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by ring

/-- **The mass with parameter is an average over the hearts** `P((s, s + 1])`:

  `m_{σ,t}(E) = (π² + t²) / (π (1 + e^{-t})) ∫₀¹ Σ_k e^{t(a - k)} ℓ_a(Hᵏ_a E) da`,

with `ℓ_a = Im(e^{-iπa} Z)` and `Hᵏ_a` the cohomology functors of the heart `P((a, a + 1])`. The
right side is `∫_ℝ e^{ts} ℓ_s(H⁰_s E) ds`, folded onto `[0, 1]` by `s = a - k`. -/
theorem massParam_eq_integral (t : ℝ) (E : C) :
    σ.massParam t E = (Real.pi ^ 2 + t ^ 2) / (Real.pi * (1 + Real.exp (-t))) *
      ∫ a in (0 : ℝ)..1, ∑ᶠ k : ℤ, Real.exp (t * (a - k)) *
        σ.heartWeight a (K₀.of C (((σ.slicing.heartHomology C a).shift k).obj E).obj) := by
  change _ = _ * ∫ a in (0 : ℝ)..1, σ.sinMassParam t a E
  rw [σ.integral_sinMassParam]
  have : 0 < 1 + Real.exp (-t) := by positivity
  field_simp

/-! ### The defect formula -/

section Defect

variable (t a : ℝ) (T : Triangle C)

/-- **The pointwise defect identity with parameter.** For a distinguished triangle
`T₁ → T₂ → T₃ → T₁⟦1⟧`, the weighted sums `L_{t,a} = Σ_k e^{t(a - k)} ℓ_a(Hᵏ_a ·)` satisfy
`L_{t,a}(T₁) + L_{t,a}(T₃) - L_{t,a}(T₂) = (1 + e^{-t}) Σ_k e^{t(a - k)} ℓ_a(I^k_a)`. -/
theorem sinMassParam_add_sub_eq (hT : T ∈ distTriang C) :
    σ.sinMassParam t a T.obj₁ + σ.sinMassParam t a T.obj₃ - σ.sinMassParam t a T.obj₂ =
      (1 + Real.exp (-t)) * ∑ᶠ k : ℤ, Real.exp (t * (a - k)) *
        σ.heartWeight a (K₀.of C (σ.slicing.connectingImage C a T k).obj) := by
  let w : ℤ → ℝ := fun k ↦ Real.exp (t * (a - k))
  let ℓ : C → ℤ → ℝ := fun X k ↦
    w k * σ.heartWeight a (K₀.of C (((σ.slicing.heartHomology C a).shift k).obj X).obj)
  let ι : ℤ → ℝ := fun k ↦
    σ.heartWeight a (K₀.of C (σ.slicing.connectingImage C a T k).obj)
  have hℓ : ∀ X, (Function.support (ℓ X)).Finite := fun X ↦
    σ.finite_support_sinMassParam_term t a X
  have hι : (Function.support ι).Finite := σ.finite_support_heartWeight_connectingImage a T hT
  have hwι : (Function.support fun k ↦ w k * ι k).Finite :=
    hι.subset (Function.support_mul_subset_right _ _)
  have hwι' : (Function.support fun k ↦ w k * ι (k - 1)).Finite := by
    exact (hι.image (· + 1)).subset fun k hk ↦ ⟨k - 1,
      (Function.support_mul_subset_right (fun k ↦ w k) (fun k ↦ ι (k - 1)) hk :), by ring⟩
  have hk : ∀ k, ℓ T.obj₁ k + ℓ T.obj₃ k - ℓ T.obj₂ k = w k * ι (k - 1) + w k * ι k := by
    intro k
    have := σ.heartWeight_add_sub_eq a T hT k
    simp only [ℓ, ι]
    linear_combination (w k) * this
  have hshift : ∑ᶠ k, w k * ι (k - 1) = Real.exp (-t) * ∑ᶠ k, w k * ι k := by
    rw [mul_finsum, ← finsum_comp_equiv (Equiv.addRight (1 : ℤ))]
    refine finsum_congr fun k ↦ ?_
    simp only [Equiv.coe_addRight, add_sub_cancel_right, w]
    rw [← mul_assoc, ← Real.exp_add]
    push_cast
    ring_nf
  change ∑ᶠ k, ℓ T.obj₁ k + ∑ᶠ k, ℓ T.obj₃ k - ∑ᶠ k, ℓ T.obj₂ k = _
  rw [← finsum_add_distrib (hℓ _) (hℓ _), ← finsum_sub_distrib ((hℓ _).union (hℓ _) |>.subset
    (Function.support_add _ _)) (hℓ _), finsum_congr hk, finsum_add_distrib hwι' hwι, hshift]
  ring

lemma intervalIntegrable_sinMassParam_connectingImage (hT : T ∈ distTriang C) (a₁ a₂ : ℝ) :
    IntervalIntegrable (fun a ↦ ∑ᶠ k : ℤ, Real.exp (t * (a - k)) *
      σ.heartWeight a (K₀.of C (σ.slicing.connectingImage C a T k).obj))
      MeasureTheory.volume a₁ a₂ := by
  have hpos : 0 < 1 + Real.exp (-t) := by positivity
  have h : (fun a ↦ ∑ᶠ k : ℤ, Real.exp (t * (a - k)) *
      σ.heartWeight a (K₀.of C (σ.slicing.connectingImage C a T k).obj)) =
      fun a ↦ (σ.sinMassParam t a T.obj₁ + σ.sinMassParam t a T.obj₃ -
        σ.sinMassParam t a T.obj₂) / (1 + Real.exp (-t)) := by
    funext a
    rw [σ.sinMassParam_add_sub_eq t a T hT]
    field_simp
  rw [h]
  exact (((σ.intervalIntegrable_sinMassParam t _ _ _).add
    (σ.intervalIntegrable_sinMassParam t _ _ _)).sub
    (σ.intervalIntegrable_sinMassParam t _ _ _)).div_const _

/-- **The defect formula for the mass with parameter.** For a distinguished triangle
`T₁ → T₂ → T₃ → T₁⟦1⟧` and every real `t`,

  `m_{σ,t}(T₁) + m_{σ,t}(T₃) - m_{σ,t}(T₂) = ((π² + t²) / π) ∫₀¹ Σ_k e^{t(a - k)} ℓ_a(I^k_a) da`,

where `I^k_a` is the image of the connecting morphism `Hᵏ_a(T₃) → H^{k+1}_a(T₁)` of the heart
`P((a, a + 1])`. The right side is `((π² + t²) / π) ∫_ℝ e^{ts} ℓ_s(I_s) ds`, folded onto `[0, 1]`,
with `I_s` the image of `H⁰_s(T₃) → H⁰_s(T₁⟦1⟧)`. -/
theorem massParam_add_sub_eq_integral (hT : T ∈ distTriang C) :
    σ.massParam t T.obj₁ + σ.massParam t T.obj₃ - σ.massParam t T.obj₂ =
      (Real.pi ^ 2 + t ^ 2) / Real.pi * ∫ a in (0 : ℝ)..1, ∑ᶠ k : ℤ, Real.exp (t * (a - k)) *
        σ.heartWeight a (K₀.of C (σ.slicing.connectingImage C a T k).obj) := by
  have hpos : 0 < 1 + Real.exp (-t) := by positivity
  have hden : 0 < Real.pi ^ 2 + t ^ 2 := by positivity
  have hint : ∀ X : C, IntervalIntegrable (fun a ↦ σ.sinMassParam t a X)
      MeasureTheory.volume 0 1 := fun X ↦ σ.intervalIntegrable_sinMassParam t X 0 1
  rw [intervalIntegral.integral_congr (g := fun a ↦ (σ.sinMassParam t a T.obj₁ +
      σ.sinMassParam t a T.obj₃ - σ.sinMassParam t a T.obj₂) / (1 + Real.exp (-t))) fun a _ ↦ by
    simp only [σ.sinMassParam_add_sub_eq t a T hT]
    field_simp]
  rw [intervalIntegral.integral_div, intervalIntegral.integral_sub ((hint _).add (hint _))
    (hint _), intervalIntegral.integral_add (hint _) (hint _), σ.integral_sinMassParam,
    σ.integral_sinMassParam, σ.integral_sinMassParam]
  field_simp

/-- **The triangle inequality for the mass with parameter**: for every real `t`,
`m_{σ,t}(T₂) ≤ m_{σ,t}(T₁) + m_{σ,t}(T₃)` on a distinguished triangle. -/
theorem massParam_le_add_of_distTriang (hT : T ∈ distTriang C) :
    σ.massParam t T.obj₂ ≤ σ.massParam t T.obj₁ + σ.massParam t T.obj₃ := by
  have h := σ.massParam_add_sub_eq_integral t T hT
  have hnn : 0 ≤ ∫ a in (0 : ℝ)..1, ∑ᶠ k : ℤ, Real.exp (t * (a - k)) *
      σ.heartWeight a (K₀.of C (σ.slicing.connectingImage C a T k).obj) :=
    intervalIntegral.integral_nonneg zero_le_one fun a _ ↦
      finsum_nonneg fun k ↦ mul_nonneg (Real.exp_pos _).le (σ.heartWeight_nonneg a _)
  have : 0 ≤ (Real.pi ^ 2 + t ^ 2) / Real.pi := by positivity
  nlinarith

end Defect

/-! ### Additivity does not depend on the parameter -/

section Additivity

variable (T : Triangle C)

/-- In the degrees where a connecting image `I^k_a` has nonzero weight, the weight `e^{t(a - k)}` is
bounded below by a positive constant which depends only on `t` and the phases of `T₃`. -/
lemma exists_pos_mul_heartWeight_connectingImage_le (t : ℝ) (hT : T ∈ distTriang C) :
    ∃ c > 0, ∀ (a : ℝ) (k : ℤ),
      c * σ.heartWeight a (K₀.of C (σ.slicing.connectingImage C a T k).obj) ≤
        Real.exp (t * (a - k)) *
          σ.heartWeight a (K₀.of C (σ.slicing.connectingImage C a T k).obj) := by
  obtain ⟨F⟩ := σ.slicing.hn_exists T.obj₃
  let M : ℝ := ∑ i, (|F.φ i| + 1)
  refine ⟨Real.exp (-(|t| * M)), Real.exp_pos _, fun a k ↦ ?_⟩
  have hnn := σ.heartWeight_nonneg a (σ.slicing.connectingImage C a T k)
  rcases hnn.eq_or_lt with h0 | hpos
  · rw [← h0, mul_zero, mul_zero]
  have hH : σ.heartWeight a
      (K₀.of C (((σ.slicing.heartHomology C a).shift k).obj T.obj₃).obj) ≠ 0 := by
    have := σ.heartWeight_connectingImage_le a T hT k
    exact (hpos.trans_le this).ne'
  rw [σ.heartWeight_heartHomology_shift a F k] at hH
  obtain ⟨i, -, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero hH
  rw [ne_eq, ite_eq_right_iff, not_forall] at hi
  obtain ⟨hw, -⟩ := hi
  have hle : |F.φ i| + 1 ≤ M :=
    Finset.single_le_sum (f := fun j ↦ |F.φ j| + 1) (fun j _ ↦ by positivity)
      (Finset.mem_univ i)
  have hak : |a - k| ≤ |F.φ i| + 1 :=
    abs_le.2 ⟨by linarith [neg_abs_le (F.φ i), hw.2], by linarith [le_abs_self (F.φ i), hw.1]⟩
  have hexp : -(|t| * M) ≤ t * (a - k) := by
    have h1 : |t * (a - k)| ≤ |t| * M := by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (hak.trans hle) (abs_nonneg t)
    linarith [neg_abs_le (t * (a - k))]
  exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 hexp) hpos.le

/-- **Additivity of the mass with parameter does not depend on the parameter.** On a
distinguished triangle `T₁ → T₂ → T₃ → T₁⟦1⟧`, `m_{σ,t}` is additive exactly when the mass is. -/
theorem massParam_eq_add_iff_mass_eq_add (t : ℝ) (hT : T ∈ distTriang C) :
    σ.massParam t T.obj₂ = σ.massParam t T.obj₁ + σ.massParam t T.obj₃ ↔
      σ.mass T.obj₂ = σ.mass T.obj₁ + σ.mass T.obj₃ := by
  let ι : ℝ → ℤ → ℝ := fun a k ↦
    σ.heartWeight a (K₀.of C (σ.slicing.connectingImage C a T k).obj)
  constructor
  · intro h
    have hpos : 0 < (Real.pi ^ 2 + t ^ 2) / Real.pi := by positivity
    have hdef := σ.massParam_add_sub_eq_integral t T hT
    have hI : ∫ a in (0 : ℝ)..1, ∑ᶠ k : ℤ, Real.exp (t * (a - k)) * ι a k = 0 := by
      have : (Real.pi ^ 2 + t ^ 2) / Real.pi *
          ∫ a in (0 : ℝ)..1, ∑ᶠ k : ℤ, Real.exp (t * (a - k)) * ι a k = 0 := by
        rw [← hdef, h]
        ring
      exact (mul_eq_zero.1 this).resolve_left hpos.ne'
    obtain ⟨c, hc, hb⟩ := σ.exists_pos_mul_heartWeight_connectingImage_le T t hT
    have h0int : IntervalIntegrable (fun a ↦ ∑ᶠ k : ℤ, ι a k) MeasureTheory.volume 0 1 := by
      simpa using σ.intervalIntegrable_sinMassParam_connectingImage 0 T hT 0 1
    have hle : ∫ a in (0 : ℝ)..1, c * ∑ᶠ k : ℤ, ι a k ≤
        ∫ a in (0 : ℝ)..1, ∑ᶠ k : ℤ, Real.exp (t * (a - k)) * ι a k := by
      refine intervalIntegral.integral_mono_on zero_le_one (h0int.const_mul c)
        (σ.intervalIntegrable_sinMassParam_connectingImage t T hT 0 1) fun a _ ↦ ?_
      have hfin := σ.finite_support_heartWeight_connectingImage a T hT
      rw [mul_finsum]
      exact finsum_le_finsum (hfin.subset (Function.support_mul_subset_right _ _))
        (hfin.subset (Function.support_mul_subset_right _ _)) fun k ↦ hb a k
    rw [intervalIntegral.integral_const_mul, hI] at hle
    have hnn : 0 ≤ ∫ a in (0 : ℝ)..1, ∑ᶠ k : ℤ, ι a k :=
      intervalIntegral.integral_nonneg zero_le_one fun a _ ↦
        finsum_nonneg fun k ↦ σ.heartWeight_nonneg a _
    have h0 : ∫ a in (0 : ℝ)..1, ∑ᶠ k : ℤ, ι a k = 0 :=
      le_antisymm (by nlinarith) hnn
    have hm := σ.mass_add_sub_eq_integral T hT
    change _ = Real.pi * ∫ a in (0 : ℝ)..1, ∑ᶠ k : ℤ, ι a k at hm
    rw [h0, mul_zero] at hm
    linarith
  · intro h
    have hz := σ.heartWeight_connectingImage_eq_zero_of_mass_eq T hT h
    have hdef := σ.massParam_add_sub_eq_integral t T hT
    simp only [hz, mul_zero, finsum_zero, intervalIntegral.integral_zero] at hdef
    linarith

end Additivity

/-- **Additivity of the mass with parameter.** For a distinguished triangle
`U → E → Q →δ U⟦1⟧` the following are equivalent:

1. `m_{σ,t}(E) = m_{σ,t}(U) + m_{σ,t}(Q)` for some real `t`;
2. `m_{σ,t}(E) = m_{σ,t}(U) + m_{σ,t}(Q)` for every real `t`;
3. for every real `t` the cut composite `Q_{≥t} → Q → U⟦1⟧ → U_{<t}⟦1⟧` vanishes
   (`Slicing.CutVanishes`);
4. for every real `s` the cut composite `Q_{>s} → Q → U⟦1⟧ → U_{≤s}⟦1⟧` vanishes
   (`Slicing.CutVanishesGt`). -/
theorem massParam_eq_add_tfae {U E Q : C} {u : U ⟶ E} {e : E ⟶ Q} {δ : Q ⟶ U⟦(1 : ℤ)⟧}
    (hT : Triangle.mk u e δ ∈ distTriang C) :
    List.TFAE [∃ t : ℝ, σ.massParam t E = σ.massParam t U + σ.massParam t Q,
      ∀ t : ℝ, σ.massParam t E = σ.massParam t U + σ.massParam t Q,
      ∀ t : ℝ, σ.slicing.CutVanishes t δ,
      ∀ s : ℝ, σ.slicing.CutVanishesGt s δ] := by
  tfae_have 3 ↔ 4 := (σ.slicing.forall_cutVanishesGt_iff δ).symm
  tfae_have 1 → 3 := fun ⟨t, ht⟩ ↦ (σ.forall_cutVanishes_iff_mass_eq_add hT).2
    ((σ.massParam_eq_add_iff_mass_eq_add _ t hT).1 ht)
  tfae_have 3 → 2 := fun h t ↦ (σ.massParam_eq_add_iff_mass_eq_add _ t hT).2
    ((σ.forall_cutVanishes_iff_mass_eq_add hT).1 h)
  tfae_have 2 → 1 := fun h ↦ ⟨0, h 0⟩
  tfae_finish

/-- **The mass with parameter at a direct sum**: `m_{σ,t}(X ⊞ Y) = m_{σ,t}(X) + m_{σ,t}(Y)`. -/
theorem massParam_biprod (t : ℝ) (X Y : C) :
    σ.massParam t (X ⊞ Y) = σ.massParam t X + σ.massParam t Y :=
  (σ.massParam_eq_add_iff_mass_eq_add _ t (binaryBiproductTriangle_distinguished X Y)).2
    (σ.mass_biprod X Y)

/-! ### Two extensions in opposite directions -/

section OppositeExtension

omit [IsTriangulated C] in
/-- **Equality in `|Z(F)| ≤ m(F)` on a short interval of phases.** If the phases of `F` lie in an
interval `[b, a]` of length less than one and `|Z(F)| = m_σ(F)`, then `F` is semistable. -/
theorem exists_semistable_of_norm_charge_eq_mass {a b : ℝ} (hab : a < b + 1) {F : C}
    (hge : σ.slicing.geProp C b F) (hle : σ.slicing.leProp C a F)
    (h : ‖σ.charge F‖ = σ.mass F) : ∃ ψ, σ.slicing.P ψ F := by
  by_cases hX : IsZero F
  · exact ⟨0, σ.slicing.zero_mem_of_isZero C 0 F hX⟩
  obtain ⟨G, hn, hfirst, hlast⟩ := σ.slicing.exists_hn_nonzero_boundaries C hX
  have hplus : G.phiPlus C hn ≤ a := by
    rcases hle with hZ | ⟨G', hG', hGle⟩
    · exact absurd hZ hX
    · exact (G.phiPlus_le_of_firstFactor_nonzero C σ.slicing G' hn hG' hfirst).trans hGle
  have hminus : b ≤ G.phiMinus C hn := by
    rcases hge with hZ | ⟨G', hG', hGge⟩
    · exact absurd hZ hX
    · exact hGge.trans (G'.phiMinus_le_of_lastFactor_nonzero C σ.slicing G hG' hn hlast)
  have hz : σ.charge F = ∑ i, σ.charge (G.factor i) :=
    σ.charge_postnikovTower_eq_sum G.toPostnikovTower
  have hzpos : 0 < ‖σ.charge F‖ := h ▸ σ.mass_pos hX
  set z := σ.charge F with hzdef
  let u : ℂ := (starRingEnd ℂ) z / (‖z‖ : ℂ)
  have hu : ‖u‖ = 1 := by
    simp only [u, norm_div, Complex.norm_conj, Complex.norm_real, Real.norm_eq_abs,
      abs_norm]
    exact div_self hzpos.ne'
  have huz : (u * z).re = ‖z‖ := by
    simp only [u]
    rw [div_mul_eq_mul_div, Complex.conj_mul', ← Complex.ofReal_pow,
      ← Complex.ofReal_div, Complex.ofReal_re]
    field_simp
  have hle_i : ∀ i ∈ Finset.univ, (u * σ.charge (G.factor i)).re ≤ ‖σ.charge (G.factor i)‖ :=
    fun i _ ↦ (Complex.re_le_norm _).trans (by rw [norm_mul, hu, one_mul])
  have hsum : ∑ i, (u * σ.charge (G.factor i)).re = ∑ i, ‖σ.charge (G.factor i)‖ := by
    rw [← Complex.re_sum, ← Finset.mul_sum, ← hz, huz, h, σ.mass_eq_sum G]
  have heq := (Finset.sum_eq_sum_iff_of_le hle_i).1 hsum
  -- a nonzero factor of phase `ψ` has `u e^{iπψ} = 1`
  have hdir : ∀ i, ¬IsZero (G.factor i) →
      u * Complex.exp (↑(Real.pi * G.φ i) * Complex.I) = 1 := by
    intro i hi
    obtain ⟨m, hm, hZ⟩ := σ.compat (G.φ i) _ (G.semistable i) hi
    have hre := heq i (Finset.mem_univ i)
    rw [hZ, mul_left_comm, Complex.re_ofReal_mul, norm_mul, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos hm] at hre
    set w := u * Complex.exp (↑(Real.pi * G.φ i) * Complex.I)
    have hw : ‖w‖ = 1 := by
      rw [norm_mul, hu, one_mul, Complex.norm_exp_ofReal_mul_I]
    have hwre : w.re = 1 := by
      have := hre
      rw [Complex.norm_exp_ofReal_mul_I, mul_one] at this
      nlinarith
    have him : w.im = 0 := (Complex.abs_re_eq_norm).1 (by rw [hwre, hw, abs_one])
    exact Complex.ext (by simp [hwre]) (by simp [him])
  have hf := hdir _ hfirst
  have hl := hdir _ hlast
  have hexp : Complex.exp (↑(Real.pi * G.φ ⟨0, hn⟩) * Complex.I) =
      Complex.exp (↑(Real.pi * G.φ ⟨G.n - 1, by omega⟩) * Complex.I) := by
    have hu0 : u ≠ 0 := by intro h0; rw [h0, norm_zero] at hu; exact zero_ne_one hu
    exact mul_left_cancel₀ hu0 (hf.trans hl.symm)
  obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.1 hexp
  have hk' : G.φ ⟨0, hn⟩ = G.φ ⟨G.n - 1, by omega⟩ + 2 * k := by
    have hk2 : ((Real.pi * G.φ ⟨0, hn⟩ : ℝ) : ℂ) =
        ((Real.pi * G.φ ⟨G.n - 1, by omega⟩ + k * (2 * Real.pi) : ℝ) : ℂ) := by
      apply mul_right_cancel₀ Complex.I_ne_zero
      rw [hk]
      push_cast
      ring
    have hπ := Real.pi_pos
    have : Real.pi * (G.φ ⟨0, hn⟩ - G.φ ⟨G.n - 1, by omega⟩ - 2 * k) = 0 := by
      linear_combination Complex.ofReal_injective hk2
    have := (mul_eq_zero.1 this).resolve_left hπ.ne'
    linarith
  have hfirst_le : G.φ ⟨0, hn⟩ ≤ a := hplus
  have hlast_ge : b ≤ G.φ ⟨G.n - 1, by omega⟩ := hminus
  have hmono : G.φ ⟨G.n - 1, by omega⟩ ≤ G.φ ⟨0, hn⟩ :=
    G.hφ.antitone (Fin.mk_le_mk.2 (by omega))
  have hk0 : k = 0 := by
    have h1 : (0 : ℝ) ≤ 2 * k := by linarith
    have h2 : (2 * k : ℝ) < 1 := by linarith
    have : (0 : ℤ) ≤ k := by exact_mod_cast (by linarith : (0 : ℝ) ≤ k)
    have : k < 1 := by exact_mod_cast (by linarith : (k : ℝ) < 1)
    omega
  have hn1 : G.n = 1 := by
    by_contra hne
    have hlt : G.φ ⟨G.n - 1, by omega⟩ < G.φ ⟨0, hn⟩ := G.hφ (Fin.mk_lt_mk.mpr (by omega))
    rw [hk0] at hk'
    simp at hk'
    linarith
  exact ⟨_, G.semistable_of_length_one C σ.slicing.closedUnderIso hn1⟩

variable {φA φB : ℝ} {A B E F : C} (hA : σ.slicing.P φA A) (hB : σ.slicing.P φB B)
  (h₁ : φB < φA) {a : A ⟶ E} {b : E ⟶ B} {c : B ⟶ A⟦(1 : ℤ)⟧}
  (hE : Triangle.mk a b c ∈ distTriang C) {f : B ⟶ F} {g : F ⟶ A} {δ : A ⟶ B⟦(1 : ℤ)⟧}
  (hF : Triangle.mk f g δ ∈ distTriang C)

include hA hB h₁ hE in
/-- The extension of `B` by `A`, with `φ(B) < φ(A)`, has mass `|Z(A)| + |Z(B)|`. -/
theorem mass_eq_of_extension_of_phase_lt : σ.mass E = ‖σ.charge A‖ + ‖σ.charge B‖ := by
  rw [σ.mass_eq_add_of_triangle hE (σ.slicing.gtProp_of_semistable C hA h₁)
    (σ.slicing.leProp_of_semistable C hB le_rfl), σ.mass_eq_norm_charge_of_semistable hA,
    σ.mass_eq_norm_charge_of_semistable hB]

omit [IsTriangulated C] in
include hF in
lemma charge_eq_add_of_extension : σ.charge F = σ.charge A + σ.charge B := by
  have := K₀.of_triangle C _ hF
  simp only [Triangle.mk_obj₁, Triangle.mk_obj₂, Triangle.mk_obj₃] at this
  rw [charge_def, charge_def, charge_def, classOf, classOf, classOf, this, map_add, map_add,
    add_comm]

include hA hB h₁ hE hF in
/-- **Two extensions in opposite directions: the inequalities.** For semistable `A`, `B` with
`φ(B) < φ(A)`, an extension `A → E → B` and an extension `B → F → A`,
`|Z(A) + Z(B)| ≤ m_σ(F) ≤ m_σ(E) = |Z(A)| + |Z(B)|`. -/
theorem norm_charge_add_le_mass_le_mass :
    ‖σ.charge A + σ.charge B‖ ≤ σ.mass F ∧ σ.mass F ≤ σ.mass E ∧
      σ.mass E = ‖σ.charge A‖ + ‖σ.charge B‖ := by
  have hm := σ.mass_eq_of_extension_of_phase_lt hA hB h₁ hE
  refine ⟨?_, ?_, hm⟩
  · rw [← σ.charge_eq_add_of_extension hF]
    exact σ.norm_charge_le_mass F
  · have := σ.mass_le_add_of_distTriang _ hF
    simp only [Triangle.mk_obj₁, Triangle.mk_obj₂, Triangle.mk_obj₃] at this
    rw [hm, ← σ.mass_eq_norm_charge_of_semistable hA, ← σ.mass_eq_norm_charge_of_semistable hB]
    linarith

include hA hB h₁ hF in
/-- **Equality on the left.** If moreover `φ(A) < φ(B) + 1`, then `|Z(A) + Z(B)| = m_σ(F)`
exactly when `F` is semistable. -/
theorem norm_charge_add_eq_mass_iff (h₂ : φA < φB + 1) :
    ‖σ.charge A + σ.charge B‖ = σ.mass F ↔ ∃ ψ, σ.slicing.P ψ F := by
  rw [← σ.charge_eq_add_of_extension hF]
  constructor
  · intro h
    have hge : σ.slicing.geProp C φB F :=
      σ.slicing.geProp_ext₂ hF (σ.slicing.geProp_of_semistable C hB)
        (σ.slicing.geProp_of_hn C (HNFiltration.single C A φA hA) φB
          (fun _ ↦ by simpa [HNFiltration.single] using h₁.le) (by change 0 < 1; omega))
    have hle : σ.slicing.leProp C φA F :=
      σ.slicing.leProp_ext₂ hF (σ.slicing.leProp_of_semistable C hB h₁.le)
        (σ.slicing.leProp_of_semistable C hA le_rfl)
    exact σ.exists_semistable_of_norm_charge_eq_mass h₂ hge hle h
  · rintro ⟨ψ, hψ⟩
    exact (σ.mass_eq_norm_charge_of_semistable hψ).symm

include hA hB h₁ hE hF in
/-- **Equality on the right.** `m_σ(F) = m_σ(E)` exactly when the extension `B → F → A` splits,
that is, when its connecting morphism `A → B⟦1⟧` vanishes. -/
theorem mass_eq_mass_iff_connecting_eq_zero : σ.mass F = σ.mass E ↔ δ = 0 := by
  have hm := σ.mass_eq_of_extension_of_phase_lt hA hB h₁ hE
  rw [hm, ← σ.mass_eq_norm_charge_of_semistable hA, ← σ.mass_eq_norm_charge_of_semistable hB,
    add_comm]
  constructor
  · intro h
    obtain ⟨U₁, U₂, ιU, πU, εU, Q₁, ιQ, hTU, hU₁, hU₂, hιQ, h0⟩ :=
      σ.forall_cutVanishes_of_mass_eq_add hF h φA
    have hι0 : ιU = 0 := σ.slicing.hom_eq_zero_of_geProp_ltProp hU₁
      (σ.slicing.ltProp_of_semistable hB h₁) _
    have : Mono πU := Triangle.mono₂ _ hTU hι0
    have hs := hιQ.lift_comp (σ.slicing.geProp_of_semistable C hA) (𝟙 A)
    rw [← cancel_mono (πU⟦(1 : ℤ)⟧'), zero_comp, ← Category.id_comp δ, ← hs,
      Category.assoc, Category.assoc, h0, comp_zero]
  · rintro rfl
    exact σ.mass_eq_add_of_mor₃_eq_zero hF rfl

end OppositeExtension

end PreStabilityCondition.WithClassMap

end CategoryTheory.Triangulated
