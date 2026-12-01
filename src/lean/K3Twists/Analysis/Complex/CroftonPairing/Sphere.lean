/-
Copyright (c) 2026 Chris Dare. All rights reserved.
Released under the MIT license.
-/
import K3Twists.Analysis.Complex.CroftonPairing
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.MeasureTheory.Measure.FiniteMeasureProd
import Mathlib.MeasureTheory.Measure.Haar.Unique

/-!
# The Crofton pairing on the unit vectors of nonnegative square

Let `B` be a symmetric bilinear form on a finite-dimensional real normed space `V`, for an abelian
surface the Mukai pairing on `N(A)_ℝ`. This file completes the cone of measures with one pairing
for masses and Hom counts (`Mukai.crofton`, `Mukai.ellipseMeasure`): it fixes the normalization of
the measures, shows that the pairing is continuous for the weak topology, and identifies exactly
when two central charges give the same measure.

## Rotation and reflection

* `ellipseMeasure_rotate`: `μ_{e^{iψ}Ω} = μ_Ω`, where `e^{iψ}(a + ib)` has real part
  `cos ψ a - sin ψ b` and imaginary part `sin ψ a + cos ψ b`; the ellipse of `e^{iψ}Ω` is the
  ellipse of `Ω` traversed from `-ψ`, and the push-forward of the Lebesgue measure of one period
  under a continuous periodic map does not depend on the period (`map_restrict_Ioc_comp_add`,
  through the measure-preserving projection `ℝ → AddCircle (2π)`);
* `ellipseMeasure_conj`: `μ_{Ω̄} = μ_Ω`, the ellipse traversed backwards
  (`map_restrict_Ioc_comp_neg`);
* `ellipseMeasure_eq_iff`: for a nondegenerate form, **`μ_Ω = μ_Ω'` iff
  `Ω' ∈ U(1) Ω ∪ U(1) Ω̄`**, in terms of the charges `Z = B(a, ·) + i B(b, ·)`: `Z' = u Z` or
  `Z' = u Z̄` with `‖u‖ = 1`. One direction is `exists_circle_of_ellipseMeasure_eq`.

## Measures on `Σ` and the homogeneous extension

`Σ = {w : ‖w‖ = 1, B(w, w) ≥ 0}` (`unitCone`) is compact (`isCompact_unitCone`). A measure on `V`
is identified with a measure on `Σ` by the homogeneous extension `δ_w = ‖w‖ δ_{w/‖w‖}`; read
backwards this is `toUnitMeasure μ`, the measure `‖w‖ μ` pushed to the sphere by `w ↦ w/‖w‖`
(`toUnitMeasure_dirac`). The kernel `|B(w, w')|` is homogeneous of degree one in each variable, so
the pairing does not see the normalization (`crofton_toUnitMeasure_left`,
`crofton_toUnitMeasure_right`), and a measure carried by the vectors of nonnegative square, such as
`μ_Ω` for `Ω` with positive semidefinite span, normalizes to a measure carried by `Σ`
(`toUnitMeasure_compl_unitCone`).

## Continuity

* `continuous_croftonOn`: on a compact set `K` of vectors, the pairing
  `(μ, ν) ↦ ∫∫ |B(w, w')| dν dμ` of finite measures on `K` (`croftonOn`) is **jointly continuous
  for the weak topology**. A finite measure is its mass times a probability measure, normalization
  is continuous at a nonzero measure, and the product of probability measures is continuous
  (`MeasureTheory.ProbabilityMeasure.continuous_prod`); at a pair with a zero factor the pairing is
  bounded by the product of the masses.
* `continuous_croftonOn_unitCone`: the case `K = Σ`.
* `croftonOn_eq_crofton`: `croftonOn` is `crofton` of the push-forwards to `V`.
-/

open MeasureTheory Complex Real Set Filter Topology
open scoped ENNReal NNReal BoundedContinuousFunction

namespace Mukai

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

/-! ### Rotation and reflection invariance of `μ_Ω` -/

section Invariance

omit [NormedSpace ℝ V] [FiniteDimensional ℝ V] in
/-- The push-forward of the Lebesgue measure on one period under a continuous periodic map does
not depend on the period chosen. -/
theorem map_restrict_Ioc_eq_of_periodic {h : ℝ → V} (hc : Continuous h)
    (hp : Function.Periodic h (2 * π)) (t : ℝ) :
    (volume.restrict (Ioc t (t + 2 * π))).map h = (volume.restrict (Ioc 0 (2 * π))).map h := by
  have : Fact (0 < 2 * π) := ⟨by positivity⟩
  have hg : Continuous hp.lift := continuous_quot_lift _ hc
  have e : h = hp.lift ∘ ((↑) : ℝ → AddCircle (2 * π)) := funext fun θ => (hp.lift_coe θ).symm
  have h0 := (AddCircle.measurePreserving_mk (2 * π) 0).map_eq
  have ht := (AddCircle.measurePreserving_mk (2 * π) t).map_eq
  rw [zero_add] at h0
  rw [e, ← Measure.map_map hg.measurable AddCircle.measurable_mk', ht,
    ← Measure.map_map hg.measurable AddCircle.measurable_mk', h0]

omit [NormedSpace ℝ V] [FiniteDimensional ℝ V] in
theorem map_restrict_Ioc_comp_add {h : ℝ → V} (hc : Continuous h)
    (hp : Function.Periodic h (2 * π)) (c : ℝ) :
    (volume.restrict (Ioc 0 (2 * π))).map (fun θ => h (θ + c)) =
      (volume.restrict (Ioc 0 (2 * π))).map h := by
  have htr : (volume.restrict (Ioc 0 (2 * π))).map (fun θ : ℝ => θ + c) =
      volume.restrict (Ioc c (c + 2 * π)) := by
    have := (MeasurableEquiv.addRight c).restrict_map (volume : Measure ℝ) (Ioc c (c + 2 * π))
    rw [MeasurableEquiv.coe_addRight, map_add_right_eq_self] at this
    rw [this, preimage_add_const_Ioc, sub_self, add_sub_cancel_left]
  rw [show (fun θ => h (θ + c)) = h ∘ fun θ => θ + c from rfl,
    ← Measure.map_map hc.measurable (measurable_add_const c), htr,
    map_restrict_Ioc_eq_of_periodic hc hp]

omit [NormedSpace ℝ V] [FiniteDimensional ℝ V] in
theorem map_restrict_Ioc_comp_neg {h : ℝ → V} (hc : Continuous h)
    (hp : Function.Periodic h (2 * π)) :
    (volume.restrict (Ioc 0 (2 * π))).map (fun θ => h (-θ)) =
      (volume.restrict (Ioc 0 (2 * π))).map h := by
  have hneg : (volume.restrict (Ioc 0 (2 * π))).map (fun θ : ℝ => -θ) =
      volume.restrict (Ioc (-(2 * π)) (-(2 * π) + 2 * π)) := by
    have := (MeasurableEquiv.neg ℝ).restrict_map (volume : Measure ℝ) (Ico (-(2 * π)) 0)
    rw [MeasurableEquiv.neg_apply, Measure.map_neg_eq_self] at this
    have hpre : Neg.neg ⁻¹' Ico (-(2 * π)) (0 : ℝ) = Ioc 0 (2 * π) := by
      ext x
      simp only [mem_preimage, mem_Ico, mem_Ioc]
      constructor <;> intro h <;> constructor <;> linarith [h.1, h.2]
    rw [hpre] at this
    rw [neg_add_cancel]
    exact this.symm.trans (Measure.restrict_congr_set Ico_ae_eq_Ioc)
  rw [show (fun θ => h (-θ)) = h ∘ fun θ => -θ from rfl,
    ← Measure.map_map hc.measurable measurable_neg, hneg,
    map_restrict_Ioc_eq_of_periodic hc hp]

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
theorem periodic_ellipsePoint (a b : V) : Function.Periodic (ellipsePoint a b) (2 * π) := by
  intro θ
  simp [ellipsePoint]

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
/-- The ellipse of `e^{iψ} Ω` is the ellipse of `Ω` traversed from the angle `-ψ`. -/
theorem ellipsePoint_rotate (a b : V) (ψ θ : ℝ) :
    ellipsePoint (Real.cos ψ • a - Real.sin ψ • b) (Real.sin ψ • a + Real.cos ψ • b) θ =
      ellipsePoint a b (θ + -ψ) := by
  simp only [ellipsePoint, ← sub_eq_add_neg, Real.cos_sub, Real.sin_sub, smul_sub, smul_add,
    smul_smul, sub_smul, add_smul]
  module

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
/-- The ellipse of `Ω̄` is the ellipse of `Ω` traversed backwards. -/
theorem ellipsePoint_conj (a b : V) (θ : ℝ) :
    ellipsePoint a (-b) θ = ellipsePoint a b (-θ) := by
  simp [ellipsePoint]

omit [FiniteDimensional ℝ V] in
/-- **`μ_{e^{iψ}Ω} = μ_Ω`**: the measure of a central charge is invariant under the rotation
`Ω = a + ib ↦ e^{iψ} Ω = (cos ψ a - sin ψ b) + i (sin ψ a + cos ψ b)`. -/
theorem ellipseMeasure_rotate (a b : V) (ψ : ℝ) :
    ellipseMeasure (Real.cos ψ • a - Real.sin ψ • b) (Real.sin ψ • a + Real.cos ψ • b) =
      ellipseMeasure a b := by
  unfold ellipseMeasure
  congr 1
  rw [show ellipsePoint (Real.cos ψ • a - Real.sin ψ • b) (Real.sin ψ • a + Real.cos ψ • b) =
      fun θ => ellipsePoint a b (θ + -ψ) from funext (ellipsePoint_rotate a b ψ)]
  exact map_restrict_Ioc_comp_add (continuous_ellipsePoint a b) (periodic_ellipsePoint a b) _

omit [FiniteDimensional ℝ V] in
/-- **`μ_{Ω̄} = μ_Ω`**: the measure of a central charge is invariant under conjugation. -/
theorem ellipseMeasure_conj (a b : V) : ellipseMeasure a (-b) = ellipseMeasure a b := by
  unfold ellipseMeasure
  congr 1
  rw [show ellipsePoint a (-b) = fun θ => ellipsePoint a b (-θ) from
    funext (ellipsePoint_conj a b)]
  exact map_restrict_Ioc_comp_neg (continuous_ellipsePoint a b) (periodic_ellipsePoint a b)

variable (B : LinearMap.BilinForm ℝ V)

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
private theorem eq_of_forall_bilin_eq (hB : ∀ x, (∀ v, B x v = 0) → x = 0) {x y : V}
    (h : ∀ v, B x v = B y v) : x = y :=
  sub_eq_zero.1 (hB _ fun v => by rw [map_sub, LinearMap.sub_apply, h, sub_self])

/-- **`μ_Ω` determines `Ω` exactly up to `U(1)` and conjugation.** For a nondegenerate form,
two central charges `Ω = a + ib` and `Ω' = a' + ib'` have the same measure iff their charges
satisfy `Z' = u Z` or `Z' = u Z̄` with `‖u‖ = 1`, that is `Ω' ∈ U(1) Ω ∪ U(1) Ω̄`. -/
theorem ellipseMeasure_eq_iff (hB : ∀ x, (∀ v, B x v = 0) → x = 0) {a b a' b' : V} :
    ellipseMeasure a b = ellipseMeasure a' b' ↔
      ∃ u : Circle, (∀ v, (B a' v : ℂ) + B b' v * I = u * ((B a v : ℂ) + B b v * I)) ∨
        ∀ v, (B a' v : ℂ) + B b' v * I = u * (starRingEnd ℂ) ((B a v : ℂ) + B b v * I) := by
  refine ⟨exists_circle_of_ellipseMeasure_eq B, ?_⟩
  rintro ⟨u, hu⟩
  set ψ := arg (u : ℂ)
  have hu0 : (u : ℂ) ≠ 0 := Circle.coe_ne_zero u
  have hc : Real.cos ψ = (u : ℂ).re := by rw [Complex.cos_arg hu0, Circle.norm_coe, div_one]
  have hs : Real.sin ψ = (u : ℂ).im := by rw [Complex.sin_arg, Circle.norm_coe, div_one]
  rcases hu with hu | hu
  · have ha : a' = Real.cos ψ • a - Real.sin ψ • b := eq_of_forall_bilin_eq B hB fun v => by
      have := congrArg Complex.re (hu v)
      simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im, mul_zero, sub_zero, Complex.add_im, Complex.mul_im,
        mul_one, zero_add, add_zero] at this
      simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul,
        hc, hs, this]
    have hb : b' = Real.sin ψ • a + Real.cos ψ • b := eq_of_forall_bilin_eq B hB fun v => by
      have := congrArg Complex.im (hu v)
      simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im, mul_zero, sub_zero, Complex.add_im, Complex.mul_im,
        mul_one, zero_add, add_zero] at this
      simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
        hc, hs, this]
      ring
    rw [ha, hb, ellipseMeasure_rotate]
  · have ha : a' = Real.cos ψ • a - Real.sin ψ • -b := eq_of_forall_bilin_eq B hB fun v => by
      have := congrArg Complex.re (hu v)
      simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im, mul_zero, sub_zero, Complex.add_im, Complex.mul_im,
        mul_one, zero_add, add_zero, Complex.conj_re, Complex.conj_im] at this
      simp only [map_sub, map_smul, map_neg, LinearMap.sub_apply, LinearMap.smul_apply,
        LinearMap.neg_apply, smul_eq_mul, hc, hs, this]
    have hb : b' = Real.sin ψ • a + Real.cos ψ • -b := eq_of_forall_bilin_eq B hB fun v => by
      have := congrArg Complex.im (hu v)
      simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im, mul_zero, sub_zero, Complex.add_im, Complex.mul_im,
        mul_one, zero_add, add_zero, Complex.conj_re, Complex.conj_im] at this
      simp only [map_add, map_smul, map_neg, LinearMap.add_apply, LinearMap.smul_apply,
        LinearMap.neg_apply, smul_eq_mul, hc, hs, this]
      ring
    rw [ha, hb, ellipseMeasure_rotate, ellipseMeasure_conj]

end Invariance

/-! ### The unit vectors of nonnegative square and the homogeneous extension -/

section Homogeneous

variable (B : LinearMap.BilinForm ℝ V)

omit [MeasurableSpace V] [BorelSpace V] in
theorem continuous_bilin_uncurry : Continuous fun p : V × V => B p.1 p.2 := by
  let B' : V →ₗ[ℝ] V →L[ℝ] ℝ := LinearMap.toContinuousLinearMap.toLinearMap ∘ₗ B
  exact (B'.continuous_of_finiteDimensional.comp continuous_fst).clm_apply continuous_snd

/-- `Σ = {w : ‖w‖ = 1, B(w, w) ≥ 0}`, the unit vectors of nonnegative square. -/
def unitCone : Set V := {w | ‖w‖ = 1 ∧ 0 ≤ B w w}

omit [MeasurableSpace V] [BorelSpace V] in
theorem isClosed_unitCone : IsClosed (unitCone B) :=
  (isClosed_eq continuous_norm continuous_const).inter (isClosed_le continuous_const
    ((continuous_bilin_uncurry B).comp (continuous_id.prodMk continuous_id)))

omit [MeasurableSpace V] [BorelSpace V] in
/-- `Σ` is compact. -/
theorem isCompact_unitCone : IsCompact (unitCone B) :=
  (isCompact_sphere (0 : V) 1).of_isClosed_subset (isClosed_unitCone B) fun _ hw => by
    simpa using hw.1

theorem measurable_normalize : Measurable fun w : V => ‖w‖⁻¹ • w :=
  measurable_norm.inv.smul measurable_id

/-- The **homogeneous extension**, read backwards: a measure `μ` on `V` gives the measure
`w ↦ ‖w‖ μ` pushed to the unit sphere by `w ↦ w / ‖w‖`. A point mass `δ_w` gives
`‖w‖ δ_{w/‖w‖}` (`toUnitMeasure_dirac`), the Crofton pairing does not see the difference
(`crofton_toUnitMeasure_left`, `crofton_toUnitMeasure_right`), and a measure carried by the
vectors of nonnegative square gives a measure carried by `Σ` (`toUnitMeasure_compl_unitCone`). -/
noncomputable def toUnitMeasure (μ : Measure V) : Measure V :=
  (μ.withDensity fun w => (‖w‖₊ : ℝ≥0∞)).map fun w => ‖w‖⁻¹ • w

/-- `δ_w = ‖w‖ δ_{w/‖w‖}`. -/
theorem toUnitMeasure_dirac (w : V) :
    toUnitMeasure (Measure.dirac w) = (‖w‖₊ : ℝ≥0∞) • Measure.dirac (‖w‖⁻¹ • w) := by
  rw [toUnitMeasure, dirac_withDensity' measurable_nnNorm.coe_nnreal_ennreal w, Measure.map_smul,
    Measure.map_dirac' measurable_normalize]
  exact measurable_normalize.aemeasurable

theorem integral_toUnitMeasure {g : V → ℝ} (hg : StronglyMeasurable g) (μ : Measure V) :
    ∫ w, g w ∂toUnitMeasure μ = ∫ w, ‖w‖ * g (‖w‖⁻¹ • w) ∂μ := by
  rw [toUnitMeasure, integral_map measurable_normalize.aemeasurable hg.aestronglyMeasurable,
    integral_withDensity_eq_integral_smul measurable_nnNorm]
  rfl

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
theorem norm_mul_abs_bilin_normalize_left (w w' : V) :
    ‖w‖ * |B (‖w‖⁻¹ • w) w'| = |B w w'| := by
  rcases eq_or_ne w 0 with rfl | hw
  · simp
  · rw [map_smul, LinearMap.smul_apply, smul_eq_mul, abs_mul, abs_inv, abs_norm, ← mul_assoc,
      mul_inv_cancel₀ (norm_ne_zero_iff.2 hw), one_mul]

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
theorem norm_mul_abs_bilin_normalize_right (w w' : V) :
    ‖w'‖ * |B w (‖w'‖⁻¹ • w')| = |B w w'| := by
  rcases eq_or_ne w' 0 with rfl | hw
  · simp
  · rw [map_smul, smul_eq_mul, abs_mul, abs_inv, abs_norm, ← mul_assoc,
      mul_inv_cancel₀ (norm_ne_zero_iff.2 hw), one_mul]

/-- The Crofton pairing does not change when the first measure is replaced by its normalization
on the unit sphere. -/
theorem crofton_toUnitMeasure_left (μ μ' : Measure V) [SFinite μ'] :
    crofton B (toUnitMeasure μ) μ' = crofton B μ μ' := by
  unfold crofton
  rw [integral_toUnitMeasure
    (((continuous_bilin_uncurry B).abs).stronglyMeasurable.integral_prod_right')]
  congr 1
  funext w
  rw [← integral_const_mul]
  simp only [norm_mul_abs_bilin_normalize_left]

/-- The Crofton pairing does not change when the second measure is replaced by its
normalization on the unit sphere. -/
theorem crofton_toUnitMeasure_right (μ μ' : Measure V) :
    crofton B μ (toUnitMeasure μ') = crofton B μ μ' := by
  unfold crofton
  congr 1
  funext w
  rw [integral_toUnitMeasure (g := fun w' => |B w w'|) ((continuous_bilin_uncurry B).comp
    (continuous_const.prodMk continuous_id)).abs.stronglyMeasurable]
  simp only [norm_mul_abs_bilin_normalize_right]

/-- A measure carried by the vectors of nonnegative square has its normalization carried by
`Σ`. -/
theorem toUnitMeasure_compl_unitCone {μ : Measure V} (hμ : μ {w | B w w < 0} = 0) :
    toUnitMeasure μ (unitCone B)ᶜ = 0 := by
  have hS : MeasurableSet ((fun w : V => ‖w‖⁻¹ • w) ⁻¹' (unitCone B)ᶜ) :=
    measurable_normalize (isClosed_unitCone B).measurableSet.compl
  rw [toUnitMeasure, Measure.map_apply measurable_normalize
    (isClosed_unitCone B).measurableSet.compl, withDensity_apply _ hS,
    ← lintegral_indicator hS]
  refine (lintegral_congr_ae ?_).trans lintegral_zero
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 hμ] with w hw
  rcases eq_or_ne w 0 with rfl | h0
  · simp
  refine indicator_of_notMem ?_ _
  simp only [mem_preimage, mem_compl_iff, not_not]
  refine ⟨?_, ?_⟩
  · rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 h0)]
  · simp only [not_lt] at hw
    simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]
    have := inv_nonneg.2 (norm_nonneg w)
    positivity

end Homogeneous

/-! ### Continuity for the weak topology -/

section Weak

variable (B : LinearMap.BilinForm ℝ V) (K : Set V)

/-- The **Crofton pairing of two finite measures on a set `K`** of vectors,
`i(μ, ν) = ∫∫ |B(w, w')| dν(w') dμ(w)`. For `K = Σ` (`unitCone`) this is the pairing on the cone of
finite measures on the unit vectors of nonnegative square. -/
noncomputable def croftonOn (μ ν : FiniteMeasure K) : ℝ :=
  ∫ w, ∫ w', |B w w'| ∂(ν : Measure K) ∂(μ : Measure K)

omit [FiniteDimensional ℝ V] [BorelSpace V] in
/-- `croftonOn` is the Crofton pairing of the measures pushed forward to `V`. -/
theorem croftonOn_eq_crofton (hK : MeasurableSet K) (μ ν : FiniteMeasure K) :
    croftonOn B K μ ν =
      crofton B ((μ : Measure K).map (↑)) ((ν : Measure K).map (↑)) := by
  unfold croftonOn crofton
  rw [(MeasurableEmbedding.subtype_coe hK).integral_map]
  congr 1
  funext w
  rw [(MeasurableEmbedding.subtype_coe hK).integral_map]

/-- **The Crofton pairing is continuous for the weak topology.** On a compact set `K` of vectors
(for instance `Σ`, `isCompact_unitCone`), `(μ, ν) ↦ i(μ, ν)` is jointly continuous on pairs of
finite measures with the topology of weak convergence. -/
theorem continuous_croftonOn (hK : IsCompact K) :
    Continuous fun p : FiniteMeasure K × FiniteMeasure K => croftonOn B K p.1 p.2 := by
  have : CompactSpace K := isCompact_iff_compactSpace.mp hK
  rcases isEmpty_or_nonempty K with hKe | hKne
  · exact continuous_of_const fun p q => by simp only [croftonOn, integral_of_isEmpty]
  let k : C(K × K, ℝ) := ⟨fun p => |B p.1 p.2|, ((continuous_bilin_uncurry B).comp
    ((continuous_subtype_val.comp continuous_fst).prodMk
      (continuous_subtype_val.comp continuous_snd))).abs⟩
  let kb : K × K →ᵇ ℝ := BoundedContinuousFunction.mkOfCompact k
  let Q : ProbabilityMeasure K × ProbabilityMeasure K → ℝ := fun q =>
    ∫ p, kb p ∂(q.1.prod q.2 : Measure (K × K))
  have hQ : Continuous Q :=
    (ProbabilityMeasure.continuous_integral_boundedContinuousFunction kb).comp
      ProbabilityMeasure.continuous_prod
  have hQb : ∀ q, ‖Q q‖ ≤ ‖kb‖ := fun q => by
    have := norm_integral_le_of_norm_le_const (μ := (q.1.prod q.2 : Measure (K × K)))
      (Eventually.of_forall fun p => kb.norm_coe_le_norm p)
    simpa [Q] using this
  have hiter : ∀ (μ ν : Measure K) [IsFiniteMeasure μ] [IsFiniteMeasure ν],
      ∫ p, kb p ∂(μ.prod ν) = ∫ w, ∫ w', |B w w'| ∂ν ∂μ := fun μ ν _ _ =>
    integral_prod _ (kb.integrable _)
  have hmeas : ∀ μ : FiniteMeasure K,
      (μ : Measure K) = μ.mass • (μ.normalize : Measure K) := fun μ => by
    conv_lhs => rw [μ.self_eq_mass_smul_normalize]
    rfl
  have key : ∀ μ ν : FiniteMeasure K, croftonOn B K μ ν =
      (μ.mass : ℝ) * ν.mass * Q (μ.normalize, ν.normalize) := fun μ ν => by
    simp only [Q, ProbabilityMeasure.toMeasure_prod, hiter]
    unfold croftonOn
    rw [hmeas μ, hmeas ν, integral_smul_nnreal_measure]
    simp only [integral_smul_nnreal_measure, NNReal.smul_def, smul_eq_mul, integral_const_mul]
    ring
  simp_rw [key]
  refine continuous_iff_continuousAt.2 fun p => ?_
  have hm : Continuous fun p : FiniteMeasure K × FiniteMeasure K =>
      (p.1.mass : ℝ) * p.2.mass :=
    (NNReal.continuous_coe.comp (FiniteMeasure.continuous_mass.comp continuous_fst)).mul
      (NNReal.continuous_coe.comp (FiniteMeasure.continuous_mass.comp continuous_snd))
  by_cases h : p.1 ≠ 0 ∧ p.2 ≠ 0
  · exact hm.continuousAt.mul (hQ.continuousAt.tendsto.comp
      ((FiniteMeasure.tendsto_normalize_of_tendsto (continuous_fst.tendsto p) h.1).prodMk_nhds
        (FiniteMeasure.tendsto_normalize_of_tendsto (continuous_snd.tendsto p) h.2)))
  · have h0 : (p.1.mass : ℝ) * p.2.mass = 0 := by
      rcases not_and_or.1 h with h | h <;> rw [not_not] at h <;> simp [h]
    rw [ContinuousAt, h0, zero_mul]
    have := hm.continuousAt (x := p)
    rw [ContinuousAt, h0] at this
    exact this.zero_mul_isBoundedUnder_le
      (isBoundedUnder_of ⟨‖kb‖, fun q => hQb _⟩)

/-- The Crofton pairing on finite measures on `Σ`, the unit vectors of nonnegative square, is
continuous for the weak topology. -/
theorem continuous_croftonOn_unitCone :
    Continuous fun p : FiniteMeasure (unitCone B) × FiniteMeasure (unitCone B) =>
      croftonOn B (unitCone B) p.1 p.2 :=
  continuous_croftonOn B _ (isCompact_unitCone B)

end Weak

end Mukai
