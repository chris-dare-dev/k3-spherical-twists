/-
Copyright (c) 2026 Chris Dare. All rights reserved.
Released under the MIT license.
-/
import Mathlib.Analysis.Complex.Circle
import Mathlib.Topology.Algebra.ProperAction.Basic
import Mathlib.Topology.MetricSpace.IsometricSMul
import Mathlib.Topology.Semicontinuity.Hemicontinuity
import K3Twists.CategoryTheory.Triangulated.StabilityCondition.StableNormGraph

/-!
# Normalized periods of escaping translates

Suppose a convergent sequence in the quotient of a stability component is translated by
autoequivalences preserving the charge, and the translates leave every compact set.
If sheets in a fixed charge fibre with bounded generator mass are finite up to even shifts,
the generator masses of the translated lifts tend to infinity. The normalized periods
therefore tend to zero in the quotient of charges by rotations.
-/

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated Filter Set Topology

universe u v u'

namespace CategoryTheory.Triangulated.StableNormGraphHypotheses

variable {C : Type u} [Category.{v} C] [HasZeroObject C] [HasShift C ℤ]
  [Preadditive C] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]
  {Λ : Type u'} [AddCommGroup Λ] {v : K₀ C →+ Λ}
  {Stab : Type*} [PseudoMetricSpace Stab] {Γ : Type*} [Group Γ] [MulAction Γ Stab]
  [IsIsometricSMul Γ Stab] {I : StabilitySpaceHypotheses C v Stab Γ}
  {G : C} {Mark : Type*} {marked : Mark → C} {M Y : Type*}
  [TopologicalSpace M] [MulAction Γ M] [TopologicalSpace Y] [T2Space Y]
  (F : StableNormGraphHypotheses I G marked M Y)

/-- Along escaping translates of a convergent sequence of lifts the generator mass tends
to infinity. Only the charge at the limit lift has to be fixed. -/
theorem tendsto_generatorMass_atTop_of_escaping_translates
    (hfin : I.FibreFiniteUpToEvenShift G) {s : ℕ → Stab} {τ : Stab} {g : ℕ → Γ}
    (hs : Tendsto s atTop (𝓝 τ)) (hcharge : ∀ n, (I.cond (g n • τ)).Z = (I.cond τ).Z)
    (hescape : Tendsto (fun n ↦ F.quot (g n • s n)) atTop (cocompact M)) :
    Tendsto (fun n ↦ (I.cond (g n • s n)).mass G) atTop atTop := by
  refine tendsto_atTop.2 fun B ↦ ?_
  by_contra! h
  have hdist : ∀ᶠ n in atTop, dist (s n) τ < 1 :=
    (tendsto_iff_dist_tendsto_zero.1 hs).eventually (eventually_lt_nhds zero_lt_one)
  obtain ⟨K, hK⟩ := hfin τ (Real.exp 1 * B)
  have hrep : ∃ᶠ n in atTop, ∃ η ∈ K, ∃ e : Γ, I.IsEvenShift e ∧ e • η = g n • τ := by
    refine (h.and_eventually hdist).mono fun n ⟨hm, hd⟩ ↦ hK _ (hcharge n) ?_
    calc
      (I.cond (g n • τ)).mass G ≤
          Real.exp (dist (g n • τ) (g n • s n)) * (I.cond (g n • s n)).mass G :=
        I.mass_le_exp_dist _ _ _
      _ ≤ Real.exp 1 * B := by
        rw [dist_smul, dist_comm]
        exact mul_le_mul (Real.exp_le_exp.2 hd.le) hm.le
          ((I.cond _).mass_nonneg _) (Real.exp_pos _).le
  obtain ⟨η, -, hη⟩ := K.frequently_exists.1 hrep
  obtain ⟨φ, hφ, he⟩ := extraction_of_frequently_atTop hη
  choose e heq heη using he
  let z := fun n ↦ (e n)⁻¹ • (g (φ n) • s (φ n))
  have hz : Tendsto z atTop (𝓝 η) := by
    rw [tendsto_iff_dist_tendsto_zero]
    have hd := tendsto_iff_dist_tendsto_zero.1 (hs.comp hφ.tendsto_atTop)
    convert hd using 1
    ext n
    calc
      dist (z n) η = dist (e n • z n) (e n • η) := (dist_smul _ _ _).symm
      _ = dist (s (φ n)) τ := by simp only [z, smul_inv_smul, heη, dist_smul]
  have hquot (n) : F.quot (z n) = F.quot (g (φ n) • s (φ n)) := by
    simpa only [z, smul_inv_smul] using (F.quot_evenShift (e n) (z n) (heq n)).symm
  have hconv := (F.continuous_quot.tendsto η).comp hz
  have hout : ∀ᶠ n in atTop, F.quot (g (φ n) • s (φ n)) ∉
      insert (F.quot η) (range (F.quot ∘ z)) :=
    (hescape.comp hφ.tendsto_atTop) hconv.isCompact_insert_range.compl_mem_cocompact
  obtain ⟨n, hn⟩ := hout.exists
  exact hn (Or.inr ⟨n, hquot n⟩)

/-- The normalized period, up to rotation, tends to the zero period along escaping
numerically trivial translates of a convergent sequence on the quotient. The continuous map
`project` takes a charge to its class modulo rotations. -/
theorem tendsto_period_zero_of_escaping_translates {P : Type*} [TopologicalSpace P]
    (project : (Λ → ℂ) → P) (hproject : ContinuousAt project 0) (W : M → P)
    (hnorm : ∀ σ, W (F.quot σ) = project (((I.cond σ).mass G)⁻¹ • ⇑(I.cond σ).Z))
    (hopen : IsOpenMap F.quot) (hfin : I.FibreFiniteUpToEvenShift G)
    {y : ℕ → M} {q : M} {g : ℕ → Γ} (hy : Tendsto y atTop (𝓝 q))
    (hv : Function.Surjective v)
    (hclass : ∀ n (E : C), classOf C v ((I.tri (g n)).e.functor.obj E) = classOf C v E)
    (hescape : Tendsto (fun n ↦ g n • y n) atTop (cocompact M)) :
    Tendsto (fun n ↦ W (g n • y n)) atTop (𝓝 (project 0)) := by
  have hcharge (n) (σ) : (I.cond (g n • σ)).Z = (I.cond σ).Z := by
    have heq : (I.cond (g n • σ)).Z.comp v = (I.cond σ).Z.comp v := by
      apply K₀.hom_ext
      intro E
      change (I.cond (g n • σ)).Z (classOf C v E) = (I.cond σ).Z (classOf C v E)
      calc
        _ = (I.cond (g n • σ)).Z (classOf C v ((I.tri (g n)).e.functor.obj E)) :=
          congrArg _ (hclass n E).symm
        _ = _ := I.charge_smul (g n) σ E
    ext c
    obtain ⟨a, rfl⟩ := hv c
    exact DFunLike.congr_fun heq a
  obtain ⟨τ, hτ⟩ := F.quot_surjective q
  have hlower := isOpenMap_iff_lowerHemicontinuous.1 hopen
  obtain ⟨s, hsq, hs⟩ :=
    LowerHemicontinuousAt.exists_seq_tendsto (hlower q) hy (y₀ := τ) (by simpa using hτ)
  have hquot : ∀ᶠ n in atTop, F.quot (g n • s n) = g n • y n := by
    filter_upwards [hsq] with n hn
    rw [F.quot_smul, show F.quot (s n) = y n from hn]
  have hm := F.tendsto_generatorMass_atTop_of_escaping_translates hfin hs (fun n ↦ hcharge n τ)
    (hescape.congr' (hquot.mono fun _ h ↦ h.symm))
  have hZ : Continuous (fun σ : Stab ↦ ⇑(I.cond σ).Z) :=
    continuous_subtype_val.comp I.isCoveringMap_charge.continuous
  have hnum := (hZ.tendsto τ).comp hs
  have hzero := (tendsto_inv_atTop_zero.comp hm).smul hnum
  have hlim : Tendsto (fun n ↦ ((I.cond (g n • s n)).mass G)⁻¹ • ⇑(I.cond (s n)).Z)
      atTop (𝓝 (0 : Λ → ℂ)) := by simpa only [Function.comp_def, zero_smul] using hzero
  refine (hproject.tendsto.comp hlim).congr' ?_
  filter_upwards [hquot] with n hn
  rw [← hn, hnorm, hcharge]
  rfl

/-- In the orbit space of charges under a single common rotation, every limiting period
of such translates is the orbit of the zero charge. -/
theorem period_eq_zero_of_escaping_translates
    {W : M → _root_.Quotient (MulAction.orbitRel Circle (Λ → ℂ))}
    (hnorm : ∀ σ, W (F.quot σ) =
      _root_.Quotient.mk (MulAction.orbitRel Circle (Λ → ℂ))
        (((I.cond σ).mass G)⁻¹ • ⇑(I.cond σ).Z))
    (hopen : IsOpenMap F.quot) (hfin : I.FibreFiniteUpToEvenShift G)
    {y : ℕ → M} {q : M} {g : ℕ → Γ} (hy : Tendsto y atTop (𝓝 q))
    (hv : Function.Surjective v)
    (hclass : ∀ n (E : C), classOf C v ((I.tri (g n)).e.functor.obj E) = classOf C v E)
    (hescape : Tendsto (fun n ↦ g n • y n) atTop (cocompact M))
    {w : _root_.Quotient (MulAction.orbitRel Circle (Λ → ℂ))}
    (hw : Tendsto (fun n ↦ W (g n • y n)) atTop (𝓝 w)) :
    w = _root_.Quotient.mk (MulAction.orbitRel Circle (Λ → ℂ)) (0 : Λ → ℂ) := by
  -- The circle is compact, so its action is proper and the orbit space is Hausdorff.
  let : ProperSMul Circle (Λ → ℂ) :=
    properSMul_iff_continuousSMul_ultrafilter_tendsto_t2.2
      ⟨inferInstance, fun U _ _ _ ↦ ⟨_, (U.map _root_.Prod.fst).le_nhds_lim⟩⟩
  exact tendsto_nhds_unique hw (F.tendsto_period_zero_of_escaping_translates
    (_root_.Quotient.mk (MulAction.orbitRel Circle (Λ → ℂ)))
    continuous_quotient_mk'.continuousAt W hnorm hopen hfin hy hv hclass hescape)

end CategoryTheory.Triangulated.StableNormGraphHypotheses
