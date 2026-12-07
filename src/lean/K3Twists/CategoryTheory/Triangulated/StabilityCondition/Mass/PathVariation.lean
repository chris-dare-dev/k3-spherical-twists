/-
Copyright (c) 2026 Chris Dare. All rights reserved.
Released under the MIT license.
-/
import K3Twists.Topology.Order.LocalMonotone
import K3Twists.CategoryTheory.Triangulated.StabilityCondition.Mass
import K3Twists.CategoryTheory.Triangulated.StabilityCondition.Weak.Foundation.Slicing.ShortStep
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# The mass and the phases of an object along a path

Let `s ↦ σ_s` be a path of prestability conditions on an interval `I`, with charges `Z_s` on the
class lattice `Λ`, and let `δ ∈ Λ`. Suppose that, for a function `‖·‖` on classes,

* the charges are `c₀`-Lipschitz: `|Z_{s'}(γ) - Z_s(γ)| ≤ c₀ |s' - s| ‖γ‖` (`PathChargeBounds`);
* every class `w ≠ ±δ` of an object stable at some point of the path has `‖w‖ ≤ K₀ |Z_s(w)|`
  at every point `s`.

Then for an object `E` whose mass is continuous along the path and which satisfies the **local
factor bound** (`LocalFactorBound`: at each `s` there are objects `F_j`, stable in `σ_s`, with
`m_s(E) = Σ_j |Z_s(F_j)|` and `m_{s'}(E) ≤ Σ_j |Z_{s'}(F_j)|` for `s'` near `s`):

* (a) if `|Z_s(δ)|` is nondecreasing, so is `e^{K₀c₀ s} m_s(E)` (`monotoneOn_exp_mul_mass`);
* (b) if `|Z_s(δ)|` is constant, `|log m_s(E) - log m_{s'}(E)| ≤ K₀c₀ |s - s'|`
  (`abs_log_mass_sub_le`);
* (c) if the extremal phases are continuous and move locally by at most `K₀c₀ |s - s'|`, they
  move globally by at most that (`abs_phiPlus_sub_le_of_local`, `abs_phiMinus_sub_le_of_local`).

The local factor bound holds for every object along a path of stability conditions: the stable
factors `F_j` of `E` in `σ_s` (the Jordan–Hölder factors of its HN factors) remain stable at
nearby points (Bridgeland, arXiv:math/0307164, Proposition 9.3; it is the openness of stability),
and Ikeda's subadditivity of the mass on triangles (arXiv:1612.00995, Proposition 3.3) applied to
the filtration of `E` by the `F_j` gives `m_{s'}(E) ≤ Σ_j m_{s'}(F_j) = Σ_j |Z_{s'}(F_j)|`. The
continuity of the mass along a path is Bridgeland's (arXiv:math/0212237, §8). Here these two are
hypotheses of the theorems.

The proof is local: at each `s` the bound on the charges of the factors gives
`m_{s'}(E) ≤ e^{K₀c₀ |s' - s|} m_s(E)` on a neighbourhood (with the factors of class `±δ` handled
by the hypothesis on `|Z_s(δ)|`), and `Topology/Order/LocalMonotone.lean` turns this into the
global statements.

## Main definitions

* `PathStable σ I F`: `F` is stable at some point of the path.
* `PathChargeBounds σ I N δ K₀ c₀`: the Lipschitz and support bounds on the charges.
* `LocalFactorBound σ I E`: the local factor bound for `E`.

## Main results

* `PathChargeBounds.norm_charge_le_exp`: the charge of a factor stable at `t` changes by a factor
  of at most `e^{K₀c₀ |u - t|}`.
* `PathChargeBounds.monotoneOn_exp_mul_mass`, `PathChargeBounds.abs_log_mass_sub_le`,
  `PathChargeBounds.mass_le_exp_mul_mass`.
* `PathChargeBounds.exists_tendsto_mass_nhdsGT`: the mass has a limit at a hole.
* `abs_phiPlus_sub_le_of_local`, `abs_phiMinus_sub_le_of_local`.
-/

noncomputable section

open Set Filter Topology Real
open CategoryTheory CategoryTheory.Limits

universe u v u'

namespace CategoryTheory.Triangulated

variable {C : Type u} [Category.{v} C] [HasZeroObject C] [HasShift C ℤ]
  [Preadditive C] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]
variable {Λ : Type u'} [AddCommGroup Λ] {v : K₀ C →+ Λ}

/-- `F` is **stable at some point** of the path `σ` on `I`. -/
def PathStable (σ : ℝ → PreStabilityCondition.WithClassMap C v) (I : Set ℝ) (F : C) : Prop :=
  ∃ t ∈ I, ∃ φ, (σ t).slicing.IsStable φ F

/-- **The local factor bound** for `E` along the path `σ` on `I`: at each point `s` there are
objects `F_j`, stable in `σ_s`, with `m_s(E) = Σ_j |Z_s(F_j)|` and `m_{s'}(E) ≤ Σ_j |Z_{s'}(F_j)|`
for `s'` near `s`. For a path of stability conditions the `F_j` are the stable factors of `E` in
`σ_s`; see the module docstring for where the bound comes from. -/
def LocalFactorBound (σ : ℝ → PreStabilityCondition.WithClassMap C v) (I : Set ℝ) (E : C) :
    Prop :=
  ∀ s ∈ I, ∃ (n : ℕ) (F : Fin n → C), (∀ j, ∃ φ, (σ s).slicing.IsStable φ (F j)) ∧
    (σ s).mass E = ∑ j, ‖(σ s).charge (F j)‖ ∧
    ∀ᶠ s' in 𝓝 s, s' ∈ I → (σ s').mass E ≤ ∑ j, ‖(σ s').charge (F j)‖

/-- **Bounds on the charges along a path.** The charges are `c₀`-Lipschitz for the function `N`
on classes, and every class `w ≠ ±δ` of an object stable at some point of the path has
`N(w) ≤ K₀ |Z_s(w)|` at every point `s`. -/
structure PathChargeBounds (σ : ℝ → PreStabilityCondition.WithClassMap C v) (I : Set ℝ)
    (N : Λ → ℝ) (δ : Λ) (K₀ c₀ : ℝ) : Prop where
  K₀_nonneg : 0 ≤ K₀
  c₀_nonneg : 0 ≤ c₀
  /-- The charges are `c₀`-Lipschitz in the parameter. -/
  lipschitz : ∀ s ∈ I, ∀ s' ∈ I, ∀ γ, ‖(σ s').Z γ - (σ s).Z γ‖ ≤ c₀ * |s' - s| * N γ
  /-- The support bound away from `±δ`, for the classes of objects stable on the path. -/
  support : ∀ s ∈ I, ∀ F : C, PathStable σ I F → classOf C v F ≠ δ → classOf C v F ≠ -δ →
    N (classOf C v F) ≤ K₀ * ‖(σ s).Z (classOf C v F)‖

namespace PathChargeBounds

variable {σ : ℝ → PreStabilityCondition.WithClassMap C v} {I : Set ℝ} {N : Λ → ℝ} {δ : Λ}
  {K₀ c₀ : ℝ}

/-- **One factor.** If `F` is stable at `t` and `|Z_u(δ)| ≤ |Z_t(δ)|`, then
`|Z_u(F)| ≤ e^{K₀c₀ |u - t|} |Z_t(F)|`. For the class `±δ` this is the hypothesis; otherwise the
Lipschitz bound gives `|Z_u(w)| ≤ (1 + K₀c₀ |u - t|) |Z_t(w)|`. -/
theorem norm_charge_le_exp (B : PathChargeBounds σ I N δ K₀ c₀) {t u : ℝ} (ht : t ∈ I)
    (hu : u ∈ I) {F : C} (hF : ∃ φ, (σ t).slicing.IsStable φ F)
    (hδ : ‖(σ u).Z δ‖ ≤ ‖(σ t).Z δ‖) :
    ‖(σ u).charge F‖ ≤ exp (K₀ * c₀ * |u - t|) * ‖(σ t).charge F‖ := by
  have hexp1 : 1 ≤ exp (K₀ * c₀ * |u - t|) :=
    one_le_exp (by have := B.K₀_nonneg; have := B.c₀_nonneg; positivity)
  simp only [PreStabilityCondition.WithClassMap.charge_def]
  set w := classOf C v F
  by_cases hwδ : w = δ ∨ w = -δ
  · have hnorm : ∀ s, ‖(σ s).Z w‖ = ‖(σ s).Z δ‖ := fun s ↦ by
      rcases hwδ with h | h <;> simp [h]
    rw [hnorm, hnorm]
    exact hδ.trans (le_mul_of_one_le_left (norm_nonneg _) hexp1)
  · push Not at hwδ
    have hsupp := B.support t ht F ⟨t, ht, hF⟩ hwδ.1 hwδ.2
    have hlip := B.lipschitz t ht u hu w
    have h1 : ‖(σ u).Z w‖ ≤ ‖(σ t).Z w‖ + c₀ * |u - t| * N w := by
      calc ‖(σ u).Z w‖ = ‖(σ t).Z w + ((σ u).Z w - (σ t).Z w)‖ := by ring_nf
        _ ≤ ‖(σ t).Z w‖ + ‖(σ u).Z w - (σ t).Z w‖ := norm_add_le _ _
        _ ≤ _ := by linarith
    have h2 : c₀ * |u - t| * N w ≤ K₀ * c₀ * |u - t| * ‖(σ t).Z w‖ := by
      have := mul_le_mul_of_nonneg_left hsupp
        (mul_nonneg B.c₀_nonneg (abs_nonneg (u - t)))
      linarith
    have h3 : 1 + K₀ * c₀ * |u - t| ≤ exp (K₀ * c₀ * |u - t|) := by
      have := add_one_le_exp (K₀ * c₀ * |u - t|); linarith
    calc ‖(σ u).Z w‖ ≤ (1 + K₀ * c₀ * |u - t|) * ‖(σ t).Z w‖ := by linarith
      _ ≤ _ := mul_le_mul_of_nonneg_right h3 (norm_nonneg _)

/-- **The local step.** If `|Z_u(δ)| ≤ |Z_t(δ)|` for `u` near `t`, then
`m_u(E) ≤ e^{K₀c₀ |u - t|} m_t(E)` for `u` near `t`. -/
theorem eventually_mass_le (B : PathChargeBounds σ I N δ K₀ c₀) {E : C}
    (hE : LocalFactorBound σ I E) {t : ℝ} (ht : t ∈ I) {l : Filter ℝ} (hl : l ≤ 𝓝 t)
    (hδ : ∀ᶠ u in l, u ∈ I → ‖(σ u).Z δ‖ ≤ ‖(σ t).Z δ‖) :
    ∀ᶠ u in l, u ∈ I → (σ u).mass E ≤ exp (K₀ * c₀ * |u - t|) * (σ t).mass E := by
  obtain ⟨n, F, hF, heq, hev⟩ := hE t ht
  filter_upwards [hl hev, hδ] with u hu hδu huI
  rw [heq, Finset.mul_sum]
  exact (hu huI).trans
    (Finset.sum_le_sum fun j _ ↦ B.norm_charge_le_exp ht huI (hF j) (hδu huI))

/-- **The mass along a path, nondecreasing direction.** If `|Z_s(δ)|` is nondecreasing on `I`,
then `s ↦ e^{K₀c₀ s} m_s(E)` is monotone on `I`. -/
theorem monotoneOn_exp_mul_mass (B : PathChargeBounds σ I N δ K₀ c₀) (hI : I.OrdConnected)
    {E : C} (hcont : ContinuousOn (fun s ↦ (σ s).mass E) I) (hE : LocalFactorBound σ I E)
    (hδ : MonotoneOn (fun s ↦ ‖(σ s).Z δ‖) I) :
    MonotoneOn (fun s ↦ exp (K₀ * c₀ * s) * (σ s).mass E) I := by
  refine monotoneOn_of_continuousOn_of_eventually_le hI
    ((continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.mul hcont)
    fun t ht ↦ ?_
  have hδ' : ∀ᶠ u in 𝓝[<] t, u ∈ I → ‖(σ u).Z δ‖ ≤ ‖(σ t).Z δ‖ := by
    filter_upwards [self_mem_nhdsWithin] with u hu huI using hδ huI ht (le_of_lt hu)
  filter_upwards [B.eventually_mass_le hE ht nhdsWithin_le_nhds hδ', self_mem_nhdsWithin]
    with u hu hlt huI
  have h1 := hu huI
  rw [abs_of_neg (sub_neg.2 (show u < t from hlt))] at h1
  calc exp (K₀ * c₀ * u) * (σ u).mass E
      ≤ exp (K₀ * c₀ * u) * (exp (K₀ * c₀ * -(u - t)) * (σ t).mass E) :=
        mul_le_mul_of_nonneg_left h1 (exp_pos _).le
    _ = exp (K₀ * c₀ * t) * (σ t).mass E := by
        rw [← mul_assoc, ← exp_add]; ring_nf

/-- **The mass along a path, both directions.** If `|Z_s(δ)|` is constant on `I`, then
`m_u(E) ≤ e^{K₀c₀ |u - t|} m_t(E)` for all `u, t ∈ I`. -/
theorem mass_le_exp_mul_mass (B : PathChargeBounds σ I N δ K₀ c₀) (hI : I.OrdConnected)
    {E : C} (hE0 : ¬IsZero E) (hcont : ContinuousOn (fun s ↦ (σ s).mass E) I)
    (hE : LocalFactorBound σ I E) (hδ : ∀ s ∈ I, ∀ s' ∈ I, ‖(σ s).Z δ‖ = ‖(σ s').Z δ‖)
    {u t : ℝ} (hu : u ∈ I) (ht : t ∈ I) :
    (σ u).mass E ≤ exp (K₀ * c₀ * |u - t|) * (σ t).mass E := by
  have hpos : ∀ s, 0 < (σ s).mass E := fun s ↦ (σ s).mass_pos hE0
  have hlog : ContinuousOn (fun s ↦ log ((σ s).mass E)) I :=
    hcont.log fun s _ ↦ (hpos s).ne'
  have hloc : ∀ t ∈ I, ∀ᶠ u in 𝓝 t, u ∈ I →
      log ((σ u).mass E) ≤ log ((σ t).mass E) + K₀ * c₀ * |u - t| := fun t ht ↦ by
    filter_upwards [B.eventually_mass_le hE ht le_rfl
      (Eventually.of_forall fun u huI ↦ (hδ u huI t ht).le)] with u hu huI
    have := log_le_log (hpos u) (hu huI)
    rw [log_mul (exp_pos _).ne' (hpos t).ne', log_exp] at this
    linarith
  have h := le_add_mul_abs_of_continuousOn_of_eventually_le hI hlog hloc u hu t ht
  have := exp_le_exp.2 h
  rw [exp_log (hpos u), exp_add, exp_log (hpos t)] at this
  linarith

/-- **The logarithm of the mass is Lipschitz along a path** on which `|Z_s(δ)|` is constant:
`|log m_u(E) - log m_t(E)| ≤ K₀c₀ |u - t|`. -/
theorem abs_log_mass_sub_le (B : PathChargeBounds σ I N δ K₀ c₀) (hI : I.OrdConnected)
    {E : C} (hE0 : ¬IsZero E) (hcont : ContinuousOn (fun s ↦ (σ s).mass E) I)
    (hE : LocalFactorBound σ I E) (hδ : ∀ s ∈ I, ∀ s' ∈ I, ‖(σ s).Z δ‖ = ‖(σ s').Z δ‖)
    {u t : ℝ} (hu : u ∈ I) (ht : t ∈ I) :
    |log ((σ u).mass E) - log ((σ t).mass E)| ≤ K₀ * c₀ * |u - t| := by
  have hpos : ∀ s, 0 < (σ s).mass E := fun s ↦ (σ s).mass_pos hE0
  have h1 := log_le_log (hpos u) (B.mass_le_exp_mul_mass hI hE0 hcont hE hδ hu ht)
  have h2 := log_le_log (hpos t) (B.mass_le_exp_mul_mass hI hE0 hcont hE hδ ht hu)
  rw [log_mul (exp_pos _).ne' (hpos t).ne', log_exp] at h1
  rw [log_mul (exp_pos _).ne' (hpos u).ne', log_exp, abs_sub_comm] at h2
  rw [abs_le]
  constructor <;> linarith

/-- **The radial limit at a hole.** Let the path `σ_a`, `0 < a ≤ a₀`, approach a hole: `|Z_a(δ)|`
is nondecreasing in `a` (for the lift of a radial segment `z = a`, `|Z_a(δ)| = a`). Then the mass
of `E` has a limit `m_*(E)` as `a → 0+`, and `m_*(E) ≤ e^{K₀c₀ a} m_a(E)` for every `a`. -/
theorem exists_tendsto_mass_nhdsGT {a₀ : ℝ} (B : PathChargeBounds σ (Ioc 0 a₀) N δ K₀ c₀)
    (ha₀ : 0 < a₀) {E : C} (hcont : ContinuousOn (fun s ↦ (σ s).mass E) (Ioc 0 a₀))
    (hE : LocalFactorBound σ (Ioc 0 a₀) E) (hδ : MonotoneOn (fun s ↦ ‖(σ s).Z δ‖) (Ioc 0 a₀)) :
    ∃ m : ℝ, Tendsto (fun a ↦ (σ a).mass E) (𝓝[>] 0) (𝓝 m) ∧
      ∀ a ∈ Ioc 0 a₀, m ≤ exp (K₀ * c₀ * a) * (σ a).mass E := by
  have hmono := B.monotoneOn_exp_mul_mass ordConnected_Ioc hcont hE hδ
  set f := fun a ↦ exp (K₀ * c₀ * a) * (σ a).mass E
  have hbdd : BddBelow (f '' Ioo 0 a₀) :=
    ⟨0, by rintro _ ⟨a, -, rfl⟩; exact mul_nonneg (exp_pos _).le ((σ a).mass_nonneg E)⟩
  have hlim : Tendsto f (𝓝[>] 0) (𝓝 (sInf (f '' Ioo 0 a₀))) :=
    MonotoneOn.tendsto_nhdsWithin_Ioo_right (nonempty_Ioo.2 ha₀)
      (hmono.mono Ioo_subset_Ioc_self) hbdd
  refine ⟨sInf (f '' Ioo 0 a₀), ?_, fun a ha ↦ ?_⟩
  · have he : Tendsto (fun a : ℝ ↦ exp (-(K₀ * c₀ * a))) (𝓝[>] 0) (𝓝 1) := by
      have : Continuous fun a : ℝ ↦ exp (-(K₀ * c₀ * a)) := by fun_prop
      simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
    have := he.mul hlim
    rw [one_mul] at this
    refine this.congr fun a ↦ ?_
    simp only [f]
    rw [← mul_assoc, ← exp_add, neg_add_cancel, exp_zero, one_mul]
  · obtain ⟨b, hb⟩ := nonempty_Ioo.2 (lt_min ha.1 ha₀ : (0 : ℝ) < min a a₀)
    exact (csInf_le hbdd ⟨b, ⟨hb.1, hb.2.trans_le (min_le_right _ _)⟩, rfl⟩).trans
      (hmono ⟨hb.1, hb.2.le.trans (min_le_right _ _)⟩ ha (hb.2.le.trans (min_le_left _ _)))

end PathChargeBounds

/-- **The highest phase along a path.** If `φ⁺_s(E)` is continuous on `I` and every point `t`
has a neighbourhood on which `φ⁺_u(E) ≤ φ⁺_t(E) + L |u - t|`, then
`|φ⁺_u(E) - φ⁺_t(E)| ≤ L |u - t|` on all of `I`. Along a path with the bounds of
`PathChargeBounds` and the argument of `Z_s(δ)` constant, the local bound holds with `L = K₀c₀`:
the phases of the stable factors of `E` at `t` move by at most `K₀c₀ |u - t|` near `t`, and the
extremal phases of `E` lie between the least and the greatest of them. -/
theorem abs_phiPlus_sub_le_of_local (σ : ℝ → PreStabilityCondition.WithClassMap C v) {I : Set ℝ}
    (hI : I.OrdConnected) {E : C} (hE : ¬IsZero E)
    (hcont : ContinuousOn (fun s ↦ (σ s).slicing.phiPlus C E hE) I) {L : ℝ}
    (hloc : ∀ t ∈ I, ∀ᶠ u in 𝓝 t, u ∈ I →
      (σ u).slicing.phiPlus C E hE ≤ (σ t).slicing.phiPlus C E hE + L * |u - t|)
    {u t : ℝ} (hu : u ∈ I) (ht : t ∈ I) :
    |(σ u).slicing.phiPlus C E hE - (σ t).slicing.phiPlus C E hE| ≤ L * |u - t| :=
  abs_sub_le_mul_abs_of_continuousOn_of_eventually_le hI hcont hloc u hu t ht

/-- **The lowest phase along a path**: the form of `abs_phiPlus_sub_le_of_local` for `φ⁻`, with
the local bound `φ⁻_u(E) ≥ φ⁻_t(E) - L |u - t|`. -/
theorem abs_phiMinus_sub_le_of_local (σ : ℝ → PreStabilityCondition.WithClassMap C v)
    {I : Set ℝ} (hI : I.OrdConnected) {E : C} (hE : ¬IsZero E)
    (hcont : ContinuousOn (fun s ↦ (σ s).slicing.phiMinus C E hE) I) {L : ℝ}
    (hloc : ∀ t ∈ I, ∀ᶠ u in 𝓝 t, u ∈ I →
      (σ t).slicing.phiMinus C E hE - L * |u - t| ≤ (σ u).slicing.phiMinus C E hE)
    {u t : ℝ} (hu : u ∈ I) (ht : t ∈ I) :
    |(σ u).slicing.phiMinus C E hE - (σ t).slicing.phiMinus C E hE| ≤ L * |u - t| := by
  have h := abs_sub_le_mul_abs_of_continuousOn_of_eventually_le hI hcont.neg
    (f := fun s ↦ -(σ s).slicing.phiMinus C E hE) (L := L)
    (fun t ht ↦ (hloc t ht).mono fun u hu huI ↦ by have := hu huI; linarith)
    u hu t ht
  rwa [neg_sub_neg, abs_sub_comm] at h

end CategoryTheory.Triangulated
