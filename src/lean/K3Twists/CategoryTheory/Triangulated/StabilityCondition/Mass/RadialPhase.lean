/-
Copyright (c) 2026 Chris Dare. All rights reserved.
Released under the MIT license.
-/
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import K3Twists.CategoryTheory.Triangulated.StabilityCondition.Mass.RadialLimit

/-!
# The extremal phases along a radial ray

On a lifted ray `σ_a` (`0 < a ≤ a₀`) with charges `Z_a = Z_* + aV` (`RadialRayHypotheses`), the
mass of an object has a radial limit (`Mass/RadialLimit.lean`). This file proves the phase half:
the extremal phases `φ^±_a(E)` of a nonzero object are `L/π`-Lipschitz along the ray,

  `|φ^±_t(E) - φ^±_u(E)| ≤ (L / π) |t - u|`,

(`RadialPhaseHypotheses.abs_phiPlus_sub_le`, `RadialPhaseHypotheses.abs_phiMinus_sub_le`), so they
have radial limits `φ^±_*(E) = lim_{a → 0+} φ^±_a(E)` (`RadialPhaseHypotheses.tendsto_phiPlus`,
`RadialPhaseHypotheses.tendsto_phiMinus`), with `|φ^±_*(E) - φ^±_a(E)| ≤ (L / π) a`.

The phase `φ^+_a(E)` is the phase of the first HN factor, so of each of its stable factors, and a
stable factor of class `γ` has charge `Z_a(γ) ∈ ℝ_{>0} e^{iπφ}`. On a compact segment `[b, a₀]`
these classes are among finitely many (Bridgeland, arXiv:math/0307164, Lemma 9.2 and the proof of
Proposition 9.3, as for the mass), none of their charges vanishes on the segment (a stable class
outside the kernel roots `R_*` has `v² ≥ -2` and satisfies the punctured support bound
`‖γ‖ ≤ K |Z_a(γ)|`, and a kernel root has `Z_a(γ) = aV(γ) ≠ 0`), so each has a continuous phase
on the segment, unique up to an even integer, and the bounded continuous function `φ^+` selects
among finitely many of these lifts. A lift moves at speed `|Im(Ż/Z)|/π`
(`abs_sub_le_of_eq_norm_mul_exp`), which is `0` for a kernel root, whose charge `aV(γ)` keeps its
direction, and at most `|V(γ)| / (π |Z_a(γ)|) ≤ L / π` for the other classes. The selection lemma
in increment form (`sub_le_of_continuousOn_of_selection`) passes the speed to `φ^+`, however the
lifts are selected. The same holds for `φ^-` with the last HN factor. These inputs are the fields
of `RadialPhaseHypotheses`.

## Real objects

As for `RadialRayHypotheses`, Mathlib has no triangulated category carrying a slicing, so no field
has an instance from geometry: the missing input is the derived category of a K3 surface with its
space of stability conditions. `K3TwistsTest/RadialLimitModel.lean` checks that the fields can
hold together, on the constant ray at one prestability condition.

## Main results

* `abs_sub_le_of_eq_norm_mul_exp`: a continuous phase `φ` of a differentiable nonvanishing path
  `z(a) = |z(a)| e^{iπφ(a)}` with `|Im(ż/z)| ≤ λ` has `|φ(t) - φ(u)| ≤ (λ / π) |t - u|`.
* `abs_im_div_add_mul_le`: the speed bound on a ray, `0` for a charge through the origin.
* `RadialPhaseHypotheses.abs_phiPlus_sub_le`, `RadialPhaseHypotheses.abs_phiMinus_sub_le`: the
  extremal phases are `L/π`-Lipschitz on the ray.
* `RadialPhaseHypotheses.tendsto_phiPlus`, `RadialPhaseHypotheses.tendsto_phiMinus`: their radial
  limits.

## References

* T. Bridgeland, *Stability conditions on triangulated categories*, arXiv:math/0212237, §8.
* T. Bridgeland, *Stability conditions on K3 surfaces*, arXiv:math/0307164, Lemma 9.2 and
  Proposition 9.3.
-/

noncomputable section

open Filter Topology Set Real

/-! ### A continuous phase of a moving charge -/

/-- **A continuous phase moves at the speed of the argument.** Let `z` be differentiable and
nonvanishing on an interval `s`, with a continuous phase `φ` on `s`, `z(a) = |z(a)| e^{iπφ(a)}`. If
`|Im(ż(a) / z(a))| ≤ λ` on `s`, then `|φ(t) - φ(u)| ≤ (λ / π) |t - u|` on `s`. Near each point `a`,
`φ = φ(a) + arg(z / z(a)) / π`, whose derivative is `Im(ż / z) / π`. -/
theorem abs_sub_le_of_eq_norm_mul_exp {s : Set ℝ} (hs : s.OrdConnected) {z z' : ℝ → ℂ}
    {φ : ℝ → ℝ} (hφ : ContinuousOn φ s) (hz : ∀ a ∈ s, HasDerivAt z (z' a) a)
    (hz0 : ∀ a ∈ s, z a ≠ 0)
    (harg : ∀ a ∈ s, z a = ‖z a‖ * Complex.exp ((π * φ a : ℝ) * Complex.I)) {lam : ℝ}
    (hrate : ∀ a ∈ s, |(z' a / z a).im| ≤ lam) {u t : ℝ} (hu : u ∈ s) (ht : t ∈ s) :
    |φ t - φ u| ≤ lam / π * |t - u| := by
  have hderiv : ∀ a ∈ s, HasDerivWithinAt φ ((z' a / z a).im / π) s a := by
    intro a ha
    have hza := hz0 a ha
    set w : ℝ → ℂ := fun b ↦ z b / z a with hw_def
    have hw : HasDerivAt w (z' a / z a) a := (hz a ha).div_const (z a)
    have hwa : w a = 1 := div_self hza
    have hlog : HasDerivAt (fun b ↦ (Complex.log (w b)).im) (z' a / z a).im a := by
      have h1 := hw.clog_real (by rw [hwa]; exact Complex.one_mem_slitPlane)
      rw [hwa, div_one] at h1
      have h2 := Complex.imCLM.hasFDerivAt.comp_hasDerivAt a h1
      exact h2
    have hloc : ∀ᶠ b in 𝓝[s] a, φ b = φ a + (Complex.log (w b)).im / π := by
      have hc : ∀ᶠ b in 𝓝[s] a, dist (φ b) (φ a) < 1 :=
        Metric.tendsto_nhds.1 (hφ a ha) 1 one_pos
      filter_upwards [hc, self_mem_nhdsWithin] with b hb hbs
      rw [Real.dist_eq] at hb
      have hzb := hz0 b hbs
      have hpos : 0 < ‖z b‖ / ‖z a‖ := div_pos (norm_pos_iff.2 hzb) (norm_pos_iff.2 hza)
      have hwb : w b = ((‖z b‖ / ‖z a‖ : ℝ) : ℂ) *
          (Complex.cos ((π * (φ b - φ a) : ℝ)) +
            Complex.sin ((π * (φ b - φ a) : ℝ)) * Complex.I) := by
        rw [← Complex.exp_mul_I]
        calc w b = z b / z a := rfl
          _ = (‖z b‖ * Complex.exp ((π * φ b : ℝ) * Complex.I)) /
              (‖z a‖ * Complex.exp ((π * φ a : ℝ) * Complex.I)) := by
            rw [← harg b hbs, ← harg a ha]
          _ = _ := by
            rw [mul_div_mul_comm, ← Complex.exp_sub, Complex.ofReal_div]
            congr 2
            push_cast
            ring
      have hmem : π * (φ b - φ a) ∈ Ioc (-π) π := by
        have := abs_lt.1 hb
        constructor <;> nlinarith [Real.pi_pos]
      rw [Complex.log_im, hwb, Complex.arg_mul_cos_add_sin_mul_I hpos hmem]
      field_simp
      ring
    have hg := ((hlog.div_const π).const_add (φ a)).hasDerivWithinAt (s := s)
    refine hg.congr_of_eventuallyEq hloc ?_
    simp [hwa]
  have h := hs.convex.norm_image_sub_le_of_norm_hasDerivWithin_le hderiv
    (fun a ha ↦ by
      rw [Real.norm_eq_abs, abs_div, abs_of_pos Real.pi_pos]
      exact div_le_div_of_nonneg_right (hrate a ha) Real.pi_pos.le) hu ht
  simpa [Real.norm_eq_abs] using h

/-- **The speed of the argument on a ray.** For `a > 0` with `w + az ≠ 0`, if `w = 0` (a charge
through the origin, which keeps its direction) or `‖z‖ ≤ L ‖w + az‖`, then
`|Im(z / (w + az))| ≤ L`, for `L ≥ 0`. -/
theorem abs_im_div_add_mul_le {w z : ℂ} {L a : ℝ} (hL : 0 ≤ L) (ha : 0 < a)
    (hne : w + a * z ≠ 0) (h : w = 0 ∨ ‖z‖ ≤ L * ‖w + a * z‖) :
    |(z / (w + a * z)).im| ≤ L := by
  rcases h with rfl | h
  · have hz : z ≠ 0 := by rintro rfl; simp at hne
    have : z / (0 + a * z) = ((a⁻¹ : ℝ) : ℂ) := by
      have ha' : (a : ℂ) ≠ 0 := by exact_mod_cast ha.ne'
      rw [zero_add, Complex.ofReal_inv]
      field_simp
    rw [this, Complex.ofReal_im, abs_zero]
    exact hL
  · refine (Complex.abs_im_le_norm _).trans ?_
    rw [norm_div, div_le_iff₀ (norm_pos_iff.2 hne)]
    exact h

/-- On a ray, a selection of continuous phases moving at speed at most `L / π` gives a function
moving at speed at most `L / π`. -/
private theorem abs_sub_le_of_phase_selection {s : Set ℝ} (hs : s.OrdConnected) {f : ℝ → ℝ}
    (hf : ContinuousOn f s) {N : ℕ} {θ : Fin N → ℝ → ℝ} {K : ℝ}
    (hθ : ∀ j, ∀ x ∈ s, ∀ y ∈ s, |θ j y - θ j x| ≤ K * |y - x|)
    (hsel : ∀ a ∈ s, ∃ j, f a = θ j a) {u t : ℝ} (hu : u ∈ s) (ht : t ∈ s) (hut : u ≤ t) :
    |f t - f u| ≤ K * (t - u) := by
  have h1 := sub_le_of_continuousOn_of_selection hs hf (g := θ) (L := K)
    (fun j x hx y hy hxy ↦ by
      have := hθ j x hx y hy
      rw [abs_of_nonneg (sub_nonneg.2 hxy)] at this
      linarith [neg_abs_le (θ j y - θ j x)]) hsel hu ht hut
  have h2 := sub_le_of_continuousOn_of_selection hs hf.neg (g := fun j x ↦ -θ j x) (L := K)
    (fun j x hx y hy hxy ↦ by
      have := hθ j x hx y hy
      rw [abs_of_nonneg (sub_nonneg.2 hxy)] at this
      linarith [le_abs_self (θ j y - θ j x)])
    (fun a ha ↦ (hsel a ha).imp fun j hj ↦ by simp [hj]) hu ht hut
  simp only [Pi.neg_apply] at h2
  rw [abs_le]
  constructor <;> linarith

namespace CategoryTheory.Triangulated

universe u v u'

variable {C : Type u} [Category.{v} C] [Limits.HasZeroObject C] [HasShift C ℤ]
  [Preadditive C] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]

variable (C) in
/-- **A lifted ray with its phases.** A lifted ray (`RadialRayHypotheses`) along which the
extremal phases of every nonzero object are continuous and, on each compact segment `[b, a₀]`,
selected among finitely many continuous phases of nonvanishing charges `Z_a(γ)`, each class killed
by `Z_*` or with `|V(γ)| ≤ L |Z_a(γ)|`. See the module docstring for the sources. -/
structure RadialPhaseHypotheses {Λ : Type u'} [AddCommGroup Λ] (v : K₀ C →+ Λ)
    extends RadialRayHypotheses C v where
  /-- The highest phase of every nonzero object is continuous along the ray (Bridgeland,
  arXiv:math/0212237, §8: the extremal phases are continuous on the space of stability
  conditions). -/
  continuousOn_phiPlus : ∀ (E : C) (hE : ¬Limits.IsZero E),
    ContinuousOn (fun a ↦ (cond a).slicing.phiPlus C E hE) (Ioc 0 a₀)
  /-- The lowest phase of every nonzero object is continuous along the ray (Bridgeland,
  arXiv:math/0212237, §8). -/
  continuousOn_phiMinus : ∀ (E : C) (hE : ¬Limits.IsZero E),
    ContinuousOn (fun a ↦ (cond a).slicing.phiMinus C E hE) (Ioc 0 a₀)
  /-- **Finitely many candidate phases on each compact segment.** For each nonzero `E` and each
  segment `[b, a₀]` with `0 < b` there are finitely many classes `γ_j` with continuous phases
  `θ_j` on the segment, `Z_a(γ_j) = |Z_a(γ_j)| e^{iπθ_j(a)} ≠ 0`, each class killed by `Z_*` or
  with `|V(γ_j)| ≤ L |Z_a(γ_j)|`, such that at every point of the segment both extremal phases
  of `E` are among the `θ_j(a)`. The classes are those of the stable factors of the extremal HN
  factors of `E` on the segment (Bridgeland, arXiv:math/0307164, Lemma 9.2 and the proof of
  Proposition 9.3), each with the finitely many lifts of its phase that meet the bounded
  continuous functions `φ^±`; their charges do not vanish on the segment by the punctured support
  bound (classes with `v² ≥ -2` outside the kernel roots) and since `Z_a(γ) = aV(γ)` for a kernel
  root. -/
  phase_selection : ∀ (E : C) (hE : ¬Limits.IsZero E), ∀ b ∈ Ioc 0 a₀,
    ∃ (N : ℕ) (γ : Fin N → Λ) (θ : Fin N → ℝ → ℝ),
      (∀ j, ContinuousOn (θ j) (Icc b a₀)) ∧
      (∀ j, ∀ a ∈ Icc b a₀, Z₀ (γ j) + a * V (γ j) ≠ 0 ∧
        Z₀ (γ j) + a * V (γ j) =
          ‖Z₀ (γ j) + a * V (γ j)‖ * Complex.exp ((π * θ j a : ℝ) * Complex.I)) ∧
      (∀ j, Z₀ (γ j) = 0 ∨ ∀ a ∈ Icc b a₀, ‖V (γ j)‖ ≤ L * ‖Z₀ (γ j) + a * V (γ j)‖) ∧
      ∀ a ∈ Icc b a₀, (∃ j, (cond a).slicing.phiPlus C E hE = θ j a) ∧
        ∃ j, (cond a).slicing.phiMinus C E hE = θ j a

namespace RadialPhaseHypotheses

variable {Λ : Type u'} [AddCommGroup Λ] {v : K₀ C →+ Λ} (I : RadialPhaseHypotheses C v)

/-- Every candidate phase moves at speed at most `L / π` on its segment. -/
private theorem abs_theta_sub_le {b : ℝ} (hb : b ∈ Ioc 0 I.a₀) {γ : Λ} {θ : ℝ → ℝ}
    (hθ : ContinuousOn θ (Icc b I.a₀))
    (harg : ∀ a ∈ Icc b I.a₀, I.Z₀ γ + a * I.V γ ≠ 0 ∧
      I.Z₀ γ + a * I.V γ = ‖I.Z₀ γ + a * I.V γ‖ * Complex.exp ((π * θ a : ℝ) * Complex.I))
    (hrad : I.Z₀ γ = 0 ∨ ∀ a ∈ Icc b I.a₀, ‖I.V γ‖ ≤ I.L * ‖I.Z₀ γ + a * I.V γ‖) :
    ∀ x ∈ Icc b I.a₀, ∀ y ∈ Icc b I.a₀, |θ y - θ x| ≤ I.L / π * |y - x| := by
  intro x hx y hy
  refine abs_sub_le_of_eq_norm_mul_exp ordConnected_Icc hθ (z := fun a ↦ I.Z₀ γ + a * I.V γ)
    (z' := fun _ ↦ I.V γ) (fun a _ ↦ ?_) (fun a ha ↦ (harg a ha).1) (fun a ha ↦ (harg a ha).2)
    (fun a ha ↦ ?_) hx hy
  · simpa using ((hasDerivAt_id a).ofReal_comp.mul_const (I.V γ)).const_add (I.Z₀ γ)
  · have ha0 : 0 < a := hb.1.trans_le ha.1
    exact abs_im_div_add_mul_le I.L_nonneg ha0 (harg a ha).1
      (hrad.imp_right fun h ↦ h a ha)

/-- The extremal phases, as one statement: a function continuous on the ray and selected at each
point of each compact segment among the candidate phases of `phase_selection` is
`L/π`-Lipschitz on the ray. -/
private theorem abs_sub_le_of_selection (E : C) (hE : ¬Limits.IsZero E) {f : ℝ → ℝ}
    (hf : ContinuousOn f (Ioc 0 I.a₀))
    (hsel : ∀ b ∈ Ioc 0 I.a₀, ∀ (N : ℕ) (θ : Fin N → ℝ → ℝ),
      (∀ a ∈ Icc b I.a₀, (∃ j, (I.cond a).slicing.phiPlus C E hE = θ j a) ∧
        ∃ j, (I.cond a).slicing.phiMinus C E hE = θ j a) →
      ∀ a ∈ Icc b I.a₀, ∃ j, f a = θ j a)
    {u t : ℝ} (hu : u ∈ Ioc 0 I.a₀) (ht : t ∈ Ioc 0 I.a₀) :
    |f t - f u| ≤ I.L / π * |t - u| := by
  wlog hut : u ≤ t generalizing u t
  · rw [abs_sub_comm, abs_sub_comm t]
    exact this ht hu (le_of_not_ge hut)
  obtain ⟨N, γ, θ, hθc, harg, hrad, hphase⟩ := I.phase_selection E hE u hu
  rw [abs_of_nonneg (sub_nonneg.2 hut)]
  exact abs_sub_le_of_phase_selection ordConnected_Icc
    (hf.mono (Icc_subset_Ioc hu.1 le_rfl))
    (fun j ↦ I.abs_theta_sub_le hu (hθc j) (harg j) (hrad j)) (hsel u hu N θ hphase)
    ⟨le_rfl, hu.2⟩ ⟨hut, ht.2⟩ hut

/-- **The highest phase is `L/π`-Lipschitz on the ray**:
`|φ^+_t(E) - φ^+_u(E)| ≤ (L / π) |t - u|`. -/
theorem abs_phiPlus_sub_le (E : C) (hE : ¬Limits.IsZero E) {u t : ℝ} (hu : u ∈ Ioc 0 I.a₀)
    (ht : t ∈ Ioc 0 I.a₀) :
    |(I.cond t).slicing.phiPlus C E hE - (I.cond u).slicing.phiPlus C E hE| ≤
      I.L / π * |t - u| :=
  I.abs_sub_le_of_selection E hE (I.continuousOn_phiPlus E hE)
    (fun _ _ _ _ h a ha ↦ (h a ha).1) hu ht

/-- **The lowest phase is `L/π`-Lipschitz on the ray**:
`|φ^-_t(E) - φ^-_u(E)| ≤ (L / π) |t - u|`. -/
theorem abs_phiMinus_sub_le (E : C) (hE : ¬Limits.IsZero E) {u t : ℝ} (hu : u ∈ Ioc 0 I.a₀)
    (ht : t ∈ Ioc 0 I.a₀) :
    |(I.cond t).slicing.phiMinus C E hE - (I.cond u).slicing.phiMinus C E hE| ≤
      I.L / π * |t - u| :=
  I.abs_sub_le_of_selection E hE (I.continuousOn_phiMinus E hE)
    (fun _ _ _ _ h a ha ↦ (h a ha).2) hu ht

/-- A function that is `K`-Lipschitz on `(0, a₀]` has a limit at `0+`, the infimum of
`f(a) + K a` over `(0, a₀)`, and `|lim - f(a)| ≤ K a`. -/
private theorem exists_tendsto_of_abs_sub_le {a₀ K : ℝ} (ha₀ : 0 < a₀) {f : ℝ → ℝ}
    (hf : ∀ u ∈ Ioc 0 a₀, ∀ t ∈ Ioc 0 a₀, |f t - f u| ≤ K * |t - u|) :
    Tendsto f (𝓝[>] 0) (𝓝 (sInf ((fun a ↦ f a + K * a) '' Ioo 0 a₀))) := by
  have hmono : MonotoneOn (fun a ↦ f a + K * a) (Ioo 0 a₀) := by
    intro u hu t ht hut
    have := hf u ⟨hu.1, hu.2.le⟩ t ⟨ht.1, ht.2.le⟩
    rw [abs_of_nonneg (sub_nonneg.2 hut)] at this
    simp only
    linarith [neg_abs_le (f t - f u)]
  have hbdd : BddBelow ((fun a ↦ f a + K * a) '' Ioo 0 a₀) := by
    refine ⟨f a₀ - 2 * |K| * a₀, ?_⟩
    rintro _ ⟨a, ha, rfl⟩
    have h := hf a ⟨ha.1, ha.2.le⟩ a₀ ⟨ha₀, le_rfl⟩
    have h1 : |f a₀ - f a| ≤ |K| * a₀ := by
      refine h.trans ?_
      rw [abs_of_nonneg (by linarith [ha.2] : (0 : ℝ) ≤ a₀ - a)]
      nlinarith [le_abs_self K, neg_abs_le K, ha.1, ha.2]
    have h2 : -(|K| * a) ≤ K * a := by nlinarith [neg_abs_le K, ha.1]
    have h3 : |K| * a ≤ |K| * a₀ := mul_le_mul_of_nonneg_left ha.2.le (abs_nonneg K)
    simp only
    linarith [le_abs_self (f a₀ - f a)]
  have hlim := MonotoneOn.tendsto_nhdsWithin_Ioo_right (nonempty_Ioo.2 ha₀) hmono hbdd
  have hK : Tendsto (fun a : ℝ ↦ K * a) (𝓝[>] 0) (𝓝 0) := by
    have : Continuous fun a : ℝ ↦ K * a := by fun_prop
    simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
  simpa using hlim.sub hK

/-- **The radial limit of the highest phase**: `φ^+_a(E)` converges as `a → 0+`. -/
theorem tendsto_phiPlus (E : C) (hE : ¬Limits.IsZero E) :
    ∃ φ₀, Tendsto (fun a ↦ (I.cond a).slicing.phiPlus C E hE) (𝓝[>] 0) (𝓝 φ₀) :=
  ⟨_, exists_tendsto_of_abs_sub_le I.a₀_pos fun _ hu _ ht ↦ I.abs_phiPlus_sub_le E hE hu ht⟩

/-- **The radial limit of the lowest phase**: `φ^-_a(E)` converges as `a → 0+`. -/
theorem tendsto_phiMinus (E : C) (hE : ¬Limits.IsZero E) :
    ∃ φ₀, Tendsto (fun a ↦ (I.cond a).slicing.phiMinus C E hE) (𝓝[>] 0) (𝓝 φ₀) :=
  ⟨_, exists_tendsto_of_abs_sub_le I.a₀_pos fun _ hu _ ht ↦ I.abs_phiMinus_sub_le E hE hu ht⟩

end RadialPhaseHypotheses

end CategoryTheory.Triangulated
