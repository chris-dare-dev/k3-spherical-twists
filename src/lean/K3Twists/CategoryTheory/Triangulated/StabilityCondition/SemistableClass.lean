/-
Copyright (c) 2026 Chris Dare. All rights reserved.
Released under the MIT license.
-/
import K3Twists.CategoryTheory.Triangulated.StabilityCondition.StabilitySpace
import DerivedAlgGeo.CategoryTheory.Triangulated.StabilityCondition.Weak.Foundation.Slicing.CoreConsequences

/-!
# Classes of semistable objects form a closed condition

On a space of stability conditions (`StabilitySpaceHypotheses`), let `w` be a class. The set of
stability conditions at which `w` is the class of a nonzero semistable object is closed, so if it
is dense it is everything. Non-emptiness theorems for moduli spaces of semistable objects are
usually proved for stability conditions generic with respect to the class; this removes the
genericity.

The proof needs only the bounds of Bridgeland's metric on the extreme phases and on the mass,
continuity of the central charge, and the support property, with the one extra hypothesis that
the norm on classes has finite balls (true for a norm on a lattice of finite rank). Let `σ_n → σ`
and `E_n` of class `w` be semistable in `σ_n`. The masses `m_σ(E_n) ≤ e^{d(σ_n,σ)} |Z_{σ_n}(w)|`
are bounded, so by the support property the classes of the first and last Harder–Narasimhan
factors of `E_n` at `σ` lie in a finite set; their central charges lie on finitely many rays.
The phases of these two factors differ by at most `2 d(σ_n, σ)`, so for `n` large they lie on one
ray and the two phases are equal: `E_n` is semistable at `σ`.

## Main definitions

* `StabilitySpaceHypotheses.IsSemistableClass I σ w`: `w` is the class of a nonzero object
  semistable in `σ`.
* `StabilitySpaceHypotheses.SemistableClassClosed`: a class semistable on a dense set is
  semistable everywhere.

## Main results

* `StabilitySpaceHypotheses.isClosed_setOf_isSemistableClass`: the set of such `σ` is closed.
* `StabilitySpaceHypotheses.isSemistableClass_of_dense`, `semistableClassClosed`: if it is dense,
  it is everything.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits Filter Topology Set

universe u v u'

namespace CategoryTheory.Triangulated

/-- On the unit circle, the points `e^{iπt}` with `t ≥ 0` small that lie in a given finite set
are `1` only, at `t = 0`. -/
theorem exists_pos_eq_zero_of_exp_mem {T : Set ℂ} (hT : T.Finite) :
    ∃ ε > 0, ∀ t : ℝ, 0 ≤ t → t < ε →
      Complex.exp (((Real.pi * t : ℝ) : ℂ) * Complex.I) ∈ T → t = 0 := by
  set f : ℝ → ℂ := fun t => Complex.exp (((Real.pi * t : ℝ) : ℂ) * Complex.I)
  have hf : Continuous f := by fun_prop
  have hopen : IsOpen (T \ {1})ᶜ := ((hT.sdiff).isClosed).isOpen_compl
  have h0 : f 0 ∈ (T \ {1})ᶜ := by simp [f]
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 (hopen.preimage hf) 0 h0
  refine ⟨min ε 1, lt_min hε one_pos, fun t ht₀ htε ht => ?_⟩
  have hft : f t ∈ (T \ {1})ᶜ := hball (by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg ht₀]
    exact htε.trans_le (min_le_left _ _))
  have h1 : f t = 1 := by
    by_contra h
    exact hft ⟨ht, h⟩
  obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.1 h1
  have hre : Real.pi * t = n * (2 * Real.pi) := by
    have := congrArg Complex.im hn
    simpa [Complex.mul_im] using this
  have ht2 : t = 2 * n := by
    have hπ := Real.pi_pos
    nlinarith
  have hn0 : n = 0 := by
    have h₁ : (0 : ℝ) ≤ 2 * n := ht2 ▸ ht₀
    have h₂ : (2 * n : ℝ) < 1 := ht2 ▸ htε.trans_le (min_le_right _ _)
    have h₃ : (0 : ℤ) ≤ n := by exact_mod_cast (by linarith : (0 : ℝ) ≤ n)
    have h₄ : n < 1 := by exact_mod_cast (by linarith : (n : ℝ) < 1)
    omega
  simp [ht2, hn0]

variable {C : Type u} [Category.{v} C] [HasZeroObject C] [HasShift C ℤ]
  [Preadditive C] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]
variable {Λ : Type u'} [AddCommGroup Λ] {v : K₀ C →+ Λ}

namespace StabilitySpaceHypotheses

variable {Stab : Type*} [PseudoMetricSpace Stab] {Γ : Type*} [Group Γ] [MulAction Γ Stab]
  (I : StabilitySpaceHypotheses C v Stab Γ)

/-- `w` is the class of a nonzero semistable object at `σ`. -/
def IsSemistableClass (σ : Stab) (w : Λ) : Prop :=
  ∃ (φ : ℝ) (E : C), (I.cond σ).slicing.P φ E ∧ ¬IsZero E ∧ classOf C v E = w

/-- **Semistable classes form a closed condition**: if `w` is the class of a semistable object
at a dense set of points of the component, it is at every point. `semistableClassClosed` proves
it when the norm on classes has finite balls. -/
def SemistableClassClosed : Prop :=
  ∀ w : Λ, Dense {σ | I.IsSemistableClass σ w} → ∀ σ, I.IsSemistableClass σ w

/-- The central charge of a fixed class is continuous on the space. -/
theorem continuous_Z_apply (w : Λ) : Continuous fun σ => (I.cond σ).Z w :=
  (continuous_apply w).comp (continuous_subtype_val.comp I.isCoveringMap_charge.continuous)

/-- **Semistability of a class is a closed condition.** If the norm on classes has finite balls,
the stability conditions at which `w` is the class of a nonzero semistable object form a closed
set. -/
theorem isClosed_setOf_isSemistableClass (hfin : ∀ r, {x : Λ | I.classNorm x ≤ r}.Finite)
    (w : Λ) : IsClosed {σ | I.IsSemistableClass σ w} := by
  refine isClosed_of_closure_subset fun σ hσ => ?_
  set Zσ := (I.cond σ).Z
  obtain ⟨K, hK, hsupp⟩ := I.support σ
  set R := ‖Zσ w‖ + 1
  obtain ⟨δ₁, hδ₁, hZ⟩ := Metric.continuousAt_iff.1 (I.continuous_Z_apply w).continuousAt 1 one_pos
  set S := {x : Λ | I.classNorm x ≤ K * (Real.exp 1 * R)}
  have hS := hfin (K * (Real.exp 1 * R))
  set T : Set ℂ := (fun p : Λ × Λ => (Zσ p.1 / (‖Zσ p.1‖ : ℂ)) / (Zσ p.2 / (‖Zσ p.2‖ : ℂ))) ''
    (S ×ˢ S)
  obtain ⟨ε, hε, hT⟩ := exists_pos_eq_zero_of_exp_mem ((hS.prod hS).image _ : T.Finite)
  obtain ⟨τ, ⟨φ, E, hP, hE, hw⟩, hd⟩ :=
    Metric.mem_closure_iff.1 hσ (min δ₁ (min 1 (ε / 2))) (by positivity)
  have hd₁ : dist σ τ < δ₁ := hd.trans_le (min_le_left _ _)
  have hd₂ : dist σ τ < 1 := (hd.trans_le (min_le_right _ _)).trans_le (min_le_left _ _)
  have hd₃ : dist σ τ < ε / 2 := (hd.trans_le (min_le_right _ _)).trans_le (min_le_right _ _)
  -- The mass of `E` at `σ` is bounded.
  have hZτ : ‖(I.cond τ).Z w‖ < R := by
    have h := hZ (x := τ) (by rw [dist_comm]; exact hd₁)
    rw [dist_eq_norm] at h
    calc ‖(I.cond τ).Z w‖ = ‖Zσ w + ((I.cond τ).Z w - Zσ w)‖ := by rw [add_sub_cancel]
      _ ≤ ‖Zσ w‖ + ‖(I.cond τ).Z w - Zσ w‖ := norm_add_le _ _
      _ < R := by simp only [R]; linarith
  have hm : (I.cond σ).mass E < Real.exp 1 * R := by
    calc (I.cond σ).mass E ≤ Real.exp (dist σ τ) * (I.cond τ).mass E := I.mass_le_exp_dist σ τ E
      _ = Real.exp (dist σ τ) * ‖(I.cond τ).Z w‖ := by
        rw [(I.cond τ).mass_eq_norm_charge_of_semistable hP,
          PreStabilityCondition.WithClassMap.charge_def, hw]
      _ ≤ Real.exp 1 * ‖(I.cond τ).Z w‖ :=
        mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 hd₂.le) (norm_nonneg _)
      _ < Real.exp 1 * R := mul_lt_mul_of_pos_left hZτ (Real.exp_pos 1)
  -- The boundary factors of `E` at `σ`.
  set s := (I.cond σ).slicing
  obtain ⟨F, hn, hfirst, hlast⟩ := s.exists_hn_nonzero_boundaries C hE
  have hplus : s.phiPlus C E hE = F.φ ⟨0, hn⟩ := s.phiPlus_eq C E hE F hn hfirst
  have hminus : s.phiMinus C E hE = F.φ ⟨F.n - 1, by omega⟩ := s.phiMinus_eq C E hE F hn hlast
  have hmem : ∀ i, classOf C v (F.factor i) ∈ S := by
    intro i
    have hfac : ‖(I.cond σ).charge (F.factor i)‖ ≤ (I.cond σ).mass E := by
      rw [(I.cond σ).mass_eq_sum F]
      exact Finset.single_le_sum (fun j _ => norm_nonneg _) (Finset.mem_univ i)
    exact (hsupp _ _ (F.semistable i)).trans
      (mul_le_mul_of_nonneg_left (hfac.trans hm.le) hK.le)
  have hunit : ∀ i, ¬IsZero (F.factor i) →
      Zσ (classOf C v (F.factor i)) / (‖Zσ (classOf C v (F.factor i))‖ : ℂ) =
        Complex.exp (((Real.pi * F.φ i : ℝ) : ℂ) * Complex.I) := by
    intro i hi
    obtain ⟨m, hm0, heq⟩ := (I.cond σ).compatible _ _ (F.semistable i) hi
    change Zσ (v (K₀.of C (F.factor i))) / _ = _
    rw [heq, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
      Real.norm_of_nonneg hm0.le, mul_comm, mul_div_assoc,
      div_self (Complex.ofReal_ne_zero.2 hm0.ne'), mul_one]
  have hratio : Complex.exp (((Real.pi * (s.phiPlus C E hE - s.phiMinus C E hE) : ℝ) : ℂ) *
      Complex.I) ∈ T := by
    refine ⟨(classOf C v (F.factor ⟨0, hn⟩), classOf C v (F.factor ⟨F.n - 1, by omega⟩)),
      ⟨hmem _, hmem _⟩, ?_⟩
    simp only
    rw [hunit _ hfirst, hunit _ hlast, ← Complex.exp_sub, hplus, hminus]
    congr 1
    push_cast
    ring
  have ht₀ : 0 ≤ s.phiPlus C E hE - s.phiMinus C E hE := sub_nonneg.2 (s.phiMinus_le_phiPlus C E hE)
  have hτ₁ := (I.cond τ).slicing.phiPlus_eq_of_semistable C E hE φ hP
  have hτ₂ := (I.cond τ).slicing.phiMinus_eq_of_semistable C E hE φ hP
  have h₁ := I.abs_phiPlus_sub_le σ τ E hE
  have h₂ := I.abs_phiMinus_sub_le σ τ E hE
  rw [hτ₁] at h₁
  rw [hτ₂] at h₂
  have htε : s.phiPlus C E hE - s.phiMinus C E hE < ε := by
    have := abs_le.1 h₁
    have := abs_le.1 h₂
    linarith
  have heq := hT _ ht₀ htε hratio
  exact ⟨_, E, s.semistable_of_phiPlus_eq_phiMinus C hE (by linarith), hE, hw⟩

/-- **A class semistable on a dense set is semistable everywhere.** If the norm on classes has
finite balls and the stability conditions at which `w` is the class of a nonzero semistable
object are dense, then `w` is such a class at every stability condition. -/
theorem isSemistableClass_of_dense (hfin : ∀ r, {x : Λ | I.classNorm x ≤ r}.Finite) {w : Λ}
    (hw : Dense {σ | I.IsSemistableClass σ w}) (σ : Stab) : I.IsSemistableClass σ w := by
  have h := (I.isClosed_setOf_isSemistableClass hfin w).closure_eq
  rw [hw.closure_eq] at h
  exact h.subset (mem_univ σ)

/-- `SemistableClassClosed` holds when the norm on classes has finite balls. -/
theorem semistableClassClosed (hfin : ∀ r, {x : Λ | I.classNorm x ≤ r}.Finite) :
    I.SemistableClassClosed :=
  fun _ hw σ => I.isSemistableClass_of_dense hfin hw σ

end StabilitySpaceHypotheses

end CategoryTheory.Triangulated
