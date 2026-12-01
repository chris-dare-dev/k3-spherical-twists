/-
Copyright (c) 2026 Chris Dare. All rights reserved.
Released under the MIT license.
-/
import K3Twists.AlgebraicGeometry.Surface.K3.PicardRankOne.CuspParameters
import K3Twists.AlgebraicGeometry.Surface.K3.PicardRankOne.LargeVolume
import K3Twists.CategoryTheory.MassProfile.LargeVolumeDisc
import K3Twists.CategoryTheory.MassProfile.StabilizedFiltration

/-!
# The large-volume disc on the classes of Picard rank one

This file builds `LargeVolumeDiscHypotheses` on the formal direct sums of Mukai vectors of a K3
surface with `Pic X = ℤH`, `H² = 2d`, `d > 0` (`ClassSum`), for every family `(b_n, t_n, τ_n)` with
`t_n → ∞` and `τ_n` in the upper half-plane:

* the charge of `σ^b_{t,τ}` on a class `(r, c, s)` is `rP + cQ - s` with the parameters of
  `CuspParameters.lean` (`orbitCharge`); it is the geometric charge `charge d (b + it)` moved by
  `x + iy ↦ x + tτy` (`orbitCharge_eq`);
* the mass of a sum is `Σ_j ‖r_jP + c_jQ - s_j‖` over its summands (`sumMass`);
* the HN vector of a summand `(r, c, s)` is `(r, 2dc)`, so the HN sum is `Σ_j ‖r_jP + c_jQ‖`, and
  the mass differs from it by at most `Σ_j |s_j|` for every `n`: the field `abs_mass_sub_le` holds
  with no height at all;
* the test objects are the line bundles `𝒪, 𝒪(H), 𝒪(2H)`, with HN vectors `(1, 0)`, `(1, 2d)`,
  `(1, 4d)`.

So every conclusion of `LargeVolumeDiscHypotheses` holds on classes: the normalized masses cluster
exactly at the disc profiles at the cluster points of `τ_eff`, and converge iff `τ_eff` converges in
the closed disc.

**What is not geometric.** The masses here are those of direct sums of semistable objects of the
given classes, as in `PicardRankOne.largeVolume`. That a rigid object of `D^b(X)` above a height has
HN factors of exactly these classes (the stable spherical bundles of the `μ_H`-HN filtrations of its
cohomology sheaves) is a statement about sheaves on `X` that Mathlib cannot state; it has no
published proof and no human review.

## Main definitions

* `AlgebraicGeometry.K3.PicardRankOne.orbitCharge`: the charge `rP + cQ - s`.
* `AlgebraicGeometry.K3.PicardRankOne.largeVolumeDisc`: the instance.
* `AlgebraicGeometry.K3.PicardRankOne.stabilizedFiltration`: the instance of
  `StabilizedFiltrationHypotheses` on the same classes along the ray `z = it`, with `κ = 1/d`, the
  reduced class `(r, 2dc, s)` of a summand `(r, c, s)`, `R` the sum of the absolute ranks and `L`
  the sum of `2d|c|` over the summands of rank zero. With `LargeVolumeHypotheses.ofStabilized` it
  gives `largeVolume` again, with `tendsto_mass` derived rather than checked by hand.
-/

noncomputable section

open Filter Topology Complex ComplexConjugate
open scoped NNReal

namespace AlgebraicGeometry.K3.PicardRankOne

open MukaiVector ClassSum

variable (d : ℤ)

/-- The charge `rP + cQ - s` of `σ^b_{t,τ}` on integral classes, with `a = dt²`. -/
def orbitCharge (b t : ℝ) (τ : ℂ) : ClassCharge := fun x ↦
  (x.r : ℂ) * cuspP d (d * t ^ 2) b τ + (x.c : ℂ) * cuspQ d (d * t ^ 2) b τ - x.s

/-- The orbit charge is the geometric charge at `b + it` moved by `x + iy ↦ x + tτy`. -/
theorem orbitCharge_eq (b t : ℝ) (τ : ℂ) (x : MukaiVector ℤ) :
    let Z := charge ((d : ℝ) : ℂ) (b + t * I) ⟨((x.r : ℝ) : ℂ), ((x.c : ℝ) : ℂ), ((x.s : ℝ) : ℂ)⟩
    orbitCharge d b t τ x = (Z.re : ℂ) + Z.im * (t * τ) := by
  intro Z
  rw [conformal_charge_eq (d : ℝ) b t τ x.r x.c x.s, orbitCharge]
  push_cast
  ring

/-- The HN vector `(r, 2dc)` of a class `(r, c, s)`. -/
def hnVector (x : MukaiVector ℤ) : ℝ × ℝ := ((x.r : ℝ), 2 * d * x.c)

/-- `|‖rP + cQ - s‖ - ‖rP + 2dc Q/(2d)‖| ≤ |s|`. -/
lemma abs_norm_orbitCharge_sub_le (hd : 0 < d) (b t : ℝ) (τ : ℂ) (x : MukaiVector ℤ) :
    |‖orbitCharge d b t τ x‖ - ‖((hnVector d x).1 : ℂ) * cuspP d (d * t ^ 2) b τ +
      (hnVector d x).2 * cuspQ d (d * t ^ 2) b τ / (2 * (d : ℝ))‖| ≤ |(x.s : ℝ)| := by
  have hd' : (d : ℂ) ≠ 0 := by exact_mod_cast hd.ne'
  have h : ((hnVector d x).1 : ℂ) * cuspP d (d * t ^ 2) b τ +
      (hnVector d x).2 * cuspQ d (d * t ^ 2) b τ / (2 * (d : ℝ)) =
      (x.r : ℂ) * cuspP d (d * t ^ 2) b τ + (x.c : ℂ) * cuspQ d (d * t ^ 2) b τ := by
    simp only [hnVector]
    push_cast
    field_simp
  rw [h]
  refine (abs_norm_sub_norm_le _ _).trans (le_of_eq ?_)
  rw [orbitCharge, sub_sub_cancel_left, norm_neg,
    show ((x.s : ℂ)) = ((x.s : ℝ) : ℂ) by push_cast; rfl, norm_real, Real.norm_eq_abs]

/-- `(sumMass Z U : ℝ) = Σ_j ‖Z(x_j)‖`. -/
lemma coe_sumMass (Z : ClassCharge) (U : ClassSum) :
    (sumMass Z U : ℝ) = (U.toMultiset.map fun x ↦ ‖Z x‖).sum := by
  rw [sumMass, NNReal.coe_multiset_sum, Multiset.map_map]
  rfl

/-- **The large-volume disc on classes.** For `d > 0` and a family `(b_n, t_n, τ_n)` along `l` with
`τ_n` in the upper half-plane and `t_n → ∞`. -/
def largeVolumeDisc (hd : 0 < d) {α : Type*} {l : Filter α} (b t : α → ℝ) (τ : α → ℂ)
    (hτ : ∀ n, 0 < (τ n).im) (ht : Tendsto t l atTop) :
    LargeVolumeDiscHypotheses ClassSum α l where
  d := d
  d_pos := by exact_mod_cast hd
  P n := cuspP d (d * t n ^ 2) (b n) (τ n)
  Q n := cuspQ d (d * t n ^ 2) (b n) (τ n)
  im_conj_mul_nonneg n := by
    rw [im_conj_cuspP_mul_cuspQ]
    have hd' : (0 : ℝ) ≤ d := by exact_mod_cast hd.le
    have := (hτ n).le
    positivity
  tendsto_norm_add_norm := by
    have hd' : (0 : ℝ) < d := by exact_mod_cast hd
    refine tendsto_norm_cuspP_add_norm_cuspQ hd' ?_
    exact (tendsto_pow_atTop two_ne_zero |>.comp ht).const_mul_atTop hd'
  mass n := Profile.ofFun (sumMass (orbitCharge d (b n) (t n) (τ n)))
  𝒮 := Set.univ
  hn U := U.toMultiset.map (hnVector d)
  abs_mass_sub_le U _ := ⟨(U.toMultiset.map fun x ↦ |(x.s : ℝ)|).sum, Eventually.of_forall
    fun n ↦ by
      simp only [Profile.ofFun_apply, coe_sumMass, Multiset.map_map, Function.comp_def]
      exact (Multiset.abs_sum_map_sub_sum_map_le _ _ _).trans
        (Multiset.sum_map_le_sum_map _ _ fun x _ ↦ abs_norm_orbitCharge_sub_le d hd _ _ _ x)⟩
  E k := single (lineTriple d k)
  E_mem _ := Set.mem_univ _
  x k := 2 * d * (k : ℕ)
  hn_E k := by
    fin_cases k <;>
      simp [single, lineTriple, hnVector, MukaiVector.lineBundle]
  x_injective i j h := by
    have hd' : (2 * d : ℝ) ≠ 0 := by
      have : (0 : ℝ) < d := by exact_mod_cast hd
      positivity
    have := mul_left_cancel₀ hd' h
    exact Fin.ext (by exact_mod_cast this)

/-- The reduced class `(r, δ, ς) = (r, 2dc, s)` of a class `(r, c, s)` at `β = 0`. -/
def reducedClass (x : MukaiVector ℤ) : ℝ × ℝ × ℝ := ((x.r : ℝ), 2 * d * x.c, (x.s : ℝ))

/-- The norm of the ray charge is the large-volume norm of the reduced class, with `κ = 1/d`. -/
lemma norm_rayCharge (hd : 0 < d) (t : ℝ) (x : MukaiVector ℤ) :
    ‖rayCharge d t x‖ = Complex.largeVolumeNorm (1 / d) t (reducedClass d x) := by
  have hd' : (d : ℝ) ≠ 0 := by exact_mod_cast hd.ne'
  rw [Complex.largeVolumeNorm, rayCharge_apply, reducedClass]
  congr 1
  push_cast
  field_simp

/-- **The stabilized filtration on classes.** Along the ray `z = it` of Picard rank one, the
classes of the summands are the limit factors, for every `t`. -/
def stabilizedFiltration (hd : 0 < d) : StabilizedFiltrationHypotheses ClassSum where
  κ := 1 / d
  κ_pos := one_div_pos.2 (by exact_mod_cast hd)
  mass t U := sumMass (rayCharge d t) U
  factors U := U.toMultiset.map (reducedClass d)
  mass_eq U := Eventually.of_forall fun t ↦ by
    rw [coe_sumMass, Multiset.map_map]
    exact congrArg Multiset.sum (Multiset.map_congr rfl fun x _ ↦ norm_rayCharge d hd t x)
  rank U := (U.toMultiset.map fun x ↦ |(x.r : ℝ)|).sum
  torsionDegree U := (U.toMultiset.map fun x ↦ if (x.r : ℝ) = 0 then |2 * d * (x.c : ℝ)| else 0).sum
  sum_abs_rank U := by simp [Multiset.map_map, Function.comp_def, reducedClass]
  sum_abs_torsion U := by simp [Multiset.map_map, reducedClass]

end AlgebraicGeometry.K3.PicardRankOne
