/-
Copyright (c) 2026 Chris Dare. All rights reserved.
Released under the MIT license.
-/
import K3Twists.LinearAlgebra.Lattice.PlainCharge
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Topology.Baire.CompleteMetrizable
import Mathlib.Topology.Baire.Lemmas

/-!
# Plain charges are dense

A charge on the lattice `ℤ^ι`, `ι` finite, is its vector of values `z : ι → ℂ` on the standard
basis (`AddMonoidHom.piCharge`); these are also the `ℝ`-linear maps `ℝ^ι → ℂ`, the local
coordinates of the charge map on a space of stability conditions. The charge is plain
(`AddMonoidHom.IsPlain`) if it sends no three linearly independent vectors into one real line.

* `AddMonoidHom.isPlain_piCharge_mem_residual`: **the plain charges form a residual set**: they
  contain the intersection, over the countably many pairs `a, b` of linearly independent vectors,
  of the open dense sets where `Z(a)` and `Z(b)` are not on one real line.
* `AddMonoidHom.dense_isPlain_piCharge`: so, by Baire's theorem, they are dense, and
  `AddMonoidHom.isMeagre_not_isPlain_piCharge`: the charges that are not plain form a meagre
  set, contained in a countable union of closed nowhere dense sets
  (`isMeagre_iff_countable_union_isNowhereDense`).

The set where `Z(a)` and `Z(b)` lie on one real line has empty interior because the function
`F(z) = Im(Z(a) · conj Z(b))` is a real quadratic form in `z` that is not locally zero: with
`w` chosen so that `W(a) = 1` and `W(b) = i`, which a nonzero `2 × 2` minor of `a, b` allows,
`F(z + tw) + F(z - tw) = 2F(z) - 2t²`.

Only density is stated. That a path of stability conditions can be moved, with its endpoints
fixed, to a polygon that is plain except at its endpoints is a measure argument on segments and
is not formalized.

## Tags

central charge, plain stability condition, residual set, Baire category, dense
-/

open Filter Topology

variable {ι : Type*} [Fintype ι]

namespace AddMonoidHom

/-- The charge on `ℤ^ι` with values `z i` on the standard basis vectors: `a ↦ ∑ aᵢ zᵢ`. -/
def piCharge (z : ι → ℂ) : (ι → ℤ) →+ ℂ where
  toFun a := ∑ i, (a i : ℂ) * z i
  map_zero' := by simp
  map_add' a b := by simp [add_mul, Finset.sum_add_distrib]

theorem piCharge_apply (z : ι → ℂ) (a : ι → ℤ) : piCharge z a = ∑ i, (a i : ℂ) * z i := rfl

theorem piCharge_add_smul (z w : ι → ℂ) (t : ℝ) (a : ι → ℤ) :
    piCharge (z + t • w) a = piCharge z a + t * piCharge w a := by
  simp only [piCharge_apply, Pi.add_apply, Pi.smul_apply, Complex.real_smul, mul_add,
    Finset.sum_add_distrib, Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun i _ => by ring

theorem continuous_piCharge (a : ι → ℤ) : Continuous fun z : ι → ℂ => piCharge z a := by
  simp only [piCharge_apply]
  fun_prop

/-- The cross term `Im(Z(a) · conj Z(b))`: it vanishes exactly when `Z(a)` and `Z(b)` lie on one
real line through the origin. -/
def crossIm (a b : ι → ℤ) (z : ι → ℂ) : ℝ :=
  (piCharge z a * (starRingEnd ℂ) (piCharge z b)).im

theorem continuous_crossIm (a b : ι → ℤ) : Continuous (crossIm a b) := by
  unfold crossIm
  have := continuous_piCharge (ι := ι) a
  have := continuous_piCharge (ι := ι) b
  fun_prop

/-- Two linearly independent integer vectors have a nonzero `2 × 2` minor. -/
theorem exists_minor_ne_zero {a b : ι → ℤ} (h : LinearIndependent ℤ ![a, b]) :
    ∃ p q, a p * b q - a q * b p ≠ 0 := by
  by_contra hne
  push Not at hne
  have ha : a ≠ 0 := fun ha => h.ne_zero 0 (by simpa using ha)
  obtain ⟨p, hp⟩ := Function.ne_iff.1 ha
  have hrel : (-b p) • a + a p • b = 0 := by
    funext q
    have := hne p q
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
    linarith
  exact hp (LinearIndependent.pair_iff.1 h _ _ hrel).2

/-- For linearly independent `a, b` there is `w` with `W(a) = 1` and `W(b) = i`. -/
theorem exists_piCharge_eq {a b : ι → ℤ} (h : LinearIndependent ℤ ![a, b]) :
    ∃ w : ι → ℂ, piCharge w a = 1 ∧ piCharge w b = Complex.I := by
  classical
  obtain ⟨p, q, hΔ⟩ := exists_minor_ne_zero h
  have hpq : p ≠ q := by
    rintro rfl
    exact hΔ (by ring)
  have hΔ' : ((a p * b q - a q * b p : ℤ) : ℂ) ≠ 0 := by exact_mod_cast hΔ
  push_cast at hΔ'
  have hinv := mul_inv_cancel₀ hΔ'
  refine ⟨Pi.single p ((b q - a q * Complex.I) / (a p * b q - a q * b p)) +
    Pi.single q ((-b p + a p * Complex.I) / (a p * b q - a q * b p)), ?_, ?_⟩ <;>
  · simp only [piCharge_apply, Pi.add_apply, Pi.single_apply, mul_add, mul_ite, mul_zero,
      Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true, div_eq_mul_inv]
    first
    | linear_combination hinv
    | linear_combination Complex.I * hinv

/-- `F(z + tw) + F(z - tw) = 2F(z) - 2t²` when `W(a) = 1` and `W(b) = i`. -/
theorem crossIm_add_crossIm {a b : ι → ℤ} {w : ι → ℂ} (hwa : piCharge w a = 1)
    (hwb : piCharge w b = Complex.I) (z : ι → ℂ) (t : ℝ) :
    crossIm a b (z + t • w) + crossIm a b (z + (-t) • w) = 2 * crossIm a b z - 2 * t ^ 2 := by
  simp only [crossIm, piCharge_add_smul, hwa, hwb, Complex.mul_im, Complex.conj_re,
    Complex.conj_im, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, Complex.one_re, Complex.one_im, Complex.I_re, Complex.I_im,
    Complex.ofReal_neg, Complex.neg_re, Complex.neg_im]
  ring

/-- **The cross term of two independent vectors is not locally zero**: the set where `Z(a)` and
`Z(b)` are not on one real line is dense. -/
theorem dense_crossIm_ne_zero {a b : ι → ℤ} (h : LinearIndependent ℤ ![a, b]) :
    Dense {z : ι → ℂ | crossIm a b z ≠ 0} := by
  obtain ⟨w, hwa, hwb⟩ := exists_piCharge_eq h
  have hset : {z : ι → ℂ | crossIm a b z ≠ 0} = {z | crossIm a b z = 0}ᶜ := rfl
  rw [hset, ← interior_eq_empty_iff_dense_compl, Set.eq_empty_iff_forall_notMem]
  intro z hz
  have hcont : Continuous fun t : ℝ => z + t • w := by fun_prop
  have hnhds : (fun t : ℝ => z + t • w) ⁻¹' interior {z | crossIm a b z = 0} ∈ 𝓝 (0 : ℝ) :=
    hcont.continuousAt.preimage_mem_nhds (by simpa using isOpen_interior.mem_nhds hz)
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 hnhds
  have hin : ∀ t : ℝ, |t| < ε → crossIm a b (z + t • w) = 0 := fun t ht => by
    exact interior_subset (hball (by simpa [Real.dist_eq] using ht))
  have h0 := hin 0 (by simpa using hε)
  have h1 := hin (ε / 2) (by rw [abs_of_pos (by positivity)]; linarith)
  have h2 := hin (-(ε / 2)) (by rw [abs_neg, abs_of_pos (by positivity)]; linarith)
  have := crossIm_add_crossIm hwa hwb z (ε / 2)
  simp only [zero_smul, add_zero] at h0
  rw [h1, h2, h0] at this
  nlinarith

/-- A charge that is not plain has two independent vectors with charges on one real line. -/
theorem exists_crossIm_eq_zero {z : ι → ℂ} (hz : ¬(piCharge z).IsPlain) :
    ∃ a b : ι → ℤ, LinearIndependent ℤ ![a, b] ∧ crossIm a b z = 0 := by
  simp only [IsPlain, not_forall, not_not] at hz
  obtain ⟨s, u, hsu, hli⟩ := hz
  refine ⟨s 0, s 1, ?_, ?_⟩
  · have := hli.comp ![0, 1] (by decide)
    convert this using 1
    ext i
    fin_cases i <;> rfl
  · obtain ⟨r₀, h₀⟩ := hsu 0
    obtain ⟨r₁, h₁⟩ := hsu 1
    simp only [crossIm, h₀, h₁, map_mul, Complex.conj_ofReal]
    have : (r₀ : ℂ) * u * ((r₁ : ℂ) * (starRingEnd ℂ) u) =
        ((r₀ * r₁ * Complex.normSq u : ℝ) : ℂ) := by
      rw [Complex.ofReal_mul, Complex.ofReal_mul, Complex.normSq_eq_conj_mul_self]
      ring
    rw [this, Complex.ofReal_im]

/-- **The plain charges on `ℤ^ι` form a residual set.** -/
theorem isPlain_piCharge_mem_residual :
    {z : ι → ℂ | (piCharge z).IsPlain} ∈ residual (ι → ℂ) := by
  let P := {ab : (ι → ℤ) × (ι → ℤ) // LinearIndependent ℤ ![ab.1, ab.2]}
  have hmem : (⋂ ab : P, {z : ι → ℂ | crossIm ab.1.1 ab.1.2 z ≠ 0}) ∈ residual (ι → ℂ) :=
    countable_iInter_mem.2 fun ab =>
      residual_of_dense_open (isOpen_ne_fun (continuous_crossIm _ _) continuous_const)
        (dense_crossIm_ne_zero ab.2)
  refine mem_of_superset hmem fun z hz => ?_
  by_contra hnp
  obtain ⟨a, b, hab, h0⟩ := exists_crossIm_eq_zero hnp
  exact Set.mem_iInter.1 hz ⟨(a, b), hab⟩ h0

/-- **The plain charges on `ℤ^ι` are dense** (Baire). -/
theorem dense_isPlain_piCharge : Dense {z : ι → ℂ | (piCharge z).IsPlain} :=
  dense_of_mem_residual isPlain_piCharge_mem_residual

/-- **The charges that are not plain form a meagre set**: a countable union of nowhere dense
sets, which can be taken closed. -/
theorem isMeagre_not_isPlain_piCharge : IsMeagre {z : ι → ℂ | ¬(piCharge z).IsPlain} := by
  rw [IsMeagre]
  convert isPlain_piCharge_mem_residual (ι := ι) using 1
  ext z
  simp

end AddMonoidHom
