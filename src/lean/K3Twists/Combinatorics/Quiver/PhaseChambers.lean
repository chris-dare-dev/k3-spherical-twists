/-
Copyright (c) 2026 Chris Dare. All rights reserved.
Released under the MIT license.
-/
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import K3Twists.Combinatorics.Quiver.WeylChambers

/-!
# The roots of a central charge with phases in a half-open interval of length one

Let `e` be a symmetric quiver with root form `rootForm e` on `ℤ^σ`, `Z : ℤ^σ → ℂ` an additive
map (a central charge) and `θ` a real number such that no root has a charge of phase `θ`
modulo one. Rotating by `e^{-iπθ}`, the charge of a root has phase in `(θ, θ + 1)` modulo two if
and only if the imaginary part `y = Im(e^{-iπθ} Z)` is positive on it
(`Complex.zero_lt_im_exp_mul_iff`), and the condition on `θ` says that `y` vanishes on no root.

In finite (ADE) type, and in affine type when the null root `δ` has phase in `(θ, θ + 1)`, the
transitivity of the Weyl group on chambers and alcoves (`Quiver.exists_stdWord_pos_of_isFiniteType`,
`Quiver.IsAffineType.exists_stdWord_pos`) gives classes `sᵢ = ω(eᵢ)` with:

* the `sᵢ` are linearly independent roots with phases in `(θ, θ + 1)`;
* a root has phase in `(θ, θ + 1)` modulo two if and only if it is a nonnegative integral
  combination of the `sᵢ`, not all coefficients zero;
* in finite type, such a root is one of the `sᵢ` or the sum of some `sᵢ` and another such root.

This is the lattice half of the description of the heart `P_τ((θ, θ + 1])` of a point `τ` of the
distinguished component of the 2-Calabi–Yau category of a Dynkin or affine Dynkin diagram: the
`sᵢ` are the classes of its simple objects. The identification of the heart itself with the image
of the standard heart under a braid group element needs Bridgeland's theorems on these categories
and is not stated here.

## Main results

* `Quiver.phaseForm`: the additive form `v ↦ Im(e^{-iπθ} Z v)`;
* `Quiver.linearIndependent_stdWord_stdRoot`: the `ω(eᵢ)` are linearly independent;
* `Quiver.exists_phaseClasses_of_isFiniteType`, `Quiver.IsAffineType.exists_phaseClasses`.
-/

open CoxeterMatrix BilinearForm Complex

namespace Complex

/-- **The phase of a rotated complex number.** For `r > 0`, the number `r e^{iπφ}` rotated by
`e^{-iπθ}` has positive imaginary part if and only if `φ` lies in `(θ, θ + 1)` modulo two. -/
theorem zero_lt_im_exp_mul_iff {r : ℝ} (hr : 0 < r) (θ φ : ℝ) :
    0 < (exp (-(Real.pi * θ : ℝ) * I) * ((r : ℂ) * exp ((Real.pi * φ : ℝ) * I))).im ↔
      ∃ k : ℤ, θ < φ + 2 * k ∧ φ + 2 * k < θ + 1 := by
  have him : (exp (-(Real.pi * θ : ℝ) * I) * ((r : ℂ) * exp ((Real.pi * φ : ℝ) * I))).im =
      r * Real.sin (Real.pi * (φ - θ)) := by
    have : exp (-(Real.pi * θ : ℝ) * I) * ((r : ℂ) * exp ((Real.pi * φ : ℝ) * I)) =
        (r : ℂ) * exp ((Real.pi * (φ - θ) : ℝ) * I) := by
      rw [mul_left_comm, ← Complex.exp_add]
      congr 2
      push_cast; ring
    rw [this, Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_im]
  rw [him, mul_pos_iff_of_pos_left hr]
  generalize hx : φ - θ = x
  constructor
  · intro hs
    set k := ⌊x / 2⌋
    set t := x - 2 * k with ht
    have ht0 : 0 ≤ t := by
      have := Int.floor_le (x / 2); rw [ht]; linarith
    have ht2 : t < 2 := by
      have := Int.lt_floor_add_one (x / 2); rw [ht]; linarith
    have hst : Real.sin (Real.pi * x) = Real.sin (Real.pi * t) := by
      rw [ht, mul_sub, show Real.pi * (2 * k) = (k : ℝ) * (2 * Real.pi) by ring,
        Real.sin_sub_int_mul_two_pi]
    rw [hst] at hs
    have ht1 : t < 1 := by
      by_contra! h1
      have : Real.sin (Real.pi * t) ≤ 0 := by
        rw [show Real.pi * t = (Real.pi * t - Real.pi) + Real.pi by ring, Real.sin_add_pi]
        exact neg_nonpos.2 (Real.sin_nonneg_of_nonneg_of_le_pi (by nlinarith [Real.pi_pos])
          (by nlinarith [Real.pi_pos]))
      linarith
    have ht0' : 0 < t := by
      rcases ht0.lt_or_eq with h | h
      · exact h
      · rw [← h, mul_zero, Real.sin_zero] at hs; exact absurd hs (lt_irrefl _)
    refine ⟨-k, ?_, ?_⟩ <;> push_cast <;> linarith
  · rintro ⟨k, h1, h2⟩
    have h1' : 0 < x + 2 * k := by linarith
    have h2' : x + 2 * k < 1 := by linarith
    rw [show Real.pi * x = Real.pi * (x + 2 * k) + ((-k : ℤ) : ℝ) * (2 * Real.pi) by
      push_cast; ring, Real.sin_add_int_mul_two_pi]
    exact Real.sin_pos_of_pos_of_lt_pi (by nlinarith [Real.pi_pos]) (by nlinarith [Real.pi_pos])

end Complex

namespace Quiver

variable {σ : Type*} [Fintype σ] [DecidableEq σ] {e : σ → σ → ℕ}

/-- The imaginary part of a central charge rotated by `e^{-iπθ}`: positive exactly on the classes
whose charge has phase in `(θ, θ + 1)` modulo two. -/
noncomputable def phaseForm (Z : (σ → ℤ) →+ ℂ) (θ : ℝ) : (σ → ℤ) →+ ℝ :=
  imAddGroupHom.comp ((AddMonoidHom.mulLeft (exp (-(Real.pi * θ : ℝ) * I))).comp Z)

omit [Fintype σ] [DecidableEq σ] in
theorem phaseForm_apply (Z : (σ → ℤ) →+ ℂ) (θ : ℝ) (v : σ → ℤ) :
    phaseForm Z θ v = (exp (-(Real.pi * θ : ℝ) * I) * Z v).im := rfl

theorem stdWord_reverse_stdWord (ω : List σ) (v : σ → ℤ) :
    stdWord e ω.reverse (stdWord e ω v) = v := by
  simp only [← reflectWord_rootForm]
  exact reflectWord_reverse_apply (fun i => rootForm_stdRoot_self e i) ω v

theorem stdWord_sub (ω : List σ) (v w : σ → ℤ) :
    stdWord e ω (v - w) = stdWord e ω v - stdWord e ω w := by
  simp only [← reflectWord_rootForm, map_sub]

/-- **The translated simple roots are linearly independent.** -/
theorem linearIndependent_stdWord_stdRoot (ω : List σ) :
    LinearIndependent ℤ fun i => stdWord e ω (stdRoot i) := by
  refine Fintype.linearIndependent_iff.2 fun g hg i => ?_
  have h0 : stdWord e ω g = 0 := by rw [stdWord_sum]; exact hg
  have : g = 0 := by
    rw [← stdWord_reverse_stdWord (e := e) ω g, h0, ← reflectWord_rootForm, map_zero]
  rw [this, Pi.zero_apply]

/-- **The classes of phase in `(θ, θ + 1)` for a word making the rotated charge positive on the
simple roots.** For a sign-coherent root form and a word `ω` with `y(ω(eᵢ)) > 0` for the form
`y = Im(e^{-iπθ} Z)`, the classes `sᵢ = ω(eᵢ)` are linearly independent roots with `y(sᵢ) > 0`,
and a root `β` has `y(β) > 0` if and only if `β = ∑ nᵢ sᵢ` with `n` a positive vector. -/
theorem phaseClasses_of_stdWord_pos (he : ∀ i j, e i j = e j i) (hsc : IsSignCoherent e)
    (Z : (σ → ℤ) →+ ℂ) (θ : ℝ) {ω : List σ}
    (hω : ∀ i, 0 < phaseForm Z θ (stdWord e ω (stdRoot i))) :
    LinearIndependent ℤ (fun i => stdWord e ω (stdRoot i)) ∧
      (∀ i, rootForm e (stdWord e ω (stdRoot i)) (stdWord e ω (stdRoot i)) = -2 ∧
        0 < phaseForm Z θ (stdWord e ω (stdRoot i))) ∧
      ∀ β : σ → ℤ, rootForm e β β = -2 →
        (0 < phaseForm Z θ β ↔
          ∃ n : σ → ℤ, IsPositiveVector n ∧ β = ∑ i, n i • stdWord e ω (stdRoot i)) := by
  refine ⟨linearIndependent_stdWord_stdRoot ω, fun i => ⟨?_, hω i⟩, fun β hβ => ?_⟩
  · rw [rootForm_stdWord he, rootForm_stdRoot_self]
  · rw [pos_iff_isPositiveVector_of_stdWord_pos he hsc _ hω hβ]
    simp only [← stdWord_sum]

/-- **Finite type: the simple classes of a generic phase.** For a root form of finite (ADE) type
and a central charge `Z` such that no root has a charge of phase `θ` modulo one, there are
linearly independent roots `s₁, …, sₙ` of phase in `(θ, θ + 1)` such that the roots of phase in
`(θ, θ + 1)` modulo two are exactly the nonnegative integral combinations `∑ nᵢ sᵢ`, `n ≠ 0`, and
each such root other than the `sᵢ` is the sum of some `sᵢ` and another such root. -/
theorem exists_phaseClasses_of_isFiniteType (he : ∀ i j, e i j = e j i) (hfin : IsFiniteType e)
    (Z : (σ → ℤ) →+ ℂ) (θ : ℝ) (hZ : ∀ β, rootForm e β β = -2 → phaseForm Z θ β ≠ 0) :
    ∃ s : σ → σ → ℤ, LinearIndependent ℤ s ∧
      (∀ i, rootForm e (s i) (s i) = -2 ∧ 0 < phaseForm Z θ (s i)) ∧
      (∀ β : σ → ℤ, rootForm e β β = -2 →
        (0 < phaseForm Z θ β ↔ ∃ n : σ → ℤ, IsPositiveVector n ∧ β = ∑ i, n i • s i)) ∧
      ∀ β : σ → ℤ, rootForm e β β = -2 → 0 < phaseForm Z θ β → (∀ i, β ≠ s i) →
        ∃ i, rootForm e (β - s i) (β - s i) = -2 ∧ 0 < phaseForm Z θ (β - s i) := by
  obtain ⟨ω, hω⟩ := exists_stdWord_pos_of_isFiniteType he hfin (phaseForm Z θ) hZ
  have hsc := hfin.isSignCoherent he
  obtain ⟨hli, hs, hiff⟩ := phaseClasses_of_stdWord_pos he hsc Z θ hω
  refine ⟨fun i => stdWord e ω (stdRoot i), hli, hs, hiff, fun β hβ hpos hne => ?_⟩
  obtain ⟨n, hn, hβn⟩ := (hiff β hβ).1 hpos
  rw [← stdWord_sum] at hβn
  subst hβn
  have hnn : rootForm e n n = -2 := by rwa [rootForm_stdWord he] at hβ
  obtain ⟨i, hpi, hni⟩ := exists_sub_stdRoot_of_isFiniteType he hfin hn hnn
    fun i h => hne i (by rw [h])
  refine ⟨i, ?_, ?_⟩
  · rw [← stdWord_sub, rootForm_stdWord he, hni]
  · rw [← stdWord_sub]
    refine (pos_iff_isPositiveVector_of_stdWord_pos he hsc _ hω
      (by rw [rootForm_stdWord he, hni])).2 ⟨_, hpi, rfl⟩

/-- **Affine type: the simple classes of a generic phase.** For a root form of affine type with
null root `δ` and a central charge `Z` such that no real root has a charge of phase `θ` modulo
one and `δ` has phase in `(θ, θ + 1)` modulo two, there are linearly independent real roots
`s₀, …, sₙ` of phase in `(θ, θ + 1)` such that the real roots of phase in `(θ, θ + 1)` modulo two
are exactly the nonnegative integral combinations `∑ nᵢ sᵢ`, `n ≠ 0`, which are real roots. If
instead `δ` has phase in `(θ + 1, θ + 2)`, the same holds with `θ + 1` in place of `θ`, and the
real roots of phase in `(θ, θ + 1)` are the negatives of those. -/
theorem IsAffineType.exists_phaseClasses {δ : σ → ℤ} (h : IsAffineType e δ)
    (he : ∀ i j, e i j = e j i) (Z : (σ → ℤ) →+ ℂ) (θ : ℝ) (hδ : 0 < phaseForm Z θ δ)
    (hZ : ∀ β, rootForm e β β = -2 → phaseForm Z θ β ≠ 0) :
    ∃ s : σ → σ → ℤ, LinearIndependent ℤ s ∧
      (∀ i, rootForm e (s i) (s i) = -2 ∧ 0 < phaseForm Z θ (s i)) ∧
      ∀ β : σ → ℤ, rootForm e β β = -2 →
        (0 < phaseForm Z θ β ↔ ∃ n : σ → ℤ, IsPositiveVector n ∧ β = ∑ i, n i • s i) := by
  obtain ⟨ω, hω⟩ := h.exists_stdWord_pos he (phaseForm Z θ) hδ hZ
  exact ⟨_, phaseClasses_of_stdWord_pos he (h.isSignCoherent he) Z θ hω⟩

end Quiver
