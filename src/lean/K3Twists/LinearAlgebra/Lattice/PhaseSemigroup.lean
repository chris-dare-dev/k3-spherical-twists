/-
Copyright (c) 2026 Chris Dare. All rights reserved.
Released under the MIT license.
-/
import K3Twists.LinearAlgebra.Lattice.Arrangement.Projection
import DerivedAlgGeo.LinearAlgebra.Lattice.Arithmetic.TorsionFree
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# The phase semigroup of a lattice with a charge

Let `Λ` be a lattice with a symmetric form `B` and an additive charge `Z : Λ → ℂ`. For a phase
`φ`, the **generators of the phase** are the classes of square at least `-2` whose charge lies on
the open ray `ℝ_{>0} e^{iπφ}` (`phaseGen`), and the **phase semigroup** is their additive
closure. A class is **decomposable** if it is a sum of two elements of the closure
(`IsDecomposable`). For a K3 surface, `Λ` the Mukai lattice and `Z` the central charge of a
stability condition, the phase semigroup is the set of classes of nonzero semistable objects of
phase `φ`, and a root carries a stable object exactly when it is indecomposable (the categorical
statement is `CategoryTheory/Triangulated/StabilityCondition/PhaseSemigroup.lean`).

## The cone

Everything here rests on the geometry of the hyperplane of classes whose charge lies on the line
`ℝ e^{iπφ}`. When `Z = B(Ω₁, ·) + i B(Ω₂, ·)` for a positive plane `(Ω₁, Ω₂)` of a real form of
signature `(2, n)`, that hyperplane has signature `(1, n)`, the rotated real part
`ℓ = Re(e^{-iπφ} Z)` is the pairing with a vector of positive square, and the classes of
nonnegative square and positive `ℓ` form a forward cone. `PhaseCone` collects the four facts the
arguments use; `PhaseCone.of_period` proves them from such a real model:

* two classes of the forward cone pair nonnegatively (the reverse Cauchy–Schwarz inequality),
  and they pair to zero only when they are rationally proportional;
* a class of nonnegative square and zero charge is in the radical;
* no root has charge zero (the period is off the root hyperplanes).

## Isotropic classes

* `not_isDecomposable_iff_forall_root_pos`: **a primitive isotropic class `v` of the phase is
  indecomposable iff `B(v, δ) > 0` for every root `δ` of the phase.** If `B(v, δ) = -m < 0` then
  `v = mδ + s_δ(v)` with `s_δ(v)` isotropic in the forward cone; if `B(v, δ) = 0` then
  `v = (δ - kv) + ((k + 1)v - δ)` is a sum of two roots of the phase for `k = ⌊ℓ(δ)/ℓ(v)⌋`.
  Conversely in a decomposition `B(v, ·)` is nonnegative on every summand and positive on
  roots, so every summand is a positive multiple of `v`.
* `not_isDecomposable_of_near`: **near a period with one vanishing root `±δ`, the root `δ` is
  indecomposable** once its charge is small: by the punctured support bound every other generator
  of its phase has charge bounded below.
* `pairing_pos_of_mem_closure`: **it is enough to test on the roots of a generating set.** If
  `B(v, ·) > 0` on the roots of a set `S` of generators, then `B(v, x) > 0` for every class of
  negative square in the closure of `S`; the elements of nonnegative square of the forward cone
  only add up to classes of nonnegative square.
-/

noncomputable section

open Complex

namespace PhaseSemigroup

variable {Λ : Type*} [AddCommGroup Λ]

/-! ### Rays and generators -/

/-- The unit vector `e^{iπφ}` of the ray of phase `φ`. -/
def phaseRay (φ : ℝ) : ℂ := exp (((Real.pi * φ : ℝ) : ℂ) * I)

/-- The charge of `γ` lies on the open ray of phase `φ`: `Z(γ) = t e^{iπφ}` with `t > 0`. -/
def OnRay (Z : Λ →+ ℂ) (φ : ℝ) (γ : Λ) : Prop :=
  ∃ t : ℝ, 0 < t ∧ Z γ = t * phaseRay φ

/-- **The generators of the phase `φ`**: the classes of square at least `-2` whose charge lies
on the open ray of phase `φ`. -/
def phaseGen (B : LinearMap.BilinForm ℤ Λ) (Z : Λ →+ ℂ) (φ : ℝ) : Set Λ :=
  {γ | -2 ≤ B γ γ ∧ OnRay Z φ γ}

/-- `x` is **decomposable** in the additive closure of `S`: it is a sum of two elements of the
closure. -/
def IsDecomposable (S : Set Λ) (x : Λ) : Prop :=
  ∃ a ∈ AddSubsemigroup.closure S, ∃ b ∈ AddSubsemigroup.closure S, x = a + b

/-- The rotated charge `e^{-iπφ} Z`. -/
def rotCharge (Z : Λ →+ ℂ) (φ : ℝ) : Λ →+ ℂ :=
  (AddMonoidHom.mulLeft (exp (-(((Real.pi * φ : ℝ) : ℂ) * I)))).comp Z

/-- `ℓ = Re(e^{-iπφ} Z)`, the coordinate along the ray. -/
def ell (Z : Λ →+ ℂ) (φ : ℝ) (x : Λ) : ℝ := (rotCharge Z φ x).re

/-- `Im(e^{-iπφ} Z)`: it vanishes on the classes whose charge lies on the line of phase `φ`. -/
def lineIm (Z : Λ →+ ℂ) (φ : ℝ) (x : Λ) : ℝ := (rotCharge Z φ x).im

variable {Z : Λ →+ ℂ} {φ : ℝ}

lemma rotCharge_apply (x : Λ) :
    rotCharge Z φ x = exp (-(((Real.pi * φ : ℝ) : ℂ) * I)) * Z x := rfl

lemma ell_add (x y : Λ) : ell Z φ (x + y) = ell Z φ x + ell Z φ y := by
  simp [ell, map_add]

lemma lineIm_add (x y : Λ) : lineIm Z φ (x + y) = lineIm Z φ x + lineIm Z φ y := by
  simp [lineIm, map_add]

lemma ell_zsmul (n : ℤ) (x : Λ) : ell Z φ (n • x) = n * ell Z φ x := by
  simp [ell, map_zsmul]

lemma lineIm_zsmul (n : ℤ) (x : Λ) : lineIm Z φ (n • x) = n * lineIm Z φ x := by
  simp [lineIm, map_zsmul]

lemma ell_neg (x : Λ) : ell Z φ (-x) = -ell Z φ x := by simp [ell]

lemma lineIm_neg (x : Λ) : lineIm Z φ (-x) = -lineIm Z φ x := by simp [lineIm]

lemma ell_sub (x y : Λ) : ell Z φ (x - y) = ell Z φ x - ell Z φ y := by
  simp [ell, map_sub]

lemma lineIm_sub (x y : Λ) : lineIm Z φ (x - y) = lineIm Z φ x - lineIm Z φ y := by
  simp [lineIm, map_sub]

lemma exp_neg_mul_phaseRay : exp (-(((Real.pi * φ : ℝ) : ℂ) * I)) * phaseRay φ = 1 := by
  rw [phaseRay, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero]

/-- On the ray means on the line with positive `ℓ`. -/
theorem onRay_iff (x : Λ) : OnRay Z φ x ↔ lineIm Z φ x = 0 ∧ 0 < ell Z φ x := by
  have hu : exp (((Real.pi * φ : ℝ) : ℂ) * I) * exp (-(((Real.pi * φ : ℝ) : ℂ) * I)) = 1 := by
    rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
  constructor
  · rintro ⟨t, ht, hZ⟩
    have : rotCharge Z φ x = t := by
      rw [rotCharge_apply, hZ, mul_left_comm, exp_neg_mul_phaseRay, mul_one]
    simp [lineIm, ell, this, ht]
  · rintro ⟨h0, hpos⟩
    refine ⟨ell Z φ x, hpos, ?_⟩
    have hrot : rotCharge Z φ x = (ell Z φ x : ℂ) := Complex.ext (by simp [ell]) (by simpa)
    rw [rotCharge_apply] at hrot
    calc Z x = exp (((Real.pi * φ : ℝ) : ℂ) * I) *
          (exp (-(((Real.pi * φ : ℝ) : ℂ) * I)) * Z x) := by rw [← mul_assoc, hu, one_mul]
      _ = ell Z φ x * phaseRay φ := by rw [hrot, phaseRay, mul_comm]

/-- On the line with zero `ℓ` means charge zero. -/
lemma eq_zero_of_lineIm_ell {x : Λ} (h0 : lineIm Z φ x = 0) (h1 : ell Z φ x = 0) : Z x = 0 := by
  have : rotCharge Z φ x = 0 := Complex.ext (by simpa [ell] using h1) (by simpa [lineIm] using h0)
  rw [rotCharge_apply] at this
  exact (mul_eq_zero.mp this).resolve_left (Complex.exp_ne_zero _)

lemma OnRay.add {x y : Λ} (hx : OnRay Z φ x) (hy : OnRay Z φ y) : OnRay Z φ (x + y) := by
  rw [onRay_iff] at hx hy ⊢
  rw [ell_add, lineIm_add]
  exact ⟨by linarith [hx.1, hy.1], by linarith [hx.2, hy.2]⟩

lemma OnRay.ne_zero {x : Λ} (hx : OnRay Z φ x) : Z x ≠ 0 := by
  obtain ⟨t, ht, hZ⟩ := hx
  rw [hZ, phaseRay]
  exact mul_ne_zero (by exact_mod_cast ht.ne') (Complex.exp_ne_zero _)

variable {B : LinearMap.BilinForm ℤ Λ}

/-- Every element of the phase semigroup has its charge on the ray. -/
theorem onRay_of_mem_closure {S : Set Λ} (hS : ∀ x ∈ S, OnRay Z φ x) {x : Λ}
    (hx : x ∈ AddSubsemigroup.closure S) : OnRay Z φ x := by
  induction hx using AddSubsemigroup.closure_induction with
  | mem y hy => exact hS y hy
  | add y z _ _ hy hz => exact hy.add hz

/-- The generators lie on the ray. -/
lemma onRay_of_mem_phaseGen {x : Λ} (hx : x ∈ phaseGen B Z φ) : OnRay Z φ x := hx.2

/-- No two elements of the phase semigroup add up to zero. -/
lemma add_ne_zero_of_mem_closure {S : Set Λ} (hS : ∀ x ∈ S, OnRay Z φ x) {x y : Λ}
    (hx : x ∈ AddSubsemigroup.closure S) (hy : y ∈ AddSubsemigroup.closure S) : x + y ≠ 0 := by
  intro h0
  have := ((onRay_of_mem_closure hS hx).add (onRay_of_mem_closure hS hy)).ne_zero
  rw [h0, map_zero] at this
  exact this rfl

/-- Positive multiples of an element of the closure are in the closure. -/
lemma nsmul_mem_closure {S : Set Λ} {x : Λ} (hx : x ∈ AddSubsemigroup.closure S) :
    ∀ n : ℕ, 0 < n → n • x ∈ AddSubsemigroup.closure S := by
  intro n hn
  induction n with
  | zero => exact absurd hn (lt_irrefl 0)
  | succ n ih =>
    rcases Nat.eq_zero_or_pos n with rfl | hn'
    · simpa using hx
    · rw [succ_nsmul]
      exact add_mem (ih hn') hx

/-! ### The cone -/

/-- **The cone facts of the hyperplane of a phase.** Here `OnRay` is the forward half of that
hyperplane; `PhaseCone.of_period` proves these facts from a real model of signature `(2, n)`. -/
structure PhaseCone (B : LinearMap.BilinForm ℤ Λ) (Z : Λ →+ ℂ) (φ : ℝ) : Prop where
  /-- `B` is symmetric. -/
  symm : ∀ x y, B x y = B y x
  /-- Two classes of the forward cone pair nonnegatively. -/
  nonneg : ∀ a b, OnRay Z φ a → OnRay Z φ b → 0 ≤ B a a → 0 ≤ B b b → 0 ≤ B a b
  /-- They pair to zero only when rationally proportional. -/
  proportional : ∀ a b, OnRay Z φ a → OnRay Z φ b → 0 ≤ B a a → 0 ≤ B b b → B a b = 0 →
    ∃ m n : ℤ, 0 < m ∧ 0 < n ∧ m • a = n • b
  /-- A class of nonnegative square and zero charge is in the radical. -/
  radical : ∀ w, Z w = 0 → 0 ≤ B w w → ∀ x, B w x = 0
  /-- No root has charge zero. -/
  support : ∀ δ, B δ δ = -2 → Z δ ≠ 0

namespace PhaseCone

variable (hC : PhaseCone B Z φ)
include hC

/-- **The forward cone is detected by the pairing.** A class `w` on the line of the phase with
`B(w, w) ≥ 0` and `B(a, w) > 0` for a class `a` of the forward cone is in the forward cone. -/
theorem onRay_of_pairing_pos {a w : Λ} (ha : OnRay Z φ a) (haa : 0 ≤ B a a)
    (hw : lineIm Z φ w = 0) (hww : 0 ≤ B w w) (hpos : 0 < B a w) : OnRay Z φ w := by
  rw [onRay_iff]
  refine ⟨hw, ?_⟩
  rcases lt_trichotomy (ell Z φ w) 0 with hneg | hzero | hpos'
  · exfalso
    have hw' : OnRay Z φ (-w) := by
      rw [onRay_iff, lineIm_neg, ell_neg]; exact ⟨by rw [hw, neg_zero], by linarith⟩
    have := hC.nonneg a (-w) ha hw' haa (by simpa using hww)
    simp at this
    linarith
  · exfalso
    have hZ := eq_zero_of_lineIm_ell hw hzero
    have := hC.radical w hZ hww a
    rw [hC.symm] at this
    linarith
  · exact hpos'

/-- A class of the forward cone pairing to zero with a primitive class `v` of the forward cone is
a positive multiple of `v`, in a torsion-free lattice. -/
theorem eq_nsmul_of_pairing_eq_zero [NoZeroSMulDivisors ℤ Λ] {v g : Λ} (hv : OnRay Z φ v)
    (hvv : 0 ≤ B v v) (hprim : ∀ (n : ℤ) (w : Λ), v = n • w → n = 1 ∨ n = -1)
    (hg : OnRay Z φ g) (hgg : 0 ≤ B g g) (h0 : B v g = 0) :
    ∃ k : ℕ, 0 < k ∧ g = k • v := by
  obtain ⟨m, n, hm, hn, hmn⟩ := hC.proportional g v hg hv hgg hvv (by rw [hC.symm]; exact h0)
  -- divide by the gcd
  obtain ⟨e, m', n', he, hcop, hm', hn'⟩ :=
    Int.exists_gcd_one' (Int.gcd_pos_of_ne_zero_left n hm.ne')
  have he' : (0 : ℤ) < e := by exact_mod_cast he
  have hm'pos : 0 < m' := by rw [hm'] at hm; exact pos_of_mul_pos_left hm he'.le
  have hn'pos : 0 < n' := by rw [hn'] at hn; exact pos_of_mul_pos_left hn he'.le
  have hred : m' • g = n' • v := by
    apply IntegralLattice.zsmul_left_cancel (n := (e : ℤ)) he'.ne'
    rw [smul_smul, smul_smul, mul_comm, ← hm', mul_comm, ← hn', hmn]
  -- Bezout makes `v` a multiple of `m'`
  obtain ⟨x, y, hxy⟩ := Int.isCoprime_iff_gcd_eq_one.mpr hcop
  have hv' : v = m' • (x • v + y • g) := by
    calc v = (x * m' + y * n') • v := by rw [hxy, one_smul]
      _ = x • (m' • v) + y • (n' • v) := by rw [add_smul, mul_smul, mul_smul]
      _ = x • (m' • v) + y • (m' • g) := by rw [hred]
      _ = m' • (x • v + y • g) := by rw [smul_add, smul_comm m' x, smul_comm m' y]
  have hm1 : m' = 1 := by
    rcases hprim m' _ hv' with h | h
    · exact h
    · omega
  rw [hm1, one_smul] at hred
  refine ⟨n'.toNat, by omega, ?_⟩
  rw [hred, ← natCast_zsmul, Int.toNat_of_nonneg hn'pos.le]

/-- **The lattice half of "it is enough to test on spheres".** Let `v` be a class of the forward
cone of nonnegative square and `S` a set of generators on the ray. If `B(v, δ) > 0` for every
root `δ ∈ S` and `S` has no other elements of negative square, then `B(v, x) > 0` for every
element `x` of negative square of the closure of `S`; and `B(v, ·) ≥ 0` on the whole closure. -/
theorem pairing_pos_of_mem_closure {v : Λ} (hv : OnRay Z φ v) (hvv : 0 ≤ B v v) {S : Set Λ}
    (hS : ∀ g ∈ S, OnRay Z φ g) (hroot : ∀ g ∈ S, B g g < 0 → 0 < B v g) {x : Λ}
    (hx : x ∈ AddSubsemigroup.closure S) :
    0 ≤ B v x ∧ (B x x < 0 → 0 < B v x) := by
  suffices h : 0 ≤ B v x ∧ (0 ≤ B x x ∨ 0 < B v x) by
    refine ⟨h.1, fun hneg => ?_⟩
    rcases h.2 with h' | h'
    · exact absurd h' (not_le.mpr hneg)
    · exact h'
  induction hx using AddSubsemigroup.closure_induction with
  | mem g hg =>
    by_cases hgg : 0 ≤ B g g
    · exact ⟨hC.nonneg v g hv (hS g hg) hvv hgg, Or.inl hgg⟩
    · have := hroot g hg (not_le.mp hgg)
      exact ⟨this.le, Or.inr this⟩
  | add y z hy hz ihy ihz =>
    have hsum : B v (y + z) = B v y + B v z := by simp
    refine ⟨by rw [hsum]; linarith [ihy.1, ihz.1], ?_⟩
    rcases ihy.2 with hy' | hy'
    · rcases ihz.2 with hz' | hz'
      · left
        have hyz := hC.nonneg y z (onRay_of_mem_closure hS hy) (onRay_of_mem_closure hS hz)
          hy' hz'
        have : B (y + z) (y + z) = B y y + 2 * B y z + B z z := by
          simp only [map_add, LinearMap.add_apply, hC.symm z y]; ring
        rw [this]; linarith
      · right; rw [hsum]; linarith [ihy.1]
    · right; rw [hsum]; linarith [ihz.1]

/-- The nonstrict form: if `B(v, ·) ≥ 0` on the elements of negative square of a set `S` of
generators on the ray, then `B(v, ·) ≥ 0` on the closure of `S`. -/
theorem pairing_nonneg_of_mem_closure {v : Λ} (hv : OnRay Z φ v) (hvv : 0 ≤ B v v) {S : Set Λ}
    (hS : ∀ g ∈ S, OnRay Z φ g) (hroot : ∀ g ∈ S, B g g < 0 → 0 ≤ B v g) {x : Λ}
    (hx : x ∈ AddSubsemigroup.closure S) : 0 ≤ B v x := by
  induction hx using AddSubsemigroup.closure_induction with
  | mem g hg =>
    by_cases hgg : 0 ≤ B g g
    · exact hC.nonneg v g hv (hS g hg) hvv hgg
    · exact hroot g hg (not_le.mp hgg)
  | add y z _ _ ihy ihz => simp only [map_add]; linarith

/-- **The lattice criterion for an isotropic class.** For a primitive isotropic class `v` of the
phase, in a torsion-free even lattice: `v` is not a sum of two elements of the phase semigroup iff
`B(v, δ) > 0` for every root `δ` of the phase. -/
theorem not_isDecomposable_iff_forall_root_pos [NoZeroSMulDivisors ℤ Λ] {v : Λ}
    (hv : v ∈ phaseGen B Z φ) (hvv : B v v = 0)
    (hprim : ∀ (n : ℤ) (w : Λ), v = n • w → n = 1 ∨ n = -1) (heven : ∀ x, Even (B x x)) :
    ¬IsDecomposable (phaseGen B Z φ) v ↔
      ∀ δ ∈ phaseGen B Z φ, B δ δ = -2 → 0 < B v δ := by
  have hvr : OnRay Z φ v := hv.2
  have hS : ∀ g ∈ phaseGen B Z φ, OnRay Z φ g := fun g hg => hg.2
  have hvr' := (onRay_iff v).mp hvr
  constructor
  · -- (2) ⇒ (3)
    intro hind δ hδ hδδ
    by_contra hle
    push Not at hle
    apply hind
    have hδr := (onRay_iff δ).mp hδ.2
    rcases hle.lt_or_eq with hneg | hzero
    · -- `v = mδ + s_δ(v)` with `m = -B(v, δ) > 0`
      set m := -B v δ with hm
      have hmpos : 0 < m := by omega
      set s := v - m • δ
      have hss : B s s = 0 := by
        simp only [s, map_sub, map_zsmul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul,
          hvv, hδδ, hC.symm δ v]
        rw [hm]; ring
      have hsv : B v s = m ^ 2 := by
        simp only [s, map_sub, map_zsmul, smul_eq_mul, hvv]
        rw [hm]; ring
      have hsline : lineIm Z φ s = 0 := by
        simp only [s, lineIm_sub, lineIm_zsmul, hvr'.1, hδr.1]; ring
      have hsray : OnRay Z φ s :=
        hC.onRay_of_pairing_pos hvr (by rw [hvv]) hsline (by rw [hss]) (by rw [hsv]; positivity)
      refine ⟨m • δ, ?_, s, AddSubsemigroup.subset_closure ⟨by rw [hss]; norm_num, hsray⟩,
        by simp [s]⟩
      have := nsmul_mem_closure (AddSubsemigroup.subset_closure hδ) m.toNat (by omega)
      rwa [← natCast_zsmul, Int.toNat_of_nonneg hmpos.le] at this
    · -- `v = (δ - kv) + ((k + 1)v - δ)`, two roots of the phase
      have hvδ : B v δ = 0 := hzero
      have hroot : ∀ k : ℤ, B (δ - k • v) (δ - k • v) = -2 := by
        intro k
        simp only [map_sub, map_zsmul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul,
          hvv, hδδ, hvδ, hC.symm δ v]
        ring
      have hroot' : ∀ k : ℤ, B ((k + 1) • v - δ) ((k + 1) • v - δ) = -2 := by
        intro k
        have : (k + 1) • v - δ = -(δ - (k + 1) • v) := by abel
        rw [this]
        simp only [map_neg, LinearMap.neg_apply, neg_neg]
        exact hroot _
      set k : ℤ := ⌊ell Z φ δ / ell Z φ v⌋
      have hℓv := hvr'.2
      have hfl := Int.floor_le (ell Z φ δ / ell Z φ v)
      have hfl' := Int.lt_floor_add_one (ell Z φ δ / ell Z φ v)
      have e1 : ell Z φ (δ - k • v) = ell Z φ δ - k * ell Z φ v := by
        rw [ell_sub, ell_zsmul]
      have h1 : 0 ≤ ell Z φ (δ - k • v) := by
        rw [e1]
        have := (le_div_iff₀ hℓv).mp hfl
        linarith
      have h1' : ell Z φ (δ - k • v) < ell Z φ v := by
        rw [e1]
        have := (div_lt_iff₀ hℓv).mp hfl'
        linarith
      have hline1 : lineIm Z φ (δ - k • v) = 0 := by
        rw [lineIm_sub, lineIm_zsmul, hδr.1, hvr'.1]; ring
      have h1pos : 0 < ell Z φ (δ - k • v) := by
        rcases h1.lt_or_eq with h | h
        · exact h
        · exact absurd (eq_zero_of_lineIm_ell hline1 h.symm) (hC.support _ (hroot k))
      have hg1 : δ - k • v ∈ phaseGen B Z φ :=
        ⟨by rw [hroot k], (onRay_iff _).mpr ⟨hline1, h1pos⟩⟩
      have hg2 : (k + 1) • v - δ ∈ phaseGen B Z φ := by
        refine ⟨by rw [hroot' k], (onRay_iff _).mpr ⟨?_, ?_⟩⟩
        · rw [lineIm_sub, lineIm_zsmul, hδr.1, hvr'.1]; ring
        · have : ell Z φ ((k + 1) • v - δ) = ell Z φ v - ell Z φ (δ - k • v) := by
            rw [ell_sub, ell_zsmul, e1]; push_cast; ring
          rw [this]; linarith
      exact ⟨_, AddSubsemigroup.subset_closure hg1, _, AddSubsemigroup.subset_closure hg2,
        by rw [add_smul, one_smul]; abel⟩
  · -- (3) ⇒ (2)
    intro hpos
    rintro ⟨a, ha, b, hb, hab⟩
    -- on the closure, `B(v, ·) ≥ 0`, with equality only on positive multiples of `v`
    have key : ∀ x ∈ AddSubsemigroup.closure (phaseGen B Z φ),
        0 ≤ B v x ∧ (B v x = 0 → ∃ k : ℕ, 0 < k ∧ x = k • v) := by
      intro x hx
      induction hx using AddSubsemigroup.closure_induction with
      | mem g hg =>
        by_cases hgg : 0 ≤ B g g
        · refine ⟨hC.nonneg v g hvr hg.2 (by rw [hvv]) hgg, fun h0 => ?_⟩
          exact hC.eq_nsmul_of_pairing_eq_zero hvr (by rw [hvv]) hprim hg.2 hgg h0
        · -- a root
          have h2 : -2 ≤ B g g := hg.1
          obtain ⟨r, hr⟩ := heven g
          have hgg' : B g g = -2 := by omega
          have := hpos g hg hgg'
          exact ⟨this.le, fun h0 => absurd h0 this.ne'⟩
      | add y z _ _ ihy ihz =>
        have hsum : B v (y + z) = B v y + B v z := by simp
        refine ⟨by rw [hsum]; linarith [ihy.1, ihz.1], fun h0 => ?_⟩
        rw [hsum] at h0
        obtain ⟨k, hk, rfl⟩ := ihy.2 (by linarith [ihy.1, ihz.1])
        obtain ⟨l, hl, rfl⟩ := ihz.2 (by linarith [ihy.1, ihz.1])
        exact ⟨k + l, by omega, by rw [add_nsmul]⟩
    have hsum : B v a + B v b = 0 := by
      have : B v (a + b) = B v v := by rw [← hab]
      simpa [hvv] using this
    have ka := key a ha
    have kb := key b hb
    obtain ⟨k, hk, rfl⟩ := ka.2 (by linarith [ka.1, kb.1])
    obtain ⟨l, hl, rfl⟩ := kb.2 (by linarith [ka.1, kb.1])
    -- `v = (k + l) v` with `k + l ≥ 2` contradicts `ℓ(v) > 0`
    have := congrArg (ell Z φ) hab
    rw [ell_add, ← natCast_zsmul, ← natCast_zsmul, ell_zsmul, ell_zsmul] at this
    have hkl : (1 : ℝ) ≤ k := by exact_mod_cast hk
    have hll : (1 : ℝ) ≤ l := by exact_mod_cast hl
    push_cast at this
    nlinarith [hvr'.2]

end PhaseCone

/-! ### The cone of a period -/

section Period

variable {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]

omit [FiniteDimensional ℝ V] in
/-- The rotated charge of a period: `e^{-iπφ}(B(Ω₁, x) + iB(Ω₂, x)) = B(p, x) + iB(q, x)` with
`(p, q)` the frame `(Ω₁, Ω₂)` rotated by `-πφ`. -/
lemma rotCharge_of_period (BV : LinearMap.BilinForm ℝ V) (ι : Λ →+ V) {Ω₁ Ω₂ : V}
    (hZ : ∀ x, Z x = BV Ω₁ (ι x) + BV Ω₂ (ι x) * I) (x : Λ) :
    ell Z φ x = BV (Real.cos (Real.pi * φ) • Ω₁ + Real.sin (Real.pi * φ) • Ω₂) (ι x) ∧
      lineIm Z φ x = BV (Real.cos (Real.pi * φ) • Ω₂ - Real.sin (Real.pi * φ) • Ω₁) (ι x) := by
  have e : exp (-(((Real.pi * φ : ℝ) : ℂ) * I)) = exp (((-(Real.pi * φ) : ℝ) : ℂ) * I) := by
    push_cast; ring_nf
  have hre := Complex.exp_ofReal_mul_I_re (-(Real.pi * φ))
  have him := Complex.exp_ofReal_mul_I_im (-(Real.pi * φ))
  rw [Real.cos_neg] at hre
  rw [Real.sin_neg] at him
  simp only [ell, lineIm, rotCharge_apply, e, hZ, Complex.mul_re, Complex.mul_im, hre, him,
    Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
    Complex.I_im, map_add, map_sub, map_smul, LinearMap.add_apply, LinearMap.sub_apply,
    LinearMap.smul_apply, smul_eq_mul]
  constructor <;> ring

/-- **The cone facts from a period.** Let `Λ` map to a real space `V` with a symmetric
nondegenerate form of signature `(2, n)` (`sigPos ≤ 2`) restricting to `B`, let the charge be
`Z = B(Ω₁, ·) + iB(Ω₂, ·)` for a positive plane `(Ω₁, Ω₂)`, let real proportionality of images be
rational proportionality, and let no root have charge zero. Then `PhaseCone B Z φ` holds at every
phase. -/
theorem PhaseCone.of_period (BV : LinearMap.BilinForm ℝ V) (hBV : ∀ x y, BV x y = BV y x)
    (hnd : ∀ w, (∀ y, BV w y = 0) → w = 0) (hsig : sigPos BV.toQuadraticMap ≤ 2)
    (ι : Λ →+ V) (hι : ∀ x y, BV (ι x) (ι y) = B x y) {Ω₁ Ω₂ : V}
    (hΩ : Mukai.IsPosPlane BV Ω₁ Ω₂) (hZ : ∀ x, Z x = BV Ω₁ (ι x) + BV Ω₂ (ι x) * I)
    (hrat : ∀ a b : Λ, ∀ t : ℝ, 0 < t → ι a = t • ι b → ∃ m n : ℤ, 0 < m ∧ 0 < n ∧ m • a = n • b)
    (hsupp : ∀ δ, B δ δ = -2 → Z δ ≠ 0) : PhaseCone B Z φ := by
  have hsymm : ∀ x y, B x y = B y x := fun x y => by
    have := hι x y; rw [hBV, hι] at this; exact_mod_cast this.symm
  -- the rotated frame `(p, q)` and the vector `p'` of `q^⊥` representing `ℓ` there
  set c := Real.cos (Real.pi * φ)
  set s := Real.sin (Real.pi * φ)
  set p := c • Ω₁ + s • Ω₂
  set q := c • Ω₂ - s • Ω₁
  have hcs : c ^ 2 + s ^ 2 = 1 := by rw [add_comm]; exact Real.sin_sq_add_cos_sq _
  have hpq : Mukai.IsPosPlane BV p q := by
    intro a b hab
    have e : a • p + b • q = (a * c - b * s) • Ω₁ + (a * s + b * c) • Ω₂ := by
      simp only [p, q]; module
    rw [e]
    apply hΩ
    by_contra h0
    push Not at h0
    apply hab.elim
    · intro ha; apply ha
      have : a = c * (a * c - b * s) + s * (a * s + b * c) := by linear_combination a * hcs.symm
      rw [this, h0.1, h0.2]; ring
    · intro hb; apply hb
      have : b = -s * (a * c - b * s) + c * (a * s + b * c) := by linear_combination b * hcs.symm
      rw [this, h0.1, h0.2]; ring
  have hqq : 0 < BV q q := by simpa using hpq 0 1 (Or.inr one_ne_zero)
  set p' := p - (BV p q / BV q q) • q
  have hp'q : Mukai.IsPosPlane BV p' q := by
    intro a b hab
    have e : a • p' + b • q = a • p + (b - a * (BV p q / BV q q)) • q := by
      simp only [p']; module
    rw [e]
    apply hpq
    rcases hab with ha | hb
    · exact Or.inl ha
    · by_cases ha : a = 0
      · right; simpa [ha] using hb
      · exact Or.inl ha
  have hP : 0 < BV p' p' := by simpa using hp'q 1 0 (Or.inl one_ne_zero)
  have hqp' : BV q p' = 0 := by
    simp only [p', map_sub, map_smul, smul_eq_mul, hBV q p]
    field_simp
    ring
  have hell : ∀ x : Λ, ell Z φ x = BV p (ι x) := fun x => (rotCharge_of_period BV ι hZ x).1
  have hline : ∀ x : Λ, lineIm Z φ x = BV q (ι x) := fun x => (rotCharge_of_period BV ι hZ x).2
  have hp'x : ∀ x : Λ, lineIm Z φ x = 0 → BV p' (ι x) = ell Z φ x := by
    intro x hx
    rw [hline] at hx
    simp only [p', map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul, hx,
      mul_zero, sub_zero, hell]
  -- the negative definite part
  have hneg : ∀ w : V, BV p' w = 0 → BV q w = 0 → w ≠ 0 → BV w w < 0 :=
    fun w h1 h2 hw => Mukai.negDef_orthogonal_of_posPlane BV hBV hnd hsig hp'q h1 h2 hw
  set W : Submodule ℝ V := LinearMap.ker (BV p') ⊓ LinearMap.ker (BV q)
  have hW : ∀ y ∈ W, y ≠ 0 → BV y y < 0 := fun y hy hy0 => hneg y hy.1 hy.2 hy0
  -- the decomposition `A = αp' + A'` of a class of the forward cone
  have hdec : ∀ x : Λ, OnRay Z φ x → 0 ≤ B x x →
      ∃ α : ℝ, 0 < α ∧ ι x - α • p' ∈ W ∧ ι x = α • p' + (ι x - α • p') ∧
        -BV (ι x - α • p') (ι x - α • p') ≤ α ^ 2 * BV p' p' ∧
        BV (ι x) (ι x) = α ^ 2 * BV p' p' + BV (ι x - α • p') (ι x - α • p') := by
    intro x hx hxx
    obtain ⟨hl, hpos⟩ := (onRay_iff x).mp hx
    have h1 := hp'x x hl
    refine ⟨BV p' (ι x) / BV p' p', div_pos (by rw [h1]; exact hpos) hP, ⟨?_, ?_⟩, by abel, ?_,
      ?_⟩
    · show BV p' (ι x - (BV p' (ι x) / BV p' p') • p') = 0
      rw [map_sub, map_smul, smul_eq_mul]; field_simp; ring
    · show BV q (ι x - (BV p' (ι x) / BV p' p') • p') = 0
      rw [map_sub, map_smul, smul_eq_mul, hqp', ← hline, hl]; ring
    · have : BV (ι x) (ι x) = (BV p' (ι x) / BV p' p') ^ 2 * BV p' p' +
          BV (ι x - (BV p' (ι x) / BV p' p') • p') (ι x - (BV p' (ι x) / BV p' p') • p') := by
        simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul,
          hBV (ι x) p']
        field_simp; ring
      have hxx' : 0 ≤ BV (ι x) (ι x) := by rw [hι]; exact_mod_cast hxx
      linarith
    · simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul,
        hBV (ι x) p']
      field_simp; ring
  -- `B(A, B) = αβ P + B(A', B')`
  have hprod : ∀ (α β : ℝ) (A' B' : V), BV p' A' = 0 → BV p' B' = 0 →
      BV (α • p' + A') (β • p' + B') = α * β * BV p' p' + BV A' B' := by
    intro α β A' B' hA hB
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, hA,
      hBV A' p', hB]
    ring
  refine ⟨hsymm, ?_, ?_, ?_, hsupp⟩
  · -- nonnegativity
    intro a b ha hb haa hbb
    obtain ⟨α, hα, hA'W, hAe, hAle, -⟩ := hdec a ha haa
    obtain ⟨β, hβ, hB'W, hBe, hBle, -⟩ := hdec b hb hbb
    have hcs := Mukai.sq_bilin_le_of_negDef hBV hW hA'W hB'W
    have hab : (B a b : ℝ) = α * β * BV p' p' + BV (ι a - α • p') (ι b - β • p') := by
      have := hprod α β _ _ hA'W.1 hB'W.1
      rw [← hAe, ← hBe] at this
      rw [← hι, this]
    have h1 : 0 ≤ -BV (ι a - α • p') (ι a - α • p') := by
      by_cases h0 : ι a - α • p' = 0
      · simp [h0]
      · linarith [hW _ hA'W h0]
    have h2 : 0 ≤ -BV (ι b - β • p') (ι b - β • p') := by
      by_cases h0 : ι b - β • p' = 0
      · simp [h0]
      · linarith [hW _ hB'W h0]
    have : (0 : ℝ) ≤ B a b := by
      rw [hab]
      set x := BV (ι a - α • p') (ι b - β • p')
      have hx2 : x ^ 2 ≤ (α * β * BV p' p') ^ 2 := by
        calc x ^ 2 ≤ (-BV (ι a - α • p') (ι a - α • p')) * (-BV (ι b - β • p') (ι b - β • p')) :=
              by linarith
          _ ≤ (α ^ 2 * BV p' p') * (β ^ 2 * BV p' p') := mul_le_mul hAle hBle h2 (by positivity)
          _ = (α * β * BV p' p') ^ 2 := by ring
      have hpos : 0 ≤ α * β * BV p' p' := by positivity
      nlinarith [abs_le_of_sq_le_sq' hx2 hpos]
    exact_mod_cast this
  · -- proportionality
    intro a b ha hb haa hbb hab0
    obtain ⟨α, hα, hA'W, hAe, hAle, -⟩ := hdec a ha haa
    obtain ⟨β, hβ, hB'W, hBe, hBle, -⟩ := hdec b hb hbb
    set A' := ι a - α • p'
    set B' := ι b - β • p'
    set P := BV p' p'
    have hcs := Mukai.sq_bilin_le_of_negDef hBV hW hA'W hB'W
    have hab : (0 : ℝ) = α * β * P + BV A' B' := by
      rw [← hprod α β _ _ hA'W.1 hB'W.1, ← hAe, ← hBe, hι]; exact_mod_cast hab0.symm
    have h1 : 0 ≤ -BV A' A' := by
      by_cases h0 : A' = 0
      · simp [h0]
      · linarith [hW _ hA'W h0]
    have h2 : 0 ≤ -BV B' B' := by
      by_cases h0 : B' = 0
      · simp [h0]
      · linarith [hW _ hB'W h0]
    -- all the inequalities are equalities
    have hU : 0 < α ^ 2 * P := by positivity
    have hV : 0 < β ^ 2 * P := by positivity
    have hx : BV A' B' ^ 2 = (α ^ 2 * P) * (β ^ 2 * P) := by
      have : BV A' B' = -(α * β * P) := by linarith
      rw [this]; ring
    have hle1 : (α ^ 2 * P) * (β ^ 2 * P) ≤ (-BV A' A') * (-BV B' B') := by
      rw [← hx]; linarith
    have hB'eq : -BV B' B' = β ^ 2 * P := by
      apply le_antisymm hBle
      by_contra hlt
      push Not at hlt
      have : (-BV A' A') * (-BV B' B') < (α ^ 2 * P) * (β ^ 2 * P) := by
        calc (-BV A' A') * (-BV B' B') ≤ (α ^ 2 * P) * (-BV B' B') :=
              mul_le_mul_of_nonneg_right hAle h2
          _ < (α ^ 2 * P) * (β ^ 2 * P) := mul_lt_mul_of_pos_left hlt hU
      linarith
    have hA'eq : -BV A' A' = α ^ 2 * P := by
      apply le_antisymm hAle
      by_contra hlt
      push Not at hlt
      have : (-BV A' A') * (-BV B' B') < (α ^ 2 * P) * (β ^ 2 * P) := by
        rw [hB'eq]; exact mul_lt_mul_of_pos_right hlt hV
      linarith
    -- so `A' = (α/β) B'`, and `A = (α/β) B`
    have hy : A' - (α / β) • B' = 0 := by
      by_contra hne
      have hmem : A' - (α / β) • B' ∈ W := W.sub_mem hA'W (W.smul_mem _ hB'W)
      have hlt := hW _ hmem hne
      have : BV (A' - (α / β) • B') (A' - (α / β) • B') = 0 := by
        simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul,
          hBV B' A']
        have e1 : BV A' A' = -(α ^ 2 * P) := by linarith
        have e2 : BV B' B' = -(β ^ 2 * P) := by linarith
        have e3 : BV A' B' = -(α * β * P) := by linarith
        rw [e1, e2, e3]
        field_simp
        ring
      linarith
    have hprop : ι a = (α / β) • ι b := by
      rw [hAe, hBe, smul_add, smul_smul, div_mul_cancel₀ _ hβ.ne']
      rw [sub_eq_zero] at hy
      rw [hy]
    exact hrat a b (α / β) (div_pos hα hβ) hprop
  · -- the radical
    intro w hw0 hww x
    have hre := congrArg Complex.re (hZ w)
    have him := congrArg Complex.im (hZ w)
    rw [hw0] at hre him
    simp at hre him
    by_cases hιw : ι w = 0
    · have := hι w x
      rw [hιw, map_zero, LinearMap.zero_apply] at this
      exact_mod_cast this.symm
    · have := Mukai.negDef_orthogonal_of_posPlane BV hBV hnd hsig hΩ hre.symm him.symm hιw
      rw [hι] at this
      exact absurd (by exact_mod_cast hww) (not_le.mpr this)

end Period

/-! ### Near a period with one vanishing root -/

section Node

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

/-- The generators of the phase of `δ` for a real charge `Z` on a set of classes `Γ`: the classes
of square at least `-2` whose charge is a positive multiple of `Z(δ)`. -/
def realPhaseGen (B : LinearMap.BilinForm ℝ V) (Γ : Set V) (Z : V →L[ℝ] ℂ) (δ : V) : Set V :=
  {v | v ∈ Γ ∧ -2 ≤ B v v ∧ ∃ t : ℝ, 0 < t ∧ Z v = t * Z δ}

omit [NormedSpace ℝ V] [FiniteDimensional ℝ V] in
/-- A set of classes with finitely many points in every ball has a positive lower bound on the
norms of its nonzero points. -/
lemma exists_pos_le_norm {Γ : Set V} (hΓ : ∀ R : ℝ, {v | v ∈ Γ ∧ ‖v‖ ≤ R}.Finite) :
    ∃ m : ℝ, 0 < m ∧ ∀ v ∈ Γ, v ≠ 0 → m ≤ ‖v‖ := by
  set F := {v | v ∈ Γ ∧ ‖v‖ ≤ 1} \ {0}
  have hF : F.Finite := (hΓ 1).subset Set.sdiff_subset
  by_cases hne : F.Nonempty
  · obtain ⟨v₀, hv₀, hmin⟩ := Set.exists_min_image F (fun v => ‖v‖) hF hne
    have hv₀0 : v₀ ≠ 0 := hv₀.2
    refine ⟨min 1 ‖v₀‖, lt_min one_pos (norm_pos_iff.mpr hv₀0), fun v hv hv0 => ?_⟩
    by_cases h1 : ‖v‖ ≤ 1
    · exact (min_le_right _ _).trans (hmin v ⟨⟨hv, h1⟩, hv0⟩)
    · exact (min_le_left _ _).trans (le_of_not_ge h1)
  · refine ⟨1, one_pos, fun v hv hv0 => ?_⟩
    by_contra h1
    exact hne ⟨v, ⟨hv, (not_le.mp h1).le⟩, hv0⟩

/-- **Near a period with one vanishing root, the root is indecomposable.** Let `B` be negative
definite on the kernel of a charge `Z₀`, let the classes `Γ` have finitely many points in every
ball, and let the only classes of `Γ` of square at least `-2` in the kernel of `Z₀` be `0` and
`±δ`. There are `η, c > 0` such that for every charge `Z` with `‖Z - Z₀‖ < η` and
`0 < ‖Z(δ)‖ < c`, `δ` is not a sum of two elements of the closure of its phase: every other
generator has charge at least `c`, so in a decomposition every generator is `δ`. -/
theorem not_isDecomposable_of_near (B : LinearMap.BilinForm ℝ V) (Z₀ : V →L[ℝ] ℂ)
    (hB : ∀ v, Z₀ v = 0 → v ≠ 0 → B v v < 0) {Γ : Set V}
    (hΓ : ∀ R : ℝ, {v | v ∈ Γ ∧ ‖v‖ ≤ R}.Finite) {δ : V}
    (hker : ∀ v ∈ Γ, Z₀ v = 0 → -2 ≤ B v v → v = δ ∨ v = -δ ∨ v = 0) :
    ∃ η > 0, ∃ c > 0, ∀ Z : V →L[ℝ] ℂ, ‖Z - Z₀‖ < η → 0 < ‖Z δ‖ → ‖Z δ‖ < c →
      ¬IsDecomposable (realPhaseGen B Γ Z δ) δ := by
  obtain ⟨η, hη, K, hK⟩ := Mukai.exists_punctured_supportBound B Z₀ hB hΓ
  obtain ⟨m, hm, hmin⟩ := exists_pos_le_norm hΓ
  refine ⟨η, hη, m / max K 1, div_pos hm (lt_max_of_lt_right one_pos), ?_⟩
  intro Z hZ hpos hlt ⟨a, ha, b, hb, hab⟩
  have hZδ : Z δ ≠ 0 := norm_pos_iff.mp hpos
  have hK1 : 0 < max K 1 := lt_max_of_lt_right one_pos
  -- every generator has charge `t Z(δ)` with `t ≥ 1`
  have hgen : ∀ g ∈ realPhaseGen B Γ Z δ, ∃ t : ℝ, 1 ≤ t ∧ Z g = t * Z δ := by
    rintro g ⟨hgΓ, hgg, t, ht, hgZ⟩
    refine ⟨t, ?_, hgZ⟩
    by_cases h0 : Z₀ g = 0
    · rcases hker g hgΓ h0 hgg with rfl | rfl | rfl
      · have : ((1 - t : ℝ) : ℂ) * Z g = 0 := by push_cast; linear_combination hgZ
        rcases mul_eq_zero.mp this with h | h
        · have := Complex.ofReal_eq_zero.mp h; linarith
        · exact absurd h hZδ
      · exfalso
        have : ((1 + t : ℝ) : ℂ) * Z δ = 0 := by
          push_cast; rw [map_neg] at hgZ; linear_combination -hgZ
        rcases mul_eq_zero.mp this with h | h
        · have := Complex.ofReal_eq_zero.mp h; linarith
        · exact hZδ h
      · exfalso
        rw [map_zero] at hgZ
        rcases mul_eq_zero.mp hgZ.symm with h | h
        · exact ht.ne' (by exact_mod_cast h)
        · exact hZδ h
    · -- a class off the kernel has charge at least `c > ‖Z(δ)‖`
      have hg0 : g ≠ 0 := by rintro rfl; exact h0 (map_zero _)
      have h1 := hK Z hZ g hgΓ hgg h0
      have h2 := hmin g hgΓ hg0
      have h3 : m / max K 1 ≤ ‖Z g‖ := by
        rw [div_le_iff₀ hK1]
        calc m ≤ ‖g‖ := h2
          _ ≤ K * ‖Z g‖ := h1
          _ ≤ max K 1 * ‖Z g‖ := mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)
          _ = ‖Z g‖ * max K 1 := mul_comm _ _
      have hnorm : ‖Z g‖ = t * ‖Z δ‖ := by
        rw [hgZ, norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.le]
      by_contra hlt1
      push Not at hlt1
      have : t * ‖Z δ‖ < ‖Z δ‖ := by nlinarith
      linarith
  have key : ∀ x ∈ AddSubsemigroup.closure (realPhaseGen B Γ Z δ),
      ∃ t : ℝ, 1 ≤ t ∧ Z x = t * Z δ := by
    intro x hx
    induction hx using AddSubsemigroup.closure_induction with
    | mem g hg => exact hgen g hg
    | add x y _ _ ihx ihy =>
      obtain ⟨t₁, h₁, hx⟩ := ihx
      obtain ⟨t₂, h₂, hy⟩ := ihy
      exact ⟨t₁ + t₂, by linarith, by rw [map_add, hx, hy]; push_cast; ring⟩
  obtain ⟨t₁, h₁, hx⟩ := key a ha
  obtain ⟨t₂, h₂, hy⟩ := key b hb
  have : ((t₁ + t₂ - 1 : ℝ) : ℂ) * Z δ = 0 := by
    have e := congrArg Z hab
    rw [map_add, hx, hy] at e
    push_cast; linear_combination -e
  rcases mul_eq_zero.mp this with h | h
  · have := Complex.ofReal_eq_zero.mp h; linarith
  · exact hZδ h

end Node

end PhaseSemigroup
