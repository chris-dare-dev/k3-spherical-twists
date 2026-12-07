/-
Copyright (c) 2026 Chris Dare. All rights reserved.
Released under the MIT license.
-/
import Mathlib.Data.Pi.Interval
import Mathlib.Algebra.Order.Star.Real
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Analysis.Normed.Module.FiniteDimension
import K3Twists.Combinatorics.Quiver.FiniteTypeRoots
import K3Twists.GroupTheory.Coxeter.Deletion

/-!
# The Weyl group of finite type acts transitively on the chambers

Let `e` be a symmetric loopless quiver whose root form `rootForm e` is negative definite on
`ℤ^σ`: a Dynkin diagram of type ADE (`Quiver.IsFiniteType`).

* **Finiteness of the roots.** The root form is then negative definite on `ℝ^σ` as well
  (`Quiver.IsFiniteType.realQuad_pos`): it is so on `ℚ^σ` by clearing denominators, hence
  semidefinite on `ℝ^σ` by density, and a real isotropic vector lies in the kernel of the Cartan
  matrix, whose determinant is an integer, so the kernel has an integral vector. A compactness
  argument on the unit sphere then bounds the coordinates of the vectors of bounded norm, so
  there are finitely many of them (`Quiver.IsFiniteType.finite_setOf_le_rootForm`); in
  particular finitely many roots (`Quiver.IsFiniteType.finite_roots`).
* **Transitivity on chambers.** An additive form `y` on `ℤ^σ` vanishing on no root lies in an
  open Weyl chamber, and some word `ω` of simple reflections makes `y ∘ ω` positive on every
  simple root (`Quiver.exists_stdWord_pos_of_isFiniteType`). The proof is the usual descent on
  the number of positive roots on which `y` is negative: if `y(eᵢ) < 0`, the reflection `sᵢ`
  permutes the positive roots other than `eᵢ` and sends `eᵢ` to `-eᵢ`, so `y ∘ sᵢ` is negative
  on fewer positive roots.
* **The roots of positive charge.** For such a word, the roots on which `y` is positive are the
  images under `ω` of the positive vectors of norm `-2`, that is, the nonnegative integral
  combinations of the classes `sᵢ = ω(eᵢ)` which are roots
  (`Quiver.pos_iff_isPositiveVector_of_stdWord_pos`).

This is the step of the proof of Lemma 31.2 (`lem:kleinian-hearts`) for the Dynkin category `D`
which puts the imaginary part of a generic central charge in the fundamental chamber.
-/

open CoxeterMatrix BilinearForm Matrix

namespace Quiver

variable {σ : Type*} [Fintype σ] [DecidableEq σ] {e : σ → σ → ℕ}

/-! ### The real root form -/

/-- The Cartan matrix `-rootMatrix e` over `ℝ`. -/
noncomputable def realCartan (e : σ → σ → ℕ) : Matrix σ σ ℝ :=
  (-rootMatrix e).map (Int.cast : ℤ → ℝ)

/-- The real Tits form `x ↦ xᵀ C x`, twice the Tits form and minus the root form. -/
noncomputable def realQuad (e : σ → σ → ℕ) (x : σ → ℝ) : ℝ := x ⬝ᵥ realCartan e *ᵥ x

theorem realQuad_intCast (v : σ → ℤ) :
    realQuad e (fun i => (v i : ℝ)) = -(rootForm e v v : ℝ) := by
  rw [rootForm_apply_self]
  simp only [realQuad, realCartan, dotProduct, mulVec, Matrix.map_apply, Matrix.neg_apply,
    Int.cast_sum, Int.cast_mul, Int.cast_neg, neg_mul, Finset.sum_neg_distrib, mul_neg]

theorem realQuad_smul (t : ℝ) (x : σ → ℝ) : realQuad e (t • x) = t ^ 2 * realQuad e x := by
  simp only [realQuad, mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul]
  ring

theorem continuous_realQuad : Continuous (realQuad e) :=
  continuous_id.dotProduct (continuous_const.matrix_mulVec continuous_id)

omit [Fintype σ] in
theorem realCartan_isHermitian (he : ∀ i j, e i j = e j i) : (realCartan e).IsHermitian := by
  ext i j
  simp only [realCartan, conjTranspose_apply, Matrix.map_apply, Matrix.neg_apply, rootMatrix,
    Matrix.of_apply, star_trivial, eq_comm (a := j), he j i]

omit [DecidableEq σ] in
/-- A rational vector is a rational multiple of an integral one. -/
theorem exists_intCast_eq_smul (q : σ → ℚ) :
    ∃ N : ℕ, 0 < N ∧ ∃ v : σ → ℤ, (fun i => (q i : ℝ)) = (N : ℝ)⁻¹ • fun i => (v i : ℝ) := by
  set N := ∏ j, (q j).den with hN
  have hpos : 0 < N := Finset.prod_pos fun j _ => (q j).den_pos
  refine ⟨N, hpos, fun i => (q i).num * ((N / (q i).den : ℕ) : ℤ), ?_⟩
  ext i
  have hdvd : (q i).den ∣ N := Finset.dvd_prod_of_mem _ (Finset.mem_univ i)
  have hq : ((q i).num : ℚ) = q i * (q i).den := (Rat.mul_den_eq_num (q i)).symm
  have hdiv : ((N / (q i).den : ℕ) : ℚ) = N / (q i).den :=
    Nat.cast_div hdvd (by exact_mod_cast (q i).den_ne_zero)
  have hden : ((q i).den : ℚ) ≠ 0 := by exact_mod_cast (q i).den_ne_zero
  have hcast : (((q i).num * ((N / (q i).den : ℕ) : ℤ) : ℤ) : ℚ) = N * q i := by
    rw [Int.cast_mul, Int.cast_natCast, hdiv, hq]
    field_simp
  have hN0 : (N : ℝ) ≠ 0 := by exact_mod_cast hpos.ne'
  have hR : ((((q i).num * ((N / (q i).den : ℕ) : ℤ) : ℤ) : ℚ) : ℝ) = N * (q i : ℝ) := by
    rw [hcast]; push_cast; ring
  simp only [Pi.smul_apply, smul_eq_mul]
  rw [← Rat.cast_intCast, hR]
  field_simp

variable (he : ∀ i j, e i j = e j i) (hfin : IsFiniteType e)
include he hfin

omit he in
/-- **The real Tits form is positive semidefinite.** -/
theorem IsFiniteType.realQuad_nonneg (x : σ → ℝ) : 0 ≤ realQuad e x := by
  have hd : DenseRange (Pi.map fun _ : σ => ((↑) : ℚ → ℝ)) :=
    DenseRange.piMap fun _ => Rat.denseRange_cast
  refine hd.induction_on (p := fun x => 0 ≤ realQuad e x) x
    (isClosed_le continuous_const continuous_realQuad) fun q => ?_
  obtain ⟨N, -, v, hv⟩ := exists_intCast_eq_smul q
  change 0 ≤ realQuad e (fun i => (q i : ℝ))
  rw [hv, realQuad_smul, realQuad_intCast]
  refine mul_nonneg (sq_nonneg _) (neg_nonneg.2 ?_)
  by_cases h0 : v = 0
  · subst h0; simp
  · exact_mod_cast (hfin v h0).le

/-- **The real Tits form is positive definite.** -/
theorem IsFiniteType.realQuad_pos {x : σ → ℝ} (hx : x ≠ 0) : 0 < realQuad e x := by
  refine lt_of_le_of_ne (hfin.realQuad_nonneg x) fun h0 => hx ?_
  have hpsd : (realCartan e).PosSemidef :=
    PosSemidef.of_dotProduct_mulVec_nonneg (realCartan_isHermitian he) fun y => by
      simpa [realQuad] using hfin.realQuad_nonneg y
  have hker : realCartan e *ᵥ x = 0 :=
    hpsd.dotProduct_mulVec_zero_iff.1 (by simpa [realQuad] using h0.symm)
  by_contra hx0
  have hdet : (realCartan e).det = 0 := exists_mulVec_eq_zero_iff.1 ⟨x, hx0, hker⟩
  have hdetZ : (-rootMatrix e).det = 0 := by
    have : (Int.castRingHom ℝ) (-rootMatrix e).det = 0 := by
      rw [RingHom.map_det]; exact hdet
    simpa using this
  obtain ⟨v, hv0, hv⟩ := exists_mulVec_eq_zero_iff.2 hdetZ
  have := hfin v hv0
  rw [rootForm_apply_self, ← neg_neg (rootMatrix e), neg_mulVec, hv, neg_zero,
    dotProduct_zero] at this
  exact lt_irrefl _ this

/-- **Vectors of bounded norm are finitely many.** For every `k`, there are finitely many
integral vectors `v` with `-k ≤ ⟨v, v⟩`. -/
theorem IsFiniteType.finite_setOf_le_rootForm (k : ℤ) :
    {v : σ → ℤ | -k ≤ rootForm e v v}.Finite := by
  rcases isEmpty_or_nonempty σ with hσ | hσ
  · exact Set.toFinite _
  obtain ⟨x₀, hx₀, hmin⟩ := (isCompact_sphere (0 : σ → ℝ) 1).exists_isMinOn
    (NormedSpace.sphere_nonempty.2 zero_le_one) continuous_realQuad.continuousOn
  have hx₀0 : x₀ ≠ 0 := ne_zero_of_mem_unit_sphere ⟨x₀, hx₀⟩
  set c := realQuad e x₀
  have hc : 0 < c := hfin.realQuad_pos he hx₀0
  -- `realQuad e x ≥ c ‖x‖²`
  have hlow : ∀ x : σ → ℝ, c * ‖x‖ ^ 2 ≤ realQuad e x := by
    intro x
    rcases eq_or_ne x 0 with rfl | hx
    · simp [realQuad]
    have hn : 0 < ‖x‖ := norm_pos_iff.2 hx
    have hu : ‖x‖⁻¹ • x ∈ Metric.sphere (0 : σ → ℝ) 1 := by
      rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn.ne']
    have hxu : x = ‖x‖ • (‖x‖⁻¹ • x) := by rw [smul_smul, mul_inv_cancel₀ hn.ne', one_smul]
    have : c ≤ realQuad e (‖x‖⁻¹ • x) := hmin hu
    rw [hxu, realQuad_smul, norm_smul, norm_norm, norm_smul, norm_inv, norm_norm,
      inv_mul_cancel₀ hn.ne', mul_one, mul_comm]
    exact mul_le_mul_of_nonneg_left this (sq_nonneg _)
  set R : ℕ := ⌈(k : ℝ) / c⌉₊
  refine (Set.finite_Icc (-(R : σ → ℤ)) (R : σ → ℤ)).subset fun v hv => ?_
  have hv : -k ≤ rootForm e v v := hv
  have hbound : ∀ i, |v i| ≤ R := by
    intro i
    have h1 : c * ‖(fun j => (v j : ℝ))‖ ^ 2 ≤ k := by
      have := hlow fun j => (v j : ℝ)
      rw [realQuad_intCast] at this
      have : (-k : ℝ) ≤ rootForm e v v := by exact_mod_cast hv
      linarith
    have h2 : |(v i : ℝ)| ≤ ‖(fun j => (v j : ℝ))‖ := by
      simpa [Real.norm_eq_abs] using norm_le_pi_norm (fun j => (v j : ℝ)) i
    have h3 : (|v i| : ℝ) ^ 2 ≤ k / c := by
      rw [le_div_iff₀ hc]
      have h2' := pow_le_pow_left₀ (abs_nonneg _) h2 2
      nlinarith [mul_le_mul_of_nonneg_left h2' hc.le]
    have h4 : (|v i| : ℝ) ≤ R := by
      have : (|v i| : ℝ) ≤ (|v i| : ℝ) ^ 2 := by
        rcases eq_or_ne (v i) 0 with h | h
        · simp [h]
        · have : (1 : ℝ) ≤ |(v i : ℝ)| := by
            rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs h
          exact le_self_pow₀ this two_ne_zero
      exact this.trans (h3.trans (Nat.le_ceil _))
    exact_mod_cast h4
  constructor
  · intro i; have := abs_le.1 (hbound i); simp only [Pi.neg_apply, Pi.natCast_apply]; omega
  · intro i; have := abs_le.1 (hbound i); simp only [Pi.natCast_apply]; omega

/-- **Finitely many roots.** -/
theorem IsFiniteType.finite_roots : {v : σ → ℤ | rootForm e v v = -2}.Finite :=
  (hfin.finite_setOf_le_rootForm he 2).subset fun v (hv : rootForm e v v = -2) =>
    show -2 ≤ rootForm e v v from hv.ge

/-! ### Transitivity on chambers -/

omit he hfin in
theorem stdReflect_stdRoot_self (i : σ) : stdReflect e i (stdRoot i) = -stdRoot i := by
  rw [← reflect_rootForm, reflect_self _ _ (rootForm_stdRoot_self e i)]

omit he hfin in
theorem stdReflect_apply_of_ne {i j : σ} (h : j ≠ i) (v : σ → ℤ) :
    stdReflect e i v j = v j := by
  simp [stdReflect, h]

omit he hfin in
theorem stdReflect_stdReflect (i : σ) (v : σ → ℤ) : stdReflect e i (stdReflect e i v) = v := by
  rw [← reflect_rootForm, ← reflect_rootForm]
  exact reflect_reflect _ _ (rootForm_stdRoot_self e i) v

omit hfin in
theorem rootForm_stdWord (ω : List σ) (v : σ → ℤ) :
    rootForm e (stdWord e ω v) (stdWord e ω v) = rootForm e v v := by
  induction ω with
  | nil => rfl
  | cons i ω ih => rw [stdWord_cons, rootForm_stdReflect e he, ih]

/-- **The simple reflection `sᵢ` permutes the positive roots other than `eᵢ`.** -/
theorem isPositiveVector_stdReflect {i : σ} {v : σ → ℤ} (hv : IsPositiveVector v)
    (hn : rootForm e v v = -2) (hne : v ≠ stdRoot i) : IsPositiveVector (stdReflect e i v) := by
  obtain ⟨j, hji, hj⟩ : ∃ j, j ≠ i ∧ 0 < v j := by
    by_contra! h
    have hv0 : ∀ k, k ≠ i → v k = 0 := fun k hk => le_antisymm (h k hk) (hv.1 k)
    have hvc : v = v i • (stdRoot i : σ → ℤ) := by
      ext k
      by_cases hk : k = i
      · subst hk; simp
      · simp [hk, hv0 k hk]
    have hcc : v i * (v i * -2) = -2 := by
      have := hn
      rw [hvc] at this
      simpa only [map_zsmul, LinearMap.smul_apply, rootForm_stdRoot_self, smul_eq_mul] using this
    have hvi : 0 < v i := lt_of_le_of_ne (hv.1 i) fun h0 => by
      rw [← h0] at hcc; norm_num at hcc
    have h1 : v i = 1 := by nlinarith
    exact hne (by rw [hvc, h1, one_smul])
  have hj' : 0 < stdReflect e i v j := by rwa [stdReflect_apply_of_ne hji]
  have hn' : rootForm e (stdReflect e i v) (stdReflect e i v) = -2 := by
    rw [rootForm_stdReflect e he, hn]
  rcases hfin.isSignCoherent he _ hn' with h | h
  · exact ⟨h, fun h0 => by simp [h0] at hj'⟩
  · exact absurd (h j) (not_le.2 hj')

/-- **The Weyl group of finite type acts transitively on the chambers.** Let `y` be an additive
form on `ℤ^σ` which vanishes on no root (a vector of norm `-2`). Then some word `ω` of simple
reflections makes `y ∘ ω` positive on every simple root. -/
theorem exists_stdWord_pos_of_isFiniteType (y : (σ → ℤ) →+ ℝ)
    (hy : ∀ v, rootForm e v v = -2 → y v ≠ 0) :
    ∃ ω : List σ, ∀ i, 0 < y (stdWord e ω (stdRoot i)) := by
  classical
  set R := (hfin.finite_roots he).toFinset
  let A : ((σ → ℤ) →+ ℝ) → Finset (σ → ℤ) := fun y =>
    R.filter fun v => IsPositiveVector v ∧ y v < 0
  suffices key : ∀ (n : ℕ) (y : (σ → ℤ) →+ ℝ), (∀ v, rootForm e v v = -2 → y v ≠ 0) →
      (A y).card = n → ∃ ω : List σ, ∀ i, 0 < y (stdWord e ω (stdRoot i)) from
    key _ y hy rfl
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro y hy hn
  by_cases hpos : ∀ i, 0 < y (stdRoot i)
  · exact ⟨[], hpos⟩
  push Not at hpos
  obtain ⟨i, hi⟩ := hpos
  have hi' : y (stdRoot i) < 0 := lt_of_le_of_ne hi (hy _ (rootForm_stdRoot_self e i))
  let y' : (σ → ℤ) →+ ℝ := y.comp (reflectHom (rootForm e) (stdRoot i)).toAddMonoidHom
  have hy' : ∀ v, y' v = y (stdReflect e i v) := fun v => by
    simp [y', reflect_rootForm]
  have hlt : (A y').card < (A y).card := by
    have hmem : stdRoot i ∈ A y := by
      simp only [A, R, Finset.mem_filter, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
      exact ⟨rootForm_stdRoot_self e i, isPositiveVector_stdRoot i, hi'⟩
    have hsub : (A y').image (stdReflect e i) ⊆ (A y).erase (stdRoot i) := by
      intro w hw
      obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 hw
      simp only [A, R, Finset.mem_filter, Set.Finite.mem_toFinset, Set.mem_ofPred_eq, hy'] at hv
      obtain ⟨hvR, hvpos, hvneg⟩ := hv
      have hne : v ≠ stdRoot i := by
        rintro rfl
        rw [stdReflect_stdRoot_self, map_neg] at hvneg
        linarith
      refine Finset.mem_erase.2 ⟨fun h => ?_, ?_⟩
      · have hv' : v = -stdRoot i := by
          rw [← stdReflect_stdReflect i v, h, stdReflect_stdRoot_self]
        have := hvpos.1 i
        simp [hv'] at this
      · simp only [A, R, Finset.mem_filter, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
        exact ⟨by rw [rootForm_stdReflect e he, hvR],
          isPositiveVector_stdReflect he hfin hvpos hvR hne, hvneg⟩
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_image_of_injective _
      (Function.LeftInverse.injective (stdReflect_stdReflect i)),
      Finset.card_erase_of_mem hmem] at hcard
    have := Finset.card_pos.2 ⟨_, hmem⟩
    omega
  obtain ⟨ω, hω⟩ := ih _ (hn ▸ hlt) y'
    (fun v hv => by rw [hy']; exact hy _ (by rw [rootForm_stdReflect e he, hv])) rfl
  exact ⟨i :: ω, fun j => by rw [stdWord_cons, ← hy']; exact hω j⟩

omit he hfin in
theorem stdWord_sum (ω : List σ) (n : σ → ℤ) :
    stdWord e ω n = ∑ i, n i • stdWord e ω (stdRoot i) := by
  simp only [← reflectWord_rootForm]
  conv_lhs => rw [show n = ∑ i, n i • (stdRoot i : σ → ℤ) by ext k; simp [Finset.sum_apply,
    Pi.single_apply]]
  rw [map_sum]
  simp only [map_zsmul]

/-- **The roots of positive charge.** If a word `ω` makes `y ∘ ω` positive on the simple roots,
a root `β` has `y(β) > 0` if and only if it is `ω(n)` for a positive vector `n`: a combination of
the classes `ω(eᵢ)` with nonnegative integral coefficients, not all zero. -/
theorem pos_iff_isPositiveVector_of_stdWord_pos (y : (σ → ℤ) →+ ℝ) {ω : List σ}
    (hω : ∀ i, 0 < y (stdWord e ω (stdRoot i))) {β : σ → ℤ} (hβ : rootForm e β β = -2) :
    0 < y β ↔ ∃ n, IsPositiveVector n ∧ β = stdWord e ω n := by
  have hy : ∀ n, y (stdWord e ω n) = ∑ i, n i * y (stdWord e ω (stdRoot i)) := fun n => by
    rw [stdWord_sum, map_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [map_zsmul, zsmul_eq_mul]
  constructor
  · intro hpos
    set n := stdWord e ω.reverse β
    have hβn : stdWord e ω n = β := by
      simp only [n, ← reflectWord_rootForm]
      simpa using reflectWord_reverse_apply (b := rootForm e) (α := stdRoot)
        (fun i => rootForm_stdRoot_self e i) ω.reverse β
    have hn : rootForm e n n = -2 := by rw [← rootForm_stdWord he ω n, hβn, hβ]
    refine ⟨n, ?_, hβn.symm⟩
    rcases hfin.isSignCoherent he _ hn with h | h
    · exact ⟨h, fun h0 => by simp [h0] at hn⟩
    · exfalso
      rw [← hβn, hy] at hpos
      have : ∑ i, (n i : ℝ) * y (stdWord e ω (stdRoot i)) ≤ 0 :=
        Finset.sum_nonpos fun i _ => mul_nonpos_of_nonpos_of_nonneg (by exact_mod_cast h i)
          (hω i).le
      linarith
  · rintro ⟨n, hn, rfl⟩
    rw [hy]
    obtain ⟨j, hj⟩ : ∃ j, n j ≠ 0 := by
      by_contra! h
      exact hn.2 (funext h)
    refine Finset.sum_pos' (fun i _ => mul_nonneg (by exact_mod_cast hn.1 i) (hω i).le)
      ⟨j, Finset.mem_univ j, mul_pos ?_ (hω j)⟩
    exact_mod_cast lt_of_le_of_ne (hn.1 j) (Ne.symm hj)

end Quiver
