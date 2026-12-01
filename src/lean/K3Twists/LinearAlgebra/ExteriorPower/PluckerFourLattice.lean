/-
Copyright (c) 2026 Chris Dare. All rights reserved.
Released under the MIT license.
-/
import K3Twists.LinearAlgebra.ExteriorPower.PluckerFour
import Mathlib.LinearAlgebra.Span.Defs
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.RingTheory.Int.Basic

/-!
# Integral Plücker classes and linear subtori of the four-torus

For the flat four-torus `T = ℝ⁴/ℤ⁴`, `H₂(T, ℤ) = Λ² ℤ⁴`, written in the six Plücker coordinates
of `LinearAlgebra/ExteriorPower/PluckerFour.lean`, and the class of the linear subtorus spanned
by `a, b ∈ ℤ⁴` is `a ∧ b` (`Plucker.wedge`).

## Primitive isotropic classes

A class `c ∈ ℤ⁶` is **primitive** (`Plucker.IsPrimitive`) if it is not a proper multiple. Then:

* `exists_wedge_eq_of_pairing_self_eq_zero_int`: an integral class with `c · c = 0` is `a ∧ b` with
  `a, b ∈ ℤ⁴`. Over a field this is `exists_wedge_eq_of_pairing_self_eq_zero`; over `ℤ` the
  chart of a nonzero coordinate `cᵢ` gives `cᵢ c = a ∧ b`, and the factor is removed one prime at
  a time: if `p` divides every coordinate of `a ∧ b`, then `a ≡ 0` or `b ≡ w a` modulo `p`
  (`exists_eq_of_dvd_wedge`), so `a ∧ b = p (a' ∧ b')`;
* `exists_wedge_eq_of_isPrimitive`: **a primitive `c` with `c · c = 0` is `a ∧ b` for a basis
  `a, b` of a saturated sublattice of rank two** (`a, b` linearly independent and
  `span_ℤ {a, b}` saturated). The sign of `± a ∧ b` is absorbed by the order of `a, b`;
* `isPrimitive_wedge`: conversely, for a basis of a saturated sublattice of rank two the class
  `a ∧ b` is primitive, and it is isotropic by the Plücker relation `pairing_wedge_self`.

## Poincaré duality and Lagrangian planes

A constant 2-form `ω = ∑_{i<j} κᵢⱼ dxᵢ ∧ dxⱼ` is written by its six coefficients `κ`, and
`ω(x, y) = ∑ κᵢⱼ (x ∧ y)ᵢⱼ` (`formApply`). Poincaré duality `PD(a ∧ b) = vol(a, b, ·, ·)` is the
signed permutation `pd` of the coordinates; it is an involutive isometry of the wedge form
(`pd_pd`, `pairing_pd_pd`), with `κ · PD c = ∑ κᵢⱼ cᵢⱼ` (`pairing_pd`) and
`PD(a ∧ b)(x, y) = det(a, b, x, y)` (`formApply_pd_wedge`). So:

* `isLagrangian_iff`: **the plane spanned by `a, b` is Lagrangian for `ω` iff `κ · PD(a ∧ b) = 0`**;
* `exists_wedge_eq_of_isPrimitive_and_isLagrangian_iff`: the integral statement, for a primitive
  isotropic class `c ∈ Λ² ℤ⁴` and a real form `κ`: the plane of `c` is Lagrangian iff
  `κ · PD c = 0`;
* `pairing_self_eq_zero_and_pairing_eq_zero_iff`: over a field, **the null vectors of `κ^⊥` are
  the forms `PD(a ∧ b)` of the Lagrangian planes**: `ν · ν = 0` and `κ · ν = 0` iff
  `ν = vol(a, b, ·, ·)` with `span {a, b}` Lagrangian.

The signature `(3, 3)` of the wedge form is in
`LinearAlgebra/ExteriorPower/PluckerFourSignature.lean`. The isotropic planes of `κ^⊥` (the lines
of `ℝ⁴`), the limit functionals along the two scaling families, the compatible complex
structures, and the integrality of `g` when `Λ² g` is integral are not here.
-/

namespace Plucker

section CommRing

variable {R : Type*} [CommRing R]

theorem wedge_smul_left (k : R) (a b : Fin 4 → R) : wedge (k • a) b = k • wedge a b := by
  ext i; fin_cases i <;> simp [wedge] <;> ring

theorem wedge_smul_right (k : R) (a b : Fin 4 → R) : wedge a (k • b) = k • wedge a b := by
  ext i; fin_cases i <;> simp [wedge] <;> ring

theorem wedge_add_left (a a' b : Fin 4 → R) : wedge (a + a') b = wedge a b + wedge a' b := by
  ext i; fin_cases i <;> simp [wedge] <;> ring

theorem wedge_add_right (a b b' : Fin 4 → R) : wedge a (b + b') = wedge a b + wedge a b' := by
  ext i; fin_cases i <;> simp [wedge] <;> ring

/-- **The wedge of two combinations of `a` and `b`** is the determinant of the coefficients times
`a ∧ b`. -/
theorem wedge_add_smul_add_smul (s t u v : R) (a b : Fin 4 → R) :
    wedge (s • a + t • b) (u • a + v • b) = (s * v - t * u) • wedge a b := by
  ext i; fin_cases i <;> simp [wedge] <;> ring

/-- The wedge commutes with a ring homomorphism applied to the coordinates. -/
theorem wedge_map {S : Type*} [CommRing S] (f : R →+* S) (a b : Fin 4 → R) :
    wedge (fun i => f (a i)) (fun i => f (b i)) = fun k => f (wedge a b k) := by
  ext i; fin_cases i <;> simp [wedge]

set_option hygiene false in
/-- Closes a coordinate of a chart identity: a ring identity, or a multiple of the Plücker
relation `hP`. -/
local macro "chart_tac" : tactic =>
  `(tactic| first
    | ring1
    | linear_combination hP
    | linear_combination -hP
    | linear_combination 2 * hP
    | linear_combination -2 * hP)

/-- **The six charts over a commutative ring.** If `c₁₂ c₃₄ - c₁₃ c₂₄ + c₁₄ c₂₃ = 0`, then for
every coordinate `cᵢ` the multiple `cᵢ c` is a wedge `a ∧ b`, with `a, b` two rows of the matrix
of `c`. -/
theorem exists_smul_eq_wedge {c : Fin 6 → R} (hP : c 0 * c 5 - c 1 * c 4 + c 2 * c 3 = 0)
    (i : Fin 6) : ∃ a b : Fin 4 → R, c i • c = wedge a b := by
  fin_cases i
  · refine ⟨![0, c 0, c 1, c 2], ![-c 0, 0, c 3, c 4], ?_⟩
    ext k; fin_cases k <;> simp [wedge] <;> chart_tac
  · refine ⟨![0, c 0, c 1, c 2], ![-c 1, -c 3, 0, c 5], ?_⟩
    ext k; fin_cases k <;> simp [wedge] <;> chart_tac
  · refine ⟨![0, c 0, c 1, c 2], ![-c 2, -c 4, -c 5, 0], ?_⟩
    ext k; fin_cases k <;> simp [wedge] <;> chart_tac
  · refine ⟨![-c 0, 0, c 3, c 4], ![-c 1, -c 3, 0, c 5], ?_⟩
    ext k; fin_cases k <;> simp [wedge] <;> chart_tac
  · refine ⟨![-c 0, 0, c 3, c 4], ![-c 2, -c 4, -c 5, 0], ?_⟩
    ext k; fin_cases k <;> simp [wedge] <;> chart_tac
  · refine ⟨![-c 1, -c 3, 0, c 5], ![-c 2, -c 4, -c 5, 0], ?_⟩
    ext k; fin_cases k <;> simp [wedge] <;> chart_tac

/-! ### Poincaré duality and the value of a 2-form -/

/-- **Poincaré duality** `Λ² R⁴ → Λ² (R⁴)*`, `PD(a ∧ b) = vol(a, b, ·, ·)`, in Plücker
coordinates: `PD(e₁ ∧ e₂) = e³ ∧ e⁴`, `PD(e₁ ∧ e₃) = -e² ∧ e⁴`, and so on. -/
def pd (c : Fin 6 → R) : Fin 6 → R :=
  ![c 5, -c 4, c 3, c 2, -c 1, c 0]

/-- The value `ω(x, y)` of the constant 2-form `ω = ∑_{i<j} κᵢⱼ dxᵢ ∧ dxⱼ`. -/
def formApply (κ : Fin 6 → R) (x y : Fin 4 → R) : R :=
  ∑ k, κ k * wedge x y k

theorem pd_pd (c : Fin 6 → R) : pd (pd c) = c := by
  ext i; fin_cases i <;> simp [pd]

/-- `PD` is an isometry of the wedge form. -/
theorem pairing_pd_pd (c c' : Fin 6 → R) : pairing (pd c) (pd c') = pairing c c' := by
  simp only [pairing, pd]; simp; ring

/-- **`α · PD c = ⟨α, c⟩`**: the wedge form against `PD c` is the evaluation of the form `α` on
the class `c`. -/
theorem pairing_pd (α c : Fin 6 → R) : pairing α (pd c) = ∑ k, α k * c k := by
  simp only [pairing, pd, Fin.sum_univ_succ, Fin.sum_univ_zero]; simp; ring

/-- `ω(a, b) = κ · PD(a ∧ b)`. -/
theorem formApply_eq_pairing_pd (κ : Fin 6 → R) (a b : Fin 4 → R) :
    formApply κ a b = pairing κ (pd (wedge a b)) := by
  rw [pairing_pd, formApply]

/-- **`PD(a ∧ b)(x, y) = det(a, b, x, y)`**: the form `PD(a ∧ b)` is `vol(a, b, ·, ·)`. -/
theorem formApply_pd_wedge (a b x y : Fin 4 → R) :
    formApply (pd (wedge a b)) x y = Matrix.det (Matrix.of ![a, b, x, y]) := by
  rw [formApply_eq_pairing_pd, ← pairing_pd_pd, pd_pd, pd_pd, pairing_wedge_wedge]

/-- **The Lagrangian criterion.** The plane spanned by `a, b` is Lagrangian for `ω` (the form
vanishes on every pair of its vectors) iff `κ · PD(a ∧ b) = 0`. -/
theorem isLagrangian_iff (κ : Fin 6 → R) (a b : Fin 4 → R) :
    (∀ x ∈ Submodule.span R {a, b}, ∀ y ∈ Submodule.span R {a, b}, formApply κ x y = 0) ↔
      pairing κ (pd (wedge a b)) = 0 := by
  rw [← formApply_eq_pairing_pd]
  refine ⟨fun h => h a (Submodule.subset_span (by simp)) b (Submodule.subset_span (by simp)),
    fun h x hx y hy => ?_⟩
  obtain ⟨s, t, rfl⟩ := Submodule.mem_span_pair.mp hx
  obtain ⟨u, v, rfl⟩ := Submodule.mem_span_pair.mp hy
  rw [formApply, wedge_add_smul_add_smul]
  simp only [Pi.smul_apply, smul_eq_mul]
  rw [formApply] at h
  calc ∑ k, κ k * ((s * v - t * u) * wedge a b k)
      = (s * v - t * u) * ∑ k, κ k * wedge a b k := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ => by ring
    _ = 0 := by rw [h, mul_zero]

end CommRing

/-- **Real null lines orthogonal to `κ` are Lagrangian planes**, over any field with `2 ≠ 0`: a
2-form `ν` has `ν · ν = 0` and `κ · ν = 0` iff `ν = PD(a ∧ b) = vol(a, b, ·, ·)` for a plane
spanned by `a, b` that is Lagrangian for `κ`. -/
theorem pairing_self_eq_zero_and_pairing_eq_zero_iff {K : Type*} [Field K] (h2 : (2 : K) ≠ 0)
    (κ ν : Fin 6 → K) :
    pairing ν ν = 0 ∧ pairing κ ν = 0 ↔
      ∃ a b : Fin 4 → K, ν = pd (wedge a b) ∧
        ∀ x ∈ Submodule.span K {a, b}, ∀ y ∈ Submodule.span K {a, b}, formApply κ x y = 0 := by
  constructor
  · rintro ⟨hνν, hκν⟩
    obtain ⟨a, b, hab⟩ :=
      exists_wedge_eq_of_pairing_self_eq_zero h2 (c := pd ν) (by rw [pairing_pd_pd, hνν])
    have hν : ν = pd (wedge a b) := by rw [← hab, pd_pd]
    exact ⟨a, b, hν, (isLagrangian_iff κ a b).mpr (hν ▸ hκν)⟩
  · rintro ⟨a, b, rfl, hL⟩
    exact ⟨by rw [pairing_pd_pd, pairing_wedge_self], (isLagrangian_iff κ a b).mp hL⟩


/-! ### Integral classes -/

/-- An integral class is **primitive** if it is not a proper multiple of an integral class. -/
def IsPrimitive (c : Fin 6 → ℤ) : Prop :=
  ∀ (k : ℤ) (y : Fin 6 → ℤ), c = k • y → IsUnit k

/-- If a prime `p` divides every coordinate of `a ∧ b`, it divides every `2 × 2` minor. -/
lemma dvd_minor_of_dvd_wedge {p : ℤ} {a b : Fin 4 → ℤ} (h : ∀ k, p ∣ wedge a b k)
    (i j : Fin 4) : p ∣ a i * b j - a j * b i := by
  have h0 := h 0; have h1 := h 1; have h2 := h 2
  have h3 := h 3; have h4 := h 4; have h5 := h 5
  simp only [wedge, Matrix.cons_val] at h0 h1 h2 h3 h4 h5
  have e : ∀ x y : ℤ, p ∣ x → y = -x → p ∣ y := fun x y hx hy => hy ▸ dvd_neg.mpr hx
  fin_cases i <;> fin_cases j <;> simp <;>
    first
    | assumption
    | exact e _ _ h0 (by ring1)
    | exact e _ _ h1 (by ring1)
    | exact e _ _ h2 (by ring1)
    | exact e _ _ h3 (by ring1)
    | exact e _ _ h4 (by ring1)
    | exact e _ _ h5 (by ring1)

/-- **Dependence modulo a prime.** If `p` divides every coordinate of `a ∧ b`, then `a ≡ 0` or
`b ≡ w a` modulo `p`. -/
theorem exists_eq_of_dvd_wedge {p : ℤ} (hp : Prime p) {a b : Fin 4 → ℤ}
    (h : ∀ k, p ∣ wedge a b k) :
    (∃ z, a = p • z) ∨ ∃ (w : ℤ) (z : Fin 4 → ℤ), b = w • a + p • z := by
  by_cases ha : ∀ j, p ∣ a j
  · left
    choose z hz using ha
    exact ⟨z, funext fun j => by simp [hz j]⟩
  · right
    push Not at ha
    obtain ⟨i, hi⟩ := ha
    have hcop : IsCoprime (a i) p :=
      (Int.isCoprime_iff_gcd_eq_one.mpr
        (Int.gcd_comm _ _ ▸ (Int.isCoprime_iff_gcd_eq_one.mp
          ((Prime.coprime_iff_not_dvd hp).mpr hi))))
    obtain ⟨u, v, huv⟩ := hcop
    have hdvd : ∀ j, p ∣ b j - u * b i * a j := by
      intro j
      have hm := dvd_minor_of_dvd_wedge h i j
      have : b j - u * b i * a j = (v * b j) * p + u * (a i * b j - a j * b i) := by
        linear_combination (-(b j)) * huv
      rw [this]
      exact dvd_add (dvd_mul_left _ _) (dvd_mul_of_dvd_right hm _)
    choose z hz using hdvd
    refine ⟨u * b i, z, funext fun j => ?_⟩
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    linear_combination hz j

/-- **One prime off the factor.** If `p` divides every coordinate of `a ∧ b`, then
`a ∧ b = p (a' ∧ b')` for integral `a', b'`. -/
theorem exists_wedge_eq_prime_smul {p : ℤ} (hp : Prime p) {a b : Fin 4 → ℤ}
    (h : ∀ k, p ∣ wedge a b k) : ∃ a' b' : Fin 4 → ℤ, wedge a b = p • wedge a' b' := by
  rcases exists_eq_of_dvd_wedge hp h with ⟨z, rfl⟩ | ⟨w, z, rfl⟩
  · exact ⟨z, b, wedge_smul_left _ _ _⟩
  · refine ⟨a, z, ?_⟩
    rw [wedge_add_right, wedge_smul_right, wedge_self, smul_zero, zero_add, wedge_smul_right]

/-- **Clearing an integral factor.** If `N c = a ∧ b` with `N ≠ 0`, then `c = a' ∧ b'` for
integral `a', b'`. -/
theorem exists_wedge_eq_of_smul_eq_wedge {c : Fin 6 → ℤ} :
    ∀ {N : ℤ}, N ≠ 0 → ∀ {a b : Fin 4 → ℤ}, N • c = wedge a b →
      ∃ a' b' : Fin 4 → ℤ, c = wedge a' b' := by
  intro N
  induction h : N.natAbs using Nat.strong_induction_on generalizing N with
  | _ n ih =>
    intro hN a b hab
    by_cases h1 : N.natAbs = 1
    · rcases Int.natAbs_eq_iff.mp h1 with hN1 | hN1
      · exact ⟨a, b, by simpa [hN1] using hab⟩
      · refine ⟨b, a, ?_⟩
        rw [wedge_swap, ← hab, hN1]; simp
    · obtain ⟨p, hp, hpN⟩ := Int.exists_prime_and_dvd h1
      obtain ⟨M, rfl⟩ := hpN
      have hdvd : ∀ k, p ∣ wedge a b k := fun k => by
        rw [← hab]; simp [mul_assoc]
      obtain ⟨a', b', hab'⟩ := exists_wedge_eq_prime_smul hp hdvd
      have hM : M • c = wedge a' b' := by
        have : p • (M • c) = p • wedge a' b' := by rw [smul_smul, hab, hab']
        exact smul_right_injective _ hp.ne_zero this
      have hM0 : M ≠ 0 := by rintro rfl; simp at hN
      have hlt : M.natAbs < n := by
        rw [← h, Int.natAbs_mul]
        have := Int.natAbs_pos.mpr hM0
        have h2 : 2 ≤ p.natAbs := by
          have := Int.natAbs_ne_zero.mpr hp.ne_zero
          have h1' : p.natAbs ≠ 1 := fun h' => hp.not_isUnit (Int.isUnit_iff_natAbs_eq.mpr h')
          omega
        nlinarith
      exact ih _ hlt rfl hM0 hM

/-- **Isotropic integral classes are decomposable over `ℤ`.** If `c ∈ ℤ⁶` has `c · c = 0`, then
`c = a ∧ b` with `a, b ∈ ℤ⁴`. -/
theorem exists_wedge_eq_of_pairing_self_eq_zero_int {c : Fin 6 → ℤ} (hc : pairing c c = 0) :
    ∃ a b : Fin 4 → ℤ, c = wedge a b := by
  by_cases h0 : c = 0
  · exact ⟨0, 0, by rw [h0, wedge_self]⟩
  have hP : c 0 * c 5 - c 1 * c 4 + c 2 * c 3 = 0 := by
    rw [pairing_self] at hc
    exact (mul_eq_zero.mp hc).resolve_left two_ne_zero
  obtain ⟨i, hi⟩ : ∃ i, c i ≠ 0 := by
    by_contra h
    push Not at h
    exact h0 (funext h)
  obtain ⟨a, b, hab⟩ := exists_smul_eq_wedge hP i
  exact exists_wedge_eq_of_smul_eq_wedge hi hab

lemma IsPrimitive.ne_zero {c : Fin 6 → ℤ} (hc : IsPrimitive c) : c ≠ 0 := by
  rintro rfl
  exact not_isUnit_zero (hc 0 0 (by simp))

/-- A class all of whose coordinates are divisible by a prime is not primitive. -/
lemma IsPrimitive.not_dvd {c : Fin 6 → ℤ} (hc : IsPrimitive c) {p : ℤ} (hp : Prime p) :
    ¬ ∀ k, p ∣ c k := by
  intro h
  choose y hy using h
  exact hp.not_isUnit (hc p y (funext fun k => by simp [hy k]))

/-- **A primitive class `a ∧ b` comes from independent vectors.** -/
theorem linearIndependent_of_wedge_ne_zero {a b : Fin 4 → ℤ} (h : wedge a b ≠ 0) :
    LinearIndependent ℤ ![a, b] := by
  rw [LinearIndependent.pair_iff]
  intro s t hst
  have hb : s • wedge a b = 0 := by
    rw [← wedge_smul_left, show s • a = -(t • b) from eq_neg_of_add_eq_zero_left hst,
      ← neg_smul, wedge_smul_left, wedge_self, smul_zero]
  have ha : t • wedge a b = 0 := by
    rw [← wedge_smul_right, show t • b = -(s • a) from eq_neg_of_add_eq_zero_right hst,
      ← neg_smul, wedge_smul_right, wedge_self, smul_zero]
  exact ⟨(smul_eq_zero.mp hb).resolve_right h, (smul_eq_zero.mp ha).resolve_right h⟩

/-- `span_ℤ {a, b}` is **saturated**: `m x ∈ span_ℤ {a, b}` with `m ≠ 0` forces
`x ∈ span_ℤ {a, b}`. -/
def IsSaturatedPlane (a b : Fin 4 → ℤ) : Prop :=
  ∀ (m : ℤ) (x : Fin 4 → ℤ), m ≠ 0 → m • x ∈ Submodule.span ℤ {a, b} →
    x ∈ Submodule.span ℤ {a, b}

/-- For a primitive `a ∧ b`, `p x ∈ span_ℤ {a, b}` with `p` prime forces `x ∈ span_ℤ {a, b}`. -/
lemma mem_span_of_prime_smul_mem {a b : Fin 4 → ℤ} (hc : IsPrimitive (wedge a b)) {p : ℤ}
    (hp : Prime p) {x : Fin 4 → ℤ} (hx : p • x ∈ Submodule.span ℤ {a, b}) :
    x ∈ Submodule.span ℤ {a, b} := by
  obtain ⟨s, t, hst⟩ := Submodule.mem_span_pair.mp hx
  by_cases hs : p ∣ s
  · by_cases ht : p ∣ t
    · obtain ⟨s', rfl⟩ := hs
      obtain ⟨t', rfl⟩ := ht
      have : p • x = p • (s' • a + t' • b) := by rw [← hst]; simp [smul_add, mul_smul]
      rw [smul_right_injective _ hp.ne_zero this]
      exact Submodule.mem_span_pair.mpr ⟨s', t', rfl⟩
    · exfalso
      -- `t (a ∧ b) = a ∧ (p x - s a) = p (a ∧ x)`
      have heq : t • wedge a b = p • wedge a x := by
        have hb : t • b = p • x - s • a := by rw [← hst]; abel
        rw [← wedge_smul_right, hb, sub_eq_add_neg, wedge_add_right, wedge_smul_right, ← neg_smul,
          wedge_smul_right, wedge_self, smul_zero, add_zero]
      refine hc.not_dvd hp fun k => ?_
      have hk : t * wedge a b k = p * wedge a x k := by simpa using congrFun heq k
      exact (hp.dvd_or_dvd (hk ▸ dvd_mul_right p _)).resolve_left ht
  · exfalso
    -- `s (a ∧ b) = (p x - t b) ∧ b = p (x ∧ b)`
    have heq : s • wedge a b = p • wedge x b := by
      have ha : s • a = p • x - t • b := by rw [← hst]; abel
      rw [← wedge_smul_left, ha, sub_eq_add_neg, wedge_add_left, wedge_smul_left, ← neg_smul,
        wedge_smul_left, wedge_self, smul_zero, add_zero]
    refine hc.not_dvd hp fun k => ?_
    have hk : s * wedge a b k = p * wedge x b k := by simpa using congrFun heq k
    exact (hp.dvd_or_dvd (hk ▸ dvd_mul_right p _)).resolve_left hs

/-- **The plane of a primitive class is saturated.** -/
theorem isSaturatedPlane_of_isPrimitive {a b : Fin 4 → ℤ} (hc : IsPrimitive (wedge a b)) :
    IsSaturatedPlane a b := by
  intro m
  induction h : m.natAbs using Nat.strong_induction_on generalizing m with
  | _ n ih =>
    intro x hm hx
    by_cases h1 : m.natAbs = 1
    · rcases Int.natAbs_eq_iff.mp h1 with rfl | rfl
      · simpa using hx
      · simpa using Submodule.neg_mem _ hx
    · obtain ⟨p, hp, m', rfl⟩ := Int.exists_prime_and_dvd h1
      have hm' : m' ≠ 0 := by rintro rfl; simp at hm
      have hx' : m' • x ∈ Submodule.span ℤ {a, b} :=
        mem_span_of_prime_smul_mem hc hp (by rwa [smul_smul])
      have hlt : m'.natAbs < n := by
        rw [← h, Int.natAbs_mul]
        have := Int.natAbs_pos.mpr hm'
        have h2 : 2 ≤ p.natAbs := by
          have := Int.natAbs_ne_zero.mpr hp.ne_zero
          have h1' : p.natAbs ≠ 1 := fun h' => hp.not_isUnit (Int.isUnit_iff_natAbs_eq.mpr h')
          omega
        nlinarith
      exact ih _ hlt m' rfl x hm' hx'

/-- **A primitive isotropic class is the class of a saturated plane.** If `c ∈ Λ² ℤ⁴` is primitive
with `c · c = 0`, then `c = a ∧ b` for linearly independent `a, b ∈ ℤ⁴` spanning a saturated
sublattice of rank two. -/
theorem exists_wedge_eq_of_isPrimitive {c : Fin 6 → ℤ} (hc : IsPrimitive c)
    (hcc : pairing c c = 0) :
    ∃ a b : Fin 4 → ℤ, c = wedge a b ∧ LinearIndependent ℤ ![a, b] ∧ IsSaturatedPlane a b := by
  obtain ⟨a, b, rfl⟩ := exists_wedge_eq_of_pairing_self_eq_zero_int hcc
  exact ⟨a, b, rfl, linearIndependent_of_wedge_ne_zero hc.ne_zero,
    isSaturatedPlane_of_isPrimitive hc⟩

/-- `a ∧ b ≠ 0` for linearly independent `a, b ∈ ℤ⁴`. -/
lemma wedge_ne_zero_of_linearIndependent {a b : Fin 4 → ℤ} (hli : LinearIndependent ℤ ![a, b]) :
    wedge a b ≠ 0 := by
  intro h0
  rw [LinearIndependent.pair_iff] at hli
  by_cases ha : a = 0
  · exact one_ne_zero (hli 1 0 (by simp [ha])).1
  obtain ⟨i, hi⟩ : ∃ i, a i ≠ 0 := by
    by_contra h; push Not at h; exact ha (funext h)
  have hm : ∀ j, a i * b j - a j * b i = 0 := fun j => by
    exact zero_dvd_iff.mp (dvd_minor_of_dvd_wedge (p := 0) (fun k => by simp [h0]) i j)
  have := (hli (b i) (-a i) (funext fun j => by
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
    linear_combination -(hm j))).2
  exact hi (neg_eq_zero.mp this)

/-- **Conversely, the class of a saturated plane is primitive** (and isotropic, by
`pairing_wedge_self`). -/
theorem isPrimitive_wedge {a b : Fin 4 → ℤ} (hli : LinearIndependent ℤ ![a, b])
    (hsat : IsSaturatedPlane a b) : IsPrimitive (wedge a b) := by
  intro k y hky
  by_contra hk
  have hk0 : k ≠ 0 := by
    rintro rfl
    exact wedge_ne_zero_of_linearIndependent hli (by simpa using hky)
  have hk1 : k.natAbs ≠ 1 := fun h => hk (Int.isUnit_iff_natAbs_eq.mpr h)
  obtain ⟨p, hp, hpk⟩ := Int.exists_prime_and_dvd hk1
  have hdvd : ∀ j, p ∣ wedge a b j := fun j => by
    rw [hky]; exact dvd_mul_of_dvd_left hpk _
  have hmem : ∀ z, p • z ∈ Submodule.span ℤ {a, b} → ∃ s t : ℤ, z = s • a + t • b := fun z hz =>
    Submodule.mem_span_pair.mp (hsat p z hp.ne_zero hz) |>.imp fun s ⟨t, h⟩ => ⟨t, h.symm⟩
  rw [LinearIndependent.pair_iff] at hli
  rcases exists_eq_of_dvd_wedge hp hdvd with ⟨z, hz⟩ | ⟨w, z, hz⟩
  · obtain ⟨s, t, hst⟩ := hmem z (hz ▸ Submodule.subset_span (by simp))
    have hrel : a = p • (s • a + t • b) := by rw [← hst]; exact hz
    have := (hli (1 - p * s) (-(p * t)) (by linear_combination (norm := module) hrel)).1
    exact hp.not_isUnit (IsUnit.of_mul_eq_one s (by linarith))
  · have hz' : p • z = b - w • a := by rw [hz]; abel
    obtain ⟨s, t, hst⟩ := hmem z (hz' ▸ Submodule.sub_mem _ (Submodule.subset_span (by simp))
      (Submodule.smul_mem _ _ (Submodule.subset_span (by simp))))
    have hrel : b = w • a + p • (s • a + t • b) := by rw [← hst]; exact hz
    have := (hli (-(w + p * s)) (1 - p * t) (by linear_combination (norm := module) hrel)).2
    exact hp.not_isUnit (IsUnit.of_mul_eq_one t (by linarith))

/-- **Lagrangian subtori, integrally.** A primitive class `c ∈ Λ² ℤ⁴` with `c · c = 0` is `a ∧ b`
for a basis of a saturated sublattice of rank two, and for a 2-form `κ` with coefficients in any
commutative ring (for instance `ℝ`) the plane of `a, b` is Lagrangian iff `κ · PD c = 0`. -/
theorem exists_wedge_eq_of_isPrimitive_and_isLagrangian_iff {c : Fin 6 → ℤ} (hc : IsPrimitive c)
    (hcc : pairing c c = 0) {S : Type*} [CommRing S] (κ : Fin 6 → S) :
    ∃ a b : Fin 4 → ℤ, c = wedge a b ∧ LinearIndependent ℤ ![a, b] ∧ IsSaturatedPlane a b ∧
      ((∀ x ∈ Submodule.span S {fun i => (a i : S), fun i => (b i : S)},
          ∀ y ∈ Submodule.span S {fun i => (a i : S), fun i => (b i : S)},
            formApply κ x y = 0) ↔
        pairing κ (pd fun k => (c k : S)) = 0) := by
  obtain ⟨a, b, rfl, hli, hsat⟩ := exists_wedge_eq_of_isPrimitive hc hcc
  refine ⟨a, b, rfl, hli, hsat, ?_⟩
  have hmap := wedge_map (Int.castRingHom S) a b
  simp only [eq_intCast] at hmap
  rw [isLagrangian_iff, hmap]

end Plucker
