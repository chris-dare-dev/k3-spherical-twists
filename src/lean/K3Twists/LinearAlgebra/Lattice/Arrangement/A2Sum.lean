/-
Copyright (c) 2026 Chris Dare. All rights reserved.
Released under the MIT license.
-/
import K3Twists.LinearAlgebra.Lattice.Arrangement.SignatureTwoOne
import Mathlib.Data.ZMod.Basic

/-!
# The lattices `A₂ ⊕ ⟨-n⟩` of discriminant 12, 18 and 36

On `ℤ³` let `q_n(a, b, c) = 2(a² - ab + b²) - nc²`, the orthogonal sum of the root lattice `A₂`
and a class of square `-n` (`Mukai.A2Sum.form`); its discriminant is `3n`. The lattice `A₂`
spanned by `λ₁`, `λ₂` lies in the numerical lattice of the Kuznetsov component of every cubic
fourfold, with the Mukai sign (Addington–Thomas, arXiv:1211.3758, §2), and the lattices here are
its extensions by one orthogonal class of square `-4`, `-6` or `-12`, of discriminant 12, 18 and
36. For `n > 0` each is a lattice of signature `(2, 1)` (`Mukai.A2Sum.signatureTwoOneModel`), so
the signature-`(2, 1)` wall layer applies to it, and these are its first lattice-level instances
that are not the Mukai lattice of a K3 surface.

* **`n = 4`, discriminant 12**: `(1, 0, 1)` is a root (`isRoot_four`), and there is no nonzero
  isotropic vector (`eq_zero_of_isotropic_four`). The roots `±λ + e`, with `λ` one of the six
  roots of `A₂` and `e = (0, 0, 1)`, form a hexagon; two adjacent ones, `(1, 0, 1)` and
  `-(1, 1, 1)`, have Gram matrix `[[-2, 3], [3, -2]]` (`pairing_hexagon_four`). Distinct roots that
  are not opposite pair to at least `3` in absolute value
  (`Mukai.SignatureTwoOneModel.three_le_abs`).
* **`n = 6`, discriminant 18**: no roots (`form_self_ne_neg_two_six`); `(2, 1, 1)` is isotropic,
  and every isotropic vector pairs with every vector to a multiple of `3`
  (`three_dvd_of_isotropic_six`), so a primitive isotropic vector has divisibility exactly `3`
  (`dvd_three_of_isotropic_six`, `pairing_isotropic_six`).
* **`n = 12`, discriminant 36**: no roots (`form_self_ne_neg_two_twelve`) and no nonzero isotropic
  vector (`eq_zero_of_isotropic_twelve`).

The proofs are descent modulo `2` and `3`: `a² - ab + b²` is `0` or `1` modulo `3`, and it is
even only when `a` and `b` are (`two_dvd_of_two_dvd_normA2`).

## Tags

lattice, A₂, discriminant, root, isotropic vector, cubic fourfold
-/

open Module

namespace Mukai.A2Sum

variable {R : Type*} [CommRing R]

/-- The pairing of `A₂ ⊕ ⟨-n⟩` on `R³`:
`2x₀y₀ - x₀y₁ - x₁y₀ + 2x₁y₁ - nx₂y₂`. -/
def pairing (n : R) (x y : Fin 3 → R) : R :=
  2 * x 0 * y 0 - x 0 * y 1 - x 1 * y 0 + 2 * x 1 * y 1 - n * x 2 * y 2

/-- The pairing of `A₂ ⊕ ⟨-n⟩` as a bilinear form. -/
def form (n : R) : LinearMap.BilinForm R (Fin 3 → R) :=
  LinearMap.mk₂ R (pairing n)
    (fun x x' y => by simp only [pairing, Pi.add_apply]; ring)
    (fun a x y => by simp only [pairing, Pi.smul_apply, smul_eq_mul]; ring)
    (fun x y y' => by simp only [pairing, Pi.add_apply]; ring)
    (fun a x y => by simp only [pairing, Pi.smul_apply, smul_eq_mul]; ring)

@[simp]
theorem form_apply (n : R) (x y : Fin 3 → R) : form n x y = pairing n x y :=
  rfl

theorem form_comm (n : R) (x y : Fin 3 → R) : form n x y = form n y x := by
  simp only [form_apply, pairing]
  ring

/-- The square of `(a, b, c)` is `2(a² - ab + b²) - nc²`. -/
theorem form_self (n : R) (x : Fin 3 → R) :
    form n x x = 2 * (x 0 ^ 2 - x 0 * x 1 + x 1 ^ 2) - n * x 2 ^ 2 := by
  simp only [form_apply, pairing]
  ring

/-! ### The real model -/

/-- The integral vectors as real vectors. -/
noncomputable def castHom : (Fin 3 → ℤ) →+ (Fin 3 → ℝ) :=
  (Int.castAddHom ℝ).compLeft (Fin 3)

@[simp]
theorem castHom_apply (x : Fin 3 → ℤ) (i : Fin 3) : castHom x i = x i :=
  rfl

/-- **`A₂ ⊕ ⟨-n⟩` has signature `(2, 1)`** for `n > 0`: `A₂` is positive definite and
`(0, 0, 1)` has negative square. -/
theorem sigPos_form {n : ℝ} (hn : 0 < n) : sigPos (form n).toQuadraticMap = 2 := by
  refine le_antisymm ?_ ?_
  · set e : Fin 3 → ℝ := ![0, 0, 1]
    have he : e ≠ 0 := fun h => by simpa [e] using congrFun h 2
    have hneg : ∀ x ∈ Submodule.span ℝ {e}, (form n).toQuadraticMap x ≤ 0 := by
      intro x hx
      obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hx
      simp only [LinearMap.BilinMap.toQuadraticMap_apply, form_self]
      simp [e]
      positivity
    have := QuadraticForm.sigPos_add_finrank_le_of_nonpos hneg
    rw [finrank_span_singleton he, Module.finrank_fin_fun] at this
    omega
  · refine Mukai.le_sigPos_of_forall_pos (form n) ![![1, 0, 0], ![0, 1, 0]] fun g hg => ?_
    have hg' : g 0 ≠ 0 ∨ g 1 ≠ 0 := by
      by_contra h
      push Not at h
      exact hg (funext fun i => by fin_cases i <;> simp [h.1, h.2])
    rw [form_self]
    simp only [Fin.sum_univ_two, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, mul_zero,
      mul_one, add_zero, zero_add]
    rcases hg' with h | h
    · nlinarith [sq_pos_of_ne_zero h, sq_nonneg (g 0 - g 1), sq_nonneg (g 1)]
    · nlinarith [sq_pos_of_ne_zero h, sq_nonneg (g 0 - g 1), sq_nonneg (g 0)]

/-- **`A₂ ⊕ ⟨-n⟩` is a lattice of signature `(2, 1)`** for `n > 0`, with the real model `ℝ³`. -/
theorem signatureTwoOneModel {n : ℤ} (hn : 0 < n) :
    Mukai.SignatureTwoOneModel (form n) (form (n : ℝ)) castHom where
  symm := form_comm _
  finrank_eq := Module.finrank_fin_fun ℝ
  sigPos_eq := sigPos_form (by exact_mod_cast hn)
  form_eq x y := by
    simp only [form_apply, pairing, castHom_apply]
    push_cast
    ring

/-! ### Descent -/

/-- `a² - ab + b²` is even only when `a` and `b` are. -/
theorem two_dvd_of_two_dvd_normA2 {a b : ℤ} (h : 2 ∣ a ^ 2 - a * b + b ^ 2) :
    2 ∣ a ∧ 2 ∣ b := by
  have key : ∀ x y : ZMod 2, x ^ 2 - x * y + y ^ 2 = 0 → x = 0 ∧ y = 0 := by decide
  have h' : ((a ^ 2 - a * b + b ^ 2 : ℤ) : ZMod 2) = 0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mpr (by exact_mod_cast h)
  push_cast at h'
  obtain ⟨ha, hb⟩ := key _ _ h'
  exact ⟨by exact_mod_cast (ZMod.intCast_zmod_eq_zero_iff_dvd a 2).mp ha,
    by exact_mod_cast (ZMod.intCast_zmod_eq_zero_iff_dvd b 2).mp hb⟩

/-- `a² - ab + b²` is `0` or `1` modulo `3`, and `0` only when `3 ∣ a + b`. -/
theorem normA2_mod_three (a b : ℤ) :
    ((a ^ 2 - a * b + b ^ 2 : ℤ) : ZMod 3) = 0 ∧ ((a + b : ℤ) : ZMod 3) = 0 ∨
      ((a ^ 2 - a * b + b ^ 2 : ℤ) : ZMod 3) = 1 := by
  have key : ∀ x y : ZMod 3, (x ^ 2 - x * y + y ^ 2 = 0 ∧ x + y = 0) ∨
      x ^ 2 - x * y + y ^ 2 = 1 := by decide
  push_cast
  exact key _ _

/-- `a² - ab + b²` is positive definite. -/
theorem eq_zero_of_normA2_eq_zero {a b : ℤ} (h : a ^ 2 - a * b + b ^ 2 = 0) : a = 0 ∧ b = 0 := by
  have hb : b = 0 := by nlinarith [sq_nonneg (2 * a - b), sq_nonneg b]
  subst hb
  exact ⟨by nlinarith [sq_nonneg a], rfl⟩

/-- **Descent**: for `k ≡ 2 (mod 4)`, `a² - ab + b² = kc²` has only the zero solution. Both `a`
and `b` are even, then so is `c`, and `(a/2, b/2, c/2)` is again a solution. -/
theorem eq_zero_of_normA2_eq_mul_sq {k : ℤ} (hk : k % 4 = 2) :
    ∀ (m : ℕ) (a b c : ℤ), c.natAbs = m → a ^ 2 - a * b + b ^ 2 = k * c ^ 2 →
      a = 0 ∧ b = 0 ∧ c = 0 := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro a b c hm h
    by_cases hc : c = 0
    · subst hc
      obtain ⟨ha, hb⟩ := eq_zero_of_normA2_eq_zero (by simpa using h)
      exact ⟨ha, hb, rfl⟩
    obtain ⟨j, rfl⟩ : ∃ j, k = 4 * j + 2 := ⟨k / 4, by omega⟩
    have h2 : 2 ∣ a ^ 2 - a * b + b ^ 2 := ⟨(2 * j + 1) * c ^ 2, by rw [h]; ring⟩
    obtain ⟨⟨a', rfl⟩, ⟨b', rfl⟩⟩ := two_dvd_of_two_dvd_normA2 h2
    have h' : 2 * (a' ^ 2 - a' * b' + b' ^ 2) = (2 * j + 1) * c ^ 2 :=
      mul_left_cancel₀ (two_ne_zero' ℤ) (by linear_combination h)
    have hc2 : 2 ∣ c := by
      have hd : (2 : ℤ) ∣ (2 * j + 1) * c ^ 2 := ⟨_, h'.symm⟩
      rcases (Int.prime_two.dvd_or_dvd hd) with hd | hd
      · exact absurd hd (by omega)
      · exact Int.prime_two.dvd_of_dvd_pow hd
    obtain ⟨c', rfl⟩ := hc2
    have h'' : a' ^ 2 - a' * b' + b' ^ 2 = (4 * j + 2) * c' ^ 2 :=
      mul_left_cancel₀ (two_ne_zero' ℤ) (by linear_combination h')
    have hc' : c' ≠ 0 := by rintro rfl; simp at hc
    have hlt : c'.natAbs < m := by
      rw [← hm, Int.natAbs_mul]
      have := Int.natAbs_pos.mpr hc'
      simp only [Int.reduceAbs]
      omega
    obtain ⟨-, -, hc0⟩ := ih _ hlt a' b' c' rfl h''
    exact absurd hc0 hc'

/-! ### Discriminant 12: `A₂ ⊕ ⟨-4⟩` -/

/-- `(1, 0, 1)` is a root of `A₂ ⊕ ⟨-4⟩`. -/
theorem isRoot_four : form (4 : ℤ) ![1, 0, 1] ![1, 0, 1] = -2 := by
  simp [pairing]

/-- **Two adjacent roots of the hexagon**: `(1, 0, 1)` and `-(1, 1, 1)` are roots of
`A₂ ⊕ ⟨-4⟩` with pairing `3`. -/
theorem pairing_hexagon_four :
    form (4 : ℤ) ![-1, -1, -1] ![-1, -1, -1] = -2 ∧ form (4 : ℤ) ![1, 0, 1] ![-1, -1, -1] = 3 := by
  constructor
  · simp [pairing]
  · simp [pairing]

/-- **`A₂ ⊕ ⟨-4⟩` has no nonzero isotropic vector.** -/
theorem eq_zero_of_isotropic_four {x : Fin 3 → ℤ} (h : form 4 x x = 0) : x = 0 := by
  rw [form_self] at h
  obtain ⟨h0, h1, h2⟩ := eq_zero_of_normA2_eq_mul_sq (k := 2) (by norm_num) _ (x 0) (x 1) (x 2)
    rfl (mul_left_cancel₀ (two_ne_zero' ℤ) (by linear_combination h))
  ext i
  fin_cases i <;> simp [h0, h1, h2]

/-! ### Discriminant 18: `A₂ ⊕ ⟨-6⟩` -/

/-- **`A₂ ⊕ ⟨-6⟩` has no roots**: `a² - ab + b² = 3c² - 1` is `2` modulo `3`. -/
theorem form_self_ne_neg_two_six (x : Fin 3 → ℤ) : form 6 x x ≠ -2 := by
  intro h
  rw [form_self] at h
  have h' : x 0 ^ 2 - x 0 * x 1 + x 1 ^ 2 = 3 * x 2 ^ 2 - 1 :=
    mul_left_cancel₀ (two_ne_zero' ℤ) (by linear_combination h)
  have hmod : ((x 0 ^ 2 - x 0 * x 1 + x 1 ^ 2 : ℤ) : ZMod 3) = -1 := by
    rw [h', Int.cast_sub, (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).mpr (by
      exact_mod_cast dvd_mul_right 3 _), Int.cast_one, zero_sub]
  rcases normA2_mod_three (x 0) (x 1) with ⟨h0, -⟩ | h1
  · exact absurd (h0.symm.trans hmod) (by decide)
  · exact absurd (h1.symm.trans hmod) (by decide)

/-- `(2, 1, 1)` is an isotropic vector of `A₂ ⊕ ⟨-6⟩`, and it pairs to `3` with `(1, 0, 0)`. -/
theorem pairing_isotropic_six :
    form (6 : ℤ) ![2, 1, 1] ![2, 1, 1] = 0 ∧ form (6 : ℤ) ![2, 1, 1] ![1, 0, 0] = 3 := by
  constructor
  · simp [pairing]
  · simp [pairing]

/-- **An isotropic vector of `A₂ ⊕ ⟨-6⟩` pairs with every vector to a multiple of `3`**: from
`a² - ab + b² = 3c²`, `3 ∣ a + b`, and the pairing is
`(2a - b)y₀ + (2b - a)y₁ - 6cy₂ = 3((a - k)y₀ + (b - k)y₁ - 2cy₂)` with `a + b = 3k`. -/
theorem three_dvd_of_isotropic_six {x : Fin 3 → ℤ} (h : form 6 x x = 0) (y : Fin 3 → ℤ) :
    3 ∣ form 6 x y := by
  rw [form_self] at h
  have h' : x 0 ^ 2 - x 0 * x 1 + x 1 ^ 2 = 3 * x 2 ^ 2 :=
    mul_left_cancel₀ (two_ne_zero' ℤ) (by linear_combination h)
  have hab : (3 : ℤ) ∣ x 0 + x 1 := by
    have hmod : ((x 0 ^ 2 - x 0 * x 1 + x 1 ^ 2 : ℤ) : ZMod 3) = 0 := by
      rw [h']
      exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).mpr (by exact_mod_cast dvd_mul_right 3 _)
    rcases normA2_mod_three (x 0) (x 1) with ⟨-, h0⟩ | h1
    · exact_mod_cast (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).mp h0
    · exact absurd (h1.symm.trans hmod) (by decide)
  obtain ⟨k, hk⟩ := hab
  refine ⟨(x 0 - k) * y 0 + (x 1 - k) * y 1 - 2 * x 2 * y 2, ?_⟩
  simp only [form_apply, pairing]
  linear_combination (-(y 0) - y 1) * hk

/-- **A primitive isotropic vector of `A₂ ⊕ ⟨-6⟩` has divisibility `3`**: every common divisor
`m` of its pairings divides `3`. Primitivity is the existence of an integral functional with
value `1`. The pairings with the basis give `m ∣ 3a`, `m ∣ 3b`, `m ∣ 6c`, so `m ∣ 6`; an even `m`
would make `a`, `b` and then `c` even. -/
theorem dvd_three_of_isotropic_six {x : Fin 3 → ℤ} (h : form 6 x x = 0) {u : Fin 3 → ℤ}
    (hu : u 0 * x 0 + u 1 * x 1 + u 2 * x 2 = 1) {m : ℤ} (hm : ∀ y, m ∣ form 6 x y) : m ∣ 3 := by
  have h0 := hm ![1, 0, 0]
  have h1 := hm ![0, 1, 0]
  have h2 := hm ![0, 0, 1]
  simp only [form_apply, pairing, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons, mul_zero, mul_one, sub_zero, zero_sub, add_zero] at h0 h1 h2
  have h3a : m ∣ 3 * x 0 := by
    have := dvd_add (h0.mul_left 2) h1
    convert this using 1
    ring
  have h3b : m ∣ 3 * x 1 := by
    have := dvd_add h0 (h1.mul_left 2)
    convert this using 1
    ring
  have h6c : m ∣ 6 * x 2 := dvd_neg.mp h2
  have h6 : m ∣ 6 := by
    have := dvd_add (dvd_add (h3a.mul_left (2 * u 0)) (h3b.mul_left (2 * u 1))) (h6c.mul_left (u 2))
    convert this using 1
    linear_combination (-6) * hu
  have hodd : ¬(2 : ℤ) ∣ m := by
    intro h2m
    have ha : (2 : ℤ) ∣ x 0 := by
      have h' := dvd_sub (dvd_mul_right 2 (x 1)) (dvd_trans h2m h1)
      convert h' using 1
      ring
    have hb : (2 : ℤ) ∣ x 1 := by
      have h' := dvd_sub (dvd_mul_right 2 (x 0)) (dvd_trans h2m h0)
      convert h' using 1
      ring
    obtain ⟨a', ha'⟩ := ha
    obtain ⟨b', hb'⟩ := hb
    rw [form_self, ha', hb'] at h
    have hc : (2 : ℤ) ∣ x 2 := by
      have hd : (2 : ℤ) ∣ 3 * x 2 ^ 2 := ⟨2 * (a' ^ 2 - a' * b' + b' ^ 2),
        mul_left_cancel₀ (two_ne_zero' ℤ) (by linear_combination -h)⟩
      rcases Int.prime_two.dvd_or_dvd hd with hd | hd
      · norm_num at hd
      · exact Int.prime_two.dvd_of_dvd_pow hd
    obtain ⟨c', hc'⟩ := hc
    have : (2 : ℤ) ∣ 1 := ⟨u 0 * a' + u 1 * b' + u 2 * c', by
      linear_combination -hu + u 0 * ha' + u 1 * hb' + u 2 * hc'⟩
    norm_num at this
  have hm6 : m.natAbs ∣ 6 := by exact_mod_cast Int.natAbs_dvd_natAbs.mpr h6
  have hm2 : ¬2 ∣ m.natAbs := fun h' => hodd (Int.natAbs_dvd_natAbs.mp (by exact_mod_cast h'))
  have : m.natAbs ∣ 3 := by
    have hle : m.natAbs ≤ 6 := Nat.le_of_dvd (by norm_num) hm6
    interval_cases hm : m.natAbs <;> simp_all
  exact Int.natAbs_dvd_natAbs.mp (by exact_mod_cast this)

/-! ### Discriminant 36: `A₂ ⊕ ⟨-12⟩` -/

/-- **`A₂ ⊕ ⟨-12⟩` has no roots**: `a² - ab + b² = 6c² - 1` is `2` modulo `3`. -/
theorem form_self_ne_neg_two_twelve (x : Fin 3 → ℤ) : form 12 x x ≠ -2 := by
  intro h
  rw [form_self] at h
  have h' : x 0 ^ 2 - x 0 * x 1 + x 1 ^ 2 = 3 * (2 * x 2 ^ 2) - 1 :=
    mul_left_cancel₀ (two_ne_zero' ℤ) (by linear_combination h)
  have hmod : ((x 0 ^ 2 - x 0 * x 1 + x 1 ^ 2 : ℤ) : ZMod 3) = -1 := by
    rw [h', Int.cast_sub, (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).mpr (by
      exact_mod_cast dvd_mul_right 3 _), Int.cast_one, zero_sub]
  rcases normA2_mod_three (x 0) (x 1) with ⟨h0, -⟩ | h1
  · exact absurd (h0.symm.trans hmod) (by decide)
  · exact absurd (h1.symm.trans hmod) (by decide)

/-- **`A₂ ⊕ ⟨-12⟩` has no nonzero isotropic vector.** -/
theorem eq_zero_of_isotropic_twelve {x : Fin 3 → ℤ} (h : form 12 x x = 0) : x = 0 := by
  rw [form_self] at h
  obtain ⟨h0, h1, h2⟩ := eq_zero_of_normA2_eq_mul_sq (k := 6) (by norm_num) _ (x 0) (x 1) (x 2)
    rfl (mul_left_cancel₀ (two_ne_zero' ℤ) (by linear_combination h))
  ext i
  fin_cases i <;> simp [h0, h1, h2]

end Mukai.A2Sum
