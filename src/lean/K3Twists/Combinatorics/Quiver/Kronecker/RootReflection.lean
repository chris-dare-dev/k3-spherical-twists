/-
Copyright (c) 2026 Chris Dare. All rights reserved.
Released under the MIT license.
-/
import K3Twists.Combinatorics.Quiver.Kronecker.RealRoots
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Tactic.IntervalCases

/-!
# Real roots of the Kronecker quiver: all `g`, slopes and simple reflections

This file completes the description of the positive real roots of the `g`-Kronecker quiver,
the nonnegative integer solutions of `q(a, b) = a² + b² - gab = 1`, and records how the two
simple reflections act on them.

* `realRoot_iff_of_g_eq_zero`, `realRoot_iff_of_g_eq_one`: for `g = 0` the real roots are
  `(1, 0)` and `(0, 1)`; for `g = 1` they are `(1, 0)`, `(1, 1)` and `(0, 1)`. The case `g ≥ 2` is
  `realRoot_classification`.
* `L g m = (u_m, u_{m+1})`, the companion of `R g m = (u_{m+1}, u_m)`;
  `R_injective`, `L_injective`, `R_ne_L`: for `g ≥ 2` the roots `R_m`, `L_m` (`m ≥ 0`) are
  pairwise distinct.
* `slope v = v₂ / (v₁ + v₂)`, the slope of a dimension vector on the wall, and the chain
  `0 = μ(R₀) < μ(R₁) < … < 1/2 < … < μ(L₁) < μ(L₀) = 1` (`slope_R_lt_slope_R_succ`,
  `slope_R_lt_half`, `half_lt_slope_L`, `slope_L_succ_lt_slope_L`). Each step is Cassini's
  identity `u_{m+1}² - u_m u_{m+2} = 1`.
* `reflect₀ g (a, b) = (gb - a, b)` and `reflect₁ g (a, b) = (a, ga - b)`, the simple reflections
  of the root lattice: they are involutions, preserve `q`, and exchange the two families,
  `s₀(R_m) = L_{m-1}` and `s₁(R_m) = L_{m+1}` (`reflect₀_R`, `reflect₁_R`, `reflect₀_L`,
  `reflect₁_L`).
* `smul_L_add_smul_L`: the class `a L_m + b L_{m+1}`, whose coordinates are the multiplicities of
  the two simple objects in a sum of `a` copies of a stable object of class `L_m` and `b` copies
  of one of class `L_{m+1}`.

## Conventions

The vertex `0` carries the first coordinate. A reflection functor at vertex `0` changes the first
coordinate of a dimension vector by `reflect₀`; with this file's names the root `R_m` has larger
first coordinate and slope below `1/2`.

## Tags

Kronecker quiver, real root, Chebyshev, slope, simple reflection, Weyl group
-/

namespace Quiver.Kronecker

/-! ### Small `g` -/

/-- **The real roots for `g = 0`** are `(1, 0)` and `(0, 1)`. -/
theorem realRoot_iff_of_g_eq_zero {a b : ℤ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    kroneckerForm 0 a b = 1 ↔ (a = 1 ∧ b = 0) ∨ (a = 0 ∧ b = 1) := by
  unfold kroneckerForm
  constructor
  · intro h
    have ha1 : a ≤ 1 := by nlinarith
    have hb1 : b ≤ 1 := by nlinarith
    interval_cases a <;> interval_cases b <;> simp_all
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> norm_num

/-- **The real roots for `g = 1`** are `(1, 0)`, `(1, 1)` and `(0, 1)`. -/
theorem realRoot_iff_of_g_eq_one {a b : ℤ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    kroneckerForm 1 a b = 1 ↔ (a = 1 ∧ b = 0) ∨ (a = 1 ∧ b = 1) ∨ (a = 0 ∧ b = 1) := by
  unfold kroneckerForm
  constructor
  · intro h
    have ha1 : a ≤ 1 := by nlinarith [sq_nonneg (a - b), sq_nonneg (a - 2 * b)]
    have hb1 : b ≤ 1 := by nlinarith [sq_nonneg (a - b), sq_nonneg (b - 2 * a)]
    interval_cases a <;> interval_cases b <;> simp_all
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> norm_num

/-! ### The two families of roots -/

/-- The root `L_m = (u_m, u_{m+1})`, the mirror image of `R_m`, for every integer `m`. -/
noncomputable def L (g m : ℤ) : ℤ × ℤ := (u g m, u g (m + 1))

@[simp] lemma R_fst (g m : ℤ) : (R g m).1 = u g (m + 1) := rfl
@[simp] lemma R_snd (g m : ℤ) : (R g m).2 = u g m := rfl
@[simp] lemma L_fst (g m : ℤ) : (L g m).1 = u g m := rfl
@[simp] lemma L_snd (g m : ℤ) : (L g m).2 = u g (m + 1) := rfl

/-- `L_m` is a real root for every integer `m`. -/
lemma kroneckerForm_L (g m : ℤ) : kroneckerForm g (L g m).1 (L g m).2 = 1 := by
  rw [kroneckerForm_comm]; exact kroneckerForm_R g m

/-- **The positive real roots for `g ≥ 2`**, as a statement about `R` and `L`. -/
theorem realRoot_iff_R_or_L {g : ℤ} (hg : 2 ≤ g) {v : ℤ × ℤ} (h1 : 0 ≤ v.1) (h2 : 0 ≤ v.2) :
    kroneckerForm g v.1 v.2 = 1 ↔ ∃ m : ℕ, v = R g m ∨ v = L g m := by
  rw [realRoot_classification hg h1 h2]
  refine exists_congr fun m => or_congr ?_ ?_ <;>
    simp [R, L, Prod.ext_iff]

lemma u_injective_nat {g : ℤ} (hg : 2 ≤ g) {m n : ℕ} (h : u g m = u g n) : m = n := by
  rcases lt_trichotomy m n with hmn | rfl | hmn
  · exact absurd h (u_strictMono_nat hg hmn).ne
  · rfl
  · exact absurd h (u_strictMono_nat hg hmn).ne'

/-- For `g ≥ 2` the roots `R_m`, `m ≥ 0`, are pairwise distinct. -/
theorem R_injective {g : ℤ} (hg : 2 ≤ g) : Function.Injective fun m : ℕ => R g m := by
  intro m n h
  exact u_injective_nat hg (congrArg Prod.snd h)

/-- For `g ≥ 2` the roots `L_m`, `m ≥ 0`, are pairwise distinct. -/
theorem L_injective {g : ℤ} (hg : 2 ≤ g) : Function.Injective fun m : ℕ => L g m := by
  intro m n h
  exact u_injective_nat hg (congrArg Prod.fst h)

/-- For `g ≥ 2` no `R_m` equals an `L_n` (`m, n ≥ 0`): the first coordinate of `R_m` exceeds the
second, and the second coordinate of `L_n` exceeds the first. -/
theorem R_ne_L {g : ℤ} (hg : 2 ≤ g) (m n : ℕ) : R g m ≠ L g n := by
  intro h
  have h1 : u g ((m : ℤ) + 1) = u g n := congrArg Prod.fst h
  have h2 : u g m = u g ((n : ℤ) + 1) := congrArg Prod.snd h
  have a := u_strictMono_nat hg (Nat.lt_succ_self m)
  have b := u_strictMono_nat hg (Nat.lt_succ_self n)
  push_cast at a b
  omega

/-! ### Slopes -/

/-- The **slope** `μ(v) = v₂ / (v₁ + v₂)` of a dimension vector, as a rational number. -/
def slope (v : ℤ × ℤ) : ℚ := (v.2 : ℚ) / (v.1 + v.2)

lemma u_pos_nat {g : ℤ} (hg : 2 ≤ g) (m : ℕ) : 0 < u g ((m : ℤ) + 1) := by
  have := u_strictMono_nat hg (Nat.zero_lt_succ m)
  push_cast at this
  simpa using this

lemma u_nonneg_nat {g : ℤ} (hg : 2 ≤ g) (m : ℕ) : 0 ≤ u g m := (u_nonneg_and_step hg m).1

lemma u_lt_u_succ_nat {g : ℤ} (hg : 2 ≤ g) (m : ℕ) : u g m < u g ((m : ℤ) + 1) := by
  have := u_strictMono_nat hg (Nat.lt_succ_self m)
  push_cast at this
  exact this

@[simp] lemma slope_R_zero (g : ℤ) : slope (R g 0) = 0 := by simp [slope, R]

@[simp] lemma slope_L_zero (g : ℤ) : slope (L g 0) = 1 := by simp [slope, L]

/-- `u_m u_{m+2} < u_{m+1}²`, the form of Cassini's identity which orders the slopes. -/
lemma u_mul_u_lt_sq (g m : ℤ) : u g m * u g (m + 2) < u g (m + 1) ^ 2 := by
  have := u_cassini g m; linarith

/-- **The slopes of the roots `R_m` increase.** -/
theorem slope_R_lt_slope_R_succ {g : ℤ} (hg : 2 ≤ g) (m : ℕ) :
    slope (R g m) < slope (R g ((m : ℤ) + 1)) := by
  have h0 := u_nonneg_nat hg m
  have h1 := u_pos_nat hg m
  have h2 := u_pos_nat hg (m + 1)
  have hc := u_mul_u_lt_sq g m
  push_cast at h2
  rw [show (m : ℤ) + 1 + 1 = m + 2 by ring] at h2
  simp only [slope, R_fst, R_snd, show (m : ℤ) + 1 + 1 = m + 2 by ring]
  rw [div_lt_div_iff₀ (by positivity) (by positivity)]
  have : (u g m : ℚ) * u g (m + 2) < (u g (m + 1) : ℚ) ^ 2 := by exact_mod_cast hc
  nlinarith

/-- **The slopes of the roots `L_m` decrease.** -/
theorem slope_L_succ_lt_slope_L {g : ℤ} (hg : 2 ≤ g) (m : ℕ) :
    slope (L g ((m : ℤ) + 1)) < slope (L g m) := by
  have h0 := u_nonneg_nat hg m
  have h1 := u_pos_nat hg m
  have h2 := u_pos_nat hg (m + 1)
  have hc := u_mul_u_lt_sq g m
  push_cast at h2
  rw [show (m : ℤ) + 1 + 1 = m + 2 by ring] at h2
  simp only [slope, L_fst, L_snd, show (m : ℤ) + 1 + 1 = m + 2 by ring]
  rw [div_lt_div_iff₀ (by positivity) (by positivity)]
  have : (u g m : ℚ) * u g (m + 2) < (u g (m + 1) : ℚ) ^ 2 := by exact_mod_cast hc
  nlinarith

/-- Every `R_m` has slope below `1/2`. -/
theorem slope_R_lt_half {g : ℤ} (hg : 2 ≤ g) (m : ℕ) : slope (R g m) < 1 / 2 := by
  have h0 := u_nonneg_nat hg m
  have h1 := u_lt_u_succ_nat hg m
  simp only [slope, R_fst, R_snd]
  have h0' : (0 : ℚ) ≤ u g m := by exact_mod_cast h0
  have h1' : (u g m : ℚ) < u g ((m : ℤ) + 1) := by exact_mod_cast h1
  rw [div_lt_iff₀ (by linarith)]
  linarith

/-- Every `L_m` has slope above `1/2`. -/
theorem half_lt_slope_L {g : ℤ} (hg : 2 ≤ g) (m : ℕ) : 1 / 2 < slope (L g m) := by
  have h0 := u_nonneg_nat hg m
  have h1 := u_lt_u_succ_nat hg m
  simp only [slope, L_fst, L_snd]
  have h0' : (0 : ℚ) ≤ u g m := by exact_mod_cast h0
  have h1' : (u g m : ℚ) < u g ((m : ℤ) + 1) := by exact_mod_cast h1
  rw [lt_div_iff₀ (by linarith)]
  linarith

/-- **The chain of slopes**: for `g ≥ 2` and `m, n ≥ 0`,
`μ(R_m) < μ(R_{m+1}) < 1/2 < μ(L_{n+1}) < μ(L_n)`; in particular every `R` lies below every
`L`. -/
theorem slope_R_lt_slope_L {g : ℤ} (hg : 2 ≤ g) (m n : ℕ) : slope (R g m) < slope (L g n) :=
  (slope_R_lt_half hg m).trans (half_lt_slope_L hg n)

/-- The slopes of the `R_m` are strictly increasing in `m`. -/
theorem slope_R_strictMono {g : ℤ} (hg : 2 ≤ g) :
    StrictMono fun m : ℕ => slope (R g m) :=
  strictMono_nat_of_lt_succ fun m => by
    simpa using slope_R_lt_slope_R_succ hg m

/-- The slopes of the `L_m` are strictly decreasing in `m`. -/
theorem slope_L_strictAnti {g : ℤ} (hg : 2 ≤ g) :
    StrictAnti fun m : ℕ => slope (L g m) :=
  strictAnti_nat_of_succ_lt fun m => by
    simpa using slope_L_succ_lt_slope_L hg m

/-! ### Simple reflections -/

/-- The simple reflection at vertex `0`: `(a, b) ↦ (gb - a, b)`. -/
def reflect₀ (g : ℤ) (v : ℤ × ℤ) : ℤ × ℤ := (g * v.2 - v.1, v.2)

/-- The simple reflection at vertex `1`: `(a, b) ↦ (a, ga - b)`. -/
def reflect₁ (g : ℤ) (v : ℤ × ℤ) : ℤ × ℤ := (v.1, g * v.1 - v.2)

@[simp] lemma reflect₀_reflect₀ (g : ℤ) (v : ℤ × ℤ) : reflect₀ g (reflect₀ g v) = v := by
  simp [reflect₀]

@[simp] lemma reflect₁_reflect₁ (g : ℤ) (v : ℤ × ℤ) : reflect₁ g (reflect₁ g v) = v := by
  simp [reflect₁]

/-- The reflections are additive. -/
lemma reflect₀_add (g : ℤ) (v w : ℤ × ℤ) :
    reflect₀ g (v + w) = reflect₀ g v + reflect₀ g w := by
  simp only [reflect₀, Prod.fst_add, Prod.snd_add, Prod.mk_add_mk]; congr 1; ring

lemma reflect₁_add (g : ℤ) (v w : ℤ × ℤ) :
    reflect₁ g (v + w) = reflect₁ g v + reflect₁ g w := by
  simp only [reflect₁, Prod.fst_add, Prod.snd_add, Prod.mk_add_mk]; congr 1; ring

/-- The reflections preserve the Tits form. -/
lemma kroneckerForm_reflect₀ (g : ℤ) (v : ℤ × ℤ) :
    kroneckerForm g (reflect₀ g v).1 (reflect₀ g v).2 = kroneckerForm g v.1 v.2 := by
  simp only [reflect₀, kroneckerForm]; ring

lemma kroneckerForm_reflect₁ (g : ℤ) (v : ℤ × ℤ) :
    kroneckerForm g (reflect₁ g v).1 (reflect₁ g v).2 = kroneckerForm g v.1 v.2 := by
  simp only [reflect₁, kroneckerForm]; ring

/-- `s₀(R_m) = L_{m-1}`. -/
theorem reflect₀_R (g m : ℤ) : reflect₀ g (R g m) = L g (m - 1) := by
  have h := u_add_one g m
  simp only [reflect₀, R, L, sub_add_cancel, Prod.mk.injEq, and_true]
  linarith

/-- `s₀(L_m) = R_{m+1}`. -/
theorem reflect₀_L (g m : ℤ) : reflect₀ g (L g m) = R g (m + 1) := by
  rw [show L g m = L g (m + 1 - 1) by ring_nf, ← reflect₀_R, reflect₀_reflect₀]

/-- `s₁(R_m) = L_{m+1}`. -/
theorem reflect₁_R (g m : ℤ) : reflect₁ g (R g m) = L g (m + 1) := by
  have h := u_add_one g (m + 1)
  rw [show m + 1 - 1 = m by ring] at h
  simp only [reflect₁, R, L, Prod.mk.injEq, true_and]
  rw [show m + 1 + 1 = m + 2 by ring] at h ⊢
  linarith

/-- `s₁(L_m) = R_{m-1}`. -/
theorem reflect₁_L (g m : ℤ) : reflect₁ g (L g m) = R g (m - 1) := by
  rw [show L g m = L g (m - 1 + 1) by ring_nf, ← reflect₁_R, reflect₁_reflect₁]

/-! ### Sums of two adjacent roots -/

/-- The class of `a` copies of an object of class `L_m` and `b` copies of one of class
`L_{m+1}`: its coordinates are `a u_m + b u_{m+1}` and `a u_{m+1} + b u_{m+2}`. -/
theorem smul_L_add_smul_L (g m a b : ℤ) :
    a • L g m + b • L g (m + 1) =
      (a * u g m + b * u g (m + 1), a * u g (m + 1) + b * u g (m + 2)) := by
  simp only [L, Prod.smul_mk, smul_eq_mul, Prod.mk_add_mk, show m + 1 + 1 = m + 2 by ring]

/-- The first values of `u` for `g = 6`: `0, 1, 6, 35, 204`. -/
lemma u_six_values : u 6 2 = 6 ∧ u 6 3 = 35 ∧ u 6 4 = 204 := by
  have h2 := u_two 6
  have h3 := u_add_one 6 2
  have h4 := u_add_one 6 3
  norm_num [h2] at h3
  norm_num [h2, h3] at h4
  exact ⟨h2, h3, h4⟩

/-- A numerical instance: for `g = 6`, `m = 2`, `a = 23115` and `b = 1` the second coordinate of
`a L_m + b L_{m+1}` is `23115 · 35 + 204 = 809229`. -/
example : ((23115 : ℤ) • L 6 2 + (1 : ℤ) • L 6 3) = (138725, 809229) := by
  obtain ⟨h2, h3, h4⟩ := u_six_values
  rw [show (3 : ℤ) = 2 + 1 by norm_num, smul_L_add_smul_L]
  norm_num [h2, h3, h4]

end Quiver.Kronecker
