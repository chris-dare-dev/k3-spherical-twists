/-
Copyright (c) 2026 Chris Dare. All rights reserved.
Released under the MIT license.
-/
import K3Twists.LinearAlgebra.Lattice.Arrangement.A2Sum
import K3Twists.LinearAlgebra.Lattice.Arrangement.Visibility

/-!
# The holes of `A₂ ⊕ ⟨-4⟩` and their visibility

The lattice `A₂ ⊕ ⟨-4⟩` (`Mukai.A2Sum.form 4`) is the numerical lattice of the Kuznetsov
component of a very general cubic fourfold of discriminant `12`. It has signature `(2, 1)`, its
vector `e = (0, 0, 1)` of square `-4` is the point fixed by the rotations of `A₂`, and its roots
are the holes of the disc of negative lines. This file describes the holes and decides which are
visible from `e` in the sense of `Mukai.SegmentClear`.

* `Mukai.A2Sum.isRoot_four_iff`: **the holes at height `c`** are the vectors `(a, b, c)` with
  `a² - ab + b² = 2c² - 1`, so the `A₂`-parts of the holes at height `c` are the vectors of `A₂`
  of norm `2c² - 1`;
* `Mukai.A2Sum.segmentClear_iff`: **a hole `m(a₀, b₀) + ce` with `(a₀, b₀)` coprime, `m > 0`
  and `c > 0` is visible from `e` exactly when `c` is the least positive height of a root in the
  direction `(a₀, b₀)`.** The segment from `e` to the hole lies in the plane of `e` and the hole,
  whose lattice is `ℤ(a₀, b₀, 0) ⊕ ℤe`, and the root equations `m²N = 2c² - 1`,
  `m'²N = 2c'² - 1` order the roots of the plane by height;
* `Mukai.A2Sum.segmentClear_of_primitive`: every hole with primitive `A₂`-part is visible;
* `Mukai.A2Sum.not_segmentClear_seven_zero_five`: the hole `7λ₁ + 5e`, from the Pell solution
  `(7, 5)` of `m² - 2c² = -1`, is hidden behind the hole `λ₁ + e` of the hexagon.

## References

Bayer–Lahoz–Macrì–Nuer–Perry–Stellari, *Stability conditions in families*, §29 (the Kuznetsov
component and its Mukai lattice); Hassett, *Special cubic fourfolds* (the discriminant `12`).

## Tags

cubic fourfold, Kuznetsov component, hole, visibility, root
-/

namespace Mukai.A2Sum

/-- The vector `e = (0, 0, 1)` of `A₂ ⊕ ⟨-4⟩ ⊗ ℝ`, of square `-4`: the point of the disc fixed by
the rotations of `A₂`. -/
def axis : Fin 3 → ℝ := ![0, 0, 1]

/-- The roots of `A₂ ⊕ ⟨-n⟩` as real vectors: the holes of the disc of negative lines. -/
noncomputable def roots (n : ℤ) : Set (Fin 3 → ℝ) := castHom '' {x | form n x x = -2}

theorem form_axis_self : form (4 : ℝ) axis axis = -4 := by
  simp [form_apply, pairing, axis]

theorem form_axis_castHom (n : ℝ) (x : Fin 3 → ℤ) : form n axis (castHom x) = -n * x 2 := by
  simp [form_apply, pairing, axis]

/-- **The holes at height `c`.** `(a, b, c)` is a root of `A₂ ⊕ ⟨-4⟩` exactly when
`a² - ab + b² = 2c² - 1`. -/
theorem isRoot_four_iff (a b c : ℤ) :
    form 4 ![a, b, c] ![a, b, c] = -2 ↔ a ^ 2 - a * b + b ^ 2 = 2 * c ^ 2 - 1 := by
  rw [form_self]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons]
  constructor <;> intro h <;> linarith

/-- No root of `A₂ ⊕ ⟨-4⟩` lies on the line of `e`. -/
theorem smul_axis_ne_of_mem_roots {v : Fin 3 → ℝ} (hv : v ∈ roots 4) (t : ℝ) : t • axis ≠ v := by
  obtain ⟨x, hx, rfl⟩ := hv
  intro h
  have h0 : (x 0 : ℝ) = 0 := by simpa [axis] using (congrFun h 0).symm
  have h1 : (x 1 : ℝ) = 0 := by simpa [axis] using (congrFun h 1).symm
  have h0' : x 0 = 0 := by exact_mod_cast h0
  have h1' : x 1 = 0 := by exact_mod_cast h1
  simp only [Set.mem_ofPred_eq, form_self, h0', h1'] at hx
  omega

theorem castHom_vec (a b c : ℤ) : castHom ![a, b, c] = ![(a : ℝ), b, c] := by
  funext i
  fin_cases i <;> simp

/-- The real roots have square `-2`. -/
theorem form_self_of_mem_roots {n : ℤ} {v : Fin 3 → ℝ} (hv : v ∈ roots n) :
    form (n : ℝ) v v = -2 := by
  obtain ⟨x, hx, rfl⟩ := hv
  have : form (n : ℝ) (castHom x) (castHom x) = form n x x := by
    simp only [form_apply, pairing, castHom_apply]
    push_cast
    ring
  rw [this]
  exact_mod_cast hx

/-- **Visibility of the holes of `A₂ ⊕ ⟨-4⟩` from `e`.** Let `(a₀, b₀)` be coprime, `m > 0`,
`c > 0`, and let `δ = (ma₀, mb₀, c)` be a root. The segment from `e` to `δ` is clear exactly
when every root `(m'a₀, m'b₀, c')` with `m', c' > 0` has `c ≤ c'`. -/
theorem segmentClear_iff {a₀ b₀ m c : ℤ} (hab : IsCoprime a₀ b₀) (hm : 0 < m) (hc : 0 < c)
    (hδ : form 4 ![m * a₀, m * b₀, c] ![m * a₀, m * b₀, c] = -2) :
    SegmentClear (roots 4) axis (castHom ![m * a₀, m * b₀, c]) ↔
      ∀ m' c' : ℤ, 0 < m' → 0 < c' →
        form 4 ![m' * a₀, m' * b₀, c'] ![m' * a₀, m' * b₀, c'] = -2 → c ≤ c' := by
  set N := a₀ ^ 2 - a₀ * b₀ + b₀ ^ 2 with hN
  have hNpos : 0 < N := by
    have hne : ¬(a₀ = 0 ∧ b₀ = 0) := by
      rintro ⟨rfl, rfl⟩
      exact not_isCoprime_zero_zero hab
    have hN0 : 0 ≤ N := by nlinarith [sq_nonneg (a₀ - b₀), sq_nonneg a₀, sq_nonneg b₀]
    rcases hN0.lt_or_eq with h | h
    · exact h
    · exact absurd (eq_zero_of_normA2_eq_zero h.symm) hne
  have hroot : ∀ k r : ℤ, form 4 ![k * a₀, k * b₀, r] ![k * a₀, k * b₀, r] = -2 ↔
      k ^ 2 * N = 2 * r ^ 2 - 1 := by
    intro k r
    rw [isRoot_four_iff]
    constructor <;> intro h <;> linear_combination h
  have hmN := (hroot m c).mp hδ
  have hm' : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  constructor
  · intro hclear m' c' hm'pos hc'pos hδ'
    by_contra hlt
    push Not at hlt
    have hm'N := (hroot m' c').mp hδ'
    have hlt' : m' < m := by
      have hcc : c' ^ 2 < c ^ 2 := pow_lt_pow_left₀ hlt hc'pos.le two_ne_zero
      have : m' ^ 2 * N < m ^ 2 * N := by linarith
      exact lt_of_pow_lt_pow_left₀ 2 hm.le (lt_of_mul_lt_mul_right this hNpos.le)
    -- `c'm > m'c`, from `2(c'm)² - 2(m'c)² = m² - m'²`
    have hid : 2 * (c' * m) ^ 2 - 2 * (m' * c) ^ 2 = m ^ 2 - m' ^ 2 := by
      linear_combination (-m ^ 2) * hm'N + m' ^ 2 * hmN
    have hcm : m' * c < c' * m := by
      by_contra h
      push Not at h
      nlinarith [mul_pos hm'pos hc, mul_pos hc'pos hm]
    have heq := hclear (castHom ![m' * a₀, m' * b₀, c']) ⟨_, hδ', rfl⟩
      ⟨((c' * m - m' * c : ℤ) : ℝ) / m, (m' : ℝ) / m,
        div_nonneg (by exact_mod_cast (sub_pos.mpr hcm).le) (by exact_mod_cast hm.le),
        div_nonneg (by exact_mod_cast hm'pos.le) (by exact_mod_cast hm.le), by
        funext i
        fin_cases i
        · simp [axis]; field_simp
        · simp [axis]; field_simp
        · simp [axis]; field_simp; ring⟩
    have := congrFun heq 2
    simp at this
    omega
  · intro hmin v hv hs
    obtain ⟨y, hy, rfl⟩ := hv
    obtain ⟨l, μ, hl, hμ, hyeq⟩ := hs
    have h0 : (y 0 : ℝ) = μ * (m * a₀) := by
      simpa [axis] using congrFun hyeq 0
    have h1 : (y 1 : ℝ) = μ * (m * b₀) := by
      simpa [axis] using congrFun hyeq 1
    have h2 : (y 2 : ℝ) = l + μ * c := by
      simpa [axis] using congrFun hyeq 2
    obtain ⟨u, w, huw⟩ := hab
    set k := u * y 0 + w * y 1 with hk
    have hkμ : (k : ℝ) = μ * m := by
      have huw' : (u : ℝ) * a₀ + w * b₀ = 1 := by exact_mod_cast huw
      rw [hk]
      push_cast
      rw [h0, h1]
      linear_combination μ * m * huw'
    have hy0 : y 0 = k * a₀ := by
      have : (y 0 : ℝ) = k * a₀ := by rw [h0, hkμ]; ring
      exact_mod_cast this
    have hy1 : y 1 = k * b₀ := by
      have : (y 1 : ℝ) = k * b₀ := by rw [h1, hkμ]; ring
      exact_mod_cast this
    have hyv : y = ![k * a₀, k * b₀, y 2] := by
      funext i
      fin_cases i <;> simp [hy0, hy1]
    have hyroot : k ^ 2 * N = 2 * y 2 ^ 2 - 1 := by
      rw [hyv] at hy
      exact (hroot k (y 2)).mp hy
    have hk0 : 0 ≤ k := by
      have : (0 : ℝ) ≤ k := by rw [hkμ]; positivity
      exact_mod_cast this
    have hkpos : 0 < k := by
      rcases hk0.lt_or_eq with h | h
      · exact h
      · rw [← h] at hyroot
        omega
    have hμpos : 0 < μ := by
      have : (0 : ℝ) < k := by exact_mod_cast hkpos
      rw [hkμ] at this
      exact pos_of_mul_pos_left this (by exact_mod_cast hm.le)
    have hrpos : 0 < y 2 := by
      have hc' : (0 : ℝ) < c := by exact_mod_cast hc
      have : (0 : ℝ) < y 2 := by rw [h2]; positivity
      exact_mod_cast this
    have hkc : k * c ≤ y 2 * m := by
      have : (k : ℝ) * c ≤ y 2 * m := by
        rw [h2, hkμ]
        nlinarith [mul_nonneg hl (by exact_mod_cast hm.le : (0 : ℝ) ≤ m)]
      exact_mod_cast this
    have hcr := hmin k (y 2) hkpos hrpos (by rw [hroot]; exact hyroot)
    have hid : 2 * (y 2 * m) ^ 2 - 2 * (k * c) ^ 2 = m ^ 2 - k ^ 2 := by
      linear_combination (-m ^ 2) * hyroot + k ^ 2 * hmN
    have hkm : k ≤ m := by
      have hsq : (k * c) ^ 2 ≤ (y 2 * m) ^ 2 :=
        pow_le_pow_left₀ (mul_pos hkpos hc).le hkc 2
      have : k ^ 2 ≤ m ^ 2 := by linarith
      exact (pow_le_pow_iff_left₀ hk0 hm.le two_ne_zero).mp this
    have hrc : y 2 ≤ c := by
      have : k ^ 2 * N ≤ m ^ 2 * N :=
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hk0 hkm 2) hNpos.le
      have : y 2 ^ 2 ≤ c ^ 2 := by linarith
      exact (pow_le_pow_iff_left₀ hrpos.le hc.le two_ne_zero).mp this
    have hr : y 2 = c := le_antisymm hrc hcr
    have hkm' : k = m := by
      rw [hr] at hyroot
      have : k ^ 2 = m ^ 2 := by
        have := hyroot.trans hmN.symm
        exact (mul_left_inj' hNpos.ne').mp this
      nlinarith
    rw [hyv, hr, hkm']

/-- **Every hole with primitive `A₂`-part is visible from `e`.** -/
theorem segmentClear_of_primitive {a₀ b₀ c : ℤ} (hab : IsCoprime a₀ b₀) (hc : 0 < c)
    (hδ : form 4 ![a₀, b₀, c] ![a₀, b₀, c] = -2) :
    SegmentClear (roots 4) axis (castHom ![a₀, b₀, c]) := by
  have h := segmentClear_iff (m := 1) hab one_pos hc (by simpa using hδ)
  simp only [one_mul] at h
  refine h.mpr fun m' c' hm' hc' hδ' => ?_
  rw [isRoot_four_iff] at hδ hδ'
  have : 1 ≤ m' ^ 2 := by nlinarith
  have hN : 0 ≤ a₀ ^ 2 - a₀ * b₀ + b₀ ^ 2 := by
    nlinarith [sq_nonneg (a₀ - b₀), sq_nonneg a₀, sq_nonneg b₀]
  have : c ^ 2 ≤ c' ^ 2 := by nlinarith
  nlinarith

/-- **A hidden hole.** `7λ₁ + 5e` is a root (`7² = 2·5² - 1`), but the hole `λ₁ + e` of the hexagon
lies on the segment from `e` to it. -/
theorem not_segmentClear_seven_zero_five :
    ¬SegmentClear (roots 4) axis (castHom ![7, 0, 5]) := by
  have h := segmentClear_iff (a₀ := 1) (b₀ := 0) (m := 7) (c := 5) isCoprime_one_left
    (by norm_num) (by norm_num) (by rw [isRoot_four_iff]; norm_num)
  simp only [mul_one, mul_zero] at h
  rw [h]
  intro hmin
  have := hmin 1 1 one_pos one_pos (by rw [isRoot_four_iff]; norm_num)
  omega

end Mukai.A2Sum
