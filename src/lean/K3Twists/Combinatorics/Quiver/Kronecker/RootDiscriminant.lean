/-
Copyright (c) 2026 Chris Dare. All rights reserved.
Released under the MIT license.
-/
import K3Twists.Combinatorics.Quiver.Kronecker.RealRoots
import Mathlib.Analysis.Real.Sqrt

/-!
# A real root of the Kronecker quiver from its pairing with one vertex

Let `(p, q)` be a real root of the quiver with two vertices and `g` arrows,
`p² + q² - g p q = 1`, and put `ν = p g - 2q`. In a lattice with classes `t`, `d` of square `-2`
and `⟨t, d⟩ = g`, the class `α = p t + q d` has `α² = -2(p² + q² - gpq) = -2`, and
`ν = ⟨α, d⟩` is its pairing with `d`. The **discriminant identity**
`ν² + 4p² - 4 = (pg)²` (`discriminant_eq_sq`) recovers `q` from `p` and `ν`: for `pg ≥ 0`,

```
q = (√(ν² + 4p² - 4) - ν) / 2        (eq_sqrt_discriminant).
```

In the count of the stable factors of a twisted object next to a root hyperplane, this is the
number of copies of the shifted spherical object which a member of class `α` contributes when it
meets that object with a second stable factor `Q` of class `t`. For `p = 1` it gives `q = g = -ν`
when `ν ≤ 0` (`eq_neg_of_fst_eq_one`); for `p ≥ 2` the integer `ν` can be positive: `g = 2`,
`(p, q) = (2, 1)` gives `ν = 2` (`discriminant_example`).
-/

namespace Quiver.Kronecker

/-- **The discriminant identity**: if `p² + q² - gpq = 1` then
`(pg - 2q)² + 4p² - 4 = (pg)²`. -/
theorem discriminant_eq_sq {g p q : ℤ} (h : kroneckerForm g p q = 1) :
    (p * g - 2 * q) ^ 2 + 4 * p ^ 2 - 4 = (p * g) ^ 2 := by
  unfold kroneckerForm at h
  linear_combination 4 * h

/-- **The second co-ordinate of a real root from its pairing.** If `p² + q² - gpq = 1`,
`ν = pg - 2q` and `pg ≥ 0`, then `q = (√(ν² + 4p² - 4) - ν) / 2`. -/
theorem eq_sqrt_discriminant {g p q : ℤ} (h : kroneckerForm g p q = 1) (hpg : 0 ≤ p * g) :
    (q : ℝ) = (Real.sqrt (((p * g - 2 * q : ℤ) : ℝ) ^ 2 + 4 * (p : ℝ) ^ 2 - 4) -
      ((p * g - 2 * q : ℤ) : ℝ)) / 2 := by
  have hd : (((p * g - 2 * q : ℤ) : ℝ) ^ 2 + 4 * (p : ℝ) ^ 2 - 4) = ((p * g : ℤ) : ℝ) ^ 2 := by
    exact_mod_cast discriminant_eq_sq h
  rw [hd, Real.sqrt_sq (by exact_mod_cast hpg)]
  push_cast
  ring

/-- For `p = 1` a real root has `q = g` or `q = 0`; with `ν = g - 2q ≤ 0` and `q ≥ 1`,
`q = g = -ν`. -/
theorem eq_neg_of_fst_eq_one {g q : ℤ} (h : kroneckerForm g 1 q = 1) (hq : 1 ≤ q) :
    q = g ∧ g - 2 * q = -g := by
  unfold kroneckerForm at h
  have : q * (q - g) = 0 := by linear_combination h
  rcases mul_eq_zero.1 this with h0 | h0
  · omega
  · constructor <;> linarith

/-- For two arrows the real root `(2, 1)` has positive pairing `ν = 2`. -/
theorem discriminant_example : kroneckerForm 2 2 1 = 1 ∧ (2 * 2 - 2 * 1 : ℤ) = 2 := by
  unfold kroneckerForm; norm_num

end Quiver.Kronecker
