/-
Copyright (c) 2026 Chris Dare. All rights reserved.
Released under the MIT license.
-/
import K3Twists.AlgebraicGeometry.Surface.K3.PeriodFormLimits
import K3Twists.AlgebraicGeometry.Surface.K3.PhaseOrder

/-!
# The heights at the large-volume cusp are attained

The heights of `AlgebraicGeometry/Surface/K3/HeightArithmetic.lean` and
`AlgebraicGeometry/Surface/K3/PhaseOrder.lean` are numbers above which a stability statement holds.
Here are the examples that show where the statements stop, as identities and inequalities between
the numbers `ξ` of the objects involved (`H² = 2d`, `a = dt²`, the phase increasing with `ξ`).

* **The height must grow with the rank.** For `k ≥ 1` the stable spherical bundle `S` of class
  `(dk² + 1, -kH, 1)`, of rank `r = dk² + 1`, has `ξ(S[1]) > ξ(𝒪[1])` at `b = k/2` for
  `1 < a < a* = 1 + dk²/4 = (r + 3)/4`, while `S[1] → 𝒪[1]` is a surjection in the heart.
* **The height must depend on the defect.** For a smooth rational curve `C` with `θ = H·C` and
  `γ = θ/(2d)`, `ξ(𝒪[1]) ≤ ξ(𝒪(-nC)[1])` iff `a ≤ 1 + bn/γ - db²`, which at `b = n/θ` is
  `1 + dn²/θ²`.
* **The constant `1/4` is attained** by `𝒪_D` for an integral curve `D ∈ |nH|`:
  `ξ(𝒪) ≥ ξ(𝒪_D)` at `b = -x` iff `a ≤ 1 + dx(n - x)`, and the maximum over `x` is `1 + dn²/4`.
* **The bound of example (B) is attained**: for `T_𝒪 𝒪_C(-2)`, `ξ(𝒪_C(-2)) > ξ(𝒪)` at every
  `b = -x < 0` once `a > 1 + d/θ²`, with equality at `a = 1 + d/θ²`, `x = 1/θ`.
* **The thresholds of the order of a bundle and a sheaf on a curve are attained**: for `ε = 1`,
  `ν > μ` and `a = 1 + d(ν - μ)²` the two phases agree at `b = ν`.

And two checks on the period forms: every `κ ∈ [0, 1]` occurs in the segment at `[R]`, and the
form `c₀(r + s)²` takes the value `c₀(en² + 2)²` on both families of classes.

Built by `lake test`.
-/

namespace K3TwistsTest.CuspHeightTests

open HeightArithmetic

/-! ### The height must grow with the rank -/

/-- `a* = 1 + dk²/4 = (r + 3)/4` for `r = dk² + 1`. -/
theorem astar_eq (d k : ℝ) : 1 + d * k ^ 2 / 4 = ((d * k ^ 2 + 1) + 3) / 4 := by ring

/-- `ξ(𝒪[1]) = (a - a*)/(dk)` at `b = k/2` (`μ = 0`, `ε = 1`, `x = k/2`). -/
theorem xi_unit_shift {d k : ℝ} (hd : d ≠ 0) (hk : k ≠ 0) (a : ℝ) :
    (a - d * (k / 2) ^ 2 - 1) / (2 * d * (k / 2)) = (a - (1 + d * k ^ 2 / 4)) / (d * k) := by
  field_simp
  ring

/-- `ξ(S[1]) = (a - a*)/(dk(1 + 2/r))` at `b = k/2`, for `S` of class `(r, -kH, 1)`,
`r = dk² + 1`, slope `-k/r` and `ε = 1/r²`, so `x = k/2 + k/r`. -/
theorem xi_bundle_shift {d k : ℝ} (hd : 0 < d) (hk : 0 < k) (a : ℝ) :
    let r := d * k ^ 2 + 1
    (a - d * (k / 2 + k / r) ^ 2 - 1 / r ^ 2) / (2 * d * (k / 2 + k / r)) =
      (a - (1 + d * k ^ 2 / 4)) / (d * k * (1 + 2 / r)) := by
  intro r
  have hr : 0 < r := by positivity
  have hr' : r ≠ 0 := hr.ne'
  have hrr : r = d * k ^ 2 + 1 := rfl
  have h2 : (2 : ℝ) + r ≠ 0 := by positivity
  field_simp
  rw [hrr]
  ring

/-- **Below `(r + 3)/4`, `S[1]` is destabilized by `𝒪[1]`**: for `1 < a < a*`,
`ξ(𝒪[1]) < ξ(S[1])` at `b = k/2`. -/
theorem xi_unit_lt_xi_bundle {d k a : ℝ} (hd : 0 < d) (hk : 0 < k)
    (ha : a < 1 + d * k ^ 2 / 4) :
    (a - (1 + d * k ^ 2 / 4)) / (d * k) <
      (a - (1 + d * k ^ 2 / 4)) / (d * k * (1 + 2 / (d * k ^ 2 + 1))) := by
  have hneg : a - (1 + d * k ^ 2 / 4) < 0 := by linarith
  have hdk : 0 < d * k := by positivity
  have hgt : d * k < d * k * (1 + 2 / (d * k ^ 2 + 1)) := by
    have : 0 < 2 / (d * k ^ 2 + 1) := by positivity
    nlinarith
  rw [div_lt_div_iff₀ hdk (hdk.trans hgt)]
  nlinarith

/-! ### The height must depend on the defect -/

/-- `ξ(𝒪[1]) ≤ ξ(𝒪(-nC)[1])` iff `a ≤ 1 + bn/γ - db²`, for `b > 0`, `γ > 0`, `n > 0` and
`x = b + nγ`. -/
theorem xi_le_iff {d b γ n a : ℝ} (hd : 0 < d) (hb : 0 < b) (hγ : 0 < γ) (hn : 0 < n) :
    (a - d * b ^ 2 - 1) / (2 * d * b) ≤
        (a - d * (b + n * γ) ^ 2 - 1 + n ^ 2 * (1 + d * γ ^ 2)) / (2 * d * (b + n * γ)) ↔
      a ≤ 1 + b * n / γ - d * b ^ 2 := by
  have hx : 0 < b + n * γ := by positivity
  rw [div_le_div_iff₀ (by positivity) (by positivity), ← sub_nonneg]
  have e : (a - d * (b + n * γ) ^ 2 - 1 + n ^ 2 * (1 + d * γ ^ 2)) * (2 * d * b) -
      (a - d * b ^ 2 - 1) * (2 * d * (b + n * γ)) =
      (2 * d * n * γ) * (1 + b * n / γ - d * b ^ 2 - a) := by
    field_simp
    ring
  rw [e, mul_nonneg_iff_of_pos_left (by positivity), sub_nonneg]

/-- At `b = n/θ`, `θ = 2dγ`, the bound is `1 + dn²/θ²`. -/
theorem height_defect_value {d γ n : ℝ} (hd : d ≠ 0) (hγ : γ ≠ 0) :
    let b := n / (2 * d * γ)
    1 + b * n / γ - d * b ^ 2 = 1 + d * n ^ 2 / (2 * d * γ) ^ 2 := by
  intro b
  simp only [b]
  field_simp
  ring

/-! ### The constant `1/4` is attained -/

/-- `ξ(𝒪) ≥ ξ(𝒪_D)` at `b = -x` iff `a ≤ 1 + dx(n - x)`, for `x > 0`; here `ξ(𝒪) =
(dx² + 1 - a)/(2dx)` and `ξ(𝒪_D) = ν - b = -n/2 + x`. -/
theorem xi_curve_le_iff {d n x a : ℝ} (hd : 0 < d) (hx : 0 < x) :
    -n / 2 + x ≤ (d * x ^ 2 + 1 - a) / (2 * d * x) ↔ a ≤ 1 + d * x * (n - x) := by
  rw [le_div_iff₀ (by positivity)]
  constructor <;> intro h <;> nlinarith

/-- The circle: `1 + dx(n - x) + d(n/2 - x)² = 1 + dn²/4`. -/
theorem curve_circle (d n x : ℝ) :
    1 + d * x * (n - x) + d * (n / 2 - x) ^ 2 = 1 + d * n ^ 2 / 4 := by
  ring

/-! ### The bound of example (B) -/

/-- Above `1 + d/θ²`, `ξ(𝒪_C(-2)) = -1/θ + x > ξ(𝒪)` at every `b = -x < 0`. -/
theorem xi_torsion_gt {d θ a x : ℝ} (hd : 0 < d) (hθ : 0 < θ) (ha : 1 + d / θ ^ 2 < a)
    (hx : 0 < x) : (d * x ^ 2 + 1 - a) / (2 * d * x) < -1 / θ + x := by
  rw [div_lt_iff₀ (show (0 : ℝ) < 2 * d * x by positivity)]
  have key : (-1 / θ + x) * (2 * d * x) - (d * x ^ 2 + 1 - a) =
      d * (x - 1 / θ) ^ 2 + (a - (1 + d / θ ^ 2)) := by
    field_simp
    ring
  have := mul_nonneg hd.le (sq_nonneg (x - 1 / θ))
  linarith

/-- At `a = 1 + d/θ²` and `x = 1/θ` the two phases agree. -/
theorem xi_torsion_eq {d θ : ℝ} (hd : d ≠ 0) (hθ : θ ≠ 0) :
    (d * (1 / θ) ^ 2 + 1 - (1 + d / θ ^ 2)) / (2 * d * (1 / θ)) = -1 / θ + 1 / θ := by
  field_simp
  ring

/-! ### The order of a bundle and a sheaf on a curve -/

/-- For `ε = 1`, `ν > μ`, `a = 1 + d(ν - μ)²` and `b = ν`, `ξ(G[1]) = ξ(T) = 0`. -/
theorem xi_threshold_attained {d μ ν : ℝ} (hμν : μ < ν) :
    (1 + d * (ν - μ) ^ 2 - d * (ν - μ) ^ 2 - 1) / (2 * d * (ν - μ)) = ν - (μ + (ν - μ)) := by
  have : ν - μ ≠ 0 := by linarith
  simp

/-- Above it, `ξ(G[1]) > ξ(T)` at every `b > μ`. -/
example {d μ ν a : ℝ} (hd : 0 < d) (ha : 1 + d * (ν - μ) ^ 2 < a) (x : ℝ) (hx : 0 < x) :
    ν - (μ + x) < (a - d * x ^ 2 - 1) / (2 * d * x) :=
  (xi_order_of_lt hd le_rfl ha).1 x hx

/-- Two bundles with `ε = ε' = 1`, `Δ = 1`, `d = 1` are ordered above `a = 1 + 1/4`. -/
example {z : ℝ} (hz : 1 < z) :
    (1 * (z - 1) ^ 2 + 1 - 2) / (2 * 1 * (z - 1)) < (1 * z ^ 2 + 1 - 2) / (2 * 1 * z) :=
  xi_sub_xi_of_lt one_pos one_pos le_rfl (by norm_num) hz

/-! ### Period forms -/

open MukaiVector

/-- **Every `κ ∈ [0, 1]` occurs.** The form `κ²(pt, ·)²`, from `a = (0, 0, κ)` and `b = 0`, is at
most `1` on every line-bundle class. -/
theorem segment_bound {d κ : ℝ} (hκ : |κ| ≤ 1) (j : ℤ) :
    pairing d ⟨0, 0, κ⟩ (lineBundle d (j : ℝ)) ^ 2 + pairing d 0 (lineBundle d (j : ℝ)) ^ 2 ≤
      1 := by
  have h0 : pairing d (0 : MukaiVector ℝ) (lineBundle d (j : ℝ)) = 0 := by
    simp [pairing, lineBundle]
  rw [h0]
  simp only [pairing, lineBundle]
  have : κ ^ 2 ≤ 1 := by nlinarith [abs_nonneg κ, sq_abs κ]
  nlinarith

/-- `c₀(r + s)²` takes the value `c₀(en² + 2)²` on `(1, n, en² + 1)` and on `(-en² - 1, n, -1)`:
the conclusion of `PeriodForm.quadForm_eq_of_lineBundle_twist` is consistent with its hypotheses.
-/
example (c₀ e : ℝ) (n : ℤ) :
    PeriodForm.quadForm c₀ 0 c₀ 0 (2 * c₀) 0 1 n (e * n ^ 2 + 1) = c₀ * (e * n ^ 2 + 2) ^ 2 ∧
      PeriodForm.quadForm c₀ 0 c₀ 0 (2 * c₀) 0 (-(e * n ^ 2) - 1) n (-1) =
        c₀ * (e * n ^ 2 + 2) ^ 2 := by
  constructor <;> simp only [PeriodForm.quadForm] <;> ring

end K3TwistsTest.CuspHeightTests
