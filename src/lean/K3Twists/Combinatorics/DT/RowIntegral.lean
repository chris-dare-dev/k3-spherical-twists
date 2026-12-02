/-
Copyright (c) 2026 Chris Dare. All rights reserved.
Released under the MIT license.
-/
import K3Twists.Combinatorics.DT.RowSeries

/-!
# The row integrals and the mass limits of a transported point

This file adds the geometric inputs of the row series `RowSeries.rowSeries`
(`Combinatorics/DT/RowSeries.lean`), which there is defined by the row rule.

**The rows.** That the rows `RowSeries.rows k m` are the coherent cohomology sheaves of
`z^k T₂^m k_x` is derived, not assumed: from the comparison triangles of the prefixes of the word
and the `Ext¹` vanishings between the sheaves of the rows, the cohomology of the transported point
is the row table (`CategoryTheory.Triangulated.TwistWordRowHypotheses.isRow_rows`), and its
charges are the row rule (`CategoryTheory.Triangulated.TwistWordRowHypotheses.map_rows`).

**The row integrals** (`RowSeries.RowIntegralHypotheses`). On `Y = X × T`, freeze each row `R_j`
(pushed forward to a fibre) as a quotient, fix the kernel `K`, the push-forward of
`B = 𝒪_{C_B}(-1)`, and take the nonsplit extensions `0 → K → H → R_j → 0` with the quotient
identified. The integral of a row is the Euler integral, with compact supports, of the Behrend
function of the ambient stack pulled back to this family; the framed Hall series
`RowIntegralHypotheses.framedSeries` sums the rows, each at the charge `c + γ` of its middle term.
The field `rowIntegral_eq` says that **a row with `r` summands integrates to `r`**: for `r = 1` the
family is a point whose middle sheaf is a rigid simple sheaf, smooth of weight `+1` on the
threefold; for `r = 2` it is a projective line on which a torus acts with two fixed points, each of
weight `+1` by the Joyce–Song direct-sum identity (Joyce–Song, *A theory of generalized
Donaldson–Thomas invariants*, Mem. Amer. Math. Soc. 217 (2012), Theorem 5.11), and the open orbit
contributes zero. **This statement has no published proof and no human review.** With it, the
framed series is the row series (`RowIntegralHypotheses.framedSeries_eq`), with coefficients
`4k - 2` and `2m - 2` at `c + 2d` and `c + 2b`.

**The mass limits** (`RowSeries.MassLimitHypotheses`). Along a family of stability conditions
`W⁻¹τ_t` with `t → 0`, `kt → κ` and `ℓt² → η`, in the chart where a disjoint sphere has mass one,
the spherical probes `B' = T₁T₂B` and `B` have the limiting masses `b + 2κ` and `b + 2κ + 2η`, for
the endpoint quotient mass `b`. The fields `tendsto_massB'` and `tendsto_massB` take these limits
from an argument on nested windings at finite ADE periods that **has no published proof and no
human review**. With them, the normalized coefficients of the row series are read by two
spherical coordinates (`MassLimitHypotheses.tendsto_first_sub`, `tendsto_second_sub`):

  `t [X^{c+2d}] S - 2 (m(B') - b) → 0`,  `t² [X^{c+2b}] S - 2 (m(B) - m(B')) → 0`,

so `lim t [X^{c+2d}] S = 2(μ(B') - b) = 4κ` and `lim t² [X^{c+2b}] S = 2(μ(B) - μ(B')) = 4η`.

## Real objects

The moduli stacks of sheaves on `X × T`, the Behrend function and Hall integration are not in
Mathlib or in the library, so `rowIntegral_eq` has no geometric instance; the instance
`RowIntegralHypotheses.ofLength` meets it by the value it asserts. The masses of `B` and `B'` need
the stability conditions of `D^b(X)` and its spherical twists, the 2-Calabi–Yau category that the
library does not have. The instance `MassLimitHypotheses.ofExactMasses` builds the mass limits
from the exact masses `b + 2k(t + t²)` and `b + 2k(t + t²) + 2ℓt²` on the reference arc, and
`K3TwistsTest/FramedFieldsModel.lean` evaluates it on the two families `(k, ℓ) = (n, n²)` and
`(2n, n²)` at `t = 1/n`, with normalized pairs `(4, 4)` and `(8, 4)`.
-/

open Filter Topology

namespace RowSeries

/-! ### The row integrals -/

/-- **The row integrals** of the transported point `z^k T₂^m k_x`: the Behrend-weighted Euler
integral of the nonsplit framed extensions of each row, with the field that a row with `r`
summands integrates to `r`. See the module docstring for the moduli problem. -/
structure RowIntegralHypotheses (k m : ℕ) where
  /-- The integral of the nonsplit framed extensions of a row, given by its degree and the
  charges of its summands. -/
  rowIntegral : ℤ × List Charge → ℤ
  /-- **A row with `r` summands integrates to `r`.** **This statement has no published proof and
  no human review.** -/
  rowIntegral_eq : ∀ r ∈ rows k m, rowIntegral r = r.2.length

namespace RowIntegralHypotheses

variable {k m : ℕ} (H : RowIntegralHypotheses k m)

/-- **The framed Hall series** of the transported point: the sum over the rows of the row
integral at the charge `c + γ` of the middle term. -/
noncomputable def framedSeries : Charge →₀ ℤ :=
  ((rows k m).map fun r => Finsupp.single (c + r.2.sum) (H.rowIntegral r)).sum

/-- **The framed series is the row series.** Uses the field `rowIntegral_eq`. -/
theorem framedSeries_eq : H.framedSeries = rowSeries k m := by
  unfold framedSeries rowSeries
  congr 1
  exact List.map_congr_left fun r hr => by rw [H.rowIntegral_eq r hr]

/-- **The closed form** of the framed series, for `k, m ≥ 1`. Uses the field `rowIntegral_eq`. -/
theorem framedSeries_eq_closed (hk : 1 ≤ k) (hm : 1 ≤ m) :
    H.framedSeries = Finsupp.single (c + (d - f)) (1 : ℤ) +
      Finsupp.single (c + 2 • d) (4 * (k : ℤ) - 2) + Finsupp.single (c + (d + b)) (2 : ℤ) +
      Finsupp.single (c + 2 • b) (2 * (m : ℤ) - 2) + Finsupp.single (c + b) (1 : ℤ) := by
  rw [H.framedSeries_eq, rowSeries_eq hk hm]

/-- **The framed series reads the windings**: `4k = [X^{c+2d}] S + 2` and
`2m = [X^{c+2b}] S + 2`. Uses the field `rowIntegral_eq`. -/
theorem windings_eq (hk : 1 ≤ k) (hm : 1 ≤ m) :
    4 * (k : ℤ) = H.framedSeries (c + 2 • d) + 2 ∧
      2 * (m : ℤ) = H.framedSeries (c + 2 • b) + 2 := by
  rw [H.framedSeries_eq, rowSeries_apply_first hk hm, rowSeries_apply_second hk hm]
  constructor <;> ring

/-- **The consistency model**: the integral of a row is its number of summands. -/
def ofLength (k m : ℕ) : RowIntegralHypotheses k m where
  rowIntegral r := r.2.length
  rowIntegral_eq _ _ := rfl

end RowIntegralHypotheses

/-! ### The mass limits -/

/-- **The mass limits of two spherical probes** along a positive two-scale family: the reference
parameter `t → 0`, the windings `k, ℓ ≥ 1` with speeds `kt → κ` and `ℓt² → η`, and the masses of
`B' = T₁T₂B` and `B` with the limits `b + 2κ` and `b + 2κ + 2η`. See the module docstring for the
source of the two limit fields. -/
structure MassLimitHypotheses {ι : Type*} (l : Filter ι) where
  /-- The reference parameter `t`: the masses of the two simples are `t` and `t²`. -/
  t : ι → ℝ
  /-- The outer winding `k`. -/
  k : ι → ℕ
  /-- The inner winding `ℓ`, with `m = 2ℓ` inner letters. -/
  ℓ : ι → ℕ
  /-- The speed `κ = lim kt`. -/
  κ : ℝ
  /-- The speed `η = lim ℓt²`. -/
  η : ℝ
  /-- The endpoint quotient mass `b` of `B`. -/
  bref : ℝ
  /-- The mass of `B' = T₁T₂B`. -/
  massB' : ι → ℝ
  /-- The mass of `B`. -/
  massB : ι → ℝ
  one_le_k : ∀ n, 1 ≤ k n
  one_le_ℓ : ∀ n, 1 ≤ ℓ n
  tendsto_t : Tendsto t l (𝓝 0)
  tendsto_kt : Tendsto (fun n => (k n : ℝ) * t n) l (𝓝 κ)
  tendsto_ℓt : Tendsto (fun n => (ℓ n : ℝ) * t n ^ 2) l (𝓝 η)
  /-- **The limiting mass of `B'`** is `b + 2κ`. **This statement has no published proof and no
  human review.** -/
  tendsto_massB' : Tendsto massB' l (𝓝 (bref + 2 * κ))
  /-- **The limiting mass of `B`** is `b + 2κ + 2η`. **This statement has no published proof and
  no human review.** -/
  tendsto_massB : Tendsto massB l (𝓝 (bref + 2 * κ + 2 * η))

namespace MassLimitHypotheses

variable {ι : Type*} {l : Filter ι} (M : MassLimitHypotheses l)

/-- **The first normalized coefficient is read by `B'`**:
`t [X^{c+2d}] S - 2 (m(B') - b) → 0`. Uses the field `tendsto_massB'`. -/
theorem tendsto_first_sub :
    Tendsto (fun n => M.t n * (rowSeries (M.k n) (2 * M.ℓ n) (c + 2 • d) : ℝ) -
      2 * (M.massB' n - M.bref)) l (𝓝 0) := by
  have h1 := tendsto_first (m := fun n => 2 * M.ℓ n) M.one_le_k
    (fun n => by have := M.one_le_ℓ n; omega) M.tendsto_t M.tendsto_kt
  have h2 := (M.tendsto_massB'.sub_const M.bref).const_mul 2
  have := h1.sub h2
  convert this using 2
  ring

/-- **The second normalized coefficient is read by `B` and `B'`**:
`t² [X^{c+2b}] S - 2 (m(B) - m(B')) → 0`. Uses the fields `tendsto_massB` and `tendsto_massB'`. -/
theorem tendsto_second_sub :
    Tendsto (fun n => M.t n ^ 2 * (rowSeries (M.k n) (2 * M.ℓ n) (c + 2 • b) : ℝ) -
      2 * (M.massB n - M.massB' n)) l (𝓝 0) := by
  have h1 := tendsto_second M.one_le_k M.one_le_ℓ M.tendsto_t M.tendsto_ℓt
  have h2 := (M.tendsto_massB.sub M.tendsto_massB').const_mul 2
  have := h1.sub h2
  convert this using 2
  ring

/-- **The normalized pair is `(4κ, 4η)`**, and it equals twice the two mass differences of the
limits: `lim t [X^{c+2d}] S = 2(μ(B') - b)` and `lim t² [X^{c+2b}] S = 2(μ(B) - μ(B'))`. Uses the
fields `tendsto_massB` and `tendsto_massB'`. -/
theorem tendsto_pair :
    Tendsto (fun n => M.t n * (rowSeries (M.k n) (2 * M.ℓ n) (c + 2 • d) : ℝ)) l
        (𝓝 (2 * ((M.bref + 2 * M.κ) - M.bref))) ∧
      Tendsto (fun n => M.t n ^ 2 * (rowSeries (M.k n) (2 * M.ℓ n) (c + 2 • b) : ℝ)) l
        (𝓝 (2 * ((M.bref + 2 * M.κ + 2 * M.η) - (M.bref + 2 * M.κ)))) := by
  constructor
  · have := M.tendsto_first_sub.add ((M.tendsto_massB'.sub_const M.bref).const_mul 2)
    simpa using this
  · have := M.tendsto_second_sub.add ((M.tendsto_massB.sub M.tendsto_massB').const_mul 2)
    simpa using this

/-- **The model of exact masses**: along any positive two-scale family, the masses
`m(B') = b + 2k(t + t²)` and `m(B) = b + 2k(t + t²) + 2ℓt²` of the reference arc have the limits
`b + 2κ` and `b + 2κ + 2η`. -/
noncomputable def ofExactMasses {t : ι → ℝ} {k ℓ : ι → ℕ} {κ η : ℝ} (bref : ℝ)
    (hk : ∀ n, 1 ≤ k n) (hℓ : ∀ n, 1 ≤ ℓ n) (ht : Tendsto t l (𝓝 0))
    (hκ : Tendsto (fun n => (k n : ℝ) * t n) l (𝓝 κ))
    (hη : Tendsto (fun n => (ℓ n : ℝ) * t n ^ 2) l (𝓝 η)) : MassLimitHypotheses l where
  t := t
  k := k
  ℓ := ℓ
  κ := κ
  η := η
  bref := bref
  massB' n := bref + 2 * k n * (t n + t n ^ 2)
  massB n := bref + 2 * k n * (t n + t n ^ 2) + 2 * ℓ n * t n ^ 2
  one_le_k := hk
  one_le_ℓ := hℓ
  tendsto_t := ht
  tendsto_kt := hκ
  tendsto_ℓt := hη
  tendsto_massB' := by
    have h : Tendsto (fun n => bref + 2 * ((k n : ℝ) * t n) + 2 * ((k n : ℝ) * t n) * t n) l
        (𝓝 (bref + 2 * κ + 2 * κ * 0)) :=
      ((tendsto_const_nhds.add (hκ.const_mul 2)).add ((hκ.const_mul 2).mul ht))
    simp only [mul_zero, add_zero] at h
    convert h using 2
    ring
  tendsto_massB := by
    have h : Tendsto (fun n => bref + 2 * ((k n : ℝ) * t n) + 2 * ((k n : ℝ) * t n) * t n +
        2 * ((ℓ n : ℝ) * t n ^ 2)) l (𝓝 (bref + 2 * κ + 2 * κ * 0 + 2 * η)) :=
      ((tendsto_const_nhds.add (hκ.const_mul 2)).add ((hκ.const_mul 2).mul ht)).add
        (hη.const_mul 2)
    simp only [mul_zero, add_zero] at h
    convert h using 2
    ring

end MassLimitHypotheses

end RowSeries
