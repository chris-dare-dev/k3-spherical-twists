/-
Copyright (c) 2026 Chris Dare. All rights reserved.
Released under the MIT license.
-/
import K3Twists.AlgebraicGeometry.Surface.K3.PicardRankOne.Visibility

/-!
# The two chambers of a line bundle: the clear sight lines

Let `X` be a K3 surface with `Pic X = ℤH`, `H² = 2d`, let `L = 𝒪_X(kH)` and `S = L[1]`, and let
`z = u + ia` with `a > 1/√d`. In the projective model the point of `z` is `p = (u, u² + a²)`, of
height `a²`, so `a > 1/√d` is `1 < d · height p`, and the cusp of the class of `T_S⁻¹(𝒪_x)` is
the point `(k, k²)` of the parabola. This file proves the lattice part of the description of the
two chambers on either side of the wall `u = k`:

* `cuspClear_of_one_lt`: if `1 < d · height p` and `p.1 ≠ k`, the straight segment from `p` to the
  cusp `(k, k²)` meets no puncture. This holds on the whole of each side of the wall, where
  `cuspClear_of_lt` gives it only for `|u - k| < d a²`;
* `rayClear_and_segmentClear_of_one_lt`: at such a point the upward ray, the sight line of the
  skyscraper sheaves, is clear, and so is the segment to the puncture of any root of rank one,
  the sight line of a shifted line bundle.

With `VisibilityHypotheses.stable_smul_point_iff_cuspClear` these are the clear sight lines which
make `T_S⁻¹(𝒪_x)` stable for `u > k` (and `T_S(𝒪_x)` for `u < k`), and with
`VisibilityHypotheses.stable_smul_point_iff_rayClear` and
`VisibilityHypotheses.stable_iff_segmentClear_and_sees` those which make `𝒪_x` and `S` stable; the
lifts to the sheets are not part of this file.

## Proof of the sight line to the cusp

A point of the segment from `p` to `(k, k²)` is `q = (1 - θ) p + θ (k, k²)`; put `s = 1 - θ`. Its
abscissa satisfies `q.1 - k = s (b - k)` and its height is `s h + θ s (b - k)²` by concavity. If it
is the puncture of a root `(r, c, s')` of rank `r ≥ 1`, then its height is `1/(dr²)` and
`q.1 - k = (c - kr)/r` with `c - kr` a nonzero integer, so `s² (b - k)² r² ≥ 1`. Multiplying the
height equation by `d r² s` gives `s = d r² s² h + d θ s² (b - k)² r² > r² s² + θ ≥ s² + (1 - s)`,
that is `(1 - s)² < 0`.

## Tags

K3 surface, Picard rank one, visibility, spherical twist, line bundle
-/

noncomputable section

namespace AlgebraicGeometry.K3.PicardRankOne

open MukaiVector

variable {d : ℤ}

/-- **The sight line to the cusp of an integer, on either side.** If `1 < d · height p` and the
abscissa of `p` is not the integer `k`, the straight segment from `p` to the cusp `(k, k²)` meets
no puncture. -/
theorem cuspClear_of_one_lt (hd : 0 < d) {p : ℝ × ℝ} (h : 1 < d * height p) {k : ℤ}
    (hk : p.1 ≠ k) : CuspClear d p k := by
  intro δ' hδ' hr' hmem
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hr1 : (1 : ℝ) ≤ δ'.r := by exact_mod_cast hr'
  have hr0 : (0 : ℝ) < δ'.r := by linarith
  rw [segment_eq_image] at hmem
  obtain ⟨θ, ⟨h0, h1⟩, hx⟩ := hmem
  have hheight := congrArg height hx
  rw [height_segment, height_puncture hd hδ' hr'.ne'] at hheight
  have hm0 : height ((k : ℝ), (k : ℝ) ^ 2) = 0 := by simp [height]
  rw [hm0, mul_zero, add_zero] at hheight
  set s : ℝ := 1 - θ with hs
  set X : ℝ := (p.1 - k) ^ 2 with hX
  have hpos : (0 : ℝ) < 1 / (d * (δ'.r : ℝ) ^ 2) := by positivity
  -- the obstacle is not the cusp, so `s > 0`
  have hs0 : 0 < s := by
    by_contra hle
    have hs' : s = 0 := by rw [hs] at hle ⊢; linarith
    have : s * height p + θ * s * X = 0 := by rw [hs']; ring
    linarith
  -- the abscissa: `q.1 - k = s (b - k)`, and `|q.1 - k| ≥ 1/r`
  have hx1 := congrArg Prod.fst hx
  simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul] at hx1
  have hdiff : (puncture d δ').1 - k = s * (p.1 - k) := by rw [← hx1, hs]; ring
  have hfrac : (puncture d δ').1 - k = ((δ'.c - k * δ'.r : ℤ) : ℝ) / δ'.r := by
    simp only [puncture_eq]
    push_cast
    field_simp
  have hn : (δ'.c - k * δ'.r : ℤ) ≠ 0 := by
    intro h0
    have : (puncture d δ').1 - k = 0 := by rw [hfrac, h0]; simp
    rw [hdiff] at this
    rcases mul_eq_zero.mp this with h | h
    · linarith
    · exact hk (by linarith)
  have hn1 : (1 : ℝ) ≤ ((δ'.c - k * δ'.r : ℤ) : ℝ) ^ 2 := by
    have : (1 : ℤ) ≤ (δ'.c - k * δ'.r) ^ 2 := by
      have := Int.one_le_abs hn
      nlinarith [abs_mul_abs_self (δ'.c - k * δ'.r)]
    exact_mod_cast this
  -- `s² X r² ≥ 1`
  have hsX : 1 ≤ s ^ 2 * X * (δ'.r : ℝ) ^ 2 := by
    have e1 : s ^ 2 * X * (δ'.r : ℝ) ^ 2 = ((δ'.c - k * δ'.r : ℤ) : ℝ) ^ 2 := by
      have : ((puncture d δ').1 - k) * δ'.r = ((δ'.c - k * δ'.r : ℤ) : ℝ) := by
        rw [hfrac]; field_simp
      rw [← this, hdiff, hX]; ring
    rw [e1]; exact hn1
  -- the height equation times `d r² s`
  have hθ : θ = 1 - s := by rw [hs]; ring
  have hdr : (0 : ℝ) < d * (δ'.r : ℝ) ^ 2 := by positivity
  have heq : s = d * (δ'.r : ℝ) ^ 2 * s ^ 2 * height p +
      d * θ * (s ^ 2 * X * (δ'.r : ℝ) ^ 2) := by
    have h1' : 1 = d * (δ'.r : ℝ) ^ 2 * (s * height p + θ * s * X) := by
      rw [hheight]; field_simp
    calc s = 1 * s := by ring
      _ = d * (δ'.r : ℝ) ^ 2 * (s * height p + θ * s * X) * s := by rw [← h1']
      _ = _ := by ring
  have hθ0 : 0 ≤ θ := h0
  -- `d r² s² h > r² s² ≥ s²` and `d θ (s² X r²) ≥ θ`
  have hA : (δ'.r : ℝ) ^ 2 * s ^ 2 < d * (δ'.r : ℝ) ^ 2 * s ^ 2 * height p := by
    have : 0 < (δ'.r : ℝ) ^ 2 * s ^ 2 := by positivity
    nlinarith
  have hB : θ ≤ d * θ * (s ^ 2 * X * (δ'.r : ℝ) ^ 2) := by
    have : 1 ≤ d * (s ^ 2 * X * (δ'.r : ℝ) ^ 2) := by
      nlinarith [mul_le_mul hd' hsX zero_le_one (by linarith : (0 : ℝ) ≤ d)]
    nlinarith
  have hC : s ^ 2 ≤ (δ'.r : ℝ) ^ 2 * s ^ 2 := by
    have : 1 ≤ (δ'.r : ℝ) ^ 2 := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_right this (sq_nonneg s)]
  nlinarith [sq_nonneg (1 - s)]

/-- **Both chambers of the line bundle**: at a point of height `h` with `1 < d h`, the upward ray
(the sight line of a skyscraper sheaf) is clear, the segment to the puncture of a root of rank
one (the sight line of a shifted line bundle) is clear, and, off the wall through the integer
`k`, so is the segment to the cusp `(k, k²)` of the twisted skyscraper sheaf. -/
theorem rayClear_and_segmentClear_of_one_lt (hd : 0 < d) {p : ℝ × ℝ} (h : 1 < d * height p)
    {δ : MukaiVector ℤ} (hδ : IsRoot d δ) (hr : δ.r = 1) {k : ℤ} (hk : p.1 ≠ k) :
    RayClear d p ∧ SegmentClear d p δ ∧ CuspClear d p k :=
  ⟨rayClear_of_one_lt hd h, segmentClear_of_one_lt hd hδ hr h, cuspClear_of_one_lt hd h hk⟩

end AlgebraicGeometry.K3.PicardRankOne
