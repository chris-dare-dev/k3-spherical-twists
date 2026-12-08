/-
Copyright (c) 2026 Chris Dare. All rights reserved.
Released under the MIT license.
-/
import K3Twists.AlgebraicGeometry.LocalProjectivePlane.Lattice
import K3Twists.CategoryTheory.Triangulated.StabilityCondition.Mass

/-!
# The rank gap at a geometric stability condition of the local projective plane

Let `(a, b) ∈ Geo` and `B = -Im b / Im a`. For a real number `μ` put
`w(μ) = b + a μ - μ²/2`, and let

  `𝓡 = {w(μ) + x : μ ∈ ℝ, x ≥ δ(μ)} ⊂ ℂ`,

where `δ` is the function of Drézet and Le Potier (`DrezetLePotier.delta`). If `F` is a
torsion-free sheaf on the plane of rank `r`, slope `μ` and discriminant `Δ`, then
`Z_{a,b}(i_* F) / r = w(μ) + Δ`; by the theorem of Drézet and Le Potier the slope-stable sheaves
give points of `𝓡` (Bayer–Macrì, *The space of stability conditions on the local projective
plane*, arXiv:0912.0043, Theorem 2.3 and Lemma 3.1).

This file proves the estimate on `𝓡` behind the rank gap: there is `ε > 0` with
`|ζ| + Re ζ ≥ ε` for every `ζ ∈ 𝓡` (`DrezetLePotier.exists_gap_region`). It also proves the two
formal steps around it: a point `λ r ζ` with `ζ ∈ 𝓡`, `r > 0` and `λ ≥ 1` satisfies
`|Z| + Re Z ≥ ε r` (`gap_of_eq_smul`), and an inequality `ℓ ≤ |Z|` for an additive form `ℓ` on
the semistable objects of a stability condition passes to the mass of every object
(`PreStabilityCondition.WithClassMap.le_mass_of_le_norm_charge`).

What is not here is the reduction of a stable object to a point of `𝓡`, which uses the
cohomology sheaves of an object of the tilted heart `Coh₀^{♯(B)}` and their slope
Harder–Narasimhan factors: Lean has no sheaves on the local projective plane.

## Main results

* `DrezetLePotier.re_im_regionPoint`: `Re (w(μ) + x) = Re b + μ Re a - μ²/2 + x` and
  `Im (w(μ) + x) = Im a (μ - B)`.
* `DrezetLePotier.add_mem_region`, `DrezetLePotier.mem_region_of_im_eq_of_re_le`: each
  horizontal line meets `𝓡` in a ray pointing to the right.
* `DrezetLePotier.exists_gap_region`: `|ζ| + Re ζ ≥ ε` on `𝓡`.
* `gap_of_eq_smul`: the estimate along the ray from `0` through a point of `𝓡`.
* `PreStabilityCondition.WithClassMap.le_mass_of_le_norm_charge`: from semistable objects to
  masses.

## Tags

local projective plane, rank gap, support property, Drézet–Le Potier
-/

noncomputable section

open Filter Topology CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated

namespace LocalProjectivePlane

/-- The point `w(μ) = b + a μ - μ²/2`: `Z_{a,b}(i_* F) / r(F) = w(μ) + Δ` for a torsion-free
sheaf `F` on the plane of slope `μ` and discriminant `Δ`. -/
def regionPoint (a b : ℂ) (μ : ℝ) : ℂ := b + a * μ - ((μ ^ 2 / 2 : ℝ) : ℂ)

namespace DrezetLePotier

variable (D : DrezetLePotier)

/-- The region `𝓡 = {w(μ) + x : x ≥ δ(μ)}`. -/
def region (a b : ℂ) : Set ℂ :=
  {ζ | ∃ μ x : ℝ, D.delta μ ≤ x ∧ ζ = regionPoint a b μ + x}

/-- The real and imaginary parts of `w(μ) + x`. -/
lemma re_im_regionPoint (a b : ℂ) (ha : a.im ≠ 0) (μ x : ℝ) :
    (regionPoint a b μ + x).re = b.re + μ * a.re - μ ^ 2 / 2 + x ∧
      (regionPoint a b μ + x).im = a.im * (μ - slopeParam a b) := by
  refine ⟨?_, ?_⟩
  · simp only [regionPoint, Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, mul_zero, sub_zero]
    ring
  simp only [regionPoint, slopeParam, Complex.add_im, Complex.sub_im, Complex.mul_im,
    Complex.ofReal_im, Complex.ofReal_re, mul_zero, add_zero, sub_zero]
  field_simp
  ring

/-- Moving a point of `𝓡` to the right keeps it in `𝓡`. -/
lemma add_mem_region {a b ζ : ℂ} (hζ : ζ ∈ D.region a b) {x : ℝ} (hx : 0 ≤ x) :
    ζ + x ∈ D.region a b := by
  obtain ⟨μ, y, hy, rfl⟩ := hζ
  exact ⟨μ, y + x, by linarith, by push_cast; ring⟩

/-- **The horizontal slices of `𝓡` are rays to the right.** If `ζ ∈ 𝓡` and `ζ'` has the same
imaginary part and a larger real part, then `ζ' ∈ 𝓡`. -/
lemma mem_region_of_im_eq_of_re_le {a b ζ ζ' : ℂ} (hζ : ζ ∈ D.region a b)
    (him : ζ'.im = ζ.im) (hre : ζ.re ≤ ζ'.re) : ζ' ∈ D.region a b := by
  have h := D.add_mem_region hζ (sub_nonneg.mpr hre)
  convert h using 1
  apply Complex.ext <;> simp [him]

/-- The real part of `w(μ) + δ(μ)` near the slope `B`: if `(a, b) ∈ Geo` there are `t₁ > 0` and
`ρ₀ > 0` with `Re b + μ Re a - μ²/2 + δ(μ) ≥ ρ₀` for `|μ - B| < t₁`. -/
lemma exists_re_ge_near_slope {a b : ℂ} (hab : (a, b) ∈ D.geo) :
    ∃ t₁ > 0, ∃ ρ₀ > 0, ∀ μ : ℝ, |μ - slopeParam a b| < t₁ →
      ρ₀ ≤ b.re + μ * a.re - μ ^ 2 / 2 + D.delta μ := by
  set B := slopeParam a b
  set p : ℝ → ℝ := fun μ => b.re + μ * a.re - μ ^ 2 / 2 with hp
  set g0 := p B + D.delta B with hg0
  have hg0pos : 0 < g0 := by
    have := hab.2
    simp only [hg0, hp]
    linarith
  have hδ := D.eventually_le_delta B (ε := g0 / 4) (by positivity)
  rw [eventually_nhdsWithin_iff] at hδ
  have hpc : Continuous p := by fun_prop
  have hpB : ∀ᶠ μ in 𝓝 B, p B - g0 / 4 < p μ :=
    (hpc.tendsto B).eventually (lt_mem_nhds (by linarith))
  obtain ⟨t₁, ht₁, hball⟩ := Metric.eventually_nhds_iff.mp (hδ.and hpB)
  refine ⟨t₁, ht₁, g0 / 2, by positivity, fun μ hμ => ?_⟩
  have hdist : dist μ B < t₁ := by rwa [Real.dist_eq]
  obtain ⟨hδμ, hpμ⟩ := hball hdist
  have hle := D.delta_le_deltaInf B
  by_cases hμB : μ = B
  · subst hμB
    change g0 / 2 ≤ p B + D.delta B
    linarith
  · have := hδμ hμB
    change g0 / 2 ≤ p μ + D.delta μ
    linarith

/-- **The gap on the region.** For `(a, b) ∈ Geo` there is `ε > 0` with `|ζ| + Re ζ ≥ ε` for
every `ζ ∈ 𝓡`. Near the slope `B` the real part of `ζ` is bounded below by a positive number;
away from it `|Im ζ|` is bounded below, and `(Im ζ)² ≥ ε₀ |ζ|` because `-Re ζ` grows at most like
`(μ - B)²`, so that `|ζ| + Re ζ ≥ (Im ζ)² / (2|ζ|)` (`abs_add_re_ge`) gives the bound. -/
theorem exists_gap_region {a b : ℂ} (hab : (a, b) ∈ D.geo) :
    ∃ ε > 0, ∀ ζ ∈ D.region a b, ε ≤ ‖ζ‖ + ζ.re := by
  have ha : 0 < a.im := hab.1
  obtain ⟨t₁, ht₁, ρ₀, hρ₀, hnear⟩ := D.exists_re_ge_near_slope hab
  set B := slopeParam a b
  set c0 := -b.re - B * a.re + B ^ 2 / 2
  set K := |c0| / t₁ ^ 2 + |B - a.re| / t₁ + 1 / 2 + a.im / t₁ with hK
  have hKpos : 0 < K := by positivity
  refine ⟨min ρ₀ (min (a.im * t₁) (a.im ^ 2 / (2 * K))), by positivity, ?_⟩
  rintro ζ ⟨μ, x, hx, rfl⟩
  obtain ⟨hre, him⟩ := re_im_regionPoint a b ha.ne' μ x
  set ζ := regionPoint a b μ + x
  have hδ0 := D.delta_nonneg μ
  have hnn : 0 ≤ ‖ζ‖ + ζ.re := by
    have := Complex.abs_re_le_norm ζ
    have := neg_abs_le ζ.re
    linarith
  by_cases hμ : |μ - B| < t₁
  · -- Near the slope: `Re ζ ≥ ρ₀`.
    have h1 := hnear μ hμ
    have h2 : ρ₀ ≤ ζ.re := by rw [hre]; linarith
    have h3 := Complex.re_le_norm ζ
    calc min ρ₀ _ ≤ ρ₀ := min_le_left _ _
      _ ≤ ‖ζ‖ + ζ.re := by linarith
  · replace hμ := not_lt.mp hμ
    set u := μ - B with hu
    have hu_abs : t₁ ≤ |u| := hμ
    have hu_pos : 0 < |u| := lt_of_lt_of_le ht₁ hu_abs
    have hu2 : t₁ ^ 2 ≤ u ^ 2 := by
      rw [← sq_abs u]; exact pow_le_pow_left₀ ht₁.le hu_abs 2
    have him_abs : |ζ.im| = a.im * |u| := by
      rw [him, abs_mul, abs_of_pos ha]
    by_cases hre0 : 0 ≤ ζ.re
    · have h1 := Complex.abs_im_le_norm ζ
      have h2 : a.im * t₁ ≤ a.im * |u| := mul_le_mul_of_nonneg_left hu_abs ha.le
      calc min ρ₀ (min (a.im * t₁) _) ≤ a.im * t₁ :=
            (min_le_right _ _).trans (min_le_left _ _)
        _ ≤ ‖ζ‖ + ζ.re := by linarith
    · replace hre0 := not_le.mp hre0
      -- `-Re ζ ≤ K₀ u²` and `|Im ζ| ≤ (Im a / t₁) u²`.
      have hμu : μ = B + u := by rw [hu]; ring
      have hreK : -ζ.re ≤ (|c0| / t₁ ^ 2 + |B - a.re| / t₁ + 1 / 2) * u ^ 2 := by
        have e1 : -ζ.re ≤ c0 + u * (B - a.re) + u ^ 2 / 2 := by
          rw [hre, hμu]; simp only [c0]; nlinarith
        have e2 : c0 ≤ |c0| / t₁ ^ 2 * u ^ 2 := by
          have : |c0| / t₁ ^ 2 * t₁ ^ 2 = |c0| := by field_simp
          have h5 : |c0| / t₁ ^ 2 * t₁ ^ 2 ≤ |c0| / t₁ ^ 2 * u ^ 2 :=
            mul_le_mul_of_nonneg_left hu2 (by positivity)
          linarith [le_abs_self c0]
        have e3 : u * (B - a.re) ≤ |B - a.re| / t₁ * u ^ 2 := by
          have h6 : u * (B - a.re) ≤ |u| * |B - a.re| := by
            rw [← abs_mul]; exact le_abs_self _
          have h7 : |u| * |B - a.re| ≤ |B - a.re| / t₁ * u ^ 2 := by
            rw [← sq_abs u, div_mul_eq_mul_div, le_div_iff₀ ht₁]
            have := mul_le_mul_of_nonneg_left hu_abs (mul_nonneg (abs_nonneg u)
              (abs_nonneg (B - a.re)))
            nlinarith
          linarith
        nlinarith
      have himK : |ζ.im| ≤ a.im / t₁ * u ^ 2 := by
        rw [him_abs, ← sq_abs u, div_mul_eq_mul_div, le_div_iff₀ ht₁]
        have := mul_le_mul_of_nonneg_left hu_abs (mul_nonneg ha.le (abs_nonneg u))
        nlinarith
      have hnorm_le : ‖ζ‖ ≤ K * u ^ 2 := by
        have h1 : ‖ζ‖ ≤ |ζ.re| + |ζ.im| := Complex.norm_le_abs_re_add_abs_im ζ
        rw [abs_of_neg hre0] at h1
        rw [hK]; nlinarith
      have hnorm_pos : 0 < ‖ζ‖ := by
        have := Complex.abs_re_le_norm ζ
        have : 0 < |ζ.re| := abs_pos.mpr hre0.ne
        linarith
      have hsq : ζ.im ^ 2 = a.im ^ 2 * u ^ 2 := by
        rw [← sq_abs, him_abs, mul_pow, sq_abs]
      have hu0 : u ≠ 0 := fun h => by simp [h] at hu_pos
      have hu2pos : 0 < u ^ 2 := by positivity
      have key : a.im ^ 2 / (2 * K) ≤ ζ.im ^ 2 / (2 * ‖ζ‖) := by
        rw [hsq, show a.im ^ 2 / (2 * K) = a.im ^ 2 * u ^ 2 / (2 * (K * u ^ 2)) by
          field_simp]
        exact div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)
      calc min ρ₀ (min (a.im * t₁) (a.im ^ 2 / (2 * K))) ≤ a.im ^ 2 / (2 * K) :=
            (min_le_right _ _).trans (min_le_right _ _)
        _ ≤ ζ.im ^ 2 / (2 * ‖ζ‖) := key
        _ ≤ ‖ζ‖ + ζ.re := abs_add_re_ge ζ hre0

end DrezetLePotier

/-- **Along the ray through a point of the region.** If `|ζ| + Re ζ ≥ ε`, `r > 0` and `λ ≥ 1`,
then `Z = λ r ζ` satisfies `|Z| + Re Z ≥ ε r`. In the rank gap `ζ` is the point where the segment
from `0` to `Z(E)/r(E)` meets the horizontal line through `Z(F)/r(F)` for a slope
Harder–Narasimhan factor `F`. -/
theorem gap_of_eq_smul {ζ Z : ℂ} {ε r l : ℝ} (hζ : ε ≤ ‖ζ‖ + ζ.re) (hr : 0 < r) (hl : 1 ≤ l)
    (hZ : Z = ((l * r : ℝ) : ℂ) * ζ) : ε * r ≤ ‖Z‖ + Z.re := by
  have hnn : 0 ≤ ‖ζ‖ + ζ.re := by
    have := Complex.abs_re_le_norm ζ
    have := neg_abs_le ζ.re
    linarith
  have hlr : 0 ≤ l * r := by positivity
  have h1 : ‖Z‖ + Z.re = l * r * (‖ζ‖ + ζ.re) := by
    rw [hZ, norm_mul, Complex.norm_real, Real.norm_of_nonneg hlr, Complex.re_ofReal_mul]
    ring
  rw [h1]
  have h2 : r * (‖ζ‖ + ζ.re) ≤ l * r * (‖ζ‖ + ζ.re) := by
    have : r ≤ l * r := by nlinarith
    exact mul_le_mul_of_nonneg_right this hnn
  nlinarith

end LocalProjectivePlane

namespace CategoryTheory.Triangulated.PreStabilityCondition.WithClassMap

universe u v u'

variable {C : Type u} [Category.{v} C] [HasZeroObject C] [HasShift C ℤ]
  [Preadditive C] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]
  {Λ : Type u'} [AddCommGroup Λ] {v : K₀ C →+ Λ} (σ : WithClassMap C v)

/-- **From semistable objects to masses.** If an additive form `ℓ` on the lattice satisfies
`ℓ(v(A)) ≤ |Z(A)|` for every semistable object `A`, then `ℓ(v(E)) ≤ m_σ(E)` for every object `E`:
both sides are sums over the Harder–Narasimhan factors. With `ℓ = -Re Z + ε r` this turns the rank
gap for semistable objects into the bound of the rank-gap form by the mass. -/
theorem le_mass_of_le_norm_charge (ℓ : Λ →+ ℝ)
    (h : ∀ (φ : ℝ) (A : C), σ.slicing.P φ A → ℓ (classOf C v A) ≤ ‖σ.charge A‖) (E : C) :
    ℓ (classOf C v E) ≤ σ.mass E := by
  obtain ⟨F⟩ := σ.slicing.hn_exists E
  rw [σ.mass_eq_sum F, classOf_postnikovTower_eq_sum C v F.toPostnikovTower, map_sum]
  exact Finset.sum_le_sum fun i _ => h _ _ (F.semistable i)

end CategoryTheory.Triangulated.PreStabilityCondition.WithClassMap
