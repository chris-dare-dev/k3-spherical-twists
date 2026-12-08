/-
Copyright (c) 2026 Chris Dare. All rights reserved.
Released under the MIT license.
-/
import K3Twists.AlgebraicGeometry.LocalProjectivePlane.Boundary.TwoTwists

/-!
# The family of seminorms over one period

On real classes `v = (r, d, c)` let `χ_{P²}` be the Euler form of the plane,
`χ(v, w) = r_v r_w + (3/2)(r_v d_w - r_w d_v) + r_v c_w + r_w c_v - d_v d_w`, whose
antisymmetrization is the Euler form `eulerR` of `D₀`. For a real number `B` put
`k_B = (1, B, (B² - 1)/2)`, `χ_B = χ_{P²}(-, k_B)` and `I = I_B`. For `λ > 0` and
`0 ≤ t ≤ min(1, λ)` put
`Z = -χ_B + 3λ I` and `N_t = (1 - t)|χ_B| + t |χ_B - 3I| + 3(λ - t)|I|`.

This file proves the elementary half of the statement that these data give an interval of
boundary points over one period: each `N_t` is a seminorm bounded below by `|Z|`, it vanishes at
`k_B` (so it is not a norm), it depends affinely on `t`, and `N_t(v₀) = 1 + λ - 2t` at
`v₀ = (0, 1/3, 3/2 + B/3)`, so that the `N_t` are pairwise distinct.

That the triples `(m_λ, [Z], N_t)/m_λ(G)` lie in the closure of the image of the stability
space is not formalized: it needs the stable-norm graph of the local projective plane and the
limits along towers of exceptional bundles.
-/

namespace LocalProjectivePlane

/-- The Euler form of the plane on real classes `(r, d, ch₂)` (Riemann–Roch). -/
noncomputable def eulerP2 (v w : RealClass) : ℝ :=
  v.1 * w.1 + 3 / 2 * (v.1 * w.2.1 - w.1 * v.2.1) + v.1 * w.2.2 + w.1 * v.2.2 - v.2.1 * w.2.1

/-- The antisymmetrization of the Euler form of the plane is the Euler form of `D₀`. -/
lemma eulerP2_sub_swap (v w : RealClass) : eulerP2 v w - eulerP2 w v = eulerR v w := by
  simp only [eulerP2, eulerR]; ring

/-- `k_B = (1, B, (B² - 1)/2)`, the limit of `ch(A_k)/rk(A_k)` for exceptional bundles of
slopes tending to `B` and ranks tending to infinity. -/
noncomputable def kB (B : ℝ) : RealClass := (1, B, (B ^ 2 - 1) / 2)

/-- `χ_B = χ_{P²}(-, k_B)`. -/
noncomputable def chiB (B : ℝ) (v : RealClass) : ℝ := eulerP2 v (kB B)

/-- The Euler form of `D₀` against `k_B` is `-3 I_B`. -/
lemma eulerR_kB (B : ℝ) (v : RealClass) : eulerR v (kB B) = -3 * slopeDefect B v := by
  simp only [eulerR, kB, slopeDefect]; ring

lemma chiB_kB (B : ℝ) : chiB B (kB B) = 0 := by simp only [chiB, eulerP2, kB]; ring

lemma slopeDefect_kB (B : ℝ) : slopeDefect B (kB B) = 0 := by simp only [slopeDefect, kB]; ring

lemma chiB_add (B : ℝ) (v w : RealClass) : chiB B (v + w) = chiB B v + chiB B w := by
  simp only [chiB, eulerP2, Prod.fst_add, Prod.snd_add]; ring

lemma chiB_smul (B c : ℝ) (v : RealClass) : chiB B (c • v) = c * chiB B v := by
  simp only [chiB, eulerP2, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring

lemma slopeDefect_add (B : ℝ) (v w : RealClass) :
    slopeDefect B (v + w) = slopeDefect B v + slopeDefect B w := by
  simp only [slopeDefect, Prod.fst_add, Prod.snd_add]; ring

lemma slopeDefect_smul (B c : ℝ) (v : RealClass) :
    slopeDefect B (c • v) = c * slopeDefect B v := by
  simp only [slopeDefect, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring

/-- The charge `Z = -χ_B + 3λ I_B`. -/
noncomputable def chargeB (B l : ℝ) (v : RealClass) : ℝ := -chiB B v + 3 * l * slopeDefect B v

/-- The seminorm `N_t = (1 - t)|χ_B| + t|χ_B - 3I| + 3(λ - t)|I|`. -/
noncomputable def normFamily (B l t : ℝ) (v : RealClass) : ℝ :=
  (1 - t) * |chiB B v| + t * |chiB B v - 3 * slopeDefect B v| + 3 * (l - t) * |slopeDefect B v|

variable {B l t : ℝ}

/-- `N_t ≥ |Z|`. -/
theorem abs_chargeB_le (ht₀ : 0 ≤ t) (ht₁ : t ≤ 1) (htl : t ≤ l) (v : RealClass) :
    |chargeB B l v| ≤ normFamily B l t v := by
  set x := chiB B v
  set y := slopeDefect B v
  have h : chargeB B l v = (1 - t) * (-x) + t * (-(x - 3 * y)) + 3 * (l - t) * y := by
    simp only [chargeB, x, y]; ring
  rw [h, normFamily]
  calc |(1 - t) * (-x) + t * (-(x - 3 * y)) + 3 * (l - t) * y|
      ≤ |(1 - t) * (-x)| + |t * (-(x - 3 * y))| + |3 * (l - t) * y| := abs_add_three _ _ _
    _ = _ := by
      rw [abs_mul, abs_mul, abs_mul, abs_neg, abs_neg, abs_of_nonneg (by linarith : 0 ≤ 1 - t),
        abs_of_nonneg ht₀, abs_of_nonneg (by linarith : 0 ≤ 3 * (l - t))]

/-- `N_t` is subadditive. -/
theorem normFamily_add_le (ht₀ : 0 ≤ t) (ht₁ : t ≤ 1) (htl : t ≤ l) (v w : RealClass) :
    normFamily B l t (v + w) ≤ normFamily B l t v + normFamily B l t w := by
  simp only [normFamily, chiB_add, slopeDefect_add]
  have h1 := abs_add_le (chiB B v) (chiB B w)
  have h2 := abs_add_le (chiB B v - 3 * slopeDefect B v) (chiB B w - 3 * slopeDefect B w)
  have h3 := abs_add_le (slopeDefect B v) (slopeDefect B w)
  rw [show chiB B v + chiB B w - 3 * (slopeDefect B v + slopeDefect B w) =
    (chiB B v - 3 * slopeDefect B v) + (chiB B w - 3 * slopeDefect B w) by ring]
  nlinarith [mul_le_mul_of_nonneg_left h1 (by linarith : 0 ≤ 1 - t),
    mul_le_mul_of_nonneg_left h2 ht₀, mul_le_mul_of_nonneg_left h3 (by linarith : 0 ≤ 3 * (l - t))]

/-- `N_t` is absolutely homogeneous. -/
theorem normFamily_smul (c : ℝ) (v : RealClass) :
    normFamily B l t (c • v) = |c| * normFamily B l t v := by
  simp only [normFamily, chiB_smul, slopeDefect_smul]
  rw [show c * chiB B v - 3 * (c * slopeDefect B v) = c * (chiB B v - 3 * slopeDefect B v) by
    ring, abs_mul, abs_mul, abs_mul]
  ring

/-- `N_t(k_B) = 0`: the seminorm `N_t` is not a norm. -/
theorem normFamily_kB : normFamily B l t (kB B) = 0 := by
  simp [normFamily, chiB_kB, slopeDefect_kB]

lemma kB_ne_zero (B : ℝ) : kB B ≠ 0 := by
  intro h
  have := congrArg Prod.fst h
  simp [kB] at this

/-- **`N_t` is affine in `t`.** -/
theorem normFamily_eq_add_mul (v : RealClass) :
    normFamily B l t v = normFamily B l 0 v +
      t * (|chiB B v - 3 * slopeDefect B v| - |chiB B v| - 3 * |slopeDefect B v|) := by
  simp only [normFamily]; ring

/-- The test class `v₀ = (0, 1/3, 3/2 + B/3)`, with `χ_B(v₀) = 1` and `I(v₀) = 1/3`. -/
noncomputable def testClass (B : ℝ) : RealClass := (0, 1 / 3, 3 / 2 + B / 3)

/-- **`N_t(v₀) = 1 + λ - 2t`.** -/
theorem normFamily_testClass :
    normFamily B l t (testClass B) = 1 + l - 2 * t := by
  have hχ : chiB B (testClass B) = 1 := by simp only [chiB, eulerP2, testClass, kB]; ring
  have hI : slopeDefect B (testClass B) = 1 / 3 := by simp only [slopeDefect, testClass]; ring
  rw [normFamily, hχ, hI]
  norm_num
  ring

/-- **The seminorms `N_t` are pairwise distinct.** -/
theorem normFamily_injective : Function.Injective fun t => normFamily B l t := by
  intro t t' h
  have := congrFun h (testClass B)
  simp only [normFamily_testClass] at this
  linarith

end LocalProjectivePlane
