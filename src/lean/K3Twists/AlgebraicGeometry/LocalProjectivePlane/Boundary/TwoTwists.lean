/-
Copyright (c) 2026 Chris Dare. All rights reserved.
Released under the MIT license.
-/
import K3Twists.AlgebraicGeometry.LocalProjectivePlane.Fibres
import K3Twists.AlgebraicGeometry.ProjectivePlane.ExceptionalTower
import Mathlib.Algebra.Module.LinearMap.Defs
import Mathlib.Algebra.Module.Prod

/-!
# Two twists in the heart of a tower: the formulas on classes

On real classes `v = (r, d, c)` of the local projective plane (rank, degree and `ch₂`) put
`I_μ(v) = d - μ r` and let `χ(s, v) = 3 (r_s d_v - r_v d_s)` be the Euler form of `D₀`. The
twist at a spherical object of class `s` acts on classes by `v ↦ v - χ(s, v) s`, and since
`χ(s, s) = 0` its `n`-th power is `v ↦ v - n χ(s, v) s` (`twistPowR`). For a bundle `V` of rank
`ρ` and slope `μ`, `χ(ch V, v) = 3ρ I_μ(v)`.

In a tower of exceptional bundles (`ExceptionalTower`) fix the collection `(A, V_{j+1}, V_j)`,
whose heart has simple objects `S₀ = i_* V_j`, `S₁ = i_* V_{j+1}[1]`, `S₂ = i_* A[2]` of classes
`s₀ = ch V_j`, `s₁ = -ch V_{j+1}`, `s₂ = ch A`, and let `a₀, a₁, a₂` be the dual co-ordinates.
With `T_j` the twist at `i_* V_j` and `T_{j+1}` the twist at `i_* V_{j+1}`:

* `a₂ ∘ T_j = a₂ ∘ T_{j+1} = a₂` and `a₀ ∘ T_{j+1} = a₀` (powers included);
* `a₀(T_j² v) = a₀(v) - 6 r_j I_{μ_j}(v)`;
* `a₁(T_{j+1}ⁿ v) = a₁(v) + 3n r_{j+1} I_{μ_{j+1}}(v)` for every integer `n`;
* `I_{μ_{j+1}}(T_j² v) = I_{μ_{j+1}}(v) - (6R r_j / r_{j+1}) I_{μ_j}(v)`.

The class formula `[T_V E] = [E] - χ(i_* V, E) [i_* V]` and the heart of the collection are not
formalized here; the statements are about the linear maps on classes.
-/

namespace LocalProjectivePlane

/-- `I_μ(v) = d - μ r`. -/
def slopeDefect (μ : ℝ) (v : RealClass) : ℝ := v.2.1 - μ * v.1

/-- The Euler form `χ(v, w) = 3 (r_v d_w - r_w d_v)` of `D₀` on real classes. -/
def eulerR (v w : RealClass) : ℝ := 3 * (v.1 * w.2.1 - w.1 * v.2.1)

lemma eulerR_self (s : RealClass) : eulerR s s = 0 := by simp only [eulerR]; ring

/-- The `n`-th power of the twist at a class `s` on real classes: `v ↦ v - n χ(s, v) s`. -/
def twistPowR (s : RealClass) (n : ℤ) (v : RealClass) : RealClass := v - ((n : ℝ) * eulerR s v) • s

lemma twistPowR_zero (s v : RealClass) : twistPowR s 0 v = v := by simp [twistPowR]

/-- The powers of the twist compose: `Tᵐ (Tⁿ v) = T^{m+n} v`. -/
lemma twistPowR_add (s : RealClass) (m n : ℤ) (v : RealClass) :
    twistPowR s m (twistPowR s n v) = twistPowR s (m + n) v := by
  obtain ⟨r, d, c⟩ := s
  obtain ⟨r', d', c'⟩ := v
  simp only [twistPowR, eulerR, Prod.smul_mk, Prod.mk_sub_mk, smul_eq_mul, Int.cast_add,
    Prod.mk.injEq]
  refine ⟨by ring, by ring, by ring⟩

/-- `χ(ch V, v) = 3ρ I_μ(v)` for a class of rank `ρ ≠ 0` and slope `μ = d/ρ`. -/
lemma eulerR_eq (s v : RealClass) {μ : ℝ} (hμ : s.2.1 = s.1 * μ) :
    eulerR s v = 3 * s.1 * slopeDefect μ v := by
  simp only [eulerR, slopeDefect, hμ]; ring

/-- A linear form after a power of the twist: `a(Tⁿ v) = a(v) - n χ(s, v) a(s)`. -/
lemma map_twistPowR (a : RealClass →ₗ[ℝ] ℝ) (s : RealClass) (n : ℤ) (v : RealClass) :
    a (twistPowR s n v) = a v - n * eulerR s v * a s := by
  simp [twistPowR, map_sub, map_smul, mul_assoc]

end LocalProjectivePlane

namespace AlgebraicGeometry.ProjectivePlane.ExceptionalTower

open LocalProjectivePlane

variable (V : ExceptionalTower) (n : ℕ) {s : Fin 3 → RealClass} {a : Fin 3 → RealClass →ₗ[ℝ] ℝ}

/-- The hypotheses on the simple objects of the collection `(A, V_n, V_{n-1})` (bundle indices
shifted by one, as in `ExceptionalTower`): `s₀ = ch V_{n-1}`, `s₁ = -ch V_n`, with dual
co-ordinates `a`. -/
structure IsSimpleBasis (s : Fin 3 → RealClass) (a : Fin 3 → RealClass →ₗ[ℝ] ℝ) : Prop where
  dual : ∀ k l, a k (s l) = if k = l then 1 else 0
  rk₀ : (s 0).1 = V.r n
  deg₀ : (s 0).2.1 = V.d n
  rk₁ : (s 1).1 = -(V.r (n + 1) : ℝ)
  deg₁ : (s 1).2.1 = -(V.d (n + 1) : ℝ)

variable {V n}

lemma IsSimpleBasis.euler₀ (h : V.IsSimpleBasis n s a) (v : RealClass) :
    eulerR (s 0) v = 3 * V.r n * slopeDefect (V.μ n) v := by
  rw [eulerR_eq _ _ (μ := V.μ n) (by rw [h.rk₀, h.deg₀, V.d_eq]), h.rk₀]

lemma IsSimpleBasis.euler₁ (h : V.IsSimpleBasis n s a) (v : RealClass) :
    eulerR (-s 1) v = 3 * V.r (n + 1) * slopeDefect (V.μ (n + 1)) v := by
  rw [eulerR_eq _ _ (μ := V.μ (n + 1))
    (by simp only [Prod.fst_neg, Prod.snd_neg, h.rk₁, h.deg₁, V.d_eq]; ring)]
  simp [h.rk₁]

/-- `a₂ ∘ T_jⁿ = a₂`. -/
theorem a₂_twist₀ (h : V.IsSimpleBasis n s a) (m : ℤ) (v : RealClass) :
    a 2 (twistPowR (s 0) m v) = a 2 v := by
  rw [map_twistPowR, h.dual]; simp

/-- `a₂ ∘ T_{j+1}ⁿ = a₂`. -/
theorem a₂_twist₁ (h : V.IsSimpleBasis n s a) (m : ℤ) (v : RealClass) :
    a 2 (twistPowR (-s 1) m v) = a 2 v := by
  rw [map_twistPowR, map_neg, h.dual]; simp

/-- `a₀ ∘ T_{j+1}ⁿ = a₀`. -/
theorem a₀_twist₁ (h : V.IsSimpleBasis n s a) (m : ℤ) (v : RealClass) :
    a 0 (twistPowR (-s 1) m v) = a 0 v := by
  rw [map_twistPowR, map_neg, h.dual]; simp

/-- **`a₀(T_j² v) = a₀(v) - 6 r_j I_{μ_j}(v)`.** -/
theorem a₀_twist_sq (h : V.IsSimpleBasis n s a) (v : RealClass) :
    a 0 (twistPowR (s 0) 2 v) = a 0 v - 6 * V.r n * slopeDefect (V.μ n) v := by
  rw [map_twistPowR, h.dual, h.euler₀]; simp; ring

/-- **`a₁(T_{j+1}ⁿ v) = a₁(v) + 3n r_{j+1} I_{μ_{j+1}}(v)`** for every integer `n`. -/
theorem a₁_twist_pow (h : V.IsSimpleBasis n s a) (m : ℤ) (v : RealClass) :
    a 1 (twistPowR (-s 1) m v) =
      a 1 v + 3 * m * V.r (n + 1) * slopeDefect (V.μ (n + 1)) v := by
  rw [map_twistPowR, map_neg, h.dual, h.euler₁]; simp; ring

/-- **`I_{μ_{j+1}}(T_j² v) = I_{μ_{j+1}}(v) - (6R r_j / r_{j+1}) I_{μ_j}(v)`.** -/
theorem slopeDefect_twist_sq (h : V.IsSimpleBasis n s a) (v : RealClass) :
    slopeDefect (V.μ (n + 1)) (twistPowR (s 0) 2 v) =
      slopeDefect (V.μ (n + 1)) v - 6 * V.R * V.r n / V.r (n + 1) * slopeDefect (V.μ n) v := by
  have hI : slopeDefect (V.μ (n + 1)) (s 0) = V.R / V.r (n + 1) := by
    have := V.rank_mul_rank_mul_slope_sub n
    have hr := V.r_pos' (n + 1)
    rw [slopeDefect, h.rk₀, h.deg₀, V.d_eq, eq_div_iff hr.ne']
    linarith
  have hlin : ∀ (c : ℝ) (w : RealClass), slopeDefect (V.μ (n + 1)) (v - c • w) =
      slopeDefect (V.μ (n + 1)) v - c * slopeDefect (V.μ (n + 1)) w := by
    intro c w; simp only [slopeDefect, Prod.fst_sub, Prod.snd_sub, Prod.smul_fst,
      Prod.smul_snd, smul_eq_mul]; ring
  rw [twistPowR, hlin, hI, h.euler₀]
  push_cast
  ring

end AlgebraicGeometry.ProjectivePlane.ExceptionalTower
