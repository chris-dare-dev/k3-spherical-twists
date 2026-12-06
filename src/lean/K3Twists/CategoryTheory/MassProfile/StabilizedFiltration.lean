/-
Copyright (c) 2026 Chris Dare. All rights reserved.
Released under the MIT license.
-/
import K3Twists.Analysis.Complex.LargeVolumeExpansion
import K3Twists.CategoryTheory.MassProfile.LargeVolume

/-!
# The large-volume limit from a stabilized HN filtration

Along the large-volume ray `σ_t = σ_{β, tω}` of a K3 surface put `κ = 2/ω²` and `a = t²/κ`. The
HN filtration of a fixed object `E` is eventually constant in `t`; its factors have reduced classes
`(r_j, δ_j, ς_j)`, and for `t ≥ t_E`

  `m_{σ_t}(E) = Σ_j ‖a r_j - ς_j + itδ_j‖`.

The limit factors determine the sheaf data: `Σ_j |r_j| = R(E)`, the sum of the generic ranks of the
cohomology sheaves, and `Σ_{r_j = 0} |δ_j| = L(E)`, the degree of their torsion. With the
expansion of `Analysis/Complex/LargeVolumeExpansion.lean` this gives

* `StabilizedFiltrationHypotheses.isBigO_mass_sub`: `m_{σ_t}(E) = R(E) a + L(E) t + C(E) + O(1/t)`,
  with `C(E) = Σ_{r_j ≠ 0} (κδ_j²/(2|r_j|) - sgn(r_j) ς_j) + Σ_{r_j = δ_j = 0} |ς_j|`;
* `StabilizedFiltrationHypotheses.tendsto_mass`: `m_{σ_t}(E)/a → R(E)`, the field `tendsto_mass` of
  `LargeVolumeHypotheses`, which `LargeVolumeHypotheses.ofStabilized` builds from this interface.

So the field `LargeVolumeHypotheses.tendsto_mass`, which has no published proof, is replaced by one
published field and two identities.

## The fields

* `mass_eq`, stabilization of the HN filtration: Bayer, arXiv:0712.1083, Proposition 4.1 (a), for
  the HN filtration of a fixed object along the large-volume limit; the form here, for all real
  `t ≥ t_E` and every real `β`, has a direct proof with no human review.
* `sum_abs_rank` and `sum_abs_torsion`: no published proof and no human review. They read the ranks
  and torsion degrees off the limit factors, whose possible types are listed in Bayer's Lemma 4.2.

On the orbit of `σ_t` under the real matrices fixing `1` and sending `i` to `τ`, the HN filtrations
do not change and the mass is `Σ_j ‖a(r_j + κ δ_j τ) - ς_j‖`; it is within `Σ_j |ς_j|` of `a ℓ_τ`,
the polygon length of the vectors `(r_j, δ_j)` (`Complex.abs_sum_norm_sub_polygonLength_le`).
-/

open Filter Topology Asymptotics
open scoped NNReal

/-- **A stabilized HN filtration along the large-volume ray.** The masses `m_t(E)` along the ray,
the reduced classes `(r_j, δ_j, ς_j)` of the limit factors of each object, and the sheaf data `R`
and `L`. -/
structure StabilizedFiltrationHypotheses (Obj : Type*) where
  /-- `κ = 2/ω²`. -/
  κ : ℝ
  κ_pos : 0 < κ
  /-- The mass `m_{σ_t}(E)` along the ray. -/
  mass : ℝ → Obj → ℝ
  /-- The reduced classes `(r_j, δ_j, ς_j)` of the limit factors of `E`. -/
  factors : Obj → Multiset (ℝ × ℝ × ℝ)
  /-- **Stabilization.** For `t ≥ t_E`, `m_{σ_t}(E) = Σ_j ‖a r_j - ς_j + itδ_j‖` with
  `a = t²/κ`. Published for the HN filtration at large volume: Bayer, arXiv:0712.1083,
  Proposition 4.1 (a); see the module docstring. -/
  mass_eq : ∀ E, ∀ᶠ t in atTop, mass t E = ((factors E).map (Complex.largeVolumeNorm κ t)).sum
  /-- The rank functional `R(E) = Σ_n rk 𝓗^n(E)`. -/
  rank : Obj → ℝ
  /-- The torsion degree `L(E) = Σ_n ω · c₁(𝓗^n(E)_tors)`. -/
  torsionDegree : Obj → ℝ
  /-- `Σ_j |r_j| = R(E)`. No published proof and no human review. -/
  sum_abs_rank : ∀ E, ((factors E).map fun f ↦ |f.1|).sum = rank E
  /-- `Σ_{r_j = 0} |δ_j| = L(E)`. No published proof and no human review. -/
  sum_abs_torsion : ∀ E,
    ((factors E).map fun f ↦ if f.1 = 0 then |f.2.1| else 0).sum = torsionDegree E

namespace StabilizedFiltrationHypotheses

variable {Obj : Type*} (H : StabilizedFiltrationHypotheses Obj)

/-- The constant term `C(E)`. -/
noncomputable def constant (E : Obj) : ℝ := ((H.factors E).map (Complex.largeVolumeConst H.κ)).sum

/-- **The second-order expansion.** `m_{σ_t}(E) = R(E) t²/κ + L(E) t + C(E) + O(1/t)`. Uses all
three fields. -/
theorem isBigO_mass_sub (E : Obj) :
    (fun t ↦ H.mass t E - (t ^ 2 / H.κ * H.rank E + t * H.torsionDegree E + H.constant E))
      =O[atTop] fun t ↦ t⁻¹ := by
  refine (Complex.isBigO_sum_sub H.κ_pos (H.factors E)).congr' ?_ EventuallyEq.rfl
  filter_upwards [H.mass_eq E] with t ht
  rw [ht, H.sum_abs_rank, H.sum_abs_torsion, constant]

/-- **The large-volume limit** `m_{σ_t}(E)/(t²/κ) → R(E)`. Uses `mass_eq` and `sum_abs_rank`. -/
theorem tendsto_mass (E : Obj) :
    Tendsto (fun t ↦ (t ^ 2 / H.κ)⁻¹ * H.mass t E) atTop (𝓝 (H.rank E)) := by
  set K := ((H.factors E).map (Complex.largeVolumeBound H.κ)).sum
  set L := ((H.factors E).map fun f ↦ if f.1 = 0 then |f.2.1| else 0).sum
  set C := ((H.factors E).map (Complex.largeVolumeConst H.κ)).sum
  have hκ := H.κ_pos
  -- `|m/a - R| ≤ κ(|L| + |C| + |K|)/t` for `t ≥ 1`
  have hbound : Tendsto (fun t : ℝ ↦ H.κ * (|L| + |C| + |K|) * t⁻¹) atTop (𝓝 0) := by
    simpa using tendsto_inv_atTop_zero.const_mul (H.κ * (|L| + |C| + |K|))
  refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero' (Eventually.of_forall fun _ ↦
    norm_nonneg _) ?_ hbound)
  filter_upwards [H.mass_eq E, Complex.eventually_abs_sum_sub_le hκ (H.factors E),
    eventually_ge_atTop 1] with t hm herr ht
  have ht0 : 0 < t := by linarith
  rw [Complex.sum_largeVolumeExpected, H.sum_abs_rank, ← hm] at herr
  have ha : 0 < t ^ 2 / H.κ := by positivity
  have hdiff : |H.mass t E - t ^ 2 / H.κ * H.rank E| ≤ (|L| + |C| + |K|) * t := by
    have h1 : |H.mass t E - t ^ 2 / H.κ * H.rank E| ≤ |t * L + C| + K / t := by
      have := abs_sub_abs_le_abs_sub (H.mass t E - t ^ 2 / H.κ * H.rank E) (t * L + C)
      have e : H.mass t E - t ^ 2 / H.κ * H.rank E - (t * L + C) =
          H.mass t E - (t ^ 2 / H.κ * H.rank E + t * L + C) := by ring
      rw [e] at this
      linarith
    have h2 : |t * L + C| ≤ |L| * t + |C| * t := by
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_of_pos ht0]
      nlinarith [abs_nonneg C]
    have h3 : K / t ≤ |K| * t := by
      rw [div_le_iff₀ ht0]
      have htt : 1 ≤ t * t := by nlinarith
      nlinarith [le_abs_self K, mul_le_mul_of_nonneg_left htt (abs_nonneg K)]
    nlinarith
  rw [Real.norm_eq_abs, show (t ^ 2 / H.κ)⁻¹ * H.mass t E - H.rank E =
    (t ^ 2 / H.κ)⁻¹ * (H.mass t E - t ^ 2 / H.κ * H.rank E) by field_simp, abs_mul,
    abs_of_pos (inv_pos.2 ha)]
  calc (t ^ 2 / H.κ)⁻¹ * |H.mass t E - t ^ 2 / H.κ * H.rank E|
      ≤ (t ^ 2 / H.κ)⁻¹ * ((|L| + |C| + |K|) * t) :=
        mul_le_mul_of_nonneg_left hdiff (inv_pos.2 ha).le
    _ = H.κ * (|L| + |C| + |K|) * t⁻¹ := by field_simp

/-- **The large-volume mass inequality.** For every object `E` there are `t_E` and `C_E` with
`|m_{σ_t}(E) - (t²/κ) R(E)| ≤ C_E t` for all `t ≥ t_E`; with `κ = 2/ω²` this is
`|m_{σ_t}(E) - ½ t² ω² R(E)| ≤ C_E t`. Uses `mass_eq` and `sum_abs_rank`. -/
theorem exists_abs_mass_sub_le (E : Obj) :
    ∃ t₀ C : ℝ, ∀ t ≥ t₀, |H.mass t E - t ^ 2 / H.κ * H.rank E| ≤ C * t := by
  set K := ((H.factors E).map (Complex.largeVolumeBound H.κ)).sum
  set L := ((H.factors E).map fun f ↦ if f.1 = 0 then |f.2.1| else 0).sum
  set C := ((H.factors E).map (Complex.largeVolumeConst H.κ)).sum
  have hκ := H.κ_pos
  have hev : ∀ᶠ t in atTop, |H.mass t E - t ^ 2 / H.κ * H.rank E| ≤ (|L| + |C| + |K|) * t := by
    filter_upwards [H.mass_eq E, Complex.eventually_abs_sum_sub_le hκ (H.factors E),
      eventually_ge_atTop 1] with t hm herr ht
    have ht0 : 0 < t := by linarith
    rw [Complex.sum_largeVolumeExpected, H.sum_abs_rank, ← hm] at herr
    have h1 : |H.mass t E - t ^ 2 / H.κ * H.rank E| ≤ |t * L + C| + K / t := by
      have := abs_sub_abs_le_abs_sub (H.mass t E - t ^ 2 / H.κ * H.rank E) (t * L + C)
      have e : H.mass t E - t ^ 2 / H.κ * H.rank E - (t * L + C) =
          H.mass t E - (t ^ 2 / H.κ * H.rank E + t * L + C) := by ring
      rw [e] at this
      linarith
    have h2 : |t * L + C| ≤ |L| * t + |C| * t := by
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_of_pos ht0]
      nlinarith [abs_nonneg C]
    have h3 : K / t ≤ |K| * t := by
      rw [div_le_iff₀ ht0]
      have htt : 1 ≤ t * t := by nlinarith
      nlinarith [le_abs_self K, mul_le_mul_of_nonneg_left htt (abs_nonneg K)]
    nlinarith
  obtain ⟨t₀, ht₀⟩ := eventually_atTop.1 hev
  exact ⟨t₀, |L| + |C| + |K|, ht₀⟩

end StabilizedFiltrationHypotheses

/-- **`LargeVolumeHypotheses` from a stabilized filtration.** Given equivariant masses, a ray whose
masses are those of a `StabilizedFiltrationHypotheses`, its rank functional and a split generator,
the field `tendsto_mass` is the theorem `StabilizedFiltrationHypotheses.tendsto_mass`, with the
scale `t²/κ = ω²t²/2`. -/
noncomputable def LargeVolumeHypotheses.ofStabilized {Obj Γ Stab κ : Type*} [Group Γ]
    [MulAction Γ Obj] [MulAction Γ Stab] [Fintype κ] (H : StabilizedFiltrationHypotheses Obj)
    (mass : Stab → Profile Obj) (mass_smul : ∀ (g : Γ) (σ : Stab), mass (g • σ) = g • mass σ)
    (ray : ℝ → Stab) (hmass : ∀ t E, (mass (ray t) E : ℝ) = H.mass t E) (rank : Profile Obj)
    (hrank : ∀ E, (rank E : ℝ) = H.rank E) (G : Obj) (S : κ → Obj)
    (rank_smul_G : ∀ g : Γ, rank (g • G) = ∑ i, rank (g • S i)) :
    LargeVolumeHypotheses Obj Γ Stab κ where
  mass := mass
  mass_smul := mass_smul
  ray := ray
  scale t := Real.toNNReal (t ^ 2 / H.κ)
  rank := rank
  tendsto_mass E := by
    rw [← NNReal.tendsto_coe]
    have h := H.tendsto_mass E
    rw [← hrank] at h
    refine h.congr fun t ↦ ?_
    rw [NNReal.coe_mul, NNReal.coe_inv, Real.coe_toNNReal _ (by have := H.κ_pos; positivity),
      hmass]
  G := G
  S := S
  rank_smul_G := rank_smul_G
