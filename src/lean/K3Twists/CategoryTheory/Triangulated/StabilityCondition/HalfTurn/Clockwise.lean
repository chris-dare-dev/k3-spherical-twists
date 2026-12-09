/-
Copyright (c) 2026 Chris Dare. All rights reserved.
Released under the MIT license.
-/
import K3Twists.CategoryTheory.Triangulated.StabilityCondition.HalfTurn

/-!
# The clockwise half-turn from the counterclockwise one

The half-turn (`RootHyperplane.LocalHypotheses.HalfTurn`) has two halves: the lift from `σ_{-r}`
of the counterclockwise semicircle from `-r` to `r` ends at `T_S σ_{-r}`, and the lift of the
clockwise semicircle ends at `T_S⁻¹ σ_{-r}`. The second follows from the first.

The clockwise semicircle `t ↦ -r e^{-iπt}` is the image of the counterclockwise one under
`z ↦ -z`, run backwards (`semicircle_neg_eq`). The inverse twist `T_S⁻¹` lies over `z ↦ -z` and
sends the endpoint `T_S σ_{-r}` of the counterclockwise lift back to `σ_{-r}`, so it maps `V` to
itself (`mapsTo_component_inv_of_counterclockwise`), and `T_S⁻¹` applied to the counterclockwise
lift, run backwards, is the clockwise lift from `σ_{-r}`; it ends at `T_S⁻¹ σ_{-r}`
(`IsCoveringMap.liftPath_apply_one_of_symm`).

## Main results

* `LocalHypotheses.HalfTurn.of_counterclockwise`: the covering and the counterclockwise half-turn
  give the half-turn.
-/

noncomputable section

open Set Function CategoryTheory
open CategoryTheory.Triangulated.WeakStabilityCondition.StabilityCondition.GroupAction
open unitInterval

universe w v u u'

namespace CategoryTheory.Triangulated.RootHyperplane

/-- **The clockwise semicircle is the counterclockwise one under `z ↦ -z`, run backwards**:
`-r e^{-iπt} = -(-r e^{iπ(1 - t)})`. -/
theorem semicircle_neg_eq {ρ r : ℝ} (hr : 0 < r) (hrρ : r ≤ ρ) (t : unitInterval) :
    semicircle hr hrρ (-1) (.inr rfl) t = negDisc ρ (semicircle hr hrρ 1 (.inl rfl) (σ t)) := by
  refine Subtype.ext ?_
  show -(r : ℂ) * Complex.exp (((Real.pi * (-1) * (t : ℝ) : ℝ) : ℂ) * Complex.I) =
    -(-(r : ℂ) * Complex.exp (((Real.pi * 1 * ((σ t : unitInterval) : ℝ) : ℝ) : ℂ) * Complex.I))
  rw [coe_symm_eq]
  have h : (((Real.pi * 1 * (1 - (t : ℝ)) : ℝ) : ℂ) * Complex.I) =
      ((Real.pi * (-1) * (t : ℝ) : ℝ) : ℂ) * Complex.I + Real.pi * Complex.I := by
    push_cast; ring
  rw [h, Complex.exp_add, Complex.exp_pi_mul_I]
  ring

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [Limits.HasZeroObject C] [HasShift C ℤ] [∀ m : ℤ, (shiftFunctor C m).Additive]
  [Pretriangulated C] [HomFiniteBounded k C] [∀ m : ℤ, (shiftFunctor C m).Linear k]
  [IsTriangulated C]
variable {Λ : Type u'} [AddCommGroup Λ] {v : K₀ C →+ Λ} {B : LinearMap.BilinForm ℤ Λ}
variable [TopologicalSpace (StabilityCondition.WithClassMap C v)]
variable [ContinuousConstSMul (AutPairQuot v) (StabilityCondition.WithClassMap C v)]

namespace LocalHypotheses

variable {S : C} (H : LocalHypotheses k C v B S)

/-- **The inverse twist maps `V` to itself** as soon as the counterclockwise lift from one point
`σ_{-r}` of the incoming lift ends at `T_S σ_{-r}`. -/
theorem mapsTo_component_inv_of_counterclockwise (cov : IsCoveringMap H.coord) {r : ℝ}
    (hr : 0 < r) (hrρ : r ≤ H.ρ)
    (h : (H.liftSemicircle cov hr hrρ 1 (.inl rfl) 1 : StabilityCondition.WithClassMap C v) =
      H.T • H.incoming (-r)) :
    MapsTo (H.T⁻¹ • ·) H.V H.V := by
  refine mapsTo_connectedComponentIn_of_mem (continuous_const_smul H.T⁻¹)
    (fun x hx ↦ H.inv_smul_mem_Q (connectedComponentIn_subset _ _ hx))
    (H.liftSemicircle cov hr hrρ 1 (.inl rfl) 1).2 ?_
  rw [h, inv_smul_smul]
  exact (H.incomingV hr hrρ).2

/-- **The clockwise half-turn from the counterclockwise one.** If the co-ordinate is a covering
map and, for all small `r > 0`, the lift from `σ_{-r}` of the counterclockwise semicircle ends at
`T_S σ_{-r}`, then the half-turn holds: the lift of the clockwise semicircle ends at
`T_S⁻¹ σ_{-r}`. -/
theorem HalfTurn.of_counterclockwise (cov : IsCoveringMap H.coord)
    (hccw : ∃ r₀ > 0, ∀ r (hr : 0 < r) (hrρ : r ≤ H.ρ), r ≤ r₀ →
      (H.liftSemicircle cov hr hrρ 1 (.inl rfl) 1 : StabilityCondition.WithClassMap C v) =
        H.T • H.incoming (-r)) :
    H.HalfTurn := by
  obtain ⟨r₀, hr₀, hccw⟩ := hccw
  refine ⟨cov, r₀, hr₀, fun r hr hrρ hrr₀ ↦ ⟨hccw r hr hrρ hrr₀, ?_⟩⟩
  have h := hccw r hr hrρ hrr₀
  have hmaps := H.mapsTo_component_inv_of_counterclockwise cov hr hrρ h
  let T' : C(H.V, H.V) :=
    { toFun := fun x ↦ ⟨H.T⁻¹ • x.1, hmaps x.2⟩
      continuous_toFun :=
        ((continuous_const_smul H.T⁻¹).comp continuous_subtype_val).subtype_mk _ }
  have hT' : H.coord ∘ T' = negDisc H.ρ ∘ H.coord := by
    ext x
    exact H.coord_inv_smul (connectedComponentIn_subset _ _ x.2)
  have := cov.liftPath_apply_one_of_symm T'.continuous hT'
    (semicircle hr hrρ 1 (.inl rfl)) (semicircle hr hrρ (-1) (.inr rfl))
    (semicircle_neg_eq hr hrρ) (e := H.incomingV hr hrρ)
    ((semicircle hr hrρ 1 (.inl rfl)).source.trans (H.coord_incomingV hr hrρ)) rfl
    (Subtype.ext (by
      show H.T⁻¹ • (H.liftSemicircle cov hr hrρ 1 (.inl rfl) 1 :
        StabilityCondition.WithClassMap C v) = _
      rw [h, inv_smul_smul]; rfl)) ((semicircle hr hrρ (-1) (.inr rfl)).source.trans
      (H.coord_incomingV hr hrρ))
  exact congrArg Subtype.val this

end LocalHypotheses

end CategoryTheory.Triangulated.RootHyperplane
