/-
Copyright (c) 2026 Chris Dare. All rights reserved.
Released under the MIT license.
-/
import K3Twists.CategoryTheory.Triangulated.StabilityCondition.HalfTurn
import K3Twists.Topology.Covering.HalfTurn

/-!
# A circuit about a root hyperplane acts by the square of the twist

This file proves Lemma 21.1 of the paper (`lem:meridian`) on the punctured normal disc of a root
hyperplane. Let `H` be the local hypotheses at a point `W` of the hyperplane `δ^⊥` for a
`2`-spherical object `S` of class `δ`, with `V` the component of the stability conditions over the
punctured disc `0 < |z| ≤ ρ`, and suppose the half-turn (`LocalHypotheses.HalfTurn`): the
co-ordinate `z = Z(δ)` is a covering of the punctured disc by `V`, and for small `r` the lift of
the semicircle from `-r` to `r` from the point `σ_{-r}` of the incoming lift ends at `T_S σ_{-r}`.

The **meridian** through `z` is the loop `t ↦ z e^{2πi s t}` (`discLoop`: counterclockwise for
`s = 1`, clockwise for `s = -1`). Then for every `σ ∈ V`, not only for the points of the incoming
lift, the lift from `σ` of the counterclockwise meridian through `Z_σ(δ)` ends at `T_S² σ`, and the
lift of the clockwise meridian ends at `T_S⁻² σ`
(`LocalHypotheses.HalfTurn.liftMeridian_apply_one`, `liftMeridian_neg_apply_one`).

The proof is the paper's: at the points `σ_{-r}` of the incoming lift the meridian is the circle
`circle` (the semicircle followed by its image under `z ↦ -z`), whose lift ends at `T_S² σ_{-r}`
(`LocalHypotheses.HalfTurn.liftCircle_apply_one`, Remark 18.7); the base point is then moved over
the connected space `V` by homotopy lifting (`IsCoveringMap.liftPath_meridian_apply_one_eq`).

## Main definitions

* `RootHyperplane.discLoop ρ s`: the family of meridians `(t, z) ↦ z e^{2πi s t}` of the punctured
  disc.

## Main results

* `RootHyperplane.meridian_discLoop_leftPt`: the meridian through `-r` is `circle`.
* `LocalHypotheses.HalfTurn.liftMeridian_apply_one`,
  `LocalHypotheses.HalfTurn.liftMeridian_neg_apply_one`: Lemma 21.1 on the normal disc.
* `LocalHypotheses.HalfTurn.mapsTo_component_sq`: `T_S²` maps `V` to itself.

## Implementation notes

The paper states the lemma over a product neighbourhood `D* × U` of a charge `Z_*` with
`Z_*(δ) = 0`, with co-ordinates `(z, u)`. Here the `u`-directions are absent: the base is the
punctured normal disc of the local hypotheses. The topological core,
`IsCoveringMap.liftPath_meridian_apply_one_eq`, takes any family of loops over any base and so
applies to the product unchanged once the covering of `D* × U` is available.
-/

noncomputable section

open Set Function

universe w v u u'

namespace CategoryTheory.Triangulated.RootHyperplane

section Loop

open unitInterval

/-- `‖z e^{iθ}‖ = ‖z‖`. -/
private theorem norm_mul_exp_ofReal_mul_I (z : ℂ) (θ : ℝ) :
    ‖z * Complex.exp ((θ : ℂ) * Complex.I)‖ = ‖z‖ := by
  rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one]

/-- **The meridians of the punctured disc**: `(t, z) ↦ z e^{2πi s t}`, the loop through `z` once
round the hole (counterclockwise for `s = 1`, clockwise for `s = -1`). -/
def discLoop (ρ s : ℝ) : C(I × puncturedDisc ρ, puncturedDisc ρ) where
  toFun p := ⟨(p.2 : ℂ) * Complex.exp (((2 * Real.pi * s * p.1 : ℝ) : ℂ) * Complex.I), by
    have h := p.2.2
    simp only [puncturedDisc, mem_ofPred_eq] at h ⊢
    rw [norm_mul_exp_ofReal_mul_I]
    exact h⟩
  continuous_toFun := by
    refine Continuous.subtype_mk ?_ _
    fun_prop

@[simp]
theorem coe_discLoop_apply (ρ s : ℝ) (t : I) (z : puncturedDisc ρ) :
    (discLoop ρ s (t, z) : ℂ) =
      z * Complex.exp (((2 * Real.pi * s * t : ℝ) : ℂ) * Complex.I) := rfl

theorem discLoop_zero (ρ s : ℝ) (z : puncturedDisc ρ) : discLoop ρ s (0, z) = z :=
  Subtype.ext (by simp)

theorem discLoop_one (ρ s : ℝ) (hs : s = 1 ∨ s = -1) (z : puncturedDisc ρ) :
    discLoop ρ s (1, z) = z := by
  refine Subtype.ext ?_
  have h : Complex.exp (((2 * Real.pi * s * ((1 : I) : ℝ) : ℝ) : ℂ) * Complex.I) = 1 := by
    rcases hs with rfl | rfl
    · simpa [mul_comm] using Complex.exp_two_pi_mul_I
    · rw [Set.Icc.coe_one, mul_one]
      push_cast
      rw [show (2 * (Real.pi : ℂ) * -1) * Complex.I = -(2 * Real.pi * Complex.I) by ring,
        Complex.exp_neg, Complex.exp_two_pi_mul_I, inv_one]
  rw [coe_discLoop_apply, h, mul_one]

/-- `e^{iπs} = -1` for `s = ±1`. -/
private theorem exp_pi_mul_I_of_sign {s : ℝ} (hs : s = 1 ∨ s = -1) :
    Complex.exp (((Real.pi * s : ℝ) : ℂ) * Complex.I) = -1 := by
  rcases hs with rfl | rfl <;> simp

/-- **The meridian through `-r` is the circle**: the semicircle from `-r` to `r` followed by its
image under `z ↦ -z`. -/
theorem meridian_discLoop_leftPt {ρ r : ℝ} (hr : 0 < r) (hrρ : r ≤ ρ) (s : ℝ)
    (hs : s = 1 ∨ s = -1) :
    IsCoveringMap.meridian (discLoop ρ s) (leftPt hr hrρ) =
      (circle hr hrρ s hs : C(I, puncturedDisc ρ)) := by
  ext t
  rw [IsCoveringMap.meridian_apply, coe_discLoop_apply,
    show ((circle hr hrρ s hs : C(I, puncturedDisc ρ)) t) = circle hr hrρ s hs t from rfl,
    circle, Path.trans_apply]
  split_ifs with h
  · simp only [semicircle, leftPt]
    congr 2
    push_cast
    ring
  · change -(r : ℂ) * Complex.exp (((2 * Real.pi * s * t : ℝ) : ℂ) * Complex.I) =
      -(-(r : ℂ) * Complex.exp (((Real.pi * s * (2 * (t : ℝ) - 1) : ℝ) : ℂ) * Complex.I))
    have hsplit : (((Real.pi * s * (2 * (t : ℝ) - 1) : ℝ) : ℂ) * Complex.I) =
        ((2 * Real.pi * s * t : ℝ) : ℂ) * Complex.I + ((-(Real.pi * s) : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    have hneg : Complex.exp (((-(Real.pi * s) : ℝ) : ℂ) * Complex.I) = -1 := by
      rw [show ((-(Real.pi * s) : ℝ) : ℂ) * Complex.I = -(((Real.pi * s : ℝ) : ℂ) * Complex.I) by
        push_cast; ring, Complex.exp_neg, exp_pi_mul_I_of_sign hs]
      norm_num
    rw [hsplit, Complex.exp_add, hneg]
    ring

/-- Lifts of equal paths from one point agree. -/
private theorem liftPath_congr {E X : Type*} [TopologicalSpace E] [TopologicalSpace X]
    {p : E → X} (cov : IsCoveringMap p) {γ γ' : C(I, X)} (h : γ = γ') (e : E)
    (h₁ : γ 0 = p e) (h₂ : γ' 0 = p e) : cov.liftPath γ e h₁ = cov.liftPath γ' e h₂ := by
  subst h; rfl

end Loop

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [Limits.HasZeroObject C] [HasShift C ℤ] [∀ m : ℤ, (shiftFunctor C m).Additive]
  [Pretriangulated C] [HomFiniteBounded k C] [∀ m : ℤ, (shiftFunctor C m).Linear k]
  [IsTriangulated C]
variable {Λ : Type u'} [AddCommGroup Λ] {v : K₀ C →+ Λ} {B : LinearMap.BilinForm ℤ Λ}
variable [TopologicalSpace (StabilityCondition.WithClassMap C v)]
  [ContinuousConstSMul (WeakStabilityCondition.StabilityCondition.GroupAction.AutPairQuot v)
    (StabilityCondition.WithClassMap C v)]

namespace LocalHypotheses.HalfTurn

variable {S : C} {H : LocalHypotheses k C v B S} (hH : H.HalfTurn)
include hH

/-- **Lemma 21.1 on the normal disc, counterclockwise.** For every `σ ∈ V`, the lift from `σ` of
the counterclockwise meridian through `Z_σ(δ)` ends at `T_S² σ`. -/
theorem liftMeridian_apply_one (σ : H.V) :
    hH.covering.liftPath (IsCoveringMap.meridian (discLoop H.ρ 1) (H.coord σ)) σ
        (discLoop_zero _ _ _) 1 = hH.TV (hH.TV σ) := by
  haveI : PreconnectedSpace H.V :=
    Subtype.preconnectedSpace isPreconnected_connectedComponentIn
  obtain ⟨r₀, hr₀, h⟩ := hH.liftCircle_apply_one
  set r := min r₀ H.ρ
  have hr : 0 < r := lt_min hr₀ H.ρ_pos
  have hrρ : r ≤ H.ρ := min_le_right _ _
  have hpTT : H.coord ∘ (hH.TV ∘ hH.TV) = H.coord := by
    funext x
    have h1 : H.coord (hH.TV (hH.TV x)) = negDisc H.ρ (H.coord (hH.TV x)) :=
      congr_fun hH.coord_comp_TV (hH.TV x)
    have h2 : H.coord (hH.TV x) = negDisc H.ρ (H.coord x) := congr_fun hH.coord_comp_TV x
    change H.coord (hH.TV (hH.TV x)) = H.coord x
    rw [h1, h2, negDisc_negDisc]
  refine hH.covering.liftPath_meridian_apply_one_eq (discLoop H.ρ 1) (discLoop_zero _ _)
    (discLoop_one _ _ (.inl rfl)) (hH.TV.continuous.comp hH.TV.continuous) hpTT
    (e₁ := H.incomingV hr hrρ) ?_ σ
  have key := liftPath_congr hH.covering
    (γ := IsCoveringMap.meridian (discLoop H.ρ 1) (H.coord (H.incomingV hr hrρ)))
    (by rw [← H.coord_incomingV hr hrρ, meridian_discLoop_leftPt hr hrρ 1 (.inl rfl)]; rfl)
    (H.incomingV hr hrρ) (discLoop_zero _ _ _)
    ((circle hr hrρ 1 (.inl rfl)).source.trans (H.coord_incomingV hr hrρ))
  exact Subtype.ext ((congrArg (fun f ↦ ((f 1 : H.V) : StabilityCondition.WithClassMap C v))
    key).trans (h r hr hrρ (min_le_left _ _)).1)

/-- **Lemma 21.1 on the normal disc, clockwise.** For every `σ ∈ V`, the lift from `σ` of the
clockwise meridian through `Z_σ(δ)` ends at `T_S⁻² σ`. -/
theorem liftMeridian_neg_apply_one (σ : H.V) :
    hH.covering.liftPath (IsCoveringMap.meridian (discLoop H.ρ (-1)) (H.coord σ)) σ
        (discLoop_zero _ _ _) 1 = hH.TVinv (hH.TVinv σ) := by
  haveI : PreconnectedSpace H.V :=
    Subtype.preconnectedSpace isPreconnected_connectedComponentIn
  obtain ⟨r₀, hr₀, h⟩ := hH.liftCircle_apply_one
  set r := min r₀ H.ρ
  have hr : 0 < r := lt_min hr₀ H.ρ_pos
  have hrρ : r ≤ H.ρ := min_le_right _ _
  have hpTT : H.coord ∘ (hH.TVinv ∘ hH.TVinv) = H.coord := by
    funext x
    have h1 : H.coord (hH.TVinv (hH.TVinv x)) = negDisc H.ρ (H.coord (hH.TVinv x)) :=
      congr_fun hH.coord_comp_TVinv (hH.TVinv x)
    have h2 : H.coord (hH.TVinv x) = negDisc H.ρ (H.coord x) := congr_fun hH.coord_comp_TVinv x
    change H.coord (hH.TVinv (hH.TVinv x)) = H.coord x
    rw [h1, h2, negDisc_negDisc]
  refine hH.covering.liftPath_meridian_apply_one_eq (discLoop H.ρ (-1)) (discLoop_zero _ _)
    (discLoop_one _ _ (.inr rfl)) (hH.TVinv.continuous.comp hH.TVinv.continuous) hpTT
    (e₁ := H.incomingV hr hrρ) ?_ σ
  have key := liftPath_congr hH.covering
    (γ := IsCoveringMap.meridian (discLoop H.ρ (-1)) (H.coord (H.incomingV hr hrρ)))
    (by rw [← H.coord_incomingV hr hrρ, meridian_discLoop_leftPt hr hrρ (-1) (.inr rfl)]; rfl)
    (H.incomingV hr hrρ) (discLoop_zero _ _ _)
    ((circle hr hrρ (-1) (.inr rfl)).source.trans (H.coord_incomingV hr hrρ))
  exact Subtype.ext ((congrArg (fun f ↦ ((f 1 : H.V) : StabilityCondition.WithClassMap C v))
    key).trans (h r hr hrρ (min_le_left _ _)).2)

/-- **`T_S²` maps `V` to itself**, the second statement of Lemma 21.1. -/
theorem mapsTo_component_sq : MapsTo (fun σ ↦ H.T • H.T • σ) H.V H.V :=
  fun _ hσ ↦ hH.mapsTo_component (hH.mapsTo_component hσ)

end LocalHypotheses.HalfTurn

end CategoryTheory.Triangulated.RootHyperplane
