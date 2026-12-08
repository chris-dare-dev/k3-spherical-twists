/-
Copyright (c) 2026 Chris Dare. All rights reserved.
Released under the MIT license.
-/
import K3Twists.CategoryTheory.Triangulated.StabilityCondition.HalfTurn
import K3Twists.CategoryTheory.Triangulated.StabilityCondition.Mass.PathVariation
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Masses near a hole: the radial limit and arcs about the hole

This file proves Lemma 21.2 of the paper (`lem:radial-mass-hole`) on the punctured normal disc of
a root hyperplane, from the local hypotheses and Lemma 18.1.

Let `H` be the local hypotheses at a point `W` of the hyperplane `δ^⊥` (`LocalHypotheses`), and
suppose the form satisfies `|B(δ, γ)| ≤ 2β ‖γ‖` for the norm of `H`. A path `s ↦ σ_s` in the
component `V` whose charges are those of the normal disc, `Z_{σ_s} = Z_{z(s)}`, with `z` a
`c`-Lipschitz function into the closed disc `|z| ≤ ρ`, satisfies the bounds of Lemma 18.1
(`PathChargeBounds`) with the norm of `H`, the constant `K` of the support bound, and Lipschitz
constant `cβ` (`LocalHypotheses.pathChargeBounds`): the charge `Z_z(γ) = W(γ) - (z/2) B(δ, γ)`
moves by `|z' - z| |B(δ, γ)| / 2`, and the support bound of `H` holds at every point of `V`.

Two instances give the lemma:

* (a) **The radial limit** (`LocalHypotheses.exists_tendsto_mass_incoming`): along the incoming
  lift `a ↦ σ_{-a}`, `0 < a ≤ ρ` (the radial segment, `|Z(δ)| = a`), the mass of every object has a
  limit `m_*(E)` as `a → 0+`, with `m_*(E) ≤ e^{Kβa} m_{σ_{-a}}(E)`.
* (b) **Arcs about the hole** (`LocalHypotheses.mass_le_exp_mul_mass_of_arc`): along a path in `V`
  over an arc `θ ↦ a e^{iθ}` of the circle `|z| = a`, the mass changes by a factor of at most
  `e^{Kβa |θ - θ'|}`; over an arc of angle at most `2π` this is `e^{2πKβ a}`, the bound
  `e^{C a}` of the paper.

The mass of `E` is assumed continuous along the path and to satisfy the local factor bound
(`LocalFactorBound`), as in `PathVariation.lean`: both are consequences of Bridgeland's
deformation theorem (openness of stability, Proposition 9.3 of the paper) and Ikeda's
subadditivity, which are not yet available here for an arbitrary path of stability conditions.

## Implementation notes

The paper's lemma is stated over a product neighbourhood with co-ordinates `(z, u)`; part (b)
there also moves along a segment in the `u`-directions. The local hypotheses have no
`u`-directions, so only the arcs occur here. A segment in the `u`-directions with `z` fixed is
again a path with the bounds of Lemma 18.1 and `|Z(δ)|` constant, to which
`PathChargeBounds.mass_le_exp_mul_mass` applies in the same way.
-/

noncomputable section

open Set Filter Topology Real

universe w v u u'

namespace CategoryTheory.Triangulated.RootHyperplane

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [Limits.HasZeroObject C] [HasShift C ℤ] [∀ m : ℤ, (shiftFunctor C m).Additive]
  [Pretriangulated C] [HomFiniteBounded k C] [∀ m : ℤ, (shiftFunctor C m).Linear k]
  [IsTriangulated C]
variable {Λ : Type u'} [AddCommGroup Λ] {v : K₀ C →+ Λ} {B : LinearMap.BilinForm ℤ Λ}
variable [TopologicalSpace (StabilityCondition.WithClassMap C v)]

/-- `θ ↦ e^{iθ}` is `1`-Lipschitz. -/
private theorem norm_exp_mul_I_sub_le (s s' : ℝ) :
    ‖Complex.exp ((s' : ℂ) * Complex.I) - Complex.exp ((s : ℂ) * Complex.I)‖ ≤ |s' - s| := by
  have h : Complex.exp ((s' : ℂ) * Complex.I) - Complex.exp ((s : ℂ) * Complex.I) =
      Complex.exp ((s : ℂ) * Complex.I) * (Complex.exp (Complex.I * ((s' - s : ℝ) : ℂ)) - 1) := by
    rw [mul_sub, mul_one, ← Complex.exp_add]
    congr 2
    push_cast
    ring
  rw [h, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
  simpa [Real.norm_eq_abs] using Real.norm_exp_I_mul_ofReal_sub_one_le (x := s' - s)

namespace LocalHypotheses

variable {S : C} (H : LocalHypotheses k C v B S)

omit [IsTriangulated C] in
/-- The charge of the normal disc moves by `|z' - z| |B(δ, γ)| / 2`. -/
theorem norm_discCharge_sub (z z' : ℂ) (γ : Λ) :
    ‖discCharge B H.W H.δ z' γ - discCharge B H.W H.δ z γ‖ = ‖z' - z‖ * |(B H.δ γ : ℝ)| / 2 := by
  simp only [discCharge_apply]
  rw [show H.W γ - z' / 2 * (B H.δ γ : ℂ) - (H.W γ - z / 2 * (B H.δ γ : ℂ)) =
    -((z' - z) * ((B H.δ γ : ℝ) : ℂ) / 2) by push_cast; ring]
  rw [norm_neg, norm_div, norm_mul, Complex.norm_real, Real.norm_eq_abs]
  norm_num

omit [IsTriangulated C] in
/-- **Lemma 18.1 applies to paths over the normal disc.** Let `σ` map `I` into `V` with charges
`Z_{z(s)}`, `z` a `c`-Lipschitz function into the closed disc `|z| ≤ ρ`, and suppose
`|B(δ, γ)| ≤ 2β ‖γ‖` and `K ≥ 0`. Then the path satisfies the bounds of `PathChargeBounds` with
the norm of `H`, the support constant `K` and Lipschitz constant `cβ`. -/
theorem pathChargeBounds {β c : ℝ} (hβ : 0 ≤ β) (hc : 0 ≤ c) (hK : 0 ≤ H.K)
    (hB : ∀ γ, |(B H.δ γ : ℝ)| ≤ 2 * β * H.norm γ) {σ : ℝ → StabilityCondition.WithClassMap C v}
    {I : Set ℝ} (hσV : MapsTo σ I H.V) {z : ℝ → ℂ} (hz : ∀ s ∈ I, ‖z s‖ ≤ H.ρ)
    (hzL : ∀ s ∈ I, ∀ s' ∈ I, ‖z s' - z s‖ ≤ c * |s' - s|)
    (hσZ : ∀ s ∈ I, (σ s).Z = discCharge B H.W H.δ (z s)) :
    PathChargeBounds (fun s ↦ (σ s).toWithClassMap) I H.norm H.δ H.K (c * β) where
  K₀_nonneg := hK
  c₀_nonneg := mul_nonneg hc hβ
  lipschitz s hs s' hs' γ := by
    rw [hσZ s hs, hσZ s' hs', norm_discCharge_sub]
    calc ‖z s' - z s‖ * |(B H.δ γ : ℝ)| / 2 ≤ (c * |s' - s|) * (2 * β * H.norm γ) / 2 := by
          exact div_le_div_of_nonneg_right
            (mul_le_mul (hzL s hs s' hs') (hB γ) (abs_nonneg _) (by positivity)) (by norm_num)
      _ = c * β * |s' - s| * H.norm γ := by ring
  support s hs F hF hδ hδ' := by
    obtain ⟨t, ht, φ, hst⟩ := hF
    rw [hσZ s hs]
    exact H.supportBound (σ t) (hσV ht) F φ hst hδ hδ' (z s) (hz s hs)

/-- The incoming lift as a function of the radius: `a ↦ σ_{-a}`. -/
def radial (a : ℝ) : StabilityCondition.WithClassMap C v := H.incoming (-a)

omit [IsTriangulated C] in
theorem radial_mem {a : ℝ} (ha : a ∈ Ioc 0 H.ρ) : H.radial a ∈ H.V :=
  H.incoming_mem _ ⟨by linarith [ha.2], by linarith [ha.1]⟩

omit [IsTriangulated C] in
theorem radial_Z {a : ℝ} (ha : a ∈ Ioc 0 H.ρ) :
    (H.radial a).Z = discCharge B H.W H.δ ((-a : ℝ) : ℂ) :=
  H.incoming_Z _ ⟨by linarith [ha.2], by linarith [ha.1]⟩

omit [IsTriangulated C] in
/-- **Lemma 21.2 (a): the radial limit.** Along the radial segment `a ↦ σ_{-a}`, `0 < a ≤ ρ`, of
the incoming lift, the mass of an object `E` (continuous along the segment, with the local factor
bound) has a limit `m_*(E)` as `a → 0+`, and `m_*(E) ≤ e^{Kβa} m_{σ_{-a}}(E)`. -/
theorem exists_tendsto_mass_incoming {β : ℝ} (hβ : 0 ≤ β) (hK : 0 ≤ H.K)
    (hB : ∀ γ, |(B H.δ γ : ℝ)| ≤ 2 * β * H.norm γ) {E : C}
    (hcont : ContinuousOn (fun a ↦ (H.radial a).mass E) (Ioc 0 H.ρ))
    (hE : LocalFactorBound (fun a ↦ (H.radial a).toWithClassMap) (Ioc 0 H.ρ) E) :
    ∃ m : ℝ, Tendsto (fun a ↦ (H.radial a).mass E) (𝓝[>] 0) (𝓝 m) ∧
      ∀ a ∈ Ioc 0 H.ρ, m ≤ exp (H.K * (1 * β) * a) * (H.radial a).mass E := by
  have hPB := H.pathChargeBounds hβ zero_le_one hK hB (σ := H.radial)
    (fun a ha ↦ H.radial_mem ha) (z := fun a ↦ ((-a : ℝ) : ℂ))
    (fun a ha ↦ by simp [abs_of_pos ha.1, ha.2])
    (fun a _ a' _ ↦ by
      refine le_of_eq ?_
      rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, one_mul,
        show -a' - -a = -(a' - a) by ring, abs_neg])
    (fun a ha ↦ H.radial_Z ha)
  refine hPB.exists_tendsto_mass_nhdsGT H.ρ_pos hcont hE fun a ha b hb hab ↦ ?_
  change ‖(H.radial a).Z H.δ‖ ≤ ‖(H.radial b).Z H.δ‖
  rw [H.Z_root_of_mem (H.radial_Z ha), H.Z_root_of_mem (H.radial_Z hb)]
  simp [abs_of_pos ha.1, abs_of_pos hb.1, hab]

omit [IsTriangulated C] in
/-- **Lemma 21.2 (b): arcs about the hole.** Let `θ ↦ σ_θ` map the interval `I` into `V`, over
the arc `θ ↦ a e^{iθ}` of the circle `|z| = a ≤ ρ`. Then for an object `E` (continuous along the
arc, with the local factor bound), `m_{σ_θ}(E) ≤ e^{Kβa |θ - θ'|} m_{σ_θ'}(E)`. Over an arc of
angle at most `2π` the masses at the two ends differ by a factor of at most `e^{2πKβ a}`. -/
theorem mass_le_exp_mul_mass_of_arc {β : ℝ} (hβ : 0 ≤ β) (hK : 0 ≤ H.K)
    (hB : ∀ γ, |(B H.δ γ : ℝ)| ≤ 2 * β * H.norm γ) {a : ℝ} (ha : 0 ≤ a) (haρ : a ≤ H.ρ)
    {σ : ℝ → StabilityCondition.WithClassMap C v} {I : Set ℝ} (hI : I.OrdConnected)
    (hσV : MapsTo σ I H.V)
    (hσZ : ∀ θ ∈ I, (σ θ).Z = discCharge B H.W H.δ (a * Complex.exp ((θ : ℂ) * Complex.I)))
    {E : C} (hE0 : ¬Limits.IsZero E) (hcont : ContinuousOn (fun θ ↦ (σ θ).mass E) I)
    (hE : LocalFactorBound (fun θ ↦ (σ θ).toWithClassMap) I E) {θ θ' : ℝ} (hθ : θ ∈ I)
    (hθ' : θ' ∈ I) :
    (σ θ).mass E ≤ exp (H.K * (a * β) * |θ - θ'|) * (σ θ').mass E := by
  have hnorm : ∀ θ : ℝ, ‖(a : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)‖ = a := fun θ ↦ by
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg ha]
  have hPB := H.pathChargeBounds hβ ha hK hB hσV
    (z := fun θ ↦ (a : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))
    (fun θ _ ↦ (hnorm θ).le.trans haρ)
    (fun s _ s' _ ↦ by
      rw [← mul_sub, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ha]
      exact mul_le_mul_of_nonneg_left (norm_exp_mul_I_sub_le s s') ha)
    hσZ
  refine hPB.mass_le_exp_mul_mass hI hE0 hcont hE (fun s hs s' hs' ↦ ?_) hθ hθ'
  rw [H.Z_root_of_mem (hσZ s hs), H.Z_root_of_mem (hσZ s' hs'), hnorm, hnorm]

end LocalHypotheses

end CategoryTheory.Triangulated.RootHyperplane
