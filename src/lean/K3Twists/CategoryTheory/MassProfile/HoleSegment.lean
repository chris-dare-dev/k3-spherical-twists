/-
Copyright (c) 2026 Chris Dare. All rights reserved.
Released under the MIT license.
-/
import K3Twists.CategoryTheory.Triangulated.StabilityCondition.Mass.RadialLimit
import K3Twists.LinearAlgebra.Lattice.Mukai.RootLengths

/-!
# The two ends of the segment at a root hyperplane

Let `Z_*` be a positive period of a K3 surface lying on exactly one root hyperplane, the one of
`±δ`. Approaching `Z_*` along a ray of stability conditions, the normalized mass profiles converge
to the radial limit `[m_*]`; approaching it with a winding number `k` and distance `a` to the
hyperplane, they converge to points of the segment from `[m_*]` to the reduced `Hom` function
`[h̄_A]` of the marked spherical object `A`, according to the limit of `r = 2|k|a`. This file
shows that the two ends of the segment are distinct.

The class infimum of `m_*` on a root `γ` is `|Z_*(γ)|`
(`CategoryTheory.Triangulated.RadialRayHypotheses.classInf_radialProfile`), while every class
infimum of the integer-valued profile `h̄_A` is an integer (`Profile.exists_classInf_eq_natCast`).
If `m_* = c · h̄_A` on the spherical objects for some `c > 0`, the moduli `|Z_*(γ)|` of all roots
would be integer multiples of `c`, which they are not
(`Mukai.not_exists_forall_norm_realCharge_mem_zmultiples`).

The abstract step is `Profile.not_exists_eq_smul_of_classInf`, and its form as linear
independence of real functions, which is what the convergence criterion
`exists_tendsto_inv_apply_smul_iff` takes, is `Profile.linearIndependent_pair_of_not_eq_smul`.
The K3 statement is
`CategoryTheory.Triangulated.RadialRayHypotheses.not_exists_radialProfile_eq_smul`.

## Main results

* `Profile.not_exists_eq_smul_of_classInf`: a profile whose class infima on a set of classes are
  not all integer multiples of one positive number is not a positive multiple of an
  integer-valued profile.
* `Profile.linearIndependent_pair_of_not_eq_smul`: two nonnegative real functions, each nonzero
  somewhere, and not positively proportional on `𝒮`, are linearly independent.
* `CategoryTheory.Triangulated.RadialRayHypotheses.not_exists_radialProfile_eq_smul`: the radial
  limit at a point of exactly one root hyperplane is not a positive multiple of an
  integer-valued profile on the spherical objects.
-/

open Set
open scoped NNReal

namespace Profile

variable {Obj Λ : Type*} {𝒮 : Set Obj} {v : Obj → Λ}

/-- **Not a multiple of an integer profile.** If the class infima of `μ` on the classes of `R`,
each of which has an object of `𝒮`, are the values of `F` there, and these are not all integer
multiples of one positive number, then `μ` is not a positive multiple of an integer-valued profile
`h` on `𝒮`. -/
theorem not_exists_eq_smul_of_classInf {μ h : Profile Obj} {R : Set Λ} {F : Λ → ℝ}
    (hμ : ∀ γ ∈ R, (classInf 𝒮 v μ γ : ℝ) = F γ) (hh : ∀ E, ∃ n : ℕ, h E = n)
    (hne : ∀ γ ∈ R, (classFibre 𝒮 v γ).Nonempty)
    (hF : ¬ ∃ c : ℝ, 0 < c ∧ ∀ γ ∈ R, F γ ∈ AddSubgroup.zmultiples c) :
    ¬ ∃ c : ℝ≥0, 0 < c ∧ ∀ S ∈ 𝒮, μ S = c * h S := by
  rintro ⟨c, hc, hμh⟩
  refine hF ⟨c, hc, fun γ hγ => ?_⟩
  obtain ⟨n, hn, -⟩ := exists_classInf_eq_natCast (𝒮 := 𝒮) (v := v) (γ := γ) hh (hne γ hγ)
  have : classInf 𝒮 v μ γ = c * n := by
    rw [classInf_congr (ν := c • h) (fun S hS => by rw [hμh S hS]; rfl), classInf_smul, hn]
  rw [← hμ γ hγ, this]
  exact ⟨n, by simp [zsmul_eq_mul, mul_comm]⟩

/-- **Linear independence of the two ends.** Two nonnegative real functions `μ` and `h`, each
nonzero somewhere, such that `μ` is not a positive multiple of `h` on `𝒮`, are linearly
independent. -/
theorem linearIndependent_pair_of_not_eq_smul {μ h : Obj → ℝ} (hμ0 : ∀ E, 0 ≤ μ E)
    (hh0 : ∀ E, 0 ≤ h E) {E₀ E₁ : Obj} (hμE : μ E₀ ≠ 0) (hhE : h E₁ ≠ 0)
    (hne : ¬ ∃ c : ℝ, 0 < c ∧ ∀ S ∈ 𝒮, μ S = c * h S) : LinearIndependent ℝ ![μ, h] := by
  rw [LinearIndependent.pair_iff]
  intro s t hst
  have hpt : ∀ E, s * μ E + t * h E = 0 := fun E => by simpa using congrFun hst E
  by_cases hs : s = 0
  · subst hs
    have := hpt E₁
    simp only [zero_mul, zero_add, mul_eq_zero] at this
    exact ⟨rfl, this.resolve_right hhE⟩
  · exfalso
    have hμ : ∀ E, μ E = (-t / s) * h E := fun E => by
      field_simp; linarith [hpt E]
    rcases lt_or_ge 0 (-t / s) with hc | hc
    · exact hne ⟨-t / s, hc, fun S _ => hμ S⟩
    · have := hμ E₀
      have h1 : (-t / s) * h E₀ ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hc (hh0 E₀)
      exact hμE (le_antisymm (this ▸ h1) (hμ0 E₀))

end Profile

namespace CategoryTheory.Triangulated

open CategoryTheory.Pretriangulated Mukai

universe u w

variable {C : Type u} [Category.{w} C] [Limits.HasZeroObject C] [HasShift C ℤ]
  [Preadditive C] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]

namespace RadialRayHypotheses

variable {N E : Type*} [AddCommGroup N] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {b : N →ₗ[ℤ] N →ₗ[ℤ] ℤ} {bE : LinearMap.BilinForm ℝ E} {f : N →+ E}
  {v : K₀ C →+ MukaiLattice ℤ N} (I : RadialRayHypotheses C v)

/-- **The two ends of the segment are distinct.** Let the limiting period `Z_*` of a lifted ray
be the real charge `Z_{Ω₁, Ω₂}` of a positive plane on the Mukai lattice of an even lattice of
signature at most `(2, ·)` spanned over `ℝ` by `N`, killing the integral root `δ`. If every root
has, at every point of the ray, a semistable representative in `𝒮` (Kikuta–Koseki–Ouchi,
arXiv:2504.12253, Lemma 3.4), then the radial limit `m_*` is not a positive multiple on `𝒮` of
any integer-valued profile `h`, such as the reduced `Hom` function of a spherical object. -/
theorem not_exists_radialProfile_eq_smul (hb : ∀ x y, b x y = b y x)
    (heven : ∀ x, Even (b x x)) (hf : ∀ x y, bE (f x) (f y) = b x y)
    (hspan : Submodule.span ℝ (Set.range f) = ⊤) {u : N} (hu : b u u ≠ 0)
    (hbE : ∀ x y, bE x y = bE y x) (hnd : ∀ x, (∀ y, bE x y = 0) → x = 0)
    (hsig : sigPos (mukaiForm bE).toQuadraticMap ≤ 2) {Ω₁ Ω₂ : MukaiLattice ℝ E}
    (hΩ : ∀ a a' : ℝ, (a ≠ 0 ∨ a' ≠ 0) → 0 < selfPairing bE (a • Ω₁ + a' • Ω₂))
    (hZ : ∀ γ, I.Z₀ γ = realCharge bE Ω₁ Ω₂ (realModel f γ))
    {δ : MukaiLattice ℤ N} (hδ : IsSpherical b δ) (hZδ : I.Z₀ δ = 0) {𝒮 : Set C}
    (hrep : ∀ γ, IsSpherical b γ → ∀ a ∈ Ioc 0 I.a₀,
      ∃ S ∈ 𝒮, classOf C v S = γ ∧ ∃ φ, (I.cond a).slicing.P φ S)
    {h : Profile C} (hh : ∀ S, ∃ n : ℕ, h S = n) :
    ¬ ∃ c : ℝ≥0, 0 < c ∧ ∀ S ∈ 𝒮, I.radialProfile S = c * h S := by
  refine Profile.not_exists_eq_smul_of_classInf (R := {γ | IsSpherical b γ})
    (F := fun γ => ‖I.Z₀ γ‖) (fun γ hγ => I.classInf_radialProfile (hrep γ hγ)) hh
    (fun γ hγ => ?_) ?_
  · obtain ⟨S, hS, hSγ, -⟩ := hrep γ hγ I.a₀ ⟨I.a₀_pos, le_rfl⟩
    exact ⟨S, hS, hSγ⟩
  · rintro ⟨c, hc, hmem⟩
    refine not_exists_forall_norm_realCharge_mem_zmultiples hb heven hf hspan hu hbE hnd hsig hΩ
      hδ (by rw [← hZ]; exact hZδ) ⟨c, hc, fun γ hγ => ?_⟩
    simpa [hZ] using hmem γ hγ

end RadialRayHypotheses

end CategoryTheory.Triangulated
