/-
Copyright (c) 2026 Chris Dare. All rights reserved.
Released under the MIT license.
-/
import K3Twists.AlgebraicGeometry.Surface.K3.Compactification
import K3Twists.AlgebraicGeometry.Surface.K3.StableNorm

/-!
# The compactification of a projective K3 surface without the stable norm

On the distinguished component of a projective K3 surface the stable norm is the gauge `N_Z` of
the central charge (`ProjectiveK3Hypotheses.RealForm.stableNorm_eq_gauge`). So the seminorm
co-ordinate of the compactification `Γ^ν` is a function of the charge co-ordinate, and the third
co-ordinate can be forgotten: the projection `(p, W, ν) ↦ (p, W)` is a homeomorphism of `Γ^ν` onto
the period graph `Γ`, the closure of the image of `(p, W)`. A point of `Γ` is on the boundary
exactly when its charge `W` is outside the period domain: when the real and imaginary parts of
`W` do not span a positive definite plane, or `W` vanishes on a root.

The co-ordinates are those of `StableNormGraphHypotheses` with values in
`(P × (V →L[ℝ] ℂ)) × (V →ᵤ[{S | IsCompact S}] ℝ)`: the masses in a space `P`, the charge `W`
rotated by a unit complex number and divided by the mass of `G`, and the stable norm divided by
the mass of `G`, with the topology of uniform convergence on compact sets.

## Main statements

* `PositiveConeGauge.gauge_smul_apply`: `N_{cW} = |c| N_W`.
* `K3Type.isClosed_setOf_isPositiveSemidefinite`: for a nondegenerate symmetric form the charges
  whose rows span a positive semidefinite subspace form a closed set, so the charges of the period
  graph are positive semidefinite.
* `ProjectiveK3Hypotheses.RealForm.forgetNorm`: the projection `Γ^ν → Γ`, a homeomorphism.
* `ProjectiveK3Hypotheses.RealForm.not_mem_range_iff`: a point of `Γ^ν` is on the boundary exactly
  when its charge is outside the period domain.

## Tags

K3 surface, compactification, period, stable norm
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits Set Topology PositiveConeGauge UniformConvergence

namespace PositiveConeGauge

variable {V : Type*} [AddCommGroup V] [Module ℝ V] {B : LinearMap.BilinForm ℝ V}
  {Δ : Set V} {hΔ : ∀ δ ∈ Δ, -δ ∈ Δ} {he : ∃ e, 0 < B e e} {W : V →ₗ[ℝ] ℂ}

/-- **The gauge is homogeneous in the charge**: `N_{cW} = |c| N_W` for `c ≠ 0`. -/
theorem gauge_smul_apply {c : ℂ} (hc : c ≠ 0) (v : V) :
    gauge B Δ hΔ he (c • W) v = ‖c‖ * gauge B Δ hΔ he W v := by
  have hc' : 0 < ‖c‖ := norm_pos_iff.mpr hc
  apply le_antisymm
  · have h := le_gauge (W := W) (hΔ := hΔ) (he := he) (‖c‖₊⁻¹ • gauge B Δ hΔ he (c • W))
      fun w hw => by
        rw [smul_apply, NNReal.smul_def, smul_eq_mul, NNReal.coe_inv, coe_nnNorm]
        calc ‖c‖⁻¹ * gauge B Δ hΔ he (c • W) w ≤ ‖c‖⁻¹ * ‖(c • W) w‖ := by
              gcongr
              exact gauge_le_norm hw
          _ = ‖W w‖ := by
              rw [LinearMap.smul_apply, norm_smul]
              field_simp
    have := h v
    rw [smul_apply, NNReal.smul_def, smul_eq_mul, NNReal.coe_inv, coe_nnNorm,
      inv_mul_le_iff₀ hc'] at this
    exact this
  · have h := le_gauge (W := c • W) (hΔ := hΔ) (he := he) (‖c‖₊ • gauge B Δ hΔ he W)
      fun w hw => by
        rw [smul_apply, NNReal.smul_def, smul_eq_mul, coe_nnNorm, LinearMap.smul_apply,
          norm_smul]
        gcongr
        exact gauge_le_norm hw
    have := h v
    rwa [smul_apply, NNReal.smul_def, smul_eq_mul, coe_nnNorm] at this

end PositiveConeGauge

namespace K3Type

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {B : LinearMap.BilinForm ℝ V}

omit [FiniteDimensional ℝ V] in
/-- A rotation and rescaling of a charge whose rows span a positive semidefinite subspace has
rows spanning the same subspace. -/
theorem IsPositiveSemidefinite.smul {W : V →ₗ[ℝ] ℂ} (h : IsPositiveSemidefinite B W) (c : ℂ) :
    IsPositiveSemidefinite B (c • W) := by
  obtain ⟨a, b, hW, hpsd⟩ := h
  refine ⟨c.re • a - c.im • b, c.im • a + c.re • b, fun v => ?_, fun s t => ?_⟩
  · rw [LinearMap.smul_apply, hW v]
    apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im]
    ring
  · have := hpsd (s * c.re + t * c.im) (t * c.re - s * c.im)
    have hx : s • (c.re • a - c.im • b) + t • (c.im • a + c.re • b) =
        (s * c.re + t * c.im) • a + (t * c.re - s * c.im) • b := by module
    rw [hx]
    exact this

/-- The charge with rows `a` and `b`: `v ↦ B(a, v) + i B(b, v)`. -/
def rowCharge (B : LinearMap.BilinForm ℝ V) : (V × V) →ₗ[ℝ] (V →L[ℝ] ℂ) where
  toFun ab := LinearMap.toContinuousLinearMap
    ((B ab.1).smulRight (1 : ℂ) + (B ab.2).smulRight Complex.I)
  map_add' x y := by
    ext v
    simp [add_mul]
    ring
  map_smul' r x := by
    ext v
    simp [mul_assoc]

theorem rowCharge_apply (ab : V × V) (v : V) :
    rowCharge B ab v = ⟨B ab.1 v, B ab.2 v⟩ := by
  apply Complex.ext <;> simp [rowCharge]

/-- **The positive semidefinite charges form a closed set** for a nondegenerate form: `W` is
`v ↦ B(a, v) + i B(b, v)` for a unique pair `(a, b)`, which depends continuously on `W`. -/
theorem isClosed_setOf_isPositiveSemidefinite (hnondeg : ∀ x, x ≠ 0 → ∃ y, B x y ≠ 0) :
    IsClosed {W : V →L[ℝ] ℂ | IsPositiveSemidefinite B (W : V →ₗ[ℝ] ℂ)} := by
  have hinj : Function.Injective (rowCharge B) := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    rintro ⟨a, b⟩ h
    have hre : ∀ v, B a v = 0 := fun v => by
      simpa [rowCharge_apply] using congrArg Complex.re (DFunLike.congr_fun h v)
    have him : ∀ v, B b v = 0 := fun v => by
      simpa [rowCharge_apply] using congrArg Complex.im (DFunLike.congr_fun h v)
    ext
    · by_contra ha
      obtain ⟨y, hy⟩ := hnondeg a ha
      exact hy (hre y)
    · by_contra hb
      obtain ⟨y, hy⟩ := hnondeg b hb
      exact hy (him y)
  have hdim : Module.finrank ℝ (V × V) = Module.finrank ℝ (V →L[ℝ] ℂ) := by
    rw [Module.finrank_prod, ← LinearMap.toContinuousLinearMap.finrank_eq, Module.finrank_linearMap,
      Complex.finrank_real_complex]
    ring
  let e : (V × V) ≃L[ℝ] (V →L[ℝ] ℂ) :=
    (LinearMap.linearEquivOfInjective (rowCharge B) hinj hdim).toContinuousLinearEquiv
  have hS : IsClosed
      {ab : V × V | ∀ s t : ℝ, 0 ≤ B (s • ab.1 + t • ab.2) (s • ab.1 + t • ab.2)} := by
    simp only [ofPred_forall]
    exact isClosed_iInter fun s => isClosed_iInter fun t =>
      isClosed_le continuous_const ((continuous_sq B).comp
        ((continuous_fst.const_smul s).add (continuous_snd.const_smul t)))
  convert e.toHomeomorph.isClosed_image.mpr hS using 1
  ext W
  constructor
  · rintro ⟨a, b, hW, hpsd⟩
    refine ⟨(a, b), hpsd, ?_⟩
    ext1 v
    change rowCharge B (a, b) v = W v
    rw [rowCharge_apply]
    exact (hW v).symm
  · rintro ⟨⟨a, b⟩, hpsd, rfl⟩
    exact ⟨a, b, fun v => rowCharge_apply (a, b) v, hpsd⟩

end K3Type

namespace AlgebraicGeometry.K3.ProjectiveK3Hypotheses.RealForm

open CategoryTheory.Triangulated K3Type

universe u v u'

variable {C : Type u} [Category.{v} C] [HasZeroObject C] [HasShift C ℤ]
  [Preadditive C] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] [Linear ℂ C]
  [IsTriangulated C]
  {Λ : Type u'} [AddCommGroup Λ] {q : LinearMap.BilinForm ℤ Λ} {v : K₀ C →+ Λ}
  {Stab : Type*} [PseudoMetricSpace Stab] {Γ : Type*} [Group Γ] [MulAction Γ Stab]
  {Mark : Type*} {K : ProjectiveK3Hypotheses C q v Stab Γ Mark}
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {R : K.RealForm V}

attribute [local instance] IsK3Form.t2Space_uniformOnFun

variable {M P : Type*} [TopologicalSpace M] [MulAction Γ M] [TopologicalSpace P] [T2Space P]
  (F : IsK3Form R.B (R.classData.ι '' roots R.classData R.B))
  {SG : StableNormGraphHypotheses K.toStabilitySpaceHypotheses K.G K.marked M
    ((P × (V →L[ℝ] ℂ)) × (V →ᵤ[{S : Set V | IsCompact S}] ℝ))}
  {μ : Stab → Seminorm ℝ V} {p : Stab → P} {u : Stab → ℂ}

/-- **The normalized co-ordinates.** At the image of `σ` the co-ordinates of `Ψ` are the masses
`p σ`, the central charge rotated by the unit complex number `u σ` and divided by the mass of
`G`, and the stable norm `μ σ` divided by the mass of `G`. -/
def IsNormalized (SG : StableNormGraphHypotheses K.toStabilitySpaceHypotheses K.G K.marked M
    ((P × (V →L[ℝ] ℂ)) × (V →ᵤ[{S : Set V | IsCompact S}] ℝ)))
    (μ : Stab → Seminorm ℝ V) (p : Stab → P) (u : Stab → ℂ) : Prop :=
  (∀ σ, ‖u σ‖ = 1) ∧ ∀ σ, SG.Ψ (SG.quot σ) =
    ((p σ, (u σ / ((K.cond σ).mass K.G : ℂ)) • LinearMap.toContinuousLinearMap (R.Z σ)),
      UniformOnFun.ofFun _ fun x => μ σ x / (K.cond σ).mass K.G)

variable (hcl : K.SemistableClassClosed) (hμ : StableNormHypothesis R.classData μ)
  (hN : R.IsNormalized SG μ p u)
include F hcl hμ hN

/-- **The seminorm co-ordinate is the gauge of the charge co-ordinate**: `ν = N_W` at every point
of `M`. -/
theorem snd_Ψ_eq_gaugeFun (x : M) : (SG.Ψ x).2 = F.gaugeFun (SG.Ψ x).1.2 := by
  obtain ⟨σ, rfl⟩ := SG.quot_surjective x
  rw [hN.2 σ]
  have hm := K.mass_G_pos σ
  have hc : u σ / ((K.cond σ).mass K.G : ℂ) ≠ 0 :=
    div_ne_zero (fun h => by simpa [h] using hN.1 σ) (by exact_mod_cast hm.ne')
  change UniformOnFun.ofFun _ _ = UniformOnFun.ofFun _ _
  congr 1
  funext x
  simp only [ContinuousLinearMap.toLinearMap_smul, LinearMap.coe_toContinuousLinearMap]
  rw [gauge_smul_apply hc, ← R.stableNorm_eq_gauge hcl μ hμ σ, norm_div, hN.1 σ,
    Complex.norm_real, Real.norm_eq_abs, abs_of_pos hm]
  field_simp

omit [IsTriangulated C] hcl hμ in
/-- **The charges of the period graph are positive semidefinite**: the charges of `Stab†(X)` span
positive definite planes, and limits of such charges span positive semidefinite subspaces. -/
theorem isPositiveSemidefinite_of_mem_closure {γ : P × (V →L[ℝ] ℂ)}
    (hγ : γ ∈ closure (range fun x => (SG.Ψ x).1)) :
    IsPositiveSemidefinite R.B (γ.2 : V →ₗ[ℝ] ℂ) := by
  have hcl' : IsClosed (Prod.snd ⁻¹'
      {W : V →L[ℝ] ℂ | IsPositiveSemidefinite R.B (W : V →ₗ[ℝ] ℂ)} : Set (P × (V →L[ℝ] ℂ))) :=
    (isClosed_setOf_isPositiveSemidefinite F.nondeg).preimage continuous_snd
  refine closure_minimal ?_ hcl' hγ
  rintro _ ⟨x, rfl⟩
  obtain ⟨σ, rfl⟩ := SG.quot_surjective x
  simp only [mem_preimage, mem_ofPred_eq, hN.2 σ, ContinuousLinearMap.toLinearMap_smul,
    LinearMap.coe_toContinuousLinearMap]
  exact (R.isPositivePlane σ).isPositiveSemidefinite.smul _

/-- **Forgetting the norm**: the projection `(p, W, ν) ↦ (p, W)` is a homeomorphism of `Γ^ν`, the
closure of the image of `Ψ`, onto the period graph `Γ`, the closure of the image of `(p, W)`. Its
inverse is `(p, W) ↦ (p, W, N_W)`. -/
def forgetNorm : closure (range SG.Ψ) ≃ₜ closure (range fun x => (SG.Ψ x).1) :=
  F.graphHomeomorph (Ψ := fun x => (SG.Ψ x).1) (ν := fun x => (SG.Ψ x).2)
    (snd_Ψ_eq_gaugeFun F hcl hμ hN) fun _ hγ =>
      isPositiveSemidefinite_of_mem_closure F hN hγ

@[simp]
theorem forgetNorm_apply (y : closure (range SG.Ψ)) :
    (forgetNorm F hcl hμ hN y : P × (V →L[ℝ] ℂ)) = y.1.1 :=
  rfl

/-- **The boundary is where the charge leaves the period domain.** Under the hypotheses of the
compactification theorem, and with `HasKernel` the existence of a nonzero vector on which the
seminorm co-ordinate vanishes, a point of `Γ^ν` lies outside the image of `M` exactly when its
charge `W` is outside the period domain: the real and imaginary parts of `W` do not span a
positive definite plane, or `W` vanishes on a root. -/
theorem not_mem_range_iff (hq : K.IsComplexQuotient SG)
    (hFib : StableNormGraphHypotheses.FibreCriterion ℂ q K.toStabilitySpaceHypotheses K.G)
    (hSup : SG.SuperlevelCriterion) (hRig : K.FiniteRigidUpToShift ℂ) (τ : Stab)
    (hker : ∀ y, SG.HasKernel y ↔ ∃ x : V, x ≠ 0 ∧ UniformOnFun.toFun _ y.2 x = 0)
    {y : (P × (V →L[ℝ] ℂ)) × (V →ᵤ[{S : Set V | IsCompact S}] ℝ)}
    (hy : y ∈ closure (range SG.Ψ)) :
    y ∉ range SG.Ψ ↔ ¬(IsPositivePlane R.B (y.1.2 : V →ₗ[ℝ] ℂ) ∧
      ∀ δ ∈ R.classData.ι '' roots R.classData R.B, y.1.2 δ ≠ 0) := by
  obtain ⟨-, -, -, hbdry, -⟩ := K.compactification SG hq hFib hSup hRig τ
  have hiff := F.isNorm_iff_of_mem_closure (Ψ := fun x => (SG.Ψ x).1)
    (ν := fun x => (SG.Ψ x).2) (snd_Ψ_eq_gaugeFun F hcl hμ hN)
    (fun _ hγ => isPositiveSemidefinite_of_mem_closure F hN hγ) hy
  rw [← hiff]
  have h : y ∉ range SG.Ψ ↔ SG.HasKernel y := by
    constructor
    · intro hn
      have : y ∈ closure (range SG.Ψ) \ range SG.Ψ := ⟨hy, hn⟩
      rw [hbdry] at this
      exact this.2
    · intro hk hr
      have : y ∈ closure (range SG.Ψ) ∩ {y | SG.HasKernel y} := ⟨hy, hk⟩
      rw [← hbdry] at this
      exact this.2 hr
  rw [h, hker]
  push Not
  exact ⟨fun ⟨x, h₁, h₂⟩ => ⟨x, h₂, h₁⟩, fun ⟨x, h₁, h₂⟩ => ⟨x, h₂, h₁⟩⟩

end AlgebraicGeometry.K3.ProjectiveK3Hypotheses.RealForm
