/-
Copyright (c) 2026 Chris Dare. All rights reserved.
Released under the MIT license.
-/
import K3Twists.AlgebraicGeometry.Surface.K3.Projective

/-!
# The compactification of the distinguished component of a projective K3 surface

Let `X` be a complex projective K3 surface (`ProjectiveK3Hypotheses`), `M = Stab†(X)/ℂ`,
`G = 𝒪_X ⊕ L⁻¹ ⊕ L⁻²` for a very ample `L`, and mark the spherical objects up to shift. Let
`Ψ = (p, W, ν)` be the normalized masses of the spherical objects, the central charge up to
rotation and the stable norm, all divided by the mass of `G` (`StableNormGraphHypotheses`). This
file proves:

* `ProjectiveK3Hypotheses.injective_Ψ`: `Ψ` is injective, by the theorem of Kikuta, Koseki and
  Ouchi that the masses of the spherical objects determine the point of `M`;
* `ProjectiveK3Hypotheses.fibreFinite`: **finitely many sheets**: in each fibre of the central
  charge map only finitely many points, up to even shifts, have bounded mass of `G`. The three
  conditions (T), (R), (F) hold with the powers `L^j`, `0 ≤ j ≤ n`;
* `ProjectiveK3Hypotheses.finite_marked_mass_le`, `countable_mark`: finitely many spherical
  objects of bounded mass up to shift, so countably many;
* `ProjectiveK3Hypotheses.isCompact_superlevel`: the superlevel sets `{x | c(Ψ x) ≥ ε}` are
  compact;
* `ProjectiveK3Hypotheses.compactification`: **the compactification theorem for a projective K3
  surface**: `Ψ` is a homeomorphism of `M` onto the open dense locus of the closure `Γ^ν` of its
  image where `ν` is a norm; `Γ^ν` is compact and metrizable; its boundary is the locus where `ν`
  has a nonzero kernel; and `Ψ` is equivariant for the autoequivalences preserving `Stab†(X)`.

The three statements of the general theory which the proofs use and which this library does not
prove yet are hypotheses, each a named `Prop`: finiteness in a fibre from (T), (R), (F)
(`StableNormGraphHypotheses.FibreCriterion`), compactness of the superlevel sets from it
(`StableNormGraphHypotheses.SuperlevelCriterion`), and finiteness of rigid objects of bounded
mass up to shift (`StabilitySpaceHypotheses.FiniteRigidUpToShift`). The quotient `M` is related
to `Stab†(X)` by `IsComplexQuotient`: the action of `ℂ` is trivial on `M`.

## Tags

K3 surface, compactification, stable norm, spherical object, mass
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated Set Topology

universe u v u'

namespace CategoryTheory.Triangulated.StabilitySpaceHypotheses

variable {C : Type u} [Category.{v} C] [HasZeroObject C] [HasShift C ℤ]
  [Preadditive C] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]
  {Λ : Type u'} [AddCommGroup Λ] {v : K₀ C →+ Λ}
  {Stab : Type*} [PseudoMetricSpace Stab] {Γ : Type*} [Group Γ] [MulAction Γ Stab]

/-- **Finitely many rigid objects of bounded mass, up to shift**: for every `τ` and `B` there
are finitely many objects `A_1, …, A_N` such that every rigid object with one-dimensional
endomorphisms and `τ`-mass at most `B` is a shift of one of them. A consequence of the count of
indecomposable rigid objects of bounded mass on a `2`-Calabi–Yau category, which this library
does not prove yet; taken as a hypothesis. -/
def FiniteRigidUpToShift (k : Type*) [Field k] [Linear k C]
    (I : StabilitySpaceHypotheses C v Stab Γ) : Prop :=
  ∀ (τ : Stab) (B : ℝ), ∃ (N : ℕ) (A : Fin N → C), ∀ E : C,
    Module.finrank k (E ⟶ E) = 1 → selfExtDim k E = 0 → (I.cond τ).mass E ≤ B →
      ∃ (j : Fin N) (m : ℤ), Nonempty (E ≅ (A j)⟦m⟧)

end CategoryTheory.Triangulated.StabilitySpaceHypotheses

namespace AlgebraicGeometry.K3.ProjectiveK3Hypotheses

open CategoryTheory.Triangulated CategoryTheory.SerreFunctor

variable {C : Type u} [Category.{v} C] [HasZeroObject C] [HasShift C ℤ]
  [Preadditive C] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] [Linear ℂ C]
  {Λ : Type u'} [AddCommGroup Λ] {q : LinearMap.BilinForm ℤ Λ} {v : K₀ C →+ Λ}
  {Stab : Type*} [PseudoMetricSpace Stab] {Γ : Type*} [Group Γ] [MulAction Γ Stab]
  {Mark : Type*} (K : ProjectiveK3Hypotheses C q v Stab Γ Mark)

/-- The generator `G = 𝒪_X ⊕ L⁻¹ ⊕ L⁻²` is nonzero. -/
theorem G_not_isZero : ¬IsZero K.G := by
  intro hG
  obtain ⟨e⟩ := K.generator_iso
  have hB := hG.of_iso e.symm
  apply (K.lineBundle_spherical 0).not_isZero
  rw [IsZero.iff_id_eq_zero, ← biprod.inl_fst, hB.eq_of_tgt biprod.inl 0, zero_comp]

/-- The generator has positive mass. -/
theorem mass_G_pos (σ : Stab) : 0 < (K.cond σ).mass K.G :=
  (K.cond σ).mass_pos K.G_not_isZero

variable {M Y : Type*} [TopologicalSpace M] [MulAction Γ M] [TopologicalSpace Y] [T2Space Y]
  (F : StableNormGraphHypotheses K.toStabilitySpaceHypotheses K.G K.marked M Y)

/-- `M` is the quotient of `Stab†(X)` by `ℂ`: the action of `ℂ` is trivial on `M`. -/
def IsComplexQuotient : Prop := ∀ (t : ℂ) (σ : Stab), F.quot (K.cAct t σ) = F.quot σ

/-- **Injectivity**: the normalized masses of the spherical objects determine the point of `M`
(Kikuta–Koseki–Ouchi). -/
theorem injective_Ψ (hq : K.IsComplexQuotient F) : Function.Injective F.Ψ := by
  refine F.injective_Ψ_of_masses fun σ τ h => ?_
  have hσ := K.mass_G_pos σ
  have hτ := K.mass_G_pos τ
  obtain ⟨t, rfl⟩ := K.masses_determine σ τ ⟨(K.cond τ).mass K.G / (K.cond σ).mass K.G,
    div_pos hτ hσ, fun i => by
      have := h i
      field_simp
      linarith⟩
  exact (hq t σ).symm

/-- **Finitely many sheets** (second half): in a fibre of the central charge map only finitely
many points have mass of `G` at most `B`, up to even shifts. -/
theorem fibreFinite (hFib : StableNormGraphHypotheses.FibreCriterion ℂ q
    K.toStabilitySpaceHypotheses K.G) : K.FibreFiniteUpToEvenShift K.G :=
  hFib K.twoCY K.eulerDescends K.isSplitGenerator K.deck K.deck_isDeckLike (Fin (K.n + 1)) _
    K.conditionT K.conditionR K.conditionF

/-- A spherical object has one-dimensional endomorphisms. -/
theorem finrank_end_marked (i : Mark) : Module.finrank ℂ (K.marked i ⟶ K.marked i) = 1 := by
  obtain ⟨e⟩ := (K.marked_spherical i).end_one
  rw [e.finrank_eq, Module.finrank_self]

/-- **Finitely many sheets** (first half): finitely many spherical objects up to shift have
`τ`-mass at most `B`. -/
theorem finite_marked_mass_le (hRig : K.FiniteRigidUpToShift ℂ) (τ : Stab) (B : ℝ) :
    {i : Mark | (K.cond τ).mass (K.marked i) ≤ B}.Finite := by
  obtain ⟨N, A, hA⟩ := hRig τ B
  have hex : ∀ i : {i : Mark | (K.cond τ).mass (K.marked i) ≤ B},
      ∃ (j : Fin N) (m : ℤ), Nonempty (K.marked i ≅ (A j)⟦m⟧) := fun i =>
    hA _ (K.finrank_end_marked i)
      (selfExtDim_eq_zero_of_isSphericalObject (K.marked_spherical i)) i.2
  choose f m hf using hex
  refine Set.finite_coe_iff.mp (Finite.of_injective f fun i i' hii' => Subtype.ext ?_)
  obtain ⟨e⟩ := hf i
  obtain ⟨e'⟩ := hf i'
  rw [hii'] at e
  exact K.marked_unique i i' (m i - m i') ⟨e ≪≫
    (shiftFunctorAdd' C (m i') (m i - m i') (m i) (by omega)).app (A (f i')) ≪≫
    (shiftFunctor C (m i - m i')).mapIso e'.symm⟩

/-- The spherical objects are countably many up to shift. -/
theorem countable_mark (hRig : K.FiniteRigidUpToShift ℂ) (τ : Stab) : Countable Mark := by
  have h : (univ : Set Mark) = ⋃ N : ℕ, {i : Mark | (K.cond τ).mass (K.marked i) ≤ N} := by
    ext i
    simp only [mem_univ, mem_iUnion, mem_ofPred_eq, true_iff]
    obtain ⟨N, hN⟩ := exists_nat_ge ((K.cond τ).mass (K.marked i))
    exact ⟨N, hN⟩
  have hc : (univ : Set Mark).Countable := by
    rw [h]
    exact countable_iUnion fun N => (K.finite_marked_mass_le hRig τ N).countable
  exact countable_univ_iff.mp hc

/-- **Compactness of the superlevel sets**: `{x ∈ M | c(Ψ x) ≥ ε}` is compact for `ε > 0`. -/
theorem isCompact_superlevel
    (hFib : StableNormGraphHypotheses.FibreCriterion ℂ q K.toStabilitySpaceHypotheses K.G)
    (hSup : F.SuperlevelCriterion) : ∀ ε > 0, IsCompact (F.superlevel ε) :=
  hSup (K.fibreFinite hFib)

/-- **The compactification theorem for a projective K3 surface.** With the spherical objects
marked up to shift and `G = 𝒪_X ⊕ L⁻¹ ⊕ L⁻²`:

1. `Ψ = (p, W, ν)` is a homeomorphism of `M = Stab†(X)/ℂ` onto its image;
2. the image is the locus of the closure `Γ^ν` where `ν` is a norm (has no kernel);
3. `Ψ` is an open embedding of `M` into `Γ^ν` with dense image;
4. the boundary `Γ^ν \ Ψ(M)` is the locus where `ν` has a nonzero kernel;
5. `Γ^ν` is compact and metrizable;
6. `Ψ` is equivariant for the autoequivalences preserving `Stab†(X)`, whose action preserves
   `Γ^ν`.

The hypotheses besides `K` and `F` are the three finiteness statements of the general theory
named in the module docstring, and that `M` is the quotient by `ℂ`. -/
theorem compactification (hq : K.IsComplexQuotient F)
    (hFib : StableNormGraphHypotheses.FibreCriterion ℂ q K.toStabilitySpaceHypotheses K.G)
    (hSup : F.SuperlevelCriterion) (hRig : K.FiniteRigidUpToShift ℂ) (τ : Stab) :
    IsEmbedding F.Ψ ∧
      range F.Ψ = closure (range F.Ψ) ∩ {y | ¬F.HasKernel y} ∧
      (IsOpenEmbedding (closureCorestrict F.Ψ) ∧ DenseRange (closureCorestrict F.Ψ)) ∧
      closure (range F.Ψ) \ range F.Ψ = closure (range F.Ψ) ∩ {y | F.HasKernel y} ∧
      (IsCompact (closure (range F.Ψ)) ∧
        TopologicalSpace.MetrizableSpace (closure (range F.Ψ))) ∧
      ∀ g : Γ, (∀ x, F.Ψ (g • x) = F.act g (F.Ψ x)) ∧
        MapsTo (F.act g) (closure (range F.Ψ)) (closure (range F.Ψ)) := by
  have hinj := K.injective_Ψ F hq
  have hK := K.isCompact_superlevel F hFib hSup
  obtain ⟨h₁, h₂, -⟩ := F.isOpenEmbedding_closureCorestrict hinj hK
  exact ⟨F.isEmbedding_Ψ hinj hK, F.range_Ψ_eq hinj hK, ⟨h₁, h₂⟩, F.boundary_eq hinj hK,
    ⟨F.isCompact_graph, F.metrizableSpace_closure (K.countable_mark hRig τ)⟩,
    fun g => ⟨F.Ψ_smul g, F.mapsTo_act_closure g⟩⟩

end AlgebraicGeometry.K3.ProjectiveK3Hypotheses
