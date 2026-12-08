/-
Copyright (c) 2026 Chris Dare. All rights reserved.
Released under the MIT license.
-/
import K3Twists.AlgebraicGeometry.Surface.K3.Projective
import K3Twists.CategoryTheory.Triangulated.StabilityCondition.K3Type.Examples
import K3Twists.CategoryTheory.Triangulated.StabilityCondition.K3Type.Graph
import K3Twists.CategoryTheory.Triangulated.StabilityCondition.Weak.Foundation.Slicing.Schur
import K3Twists.CategoryTheory.Triangulated.StabilityCondition.WallEuler
import K3Twists.CategoryTheory.Triangulated.StabilityCondition.Weak.Foundation.Slicing.ExtensionClosure
import Mathlib.CategoryTheory.Preadditive.Schur
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# The stable norm of a projective K3 surface is a function of the central charge

Let `X` be a complex projective K3 surface (`ProjectiveK3Hypotheses`). This file proves that the
distinguished component `Stab†(X)` is **of K3 type** (`K3Type.IsOfK3Type`) and deduces that its
stable norm is the gauge `N_{Z_σ}` of the central charge: a continuous function of the central
charge alone, equal to `|Z_σ(v)|` on every class `v` with `v² ≥ -2`.

The real vector space `N(X) ⊗ ℝ` enters through `ProjectiveK3Hypotheses.RealForm`: a
finite-dimensional real normed space `V` with an injective map `ι` from the Mukai lattice whose
rational multiples are dense, the Mukai pairing extended to `B`, and the central charges extended to
`V`. Its only field which is not a construction from the lattice is `isPositivePlane`: the real and
imaginary parts of a central charge span a positive definite plane, which is the definition of the
period domain `P⁺(X)` containing the charges (Bridgeland, arXiv:math/0307164, Theorem 1.1). The
continuity statement also uses the hypothesis `K3Type.IsK3Form`: the form has signature `(2, ρ)`
(the Hodge index theorem on `NS(X)`) and the roots form a discrete set.

The three conditions of K3 type are proved, not assumed:

* (a) is `RealForm.isPositivePlane`;
* (b): a stable object `E` has `Hom(E, E) = ℂ` (`finrank_end_eq_one_of_isStable`, Schur's lemma
  over an algebraically closed field) and no negative self-extensions, so Riemann–Roch gives
  `v(E)² = e(E) - 2 ≥ -2`, and the lattice is even;
* (c): non-empty moduli at every stability condition for primitive classes of square at least
  `-2` (the generic statement of Bayer–Macrì with the closedness of semistable classes), and a
  direct sum of copies of a semistable object is semistable.

## Main statements

* `CategoryTheory.Triangulated.PreStabilityCondition.WithClassMap.finrank_end_eq_one_of_isStable`:
  a stable object of a Hom-finite `k`-linear category over an algebraically closed field has
  one-dimensional endomorphisms.
* `ProjectiveK3Hypotheses.RealForm.inputs`, `ProjectiveK3Hypotheses.RealForm.isOfK3Type`:
  `Stab†(X)` is of K3 type, with `Δ` the classes of square `-2`.
* `ProjectiveK3Hypotheses.RealForm.stableNorm_eq_gauge`: the stable norm is `N_{Z_σ}`.
* `ProjectiveK3Hypotheses.RealForm.stableNorm_apply_eq_norm`: `μ̄_σ(v) = |Z_σ(v)|` for every
  class `v` with `v² ≥ -2`; primitivity is not needed.
* `ProjectiveK3Hypotheses.RealForm.continuousAt_gaugeFun`,
  `ProjectiveK3Hypotheses.RealForm.stableNorm_eq_gaugeFun`: the stable norm is the value at the
  central charge of the map `W ↦ N_W`, which is continuous for uniform convergence on compact
  sets at every charge of `Stab†(X)`.

## Tags

K3 surface, stable norm, central charge, component of K3 type
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated Set PositiveConeGauge

universe u v u'

namespace CategoryTheory.Triangulated.PreStabilityCondition.WithClassMap

variable {C : Type u} [Category.{v} C] [HasZeroObject C] [HasShift C ℤ]
  [Preadditive C] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] [IsTriangulated C]
  {Λ : Type*} [AddCommGroup Λ] {v : K₀ C →+ Λ}

/-- **Stable objects are simple**: over an algebraically closed field, a stable object of a
Hom-finite linear category has one-dimensional endomorphisms. -/
theorem finrank_end_eq_one_of_isStable (k : Type*) [Field k] [IsAlgClosed k] [Linear k C]
    [SerreFunctor.HomFinite k C] (σ : WithClassMap C v) {φ : ℝ} {X : C}
    (hX : σ.slicing.IsStable φ X) : Module.finrank k (X ⟶ X) = 1 :=
  finrank_endomorphism_eq_one k fun f =>
    ⟨fun hf h0 => hX.2.1 <| by
      subst h0
      exact IsZero.of_mono_zero X X,
    fun hf => σ.isIso_of_isStable_of_ne_zero hX hX hf⟩

end CategoryTheory.Triangulated.PreStabilityCondition.WithClassMap

namespace K3Type

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The rows of a map whose rows span a positive definite plane span a positive semidefinite
one. -/
theorem IsPositivePlane.isPositiveSemidefinite {B : LinearMap.BilinForm ℝ V} {W : V →ₗ[ℝ] ℂ}
    (h : IsPositivePlane B W) : IsPositiveSemidefinite B W := by
  obtain ⟨a, b, hW, hpos⟩ := h
  refine ⟨a, b, hW, fun s t => ?_⟩
  by_cases hst : (s, t) = (0, 0)
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hst
    simp
  · exact (hpos s t hst).le

end K3Type

namespace AlgebraicGeometry.K3.ProjectiveK3Hypotheses

open CategoryTheory.Triangulated CategoryTheory.SerreFunctor K3Type

variable {C : Type u} [Category.{v} C] [HasZeroObject C] [HasShift C ℤ]
  [Preadditive C] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] [Linear ℂ C]
  {Λ : Type u'} [AddCommGroup Λ] {q : LinearMap.BilinForm ℤ Λ} {v : K₀ C →+ Λ}
  {Stab : Type*} [PseudoMetricSpace Stab] {Γ : Type*} [Group Γ] [MulAction Γ Stab]
  {Mark : Type*}

/-- **A real form of the Mukai lattice**: a finite-dimensional real normed space `V`, standing
for `N(X) ⊗ ℝ`, with an injective map `ι` from `N(X)` whose rational multiples are dense, the
Mukai pairing extended to a real form `B`, and the central charges extended real-linearly. The
real and imaginary parts of a central charge span a positive definite plane: the charges lie in
the period domain `P⁺(X)` (Bridgeland, arXiv:math/0307164, Theorem 1.1). -/
structure RealForm (K : ProjectiveK3Hypotheses C q v Stab Γ Mark) (V : Type*)
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] where
  /-- The map `N(X) → N(X) ⊗ ℝ`. -/
  ι : Λ →+ V
  injective_ι : Function.Injective ι
  /-- The rational points of the lattice are dense. -/
  dense_ι : Dense {x : V | ∃ n : ℕ, 0 < n ∧ (n : ℝ) • x ∈ range ι}
  /-- The Mukai pairing, extended to `V`. -/
  B : LinearMap.BilinForm ℝ V
  B_ι : ∀ x y, B (ι x) (ι y) = q x y
  /-- The central charges, extended to `V`. -/
  Z : Stab → V →ₗ[ℝ] ℂ
  Z_ι : ∀ σ x, Z σ (ι x) = (K.cond σ).Z x
  /-- The real and imaginary parts of every central charge span a positive definite plane. -/
  isPositivePlane : ∀ σ, IsPositivePlane B (Z σ)

omit [HasZeroObject C] [Pretriangulated C] [Linear ℂ C] [∀ n : ℤ, (shiftFunctor C n).Additive] in
/-- A primitive class in the sense of `K3Type.IsPrimitive` is not an integer multiple `n u` with
`|n| ≥ 2`. -/
theorem isPrimitiveClass_of_isPrimitive {w : Λ} (hw : K3Type.IsPrimitive w) :
    IsPrimitiveClass w := by
  refine ⟨hw.1, fun n u h => ?_⟩
  rcases Int.natAbs_eq n with hn | hn
  · rw [hn, natCast_zsmul] at h
    have := hw.2 _ _ h
    omega
  · rw [hn, neg_smul, ← smul_neg, natCast_zsmul] at h
    have := hw.2 _ _ h
    omega

/-- **Condition (b) of K3 type**: the class of a stable object has square at least `-2`. -/
theorem neg_two_le_of_isStable [IsTriangulated C] (K : ProjectiveK3Hypotheses C q v Stab Γ Mark)
    {σ : Stab} {φ : ℝ} {E : C}
    (hE : (K.cond σ).slicing.IsStable φ E) : -2 ≤ q (classOf C v E) (classOf C v E) := by
  haveI := K.twoCY.homFinite
  have hend := (K.cond σ).finrank_end_eq_one_of_isStable ℂ hE
  have hrr := K.twoCY.riemannRoch E hend fun n hn f =>
    Slicing.hom_shift_eq_zero_of_neg (K.cond σ).slicing hE.1 hE.1 hn f
  have : (0 : ℤ) ≤ selfExtDim ℂ E := Int.natCast_nonneg _
  linarith

/-- A direct sum of `n ≥ 1` copies of a semistable object is semistable. -/
theorem isSemistableClass_nsmul [IsTriangulated C] (K : ProjectiveK3Hypotheses C q v Stab Γ Mark)
    {σ : Stab} {w : Λ} (hw : K.IsSemistableClass σ w) {n : ℕ}
    (hn : 0 < n) : K.IsSemistableClass σ (n • w) := by
  obtain ⟨φ, E, hE, hE0, rfl⟩ := hw
  induction n with
  | zero => exact absurd hn (lt_irrefl 0)
  | succ n ih =>
    rcases Nat.eq_zero_or_pos n with rfl | hn'
    · exact ⟨φ, E, hE, hE0, by simp⟩
    obtain ⟨ψ, F, hF, hF0, hcl⟩ := ih hn'
    obtain ⟨m, hm, hZ⟩ := (K.cond σ).compatible φ E hE hE0
    obtain ⟨m', hm', hZ'⟩ := (K.cond σ).compatible ψ F hF hF0
    -- `F` has the phase of `E` up to an even integer; shift it onto the phase of `E`.
    have hZF : (K.cond σ).Z (classOf C v F) = (n : ℂ) * (K.cond σ).Z (classOf C v E) := by
      rw [hcl, map_nsmul, nsmul_eq_mul]
    have hZE : (K.cond σ).Z (classOf C v E) =
        (m : ℂ) * Complex.exp ((Real.pi * φ : ℝ) * Complex.I) := hZ
    have hZF' : (K.cond σ).Z (classOf C v F) =
        (m' : ℂ) * Complex.exp ((Real.pi * ψ : ℝ) * Complex.I) := hZ'
    rw [hZF', hZE, ← mul_assoc] at hZF
    have hnm : (0 : ℝ) < n * m := mul_pos (Nat.cast_pos.mpr hn') hm
    have hZF'' : (m' : ℂ) * Complex.exp ((Real.pi * ψ : ℝ) * Complex.I) =
        ((n * m : ℝ) : ℂ) * Complex.exp ((Real.pi * φ : ℝ) * Complex.I) := by
      rw [hZF]; push_cast; ring
    obtain ⟨k, hk⟩ := exists_int_of_exp_eq (φ := ψ) (ψ := φ) hm' hnm hZF''
    have hF' : (K.cond σ).slicing.P φ (F⟦2 * k⟧) := by
      have := ((K.cond σ).slicing.shift_int C ψ F (2 * k)).mp hF
      rwa [show ψ + ((2 * k : ℤ) : ℝ) = φ by push_cast; linarith] at this
    have hclF : classOf C v (F⟦2 * k⟧) = classOf C v F := by
      simp only [classOf, K₀.of_shift_int]
      rw [show Int.natAbs (2 * k) = 2 * Int.natAbs k by omega, pow_mul]
      simp
    have hT := binaryBiproductTriangle_distinguished E (F⟦2 * k⟧)
    refine ⟨φ, E ⊞ F⟦2 * k⟧, ?_, fun hz => hE0 (IsZero.of_mono biprod.inl hz), ?_⟩
    · exact (K.cond σ).slicing.semistable_of_geProp_of_leProp
        ((K.cond σ).slicing.geProp_ext₂ hT ((K.cond σ).slicing.geProp_of_semistable C hE)
          ((K.cond σ).slicing.geProp_of_semistable C hF'))
        ((K.cond σ).slicing.leProp_ext₂ hT ((K.cond σ).slicing.leProp_of_semistable C hE le_rfl)
          ((K.cond σ).slicing.leProp_of_semistable C hF' le_rfl))
    · have h : classOf C v (E ⊞ F⟦2 * k⟧) = classOf C v E + classOf C v (F⟦2 * k⟧) :=
        classOf_triangle C v _ hT
      rw [h, hclF, hcl, succ_nsmul']

namespace RealForm

variable {K : ProjectiveK3Hypotheses C q v Stab Γ Mark}
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  (R : K.RealForm V)

/-- The central charges of `Stab†(X)` on `V` and the classes of its stable and semistable
objects. -/
def classData : ClassData Stab Λ V where
  ι := R.ι
  Z := R.Z
  IsStableClass σ w := ∃ (φ : ℝ) (E : C), (K.cond σ).slicing.IsStable φ E ∧ classOf C v E = w
  IsSemistableClass σ w := K.IsSemistableClass σ w
  Z_ne_zero σ w := by
    rintro ⟨φ, E, hE, rfl⟩
    obtain ⟨m, hm, hZ⟩ := (K.cond σ).compatible φ E hE.1 hE.2.1
    rw [R.Z_ι]
    change (K.cond σ).Z (v (K₀.of C E)) ≠ 0
    rw [hZ]
    exact mul_ne_zero (by exact_mod_cast hm.ne') (Complex.exp_ne_zero _)

/-- The classes of square `-2`, as classes of the lattice. -/
theorem mem_roots_iff {w : Λ} : w ∈ roots R.classData R.B ↔ q w w = -2 := by
  change R.B (R.ι w) (R.ι w) = -2 ↔ _
  rw [R.B_ι]
  exact_mod_cast Iff.rfl

variable [IsTriangulated C]

/-- **`Stab†(X)` satisfies the inputs of a family of K3 type**, given that semistability of a
class is a closed condition on the component (`StabilitySpaceHypotheses.SemistableClassClosed`,
which `StabilitySpaceHypotheses.semistableClassClosed` proves when the norm on classes has finite
balls). -/
theorem inputs (hcl : K.SemistableClassClosed) : Inputs R.classData R.B where
  even w := by
    obtain ⟨r, hr⟩ := K.even w
    refine ⟨r, ?_⟩
    change R.B (R.ι w) (R.ι w) = _
    rw [R.B_ι, hr]
    push_cast
    ring
  isPositivePlane := R.isPositivePlane
  neg_two_le σ w := by
    rintro ⟨φ, E, hE, rfl⟩
    change -2 ≤ R.B (R.ι _) (R.ι _)
    rw [R.B_ι]
    exact_mod_cast K.neg_two_le_of_isStable hE
  nsmul _ _ _ hn hw := K.isSemistableClass_nsmul hw hn
  exists_primitive w hw := by
    haveI := K.free
    haveI := K.finite
    exact exists_eq_nsmul_isPrimitive hw
  dense_semistable w hw h2 := (K.dense_isGeneric (1 • w)).mono fun σ hσ => by
    have h2' : -2 ≤ q w w := by
      change -2 ≤ R.B (R.ι w) (R.ι w) at h2
      rw [R.B_ι] at h2
      exact_mod_cast h2
    show K.IsSemistableClass σ w
    simpa using K.exists_semistable_of_generic σ 1 w one_pos (isPrimitiveClass_of_isPrimitive hw)
      h2' hσ
  semistable_of_dense := hcl

/-- **`Stab†(X)` is of K3 type**, with `Δ` the classes of square `-2`. -/
theorem isOfK3Type (hcl : K.SemistableClassClosed) :
    IsOfK3Type R.classData R.B (roots R.classData R.B) :=
  (R.inputs hcl).isOfK3Type

/-- **The stable norm of `Stab†(X)` is the gauge of the central charge**: `μ̄_σ = N_{Z_σ}`, the
largest seminorm bounded by `|Z_σ|` on the positive cone and on the roots. Here `μ` is recognized
as the stable norm by its characterization through stable classes (`StableNormHypothesis`). -/
theorem stableNorm_eq_gauge (hcl : K.SemistableClassClosed) (μ : Stab → Seminorm ℝ V)
    (hμ : StableNormHypothesis R.classData μ) (σ : Stab) :
    μ σ = gauge R.B (R.classData.ι '' roots R.classData R.B)
      (image_neg_mem (R.isOfK3Type hcl).neg_mem)
      (R.isPositivePlane σ).exists_pos (R.Z σ) :=
  K3Type.stableNorm_eq_gauge (R.isOfK3Type hcl) R.injective_ι R.dense_ι μ hμ σ

/-- **The stable norm of a class of square at least `-2` is the modulus of its charge**:
`μ̄_σ(v) = |Z_σ(v)|`. -/
theorem stableNorm_apply_eq_norm (hcl : K.SemistableClassClosed) (μ : Stab → Seminorm ℝ V)
    (hμ : StableNormHypothesis R.classData μ) (σ : Stab) {w : Λ} (hw : -2 ≤ q w w) :
    μ σ (R.ι w) = ‖(K.cond σ).Z w‖ := by
  rw [R.stableNorm_eq_gauge hcl μ hμ σ, gauge_eq_norm, R.Z_ι]
  have hw' : -2 ≤ R.B (R.classData.ι w) (R.classData.ι w) := by
    change -2 ≤ R.B (R.ι w) (R.ι w)
    rw [R.B_ι]
    exact_mod_cast hw
  rcases (R.inputs hcl).mem_posCone_or_roots hw' with h | h
  · exact Or.inl h
  · exact Or.inr ⟨w, h, rfl⟩

variable {R} in
/-- **The stable norm is a continuous function of the central charge**: for a form of signature
`(2, ρ)` with discrete roots (`IsK3Form`), `μ̄_σ` is the value at `Z_σ` of the map `W ↦ N_W` with
values in functions on `V`, which is continuous for uniform convergence on compact sets at the
central charge of every point of `Stab†(X)` (`continuousAt_gaugeFun`). -/
theorem stableNorm_eq_gaugeFun (hcl : K.SemistableClassClosed) (μ : Stab → Seminorm ℝ V)
    (hμ : StableNormHypothesis R.classData μ)
    (F : IsK3Form R.B (R.classData.ι '' roots R.classData R.B))
    (σ : Stab) :
    UniformOnFun.ofFun {S : Set V | IsCompact S} (μ σ) =
      F.gaugeFun (LinearMap.toContinuousLinearMap (R.Z σ)) := by
  rw [IsK3Form.gaugeFun, R.stableNorm_eq_gauge hcl μ hμ σ]
  rfl

omit [IsTriangulated C] in
variable {R} in
/-- `W ↦ N_W` is continuous at the central charge of every point of `Stab†(X)`. -/
theorem continuousAt_gaugeFun (F : IsK3Form R.B (R.classData.ι '' roots R.classData R.B))
    (σ : Stab) :
    ContinuousAt F.gaugeFun (LinearMap.toContinuousLinearMap (R.Z σ)) :=
  F.continuousAt_gaugeFun (by
    simpa using (R.isPositivePlane σ).isPositiveSemidefinite)

end RealForm

end AlgebraicGeometry.K3.ProjectiveK3Hypotheses
