/-
Copyright (c) 2026 Chris Dare. All rights reserved.
Released under the MIT license.
-/
import K3Twists.LinearAlgebra.Lattice.Arrangement.AbelianChart
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# The closure of the projected period domain

Let `V = N ⊕ K` be an orthogonal splitting with `K` negative definite (`Mukai.NegSplitting`).
For the mirror of a K3 surface, `V = κ^⊥`, the period domain is the set of lines `[Ω]` of
conformal positive pairs `Ω = Ω₁ + iΩ₂` (`(Ω, Ω) = 0 < (Ω, Ω̄)`), and its image in the charges of
`N` is `[Ω] ↦ [Ω_N]`. This file is the topology of that projection on the closure of the domain.

Mathlib has no topology on projective space, so everything is stated for cones of pairs
`(Ω₁, Ω₂) ∈ V × V`, which is the same thing: a cone `C` whose closure avoids `0` after
projection has a well defined, continuous projectivized projection, and a closed cone has a
compact projectivization. The cones are

* `periodCone B`, the conformal positive pairs (the cone over the period domain);
* `closedPeriodCone B`, the pairs with `(Ω, Ω) = 0 ≤ (Ω, Ω̄)`, a closed cone containing it;
* `posCone B`, the pairs spanning a positive plane, and `posCone B ∩ N ×ˢ N` the cone over the
  projected domain `U⁺(N)` of charges of `N`;
* `nonnegCone B`, the pairs spanning a positive semidefinite space, a closed cone containing
  all of the above.

The orientation of the planes is not tracked: both components of the period domain are treated
at once, and the projection respects the orientation.

## Main results

* `NegSplitting.pairProj`: the projection `(Ω₁, Ω₂) ↦ ((Ω₁)_N, (Ω₂)_N)`, continuous, mapping
  `nonnegCone B` into itself and vanishing on it only at `0` (`pairProj_eq_zero_iff`).
* `NegSplitting.exists_mul_norm_le_norm_pairProj`: on `nonnegCone B` the projection is bounded
  below, `c ‖Ω‖ ≤ ‖Ω_N‖`. So **the projectivized projection is continuous on the closure, with
  compact source**, and the image of a closed subcone is closed (`isClosed_image_pairProj`).
* `NegSplitting.image_closure_eq_closure_image`: for any subset `C` of `nonnegCone B`, the image
  of the closure of `C` is the closure of the image of `C`.
* `NegSplitting.image_periodCone`: for `K ≠ 0` the image of the period domain is the whole
  projected domain `U⁺(N)`.
* `NegSplitting.image_closure_periodCone_eq_iff`: **the projection maps the closure of the period
  domain onto the closure of the projected domain iff `K ≠ 0`**, as soon as `N` contains a
  positive plane. For `K = 0` the projection is the identity and misses every positive pair with
  `(Ω, Ω) ≠ 0`.
* `NegSplitting.image_closedPeriodCone` and `image_closedPeriodCone_eq_iff`: the same for the
  algebraic closed cone, whose image for `K ≠ 0` is exactly the set of pairs of `N` with
  `‖(Ω, Ω)‖ ≤ (Ω, Ω̄)`, the positive semidefinite pairs of `N`.

## The boundary types of the image

In the abelian model of signature `(2, ρ)` the boundary of the closure of `U⁺(N)` has four types:
I, a positive real vector `w`; II, a real null vector `n`; III, a degenerate plane `⟨n, w⟩` with
`n` null, `n ⊥ w` and `B(w, w) > 0`; IV, an isotropic plane.

* `NegSplitting.bilin_projN_self_eq_zero_iff_of_null`, `bilin_projN_self_pos_of_null`: a real null
  vector `ν` projects to a null vector (type II) iff `ν_K = 0`, and to a positive vector (type I)
  otherwise.
* For an isotropic plane `⟨ν₁, ν₂⟩` with `q`-Gram matrix `Γ` of its `K`-parts: rank zero gives an
  isotropic image (type IV, `isotropic_projN_iff`), rank two a positive plane
  (`isPosPlane_projN_iff`), and **rank one a plane of type III**
  (`exists_typeIII_of_rank_one`, from `typeIII_of_projK_eq_zero` in the basis with
  `(ν₁)_K = 0`).

Not here: the identification of `closure (periodCone B)` with `closedPeriodCone B`, which needs the
approximation of isotropic pairs by conformal positive pairs and so a hypothesis on the signature
of `V` that `NegSplitting` does not carry; and the closed ball, which for the abelian model is
`Mukai.AbelianChart.exists_homeomorph_chartClosure` once `N` is identified with the model by an
isometry.
-/

open Set Metric

namespace Mukai

section Cones

variable {V : Type*} [AddCommGroup V] [Module ℝ V] (B : LinearMap.BilinForm ℝ V)

/-- The pairs spanning a positive semidefinite space. -/
def nonnegCone : Set (V × V) :=
  {p | ∀ a b : ℝ, 0 ≤ B (a • p.1 + b • p.2) (a • p.1 + b • p.2)}

/-- The pairs spanning a positive plane. -/
def posCone : Set (V × V) := {p | IsPosPlane B p.1 p.2}

/-- The conformal positive pairs: the cone over the period domain. -/
def periodCone : Set (V × V) := {p | IsConformalPos B p.1 p.2}

/-- The pairs with `(Ω, Ω) = 0 ≤ (Ω, Ω̄)`: a closed cone containing the period domain. -/
def closedPeriodCone : Set (V × V) := {p | periodC B p.1 p.2 = 0 ∧ 0 ≤ periodA B p.1 p.2}

variable {B}

theorem posCone_subset_nonnegCone : posCone B ⊆ nonnegCone B := by
  intro p hp a b
  by_cases hab : a = 0 ∧ b = 0
  · simp [hab.1, hab.2]
  · rw [not_and_or] at hab
    exact (hp a b hab).le

theorem periodCone_subset_posCone (hB : ∀ x y, B x y = B y x) : periodCone B ⊆ posCone B :=
  fun _ hp => IsConformalPos.isPosPlane hB hp

theorem periodCone_subset_closedPeriodCone : periodCone B ⊆ closedPeriodCone B := by
  intro p hp
  obtain ⟨h1, h2⟩ := (isConformalPos_iff_periodC B p.1 p.2).1 hp
  exact ⟨h1, h2.le⟩

theorem closedPeriodCone_subset_nonnegCone (hB : ∀ x y, B x y = B y x) :
    closedPeriodCone B ⊆ nonnegCone B := by
  intro p hp a b
  refine nonneg_of_norm_periodC_le hB ?_ a b
  rw [hp.1, norm_zero]
  exact hp.2

/-- A positive pair with `(Ω, Ω) ≠ 0` exists as soon as a positive pair exists: replace
`(x, y)` by `(x, 2y)` if `(x, y)` is conformal. -/
theorem exists_isPosPlane_periodC_ne_zero {x y : V} (hxy : IsPosPlane B x y) :
    ∃ y' ∈ Submodule.span ℝ {y}, IsPosPlane B x y' ∧ periodC B x y' ≠ 0 := by
  by_cases hc : periodC B x y = 0
  · refine ⟨(2 : ℝ) • y, Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self y), ?_, ?_⟩
    · intro a b hab
      have := hxy a (b * 2) (hab.imp_right fun hb => mul_ne_zero hb two_ne_zero)
      rwa [smul_smul]
    · intro h0
      have hre := congrArg Complex.re h0
      have hc' := congrArg Complex.re hc
      have hy : 0 < B y y := by simpa using hxy 0 1 (Or.inr one_ne_zero)
      simp only [periodC, map_smul, LinearMap.smul_apply, smul_eq_mul, Complex.zero_re] at hre hc'
      nlinarith
  · exact ⟨y, Submodule.mem_span_singleton_self y, hxy, hc⟩

end Cones

namespace NegSplitting

section Algebra

variable {V : Type*} [AddCommGroup V] [Module ℝ V]
variable {B : LinearMap.BilinForm ℝ V} {N K : Submodule ℝ V} (h : NegSplitting B N K)

/-- The projection of pairs, `(Ω₁, Ω₂) ↦ ((Ω₁)_N, (Ω₂)_N)`. -/
noncomputable def pairProj : V × V →ₗ[ℝ] V × V := h.projN.prodMap h.projN

@[simp]
theorem pairProj_apply (p : V × V) : h.pairProj p = (h.projN p.1, h.projN p.2) := rfl

theorem pairProj_mem_nonnegCone {p : V × V} (hp : p ∈ nonnegCone B) :
    h.pairProj p ∈ nonnegCone B :=
  fun a b => h.bilin_projN_self_nonneg_of_nonneg hp a b

theorem pairProj_mem_posCone {p : V × V} (hp : p ∈ posCone B) : h.pairProj p ∈ posCone B :=
  h.isPosPlane_projN hp

/-- **The projection vanishes on the closed cone only at `0`.** -/
theorem pairProj_eq_zero_iff {p : V × V} (hp : p ∈ nonnegCone B) : h.pairProj p = 0 ↔ p = 0 := by
  constructor
  · intro h0
    rw [pairProj_apply, Prod.mk_eq_zero] at h0
    obtain ⟨h1, h2⟩ := h.projN_ne_zero_of_nonneg hp h0
    exact Prod.ext h1 h2
  · rintro rfl; exact map_zero _

/-- For `K = 0` the projection is the identity. -/
theorem pairProj_eq_self_of_eq_bot (hK : K = ⊥) (p : V × V) : h.pairProj p = p := by
  subst hK
  have e : ∀ x, h.projN x = x := fun x => by
    have hx : h.projK x = 0 := (Submodule.mem_bot ℝ).1 (h.projK_mem x)
    conv_rhs => rw [← h.projN_add_projK x, hx, add_zero]
  simp [e]

include h in
/-- `(Ω + η, Ω + η) = (Ω, Ω) + (η, η)` for `Ω` in `N` and `η` in `K`. -/
theorem periodC_add {Ω₁ Ω₂ u v : V} (h₁ : Ω₁ ∈ N) (h₂ : Ω₂ ∈ N) (hu : u ∈ K) (hv : v ∈ K) :
    periodC B (Ω₁ + u) (Ω₂ + v) = periodC B Ω₁ Ω₂ + periodC B u v := by
  apply Complex.ext <;>
  simp only [periodC, Complex.add_re, Complex.add_im, map_add, LinearMap.add_apply,
    h.orthogonal _ h₁ _ hu, h.orthogonal' hu h₁, h.orthogonal _ h₂ _ hv, h.orthogonal' hv h₂,
    h.orthogonal _ h₁ _ hv, h.orthogonal' hu h₂] <;> ring

include h in
/-- `‖(η, η)‖ ≤ ‖η‖²` for `η = u + iv` with `u, v ∈ K`, where `‖η‖² = q(u) + q(v)`. -/
theorem norm_periodC_le_of_mem {u v : V} (hu : u ∈ K) (hv : v ∈ K) :
    ‖periodC B u v‖ ≤ -B u u + -B v v := by
  have huu : B u u ≤ 0 := by
    by_cases hu0 : u = 0
    · simp [hu0]
    · exact (h.negDef u hu hu0).le
  have hvv : B v v ≤ 0 := by
    by_cases hv0 : v = 0
    · simp [hv0]
    · exact (h.negDef v hv hv0).le
  have hcs := h.sq_inner_le hu hv
  rw [← sq_le_sq₀ (norm_nonneg _) (by linarith), Complex.sq_norm, Complex.normSq_apply]
  simp only [periodC]
  nlinarith

/-- **The image of the period domain**, for `K ≠ 0`: every pair of `N` spanning a positive plane
is the projection of a conformal positive pair. -/
theorem image_periodCone (hK : K ≠ ⊥) :
    h.pairProj '' periodCone B = posCone B ∩ (N ×ˢ N : Set (V × V)) := by
  ext ⟨x, y⟩
  constructor
  · rintro ⟨p, hp, hpe⟩
    rw [← hpe]
    exact ⟨h.pairProj_mem_posCone (periodCone_subset_posCone h.symm hp),
      h.projN_mem _, h.projN_mem _⟩
  · rintro ⟨hpos, hx, hy⟩
    obtain ⟨u, hu, v, hv, hl⟩ := (h.exists_lift_iff hx hy hpos).2 (Or.inl hK)
    refine ⟨(x + u, y + v), hl, ?_⟩
    simp [h.projN_add_of_mem hx hu, h.projN_add_of_mem hy hv]

/-- **The image of the closed period cone**, for `K ≠ 0`: the pairs of `N` with
`‖(Ω, Ω)‖ ≤ (Ω, Ω̄)`, the positive semidefinite pairs of `N`. A pair of `N` lifts to
`(Ω₁ + z.re e, Ω₂ + z.im e)` with `z² = (Ω, Ω)` and `e` a unit vector of `K`. -/
theorem image_closedPeriodCone (hK : K ≠ ⊥) :
    h.pairProj '' closedPeriodCone B =
      {p | p.1 ∈ N ∧ p.2 ∈ N ∧ ‖periodC B p.1 p.2‖ ≤ periodA B p.1 p.2} := by
  ext ⟨x, y⟩
  constructor
  · rintro ⟨⟨Ω₁, Ω₂⟩, ⟨hc, hA⟩, hpe⟩
    simp only [pairProj_apply, Prod.mk.injEq] at hpe
    obtain ⟨rfl, rfl⟩ := hpe
    refine ⟨h.projN_mem _, h.projN_mem _, ?_⟩
    have e1 := h.projN_add_projK Ω₁
    have e2 := h.projN_add_projK Ω₂
    have hC := h.periodC_add (h.projN_mem Ω₁) (h.projN_mem Ω₂) (h.projK_mem Ω₁) (h.projK_mem Ω₂)
    have hA' := h.periodA_add (h.projN_mem Ω₁) (h.projN_mem Ω₂) (h.projK_mem Ω₁)
      (h.projK_mem Ω₂)
    rw [e1, e2] at hC hA'
    simp only at hc hA ⊢
    rw [hc] at hC
    have hneg : periodC B (h.projN Ω₁) (h.projN Ω₂) = -periodC B (h.projK Ω₁) (h.projK Ω₂) := by
      linear_combination -hC
    rw [hneg, norm_neg]
    have := h.norm_periodC_le_of_mem (h.projK_mem Ω₁) (h.projK_mem Ω₂)
    linarith
  · rintro ⟨hx, hy, hle⟩
    simp only at hx hy hle
    obtain ⟨e, he, hee⟩ := h.exists_normalized hK
    obtain ⟨z, hz⟩ : ∃ z : ℂ, z ^ 2 = periodC B x y :=
      ⟨_, Complex.cpow_nat_inv_pow _ two_ne_zero⟩
    have hu : z.re • e ∈ K := K.smul_mem _ he
    have hv : z.im • e ∈ K := K.smul_mem _ he
    refine ⟨(x + z.re • e, y + z.im • e), ⟨?_, ?_⟩, ?_⟩
    · dsimp only
      rw [h.periodC_add hx hy hu hv, ← hz]
      apply Complex.ext
      · simp [periodC, sq, hee, Complex.mul_re]
      · simp [periodC, sq, hee, Complex.mul_im]; ring
    · dsimp only
      rw [h.periodA_add hx hy hu hv]
      simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, hee]
      have hn : ‖z‖ ^ 2 = ‖periodC B x y‖ := by rw [← norm_pow, hz]
      rw [Complex.sq_norm, Complex.normSq_apply] at hn
      nlinarith
    · simp [h.projN_add_of_mem hx hu, h.projN_add_of_mem hy hv]

/-- **The projection of the closed period cone is onto the positive semidefinite pairs of `N`
iff `K ≠ 0`**, as soon as `N` contains a positive plane. -/
theorem image_closedPeriodCone_eq_iff (hN : ∃ x ∈ N, ∃ y ∈ N, IsPosPlane B x y) :
    h.pairProj '' closedPeriodCone B =
        {p | p.1 ∈ N ∧ p.2 ∈ N ∧ ‖periodC B p.1 p.2‖ ≤ periodA B p.1 p.2} ↔ K ≠ ⊥ := by
  refine ⟨fun heq hK => ?_, h.image_closedPeriodCone⟩
  obtain ⟨x, hx, y, hy, hxy⟩ := hN
  obtain ⟨y', hy', hpos, hc⟩ := exists_isPosPlane_periodC_ne_zero hxy
  have hy'N : y' ∈ N := Submodule.span_le.2 (singleton_subset_iff.2 hy) hy'
  have hmem : (x, y') ∈ h.pairProj '' closedPeriodCone B := by
    rw [heq]
    exact ⟨hx, hy'N, (norm_periodC_lt h.symm hpos).le⟩
  obtain ⟨p, hp, hpe⟩ := hmem
  rw [h.pairProj_eq_self_of_eq_bot hK] at hpe
  subst hpe
  exact hc hp.1

end Algebra

section Topology

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
variable {B : LinearMap.BilinForm ℝ V} {N K : Submodule ℝ V} (h : NegSplitting B N K)

omit h in
/-- A bilinear form on a finite-dimensional real normed space is jointly continuous. -/
theorem continuous_bilin_apply (B : LinearMap.BilinForm ℝ V) :
    Continuous fun p : V × V => B p.1 p.2 := by
  let B' : V →ₗ[ℝ] V →L[ℝ] ℝ := LinearMap.toContinuousLinearMap.toLinearMap ∘ₗ B
  exact ((LinearMap.continuous_of_finiteDimensional B').comp continuous_fst).clm_apply
    continuous_snd

omit h in
theorem isClosed_nonnegCone : IsClosed (nonnegCone B) := by
  have e : nonnegCone B = ⋂ a : ℝ, ⋂ b : ℝ,
      {p : V × V | 0 ≤ B (a • p.1 + b • p.2) (a • p.1 + b • p.2)} := by
    ext p; simp [nonnegCone]
  rw [e]
  refine isClosed_iInter fun a => isClosed_iInter fun b => isClosed_le continuous_const ?_
  exact (continuous_bilin_apply B).comp
    (by fun_prop : Continuous fun p : V × V => (a • p.1 + b • p.2, a • p.1 + b • p.2))

omit h in
theorem isClosed_closedPeriodCone : IsClosed (closedPeriodCone B) := by
  have e : closedPeriodCone B = {p : V × V | B p.1 p.1 - B p.2 p.2 = 0} ∩
      {p : V × V | 2 * B p.1 p.2 = 0} ∩ {p : V × V | 0 ≤ B p.1 p.1 + B p.2 p.2} := by
    ext p
    simp [closedPeriodCone, periodC, periodA, Complex.ext_iff, and_assoc]
  have c11 : Continuous fun p : V × V => B p.1 p.1 :=
    (continuous_bilin_apply B).comp (by fun_prop : Continuous fun p : V × V => (p.1, p.1))
  have c22 : Continuous fun p : V × V => B p.2 p.2 :=
    (continuous_bilin_apply B).comp (by fun_prop : Continuous fun p : V × V => (p.2, p.2))
  have c12 : Continuous fun p : V × V => B p.1 p.2 := continuous_bilin_apply B
  rw [e]
  exact ((isClosed_eq (c11.sub c22) continuous_const).inter
    (isClosed_eq (continuous_const.mul c12) continuous_const)).inter
    (isClosed_le continuous_const (c11.add c22))

omit h in
/-- The closure of the period domain lies in the closed period cone. -/
theorem closure_periodCone_subset : closure (periodCone B) ⊆ closedPeriodCone B :=
  closure_minimal periodCone_subset_closedPeriodCone isClosed_closedPeriodCone

theorem continuous_pairProj : Continuous h.pairProj :=
  h.pairProj.continuous_of_finiteDimensional

omit h [FiniteDimensional ℝ V] in
theorem smul_mem_nonnegCone {p : V × V} (hp : p ∈ nonnegCone B) (t : ℝ) :
    t • p ∈ nonnegCone B := by
  intro a b
  simpa only [Prod.smul_fst, Prod.smul_snd, smul_smul] using hp (a * t) (b * t)

/-- **The projection is bounded below on the closed cone**: `c ‖Ω‖ ≤ ‖Ω_N‖`. So the
projectivized projection is defined and continuous on the projectivization of
`nonnegCone B`, which is compact. -/
theorem exists_mul_norm_le_norm_pairProj :
    ∃ c > 0, ∀ p ∈ nonnegCone B, c * ‖p‖ ≤ ‖h.pairProj p‖ := by
  set S := sphere (0 : V × V) 1 ∩ nonnegCone B
  have hS : IsCompact S := (isCompact_sphere 0 1).inter_right isClosed_nonnegCone
  -- a nonzero point of the cone, rescaled to the sphere
  have hunit : ∀ p ∈ nonnegCone B, p ≠ 0 → ‖p‖⁻¹ • p ∈ S := by
    intro p hp hp0
    refine ⟨?_, smul_mem_nonnegCone hp _⟩
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.2 hp0)]
  have key : ∀ m > 0, (∀ q ∈ S, m ≤ ‖h.pairProj q‖) →
      ∀ p ∈ nonnegCone B, m * ‖p‖ ≤ ‖h.pairProj p‖ := by
    intro m _ hm p hp
    by_cases hp0 : p = 0
    · simp [hp0]
    have := hm _ (hunit p hp hp0)
    have hn : 0 < ‖p‖ := norm_pos_iff.2 hp0
    rw [map_smul, norm_smul, norm_inv, norm_norm] at this
    rwa [le_inv_mul_iff₀ hn, mul_comm] at this
  rcases S.eq_empty_or_nonempty with hSe | hSne
  · refine ⟨1, one_pos, key 1 one_pos fun q hq => ?_⟩
    rw [hSe] at hq; exact hq.elim
  obtain ⟨q₀, hq₀, hmin⟩ := hS.exists_isMinOn hSne
    (h.continuous_pairProj.norm.continuousOn)
  have hq₀0 : q₀ ≠ 0 := by
    intro h0; have := hq₀.1; rw [h0, mem_sphere_zero_iff_norm, norm_zero] at this
    exact zero_ne_one this
  have hpos : 0 < ‖h.pairProj q₀‖ :=
    norm_pos_iff.2 fun h0 => hq₀0 ((h.pairProj_eq_zero_iff hq₀.2).1 h0)
  exact ⟨_, hpos, key _ hpos fun q hq => hmin hq⟩

/-- **The image of a closed subset of the closed cone is closed.** -/
theorem isClosed_image_pairProj {C : Set (V × V)} (hC : IsClosed C) (hCn : C ⊆ nonnegCone B) :
    IsClosed (h.pairProj '' C) := by
  obtain ⟨c, hc, hbd⟩ := h.exists_mul_norm_le_norm_pairProj
  refine isClosed_of_closure_subset fun y hy => ?_
  set R := (‖y‖ + 1) / c
  have hK : IsCompact (h.pairProj '' (C ∩ closedBall 0 R)) :=
    ((isCompact_closedBall 0 R).inter_left hC).image h.continuous_pairProj
  have hy' : y ∈ closure (h.pairProj '' (C ∩ closedBall 0 R)) := by
    rw [Metric.mem_closure_iff] at hy ⊢
    intro ε hε
    obtain ⟨b, ⟨x, hx, rfl⟩, hd⟩ := hy (min ε 1) (lt_min hε one_pos)
    refine ⟨h.pairProj x, ⟨x, ⟨hx, ?_⟩, rfl⟩, hd.trans_le (min_le_left _ _)⟩
    rw [mem_closedBall_zero_iff, le_div_iff₀ hc, mul_comm]
    have h1 := hbd x (hCn hx)
    have h2 : ‖h.pairProj x‖ ≤ ‖y‖ + dist y (h.pairProj x) := by
      rw [dist_comm, dist_eq_norm]; exact norm_le_norm_add_norm_sub' _ _
    linarith [min_le_right ε 1]
  rw [hK.isClosed.closure_eq] at hy'
  exact image_mono inter_subset_left hy'

/-- **The image of the closure is the closure of the image**, for any subset of the closed
cone: the projectivized projection is a continuous map from a compact space. -/
theorem image_closure_eq_closure_image {C : Set (V × V)} (hCn : C ⊆ nonnegCone B) :
    h.pairProj '' closure C = closure (h.pairProj '' C) :=
  (image_closure_subset_closure_image h.continuous_pairProj).antisymm
    (closure_minimal (image_mono subset_closure)
      (h.isClosed_image_pairProj isClosed_closure (closure_minimal hCn isClosed_nonnegCone)))

/-- **The projection of the closure of the period domain is onto the closure of the projected
domain iff `K ≠ 0`**, as soon as `N` contains a positive plane. -/
theorem image_closure_periodCone_eq_iff (hN : ∃ x ∈ N, ∃ y ∈ N, IsPosPlane B x y) :
    h.pairProj '' closure (periodCone B) = closure (posCone B ∩ (N ×ˢ N : Set (V × V))) ↔
      K ≠ ⊥ := by
  constructor
  · intro heq hK
    obtain ⟨x, hx, y, hy, hxy⟩ := hN
    obtain ⟨y', hy', hpos, hc⟩ := exists_isPosPlane_periodC_ne_zero hxy
    have hy'N : y' ∈ N := Submodule.span_le.2 (singleton_subset_iff.2 hy) hy'
    have hmem : (x, y') ∈ h.pairProj '' closure (periodCone B) := by
      rw [heq]; exact subset_closure ⟨hpos, hx, hy'N⟩
    obtain ⟨p, hp, hpe⟩ := hmem
    rw [h.pairProj_eq_self_of_eq_bot hK] at hpe
    subst hpe
    exact hc (closure_periodCone_subset hp).1
  · intro hK
    rw [h.image_closure_eq_closure_image
      ((periodCone_subset_posCone h.symm).trans posCone_subset_nonnegCone), h.image_periodCone hK]

end Topology

/-! ### Boundary types of the image -/

section Types

variable {V : Type*} [AddCommGroup V] [Module ℝ V]
variable {B : LinearMap.BilinForm ℝ V} {N K : Submodule ℝ V} (h : NegSplitting B N K)

/-- **Types I and II.** A real null vector projects to a null vector exactly when its `K`-part
vanishes. -/
theorem bilin_projN_self_eq_zero_iff_of_null {ν : V} (hν : B ν ν = 0) :
    B (h.projN ν) (h.projN ν) = 0 ↔ h.projK ν = 0 := by
  rw [h.bilin_projN_self_of_null hν]
  constructor
  · intro h0
    by_contra hne
    linarith [h.negDef _ (h.projK_mem ν) hne]
  · intro h0; simp [h0]

/-- A real null vector with a nonzero `K`-part projects to a positive vector (type I). -/
theorem bilin_projN_self_pos_of_null {ν : V} (hν : B ν ν = 0) (hk : h.projK ν ≠ 0) :
    0 < B (h.projN ν) (h.projN ν) := by
  rw [h.bilin_projN_self_of_null hν]
  linarith [h.negDef _ (h.projK_mem ν) hk]

/-- **Rank one, in an adapted basis.** For an isotropic plane `⟨ν₁, ν₂⟩` with `(ν₁)_K = 0` and
`(ν₂)_K ≠ 0`, the projections `n = (ν₁)_N` and `w = (ν₂)_N` have `B(n, n) = 0`, `B(n, w) = 0`
and `B(w, w) > 0`: a plane of type III. -/
theorem typeIII_of_projK_eq_zero {ν₁ ν₂ : V} (h11 : B ν₁ ν₁ = 0) (h12 : B ν₁ ν₂ = 0)
    (h22 : B ν₂ ν₂ = 0) (hk₁ : h.projK ν₁ = 0) (hk₂ : h.projK ν₂ ≠ 0) :
    B (h.projN ν₁) (h.projN ν₁) = 0 ∧ B (h.projN ν₁) (h.projN ν₂) = 0 ∧
      0 < B (h.projN ν₂) (h.projN ν₂) := by
  rw [h.bilin_projN_of_isotropic h11, h.bilin_projN_of_isotropic h12,
    h.bilin_projN_of_isotropic h22, hk₁]
  refine ⟨by simp, by simp, ?_⟩
  linarith [h.negDef _ (h.projK_mem ν₂) hk₂]

/-- **Rank one: a plane of type III.** Let `⟨ν₁, ν₂⟩` be an isotropic plane whose `K`-parts are
linearly dependent and not both zero (the `q`-Gram matrix `Γ` has rank one). Then the image plane
has a basis `n = a (ν₁)_N + b (ν₂)_N`, `w = c (ν₁)_N + d (ν₂)_N`, `ad - bc ≠ 0`, with `n ≠ 0`
null, `n ⊥ w` and `B(w, w) > 0`. -/
theorem exists_typeIII_of_rank_one {ν₁ ν₂ : V} (h11 : B ν₁ ν₁ = 0) (h12 : B ν₁ ν₂ = 0)
    (h22 : B ν₂ ν₂ = 0) (hli : LinearIndependent ℝ ![ν₁, ν₂])
    (hdep : ¬LinearIndependent ℝ ![h.projK ν₁, h.projK ν₂])
    (hne : h.projK ν₁ ≠ 0 ∨ h.projK ν₂ ≠ 0) :
    ∃ a b c d : ℝ, a * d - b * c ≠ 0 ∧
      a • h.projN ν₁ + b • h.projN ν₂ ≠ 0 ∧
      B (a • h.projN ν₁ + b • h.projN ν₂) (a • h.projN ν₁ + b • h.projN ν₂) = 0 ∧
      B (a • h.projN ν₁ + b • h.projN ν₂) (c • h.projN ν₁ + d • h.projN ν₂) = 0 ∧
      0 < B (c • h.projN ν₁ + d • h.projN ν₂) (c • h.projN ν₁ + d • h.projN ν₂) := by
  have h21 : B ν₂ ν₁ = 0 := by rw [h.symm]; exact h12
  -- an isotropic combination with zero `K`-part, and a partner with nonzero `K`-part
  have main : ∀ (a b c d : ℝ), a * d - b * c ≠ 0 →
      a • h.projK ν₁ + b • h.projK ν₂ = 0 → c • h.projK ν₁ + d • h.projK ν₂ ≠ 0 →
      ∃ a b c d : ℝ, a * d - b * c ≠ 0 ∧
        a • h.projN ν₁ + b • h.projN ν₂ ≠ 0 ∧
        B (a • h.projN ν₁ + b • h.projN ν₂) (a • h.projN ν₁ + b • h.projN ν₂) = 0 ∧
        B (a • h.projN ν₁ + b • h.projN ν₂) (c • h.projN ν₁ + d • h.projN ν₂) = 0 ∧
        0 < B (c • h.projN ν₁ + d • h.projN ν₂) (c • h.projN ν₁ + d • h.projN ν₂) := by
    intro a b c d hdet hk₁ hk₂
    have iso : ∀ x y : V, x ∈ Submodule.span ℝ {ν₁, ν₂} → y ∈ Submodule.span ℝ {ν₁, ν₂} →
        B x y = 0 := by
      intro x y hx hy
      obtain ⟨s, t, rfl⟩ := Submodule.mem_span_pair.1 hx
      obtain ⟨s', t', rfl⟩ := Submodule.mem_span_pair.1 hy
      simp [h11, h12, h21, h22]
    have m₁ : a • ν₁ + b • ν₂ ∈ Submodule.span ℝ {ν₁, ν₂} := Submodule.mem_span_pair.2 ⟨a, b, rfl⟩
    have m₂ : c • ν₁ + d • ν₂ ∈ Submodule.span ℝ {ν₁, ν₂} := Submodule.mem_span_pair.2 ⟨c, d, rfl⟩
    have eN : ∀ s t : ℝ, h.projN (s • ν₁ + t • ν₂) = s • h.projN ν₁ + t • h.projN ν₂ :=
      fun s t => by rw [map_add, map_smul, map_smul]
    have eK : ∀ s t : ℝ, h.projK (s • ν₁ + t • ν₂) = s • h.projK ν₁ + t • h.projK ν₂ :=
      fun s t => by rw [map_add, map_smul, map_smul]
    obtain ⟨H1, H2, H3⟩ := h.typeIII_of_projK_eq_zero (iso _ _ m₁ m₁) (iso _ _ m₁ m₂)
      (iso _ _ m₂ m₂) (by rw [eK]; exact hk₁) (by rw [eK]; exact hk₂)
    rw [eN] at H1 H2 H3; rw [eN] at H2
    refine ⟨a, b, c, d, hdet, ?_, H1, H2, H3⟩
    rw [← eN]
    have hμ : a • ν₁ + b • ν₂ ≠ 0 := by
      intro h0
      have := (LinearIndependent.pair_iff.1 hli) a b h0
      apply hdet; rw [this.1, this.2]; ring
    intro h0
    apply hμ
    rw [← h.projN_add_projK (a • ν₁ + b • ν₂), h0, eK, hk₁, add_zero]
  obtain ⟨s, t, hst, hst0⟩ : ∃ s t : ℝ, s • h.projK ν₁ + t • h.projK ν₂ = 0 ∧ (s ≠ 0 ∨ t ≠ 0) := by
    rw [LinearIndependent.pair_iff] at hdep
    push Not at hdep
    obtain ⟨s, t, h1, h2⟩ := hdep
    exact ⟨s, t, h1, by tauto⟩
  rcases hne with hk1 | hk2
  · -- `t ≠ 0`, since `s k₁ = 0` with `k₁ ≠ 0` would force `s = 0`; partner `ν₁`
    have ht : t ≠ 0 := by
      intro ht0
      rw [ht0, zero_smul, add_zero, smul_eq_zero] at hst
      rcases hst with hs | hk
      · exact hst0.elim (fun h => h hs) (fun h => h ht0)
      · exact hk1 hk
    refine main s t 1 0 (by simpa using ht) hst (by simpa using hk1)
  · have hs : s ≠ 0 := by
      intro hs0
      rw [hs0, zero_smul, zero_add, smul_eq_zero] at hst
      rcases hst with ht | hk
      · exact hst0.elim (fun h => h hs0) (fun h => h ht)
      · exact hk2 hk
    refine main s t 0 1 (by simpa using hs) hst (by simpa using hk2)

end Types

end NegSplitting

end Mukai
