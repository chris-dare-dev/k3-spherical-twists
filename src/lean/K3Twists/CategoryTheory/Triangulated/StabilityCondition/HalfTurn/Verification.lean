/-
Copyright (c) 2026 Chris Dare. All rights reserved.
Released under the MIT license.
-/
import K3Twists.CategoryTheory.Triangulated.StabilityCondition.HalfTurn
import K3Twists.CategoryTheory.Triangulated.SerreFunctor.TwoCalabiYau
import K3Twists.CategoryTheory.Triangulated.StabilityCondition.Weak.Foundation.Slicing.Schur
import K3Twists.CategoryTheory.Triangulated.StabilityCondition.WallEuler
import K3Twists.LinearAlgebra.Lattice.Mukai.NormalDisc
import Mathlib.CategoryTheory.Preadditive.Schur
import Mathlib.Topology.Algebra.ConstMulAction

/-!
# The local hypotheses from an approach to a root hyperplane

The local hypotheses at a point `W` of a root hyperplane (`RootHyperplane.LocalHypotheses`) are
produced from two ingredients:

* an **approach** (`RootHyperplane.RootApproach`): a charge `W` with `W(δ) = 0`, transverse to
  the hyperplane (the classes `u` with `Im W(u) = 0` are the multiples of `δ`), and a continuous
  path `t ↦ σ_t`, `x ≤ t < 0`, of stability conditions with charge `Z_t` on the normal disc, on
  which the spherical object `S` is stable of phase one;
* the **gap and the support bound on the normal disc**: a radius `ρ` and a constant `K` with
  `‖u‖ ≤ K |Z_z(u)|` for `|z| ≤ ρ` and every class `u ∉ {0, ±δ}` of square at least `-2`, and
  `ρ K` below the norm of every nonzero class (`Mukai.exists_normalDisc_supportBound`).

The bridge between them is **Serre duality**: in a `2`-Calabi–Yau category the class of a stable
object has square at least `-2` (`TwoCYHypotheses.neg_two_le_of_isStable`), and it is nonzero
since its charge is. So the support bound on lattice classes is the support bound on the classes
of stable objects, and the approach is the incoming lift.

## Main results

* `TwoCYHypotheses.neg_two_le_of_isStable`: Serre duality bounds the square of a stable class.
* `RootHyperplane.LocalHypotheses.ofApproach`: the local hypotheses from an approach, a radius
  `ρ ≤ |x|` and the support bound on lattice classes.
* `RootHyperplane.RootApproach.eq_zero_or_of_im_eq_zero`: transversality makes `W` a smooth point
  of the hyperplane: the only classes of square at least `-2` killed by `Im W` are `0` and `±δ`.
* `RootHyperplane.RootApproach.exists_localHypotheses`: **the verification of the local
  hypotheses.** For a lattice `Λ` in a finite-dimensional real space with a form whose restriction
  to the kernel of `Z_W` is negative definite (the charge of a positive period), in a
  `2`-Calabi–Yau category over an algebraically closed field, every approach gives local
  hypotheses with the norm of the real space, a radius at most `|x|`, and the approach as
  incoming lift.
* `RootHyperplane.RootApproach.mapsTo_connectedComponent`: if the half-turn holds at the local
  hypotheses of an approach, the twist `T_S` preserves the connected component of the space of
  stability conditions which contains the approach.
-/

noncomputable section

open Set Function Filter Topology CategoryTheory CategoryTheory.Limits
open CategoryTheory.Triangulated.SphericalTwist

universe w v u u' w'

namespace CategoryTheory.Triangulated

/-! ### Serre duality bounds the square of a stable class -/

/-- **The class of a stable object has square at least `-2`.** In a `2`-Calabi–Yau category over
an algebraically closed field a stable object `E` has `End(E) = k` and no negative
self-extensions, so Riemann–Roch gives `q(v(E), v(E)) = e(E) - 2 ≥ -2`. -/
theorem TwoCYHypotheses.neg_two_le_of_isStable {k : Type w} [Field k] [IsAlgClosed k]
    {C : Type u} [Category.{v} C] [HasZeroObject C] [HasShift C ℤ] [Preadditive C]
    [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] [IsTriangulated C] [Linear k C]
    {Λ : Type u'} [AddCommGroup Λ] {q : LinearMap.BilinForm ℤ Λ} {v : K₀ C →+ Λ}
    (h : TwoCYHypotheses k C q v) (σ : PreStabilityCondition.WithClassMap C v) {φ : ℝ} {E : C}
    (hE : σ.slicing.IsStable φ E) : -2 ≤ q (classOf C v E) (classOf C v E) := by
  haveI := h.homFinite
  have hend : Module.finrank k (E ⟶ E) = 1 :=
    finrank_endomorphism_eq_one k fun f =>
      ⟨fun _ h0 => hE.2.1 <| by
        subst h0
        exact IsZero.of_mono_zero E E,
      fun hf => σ.isIso_of_isStable_of_ne_zero hE hE hf⟩
  have hrr := h.riemannRoch E hend fun n hn f =>
    Slicing.hom_shift_eq_zero_of_neg σ.slicing hE.1 hE.1 hn f
  have : (0 : ℤ) ≤ selfExtDim k E := Int.natCast_nonneg _
  linarith

namespace RootHyperplane

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [HasZeroObject C] [HasShift C ℤ] [∀ m : ℤ, (shiftFunctor C m).Additive]
  [Pretriangulated C] [HomFiniteBounded k C] [∀ m : ℤ, (shiftFunctor C m).Linear k]
  [IsTriangulated C]
variable {Λ : Type u'} [AddCommGroup Λ] {v : K₀ C →+ Λ} {B : LinearMap.BilinForm ℤ Λ}
variable [TopologicalSpace (StabilityCondition.WithClassMap C v)]

variable (C v B) in
/-- **An approach to the root hyperplane of `S`.** A charge `W` on the hyperplane `W(δ) = 0`,
`δ = v[S]`, transverse to it (the classes `u` with `Im W(u) = 0` are the multiples of `δ`), and
a continuous path `t ↦ σ_t`, `x ≤ t < 0`, of stability conditions with charge
`Z_t = W - (t/2) B(δ, -)` on the normal disc, along which `S` is stable of phase one. -/
structure RootApproach (S : C) where
  /-- The point of the root hyperplane. -/
  W : Λ →+ ℂ
  W_root : W (v (K₀.of C S)) = 0
  /-- Transversality: the classes with `Im W(u) = 0` are the multiples of `δ`. -/
  transverse : ∀ u, (W u).im = 0 → ∃ n : ℤ, u = n • v (K₀.of C S)
  /-- The co-ordinate of the starting point. -/
  x : ℝ
  x_neg : x < 0
  /-- The path of stability conditions. -/
  path : ℝ → StabilityCondition.WithClassMap C v
  path_continuousOn : ContinuousOn path (Ico x 0)
  path_Z : ∀ t ∈ Ico x 0, (path t).Z = discCharge B W (v (K₀.of C S)) t
  path_stable : ∀ t ∈ Ico x 0, (path t).slicing.IsStable 1 S

omit [IsTriangulated C] [TopologicalSpace (StabilityCondition.WithClassMap C v)] in
/-- A stable object has a nonzero class: its charge is nonzero. -/
theorem class_ne_zero_of_isStable (σ : StabilityCondition.WithClassMap C v) {φ : ℝ} {F : C}
    (hF : σ.slicing.IsStable φ F) : v (K₀.of C F) ≠ 0 := by
  intro h0
  obtain ⟨m, hm, hZ⟩ := σ.compat φ F hF.1 hF.2.1
  have h : σ.charge F = 0 := by
    rw [PreStabilityCondition.WithClassMap.charge_def]
    exact (congrArg σ.Z h0).trans (map_zero _)
  rw [h] at hZ
  have := congrArg norm hZ
  rw [norm_zero, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos hm] at this
  exact hm.ne this

/-- The negative real `t` lies in the punctured disc of radius `ρ` when `-ρ ≤ t`. -/
theorem ofReal_mem_puncturedDisc {ρ t : ℝ} (ht : t ∈ Ico (-ρ) 0) :
    ((t : ℝ) : ℂ) ∈ puncturedDisc ρ := by
  have h : ‖((t : ℝ) : ℂ)‖ = -t := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_neg ht.2]
  exact ⟨by rw [h]; linarith [ht.2], by rw [h]; linarith [ht.1]⟩

variable {S : C}

/-- **The local hypotheses from an approach.** Let `A` be an approach to the root hyperplane of
a `2`-spherical `S` with a twist functor, `0 < ρ ≤ |x|`, and let the classes of stable objects
have square at least `-2`. If every class `u ∉ {0, ±δ}` of square at least `-2` has
`norm u ≤ K |Z_z(u)|` for `|z| ≤ ρ`, and `ρ K` is below the norm of every nonzero class, then the
local hypotheses hold with the point `W` of `A`, the radius `ρ`, the base point `σ_{-ρ}` and the
path of `A` as incoming lift. -/
def LocalHypotheses.ofApproach (twist : TwistFunctor k C 2 S) (spherical : IsSphericalObject k 2 S)
    (symm : ∀ x y, B x y = B y x)
    (euler : ∀ x, B (v x) (v (K₀.of C S)) = -chiK₀ k C (K₀.of C S) x)
    (A : RootApproach C v B S) (norm : Λ → ℝ) {ρ K : ℝ} (hρ : 0 < ρ) (hρx : ρ ≤ -A.x)
    (hsq : ∀ (σ : StabilityCondition.WithClassMap C v) (φ : ℝ) (F : C),
      σ.slicing.IsStable φ F → -2 ≤ B (v (K₀.of C F)) (v (K₀.of C F)))
    (hbound : ∀ u : Λ, u ≠ 0 → u ≠ v (K₀.of C S) → u ≠ -v (K₀.of C S) → -2 ≤ B u u →
      ∀ z : ℂ, ‖z‖ ≤ ρ → norm u ≤ K * ‖discCharge B A.W (v (K₀.of C S)) z u‖)
    (hrad : ∀ u : Λ, u ≠ 0 → ρ * K < norm u) : LocalHypotheses k C v B S :=
  have hsub : Ico (-ρ) 0 ⊆ Ico A.x 0 := Ico_subset_Ico (by linarith) le_rfl
  have hQ : A.path '' Ico (-ρ) 0 ⊆ discSet C v B A.W (v (K₀.of C S)) ρ := by
    rintro _ ⟨t, ht, rfl⟩
    exact ⟨t, ofReal_mem_puncturedDisc ht, A.path_Z t (hsub ht)⟩
  have hbase : -ρ ∈ Ico (-ρ) 0 := ⟨le_rfl, by linarith⟩
  { twist := twist
    spherical := spherical
    symm := symm
    euler := euler
    W := A.W
    W_root := A.W_root
    transverse := A.transverse
    norm := norm
    ρ := ρ
    ρ_pos := hρ
    base := A.path (-ρ)
    base_mem := hQ ⟨-ρ, hbase, rfl⟩
    K := K
    supportBound := fun σ _ F φ hF h₁ h₂ z hz ↦
      hbound _ (class_ne_zero_of_isStable σ hF) h₁ h₂ (hsq σ φ F hF) z hz
    radius_lt := hrad
    incoming := A.path
    incoming_continuousOn := A.path_continuousOn.mono hsub
    incoming_mem := fun t ht ↦
      (isPreconnected_Ico.image _ (A.path_continuousOn.mono hsub)).subset_connectedComponentIn
        ⟨-ρ, hbase, rfl⟩ hQ ⟨t, ht, rfl⟩
    incoming_Z := fun t ht ↦ A.path_Z t (hsub ht)
    incoming_stable := fun t ht ↦ A.path_stable t (hsub ht) }

/-! ### The verification under the lattice hypotheses -/

namespace RootApproach

variable (A : RootApproach C v B S)

omit [IsTriangulated C] in
/-- **Transversality makes `W` a smooth point.** If `B(δ, δ) = -2`, a class `u` with
`Im W(u) = 0` and `B(u, u) ≥ -2` is `0`, `δ` or `-δ`. -/
theorem eq_zero_or_of_im_eq_zero (hδ : B (v (K₀.of C S)) (v (K₀.of C S)) = -2) {u : Λ}
    (hu : (A.W u).im = 0) (hsq : -2 ≤ B u u) :
    u = 0 ∨ u = v (K₀.of C S) ∨ u = -v (K₀.of C S) := by
  obtain ⟨n, rfl⟩ := A.transverse u hu
  have hB : B (n • v (K₀.of C S)) (n • v (K₀.of C S)) = -2 * (n * n) := by
    simp only [map_zsmul, LinearMap.smul_apply, hδ, smul_eq_mul]
    ring
  rw [hB] at hsq
  have hn : n * n ≤ 1 := by linarith
  have h1 : -1 ≤ n := by nlinarith
  have h2 : n ≤ 1 := by nlinarith
  interval_cases n <;> simp

variable {V : Type w'} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

/-- **The verification of the local hypotheses.** Let `Λ` sit in a finite-dimensional real
normed space `V` by an injective `ι`, with finitely many points of `ι(Λ)` in every ball, let `B`
extend to a real form `B_V` and `W` to a real-linear charge `Z_W` whose kernel is negative
definite for `B_V` (in signature `(2, n)`, the charge of a positive period). In a `2`-Calabi–Yau
category over an algebraically closed field, every approach to the root hyperplane of a
`2`-spherical `S` with a twist functor gives local hypotheses with the norm `‖ι(-)‖`, a radius
`ρ ≤ |x|`, and the path of the approach as incoming lift. -/
theorem exists_localHypotheses [IsAlgClosed k] (twist : TwistFunctor k C 2 S)
    (spherical : IsSphericalObject k 2 S) (symm : ∀ x y, B x y = B y x)
    (euler : ∀ x, B (v x) (v (K₀.of C S)) = -chiK₀ k C (K₀.of C S) x)
    (h2CY : TwoCYHypotheses k C B v) (BV : LinearMap.BilinForm ℝ V) (ι : Λ →+ V)
    (hι : Function.Injective ι) (hBι : ∀ a b, BV (ι a) (ι b) = B a b) (ZW : V →L[ℝ] ℂ)
    (hZW : ∀ a, ZW (ι a) = A.W a) (hneg : ∀ y, ZW y = 0 → y ≠ 0 → BV y y < 0)
    (hΓ : ∀ R : ℝ, {y | y ∈ range ι ∧ ‖y‖ ≤ R}.Finite) :
    ∃ H : LocalHypotheses k C v B S, H.twist = twist ∧ H.W = A.W ∧ H.ρ ≤ -A.x ∧
      H.norm = (fun u ↦ ‖ι u‖) ∧ H.base = A.path (-H.ρ) ∧
      ∀ t ∈ Ico (-H.ρ) 0, H.incoming t = A.path t := by
  set δ := v (K₀.of C S)
  have hδ : B δ δ = -2 := TwistFunctor.apply_self_eq_neg_two spherical v B euler
  -- `W` is a smooth point of the hyperplane
  have hsmooth : ∀ y ∈ range ι, ZW y = 0 → -2 ≤ BV y y → y = 0 ∨ y = ι δ ∨ y = -ι δ := by
    rintro _ ⟨u, rfl⟩ hZ hsq
    rw [hZW] at hZ
    rw [hBι] at hsq
    rcases A.eq_zero_or_of_im_eq_zero hδ (by rw [hZ]; rfl) (by exact_mod_cast hsq) with
      h | h | h
    · left; rw [h, map_zero]
    · right; left; rw [h]
    · right; right; rw [h, map_neg]
  obtain ⟨ρ₀, ε', K, hρ₀, -, hK, -, hb⟩ :=
    Mukai.exists_normalDisc_supportBound BV ZW hneg hΓ (ι δ) hsmooth (U := univ) univ_mem
  -- the least norm of a nonzero class
  obtain ⟨lam, hlam, hlamle⟩ : ∃ lam > 0, ∀ u : Λ, u ≠ 0 → lam ≤ ‖ι u‖ := by
    set F := {y | y ∈ range ι ∧ ‖y‖ ≤ 1 ∧ y ≠ 0}
    have hF : F.Finite := (hΓ 1).subset fun y hy ↦ ⟨hy.1, hy.2.1⟩
    have hι0 : ∀ u : Λ, u ≠ 0 → ι u ≠ 0 := fun u hu h ↦ hu (hι (h.trans (map_zero ι).symm))
    rcases F.eq_empty_or_nonempty with hFe | hFne
    · refine ⟨1, one_pos, fun u hu ↦ ?_⟩
      by_contra h
      have : ι u ∈ F := ⟨⟨u, rfl⟩, (not_le.1 h).le, hι0 u hu⟩
      rw [hFe] at this; exact this
    · obtain ⟨y₀, hy₀, hmin⟩ := Set.exists_min_image F (fun y ↦ ‖y‖) hF hFne
      refine ⟨min 1 ‖y₀‖, lt_min one_pos (norm_pos_iff.2 hy₀.2.2), fun u hu ↦ ?_⟩
      by_cases h1 : ‖ι u‖ ≤ 1
      · exact (min_le_right _ _).trans (hmin (ι u) ⟨⟨u, rfl⟩, h1, hι0 u hu⟩)
      · exact (min_le_left _ _).trans (not_le.1 h1).le
  set ρ := min (min ρ₀ (-A.x)) (lam / (2 * K)) with hρdef
  have hρ : 0 < ρ :=
    lt_min (lt_min hρ₀ (by linarith [A.x_neg])) (div_pos hlam (by linarith))
  have hρρ₀ : ρ ≤ ρ₀ := (min_le_left _ _).trans (min_le_left _ _)
  have hρx : ρ ≤ -A.x := (min_le_left _ _).trans (min_le_right _ _)
  have hρK : ρ * K ≤ lam / 2 := by
    have h := mul_le_mul_of_nonneg_right (min_le_right (min ρ₀ (-A.x)) (lam / (2 * K))) hK.le
    rw [← hρdef] at h
    calc ρ * K ≤ lam / (2 * K) * K := h
      _ = lam / 2 := by field_simp
  have hsq : ∀ (σ : StabilityCondition.WithClassMap C v) (φ : ℝ) (F : C),
      σ.slicing.IsStable φ F → -2 ≤ B (v (K₀.of C F)) (v (K₀.of C F)) :=
    fun σ _ _ hF ↦ h2CY.neg_two_le_of_isStable σ.toWithClassMap hF
  have hbound : ∀ u : Λ, u ≠ 0 → u ≠ δ → u ≠ -δ → -2 ≤ B u u →
      ∀ z : ℂ, ‖z‖ ≤ ρ → ‖ι u‖ ≤ K * ‖discCharge B A.W δ z u‖ := by
    intro u hu0 hu₁ hu₂ hu z hz
    have hdisc : Mukai.normalDiscCharge BV ZW (ι δ) z (ι u) = discCharge B A.W δ z u := by
      rw [Mukai.normalDiscCharge_apply, discCharge_apply, hZW, hBι]
      push_cast; rfl
    rw [← hdisc]
    refine (hb z (hz.trans hρρ₀) (ι u) ⟨u, rfl⟩ (by rw [hBι]; exact_mod_cast hu)
      (fun h ↦ hu0 (hι (h.trans (map_zero ι).symm))) (fun h ↦ hu₁ (hι h))
      (fun h ↦ hu₂ (hι (h.trans (map_neg ι δ).symm)))).2
  have hrad : ∀ u : Λ, u ≠ 0 → ρ * K < ‖ι u‖ := fun u hu ↦
    hρK.trans_lt ((half_lt_self hlam).trans_le (hlamle u hu))
  exact ⟨LocalHypotheses.ofApproach twist spherical symm euler A (fun u ↦ ‖ι u‖) hρ hρx hsq
    hbound hrad, rfl, rfl, hρx, rfl, rfl, fun _ _ ↦ rfl⟩

omit [IsTriangulated C] in
/-- The points of an approach lie in one connected component. -/
theorem connectedComponent_eq {s t : ℝ} (hs : s ∈ Ico A.x 0) (ht : t ∈ Ico A.x 0) :
    connectedComponent (A.path s) = connectedComponent (A.path t) :=
  _root_.connectedComponent_eq <|
    (isPreconnected_Ico.image _ A.path_continuousOn).subset_connectedComponent ⟨s, hs, rfl⟩
      ⟨t, ht, rfl⟩

/-- **The twist preserves the component of an approach.** Under the hypotheses of
`exists_localHypotheses`, if the half-turn holds at every set of local hypotheses for `S` with
the twist functor `twist`, then `T_S` maps the connected component of the space of stability
conditions which contains the approach to itself. -/
theorem mapsTo_connectedComponent [IsAlgClosed k]
    [ContinuousConstSMul
      (WeakStabilityCondition.StabilityCondition.GroupAction.AutPairQuot v)
      (StabilityCondition.WithClassMap C v)]
    (twist : TwistFunctor k C 2 S)
    (spherical : IsSphericalObject k 2 S) (symm : ∀ x y, B x y = B y x)
    (euler : ∀ x, B (v x) (v (K₀.of C S)) = -chiK₀ k C (K₀.of C S) x)
    (h2CY : TwoCYHypotheses k C B v) (BV : LinearMap.BilinForm ℝ V) (ι : Λ →+ V)
    (hι : Function.Injective ι) (hBι : ∀ a b, BV (ι a) (ι b) = B a b) (ZW : V →L[ℝ] ℂ)
    (hZW : ∀ a, ZW (ι a) = A.W a) (hneg : ∀ y, ZW y = 0 → y ≠ 0 → BV y y < 0)
    (hΓ : ∀ R : ℝ, {y | y ∈ range ι ∧ ‖y‖ ≤ R}.Finite)
    (hHT : ∀ H : LocalHypotheses k C v B S, H.twist = twist → H.HalfTurn) {t : ℝ}
    (ht : t ∈ Ico A.x 0) :
    MapsTo (WeakStabilityCondition.StabilityCondition.GroupAction.AutPairQuot.mk
        (twist.toAutPair spherical v B euler) • ·)
      (connectedComponent (A.path t)) (connectedComponent (A.path t)) := by
  obtain ⟨H, htw, -, hρx, -, hbase, -⟩ := A.exists_localHypotheses twist spherical symm euler
    h2CY BV ι hι hBι ZW hZW hneg hΓ
  have hmaps := (hHT H htw).mapsTo_connectedComponent
  subst htw
  have hb : connectedComponent H.base = connectedComponent (A.path t) := by
    rw [hbase]
    exact A.connectedComponent_eq ⟨by linarith, by linarith [H.ρ_pos]⟩ ht
  rw [← hb]
  exact hmaps

end RootApproach

end RootHyperplane

end CategoryTheory.Triangulated
