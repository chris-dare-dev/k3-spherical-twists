/-
Copyright (c) 2026 Chris Dare. All rights reserved.
Released under the MIT license.
-/
import K3Twists.CategoryTheory.Triangulated.StabilityCondition.K3Type.Graph
import K3Twists.CategoryTheory.Triangulated.StabilityCondition.Mass.FrameDisc

/-!
# The stable norm on the frame disc of a component of K3 type

Let `σ` be a stability condition with central charge `Z = Z_V ∘ ι`, where `ι : Λ → V` maps the
classes to a real vector space with a form `B` of K3 type and the rows of `Z_V` span a positive
definite plane (the theorems which need less assume positive semidefinite rows). On the frame
disc of `σ` (`Mass/FrameDisc.lean`) the normalized charge is
`W_u = R_u ∘ Z_V / M_u(G)` (`K3Type.frameCharge`), and on a component of K3 type the stable norm
at a point of the orbit is the gauge `N_{W_u}` (`K3Type.stableNorm_eq_gauge`). This file proves:

* the rows of `W_u` span a positive semidefinite subspace for every `u`, and a positive definite
  plane for `‖u‖ < 1` (`isPositiveSemidefinite_frameCharge`, `isPositivePlane_frameCharge`), so
  `u ↦ N_{W_u}` is continuous on the closed disc (`continuousOn_gaugeFun_frameCharge`);
* on the boundary circle the rows span a line, so `N_{W_u}(v) = |Re(e^{-iθ} Z_V(v))| / M_u(G)`
  with `2θ = arg u` (`gauge_frameCharge_of_norm_eq_one`), which vanishes exactly on a hyperplane
  when the rows of `Z_V` span a positive definite plane
  (`exists_ker_gauge_frameCharge_of_norm_eq_one`): `N_{W_u}` is not a norm
  (`not_isNorm_frameCharge_of_norm_eq_one`), and the boundary circle lies in the boundary of the
  stable-norm graph;
* adding the co-ordinate `N_{W_u}` to the frame map keeps it a closed embedding of the closed disc
  (`StabilityCondition.WithClassMap.isClosedEmbedding_frameNormMap`), whose image is the closure of
  the points `(p, q W, N_W)` of the orbit
  (`StabilityCondition.WithClassMap.image_closedBall_eq_closure_range_orbitNormMap`).

The seminorm co-ordinate of the orbit is `N_W` of its normalized charge, the stable norm by
`stableNorm_eq_gauge` on a component of K3 type; this file states the theorem with that
co-ordinate, as `K3Type/Graph.lean` does.
-/

noncomputable section

open Filter Topology Set Metric PositiveConeGauge UniformConvergence
open CategoryTheory CategoryTheory.Limits
open CategoryTheory.Triangulated.WeakStabilityCondition.StabilityCondition.GroupAction

namespace K3Type

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
variable {B : LinearMap.BilinForm ℝ V}

/-! ### Rows after a real linear map of `ℂ` -/

/-- A real linear map of `ℂ` is determined by its values at `1` and `i`. -/
lemma _root_.Complex.linearMap_apply_eq (L : ℂ →ₗ[ℝ] ℂ) (z : ℂ) :
    L z = z.re • L 1 + z.im • L Complex.I := by
  conv_lhs => rw [← Complex.re_add_im z]
  rw [show (z.re : ℂ) + z.im * Complex.I = z.re • (1 : ℂ) + z.im • Complex.I by
    simp [Complex.real_smul], map_add, map_smul, map_smul]

omit [FiniteDimensional ℝ V] in
/-- If `W(v) = B(a, v) + i B(b, v)` then `L(W(v)) = B(a', v) + i B(b', v)` with
`a' = Re L(1) a + Re L(i) b` and `b' = Im L(1) a + Im L(i) b`. -/
theorem comp_rows (L : ℂ →ₗ[ℝ] ℂ) {W : V →ₗ[ℝ] ℂ} {a b : V} (hW : ∀ v, W v = ⟨B a v, B b v⟩)
    (v : V) : L (W v) = ⟨B ((L 1).re • a + (L Complex.I).re • b) v,
      B ((L 1).im • a + (L Complex.I).im • b) v⟩ := by
  rw [Complex.linearMap_apply_eq, hW]
  apply Complex.ext <;>
    simp only [Complex.add_re, Complex.add_im, Complex.real_smul, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, map_add, map_smul, LinearMap.add_apply,
      LinearMap.smul_apply, smul_eq_mul] <;> ring

omit [FiniteDimensional ℝ V] in
private lemma smul_rows (L : ℂ →ₗ[ℝ] ℂ) (a b : V) (s t : ℝ) :
    s • ((L 1).re • a + (L Complex.I).re • b) + t • ((L 1).im • a + (L Complex.I).im • b) =
      (s * (L 1).re + t * (L 1).im) • a + (s * (L Complex.I).re + t * (L Complex.I).im) • b := by
  module

omit [FiniteDimensional ℝ V] in
/-- Positive semidefiniteness of the rows survives a real linear map of `ℂ`. -/
theorem isPositiveSemidefinite_comp (L : ℂ →ₗ[ℝ] ℂ) {W : V →ₗ[ℝ] ℂ}
    (hW : IsPositiveSemidefinite B W) : IsPositiveSemidefinite B (L ∘ₗ W) := by
  obtain ⟨a, b, hab, hpsd⟩ := hW
  refine ⟨_, _, fun v => comp_rows L hab v, fun s t => ?_⟩
  rw [smul_rows]
  exact hpsd _ _

omit [FiniteDimensional ℝ V] in
/-- A positive definite plane of rows survives a real linear map of `ℂ` of positive
determinant. -/
theorem isPositivePlane_comp (L : ℂ →ₗ[ℝ] ℂ)
    (hL : 0 < (L 1).re * (L Complex.I).im - (L 1).im * (L Complex.I).re) {W : V →ₗ[ℝ] ℂ}
    (hW : IsPositivePlane B W) : IsPositivePlane B (L ∘ₗ W) := by
  obtain ⟨a, b, hab, hpos⟩ := hW
  refine ⟨_, _, fun v => comp_rows L hab v, fun s t hst => ?_⟩
  rw [smul_rows]
  refine hpos _ _ fun h => hst ?_
  simp only [Prod.mk.injEq] at h ⊢
  obtain ⟨h1, h2⟩ := h
  have hs : s * ((L 1).re * (L Complex.I).im - (L 1).im * (L Complex.I).re) = 0 := by
    linear_combination (L Complex.I).im * h1 - (L 1).im * h2
  have ht : t * ((L 1).re * (L Complex.I).im - (L 1).im * (L Complex.I).re) = 0 := by
    linear_combination -(L Complex.I).re * h1 + (L 1).re * h2
  exact ⟨(mul_eq_zero.1 hs).resolve_right hL.ne', (mul_eq_zero.1 ht).resolve_right hL.ne'⟩

omit [FiniteDimensional ℝ V] in
/-- If a combination `s Re W + t Im W` of the rows vanishes, the same combination of any rows
`a, b` of `W` is zero, for a nondegenerate form. -/
theorem smul_add_smul_eq_zero (hnondeg : ∀ x, x ≠ 0 → ∃ y, B x y ≠ 0) {W : V →ₗ[ℝ] ℂ}
    {a b : V} (hab : ∀ v, W v = ⟨B a v, B b v⟩) {s t : ℝ}
    (h : ∀ v, s * (W v).re + t * (W v).im = 0) : s • a + t • b = 0 := by
  by_contra hne
  obtain ⟨y, hy⟩ := hnondeg _ hne
  apply hy
  have := h y
  rw [hab] at this
  simpa [map_add, map_smul] using this

omit [FiniteDimensional ℝ V] in
/-- **Rows on a line do not span a positive definite plane.** -/
theorem not_isPositivePlane (hnondeg : ∀ x, x ≠ 0 → ∃ y, B x y ≠ 0) {W : V →ₗ[ℝ] ℂ}
    {s t : ℝ} (hst : (s, t) ≠ (0, 0)) (h : ∀ v, s * (W v).re + t * (W v).im = 0) :
    ¬IsPositivePlane B W := by
  rintro ⟨a, b, hab, hpos⟩
  have := hpos s t hst
  rw [smul_add_smul_eq_zero hnondeg hab h] at this
  simp at this

/-! ### The frame charge -/

/-- The scaled frame map `w ↦ R_u w / m` of `ℂ`. -/
def frameLin (m : ℝ) (u : ℂ) : ℂ →ₗ[ℝ] ℂ := m⁻¹ • Complex.frameRoot u

/-- **The normalized charge on the frame disc**: `W_u = R_u ∘ Z / m`. -/
def frameCharge (Z : V →L[ℝ] ℂ) (m : ℝ) (u : ℂ) : V →L[ℝ] ℂ :=
  LinearMap.toContinuousLinearMap (frameLin m u) ∘L Z

omit [FiniteDimensional ℝ V] in
lemma frameCharge_apply (Z : V →L[ℝ] ℂ) (m : ℝ) (u : ℂ) (v : V) :
    frameCharge Z m u v = Complex.frameRoot u (Z v) / (m : ℂ) := by
  simp [frameCharge, frameLin, Complex.real_smul, div_eq_inv_mul]

omit [FiniteDimensional ℝ V] in
lemma coe_frameCharge (Z : V →L[ℝ] ℂ) (m : ℝ) (u : ℂ) :
    (frameCharge Z m u : V →ₗ[ℝ] ℂ) = frameLin m u ∘ₗ (Z : V →ₗ[ℝ] ℂ) := by
  ext v
  simp [frameCharge]

variable {Z : V →L[ℝ] ℂ}

omit [FiniteDimensional ℝ V] in
/-- The rows of `W_u` span a positive semidefinite subspace. -/
theorem isPositiveSemidefinite_frameCharge (hZ : IsPositiveSemidefinite B (Z : V →ₗ[ℝ] ℂ))
    (m : ℝ) (u : ℂ) : IsPositiveSemidefinite B (frameCharge Z m u : V →ₗ[ℝ] ℂ) := by
  rw [coe_frameCharge]
  exact isPositiveSemidefinite_comp _ hZ

omit [FiniteDimensional ℝ V] in
/-- Inside the disc the rows of `W_u` span a positive definite plane. -/
theorem isPositivePlane_frameCharge (hZ : IsPositivePlane B (Z : V →ₗ[ℝ] ℂ)) {m : ℝ}
    (hm : m ≠ 0) {u : ℂ} (hu : ‖u‖ < 1) :
    IsPositivePlane B (frameCharge Z m u : V →ₗ[ℝ] ℂ) := by
  rw [coe_frameCharge]
  refine isPositivePlane_comp _ ?_ hZ
  have h := Complex.frameRoot_det_pos hu
  have hm2 : 0 < m⁻¹ * m⁻¹ := mul_self_pos.2 (inv_ne_zero hm)
  simp only [frameLin, LinearMap.smul_apply, Complex.real_smul, Complex.mul_re, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, add_zero]
  nlinarith [mul_pos hm2 h]

omit [FiniteDimensional ℝ V] in
/-- On the boundary circle, `W_u(v) = e^{iθ} Re(e^{-iθ} Z(v)) / m` with `2θ = arg u`. -/
theorem frameCharge_of_norm_eq_one {u : ℂ} (hu : ‖u‖ = 1) (m : ℝ) (v : V) :
    frameCharge Z m u v = Complex.exp ((Complex.arg u / 2 : ℝ) * Complex.I) *
      (((Complex.exp (-((Complex.arg u / 2 : ℝ) * Complex.I)) * Z v).re / m : ℝ) : ℂ) := by
  rw [frameCharge_apply, Complex.frameRoot_of_norm_eq_one hu]
  push_cast
  ring

omit [FiniteDimensional ℝ V] in
/-- On the boundary circle the rows of `W_u` lie on a line. -/
theorem frameCharge_rows_of_norm_eq_one {u : ℂ} (hu : ‖u‖ = 1) (m : ℝ) (v : V) :
    (Complex.exp ((Complex.arg u / 2 : ℝ) * Complex.I)).im * (frameCharge Z m u v).re +
      -(Complex.exp ((Complex.arg u / 2 : ℝ) * Complex.I)).re * (frameCharge Z m u v).im = 0 := by
  rw [frameCharge_of_norm_eq_one hu]
  simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, mul_zero,
    sub_zero]
  ring

lemma exp_ne_zero_pair (θ : ℝ) :
    ((Complex.exp (θ * Complex.I)).im, -(Complex.exp (θ * Complex.I)).re) ≠ (0, 0) := by
  intro h
  simp only [Prod.mk.injEq, neg_eq_zero] at h
  have := Complex.norm_exp_ofReal_mul_I θ
  rw [← Complex.re_add_im (Complex.exp _), h.1, h.2] at this
  simp at this

variable {Δ : Set V} (F : IsK3Form B Δ)

omit [FiniteDimensional ℝ V] in
/-- **On the boundary circle `N_{W_u}` is `|W_u|`**: `N_{W_u}(v) = |Re(e^{-iθ} Z(v))| / m`. -/
theorem gauge_frameCharge_of_norm_eq_one (hZ : IsPositiveSemidefinite B (Z : V →ₗ[ℝ] ℂ))
    {u : ℂ} (hu : ‖u‖ = 1) {m : ℝ} (hm : 0 < m) (v : V) :
    gauge B Δ F.neg_mem F.exists_pos (frameCharge Z m u : V →ₗ[ℝ] ℂ) v =
      |(Complex.exp (-((Complex.arg u / 2 : ℝ) * Complex.I)) * Z v).re| / m := by
  obtain ⟨a, b, hab, hpsd⟩ := isPositiveSemidefinite_frameCharge hZ m u
  have h0 := smul_add_smul_eq_zero (W := (frameCharge Z m u : V →ₗ[ℝ] ℂ)) F.nondeg hab
    (frameCharge_rows_of_norm_eq_one hu m)
  rw [gauge_eq_norm_of_not_isPositivePlane F.symm F.nondeg F.exists_plane hab hpsd
    ⟨_, _, exp_ne_zero_pair _, by rw [h0]; simp⟩ v]
  rw [ContinuousLinearMap.coe_coe, frameCharge_of_norm_eq_one hu, norm_mul,
    Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_real, Real.norm_eq_abs, abs_div,
    abs_of_pos hm]

/-- **On the boundary circle `N_{W_u}` is not a norm**: the boundary circle lies in the boundary
of the stable-norm graph. -/
theorem not_isNorm_frameCharge_of_norm_eq_one (hZ : IsPositiveSemidefinite B (Z : V →ₗ[ℝ] ℂ))
    {u : ℂ} (hu : ‖u‖ = 1) (m : ℝ) :
    ¬∀ v, gauge B Δ F.neg_mem F.exists_pos (frameCharge Z m u : V →ₗ[ℝ] ℂ) v = 0 → v = 0 := by
  rw [K3Type.gauge_eq_zero_imp_iff F (isPositiveSemidefinite_frameCharge hZ m u)]
  rintro ⟨hP, -⟩
  exact not_isPositivePlane F.nondeg (exp_ne_zero_pair _)
    (frameCharge_rows_of_norm_eq_one hu m) hP

omit [FiniteDimensional ℝ V] in
/-- **On the boundary circle `N_{W_u}` vanishes exactly on a hyperplane**: the kernel of the
nonzero linear form `v ↦ Re(e^{-iθ} Z(v))`, `2θ = arg u`, when the rows of `Z` span a positive
definite plane. -/
theorem exists_ker_gauge_frameCharge_of_norm_eq_one (hZ : IsPositivePlane B (Z : V →ₗ[ℝ] ℂ))
    {u : ℂ} (hu : ‖u‖ = 1) {m : ℝ} (hm : 0 < m) :
    ∃ ℓ : V →ₗ[ℝ] ℝ, ℓ ≠ 0 ∧
      ∀ v, gauge B Δ F.neg_mem F.exists_pos (frameCharge Z m u : V →ₗ[ℝ] ℂ) v = 0 ↔ ℓ v = 0 := by
  set e := Complex.exp (-((Complex.arg u / 2 : ℝ) * Complex.I))
  have hpsd : IsPositiveSemidefinite B (Z : V →ₗ[ℝ] ℂ) := by
    obtain ⟨a, b, hab, hpos⟩ := hZ
    refine ⟨a, b, hab, fun s t => ?_⟩
    by_cases h : (s, t) = (0, 0)
    · simp only [Prod.mk.injEq] at h
      simp [h.1, h.2]
    · exact (hpos s t h).le
  refine ⟨Complex.reLm ∘ₗ LinearMap.mulLeft ℝ e ∘ₗ (Z : V →ₗ[ℝ] ℂ), fun h0 => ?_, fun v => ?_⟩
  · have h : ∀ v, e.re * ((Z : V →ₗ[ℝ] ℂ) v).re + -e.im * ((Z : V →ₗ[ℝ] ℂ) v).im = 0 := by
      intro v
      have := LinearMap.congr_fun h0 v
      simp only [LinearMap.coe_comp, Function.comp_apply, LinearMap.mulLeft_apply,
        Complex.reLm_coe, Complex.mul_re, LinearMap.zero_apply] at this
      linarith
    refine not_isPositivePlane F.nondeg (s := e.re) (t := -e.im) ?_ h hZ
    intro hst
    simp only [Prod.mk.injEq, neg_eq_zero] at hst
    exact Complex.exp_ne_zero _ (Complex.ext hst.1 hst.2)
  · rw [gauge_frameCharge_of_norm_eq_one F hpsd hu hm, div_eq_zero_iff, abs_eq_zero,
      or_iff_left hm.ne']
    simp [e]

/-- `u ↦ W_u` is continuous where the scale is continuous. -/
theorem continuousOn_frameCharge {m : ℂ → ℝ} {s : Set ℂ} (hm : ContinuousOn m s)
    (hm0 : ∀ u ∈ s, m u ≠ 0) : ContinuousOn (fun u => frameCharge Z (m u) u) s := by
  refine continuousOn_clm_apply.2 fun v => ?_
  simp only [frameCharge_apply]
  exact ((Complex.continuous_frameRoot.comp
    (continuous_id.prodMk continuous_const)).continuousOn).div
    (Complex.continuous_ofReal.comp_continuousOn hm) fun u hu => Complex.ofReal_ne_zero.2 (hm0 u hu)

/-- **`u ↦ N_{W_u}` is continuous on the closed disc**, uniformly on compact sets. -/
theorem continuousOn_gaugeFun_frameCharge (hZ : IsPositiveSemidefinite B (Z : V →ₗ[ℝ] ℂ))
    {m : ℂ → ℝ} {s : Set ℂ} (hm : ContinuousOn m s) (hm0 : ∀ u ∈ s, m u ≠ 0) :
    ContinuousOn (fun u => F.gaugeFun (frameCharge Z (m u) u)) s := by
  intro u hu
  have h1 : ContinuousAt F.gaugeFun (frameCharge Z (m u) u) :=
    F.continuousAt_gaugeFun (isPositiveSemidefinite_frameCharge hZ (m u) u)
  have h2 : ContinuousWithinAt (fun u => frameCharge Z (m u) u) s u :=
    continuousOn_frameCharge hm hm0 u hu
  exact ContinuousAt.comp_continuousWithinAt (g := F.gaugeFun) h1 h2

omit [FiniteDimensional ℝ V] in
/-- `N_W` depends on `W` only through `|W|`. -/
theorem gaugeFun_congr {W W' : V →L[ℝ] ℂ} (h : ∀ v, ‖W v‖ = ‖W' v‖) :
    F.gaugeFun W = F.gaugeFun W' := by
  have h1 := fun v => mul_gauge_le (B := B) (Δ := Δ) (hΔ := F.neg_mem) (he := F.exists_pos)
    (W := (W : V →ₗ[ℝ] ℂ)) (W' := (W' : V →ₗ[ℝ] ℂ)) zero_le_one
    (fun w _ => by simp [h w]) v
  have h2 := fun v => mul_gauge_le (B := B) (Δ := Δ) (hΔ := F.neg_mem) (he := F.exists_pos)
    (W := (W' : V →ₗ[ℝ] ℂ)) (W' := (W : V →ₗ[ℝ] ℂ)) zero_le_one
    (fun w _ => by simp [h w]) v
  simp only [one_mul] at h1 h2
  exact congrArg (UniformOnFun.ofFun _) (funext fun v => le_antisymm (h1 v) (h2 v))

end K3Type

namespace CategoryTheory.Triangulated.StabilityCondition.WithClassMap

open K3Type

universe u v u'

variable {C : Type u} [Category.{v} C] [HasZeroObject C] [HasShift C ℤ]
  [Preadditive C] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] [IsTriangulated C]
variable {Λ : Type u'} [AddCommGroup Λ] {v : K₀ C →+ Λ}
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
variable {B : LinearMap.BilinForm ℝ V} {Δ : Set V} (F : IsK3Form B Δ)
variable {σ : StabilityCondition.WithClassMap C v} {G : C}
variable {Y : Type*} [TopologicalSpace Y] (q : (Λ → ℂ) → Y) (Zv : V →L[ℝ] ℂ)

/-- The frame map with the stable-norm co-ordinate: `u ↦ (p_u, q W_u, N_{W_u})`, where the
charge `Z_V` on `V` is the real-linear extension of `Z`. -/
def frameNormMap (u : ℂ) : ((C → ℝ) × Y) × (V →ᵤ[{K : Set V | IsCompact K}] ℝ) :=
  (frameMap (σ := σ) (G := G) q u, F.gaugeFun (frameCharge Zv (σ.toWithClassMap.frameMass u G) u))

/-- The orbit map with the stable-norm co-ordinate: at `x • σ`, the normalized masses, `q` of the
normalized charge, and `N_W` of the normalized charge `x ∘ Z_V / m_{x•σ}(G)` on `V`. -/
def orbitNormMap (x : GLTilde) : ((C → ℝ) × Y) × (V →ᵤ[{K : Set V | IsCompact K}] ℝ) :=
  (orbitMap (σ := σ) (G := G) q x, F.gaugeFun
    (LinearMap.toContinuousLinearMap (((x • σ).toWithClassMap.mass G)⁻¹ • actC x.mat) ∘L Zv))

variable (hspan : Submodule.span ℝ (range σ.charge) = ⊤)
  (hmass : ∀ E, ∃ c : ℝ, ∀ x : GLTilde,
    (x • σ).toWithClassMap.mass E ≤ c * (x • σ).toWithClassMap.mass G)
  {Zv} (hZ : IsPositiveSemidefinite B (Zv : V →ₗ[ℝ] ℂ))

include hspan hmass hZ in
theorem continuousOn_frameNormMap (hq : Continuous q) :
    ContinuousOn (frameNormMap F q Zv (σ := σ) (G := G)) (closedBall 0 1) :=
  (continuousOn_frameMap hspan hmass q hq).prodMk
    (continuousOn_gaugeFun_frameCharge F hZ
      (σ.toWithClassMap.continuous_frameMass G).continuousOn
      fun _ hu => (frameMass_pos hspan hmass hu).ne')

include hspan hmass hZ in
/-- **The closed disc embeds with the stable-norm co-ordinate**: `u ↦ (p_u, q W_u, N_{W_u})` is a
closed embedding of the closed disc. -/
theorem isClosedEmbedding_frameNormMap [T2Space Y] (hq : Continuous q)
    (hsep : ∀ W W', q W = q W' → ∀ γ, ‖W γ‖ = ‖W' γ‖) :
    IsClosedEmbedding ((closedBall (0 : ℂ) 1).domRestrict
      (frameNormMap F q Zv (σ := σ) (G := G))) := by
  have : CompactSpace (closedBall (0 : ℂ) 1) :=
    isCompact_iff_compactSpace.1 (isCompact_closedBall 0 1)
  have := IsK3Form.t2Space_uniformOnFun (V := V)
  refine Continuous.isClosedEmbedding
    (continuousOn_frameNormMap F q hspan hmass hZ hq).domRestrict ?_
  intro u u' h
  exact (injOn_frameMap hspan hmass q hsep).injective (congrArg _root_.Prod.fst h)

omit [TopologicalSpace Y] [FiniteDimensional ℝ V] in
/-- **The open disc is the orbit**, with the stable-norm co-ordinate. -/
theorem range_orbitNormMap_eq (hrot : ∀ l : ℂ, ‖l‖ = 1 → ∀ W, q (fun γ => l * W γ) = q W) :
    range (orbitNormMap F q Zv (σ := σ) (G := G)) =
      frameNormMap F q Zv (σ := σ) (G := G) '' ball 0 1 := by
  ext y
  constructor
  · rintro ⟨x, rfl⟩
    obtain ⟨u, hu, κ, hκ, hL, hZ, hM⟩ := exists_frame_of_gltilde σ x
    refine ⟨u, mem_ball_zero_iff.2 hu, ?_⟩
    refine _root_.Prod.ext (orbitMap_eq_frameMap q hrot hκ hZ hM).symm ?_
    refine gaugeFun_congr F fun w => ?_
    have hκ' : (‖κ‖ : ℝ) ≠ 0 := norm_ne_zero_iff.2 hκ
    simp only [frameCharge_apply, ContinuousLinearMap.comp_apply,
      LinearMap.coe_toContinuousLinearMap', LinearMap.smul_apply, hL, hM, norm_div, norm_smul,
      norm_mul, Complex.norm_real, norm_inv, Real.norm_eq_abs]
    rw [abs_norm, mul_inv_rev, mul_assoc, inv_mul_cancel_left₀ hκ', div_eq_inv_mul]
  · rintro ⟨u, hu, rfl⟩
    obtain ⟨x, hL, hZ, hM⟩ := exists_gltilde_of_frame σ (mem_ball_zero_iff.1 hu)
    refine ⟨x, _root_.Prod.ext ?_ ?_⟩
    · simp only [frameNormMap, orbitNormMap, frameMap, orbitMap,
        PreStabilityCondition.WithClassMap.periodPoint,
        PreStabilityCondition.WithClassMap.framePoint, hM, hZ]
    · refine gaugeFun_congr F fun w => ?_
      simp only [frameCharge_apply, ContinuousLinearMap.comp_apply,
        LinearMap.coe_toContinuousLinearMap', LinearMap.smul_apply, hL, hM, norm_div, norm_smul,
        Complex.norm_real, norm_inv, Real.norm_eq_abs]
      rw [inv_mul_eq_div]

include hspan hmass hZ in
/-- **The closure of the orbit in the stable-norm graph is the closed disc**: the image of the
closed disc under `u ↦ (p_u, q W_u, N_{W_u})` is the closure of the points of the orbit. -/
theorem image_closedBall_eq_closure_range_orbitNormMap [T2Space Y] (hq : Continuous q)
    (hrot : ∀ l : ℂ, ‖l‖ = 1 → ∀ W, q (fun γ => l * W γ) = q W) :
    frameNormMap F q Zv (σ := σ) (G := G) '' closedBall 0 1 =
      closure (range (orbitNormMap F q Zv (σ := σ) (G := G))) := by
  have := IsK3Form.t2Space_uniformOnFun (V := V)
  have hc := continuousOn_frameNormMap F q hspan hmass hZ hq
  rw [range_orbitNormMap_eq F q hrot]
  refine le_antisymm ?_ (closure_minimal (image_mono ball_subset_closedBall)
    ((isCompact_closedBall 0 1).image_of_continuousOn hc).isClosed)
  rw [← closure_ball (0 : ℂ) one_ne_zero] at hc ⊢
  exact hc.image_closure

omit [IsTriangulated C] [TopologicalSpace Y] in
include hZ in
/-- **On the boundary circle** the stable-norm co-ordinate is
`v ↦ |Re(e^{-iθ} Z_V(v))| / ν_θ(G)`, `2θ = arg u`, and it is not a norm. -/
theorem frameNormMap_snd_of_norm_eq_one (hpos : ∀ u ∈ closedBall (0 : ℂ) 1,
      0 < σ.toWithClassMap.frameMass u G) {u : ℂ} (hu : ‖u‖ = 1) :
    (∀ w, UniformOnFun.toFun _ (frameNormMap F q Zv (σ := σ) (G := G) u).2 w =
      |(Complex.exp (-((Complex.arg u / 2 : ℝ) * Complex.I)) * Zv w).re| /
        σ.toWithClassMap.directional (Complex.arg u / 2) G) ∧
    ¬∀ w, UniformOnFun.toFun _ (frameNormMap F q Zv (σ := σ) (G := G) u).2 w = 0 → w = 0 := by
  have hm := hpos u (mem_closedBall_zero_iff.2 hu.le)
  refine ⟨fun w => ?_, not_isNorm_frameCharge_of_norm_eq_one F hZ hu _⟩
  rw [← σ.toWithClassMap.frameMass_of_norm_eq_one hu]
  exact gauge_frameCharge_of_norm_eq_one F hZ hu hm w

end CategoryTheory.Triangulated.StabilityCondition.WithClassMap
