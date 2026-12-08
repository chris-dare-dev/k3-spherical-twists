/-
Copyright (c) 2026 Chris Dare. All rights reserved.
Released under the MIT license.
-/
import K3Twists.Analysis.Complex.FrameDisc
import K3Twists.CategoryTheory.Triangulated.StabilityCondition.Mass.Directional
import DerivedAlgGeo.CategoryTheory.Triangulated.StabilityCondition.Symmetry.GLTilde.Action.Stability
import DerivedAlgGeo.LinearAlgebra.Matrix.GeneralLinearGroup.UniversalCover.Surjectivity

/-!
# The orbit of a stability condition under changes of frame is a closed disc

Fix a stability condition `σ` with central charge `Z`. The universal cover `G̃L⁺₂(ℝ)` acts on
stability conditions: an element over a matrix `g` replaces `Z` by `g ∘ Z` and keeps the
semistable objects and every Harder–Narasimhan filtration (`StabilityCondition.WithClassMap.
massBy_smul_gltilde`). Up to rotation and scale `g` is the square root `R_u` of a trace-one
positive definite form `B_u`, `‖u‖ < 1` (`Complex.exists_linearMap_eq_mul_frameRoot`). So the
orbit, modulo rotation and scale, is the open unit disc, and an object `E` with semistable
factors `F_j` has masses proportional to

  `M_u(E) = Σ_j ‖R_u Z(F_j)‖`   (`PreStabilityCondition.WithClassMap.frameMass`),

which makes sense for every `u` in the closed disc. With a generator `G`, put
`p_u(E) = M_u(E)/M_u(G)` and `W_u = R_u ∘ Z / M_u(G)` (`framePoint`).

**Theorem.** Suppose the charges of objects span `ℂ` over `ℝ` and the masses of every object are
bounded by a multiple of those of `G` along the orbit (true when `G` split-generates). Let `q`
be any continuous map from charges to a Hausdorff space which forgets rotations and remembers the
absolute values `|W(γ)|` (the quotient by `U(1)` is one). Then `u ↦ (p_u, q W_u)`

* is a closed embedding of the closed unit disc (`isClosedEmbedding_frameMap`);
* takes the open disc onto the normalized points of the orbit (`range_orbitMap_eq`);
* takes the closed disc onto the closure of the orbit
  (`image_closedBall_eq_closure_range_orbitMap`);
* on the boundary circle `‖u‖ = 1`, with `2θ = arg u`, gives the directional profile
  `p_u(E) = ν_θ(E)/ν_θ(G)` and `|W_u(γ)| = |Re(e^{-iθ} Z(γ))|/ν_θ(G)`
  (`framePoint_fst_of_norm_eq_one`, `norm_framePoint_snd_of_norm_eq_one`);
* for countable `Λ`, off a countable subset of the boundary circle (the `u` for which `R_u` kills
  a nonzero charge, `countable_setOf_frameRoot_charge_eq_zero`) every nonzero object has positive
  limiting mass `p_u(E) > 0` (`exists_countable_framePoint_pos`), since a nonzero object has a
  semistable factor of nonzero charge (`massBy_pos`).

The bound on masses along the orbit is a hypothesis of the theorems which need it: it is the
comparison of masses with those of a split generator, which this library does not prove.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated Set Topology Metric
open CategoryTheory.Triangulated.WeakStabilityCondition.StabilityCondition.GroupAction

universe u v u'

namespace Complex

/-- The seminorm `z ↦ ‖R_u z‖`. -/
def frameSeminorm (u : ℂ) : Seminorm ℝ ℂ := (normSeminorm ℝ ℂ).comp (frameRoot u)

@[simp]
lemma frameSeminorm_apply (u z : ℂ) : frameSeminorm u z = ‖frameRoot u z‖ := rfl

/-- On the boundary circle the frame seminorm is the directional seminorm of angle `arg u / 2`. -/
lemma frameSeminorm_of_norm_eq_one {u : ℂ} (hu : ‖u‖ = 1) :
    frameSeminorm u = directionalSeminorm (arg u / 2) := by
  ext z
  rw [frameSeminorm_apply, norm_frameRoot_of_norm_eq_one hu, directionalSeminorm_apply]

end Complex

/-- `actC T` in co-ordinates. -/
lemma actC_eq_mk (T : Matrix.GLPos (Fin 2) ℝ) (z : ℂ) :
    actC T z =
      ⟨toMat T 0 0 * z.re + toMat T 0 1 * z.im, toMat T 1 0 * z.re + toMat T 1 1 * z.im⟩ := by
  apply cplxCoord.injective
  rw [actC_apply, LinearEquiv.apply_symm_apply, cplxCoord_apply, cplxCoord_apply]
  ext i
  fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- The determinant of the real linear map `actC T` is that of `T`, which is positive. -/
lemma actC_det_pos (T : Matrix.GLPos (Fin 2) ℝ) :
    0 < (actC T 1).re * (actC T Complex.I).im - (actC T 1).im * (actC T Complex.I).re := by
  have hT := (Matrix.mem_glpos _).1 T.2
  rw [Matrix.GeneralLinearGroup.val_det_apply, Matrix.det_fin_two] at hT
  rw [actC_eq_mk, actC_eq_mk]
  simp only [toMat] at hT ⊢
  simp only [Complex.one_re, Complex.one_im, Complex.I_re, Complex.I_im, mul_one, mul_zero,
    add_zero, zero_add]
  linarith

/-- Every real linear map of `ℂ` of positive determinant is `actC T` for a matrix `T` of
positive determinant. -/
lemma exists_actC_eq (L : ℂ →ₗ[ℝ] ℂ)
    (hL : 0 < (L 1).re * (L Complex.I).im - (L 1).im * (L Complex.I).re) :
    ∃ T : Matrix.GLPos (Fin 2) ℝ, ∀ z, actC T z = L z := by
  set M : Matrix (Fin 2) (Fin 2) ℝ := !![(L 1).re, (L Complex.I).re; (L 1).im, (L Complex.I).im]
  have hM : 0 < M.det := by
    rw [Matrix.det_fin_two_of]
    linarith
  set T : Matrix.GLPos (Fin 2) ℝ :=
    ⟨Matrix.GeneralLinearGroup.mkOfDetNeZero M hM.ne', (Matrix.mem_glpos _).2 hM⟩
  have hTM : toMat T = M := rfl
  refine ⟨T, fun z => ?_⟩
  have hz : L z = z.re • L 1 + z.im • L Complex.I := by
    conv_lhs => rw [← Complex.re_add_im z]
    rw [show (z.re : ℂ) + z.im * Complex.I = z.re • (1 : ℂ) + z.im • Complex.I by
      simp [Complex.real_smul], map_add, map_smul, map_smul]
  rw [hz, actC_eq_mk, hTM]
  apply Complex.ext <;> simp [M] <;> ring

namespace CategoryTheory.Triangulated

variable {C : Type u} [Category.{v} C] [HasZeroObject C] [HasShift C ℤ]
  [Preadditive C] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]
variable {Λ : Type u'} [AddCommGroup Λ] {v : K₀ C →+ Λ}

namespace PreStabilityCondition.WithClassMap

variable (σ : WithClassMap C v)

/-! ### The masses `M_u` -/

/-- **The mass after a change of frame**: `M_u(E) = Σ_j ‖R_u Z(F_j)‖` over the semistable factors
`F_j` of `E`. For `‖u‖ < 1` it is a mass on the orbit of `σ`, up to scale; for `‖u‖ = 1` it is
a directional profile. -/
def frameMass (u : ℂ) (E : C) : ℝ := σ.massBy (Complex.frameSeminorm u) E

lemma frameMass_nonneg (u : ℂ) (E : C) : 0 ≤ σ.frameMass u E := σ.massBy_nonneg _ E

/-- `u ↦ M_u(E)` is continuous. -/
theorem continuous_frameMass (E : C) : Continuous fun u => σ.frameMass u E := by
  obtain ⟨F⟩ := σ.slicing.hn_exists E
  simp only [frameMass, σ.massBy_eq_sum _ F, Complex.frameSeminorm_apply]
  exact continuous_finsetSum _ fun i _ =>
    (Complex.continuous_frameRoot.comp (continuous_id.prodMk continuous_const)).norm

/-- On the boundary circle, `M_u` is the directional profile of angle `arg u / 2`. -/
theorem frameMass_of_norm_eq_one {u : ℂ} (hu : ‖u‖ = 1) (E : C) :
    σ.frameMass u E = σ.directional (Complex.arg u / 2) E := by
  rw [frameMass, Complex.frameSeminorm_of_norm_eq_one hu, directional]

/-- `‖R_u Z(E)‖ ≤ M_u(E)`. -/
lemma norm_frameRoot_charge_le (u : ℂ) (E : C) :
    ‖Complex.frameRoot u (σ.charge E)‖ ≤ σ.frameMass u E :=
  σ.seminorm_charge_le_massBy _ E

/-! ### The normalized point -/

/-- The point `(p, W)` of a prestability condition normalized by the mass of `G`: the masses
`m(E)/m(G)` and the charge `Z/m(G)`. -/
def periodPoint (G : C) : (C → ℝ) × (Λ → ℂ) :=
  (fun E => σ.mass E / σ.mass G, fun γ => σ.Z γ / (σ.mass G : ℂ))

/-- The point `(p_u, W_u)`: the masses `M_u(E)/M_u(G)` and the charge `R_u ∘ Z / M_u(G)`. -/
def framePoint (G : C) (u : ℂ) : (C → ℝ) × (Λ → ℂ) :=
  (fun E => σ.frameMass u E / σ.frameMass u G,
    fun γ => Complex.frameRoot u (σ.Z γ) / (σ.frameMass u G : ℂ))

/-- **On the boundary circle** the masses of the frame point are the normalized directional
profile of angle `θ = arg u / 2`. -/
theorem framePoint_fst_of_norm_eq_one (G : C) {u : ℂ} (hu : ‖u‖ = 1) (E : C) :
    (σ.framePoint G u).1 E =
      σ.directional (Complex.arg u / 2) E / σ.directional (Complex.arg u / 2) G := by
  simp only [framePoint, σ.frameMass_of_norm_eq_one hu]

/-- **On the boundary circle** `|W_u(γ)| = |Re(e^{-iθ} Z(γ))| / ν_θ(G)`, `θ = arg u / 2`. -/
theorem norm_framePoint_snd_of_norm_eq_one (G : C) {u : ℂ} (hu : ‖u‖ = 1) (γ : Λ) :
    ‖(σ.framePoint G u).2 γ‖ =
      |(Complex.exp (-((Complex.arg u / 2 : ℝ) * Complex.I)) * σ.Z γ).re| /
        σ.directional (Complex.arg u / 2) G := by
  simp only [framePoint, norm_div, Complex.norm_frameRoot_of_norm_eq_one hu, Complex.norm_real,
    σ.frameMass_of_norm_eq_one hu,
    Real.norm_of_nonneg (σ.massBy_nonneg _ G), directional]

end PreStabilityCondition.WithClassMap

namespace StabilityCondition.WithClassMap

variable [IsTriangulated C] (σ : StabilityCondition.WithClassMap C v)

/-- **The action of `G̃L⁺₂(ℝ)` on masses.** An element `x` keeps the HN filtrations and moves the
charge by its matrix, so the mass of `x • σ` for `p` is that of `σ` for `p ∘ x`. -/
theorem massBy_smul_gltilde (x : GLTilde) (p : Seminorm ℝ ℂ) (E : C) :
    (x • σ).toWithClassMap.massBy p E = σ.toWithClassMap.massBy (p.comp (actC x.mat)) E := by
  obtain ⟨F⟩ := σ.slicing.hn_exists E
  let F' : HNFiltration C (x • σ).slicing.P E :=
    { toPostnikovTower := F.toPostnikovTower
      φ := fun j ↦ x.shift.toOrderIso (F.φ j)
      hφ := fun _ _ h ↦ x.shift.toOrderIso.lt_iff_lt.mpr (F.hφ h)
      semistable := fun j ↦ by
        show σ.slicing.P (x.shift⁻¹.toOrderIso (x.shift.toOrderIso (F.φ j))) _
        rw [NormalizedShift.inv_apply, OrderIso.symm_apply_apply]
        exact F.semistable j }
  rw [(x • σ).toWithClassMap.massBy_eq_sum p F', σ.toWithClassMap.massBy_eq_sum _ F]
  rfl

theorem mass_smul_gltilde (x : GLTilde) (E : C) :
    (x • σ).toWithClassMap.mass E =
      σ.toWithClassMap.massBy ((normSeminorm ℝ ℂ).comp (actC x.mat)) E := by
  rw [← PreStabilityCondition.WithClassMap.massBy_normSeminorm, massBy_smul_gltilde]

/-- **Every point of the orbit is a frame point up to rotation and scale.** For `x ∈ G̃L⁺₂(ℝ)`
there are `‖u‖ < 1` and `κ ≠ 0` with `x = κ R_u` on `ℂ`, so `Z_{x•σ} = κ R_u Z_σ` and
`m_{x•σ} = ‖κ‖ M_u`. -/
theorem exists_frame_of_gltilde (x : GLTilde) :
    ∃ u : ℂ, ‖u‖ < 1 ∧ ∃ κ : ℂ, κ ≠ 0 ∧ (∀ w, actC x.mat w = κ * Complex.frameRoot u w) ∧
      (∀ γ, (x • σ).Z γ = κ * Complex.frameRoot u (σ.Z γ)) ∧
      ∀ E, (x • σ).toWithClassMap.mass E = ‖κ‖ * σ.toWithClassMap.frameMass u E := by
  obtain ⟨u, hu, κ, hκ, hL⟩ :=
    Complex.exists_linearMap_eq_mul_frameRoot (actC x.mat) (actC_det_pos x.mat)
  refine ⟨u, hu, κ, hκ, hL, fun γ => hL _, fun E => ?_⟩
  obtain ⟨F⟩ := σ.slicing.hn_exists E
  rw [mass_smul_gltilde, σ.toWithClassMap.massBy_eq_sum _ F,
    PreStabilityCondition.WithClassMap.frameMass, σ.toWithClassMap.massBy_eq_sum _ F,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Seminorm.comp_apply, coe_normSeminorm, Complex.frameSeminorm_apply, hL, norm_mul]

/-- **Every frame point inside the disc lies on the orbit.** For `‖u‖ < 1` there is
`x ∈ G̃L⁺₂(ℝ)` with `Z_{x•σ} = R_u Z_σ`, so `m_{x•σ} = M_u`. -/
theorem exists_gltilde_of_frame {u : ℂ} (hu : ‖u‖ < 1) :
    ∃ x : GLTilde, (∀ w, actC x.mat w = Complex.frameRoot u w) ∧
      (∀ γ, (x • σ).Z γ = Complex.frameRoot u (σ.Z γ)) ∧
      ∀ E, (x • σ).toWithClassMap.mass E = σ.toWithClassMap.frameMass u E := by
  obtain ⟨T, hT⟩ := exists_actC_eq (Complex.frameRoot u) (Complex.frameRoot_det_pos hu)
  obtain ⟨x, rfl⟩ := toMatHom_surjective T
  refine ⟨x, hT, fun γ => hT _, fun E => ?_⟩
  rw [mass_smul_gltilde]
  congr 1
  ext z
  exact congrArg norm (hT z)

variable {σ}
variable {G : C} (hspan : Submodule.span ℝ (range σ.charge) = ⊤)
  (hmass : ∀ E, ∃ c : ℝ, ∀ x : GLTilde,
    (x • σ).toWithClassMap.mass E ≤ c * (x • σ).toWithClassMap.mass G)

include hmass in
/-- The bound on masses passes to the closed disc. -/
theorem frameMass_le (E : C) : ∃ c : ℝ, ∀ u ∈ closedBall (0 : ℂ) 1,
    σ.toWithClassMap.frameMass u E ≤ c * σ.toWithClassMap.frameMass u G := by
  obtain ⟨c, hc⟩ := hmass E
  refine ⟨c, ?_⟩
  have hcl : IsClosed {u : ℂ | σ.toWithClassMap.frameMass u E ≤
      c * σ.toWithClassMap.frameMass u G} :=
    isClosed_le (σ.toWithClassMap.continuous_frameMass E)
      (continuous_const.mul (σ.toWithClassMap.continuous_frameMass G))
  rw [← closure_ball (0 : ℂ) one_ne_zero]
  refine closure_minimal (fun u hu => ?_) hcl
  rw [mem_ball_zero_iff] at hu
  obtain ⟨x, -, -, hx⟩ := exists_gltilde_of_frame σ hu
  have := hc x
  rwa [hx, hx] at this

include hspan hmass in
/-- **`M_u(G) > 0` on the closed disc.** -/
theorem frameMass_pos {u : ℂ} (hu : u ∈ closedBall (0 : ℂ) 1) :
    0 < σ.toWithClassMap.frameMass u G := by
  have hu1 : ‖u‖ ≤ 1 := mem_closedBall_zero_iff.1 hu
  -- some object has `R_u Z(E) ≠ 0`
  obtain ⟨E, hE⟩ : ∃ E, Complex.frameRoot u (σ.charge E) ≠ 0 := by
    by_contra! h
    have h0 : Complex.frameRoot u = 0 :=
      LinearMap.ext_on hspan (by rintro _ ⟨E, rfl⟩; exact h E)
    have h1 := Complex.norm_frameRoot_sq hu1 1
    have h2 := Complex.norm_frameRoot_sq hu1 Complex.I
    rw [h0, LinearMap.zero_apply, norm_zero] at h1 h2
    simp only [norm_one, one_pow, Complex.norm_I, Complex.I_sq, mul_neg, mul_one,
      Complex.neg_re] at h1 h2
    linarith
  obtain ⟨c, hc⟩ := frameMass_le hmass E
  have hlt : 0 < σ.toWithClassMap.frameMass u E :=
    (norm_pos_iff.2 hE).trans_le (σ.toWithClassMap.norm_frameRoot_charge_le u E)
  have hG := σ.toWithClassMap.frameMass_nonneg u G
  rcases hG.lt_or_eq with hG | hG
  · exact hG
  · have := hc u hu
    rw [← hG, mul_zero] at this
    linarith

/-! ### The disc -/

variable {Y : Type*} [TopologicalSpace Y] (q : (Λ → ℂ) → Y)

/-- The frame map `u ↦ (p_u, q W_u)`. -/
def frameMap (u : ℂ) : (C → ℝ) × Y :=
  ((σ.toWithClassMap.framePoint G u).1, q (σ.toWithClassMap.framePoint G u).2)

/-- The orbit map `x ↦ (p, q W)` at `x • σ`. -/
def orbitMap (x : GLTilde) : (C → ℝ) × Y :=
  (((x • σ).toWithClassMap.periodPoint G).1, q ((x • σ).toWithClassMap.periodPoint G).2)

include hspan hmass in
theorem continuousOn_frameMap (hq : Continuous q) :
    ContinuousOn (frameMap (G := G) (σ := σ) q) (closedBall 0 1) := by
  have hpos := fun u (hu : u ∈ closedBall (0 : ℂ) 1) => (frameMass_pos hspan hmass hu).ne'
  refine ContinuousOn.prodMk (continuousOn_pi.2 fun E => ?_) (hq.comp_continuousOn
    (continuousOn_pi.2 fun γ => ?_))
  · exact (σ.toWithClassMap.continuous_frameMass E).continuousOn.div
      (σ.toWithClassMap.continuous_frameMass G).continuousOn hpos
  · exact ((Complex.continuous_frameRoot.comp
      (continuous_id.prodMk continuous_const)).continuousOn).div
      (Complex.continuous_ofReal.comp (σ.toWithClassMap.continuous_frameMass G)).continuousOn
      fun u hu => Complex.ofReal_ne_zero.2 (hpos u hu)

omit [TopologicalSpace Y] in
include hspan hmass in
/-- **The frame map is injective on the closed disc** when `q` remembers `|W|`. -/
theorem injOn_frameMap (hsep : ∀ W W', q W = q W' → ∀ γ, ‖W γ‖ = ‖W' γ‖) :
    InjOn (frameMap (G := G) (σ := σ) q) (closedBall 0 1) := by
  intro u hu u' hu' h
  have h2 := congrArg _root_.Prod.snd h
  simp only [frameMap] at h2
  have hW := hsep _ _ h2
  have hm := frameMass_pos hspan hmass hu
  have hm' := frameMass_pos hspan hmass hu'
  have hspanZ : Submodule.span ℝ (range σ.Z) = ⊤ := by
    refine eq_top_iff.2 (hspan ▸ Submodule.span_mono ?_)
    rintro _ ⟨E, rfl⟩
    exact ⟨_, rfl⟩
  refine (Complex.eq_of_norm_frameRoot_div_eq (mem_closedBall_zero_iff.1 hu)
    (mem_closedBall_zero_iff.1 hu') hm hm' hspanZ ?_ ?_).1
  · rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩
    exact ⟨a + b, map_add _ _ _⟩
  · rintro _ ⟨γ, rfl⟩
    have := hW γ
    simp only [PreStabilityCondition.WithClassMap.framePoint, norm_div,
      Complex.norm_real, Real.norm_of_nonneg hm.le, Real.norm_of_nonneg hm'.le] at this
    exact this

include hspan hmass in
/-- **The closed disc embeds**: `u ↦ (p_u, q W_u)` is a closed embedding of the closed unit disc
into `(C → ℝ) × Y`. -/
theorem isClosedEmbedding_frameMap [T2Space Y] (hq : Continuous q)
    (hsep : ∀ W W', q W = q W' → ∀ γ, ‖W γ‖ = ‖W' γ‖) :
    IsClosedEmbedding ((closedBall (0 : ℂ) 1).domRestrict (frameMap (G := G) (σ := σ) q)) := by
  have : CompactSpace (closedBall (0 : ℂ) 1) :=
    isCompact_iff_compactSpace.1 (isCompact_closedBall 0 1)
  exact Continuous.isClosedEmbedding
    ((continuousOn_frameMap hspan hmass q hq).domRestrict)
    ((injOn_frameMap hspan hmass q hsep).injective)

omit [TopologicalSpace Y] in
/-- A point of the orbit with `Z_{x•σ} = κ R_u Z_σ` and `m_{x•σ} = ‖κ‖ M_u` has the normalized
point of `u`, when `q` forgets rotations. -/
theorem orbitMap_eq_frameMap (hrot : ∀ l : ℂ, ‖l‖ = 1 → ∀ W, q (fun γ => l * W γ) = q W)
    {x : GLTilde} {u κ : ℂ} (hκ : κ ≠ 0)
    (hZ : ∀ γ, (x • σ).Z γ = κ * Complex.frameRoot u (σ.Z γ))
    (hM : ∀ E, (x • σ).toWithClassMap.mass E = ‖κ‖ * σ.toWithClassMap.frameMass u E) :
    orbitMap (G := G) (σ := σ) q x = frameMap (G := G) (σ := σ) q u := by
  have hκ' : (‖κ‖ : ℝ) ≠ 0 := norm_ne_zero_iff.2 hκ
  simp only [frameMap, orbitMap, PreStabilityCondition.WithClassMap.periodPoint,
    PreStabilityCondition.WithClassMap.framePoint, hM, hZ]
  have hl : ‖κ / (‖κ‖ : ℂ)‖ = 1 := by
    rw [norm_div, Complex.norm_real, norm_norm, div_self hκ']
  refine _root_.Prod.ext (funext fun E => mul_div_mul_left _ _ hκ') ?_
  dsimp only
  symm
  rw [← hrot _ hl]
  congr 1
  funext γ
  have hκ'' : ((‖κ‖ : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hκ'
  push_cast
  field_simp

omit [TopologicalSpace Y] in
/-- **The open disc is the orbit**: the normalized points of `x • σ`, `x ∈ G̃L⁺₂(ℝ)`, are the
frame points of the open disc, when `q` forgets rotations. -/
theorem range_orbitMap_eq (hrot : ∀ l : ℂ, ‖l‖ = 1 → ∀ W, q (fun γ => l * W γ) = q W) :
    range (orbitMap (G := G) (σ := σ) q) = frameMap (G := G) (σ := σ) q '' ball 0 1 := by
  ext y
  constructor
  · rintro ⟨x, rfl⟩
    obtain ⟨u, hu, κ, hκ, -, hZ, hM⟩ := exists_frame_of_gltilde σ x
    exact ⟨u, mem_ball_zero_iff.2 hu, (orbitMap_eq_frameMap q hrot hκ hZ hM).symm⟩
  · rintro ⟨u, hu, rfl⟩
    obtain ⟨x, -, hZ, hM⟩ := exists_gltilde_of_frame σ (mem_ball_zero_iff.1 hu)
    refine ⟨x, ?_⟩
    simp only [frameMap, orbitMap, PreStabilityCondition.WithClassMap.periodPoint,
      PreStabilityCondition.WithClassMap.framePoint, hM, hZ]

include hspan hmass in
/-- **The closed disc is the closure of the orbit**: the image of the closed disc is the closure
of the image of the open disc. -/
theorem image_closedBall_eq_closure [T2Space Y] (hq : Continuous q) :
    frameMap (G := G) (σ := σ) q '' closedBall 0 1 =
      closure (frameMap (G := G) (σ := σ) q '' ball 0 1) := by
  have hc := continuousOn_frameMap hspan hmass q hq
  refine le_antisymm ?_ (closure_minimal (image_mono ball_subset_closedBall)
    ((isCompact_closedBall 0 1).image_of_continuousOn hc).isClosed)
  rw [← closure_ball (0 : ℂ) one_ne_zero] at hc ⊢
  exact hc.image_closure

include hspan hmass in
/-- **The closure of the orbit is the closed disc**: the image of the closed disc under the
frame map is the closure of the set of normalized points of the orbit. -/
theorem image_closedBall_eq_closure_range_orbitMap [T2Space Y] (hq : Continuous q)
    (hrot : ∀ l : ℂ, ‖l‖ = 1 → ∀ W, q (fun γ => l * W γ) = q W) :
    frameMap (G := G) (σ := σ) q '' closedBall 0 1 =
      closure (range (orbitMap (G := G) (σ := σ) q)) := by
  rw [range_orbitMap_eq q hrot, image_closedBall_eq_closure hspan hmass q hq]

include hspan hmass in
/-- The frame map with the absolute values `|W(γ)|` as the charge co-ordinate, which forget
rotations, is a closed embedding of the closed disc. -/
theorem isClosedEmbedding_frameMap_norm :
    IsClosedEmbedding ((closedBall (0 : ℂ) 1).domRestrict
      (frameMap (G := G) (σ := σ) fun W γ => ‖W γ‖)) :=
  isClosedEmbedding_frameMap hspan hmass _ (continuous_pi fun γ => (continuous_apply γ).norm)
    fun _ _ h γ => congrFun h γ

/-! ### Positive limiting masses off a countable set -/

omit [IsTriangulated C] in
/-- **A mass for a seminorm positive on the nonzero charges is positive on nonzero objects**: a
nonzero object has a nonzero semistable factor, whose charge is nonzero. -/
theorem massBy_pos {p : Seminorm ℝ ℂ} (hp : ∀ γ : Λ, σ.Z γ ≠ 0 → 0 < p (σ.Z γ)) {E : C}
    (hE : ¬IsZero E) : 0 < σ.toWithClassMap.massBy p E := by
  obtain ⟨F⟩ := σ.slicing.hn_exists E
  obtain ⟨i, hi⟩ := F.exists_nonzero_factor C hE
  have hZ : σ.charge (F.factor i) ≠ 0 := by
    obtain ⟨m, hm, hZ⟩ := σ.compat (F.φ i) (F.factor i) (F.semistable i) hi
    rw [hZ]
    exact mul_ne_zero (Complex.ofReal_ne_zero.2 hm.ne') (Complex.exp_ne_zero _)
  rw [σ.toWithClassMap.massBy_eq_sum p F]
  exact (hp _ hZ).trans_le
    (Finset.single_le_sum (f := fun j => p (σ.charge (F.factor j)))
      (fun j _ => apply_nonneg p _) (Finset.mem_univ i))

omit [IsTriangulated C] in
/-- **The boundary points which kill a nonzero charge are countable.** For countable `Λ`, the
`u` with `‖u‖ = 1` and `R_u Z(γ) = 0` for some `Z(γ) ≠ 0` form a countable set: with `2θ = arg u`,
these are the unit linear forms `Re(e^{-iθ} ·)` whose kernel contains a nonzero charge. -/
theorem countable_setOf_frameRoot_charge_eq_zero [Countable Λ] :
    {u : ℂ | ‖u‖ = 1 ∧ ∃ γ : Λ, σ.Z γ ≠ 0 ∧ Complex.frameRoot u (σ.Z γ) = 0}.Countable :=
  (Complex.countable_setOf_frameRoot_eq_zero (countable_range σ.Z)).mono <| by
    rintro u ⟨hu, γ, hγ, h⟩
    exact ⟨hu, _, ⟨γ, rfl⟩, hγ, h⟩

omit [IsTriangulated C] in
/-- **Off the countable set every nonzero object has positive mass `M_u`**: if `R_u` kills no
nonzero charge then `M_u(E) > 0` for every nonzero `E`. -/
theorem frameMass_pos_of_not_mem {u : ℂ}
    (hu : u ∉ {u : ℂ | ‖u‖ = 1 ∧ ∃ γ : Λ, σ.Z γ ≠ 0 ∧ Complex.frameRoot u (σ.Z γ) = 0})
    (hu1 : ‖u‖ = 1) {E : C} (hE : ¬IsZero E) : 0 < σ.toWithClassMap.frameMass u E :=
  σ.massBy_pos (fun γ hγ => norm_pos_iff.2 fun h => hu ⟨hu1, γ, hγ, h⟩) hE

include hspan hmass in
/-- **The limiting masses of all nonzero objects are positive at all but countably many points of
the boundary circle.** For countable `Λ` there is a countable set `S` such that, for `‖u‖ = 1`
outside `S`, every nonzero object `E` has `p_u(E) = M_u(E)/M_u(G) > 0`, although `N_{W_u}`
vanishes on a hyperplane on a component of K3 type
(`StabilityCondition.WithClassMap.frameNormMap_snd_of_norm_eq_one`). Here `p_u(E)` is the limit
of the normalized masses `m(E)/m(G)` along the orbit, by `image_closedBall_eq_closure`. -/
theorem exists_countable_framePoint_pos [Countable Λ] :
    ∃ S : Set ℂ, S.Countable ∧ ∀ u : ℂ, ‖u‖ = 1 → u ∉ S →
      ∀ E : C, ¬IsZero E → 0 < (σ.toWithClassMap.framePoint G u).1 E :=
  ⟨_, σ.countable_setOf_frameRoot_charge_eq_zero, fun _ hu1 hu _ hE =>
    div_pos (σ.frameMass_pos_of_not_mem hu hu1 hE)
      (frameMass_pos hspan hmass (mem_closedBall_zero_iff.2 hu1.le))⟩

end StabilityCondition.WithClassMap

end CategoryTheory.Triangulated
