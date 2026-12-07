/-
Copyright (c) 2026 Chris Dare. All rights reserved.
Released under the MIT license.
-/
import K3Twists.CategoryTheory.Triangulated.SphericalTwist.Functor
import K3Twists.CategoryTheory.Triangulated.StabilityCondition.Weak.Foundation.Slicing.ShortStep
import K3Twists.Topology.Covering.HalfTurn
import Mathlib.Topology.Algebra.ConstMulAction

/-!
# The local hypotheses at a root hyperplane, and the twist as a half-turn

Let `C` be a `k`-linear triangulated category, `v : K₀(C) → Λ` a class map and `B` a symmetric
bilinear form on `Λ` which is minus the Euler form along `v`. For a `2`-spherical object `S` of
class `δ = v[S]` and a charge `W` with `W(δ) = 0`, the **normal disc** of the root hyperplane
`δ^⊥` at `W` is the family of charges

  `Z_z(y) = W(y) - (z/2) B(δ, y)`,   `z ∈ ℂ`,

so that `Z_z(δ) = z`. The twist `T_S` acts on charges by the reflection in `δ`, and on the normal
disc by `z ↦ -z` (`discCharge_reflect`).

The **local hypotheses** (`LocalHypotheses`) at `W` are: a radius `ρ > 0`; a connected component
`V` of the set of stability conditions whose charge is `Z_z` for some `0 < |z| ≤ ρ`; a support
bound `‖u‖ ≤ K |Z_z(u)|` for `|z| ≤ ρ` and every class `u ≠ ±δ` of an object stable at a point of
`V`, with `ρ K` below the least norm of a nonzero class; and an **incoming lift**, a path
`t ↦ σ_t` in `V` for `-ρ ≤ t < 0` with charge `Z_t` on which `S` is stable of phase one.

On `V` the charge of `S` is a co-ordinate `z = Z(δ)` with values in the punctured disc
`0 < |z| ≤ ρ` (`LocalHypotheses.coord`). The **half-turn** (`LocalHypotheses.HalfTurn`) asserts
that this co-ordinate is a covering map and that, for all small `r > 0`, the lift from the point
`σ_{-r}` of the incoming lift of the counterclockwise semicircle `t ↦ -r e^{iπt}` from `-r` to
`r` ends at `T_S σ_{-r}`, and the lift of the clockwise semicircle `t ↦ -r e^{-iπt}` ends at
`T_S⁻¹ σ_{-r}`.

## Main results

From the half-turn:

* `LocalHypotheses.HalfTurn.mapsTo_component`, `mapsTo_component_inv`: `T_S` and `T_S⁻¹` map `V`
  to itself.
* `LocalHypotheses.HalfTurn.mapsTo_connectedComponent`, `mk_smul_base`: `T_S` preserves the
  connected component of the space of stability conditions which contains `V`, so it fixes the
  label of that component for the action of autoequivalences on connected components.
* `LocalHypotheses.HalfTurn.liftCircle_apply_one`: **a full turn is the square of the twist.** For
  small `r`, the lift from `σ_{-r}` of the counterclockwise circle (`circle`: the semicircle
  followed by its image under `z ↦ -z`) ends at `T_S² σ_{-r}`, and the lift of the clockwise
  circle ends at `T_S⁻² σ_{-r}`.

The topology of the space of stability conditions is a parameter, with the action of
autoequivalences continuous where it is used: the theorems hold for Bridgeland's topology, and the
modules of `DerivedAlgGeo` which construct it do not yet build with this library's toolchain.

## Implementation notes

The twist functor is `SphericalTwist.TwistFunctor`, in which the autoequivalence of
Seidel–Thomas is a field. The half-turn itself, and the covering of the punctured disc by `V`
which its proof uses, are fields of `LocalHypotheses.HalfTurn`: neither library yet identifies the
endpoint of a lifted path of charges with the image of a stability condition under a twist.
Everything else here is proved.

## Tags

spherical twist, half-turn, root hyperplane, normal disc, covering map, stability condition
-/

noncomputable section

open Set Function CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open CategoryTheory.Triangulated.WeakStabilityCondition.StabilityCondition.GroupAction
open CategoryTheory.Triangulated.SphericalTwist

universe w v u u'

namespace CategoryTheory.Triangulated.RootHyperplane

/-! ### The normal disc of a root -/

section Disc

variable {Λ : Type u'} [AddCommGroup Λ] (B : LinearMap.BilinForm ℤ Λ) (W : Λ →+ ℂ) (δ : Λ)

/-- The charge `Z_z(y) = W(y) - (z/2) B(δ, y)` of the **normal disc** of the root `δ` at `W`. -/
def discCharge (z : ℂ) : Λ →+ ℂ where
  toFun y := W y - z / 2 * (B δ y : ℂ)
  map_zero' := by simp
  map_add' x y := by simp only [map_add, Int.cast_add]; ring

@[simp]
theorem discCharge_apply (z : ℂ) (y : Λ) : discCharge B W δ z y = W y - z / 2 * (B δ y : ℂ) :=
  rfl

variable {B W δ}

/-- On the normal disc the charge of the root is the co-ordinate: `Z_z(δ) = z`. -/
theorem discCharge_root (hW : W δ = 0) (hδ : B δ δ = -2) (z : ℂ) : discCharge B W δ z δ = z := by
  simp only [discCharge_apply, hW, hδ]
  push_cast
  ring

/-- **The reflection in the root acts on the normal disc by `z ↦ -z`**:
`Z_z(ρ_δ y) = Z_{-z}(y)` with `ρ_δ(y) = y + B(y, δ) δ`. -/
theorem discCharge_reflect (hB : ∀ x y, B x y = B y x) (hW : W δ = 0) (hδ : B δ δ = -2) (z : ℂ)
    (y : Λ) : discCharge B W δ z (BilinearForm.reflect B δ y) = discCharge B W δ (-z) y := by
  simp only [discCharge_apply, BilinearForm.reflect_apply, map_add, map_zsmul, hW, hδ, hB y δ]
  push_cast
  ring

/-- The punctured disc `0 < |z| ≤ ρ`. -/
def puncturedDisc (ρ : ℝ) : Set ℂ := {z | 0 < ‖z‖ ∧ ‖z‖ ≤ ρ}

theorem neg_mem_puncturedDisc {ρ : ℝ} {z : ℂ} (hz : z ∈ puncturedDisc ρ) :
    -z ∈ puncturedDisc ρ := by
  simpa [puncturedDisc] using hz

/-- The involution `z ↦ -z` of the punctured disc. -/
def negDisc (ρ : ℝ) : C(puncturedDisc ρ, puncturedDisc ρ) where
  toFun z := ⟨-z, neg_mem_puncturedDisc z.2⟩
  continuous_toFun := (continuous_subtype_val.neg).subtype_mk _

@[simp]
theorem coe_negDisc_apply (ρ : ℝ) (z : puncturedDisc ρ) : (negDisc ρ z : ℂ) = -z := rfl

theorem negDisc_negDisc (ρ : ℝ) (z : puncturedDisc ρ) : negDisc ρ (negDisc ρ z) = z :=
  Subtype.ext (neg_neg _)

theorem mem_puncturedDisc_of_norm {ρ r : ℝ} (hr : 0 < r) (hrρ : r ≤ ρ) {z : ℂ} (hz : ‖z‖ = r) :
    z ∈ puncturedDisc ρ :=
  ⟨hz ▸ hr, hz ▸ hrρ⟩

/-- The point `-r` of the punctured disc. -/
def leftPt {ρ r : ℝ} (hr : 0 < r) (hrρ : r ≤ ρ) : puncturedDisc ρ :=
  ⟨-(r : ℂ), mem_puncturedDisc_of_norm hr hrρ (by simp [abs_of_pos hr])⟩

/-- The point `r` of the punctured disc. -/
def rightPt {ρ r : ℝ} (hr : 0 < r) (hrρ : r ≤ ρ) : puncturedDisc ρ :=
  ⟨(r : ℂ), mem_puncturedDisc_of_norm hr hrρ (by simp [abs_of_pos hr])⟩

theorem negDisc_leftPt {ρ r : ℝ} (hr : 0 < r) (hrρ : r ≤ ρ) :
    negDisc ρ (leftPt hr hrρ) = rightPt hr hrρ :=
  Subtype.ext (by simp [leftPt, rightPt])

theorem negDisc_rightPt {ρ r : ℝ} (hr : 0 < r) (hrρ : r ≤ ρ) :
    negDisc ρ (rightPt hr hrρ) = leftPt hr hrρ :=
  Subtype.ext (by simp [leftPt, rightPt])

/-- The point `-r e^{iπ s t}` (`s = 1` counterclockwise, `s = -1` clockwise). -/
private theorem norm_semicircle (r s : ℝ) (hr : 0 < r) (t : ℝ) :
    ‖-(r : ℂ) * Complex.exp (((Real.pi * s * t : ℝ) : ℂ) * Complex.I)‖ = r := by
  rw [norm_mul, norm_neg, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos hr]

/-- The semicircle `t ↦ -r e^{iπ s t}` from `-r` to `r` in the punctured disc, for `s = ±1`:
counterclockwise for `s = 1`, clockwise for `s = -1`. -/
def semicircle {ρ r : ℝ} (hr : 0 < r) (hrρ : r ≤ ρ) (s : ℝ) (hs : s = 1 ∨ s = -1) :
    Path (leftPt hr hrρ) (rightPt hr hrρ) where
  toFun t := ⟨-(r : ℂ) * Complex.exp (((Real.pi * s * t : ℝ) : ℂ) * Complex.I),
    mem_puncturedDisc_of_norm hr hrρ (norm_semicircle r s hr t)⟩
  continuous_toFun := by
    refine Continuous.subtype_mk ?_ _
    fun_prop
  source' := Subtype.ext (by simp [leftPt])
  target' := by
    have h : Complex.exp (((Real.pi * s : ℝ) : ℂ) * Complex.I) = -1 := by
      rcases hs with rfl | rfl
      · simp
      · simp
    refine Subtype.ext ?_
    show -(r : ℂ) * Complex.exp (((Real.pi * s * ((1 : unitInterval) : ℝ) : ℝ) : ℂ) *
      Complex.I) = r
    rw [Set.Icc.coe_one, mul_one, h]
    ring

/-- The circle from `-r` of direction `s`: the semicircle followed by its image under
`z ↦ -z`. -/
def circle {ρ r : ℝ} (hr : 0 < r) (hrρ : r ≤ ρ) (s : ℝ) (hs : s = 1 ∨ s = -1) :
    Path (leftPt hr hrρ) (leftPt hr hrρ) :=
  (semicircle hr hrρ s hs).trans
    (((semicircle hr hrρ s hs).map (negDisc ρ).continuous).cast (negDisc_leftPt hr hrρ).symm
      (negDisc_rightPt hr hrρ).symm)

end Disc

/-! ### The local hypotheses -/

variable (k : Type w) [Field k] (C : Type u) [Category.{v} C] [Preadditive C] [Linear k C]
  [HasZeroObject C] [HasShift C ℤ] [∀ m : ℤ, (shiftFunctor C m).Additive] [Pretriangulated C]
  [HomFiniteBounded k C] [∀ m : ℤ, (shiftFunctor C m).Linear k] [IsTriangulated C]
variable {Λ : Type u'} [AddCommGroup Λ] (v : K₀ C →+ Λ) (B : LinearMap.BilinForm ℤ Λ)
variable [TopologicalSpace (StabilityCondition.WithClassMap C v)]

/-- The stability conditions whose charge lies on the punctured normal disc `0 < |z| ≤ ρ` of the
root `δ` at `W`. -/
def discSet (W : Λ →+ ℂ) (δ : Λ) (ρ : ℝ) : Set (StabilityCondition.WithClassMap C v) :=
  {σ | ∃ z ∈ puncturedDisc ρ, σ.Z = discCharge B W δ z}

/-- **The local hypotheses at a point `W` of a root hyperplane** for a `2`-spherical object `S`.

Data: the twist functor of `S`; a charge `W` with `W(δ) = 0` for `δ = v[S]`, transverse to the
root hyperplane (the classes `u` with `Im W(u) = 0` are the multiples of `δ`); a norm on classes;
a radius `ρ > 0`; a point `base` of the punctured normal disc, which picks the connected component
`V` of `discSet` containing it.

Conditions: (a) a support bound `‖u‖ ≤ K |Z_z(u)|` for `|z| ≤ ρ` and every class `u ≠ ±δ` of an
object stable at a point of `V`, with `ρ K` below the norm of every nonzero class; (b) the
incoming lift: a continuous path `t ↦ σ_t` in `V`, `-ρ ≤ t < 0`, with charge `Z_t`, on which `S`
is stable of phase one. -/
structure LocalHypotheses (S : C) where
  /-- The twist functor of `S`. -/
  twist : TwistFunctor k C 2 S
  /-- `S` is `2`-spherical. -/
  spherical : IsSphericalObject k 2 S
  /-- The form is symmetric. -/
  symm : ∀ x y, B x y = B y x
  /-- The form is minus the Euler form along `v`. -/
  euler : ∀ x, B (v x) (v (K₀.of C S)) = -chiK₀ k C (K₀.of C S) x
  /-- The point of the root hyperplane. -/
  W : Λ →+ ℂ
  W_root : W (v (K₀.of C S)) = 0
  /-- Transversality: the classes with `Im W(u) = 0` are the multiples of `δ`. -/
  transverse : ∀ u, (W u).im = 0 → ∃ n : ℤ, u = n • v (K₀.of C S)
  /-- A norm on classes. -/
  norm : Λ → ℝ
  /-- The radius of the disc. -/
  ρ : ℝ
  ρ_pos : 0 < ρ
  /-- The point which picks the component `V`. -/
  base : StabilityCondition.WithClassMap C v
  base_mem : base ∈ discSet C v B W (v (K₀.of C S)) ρ
  /-- The support constant. -/
  K : ℝ
  /-- (a) The support bound for the classes `u ≠ ±δ` of the objects stable on `V`. -/
  supportBound : ∀ σ ∈ connectedComponentIn (discSet C v B W (v (K₀.of C S)) ρ) base,
    ∀ (F : C) (φ : ℝ), σ.slicing.IsStable φ F → v (K₀.of C F) ≠ v (K₀.of C S) →
      v (K₀.of C F) ≠ -v (K₀.of C S) → ∀ z : ℂ, ‖z‖ ≤ ρ →
        norm (v (K₀.of C F)) ≤ K * ‖discCharge B W (v (K₀.of C S)) z (v (K₀.of C F))‖
  /-- The radius is below `λ / K`, `λ` the least norm of a nonzero class. -/
  radius_lt : ∀ u : Λ, u ≠ 0 → ρ * K < norm u
  /-- (b) The incoming lift. -/
  incoming : ℝ → StabilityCondition.WithClassMap C v
  incoming_continuousOn : ContinuousOn incoming (Ico (-ρ) 0)
  incoming_mem : ∀ t ∈ Ico (-ρ) 0,
    incoming t ∈ connectedComponentIn (discSet C v B W (v (K₀.of C S)) ρ) base
  incoming_Z : ∀ t ∈ Ico (-ρ) 0, (incoming t).Z = discCharge B W (v (K₀.of C S)) t
  incoming_stable : ∀ t ∈ Ico (-ρ) 0, (incoming t).slicing.IsStable 1 S

namespace LocalHypotheses

variable {k C v B} {S : C} (H : LocalHypotheses k C v B S)

/-- The class `δ = v[S]` of the spherical object. -/
@[nolint unusedArguments]
abbrev δ (_H : LocalHypotheses k C v B S) : Λ := v (K₀.of C S)

/-- The set of stability conditions over the punctured disc. -/
abbrev Q : Set (StabilityCondition.WithClassMap C v) := discSet C v B H.W H.δ H.ρ

/-- The component `V`. -/
abbrev V : Set (StabilityCondition.WithClassMap C v) := connectedComponentIn H.Q H.base

omit [IsTriangulated C] in
theorem root : B H.δ H.δ = -2 :=
  TwistFunctor.apply_self_eq_neg_two H.spherical v B H.euler

/-- The twist `T_S` as an element of the group acting on stability conditions. -/
def T : AutPairQuot v := AutPairQuot.mk (H.twist.toAutPair H.spherical v B H.euler)

theorem T_smul_Z (σ : StabilityCondition.WithClassMap C v) (y : Λ) :
    (H.T • σ).Z y = σ.Z (BilinearForm.reflect B H.δ y) :=
  H.twist.smul_Z H.spherical v B H.euler σ y

theorem T_inv_smul_Z (σ : StabilityCondition.WithClassMap C v) (y : Λ) :
    (H.T⁻¹ • σ).Z y = σ.Z (BilinearForm.reflect B H.δ y) := by
  conv_rhs => rw [← smul_inv_smul H.T σ]
  rw [T_smul_Z, BilinearForm.reflect_reflect B H.δ H.root]

omit [IsTriangulated C] in
/-- On the disc the charge of `S` is the co-ordinate. -/
theorem Z_root_of_mem {σ : StabilityCondition.WithClassMap C v} {z : ℂ}
    (hσ : σ.Z = discCharge B H.W H.δ z) : σ.Z H.δ = z := by
  rw [hσ, discCharge_root H.W_root H.root]

omit [IsTriangulated C] in
theorem Z_root_mem {σ : StabilityCondition.WithClassMap C v} (hσ : σ ∈ H.Q) :
    σ.Z H.δ ∈ puncturedDisc H.ρ := by
  obtain ⟨z, hz, hσz⟩ := hσ
  rwa [H.Z_root_of_mem hσz]

/-- If `σ` lies over `z`, then `T_S σ` and `T_S⁻¹ σ` lie over `-z`. -/
theorem smul_Z_eq {σ : StabilityCondition.WithClassMap C v} {z : ℂ}
    (hσ : σ.Z = discCharge B H.W H.δ z) : (H.T • σ).Z = discCharge B H.W H.δ (-z) := by
  ext y
  rw [T_smul_Z, hσ, discCharge_reflect H.symm H.W_root H.root]

theorem inv_smul_Z_eq {σ : StabilityCondition.WithClassMap C v} {z : ℂ}
    (hσ : σ.Z = discCharge B H.W H.δ z) : (H.T⁻¹ • σ).Z = discCharge B H.W H.δ (-z) := by
  ext y
  rw [T_inv_smul_Z, hσ, discCharge_reflect H.symm H.W_root H.root]

theorem smul_mem_Q {σ : StabilityCondition.WithClassMap C v} (hσ : σ ∈ H.Q) :
    H.T • σ ∈ H.Q := by
  obtain ⟨z, hz, hσz⟩ := hσ
  exact ⟨-z, neg_mem_puncturedDisc hz, H.smul_Z_eq hσz⟩

theorem inv_smul_mem_Q {σ : StabilityCondition.WithClassMap C v} (hσ : σ ∈ H.Q) :
    H.T⁻¹ • σ ∈ H.Q := by
  obtain ⟨z, hz, hσz⟩ := hσ
  exact ⟨-z, neg_mem_puncturedDisc hz, H.inv_smul_Z_eq hσz⟩

/-- **The co-ordinate on `V`**: the charge `z = Z(δ)` of `S`, in the punctured disc. -/
def coord (σ : H.V) : puncturedDisc H.ρ :=
  ⟨σ.1.Z H.δ, H.Z_root_mem (connectedComponentIn_subset _ _ σ.2)⟩

/-- The point `σ_t` of the incoming lift, as a point of `V`. -/
def incomingV {r : ℝ} (hr : 0 < r) (hrρ : r ≤ H.ρ) : H.V :=
  ⟨H.incoming (-r), H.incoming_mem _ ⟨by linarith, by linarith⟩⟩

omit [IsTriangulated C] in
theorem coord_incomingV {r : ℝ} (hr : 0 < r) (hrρ : r ≤ H.ρ) :
    leftPt hr hrρ = H.coord (H.incomingV hr hrρ) :=
  Subtype.ext <| by
    simp only [leftPt, coord, incomingV]
    rw [H.Z_root_of_mem (H.incoming_Z _ ⟨by linarith, by linarith⟩)]
    push_cast; rfl

/-- For a covering `p` of the punctured disc by `V`, the lift from `σ_{-r}` of the semicircle of
direction `s` (`semicircle`). -/
def liftSemicircle (cov : IsCoveringMap H.coord) {r : ℝ} (hr : 0 < r) (hrρ : r ≤ H.ρ) (s : ℝ)
    (hs : s = 1 ∨ s = -1) : C(unitInterval, H.V) :=
  cov.liftPath (semicircle hr hrρ s hs) (H.incomingV hr hrρ)
    ((semicircle hr hrρ s hs).source.trans (H.coord_incomingV hr hrρ))

/-- For a covering `p` of the punctured disc by `V`, the lift from `σ_{-r}` of the circle of
direction `s` (`circle`). -/
def liftCircle (cov : IsCoveringMap H.coord) {r : ℝ} (hr : 0 < r) (hrρ : r ≤ H.ρ) (s : ℝ)
    (hs : s = 1 ∨ s = -1) : C(unitInterval, H.V) :=
  cov.liftPath (circle hr hrρ s hs) (H.incomingV hr hrρ)
    ((circle hr hrρ s hs).source.trans (H.coord_incomingV hr hrρ))

/-- **The half-turn.** The co-ordinate `z = Z(δ)` is a covering map from `V` onto the punctured
disc, and there is `r₀ > 0` such that for `0 < r ≤ r₀` the lift from `σ_{-r}` of the
counterclockwise semicircle from `-r` to `r` ends at `T_S σ_{-r}`, and the lift of the clockwise
semicircle ends at `T_S⁻¹ σ_{-r}`.

The covering is a consequence of Bridgeland's deformation theorem and the support bound; the
endpoints of the two lifts are the theorem that a half-turn about a root hyperplane acts by the
twist functor. -/
structure HalfTurn : Prop where
  /-- The co-ordinate is a covering map of the punctured disc. -/
  covering : IsCoveringMap H.coord
  /-- The two half-turns. -/
  half_turn : ∃ r₀ > 0, ∀ r (hr : 0 < r) (hrρ : r ≤ H.ρ), r ≤ r₀ →
    (H.liftSemicircle covering hr hrρ 1 (.inl rfl) 1 : StabilityCondition.WithClassMap C v) =
        H.T • H.incoming (-r) ∧
      (H.liftSemicircle covering hr hrρ (-1) (.inr rfl) 1 :
        StabilityCondition.WithClassMap C v) = H.T⁻¹ • H.incoming (-r)

theorem coord_smul {σ : StabilityCondition.WithClassMap C v} (hσ : σ ∈ H.Q) :
    (H.T • σ).Z H.δ = -σ.Z H.δ := by
  obtain ⟨z, -, hσz⟩ := hσ
  rw [H.Z_root_of_mem (H.smul_Z_eq hσz), H.Z_root_of_mem hσz]

theorem coord_inv_smul {σ : StabilityCondition.WithClassMap C v} (hσ : σ ∈ H.Q) :
    (H.T⁻¹ • σ).Z H.δ = -σ.Z H.δ := by
  obtain ⟨z, -, hσz⟩ := hσ
  rw [H.Z_root_of_mem (H.inv_smul_Z_eq hσz), H.Z_root_of_mem hσz]

namespace HalfTurn

variable [ContinuousConstSMul (AutPairQuot v) (StabilityCondition.WithClassMap C v)]
variable {H} (hH : H.HalfTurn)
include hH

omit [ContinuousConstSMul (AutPairQuot v) (StabilityCondition.WithClassMap C v)] in
/-- A radius at which both half-turns hold. -/
private theorem exists_radius : ∃ r, ∃ (hr : 0 < r) (hrρ : r ≤ H.ρ),
    (H.liftSemicircle hH.covering hr hrρ 1 (.inl rfl) 1 : StabilityCondition.WithClassMap C v) =
        H.T • H.incoming (-r) ∧
      (H.liftSemicircle hH.covering hr hrρ (-1) (.inr rfl) 1 :
        StabilityCondition.WithClassMap C v) = H.T⁻¹ • H.incoming (-r) := by
  obtain ⟨r₀, hr₀, h⟩ := hH.half_turn
  exact ⟨min r₀ H.ρ, lt_min hr₀ H.ρ_pos, min_le_right _ _, h _ _ _ (min_le_left _ _)⟩

/-- **The twist maps `V` to itself.** -/
theorem mapsTo_component : MapsTo (H.T • ·) H.V H.V := by
  obtain ⟨r, hr, hrρ, h, -⟩ := hH.exists_radius
  refine mapsTo_connectedComponentIn_of_mem (continuous_const_smul H.T)
    (fun x hx ↦ H.smul_mem_Q (connectedComponentIn_subset _ _ hx)) (H.incomingV hr hrρ).2 ?_
  show H.T • H.incoming (-r) ∈ H.V
  rw [← h]
  exact (H.liftSemicircle hH.covering hr hrρ 1 _ 1).2

/-- **The inverse twist maps `V` to itself.** -/
theorem mapsTo_component_inv : MapsTo (H.T⁻¹ • ·) H.V H.V := by
  obtain ⟨r, hr, hrρ, -, h⟩ := hH.exists_radius
  refine mapsTo_connectedComponentIn_of_mem (continuous_const_smul H.T⁻¹)
    (fun x hx ↦ H.inv_smul_mem_Q (connectedComponentIn_subset _ _ hx)) (H.incomingV hr hrρ).2 ?_
  show H.T⁻¹ • H.incoming (-r) ∈ H.V
  rw [← h]
  exact (H.liftSemicircle hH.covering hr hrρ (-1) _ 1).2

/-- **The twist preserves the connected component of the space of stability conditions which
contains `V`.** -/
theorem mapsTo_connectedComponent :
    MapsTo (H.T • ·) (connectedComponent H.base) (connectedComponent H.base) := by
  have hbase : H.base ∈ H.V := mem_connectedComponentIn H.base_mem
  exact mapsTo_connectedComponent_of_mem (continuous_const_smul H.T) mem_connectedComponent
    (isPreconnected_connectedComponentIn.subset_connectedComponent hbase
      (hH.mapsTo_component hbase))

/-- The twist fixes the label of the connected component which contains `V`: it lies in the
stabilizer of that component for the action of autoequivalences on connected components. -/
theorem mk_smul_base :
    ConnectedComponents.mk (H.T • H.base) = ConnectedComponents.mk H.base :=
  ConnectedComponents.coe_eq_coe'.2 (hH.mapsTo_connectedComponent mem_connectedComponent)

/-- `T_S` restricted to `V`. -/
def TV : C(H.V, H.V) where
  toFun x := ⟨H.T • x.1, hH.mapsTo_component x.2⟩
  continuous_toFun := ((continuous_const_smul H.T).comp continuous_subtype_val).subtype_mk _

/-- `T_S⁻¹` restricted to `V`. -/
def TVinv : C(H.V, H.V) where
  toFun x := ⟨H.T⁻¹ • x.1, hH.mapsTo_component_inv x.2⟩
  continuous_toFun := ((continuous_const_smul H.T⁻¹).comp continuous_subtype_val).subtype_mk _

/-- `T_S` lies over `z ↦ -z`. -/
theorem coord_comp_TV : H.coord ∘ hH.TV = negDisc H.ρ ∘ H.coord := by
  ext x
  exact H.coord_smul (connectedComponentIn_subset _ _ x.2)

/-- `T_S⁻¹` lies over `z ↦ -z`. -/
theorem coord_comp_TVinv : H.coord ∘ hH.TVinv = negDisc H.ρ ∘ H.coord := by
  ext x
  exact H.coord_inv_smul (connectedComponentIn_subset _ _ x.2)

/-- **A full turn is the square of the twist.** For all small `r > 0`, the lift from `σ_{-r}` of
the counterclockwise circle (`circle`: the semicircle from `-r` to `r` followed by its image under
`z ↦ -z`) ends at `T_S² σ_{-r}`, and the lift of the clockwise circle ends at `T_S⁻² σ_{-r}`. -/
theorem liftCircle_apply_one : ∃ r₀ > 0, ∀ r (hr : 0 < r) (hrρ : r ≤ H.ρ), r ≤ r₀ →
    (H.liftCircle hH.covering hr hrρ 1 (.inl rfl) 1 : StabilityCondition.WithClassMap C v) =
        H.T • H.T • H.incoming (-r) ∧
      (H.liftCircle hH.covering hr hrρ (-1) (.inr rfl) 1 :
        StabilityCondition.WithClassMap C v) = H.T⁻¹ • H.T⁻¹ • H.incoming (-r) := by
  obtain ⟨r₀, hr₀, h⟩ := hH.half_turn
  refine ⟨r₀, hr₀, fun r hr hrρ hrr₀ ↦ ⟨?_, ?_⟩⟩
  · have := hH.covering.liftPath_trans_map_apply_one hH.TV.continuous (negDisc H.ρ).continuous
      hH.coord_comp_TV (negDisc_leftPt hr hrρ) (negDisc_rightPt hr hrρ)
      (semicircle hr hrρ 1 (.inl rfl)) (H.coord_incomingV hr hrρ)
      (Subtype.ext (h r hr hrρ hrr₀).1)
    exact congrArg Subtype.val this
  · have := hH.covering.liftPath_trans_map_apply_one hH.TVinv.continuous
      (negDisc H.ρ).continuous hH.coord_comp_TVinv (negDisc_leftPt hr hrρ)
      (negDisc_rightPt hr hrρ) (semicircle hr hrρ (-1) (.inr rfl)) (H.coord_incomingV hr hrρ)
      (Subtype.ext (h r hr hrρ hrr₀).2)
    exact congrArg Subtype.val this

end HalfTurn

end LocalHypotheses

end CategoryTheory.Triangulated.RootHyperplane
