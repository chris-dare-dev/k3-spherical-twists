/-
Copyright (c) 2026 Chris Dare. All rights reserved.
Released under the MIT license.
-/
import K3Twists.AlgebraicGeometry.Surface.K3.PicardRankOne.HalfTurnIsometry
import K3Twists.AlgebraicGeometry.Surface.K3.PicardRankOne.SphericalMarking
import K3Twists.Analysis.Complex.UpperHalfPlane.SightDirection
import K3Twists.GroupTheory.FreeGroup.CyclicConjugacy
import K3Twists.Topology.Covering.HalfTurn
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# A half-turn at a marked puncture

The Cayley coordinate centred at a hole conjugates the hyperbolic half-turn to negation.
On a connected lift of a punctured disc, the positive meridian determines the sign of
the lifted angle. In a free deck group with cyclic peripheral stabilizers, each meridian
fixes precisely its own marked puncture among the translates of the chosen punctures.
-/

noncomputable section

namespace AlgebraicGeometry.K3.PicardRankOne

open UpperHalfPlane Complex
open scoped ComplexConjugate

/-- In the disc coordinate at its fixed point, the half-turn is multiplication by `-1`. -/
theorem cayley_halfTurnUHP (h z : ℍ) :
    cayley h (halfTurnUHP h.re (sq_pos_of_pos h.im_pos) z : ℍ) = -cayley h z := by
  let f := halfTurnUHP h.re (sq_pos_of_pos h.im_pos) z
  have hf := sub_conj_ne_zero h (w := (f : ℂ)) f.im_pos.le
  have hz := sub_conj_ne_zero h (w := (z : ℂ)) z.im_pos.le
  change ((f : ℂ) - h) / ((f : ℂ) - conj (h : ℂ)) =
    -(((z : ℂ) - h) / ((z : ℂ) - conj (h : ℂ)))
  rw [← neg_div, div_eq_div_iff hf hz]
  have hh : (h : ℂ) = (h.re : ℂ) + (h.im : ℂ) * Complex.I := (UpperHalfPlane.re_add_im h).symm
  have hc : conj (h : ℂ) = (h.re : ℂ) - (h.im : ℂ) * Complex.I := by
    rw [hh]; simp [sub_eq_add_neg]
  rw [hc, hh]
  dsimp only [f, coe_halfTurnUHP]
  push_cast
  field_simp [sub_ofReal_ne_zero z h.re]
  ring_nf
  simp [I_sq]

/-- In a lifted real angle, the twist and inverse twist displace by `π` and `-π`.
The square is the positive meridian, which increases the real angle by `2π`. -/
theorem liftedAngle_halfTurn {X : Type*} [TopologicalSpace X] [PreconnectedSpace X]
    (T : X ≃ₜ X) (θ : C(X, ℝ)) (hhalf : ∀ x, Circle.exp (θ (T x)) = -Circle.exp (θ x))
    (x₀ : X) (hsquare : θ (T (T x₀)) = θ x₀ + 2 * Real.pi) (x : X) :
    θ (T x) = θ x + Real.pi ∧ θ (T.symm x) = θ x - Real.pi := by
  let d (y : X) := θ (T y) - θ y
  have hd : Continuous d := (θ.continuous.comp T.continuous).sub θ.continuous
  have hproj (y : X) : Circle.exp (d y) = -1 := by
    apply Circle.ext
    simp [d, hhalf]
  have hdisp (y : X) : d y = d x₀ :=
    Circle.isCoveringMap_exp.const_of_comp hd (fun a b ↦ (hproj a).trans (hproj b).symm) y x₀
  have hincr (y : X) : θ (T y) = θ y + Real.pi := by
    have h₀ := hdisp (T x₀)
    have hy := hdisp y
    dsimp only [d] at h₀ hy
    linarith
  refine ⟨hincr x, ?_⟩
  have hinv := hincr (T.symm x)
  rw [T.apply_symm_apply] at hinv
  linarith

/-- A positive circuit in the punctured disc increases the angle of its lifted endpoint
by exactly `2π`. The path is specified by its projection to the angular circle. -/
theorem angle_end_positive_meridian {X : Type*} [TopologicalSpace X] (θ : C(X, ℝ))
    {x y : X} (γ : Path x y)
    (hγ : ∀ t, Circle.exp (θ (γ t)) = Circle.exp (θ x + (t : ℝ) * (2 * Real.pi))) :
    θ y = θ x + 2 * Real.pi := by
  have heq : (fun t : unitInterval ↦ θ (γ t)) = fun t : unitInterval ↦
      θ x + (t : ℝ) * (2 * Real.pi) := by
    apply Circle.isCoveringMap_exp.eq_of_comp_eq (θ.continuous.comp γ.continuous)
      (by fun_prop) (funext hγ) 0
    simp
  simpa using congrFun heq 1

/-- The real angles of the twist and inverse twist in the Cayley chart. The
positive meridian through one point lifts to its image under the twist squared. -/
theorem liftedAngle_cayley_halfTurn {X : Type*} [TopologicalSpace X] [PreconnectedSpace X]
    (h : ℍ) (p : X → ℍ) (T : X ≃ₜ X) (θ : C(X, ℝ))
    (hbase : ∀ x, p (T x) = halfTurnUHP h.re (sq_pos_of_pos h.im_pos) (p x))
    (hangle : ∀ x, (Circle.exp (θ x) : ℂ) = cayley h (p x) / (‖cayley h (p x)‖ : ℂ))
    (x₀ : X) (meridian : Path x₀ (T (T x₀)))
    (hmeridian : ∀ t, cayley h (p (meridian t)) =
      cayley h (p x₀) * (Circle.exp ((t : ℝ) * (2 * Real.pi)) : ℂ)) (x : X) :
    θ (T x) = θ x + Real.pi ∧ θ (T.symm x) = θ x - Real.pi := by
  apply liftedAngle_halfTurn T θ _ x₀ _ x
  · intro y
    apply Circle.ext
    change (Circle.exp (θ (T y)) : ℂ) = -(Circle.exp (θ y) : ℂ)
    rw [hangle, hangle, hbase, cayley_halfTurnUHP, norm_neg, neg_div]
  · apply angle_end_positive_meridian θ meridian
    intro t
    apply Circle.ext
    rw [Circle.exp_add, Circle.coe_mul, hangle, hmeridian, norm_mul, Circle.norm_coe,
      mul_one, hangle, div_mul_eq_mul_div]

/-- A conjugated basis meridian belongs to the cyclic group of a basis meridian
exactly when they have the same index and the conjugating word is peripheral. -/
theorem conj_basis_mem_zpowers_iff {G ι : Type*} [Group G] (e : FreeGroup ι ≃* G)
    (i j : ι) (a : G) :
    a * e (FreeGroup.of i) * a⁻¹ ∈ Subgroup.zpowers (e (FreeGroup.of j)) ↔
      j = i ∧ a ∈ Subgroup.zpowers (e (FreeGroup.of i)) := by
  classical
  let b (t : ι) := e (FreeGroup.of t)
  change a * b i * a⁻¹ ∈ Subgroup.zpowers (b j) ↔ j = i ∧ a ∈ Subgroup.zpowers (b i)
  constructor
  · rintro ⟨n, hn⟩
    change (b j) ^ n = _ at hn
    let count : G →* Multiplicative ℤ :=
      (FreeGroup.lift (fun t : ι ↦ Multiplicative.ofAdd (if t = i then (1 : ℤ) else 0))).comp
        e.symm.toMonoidHom
    have hb (t : ι) : count (b t) = Multiplicative.ofAdd (if t = i then (1 : ℤ) else 0) := by
      simp [count, b]
    have hcount := congrArg count hn
    rw [map_zpow, map_mul, map_mul, map_inv, mul_comm (count a), mul_assoc, mul_inv_cancel,
      mul_one, hb, hb] at hcount
    have hcoeff := congrArg Multiplicative.toAdd hcount
    by_cases hji : j = i
    · subst j
      have hn1 : n = 1 := by simpa using hcoeff
      rw [hn1, zpow_one] at hn
      have hcomm : Commute (b i) a := by
        simpa [Commute, SemiconjBy, mul_assoc] using congrArg (· * a) hn
      obtain ⟨m, hm⟩ := (FreeGroup.commute_conj_basis_iff e 1 i).mp (by simpa [b] using hcomm)
      exact ⟨rfl, m, by simpa [b] using hm.symm⟩
    · simp [hji] at hcoeff
  · rintro ⟨rfl, n, rfl⟩
    have hc := (Commute.refl (b j)).zpow_left n
    rw [hc.eq, mul_assoc, mul_inv_cancel, mul_one]
    exact Subgroup.mem_zpowers _

/-- A meridian around a marked puncture fixes another marked puncture if and only if
the two marks coincide. The deck group is free on the positively oriented meridians,
and the stabilizer of each chosen puncture is generated by its meridian. -/
theorem meridian_smul_puncture_eq_iff {G M ι : Type*} [Group G] [MulAction G M]
    (e : FreeGroup ι ≃* G) (P : ι → M)
    (hstab : ∀ i, MulAction.stabilizer G (P i) = Subgroup.zpowers (e (FreeGroup.of i)))
    (i j : ι) (g k : G) :
    (g * e (FreeGroup.of i) * g⁻¹) • (k • P j) = k • P j ↔ g • P i = k • P j := by
  constructor
  · intro h
    have hmem : (k⁻¹ * g) * e (FreeGroup.of i) * (k⁻¹ * g)⁻¹ ∈
        MulAction.stabilizer G (P j) := by
      change _ • P j = P j
      simpa [mul_smul] using congrArg (k⁻¹ • ·) h
    rw [hstab] at hmem
    obtain ⟨rfl, ha⟩ := (conj_basis_mem_zpowers_iff e i j _).mp hmem
    rw [← hstab] at ha
    change (k⁻¹ * g) • P j = P j at ha
    simpa [mul_smul] using congrArg (k • ·) ha
  · intro h
    have hbase : e (FreeGroup.of i) ∈ MulAction.stabilizer G (P i) := by
      rw [hstab]; exact Subgroup.mem_zpowers _
    change e (FreeGroup.of i) • P i = P i at hbase
    rw [← h]
    simp [mul_smul, hbase]

namespace VisibilityHypotheses

variable {Obj Stab Mark Γ : Type*} [AddAction ℤ Obj] [TopologicalSpace Stab] [Group Γ]
  [MulAction Γ Obj] [MulAction Γ Stab]
  (V : VisibilityHypotheses Obj Stab Mark Γ)

/-- Spherical objects have the same marking if and only if one is a shift of the other. -/
theorem marking_eq_iff_exists_shift {A B : Obj} (hA : V.Spherical A) (hB : V.Spherical B) :
    V.marking hA = V.marking hB ↔ ∃ n : ℤ, B = n +ᵥ A := by
  constructor
  · intro h
    obtain ⟨a, ha⟩ := V.exists_eq_vadd_sphere_marking hA
    obtain ⟨b, hb⟩ := V.exists_eq_vadd_sphere_marking hB
    exact ⟨b - a, by rw [ha, ← add_vadd, sub_add_cancel, h, ← hb]⟩
  · rintro ⟨n, rfl⟩
    exact (V.marking_vadd hA n).symm

variable [MulAction Γ Mark]

/-- The marks of the positive and negative twists of a sphere. They lie over the same
root, differ by the meridian of `A`, and coincide precisely for shifts of `A`. The free
basis and its cyclic peripheral stabilizers describe the deck group of the punctured plane. -/
theorem marking_twist_and_inverse {ι : Type*} (D : Subgroup Γ) (e : FreeGroup ι ≃* D)
    (P : ι → Mark)
    (hstab : ∀ i, MulAction.stabilizer D (P i) = Subgroup.zpowers (e (FreeGroup.of i)))
    (htriv : ∀ (f : D) v, V.act (f : Γ) v = v)
    (hsph : ∀ (f : Γ) E, V.Spherical E → V.Spherical (f • E))
    (hshift : ∀ (f : Γ) (n : ℤ) (E : Obj), f • (n +ᵥ E) = n +ᵥ f • E)
    (hsee : ∀ (f : Γ) σ ℓ, V.Sees σ ℓ → V.Sees (f • σ) (f • ℓ))
    (hroot : ∀ (f : Γ) ℓ, V.act f (V.root ℓ) = V.root (f • ℓ) ∨
      V.act f (V.root ℓ) = -V.root (f • ℓ))
    {A B : Obj} (hA : V.Spherical A) (hB : V.Spherical B) (T : Γ)
    (hself : T • A = (-1 : ℤ) +ᵥ A) (i j : ι) (g k : D)
    (hPA : V.marking hA = g • P i) (hPB : V.marking hB = k • P j)
    (hmer : T ^ 2 = ((g * e (FreeGroup.of i) * g⁻¹ : D) : Γ)) :
    T • V.marking hA = V.marking hA ∧
    V.marking (hsph T B hB) = T • V.marking hB ∧
    V.marking (hsph T⁻¹ B hB) = T⁻¹ • V.marking hB ∧
    V.root (V.marking (hsph T B hB)) = V.root (V.marking (hsph T⁻¹ B hB)) ∧
    V.marking (hsph T B hB) = T ^ 2 • V.marking (hsph T⁻¹ B hB) ∧
    (V.marking (hsph T B hB) = V.marking (hsph T⁻¹ B hB) ↔ ∃ n : ℤ, B = n +ᵥ A) ∧
    ((∃ n : ℤ, B = n +ᵥ A) → V.marking (hsph T B hB) = V.marking hA ∧
      V.marking (hsph T⁻¹ B hB) = V.marking hA) := by
  have hequiv (f : Γ) {E : Obj} (hE : V.Spherical E) :
      V.marking (hsph f E hE) = f • V.marking hE :=
    V.marking_smul f (hsph f) (hshift f) (hsee f) (hroot f) hE
  have hfix : T • V.marking hA = V.marking hA := by
    rw [← hequiv T hA]
    exact ((V.marking_eq_iff_exists_shift hA (hsph T A hA)).mpr ⟨-1, hself⟩).symm
  have hact (v : MukaiVector ℤ) : V.act T v = V.act T⁻¹ v := by
    calc
      V.act T v = V.act (T ^ 2) (V.act T⁻¹ v) := by rw [pow_two, V.act_mul, V.act_act_inv]
      _ = V.act T⁻¹ v := by rw [hmer, htriv]
  have hroots : V.posClass (T • B) = V.posClass (T⁻¹ • B) := by
    unfold posClass
    simp only [V.cl_smul, hact (V.cl B)]
  refine ⟨hfix, hequiv T hB, hequiv T⁻¹ hB, ?_, ?_, ?_, ?_⟩
  · simpa only [V.root_marking] using hroots
  · rw [hequiv T hB, hequiv T⁻¹ hB, pow_two, mul_smul, smul_inv_smul]
  · rw [hequiv T hB, hequiv T⁻¹ hB, ← V.marking_eq_iff_exists_shift hA hB, hPA, hPB,
      ← meridian_smul_puncture_eq_iff e P hstab i j g k]
    change T • (k • P j) = T⁻¹ • (k • P j) ↔
      ((g * e (FreeGroup.of i) * g⁻¹ : D) : Γ) • (k • P j) = k • P j
    rw [← hmer, pow_two, mul_smul]
    constructor
    · intro h
      simpa using congrArg (T • ·) h
    · intro h
      simpa using congrArg (T⁻¹ • ·) h
  · intro h
    rw [hequiv T hB, hequiv T⁻¹ hB, ← (V.marking_eq_iff_exists_shift hA hB).mpr h]
    exact ⟨hfix, by simpa using (congrArg (T⁻¹ • ·) hfix).symm⟩

end VisibilityHypotheses

end AlgebraicGeometry.K3.PicardRankOne
