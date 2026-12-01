/-
Copyright (c) 2026 Chris Dare. All rights reserved.
Released under the MIT license.
-/
import K3Twists.AlgebraicGeometry.Surface.K3.PicardRankOne.VisibilityOnCover
import K3Twists.LinearAlgebra.Lattice.Arrangement.Visibility

/-!
# Visibility without points

The lemma "visibility on the cover" says that a spherical object is stable exactly where the
straight segment from the period point to its hole is clear and lifts to its marking. On a K3
surface of Picard rank one it is `AlgebraicGeometry.K3.PicardRankOne.VisibilityHypotheses`, whose
inputs include skyscraper sheaves, the geometric chamber and the chart `U ⊕ ⟨2d⟩`. This file
states the part that uses none of these: `CategoryTheory.Triangulated.VisibilityCore` asks for a
category of classes in a real space `V` of signature `(2, 1)`, a locally finite set of roots, a
half of the negative cone, and stability conditions whose central charges vanish on a period
point `base σ` of that half. Its proofs are those of the rank-one case with the segments of
`Mukai.SegmentClear` in place of the parabola chart.

The structure is meant for a 2-Calabi–Yau category whose numerical lattice has signature
`(2, 1)` and need not contain an isotropic vector, such as the Kuznetsov component of a cubic
fourfold. The theorems:

* `VisibilityCore.stable_of_semistable_of_segmentClear`: a semistable sphere whose hole is seen
  along a clear segment is stable (`Mukai.eq_singleton_of_segmentClear`);
* `VisibilityCore.stable_sphere_of_sees`: **the sphere of a marked hole is stable wherever the hole
  is seen**;
* `VisibilityCore.segmentClear_of_stable`: **a stable sphere sees its hole** along a clear segment;
  the first obstacle (`Mukai.exists_first_obstacle`) would give a stable sphere of the same phase
  pairing negatively with it (`Mukai.apply_neg_of_onSegment`);
* `VisibilityCore.eq_of_stable_of_cl_eq`: stable spheres of one class and one phase are equal;
* `VisibilityCore.exists_sees_of_stable`: **every stable sphere is a shifted marked sphere seen
  from `σ`.**

The fields that are not formal consequences of a triangulated 2-Calabi–Yau category with a
stability condition are the existence of a stable sphere near each hole and path lifting
(`exists_stable_sphere`, `exists_sees`, `isPreconnected_sees`); each docstring gives its source.

## Real objects

`VisibilityCore` has no instance built from a real category: the missing input is a 2-Calabi–Yau
triangulated category with its stability space, which Mathlib does not have. The rank-one inputs
`AlgebraicGeometry.K3.PicardRankOne.VisibilityHypotheses` map to it
(`VisibilityHypotheses.toVisibilityCore`), and the lattice layer has the instance
`A₂ ⊕ ⟨-4⟩` of a cubic fourfold of discriminant `12` (`Mukai.A2Sum.segmentClear_iff`). The
consistency model is `K3TwistsTest/VisibilityCoreModel.lean`.

## References

Bayer–Bridgeland, *Derived automorphism groups of K3 surfaces of Picard rank 1*,
arXiv:1310.8266, §§2, 5; Bayer–Lahoz–Macrì–Nuer–Perry–Stellari, *Stability conditions in
families*, Theorems 29.1 and 29.2; Bridgeland, arXiv:math/0307164, Theorem 1.1.

## Tags

visibility, spherical object, stability condition, signature, Kuznetsov component
-/

noncomputable section

namespace CategoryTheory.Triangulated

open Complex Module Mukai

/-- **The inputs of "visibility on the cover", without points.**

`Obj` stands for the isomorphism classes of objects of a 2-Calabi–Yau triangulated category, with
the shift `[n]` written `n +ᵥ E`; `Stab` for a connected component of its stability space; `Mark`
for the marked holes, the components of the preimages in `Stab` of small punctured discs about
the holes; `V` for the real numerical lattice, with a symmetric form `B` of signature `(2, 1)`.
The field `half` names the half of the negative cone that contains the period points. -/
structure VisibilityCore (Obj Stab Mark V : Type*) [AddAction ℤ Obj] [TopologicalSpace Stab]
    [AddCommGroup V] [Module ℝ V] where
  /-- The Mukai pairing on real classes. -/
  B : LinearMap.BilinForm ℝ V
  symm : ∀ x y, B x y = B y x
  finrank_eq : finrank ℝ V = 3
  /-- `B` has signature `(2, 1)`. -/
  sigPos_eq : sigPos B.toQuadraticMap = 2
  /-- The roots: the classes of square `-2` of the numerical lattice. -/
  roots : Set V
  apply_self_of_mem_roots : ∀ v ∈ roots, B v v = -2
  neg_mem_roots : ∀ v ∈ roots, -v ∈ roots
  /-- A vector of negative square naming the half `B(half, ·) < 0` of the period points. -/
  half : V
  apply_half_self : B half half < 0
  /-- The class `v(E)` in the real numerical lattice. -/
  cl : Obj → V
  /-- `v(E[1]) = -v(E)`. -/
  cl_vadd_one : ∀ E, cl ((1 : ℤ) +ᵥ E) = -cl E
  /-- Spherical objects. -/
  Spherical : Obj → Prop
  spherical_vadd : ∀ (n : ℤ) E, Spherical E → Spherical (n +ᵥ E)
  /-- A spherical object has `v(E)² = -χ(E, E) = -2` (Riemann–Roch in a 2-Calabi–Yau
  category). -/
  cl_mem_roots : ∀ E, Spherical E → cl E ∈ roots
  /-- The period point of `σ`: a vector spanning the kernel of `Z_σ` on real classes. -/
  base : Stab → V
  apply_base_self : ∀ σ, B (base σ) (base σ) < 0
  apply_half_base : ∀ σ, B half (base σ) < 0
  /-- The central charge `Z_σ`, extended to real classes. -/
  charge : Stab → V →ₗ[ℝ] ℂ
  /-- The kernel of `Z_σ` is the line of the period point: `Z_σ = B(Ω_σ, ·)` for a positive plane
  `Ω_σ`, whose orthogonal complement is a negative line in signature `(2, 1)` (Bridgeland,
  arXiv:math/0307164, Theorem 1.1, and its form for the Kuznetsov component, BLMNPS,
  Theorem 29.1). -/
  charge_eq_zero_iff : ∀ σ v, charge σ v = 0 ↔ ∃ t : ℝ, v = t • base σ
  /-- No stability condition lies over a hole: `Z_σ(δ) ≠ 0` for every root. -/
  charge_ne_zero : ∀ σ, ∀ δ ∈ roots, charge σ δ ≠ 0
  /-- Only finitely many holes obstruct a segment. This holds for the roots of a lattice, which are
  locally finite in `V` (`Mukai.finite_obstacles`). -/
  finite_obstacles : ∀ σ, ∀ δ ∈ roots, B half δ < 0 → (obstacles roots (base σ) δ).Finite
  /-- `σ`-semistable objects. -/
  Semistable : Stab → Obj → Prop
  /-- `σ`-stable objects. -/
  Stable : Stab → Obj → Prop
  semistable_of_stable : ∀ σ E, Stable σ E → Semistable σ E
  /-- Shifts preserve stability. -/
  stable_vadd : ∀ σ (n : ℤ) E, Stable σ E → Stable σ (n +ᵥ E)
  /-- The phase `φ_σ(E)` of a semistable object. -/
  phase : Stab → Obj → ℝ
  /-- `φ(E[n]) = φ(E) + n`. -/
  phase_vadd : ∀ σ (n : ℤ) E, phase σ (n +ᵥ E) = phase σ E + n
  /-- A semistable object of phase `φ` has `Z_σ(E) ∈ ℝ_{>0} e^{iπφ}`. -/
  charge_cl : ∀ σ E, Semistable σ E →
    ∃ m : ℝ, 0 < m ∧ charge σ (cl E) = m * exp (↑(Real.pi * phase σ E) * I)
  /-- The stable factors of a semistable object, with multiplicity: its Jordan–Hölder factors
  in the finite length category `𝒫(φ)` (Bridgeland, arXiv:math/0212237, Lemma 4.5). -/
  factors : Stab → Obj → List Obj
  factors_stable : ∀ σ E, Semistable σ E → ∀ F ∈ factors σ E, Stable σ F ∧ phase σ F = phase σ E
  factors_sum : ∀ σ E, Semistable σ E → ((factors σ E).map cl).sum = cl E
  /-- A semistable object with a single stable factor is stable. -/
  stable_of_length_factors : ∀ σ E, Semistable σ E → (factors σ E).length = 1 → Stable σ E
  /-- **The rigid-factor lemma**: the stable factors of a rigid object in a 2-Calabi–Yau category
  are rigid, and a rigid stable object is spherical (Bayer–Bridgeland, arXiv:1310.8266,
  Lemma 2.6; Huybrechts–Macrì–Stellari, arXiv:0710.1645, Lemma 2.5). -/
  spherical_of_mem_factors : ∀ σ E, Spherical E → Semistable σ E → ∀ F ∈ factors σ E,
    Spherical F
  /-- Non-isomorphic stable objects of one phase have no morphisms in either direction, so by
  Serre duality `B(v(E), v(F)) = -χ(E, F) = ext¹(E, F) ≥ 0`. -/
  pairing_nonneg : ∀ σ E F, Stable σ E → Stable σ F → phase σ E = phase σ F → E ≠ F →
    0 ≤ B (cl E) (cl F)
  /-- Stability is open. -/
  isOpen_stable : ∀ E, IsOpen {σ | Stable σ E}
  /-- Semistability is closed. -/
  isClosed_semistable : ∀ E, IsClosed {σ | Semistable σ E}
  /-- The root, in the half of `half`, whose hole a marked hole lies over. -/
  root : Mark → V
  root_mem : ∀ ℓ, root ℓ ∈ roots
  apply_half_root : ∀ ℓ, B half (root ℓ) < 0
  /-- `σ` sees the marked hole `ℓ`: the straight segment from `base σ` to the hole of `root ℓ` is
  clear and its lift from `σ` ends in `ℓ`. -/
  Sees : Stab → Mark → Prop
  segmentClear_of_sees : ∀ σ ℓ, Sees σ ℓ → SegmentClear roots (base σ) (root ℓ)
  /-- A clear segment lifts from `σ` and ends in some marked hole over its end: path lifting in
  the covering map from the stability space to the period domain (Bridgeland,
  arXiv:math/0307164, Theorem 1.1, for a K3 surface; BLMNPS, *Stability conditions in families*,
  Theorem 29.1, for the Kuznetsov component of a cubic fourfold). -/
  exists_sees : ∀ σ, ∀ δ ∈ roots, B half δ < 0 → SegmentClear roots (base σ) δ →
    ∃ ℓ, root ℓ = δ ∧ Sees σ ℓ
  /-- The points that see a marked hole form a connected set: two of them are joined by following
  their lifted sight segments into the lifted punctured disc. -/
  isPreconnected_sees : ∀ ℓ, _root_.IsPreconnected {σ | Sees σ ℓ}
  /-- The sphere marked by `ℓ`. -/
  sphere : Mark → Obj
  spherical_sphere : ∀ ℓ, Spherical (sphere ℓ)
  cl_sphere : ∀ ℓ, cl (sphere ℓ) = root ℓ
  /-- The sphere of `ℓ` is stable near its marked hole. For a K3 surface this is Bayer–
  Bridgeland, arXiv:1310.8266, Lemma 5.3. For the Kuznetsov component of a cubic fourfold every
  root class carries a stable spherical object at a generic stability condition (BLMNPS,
  Theorem 29.2 (1)); that the stability conditions near the hole are generic enough is an
  argument of the research notes with no published proof and no human review. -/
  exists_stable_sphere : ∀ ℓ, ∃ σ, Sees σ ℓ ∧ Stable σ (sphere ℓ)

namespace VisibilityCore

variable {Obj Stab Mark V : Type*} [AddAction ℤ Obj] [TopologicalSpace Stab] [AddCommGroup V]
  [Module ℝ V] (I : VisibilityCore Obj Stab Mark V)

include I in
lemma finiteDimensional : FiniteDimensional ℝ V :=
  Module.finite_of_finrank_pos (by rw [I.finrank_eq]; norm_num)

/-! ### Shifts and classes -/

lemma cl_vadd_add_one (n : ℤ) (E : Obj) : I.cl ((n + 1) +ᵥ E) = -I.cl (n +ᵥ E) := by
  rw [add_comm, add_vadd, I.cl_vadd_one]

lemma cl_vadd_two_mul (k : ℤ) (E : Obj) : I.cl ((2 * k) +ᵥ E) = I.cl E := by
  induction k using Int.induction_on with
  | zero => simp
  | succ k ih =>
    rw [show 2 * ((k : ℤ) + 1) = (2 * k + 1) + 1 by ring, I.cl_vadd_add_one, I.cl_vadd_add_one,
      neg_neg, ih]
  | pred k ih =>
    have h := I.cl_vadd_add_one (2 * (-(k : ℤ) - 1) + 1) E
    rw [show 2 * (-(k : ℤ) - 1) + 1 + 1 = 2 * -(k : ℤ) by ring, ih, I.cl_vadd_add_one,
      neg_neg] at h
    exact h.symm

/-- `v(E[n]) = ±v(E)`, with the sign `+` exactly for even `n`. -/
lemma cl_vadd (n : ℤ) (E : Obj) : I.cl (n +ᵥ E) = if Even n then I.cl E else -I.cl E := by
  obtain ⟨k, rfl | rfl⟩ := Int.even_or_odd' n
  · simp only [even_two_mul, ↓reduceIte, I.cl_vadd_two_mul]
  · simp only [Int.not_even_two_mul_add_one, ↓reduceIte, I.cl_vadd_add_one, I.cl_vadd_two_mul]

/-- The sign that moves `v(E)` into the half of `half`. -/
def sign (E : Obj) : ℝ := if I.B I.half (I.cl E) < 0 then 1 else -1

/-- The class of `E` in the half of `half`: `v(E)` or `-v(E)`. -/
def posClass (E : Obj) : V := I.sign E • I.cl E

lemma sign_mul_self (E : Obj) : I.sign E * I.sign E = 1 := by
  unfold sign; split_ifs <;> norm_num

lemma posClass_mem_roots {E : Obj} (hE : I.Spherical E) : I.posClass E ∈ I.roots := by
  unfold posClass sign
  split_ifs
  · rw [one_smul]; exact I.cl_mem_roots E hE
  · rw [neg_one_smul]; exact I.neg_mem_roots _ (I.cl_mem_roots E hE)

lemma apply_half_posClass {E : Obj} (hE : I.Spherical E) : I.B I.half (I.posClass E) < 0 := by
  have := I.finiteDimensional
  have hne := apply_root_ne_zero I.B I.symm I.finrank_eq I.sigPos_eq I.apply_half_self
    (I.apply_self_of_mem_roots _ (I.cl_mem_roots E hE))
  unfold posClass sign
  split_ifs with h
  · rwa [one_smul]
  · rw [neg_one_smul, map_neg, neg_lt_zero]
    exact lt_of_le_of_ne (not_lt.mp h) (Ne.symm hne)

lemma posClass_eq_of_apply_half {v : V} {E : Obj} (hcl : I.cl E = v) (hv : I.B I.half v < 0) :
    I.posClass E = v := by
  simp [posClass, sign, hcl, hv]

/-! ### Charges -/

lemma charge_base (σ : Stab) : I.charge σ (I.base σ) = 0 :=
  (I.charge_eq_zero_iff σ _).mpr ⟨1, (one_smul ℝ _).symm⟩

lemma smul_base_ne_of_mem_roots (σ : Stab) {v : V} (hv : v ∈ I.roots) (t : ℝ) :
    t • I.base σ ≠ v := by
  intro h
  apply I.charge_ne_zero σ v hv
  rw [← h, map_smul, I.charge_base, smul_zero]

lemma apply_base_of_apply_half (σ : Stab) {v : V} (hv : v ∈ I.roots) (hh : I.B I.half v < 0) :
    I.B (I.base σ) v < 0 := by
  have := I.finiteDimensional
  exact apply_neg_of_same_half I.B I.symm I.finrank_eq I.sigPos_eq I.apply_half_self
    (I.apply_base_self σ) (by rw [I.apply_self_of_mem_roots v hv]; norm_num) (I.apply_half_base σ)
    hh

/-- A root on the segment from `base σ` to a root of the half of `half` lies in that half. -/
lemma apply_half_of_onSegment (σ : Stab) {δ v : V} (hδ : I.B I.half δ < 0) (hv : v ≠ 0)
    (h : OnSegment (I.base σ) δ v) : I.B I.half v < 0 := by
  obtain ⟨l, m, hl, hm, rfl⟩ := h
  have hb := I.apply_half_base σ
  simp only [map_add, map_smul, smul_eq_mul]
  rcases hm.lt_or_eq with hm | rfl
  · nlinarith [mul_nonpos_of_nonneg_of_nonpos hl hb.le]
  · rcases hl.lt_or_eq with hl | rfl
    · nlinarith
    · simp at hv

/-- Two semistable objects whose charges are real multiples `Z(F) = c Z(E)` have phases
differing by an integer, even exactly when `c > 0`. -/
lemma exists_phase_sub {σ : Stab} {E F : Obj} (hE : I.Semistable σ E) (hF : I.Semistable σ F)
    {c : ℝ} (h : I.charge σ (I.cl F) = c * I.charge σ (I.cl E)) :
    ∃ j : ℤ, I.phase σ F - I.phase σ E = j ∧ (0 < c ↔ Even j) := by
  obtain ⟨m₁, hm₁, h₁⟩ := I.charge_cl σ F hF
  obtain ⟨m₂, hm₂, h₂⟩ := I.charge_cl σ E hE
  rw [h₁, h₂] at h
  exact AlgebraicGeometry.K3.PicardRankOne.exists_int_phase_sub hm₁ hm₂ h

lemma charge_posClass (σ : Stab) (E : Obj) :
    I.charge σ (I.posClass E) = I.sign E * I.charge σ (I.cl E) := by
  rw [posClass, map_smul, Complex.real_smul]

lemma even_iff_sign {E : Obj} {j : ℤ} {μ : ℝ} (hμ : 0 < μ)
    (h : 0 < μ * I.sign E ↔ Even j) : Even j ↔ I.B I.half (I.cl E) < 0 := by
  rw [← h]
  unfold sign
  split_ifs with hs
  · simp [hμ, hs]
  · simp only [hs, iff_false, mul_neg, mul_one, Left.neg_pos_iff, not_lt]
    exact hμ.le

lemma cl_vadd_eq_sign_smul {E F : Obj} {j : ℤ} (hj : Even j ↔ I.B I.half (I.cl E) < 0) :
    I.cl ((-j) +ᵥ F) = I.sign E • I.cl F := by
  rw [I.cl_vadd]
  simp only [even_neg, hj, sign]
  split_ifs <;> simp

/-! ### Stability along clear segments -/

/-- **No first loss of stability.** A semistable sphere whose hole is seen from `base σ` along a
clear segment is stable: its stable factors are spheres whose charges are positive multiples of
its own, so `Mukai.eq_singleton_of_segmentClear` leaves a single factor. -/
theorem stable_of_semistable_of_segmentClear {σ : Stab} {E : Obj} (hE : I.Spherical E)
    (hss : I.Semistable σ E) (hclear : SegmentClear I.roots (I.base σ) (I.posClass E)) :
    I.Stable σ E := by
  apply I.stable_of_length_factors σ E hss
  set L := I.factors σ E
  set f : V →ₗ[ℝ] V := I.sign E • LinearMap.id
  have hf : ∀ v, f v = I.sign E • v := fun v => rfl
  have hsum : ((L.map I.cl).map f).sum = I.posClass E := by
    rw [← map_list_sum, I.factors_sum σ E hss, hf]
    rfl
  have hroots : ∀ v ∈ (L.map I.cl).map f, v ∈ I.roots := by
    intro v hv
    obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hv
    obtain ⟨F, hF, rfl⟩ := List.mem_map.mp hw
    have hmem := I.cl_mem_roots F (I.spherical_of_mem_factors σ E hE hss F hF)
    rw [hf]
    unfold sign
    split_ifs
    · rwa [one_smul]
    · rw [neg_one_smul]; exact I.neg_mem_roots _ hmem
  have hcharge : ∀ v ∈ (L.map I.cl).map f, ∃ μ : ℝ, 0 < μ ∧
      I.charge σ v = μ * I.charge σ (I.posClass E) := by
    intro v hv
    obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hv
    obtain ⟨F, hF, rfl⟩ := List.mem_map.mp hw
    obtain ⟨hstF, hph⟩ := I.factors_stable σ E hss F hF
    obtain ⟨m₁, hm₁, h₁⟩ := I.charge_cl σ F (I.semistable_of_stable σ F hstF)
    obtain ⟨m₂, hm₂, h₂⟩ := I.charge_cl σ E hss
    refine ⟨m₁ / m₂, div_pos hm₁ hm₂, ?_⟩
    have hm₂' : (m₂ : ℂ) ≠ 0 := by exact_mod_cast hm₂.ne'
    rw [hf, map_smul, Complex.real_smul, I.charge_posClass, h₁, h₂, hph]
    push_cast
    field_simp
  have h1 := eq_singleton_of_segmentClear I.B I.symm I.apply_self_of_mem_roots
    (I.apply_base_of_apply_half σ (I.posClass_mem_roots hE) (I.apply_half_posClass hE))
    (I.apply_self_of_mem_roots _ (I.posClass_mem_roots hE)) (I.charge σ)
    (fun v hv => (I.charge_eq_zero_iff σ v).mp hv)
    (I.charge_ne_zero σ _ (I.posClass_mem_roots hE)) hclear hroots hsum hcharge
  have := congrArg List.length h1
  simpa using this

/-- **Stable wherever the marked hole is seen.** The sphere of a marked hole `ℓ` is stable at
every `σ` that sees `ℓ`: it is stable near the hole, stability is open, and at a limit point that
still sees `ℓ` the sphere is semistable, hence stable by `stable_of_semistable_of_segmentClear`;
the locus of points seeing `ℓ` is connected. -/
theorem stable_sphere_of_sees {σ : Stab} {ℓ : Mark} (h : I.Sees σ ℓ) :
    I.Stable σ (I.sphere ℓ) := by
  have hsub : {σ | I.Sees σ ℓ} ⊆ {σ | I.Stable σ (I.sphere ℓ)} := by
    refine (I.isPreconnected_sees ℓ).subset_of_closure_inter_subset
      (I.isOpen_stable (I.sphere ℓ)) ?_ ?_
    · obtain ⟨σ₀, h₀, hs₀⟩ := I.exists_stable_sphere ℓ
      exact ⟨σ₀, h₀, hs₀⟩
    · rintro σ' ⟨hcl, hsees⟩
      have hss : I.Semistable σ' (I.sphere ℓ) :=
        closure_minimal (fun τ hτ => I.semistable_of_stable τ _ hτ)
          (I.isClosed_semistable (I.sphere ℓ)) hcl
      apply I.stable_of_semistable_of_segmentClear (I.spherical_sphere ℓ) hss
      rw [I.posClass_eq_of_apply_half (I.cl_sphere ℓ) (I.apply_half_root ℓ)]
      exact I.segmentClear_of_sees σ' ℓ hsees
  exact hsub h

/-- **A stable sphere sees its hole.** Where a spherical object is stable, the segment from
`base σ` to its hole is clear. Otherwise the first obstacle is seen along a clear segment, so its
marked sphere is stable at `σ`; its charge is a positive multiple of that of the hole, so after a
shift the two stable spheres have one phase; and they pair negatively
(`Mukai.apply_neg_of_onSegment`), against `pairing_nonneg`. -/
theorem segmentClear_of_stable {σ : Stab} {E : Obj} (hE : I.Spherical E) (hst : I.Stable σ E) :
    SegmentClear I.roots (I.base σ) (I.posClass E) := by
  by_contra hcon
  have hδ := I.posClass_mem_roots hE
  obtain ⟨δ', ⟨hδ', hon, hne⟩, hclear'⟩ := exists_first_obstacle I.B I.apply_self_of_mem_roots
    (fun v hv t => I.smul_base_ne_of_mem_roots σ hv t) (I.apply_base_self σ)
    (I.finite_obstacles σ _ hδ (I.apply_half_posClass hE)) hcon
  have hδ'0 : δ' ≠ 0 := by
    rintro rfl
    have := I.apply_self_of_mem_roots 0 hδ'
    simp at this
  have hhalf' := I.apply_half_of_onSegment σ (I.apply_half_posClass hE) hδ'0 hon
  obtain ⟨ℓ', hℓ', hsees⟩ := I.exists_sees σ δ' hδ' hhalf' hclear'
  have hst' := I.stable_sphere_of_sees hsees
  obtain ⟨μ, hμ, hZ⟩ := charge_eq_mul_of_onSegment (I.charge σ) (I.charge_base σ)
    (I.smul_base_ne_of_mem_roots σ hδ') hon
  rw [I.charge_posClass, ← hℓ', ← I.cl_sphere ℓ', ← mul_assoc] at hZ
  obtain ⟨j, hj, hpar⟩ := I.exists_phase_sub (I.semistable_of_stable σ E hst)
    (I.semistable_of_stable σ _ hst') (c := μ * I.sign E) (by rw [hZ]; push_cast; ring)
  have hjE := I.even_iff_sign hμ hpar
  set F := (-j) +ᵥ I.sphere ℓ'
  have hstF : I.Stable σ F := I.stable_vadd σ (-j) _ hst'
  have hphF : I.phase σ E = I.phase σ F := by
    simp only [F, I.phase_vadd]; push_cast; linarith
  have hclF : I.cl F = I.sign E • δ' := by
    rw [I.cl_vadd_eq_sign_smul hjE, I.cl_sphere, hℓ']
  have hpair : I.B (I.cl E) (I.cl F) = I.B (I.posClass E) δ' := by
    rw [hclF, posClass, map_smul, map_smul, LinearMap.smul_apply]
  have hneg := apply_neg_of_onSegment I.B I.symm
    (I.apply_base_of_apply_half σ hδ (I.apply_half_posClass hE))
    (I.apply_self_of_mem_roots _ hδ) hδ'0 hon
  have hEF : E ≠ F := by
    intro hEF
    have hcl : I.cl E = I.cl F := congrArg I.cl hEF
    apply hne
    rw [posClass, hcl, hclF, smul_smul, I.sign_mul_self, one_smul]
  have h0 := I.pairing_nonneg σ E F hst hstF hphF hEF
  rw [hpair] at h0
  linarith

/-- **Uniqueness.** Two stable spheres with the same class and phase are equal: otherwise
`pairing_nonneg` would give `0 ≤ B(v, v) = -2`. -/
theorem eq_of_stable_of_cl_eq {σ : Stab} {E F : Obj} (hE : I.Spherical E) (hst : I.Stable σ E)
    (hstF : I.Stable σ F) (hcl : I.cl E = I.cl F) (hph : I.phase σ E = I.phase σ F) : E = F := by
  by_contra hne
  have h := I.pairing_nonneg σ E F hst hstF hph hne
  rw [← hcl, I.apply_self_of_mem_roots _ (I.cl_mem_roots E hE)] at h
  norm_num at h

/-- **A stable sphere is a shifted marked sphere seen from `σ`.** The segment to its hole is clear
(`segmentClear_of_stable`), so it lifts to a marked hole `ℓ` (`exists_sees`), whose sphere is
stable at `σ` (`stable_sphere_of_sees`); a shift gives it the class and phase of the given
sphere, and uniqueness identifies the two. -/
theorem exists_sees_of_stable {σ : Stab} {E : Obj} (hE : I.Spherical E) (hst : I.Stable σ E) :
    ∃ ℓ, ∃ n : ℤ, I.Sees σ ℓ ∧ E = n +ᵥ I.sphere ℓ := by
  obtain ⟨ℓ, hℓ, hsees⟩ := I.exists_sees σ _ (I.posClass_mem_roots hE) (I.apply_half_posClass hE)
    (I.segmentClear_of_stable hE hst)
  have hst₀ := I.stable_sphere_of_sees hsees
  have hZ : I.charge σ (I.cl (I.sphere ℓ)) = (1 * I.sign E : ℝ) * I.charge σ (I.cl E) := by
    rw [I.cl_sphere, hℓ, I.charge_posClass, one_mul]
  obtain ⟨j, hj, hpar⟩ := I.exists_phase_sub (I.semistable_of_stable σ E hst)
    (I.semistable_of_stable σ _ hst₀) hZ
  have hjE := I.even_iff_sign one_pos hpar
  refine ⟨ℓ, -j, hsees, ?_⟩
  apply I.eq_of_stable_of_cl_eq hE hst (I.stable_vadd σ (-j) _ hst₀)
  · rw [I.cl_vadd_eq_sign_smul hjE, I.cl_sphere, hℓ, posClass, smul_smul, I.sign_mul_self,
      one_smul]
  · rw [I.phase_vadd]; push_cast; linarith

end VisibilityCore

end CategoryTheory.Triangulated
