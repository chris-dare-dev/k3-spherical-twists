/-
Copyright (c) 2026 Chris Dare. All rights reserved.
Released under the MIT license.
-/
import K3Twists.LinearAlgebra.Lattice.Arrangement
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.LinearAlgebra.Projection

/-!
# Positive planes under orthogonal projection

Let `V` be a real space with a symmetric bilinear form `B`, split as `V = N ⊕ K` with `N ⊥ K`
and `B` negative definite on `K` (`NegSplitting`). For the mirror of a K3 surface `V` is the
orthogonal complement `κ^⊥` of a Kähler class in `H²(Y, ℝ)`, `N` is the real span of the lattice
`κ^⊥ ∩ H²(Y, ℤ)` of Lagrangian classes and `K` is negative definite of dimension `19 - ρ`. A
period of the mirror is a pair `(Ω₁, Ω₂)` with `B(Ω₁, Ω₁) = B(Ω₂, Ω₂) > 0` and
`B(Ω₁, Ω₂) = 0` (`IsConformalPos`: `Ω = Ω₁ + iΩ₂` has `(Ω, Ω) = 0 < (Ω, Ω̄)`), and its charge on
the Lagrangian classes is its projection to `N`. This file is the linear algebra of that
projection.

## Positive planes and their lifts

* `NegSplitting.bilin_eq`: `B(x, y) = B(x_N, y_N) + B(x_K, y_K)`;
* `NegSplitting.isPosPlane_projN`: the projection of a positive plane is a positive plane, and
  `NegSplitting.bilin_projN_left` says it keeps the pairing with `N`;
* `norm_periodC_lt`: for a positive pair, `‖c‖ < A` with `c = (Ω, Ω)` and `A = (Ω, Ω̄)`, written
  in the real coordinates `periodC` and `periodA`;
* `NegSplitting.isConformalPos_add_iff`: the conformal positive lifts `(Ω₁' + u, Ω₂' + v)` of a
  pair of `N`, with `u, v ∈ K`, are those with `q(u) - q(v) = Re c`, `2⟨u, v⟩ = Im c` and
  `q(u) + q(v) < A`, where `q = -B` and `⟨u, v⟩ = -B(u, v)` on `K`; and
  `NegSplitting.periodA_add` gives the scale of a lift, `(Ω, Ω̄) = A - q(u) - q(v)`;
* `NegSplitting.sq_inner_le`, `NegSplitting.sq_inner_eq_iff`: the Cauchy–Schwarz inequality for
  `q` on `K`, with equality exactly for dependent vectors. With the identity `lift_identity` it
  says `‖η‖⁴ - |(η, η)|² ≥ 0` for `η = u + iv`;
* `NegSplitting.exists_lift_iff`: a lift exists iff `K ≠ 0` or `c = 0`;
* `NegSplitting.ncard_lifts_of_finrank_eq_one`: if `K` is a line, there are exactly two lifts,
  and one if `c = 0`.

## The closure

* `NegSplitting.bilin_projN`: the Gram matrix of the `N`-parts is that of the vectors plus the
  `q`-Gram matrix of the `K`-parts. So a real null vector `ν` has `B(ν_N, ν_N) = q(ν_K)`
  (`bilin_projN_self_of_null`), and the image of a pair spanning a positive semidefinite plane is
  nonzero (`projN_ne_zero_of_nonneg`) and spans a positive semidefinite plane
  (`bilin_projN_self_nonneg_of_nonneg`);
* for an isotropic plane `⟨ν₁, ν₂⟩`: the Gram matrix of the `N`-parts is the `q`-Gram matrix `Γ`
  of the `K`-parts (`bilin_projN_of_isotropic`); the image is an isotropic plane exactly when
  `Γ = 0` (`isotropic_projN_iff`), and a positive plane exactly when the `K`-parts are
  independent (`isPosPlane_projN_iff`), which needs `dim K ≥ 2`
  (`two_le_finrank_of_isPosPlane_projN`);
* `NegSplitting.null_projN_eq_iff`: the real null vectors over `w ∈ N` with `B(w, w) > 0` are
  the vectors `w + √(B(w, w)) e` with `e ∈ K`, `q(e) = 1`.

The topology of the closure of the projected period domain (continuity, closures, surjectivity
iff `K ≠ 0`, the types of the projected boundary points) is in
`LinearAlgebra/Lattice/Arrangement/Projection/Closure.lean`.
-/

open Module

namespace Mukai

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-! ### Conformal pairs -/

/-- The complex number `c = (Ω, Ω)` of the pair `Ω = Ω₁ + iΩ₂`, in real coordinates:
`c = B(Ω₁, Ω₁) - B(Ω₂, Ω₂) + 2i B(Ω₁, Ω₂)`. -/
def periodC (B : LinearMap.BilinForm ℝ V) (Ω₁ Ω₂ : V) : ℂ :=
  ⟨B Ω₁ Ω₁ - B Ω₂ Ω₂, 2 * B Ω₁ Ω₂⟩

/-- The real number `A = (Ω, Ω̄) = B(Ω₁, Ω₁) + B(Ω₂, Ω₂)` of the pair `Ω = Ω₁ + iΩ₂`. -/
def periodA (B : LinearMap.BilinForm ℝ V) (Ω₁ Ω₂ : V) : ℝ :=
  B Ω₁ Ω₁ + B Ω₂ Ω₂

/-- `(Ω₁, Ω₂)` is a **conformal positive pair**: `B(Ω₁, Ω₁) = B(Ω₂, Ω₂) > 0` and
`B(Ω₁, Ω₂) = 0`, that is `(Ω, Ω) = 0 < (Ω, Ω̄)` for `Ω = Ω₁ + iΩ₂`. These are the periods of
complex structures. -/
def IsConformalPos (B : LinearMap.BilinForm ℝ V) (Ω₁ Ω₂ : V) : Prop :=
  B Ω₁ Ω₁ = B Ω₂ Ω₂ ∧ B Ω₁ Ω₂ = 0 ∧ 0 < B Ω₁ Ω₁

lemma isConformalPos_iff_periodC (B : LinearMap.BilinForm ℝ V) (Ω₁ Ω₂ : V) :
    IsConformalPos B Ω₁ Ω₂ ↔ periodC B Ω₁ Ω₂ = 0 ∧ 0 < periodA B Ω₁ Ω₂ := by
  simp only [IsConformalPos, periodC, periodA, Complex.ext_iff, Complex.zero_re,
    Complex.zero_im]
  constructor
  · rintro ⟨h1, h2, h3⟩
    exact ⟨⟨by linarith, by linarith⟩, by linarith⟩
  · rintro ⟨⟨h1, h2⟩, h3⟩
    exact ⟨by linarith, by linarith, by linarith⟩

/-- A conformal positive pair spans a positive plane. -/
theorem IsConformalPos.isPosPlane {B : LinearMap.BilinForm ℝ V} (hB : ∀ x y, B x y = B y x)
    {Ω₁ Ω₂ : V} (h : IsConformalPos B Ω₁ Ω₂) : IsPosPlane B Ω₁ Ω₂ := by
  intro a b hab
  obtain ⟨h1, h2, h3⟩ := h
  have h2' : B Ω₂ Ω₁ = 0 := by rw [hB]; exact h2
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, h2,
    h2', ← h1]
  have : 0 < a ^ 2 + b ^ 2 := by
    rcases hab with ha | hb
    · have := pow_pos (abs_pos.mpr ha) 2; rw [sq_abs] at this; positivity
    · have := pow_pos (abs_pos.mpr hb) 2; rw [sq_abs] at this; positivity
  nlinarith

/-- `periodA` scales with the square: `(λΩ, λΩ̄) = λ²(Ω, Ω̄)`. With `λ² = 2k / A` a pair is
normalized to `(Ω, Ω̄) = 2k`. -/
lemma periodA_smul (B : LinearMap.BilinForm ℝ V) (t : ℝ) (Ω₁ Ω₂ : V) :
    periodA B (t • Ω₁) (t • Ω₂) = t ^ 2 * periodA B Ω₁ Ω₂ := by
  simp only [periodA, map_smul, LinearMap.smul_apply, smul_eq_mul]; ring

/-- The Gram determinant of a positive plane is positive. -/
lemma gram_det_pos_of_isPosPlane {B : LinearMap.BilinForm ℝ V} (hB : ∀ x y, B x y = B y x)
    {Ω₁ Ω₂ : V} (h : IsPosPlane B Ω₁ Ω₂) : 0 < B Ω₁ Ω₁ * B Ω₂ Ω₂ - B Ω₁ Ω₂ ^ 2 := by
  have h11 : 0 < B Ω₁ Ω₁ := by simpa using h 1 0 (Or.inl one_ne_zero)
  have key := h (B Ω₁ Ω₂) (-B Ω₁ Ω₁) (Or.inr (neg_ne_zero.mpr h11.ne'))
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
    hB Ω₂ Ω₁] at key
  have : B Ω₁ Ω₂ * (B Ω₁ Ω₂ * B Ω₁ Ω₁ + -B Ω₁ Ω₁ * B Ω₁ Ω₂) +
      -B Ω₁ Ω₁ * (B Ω₁ Ω₂ * B Ω₁ Ω₂ + -B Ω₁ Ω₁ * B Ω₂ Ω₂) =
      B Ω₁ Ω₁ * (B Ω₁ Ω₁ * B Ω₂ Ω₂ - B Ω₁ Ω₂ ^ 2) := by ring
  rw [this] at key
  exact pos_of_mul_pos_right key h11.le

/-- **`|c| < A` for a positive pair**: `A² - ‖c‖² = 4(B₁₁B₂₂ - B₁₂²) > 0`. -/
theorem norm_periodC_lt {B : LinearMap.BilinForm ℝ V} (hB : ∀ x y, B x y = B y x)
    {Ω₁ Ω₂ : V} (h : IsPosPlane B Ω₁ Ω₂) : ‖periodC B Ω₁ Ω₂‖ < periodA B Ω₁ Ω₂ := by
  have hdet := gram_det_pos_of_isPosPlane hB h
  have h11 : 0 < B Ω₁ Ω₁ := by simpa using h 1 0 (Or.inl one_ne_zero)
  have h22 : 0 < B Ω₂ Ω₂ := by simpa using h 0 1 (Or.inr one_ne_zero)
  have hA : 0 < periodA B Ω₁ Ω₂ := by unfold periodA; linarith
  rw [← sq_lt_sq₀ (norm_nonneg _) hA.le, Complex.sq_norm, Complex.normSq_apply]
  simp only [periodC, periodA]
  nlinarith

/-! ### Cauchy–Schwarz on a negative definite subspace -/

/-- **Cauchy–Schwarz on a negative definite subspace**: `B(u, v)² ≤ B(u, u) B(v, v)`. -/
theorem sq_bilin_le_of_negDef {B : LinearMap.BilinForm ℝ V} (hB : ∀ x y, B x y = B y x)
    {K : Submodule ℝ V} (hK : ∀ y ∈ K, y ≠ 0 → B y y < 0) {u v : V} (hu : u ∈ K) (hv : v ∈ K) :
    B u v ^ 2 ≤ B u u * B v v := by
  have key : ∀ t : ℝ, 0 ≤ -B (u + t • v) (u + t • v) := by
    intro t
    by_cases h0 : u + t • v = 0
    · simp [h0]
    · linarith [hK _ (K.add_mem hu (K.smul_mem t hv)) h0]
  have hexp : ∀ t : ℝ, -B (u + t • v) (u + t • v) = -B u u - 2 * t * B u v - t ^ 2 * B v v := by
    intro t
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
      hB v u]
    ring
  by_cases hv0 : v = 0
  · simp [hv0]
  have hvv : B v v < 0 := hK v hv hv0
  have := key (-(B u v) / B v v)
  rw [hexp] at this
  have hne : B v v ≠ 0 := hvv.ne
  have : 0 ≤ (B u v ^ 2 - B u u * B v v) / B v v := by
    have e : -B u u - 2 * (-B u v / B v v) * B u v - (-B u v / B v v) ^ 2 * B v v =
        (B u v ^ 2 - B u u * B v v) / B v v := by field_simp; ring
    linarith
  rw [div_nonneg_iff] at this
  rcases this with ⟨_, h2⟩ | ⟨h1, _⟩
  · linarith
  · linarith

/-! ### The splitting -/

/-- **An orthogonal splitting with negative definite second summand**: `V = N ⊕ K`, `B`
symmetric, `B(N, K) = 0` and `B` negative definite on `K`. For the mirror of a K3 surface:
`κ^⊥ = N_ℝ ⊕ K`. -/
structure NegSplitting (B : LinearMap.BilinForm ℝ V) (N K : Submodule ℝ V) : Prop where
  /-- `V = N ⊕ K`. -/
  isCompl : IsCompl N K
  /-- `B` is symmetric. -/
  symm : ∀ x y, B x y = B y x
  /-- `N ⊥ K`. -/
  orthogonal : ∀ x ∈ N, ∀ y ∈ K, B x y = 0
  /-- `B` is negative definite on `K`. -/
  negDef : ∀ y ∈ K, y ≠ 0 → B y y < 0

namespace NegSplitting

variable {B : LinearMap.BilinForm ℝ V} {N K : Submodule ℝ V} (h : NegSplitting B N K)

/-- The projection to `N` along `K`. -/
noncomputable def projN : V →ₗ[ℝ] V := N.projection K h.isCompl

/-- The projection to `K` along `N`. -/
noncomputable def projK : V →ₗ[ℝ] V := K.projection N h.isCompl.symm

include h in
lemma orthogonal' {x y : V} (hx : x ∈ K) (hy : y ∈ N) : B x y = 0 := by
  rw [h.symm]; exact h.orthogonal y hy x hx

lemma projN_mem (x : V) : h.projN x ∈ N := Submodule.projection_apply_mem _ _

lemma projK_mem (x : V) : h.projK x ∈ K := Submodule.projection_apply_mem _ _

lemma projN_add_projK (x : V) : h.projN x + h.projK x = x :=
  Submodule.projection_add_projection_eq_self h.isCompl x

lemma projN_of_mem {x : V} (hx : x ∈ N) : h.projN x = x :=
  Submodule.projection_apply_of_mem_left h.isCompl hx

lemma projK_of_mem {x : V} (hx : x ∈ K) : h.projK x = x :=
  Submodule.projection_apply_of_mem_left h.isCompl.symm hx

lemma projN_add_of_mem {x y : V} (hx : x ∈ N) (hy : y ∈ K) : h.projN (x + y) = x := by
  rw [map_add, h.projN_of_mem hx]
  have : h.projN y = 0 := by
    have h1 := h.projN_add_projK y
    rw [h.projK_of_mem hy] at h1
    simpa using h1
  rw [this, add_zero]

lemma projK_add_of_mem {x y : V} (hx : x ∈ N) (hy : y ∈ K) : h.projK (x + y) = y := by
  have h1 := h.projN_add_projK (x + y)
  rw [h.projN_add_of_mem hx hy] at h1
  exact add_left_cancel h1

/-- **The splitting of the form**: `B(x, y) = B(x_N, y_N) + B(x_K, y_K)`. -/
theorem bilin_eq (x y : V) : B x y = B (h.projN x) (h.projN y) + B (h.projK x) (h.projK y) := by
  conv_lhs => rw [← h.projN_add_projK x, ← h.projN_add_projK y]
  simp only [map_add, LinearMap.add_apply, h.orthogonal _ (h.projN_mem x) _ (h.projK_mem y),
    h.orthogonal' (h.projK_mem x) (h.projN_mem y)]
  ring

/-- `B(x_N, y_N) = B(x, y) + ⟨x_K, y_K⟩` with `⟨u, v⟩ = -B(u, v)` the positive form of `K`. -/
theorem bilin_projN (x y : V) :
    B (h.projN x) (h.projN y) = B x y + -B (h.projK x) (h.projK y) := by
  rw [h.bilin_eq x y]; ring

/-- The pairing with a vector of `N` only sees the `N`-part: `(Ω, v) = (Ω_N, v)`. -/
theorem bilin_projN_left (x : V) {v : V} (hv : v ∈ N) : B (h.projN x) v = B x v := by
  have hK : h.projK v = 0 := by
    have h1 := h.projN_add_projK v
    rw [h.projN_of_mem hv] at h1
    simpa using h1
  rw [h.bilin_eq x v, hK, map_zero, add_zero, h.projN_of_mem hv]

/-- `B(x_N, x_N) ≥ B(x, x)`: projecting to `N` only increases the square. -/
theorem bilin_self_le_projN (x : V) : B x x ≤ B (h.projN x) (h.projN x) := by
  rw [h.bilin_projN]
  by_cases h0 : h.projK x = 0
  · simp [h0]
  · linarith [h.negDef _ (h.projK_mem x) h0]

/-- **The projection of a positive plane is a positive plane**, and the plane maps
isomorphically onto its projection. -/
theorem isPosPlane_projN {Ω₁ Ω₂ : V} (hΩ : IsPosPlane B Ω₁ Ω₂) :
    IsPosPlane B (h.projN Ω₁) (h.projN Ω₂) := by
  intro a b hab
  have := hΩ a b hab
  have hle := h.bilin_self_le_projN (a • Ω₁ + b • Ω₂)
  have e : h.projN (a • Ω₁ + b • Ω₂) = a • h.projN Ω₁ + b • h.projN Ω₂ := by
    rw [map_add, map_smul, map_smul]
  rw [e] at hle
  linarith

/-! ### Lifts -/

include h in
/-- **The conformal positive lifts of a pair of `N`.** For `Ω₁', Ω₂' ∈ N` and `u, v ∈ K`,
`(Ω₁' + u, Ω₂' + v)` is a conformal positive pair exactly when `q(u) - q(v) = Re c`,
`2⟨u, v⟩ = Im c` and `q(u) + q(v) < A`, where `q = -B`, `⟨u, v⟩ = -B(u, v)` on `K`,
`c = periodC B Ω₁' Ω₂'` and `A = periodA B Ω₁' Ω₂'`. -/
theorem isConformalPos_add_iff {Ω₁ Ω₂ u v : V} (h₁ : Ω₁ ∈ N) (h₂ : Ω₂ ∈ N) (hu : u ∈ K)
    (hv : v ∈ K) :
    IsConformalPos B (Ω₁ + u) (Ω₂ + v) ↔
      -B u u - -B v v = (periodC B Ω₁ Ω₂).re ∧ 2 * -B u v = (periodC B Ω₁ Ω₂).im ∧
        -B u u + -B v v < periodA B Ω₁ Ω₂ := by
  have e1 : B (Ω₁ + u) (Ω₁ + u) = B Ω₁ Ω₁ + B u u := by
    simp only [map_add, LinearMap.add_apply, h.orthogonal _ h₁ _ hu, h.orthogonal' hu h₁]; ring
  have e2 : B (Ω₂ + v) (Ω₂ + v) = B Ω₂ Ω₂ + B v v := by
    simp only [map_add, LinearMap.add_apply, h.orthogonal _ h₂ _ hv, h.orthogonal' hv h₂]; ring
  have e12 : B (Ω₁ + u) (Ω₂ + v) = B Ω₁ Ω₂ + B u v := by
    simp only [map_add, LinearMap.add_apply, h.orthogonal _ h₁ _ hv, h.orthogonal' hu h₂]; ring
  simp only [IsConformalPos, e1, e2, e12, periodC, periodA]
  constructor
  · rintro ⟨h1, h2, h3⟩
    exact ⟨by linarith, by linarith, by linarith⟩
  · rintro ⟨h1, h2, h3⟩
    exact ⟨by linarith, by linarith, by linarith⟩

include h in
/-- The scale of a lift: `(Ω, Ω̄) = A - q(u) - q(v)` for `Ω = Ω' + (u + iv)`. -/
theorem periodA_add {Ω₁ Ω₂ u v : V} (h₁ : Ω₁ ∈ N) (h₂ : Ω₂ ∈ N) (hu : u ∈ K) (hv : v ∈ K) :
    periodA B (Ω₁ + u) (Ω₂ + v) = periodA B Ω₁ Ω₂ - (-B u u + -B v v) := by
  simp only [periodA, map_add, LinearMap.add_apply, h.orthogonal _ h₁ _ hu, h.orthogonal' hu h₁,
    h.orthogonal _ h₂ _ hv, h.orthogonal' hv h₂]
  ring

/-- The identity `(q u + q v)² - ((q u - q v)² + 4⟨u, v⟩²) = 4(q u · q v - ⟨u, v⟩²)`: for
`η = u + iv`, `‖η‖⁴ - |(η, η)|²` is four times a Gram determinant. -/
theorem lift_identity (qu qv i : ℝ) :
    (qu + qv) ^ 2 - ((qu - qv) ^ 2 + 4 * i ^ 2) = 4 * (qu * qv - i ^ 2) := by ring

include h in
/-- **Cauchy–Schwarz for the positive form of `K`**: `⟨u, v⟩² ≤ q(u) q(v)`. -/
theorem sq_inner_le {u v : V} (hu : u ∈ K) (hv : v ∈ K) : B u v ^ 2 ≤ B u u * B v v :=
  sq_bilin_le_of_negDef h.symm h.negDef hu hv

include h in
/-- **Equality in Cauchy–Schwarz** holds exactly for linearly dependent vectors of `K`. -/
theorem sq_inner_eq_iff {u v : V} (hu : u ∈ K) (hv : v ∈ K) :
    B u v ^ 2 = B u u * B v v ↔ ¬LinearIndependent ℝ ![u, v] := by
  rw [LinearIndependent.pair_iff]
  push Not
  constructor
  · intro heq
    by_cases hv0 : v = 0
    · exact ⟨0, 1, by simp [hv0], fun _ => one_ne_zero⟩
    have hvv : B v v < 0 := h.negDef v hv hv0
    refine ⟨B v v, -B u v, ?_, fun h0 => absurd h0 hvv.ne⟩
    by_contra hne
    have hmem : B v v • u + -B u v • v ∈ K := K.add_mem (K.smul_mem _ hu) (K.smul_mem _ hv)
    have hneg := h.negDef _ hmem hne
    have : B (B v v • u + -B u v • v) (B v v • u + -B u v • v) =
        B v v * (B u u * B v v - B u v ^ 2) := by
      simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
        h.symm v u]
      ring
    rw [this, ← heq, sub_self, mul_zero] at hneg
    exact lt_irrefl 0 hneg
  · rintro ⟨s, t, hst, hne⟩
    by_cases hs0 : s = 0
    · have ht := hne hs0
      have hv' : v = (-s / t) • u := by
        have : t • v = -(s • u) := eq_neg_of_add_eq_zero_right hst
        rw [div_eq_mul_inv, mul_comm, mul_smul, neg_smul, ← this, smul_smul, inv_mul_cancel₀ ht,
          one_smul]
      rw [hv']
      simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]
      ring
    · have hs := hs0
      have hu' : u = (-t / s) • v := by
        have : s • u = -(t • v) := eq_neg_of_add_eq_zero_left hst
        rw [div_eq_mul_inv, mul_comm, mul_smul, neg_smul, ← this, smul_smul, inv_mul_cancel₀ hs,
          one_smul]
      rw [hu']
      simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]
      ring

include h in
/-- A nonzero vector of `K` can be normalized to `q(e) = 1`. -/
lemma exists_normalized (hK : K ≠ ⊥) : ∃ e ∈ K, B e e = -1 := by
  obtain ⟨y, hy, hy0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hK
  have hyy := h.negDef y hy hy0
  refine ⟨(Real.sqrt (-B y y))⁻¹ • y, K.smul_mem _ hy, ?_⟩
  have hs : 0 < Real.sqrt (-B y y) := Real.sqrt_pos.mpr (by linarith)
  have hsq : Real.sqrt (-B y y) ^ 2 = -B y y := Real.sq_sqrt (by linarith)
  simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]
  field_simp
  linarith

include h in
/-- The lift `(z.re e, z.im e)` of a square root `z` of `c`, for a unit vector `e` of `K`. -/
lemma isConformalPos_of_sq {Ω₁ Ω₂ e : V} (h₁ : Ω₁ ∈ N) (h₂ : Ω₂ ∈ N) (hΩ : IsPosPlane B Ω₁ Ω₂)
    (he : e ∈ K) (hee : B e e = -1) {z : ℂ} (hz : z ^ 2 = periodC B Ω₁ Ω₂) :
    IsConformalPos B (Ω₁ + z.re • e) (Ω₂ + z.im • e) := by
  rw [h.isConformalPos_add_iff h₁ h₂ (K.smul_mem _ he) (K.smul_mem _ he)]
  simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, hee]
  have hre := congrArg Complex.re hz
  have him := congrArg Complex.im hz
  simp only [sq, Complex.mul_re, Complex.mul_im] at hre him
  have hlt := norm_periodC_lt h.symm hΩ
  rw [← hz, norm_pow, Complex.sq_norm, Complex.normSq_apply] at hlt
  refine ⟨by linarith, by linarith, by linarith⟩

include h in
/-- **A lift exists iff `K ≠ 0` or `c = 0`.** -/
theorem exists_lift_iff {Ω₁ Ω₂ : V} (h₁ : Ω₁ ∈ N) (h₂ : Ω₂ ∈ N) (hΩ : IsPosPlane B Ω₁ Ω₂) :
    (∃ u ∈ K, ∃ v ∈ K, IsConformalPos B (Ω₁ + u) (Ω₂ + v)) ↔
      K ≠ ⊥ ∨ periodC B Ω₁ Ω₂ = 0 := by
  constructor
  · rintro ⟨u, hu, v, hv, hl⟩
    by_cases hK : K = ⊥
    · right
      have hu0 : u = 0 := by rw [hK] at hu; exact (Submodule.mem_bot ℝ).mp hu
      have hv0 : v = 0 := by rw [hK] at hv; exact (Submodule.mem_bot ℝ).mp hv
      subst hu0 hv0
      obtain ⟨h1, h2, -⟩ := (h.isConformalPos_add_iff h₁ h₂ hu hv).mp hl
      simp only [map_zero, neg_zero, sub_zero, mul_zero] at h1 h2
      exact Complex.ext (by simpa using h1.symm) (by simpa using h2.symm)
    · exact Or.inl hK
  · rintro (hK | hc)
    · obtain ⟨e, he, hee⟩ := h.exists_normalized hK
      set z : ℂ := periodC B Ω₁ Ω₂ ^ ((2 : ℕ)⁻¹ : ℂ)
      have hz : z ^ 2 = periodC B Ω₁ Ω₂ := Complex.cpow_nat_inv_pow _ two_ne_zero
      exact ⟨_, K.smul_mem _ he, _, K.smul_mem _ he, h.isConformalPos_of_sq h₁ h₂ hΩ he hee hz⟩
    · refine ⟨0, K.zero_mem, 0, K.zero_mem, ?_⟩
      have hA : 0 < periodA B Ω₁ Ω₂ := (norm_nonneg _).trans_lt (norm_periodC_lt h.symm hΩ)
      rw [h.isConformalPos_add_iff h₁ h₂ K.zero_mem K.zero_mem]
      simp [hc, hA]

include h in
/-- **Lifts along a line.** If `K` is a line, the conformal positive lifts of a positive pair of
`N` are in bijection with the square roots of `c`: exactly two lifts, and one when `c = 0`. -/
theorem ncard_lifts_of_finrank_eq_one (hK : finrank ℝ K = 1)
    {Ω₁ Ω₂ : V} (h₁ : Ω₁ ∈ N) (h₂ : Ω₂ ∈ N) (hΩ : IsPosPlane B Ω₁ Ω₂) :
    {p : V × V | p.1 ∈ K ∧ p.2 ∈ K ∧ IsConformalPos B (Ω₁ + p.1) (Ω₂ + p.2)}.ncard =
      if periodC B Ω₁ Ω₂ = 0 then 1 else 2 := by
  have hKbot : K ≠ ⊥ := by
    intro hb; rw [hb, finrank_bot] at hK; exact zero_ne_one hK
  obtain ⟨e, he, hee⟩ := h.exists_normalized hKbot
  have he0 : e ≠ 0 := by rintro rfl; simp at hee
  -- every vector of `K` is a multiple of `e`
  have hspan : ∀ x ∈ K, ∃ a : ℝ, x = a • e := by
    intro x hx
    have := (finrank_eq_one_iff_of_ne_zero' (⟨e, he⟩ : K) (by simpa using he0)).mp hK ⟨x, hx⟩
    obtain ⟨a, ha⟩ := this
    exact ⟨a, by simpa using (congrArg Subtype.val ha).symm⟩
  set c := periodC B Ω₁ Ω₂
  set f : ℂ → V × V := fun z => (z.re • e, z.im • e)
  have hf : Function.Injective f := by
    intro z w hzw
    simp only [f, Prod.mk.injEq] at hzw
    exact Complex.ext (smul_left_injective ℝ he0 hzw.1) (smul_left_injective ℝ he0 hzw.2)
  have hS : {p : V × V | p.1 ∈ K ∧ p.2 ∈ K ∧ IsConformalPos B (Ω₁ + p.1) (Ω₂ + p.2)} =
      f '' {z : ℂ | z ^ 2 = c} := by
    ext ⟨u, v⟩
    simp only [Set.mem_ofPred_eq, Set.mem_image, f, Prod.mk.injEq]
    constructor
    · rintro ⟨hu, hv, hl⟩
      obtain ⟨a, rfl⟩ := hspan u hu
      obtain ⟨b, rfl⟩ := hspan v hv
      refine ⟨⟨a, b⟩, ?_, rfl, rfl⟩
      obtain ⟨h1, h2, -⟩ := (h.isConformalPos_add_iff h₁ h₂ hu hv).mp hl
      simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, hee] at h1 h2
      apply Complex.ext <;> simp [sq, c] <;> linarith
    · rintro ⟨z, hz, rfl, rfl⟩
      exact ⟨K.smul_mem _ he, K.smul_mem _ he, h.isConformalPos_of_sq h₁ h₂ hΩ he hee hz⟩
  rw [hS, Set.ncard_image_of_injective _ hf]
  split_ifs with hc
  · have : {z : ℂ | z ^ 2 = c} = {0} := by
      ext z; simp [hc]
    rw [this, Set.ncard_singleton]
  · set z₀ : ℂ := c ^ ((2 : ℕ)⁻¹ : ℂ)
    have hz₀ : z₀ ^ 2 = c := Complex.cpow_nat_inv_pow _ two_ne_zero
    have hz₀0 : z₀ ≠ 0 := by rintro h0; rw [h0] at hz₀; exact hc (by simpa using hz₀.symm)
    have : {z : ℂ | z ^ 2 = c} = {z₀, -z₀} := by
      ext z
      simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
      rw [← hz₀, sq_eq_sq_iff_eq_or_eq_neg]
    rw [this, Set.ncard_pair]
    intro h0
    apply hz₀0
    have : (2 : ℂ) * z₀ = 0 := by linear_combination h0
    simpa using this

/-! ### The closure -/

/-- A real null vector: `B(ν_N, ν_N) = q(ν_K)`. -/
theorem bilin_projN_self_of_null {ν : V} (hν : B ν ν = 0) :
    B (h.projN ν) (h.projN ν) = -B (h.projK ν) (h.projK ν) := by
  rw [h.bilin_projN, hν, zero_add]

/-- **The image of the closed cone is nonzero.** If `Ω₁`, `Ω₂` span a positive semidefinite
space and their `N`-parts vanish, they vanish: that space lies in the negative definite `K`. -/
theorem projN_ne_zero_of_nonneg {Ω₁ Ω₂ : V}
    (hnn : ∀ a b : ℝ, 0 ≤ B (a • Ω₁ + b • Ω₂) (a • Ω₁ + b • Ω₂))
    (h0 : h.projN Ω₁ = 0 ∧ h.projN Ω₂ = 0) : Ω₁ = 0 ∧ Ω₂ = 0 := by
  have key : ∀ x : V, 0 ≤ B x x → h.projN x = 0 → x = 0 := by
    intro x hx hN
    have hxK : x ∈ K := by
      rw [← h.projN_add_projK x, hN, zero_add]; exact h.projK_mem x
    by_contra hne
    linarith [h.negDef x hxK hne]
  exact ⟨key _ (by simpa using hnn 1 0) h0.1, key _ (by simpa using hnn 0 1) h0.2⟩

/-- **The image of the closed cone lies in the closed cone**: the `N`-parts of a pair spanning a
positive semidefinite space span a positive semidefinite space. -/
theorem bilin_projN_self_nonneg_of_nonneg {Ω₁ Ω₂ : V}
    (hnn : ∀ a b : ℝ, 0 ≤ B (a • Ω₁ + b • Ω₂) (a • Ω₁ + b • Ω₂)) (a b : ℝ) :
    0 ≤ B (a • h.projN Ω₁ + b • h.projN Ω₂) (a • h.projN Ω₁ + b • h.projN Ω₂) := by
  have := h.bilin_self_le_projN (a • Ω₁ + b • Ω₂)
  have e : h.projN (a • Ω₁ + b • Ω₂) = a • h.projN Ω₁ + b • h.projN Ω₂ := by
    rw [map_add, map_smul, map_smul]
  rw [e] at this
  linarith [hnn a b]

/-- **An isotropic plane**: the Gram matrix of the `N`-parts is the `q`-Gram matrix of the
`K`-parts. -/
theorem bilin_projN_of_isotropic {x y : V} (hxy : B x y = 0) :
    B (h.projN x) (h.projN y) = -B (h.projK x) (h.projK y) := by
  rw [h.bilin_projN, hxy, zero_add]

/-- **Rank zero: an isotropic image.** For an isotropic plane `⟨ν₁, ν₂⟩`, the `N`-parts span an
isotropic plane exactly when the `K`-parts vanish (`Γ = 0`). -/
theorem isotropic_projN_iff {ν₁ ν₂ : V} (h11 : B ν₁ ν₁ = 0) (h12 : B ν₁ ν₂ = 0)
    (h22 : B ν₂ ν₂ = 0) :
    (B (h.projN ν₁) (h.projN ν₁) = 0 ∧ B (h.projN ν₁) (h.projN ν₂) = 0 ∧
        B (h.projN ν₂) (h.projN ν₂) = 0) ↔ h.projK ν₁ = 0 ∧ h.projK ν₂ = 0 := by
  rw [h.bilin_projN_of_isotropic h11, h.bilin_projN_of_isotropic h12,
    h.bilin_projN_of_isotropic h22]
  have key : ∀ x : V, -B (h.projK x) (h.projK x) = 0 ↔ h.projK x = 0 := by
    intro x
    constructor
    · intro hx
      by_contra hne
      linarith [h.negDef _ (h.projK_mem x) hne]
    · intro hx; simp [hx]
  constructor
  · rintro ⟨a, -, c⟩
    exact ⟨(key _).mp a, (key _).mp c⟩
  · rintro ⟨a, c⟩
    simp [a, c]

/-- **Rank two: a positive image.** For an isotropic plane `⟨ν₁, ν₂⟩`, the `N`-parts span a
positive plane exactly when the `K`-parts are linearly independent (`Γ` of rank two). -/
theorem isPosPlane_projN_iff {ν₁ ν₂ : V} (h11 : B ν₁ ν₁ = 0) (h12 : B ν₁ ν₂ = 0)
    (h22 : B ν₂ ν₂ = 0) :
    IsPosPlane B (h.projN ν₁) (h.projN ν₂) ↔ LinearIndependent ℝ ![h.projK ν₁, h.projK ν₂] := by
  have hcomb : ∀ a b : ℝ, B (a • ν₁ + b • ν₂) (a • ν₁ + b • ν₂) = 0 := by
    intro a b
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, h11,
      h12, h22, h.symm ν₂ ν₁]
    ring
  have key : ∀ a b : ℝ, B (a • h.projN ν₁ + b • h.projN ν₂) (a • h.projN ν₁ + b • h.projN ν₂) =
      -B (a • h.projK ν₁ + b • h.projK ν₂) (a • h.projK ν₁ + b • h.projK ν₂) := by
    intro a b
    have := h.bilin_projN_self_of_null (hcomb a b)
    have e1 : h.projN (a • ν₁ + b • ν₂) = a • h.projN ν₁ + b • h.projN ν₂ := by
      rw [map_add, map_smul, map_smul]
    have e2 : h.projK (a • ν₁ + b • ν₂) = a • h.projK ν₁ + b • h.projK ν₂ := by
      rw [map_add, map_smul, map_smul]
    rwa [e1, e2] at this
  rw [LinearIndependent.pair_iff]
  constructor
  · intro hP s t hst
    by_contra hne
    push Not at hne
    have := hP s t (by tauto)
    rw [key, hst] at this
    simp at this
  · intro hli a b hab
    rw [key]
    have hne : a • h.projK ν₁ + b • h.projK ν₂ ≠ 0 := by
      intro h0
      have := hli a b h0
      rcases hab with ha | hb
      · exact ha this.1
      · exact hb this.2
    have hmem : a • h.projK ν₁ + b • h.projK ν₂ ∈ K :=
      K.add_mem (K.smul_mem _ (h.projK_mem _)) (K.smul_mem _ (h.projK_mem _))
    linarith [h.negDef _ hmem hne]

/-- A positive image of an isotropic plane needs `dim K ≥ 2`: the rank of `Γ` is at most
`min 2 (dim K)`. -/
theorem two_le_finrank_of_isPosPlane_projN [FiniteDimensional ℝ V] {ν₁ ν₂ : V}
    (h11 : B ν₁ ν₁ = 0) (h12 : B ν₁ ν₂ = 0) (h22 : B ν₂ ν₂ = 0)
    (hP : IsPosPlane B (h.projN ν₁) (h.projN ν₂)) : 2 ≤ finrank ℝ K := by
  have hli := (h.isPosPlane_projN_iff h11 h12 h22).mp hP
  have hli' : LinearIndependent ℝ ![(⟨h.projK ν₁, h.projK_mem _⟩ : K),
      ⟨h.projK ν₂, h.projK_mem _⟩] := by
    apply LinearIndependent.of_comp K.subtype
    convert hli using 1
    ext i
    fin_cases i <;> rfl
  simpa using hli'.fintype_card_le_finrank

/-- **The fibre over a point of type I.** For `w ∈ N` with `B(w, w) > 0`, the real null vectors
with `N`-part `w` are the vectors `w + √(B(w, w)) e` with `e ∈ K`, `q(e) = 1`. -/
theorem null_projN_eq_iff {w : V} (hw : w ∈ N) (hww : 0 < B w w) (ν : V) :
    (B ν ν = 0 ∧ h.projN ν = w) ↔
      ∃ e ∈ K, B e e = -1 ∧ ν = w + Real.sqrt (B w w) • e := by
  have hs : 0 < Real.sqrt (B w w) := Real.sqrt_pos.mpr hww
  have hsq : Real.sqrt (B w w) ^ 2 = B w w := Real.sq_sqrt hww.le
  constructor
  · rintro ⟨hν, hN⟩
    have hq := h.bilin_projN_self_of_null hν
    rw [hN] at hq
    refine ⟨(Real.sqrt (B w w))⁻¹ • h.projK ν, K.smul_mem _ (h.projK_mem ν), ?_, ?_⟩
    · simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]
      field_simp
      linarith
    · rw [smul_smul, mul_inv_cancel₀ hs.ne', one_smul, ← hN, h.projN_add_projK]
  · rintro ⟨e, he, hee, rfl⟩
    have hmem : Real.sqrt (B w w) • e ∈ K := K.smul_mem _ he
    refine ⟨?_, h.projN_add_of_mem hw hmem⟩
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
      h.orthogonal _ hw _ he, h.orthogonal' he hw, hee]
    nlinarith

end NegSplitting

end Mukai
