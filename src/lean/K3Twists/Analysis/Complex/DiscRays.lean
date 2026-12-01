/-
Copyright (c) 2026 Chris Dare. All rights reserved.
Released under the MIT license.
-/
import K3Twists.Analysis.Complex.ClosedDisc
import Mathlib.LinearAlgebra.BilinearForm.Properties

/-!
# Discs of different rays meet only at the cusp point

Let `X` be a K3 surface and `ω` a rational ample class. The large-volume disc `D̄_ω` of the ray of
`ω` is the set of points `[ℓ_τ]`, `τ ∈ ℍ ∪ ℝ ∪ {∞}`, of the mass closure. With `β = 0` a line bundle
`𝒪(D)` has the single HN vector `(1, ω·D)`, so on line bundles, in the Cayley coordinate `z` of
`Analysis/Complex/ClosedDisc.lean` and with `κ = 2/ω²`, the point of `D̄_ω` at `z` is

  `D ↦ ℓ̃_z(𝒪(D)) = ‖(1 - z) + iκ(ω·D)(1 + z)‖`         (`Complex.lineDiscProfile`).

This is the carrier of the disc profiles on the line bundles of a Néron–Severi lattice of any rank:
the lattice is an additive group `Λ` and `ω·(-)` an additive map `ℓ : Λ →+ ℝ`. The point `z = -1`
is the cusp point `[R]`, the constant `2` on line bundles (`Complex.lineDiscProfile_neg_one`).

* `Complex.eq_neg_one_of_lineDiscProfile_eq`: if `ℓ ≠ 0` and `ℓ'` is not a real multiple of `ℓ`,
  and the profiles of `(κ, ℓ)` at `z` and of `(κ', ℓ')` at `z'` are proportional on all of `Λ`,
  then `z = z' = -1`. The square of a profile is a polynomial of degree at most two in `ℓ(D)`; its
  constant part, its part of degree two and the polarization of that part give
  `|1 + z|²κ²ℓ(D)ℓ(D₁) = λ²|1 + z'|²κ'²ℓ'(D)ℓ'(D₁)`, and this forces `1 + z = 1 + z' = 0` unless
  `ℓ` and `ℓ'` are proportional.
* `Complex.lineDiscProfile_eq_smul_iff`: so two points `z, z'` of the discs of two non-proportional
  rays agree up to a positive scale exactly when both are the cusp point.
* `LinearMap.BilinForm.eq_neg_one_of_lineDiscProfile_eq`: the same for the Néron–Severi lattice
  `Λ` of a real vector space with a left-separating form, `Λ` spanning, two linearly independent
  classes `ω, ω'` of positive square and `κ = 2/ω²`, `κ' = 2/ω'²`: the discs `D̄_ω` and `D̄_ω'`
  meet only at `[R]`.

The disc of a ray depends only on the ray and not on `β`, by the change of the parameter `τ` under
a change of `β`; this file states the comparison at `β = 0` for both rays.
-/

open Metric

namespace Complex

variable {Λ : Type*} [AddCommGroup Λ]

/-- **The disc profile on line bundles.** For the additive map `ℓ = ω·(-)` on the Néron–Severi
lattice and `κ = 2/ω²`, the value at `𝒪(D)` of the point of the disc of `ω` with Cayley coordinate
`z`: `ℓ̃_z(1, ℓ(D)) = ‖(1 - z) + iκℓ(D)(1 + z)‖`. -/
noncomputable def lineDiscProfile (κ : ℝ) (ℓ : Λ →+ ℝ) (z : ℂ) (D : Λ) : ℝ :=
  discLength κ z {(1, ℓ D)}

lemma lineDiscProfile_eq (κ : ℝ) (ℓ : Λ →+ ℝ) (z : ℂ) (D : Λ) :
    lineDiscProfile κ ℓ z D = ‖(1 : ℂ) * (1 - z) + I * ((κ * ℓ D : ℝ) : ℂ) * (1 + z)‖ := by
  simp [lineDiscProfile, discLength_singleton, mul_assoc]

/-- The cusp point `z = -1` is the constant `2` on line bundles. -/
theorem lineDiscProfile_neg_one (κ : ℝ) (ℓ : Λ →+ ℝ) (D : Λ) : lineDiscProfile κ ℓ (-1) D = 2 := by
  rw [lineDiscProfile, discLength_neg_one]
  simp

/-- The square of the profile: `A - 4 Im z · κℓ(D) + |1 + z|² κ²ℓ(D)²`. -/
lemma lineDiscProfile_sq (κ : ℝ) (ℓ : Λ →+ ℝ) (z : ℂ) (D : Λ) :
    lineDiscProfile κ ℓ z D ^ 2 = ((1 - z.re) ^ 2 + z.im ^ 2) - 4 * (κ * ℓ D) * z.im +
      (κ * ℓ D) ^ 2 * ((1 + z.re) ^ 2 + z.im ^ 2) := by
  rw [lineDiscProfile_eq, normSq_disc_eq]

/-- The part of degree two of the square, read off from `D`, `-D` and `0`. -/
lemma lineDiscProfile_quad (κ : ℝ) (ℓ : Λ →+ ℝ) (z : ℂ) (D : Λ) :
    (lineDiscProfile κ ℓ z D ^ 2 + lineDiscProfile κ ℓ z (-D) ^ 2) / 2 -
        lineDiscProfile κ ℓ z 0 ^ 2 =
      ((1 + z.re) ^ 2 + z.im ^ 2) * κ ^ 2 * ℓ D ^ 2 := by
  simp only [lineDiscProfile_sq, map_neg, map_zero]
  ring

/-- `(1 + Re z)² + (Im z)² = 0` only at `z = -1`. -/
lemma eq_neg_one_of_sq_add_sq_eq_zero {z : ℂ} (h : (1 + z.re) ^ 2 + z.im ^ 2 = 0) : z = -1 := by
  have h1 : 1 + z.re = 0 := by nlinarith [sq_nonneg (1 + z.re), sq_nonneg z.im]
  have h2 : z.im = 0 := by nlinarith [sq_nonneg (1 + z.re), sq_nonneg z.im]
  apply Complex.ext <;> simp <;> linarith

/-- **Discs of different rays meet only at the cusp point.** Let `ℓ ≠ 0` and let `ℓ'` be no real
multiple of `ℓ`, and `κ, κ' ≠ 0`. If the line-bundle profiles of `(κ, ℓ)` at `z` and of `(κ', ℓ')`
at `z'` satisfy `ℓ̃_z(D) = λ ℓ̃'_{z'}(D)` for every `D`, then `z = z' = -1`. -/
theorem eq_neg_one_of_lineDiscProfile_eq {κ κ' : ℝ} {ℓ ℓ' : Λ →+ ℝ} (hκ : κ ≠ 0) (hκ' : κ' ≠ 0)
    (hℓ : ℓ ≠ 0) (hind : ∀ c : ℝ, ℓ' ≠ c • ℓ) {z z' : ℂ} {lam : ℝ}
    (h : ∀ D, lineDiscProfile κ ℓ z D = lam * lineDiscProfile κ' ℓ' z' D) : z = -1 ∧ z' = -1 := by
  set B := (1 + z.re) ^ 2 + z.im ^ 2 with hB
  set B' := (1 + z'.re) ^ 2 + z'.im ^ 2 with hB'
  have hsq : ∀ D, lineDiscProfile κ ℓ z D ^ 2 = lam ^ 2 * lineDiscProfile κ' ℓ' z' D ^ 2 :=
    fun D ↦ by rw [h D, mul_pow]
  -- the parts of degree two agree up to `λ²`
  have hquad : ∀ D, B * κ ^ 2 * ℓ D ^ 2 = lam ^ 2 * (B' * κ' ^ 2 * ℓ' D ^ 2) := fun D ↦ by
    rw [← lineDiscProfile_quad, ← lineDiscProfile_quad, hsq, hsq, hsq]
    ring
  -- and so do their polarizations
  have hpol : ∀ D D₁, B * κ ^ 2 * (ℓ D * ℓ D₁) = lam ^ 2 * (B' * κ' ^ 2 * (ℓ' D * ℓ' D₁)) :=
    fun D D₁ ↦ by
      have h1 := hquad (D + D₁)
      have h2 := hquad D
      have h3 := hquad D₁
      simp only [map_add] at h1
      linear_combination (h1 - h2 - h3) / 2
  obtain ⟨D₁, hD₁⟩ : ∃ D₁, ℓ D₁ ≠ 0 := by
    by_contra hne
    push Not at hne
    exact hℓ (AddMonoidHom.ext hne)
  have hℓ' : ℓ' ≠ 0 := by simpa using hind 0
  obtain ⟨D₂, hD₂⟩ : ∃ D₂, ℓ' D₂ ≠ 0 := by
    by_contra hne
    push Not at hne
    exact hℓ' (AddMonoidHom.ext hne)
  -- if `λ² B' κ'² ℓ'(D₁) ≠ 0`, then `ℓ'` is a multiple of `ℓ`
  have hzero : lam ^ 2 * (B' * κ' ^ 2) * ℓ' D₁ = 0 := by
    by_contra hne
    refine hind (B * κ ^ 2 * ℓ D₁ / (lam ^ 2 * (B' * κ' ^ 2) * ℓ' D₁)) (AddMonoidHom.ext fun D ↦ ?_)
    simp only [AddMonoidHom.smul_apply, smul_eq_mul]
    rw [div_mul_eq_mul_div, eq_div_iff hne]
    linear_combination -(hpol D D₁)
  have hBz : B = 0 := by
    have := hpol D₁ D₁
    have h0 : B * κ ^ 2 * (ℓ D₁ * ℓ D₁) = 0 := by linear_combination this + ℓ' D₁ * hzero
    have hκ2 : κ ^ 2 * (ℓ D₁ * ℓ D₁) ≠ 0 := by positivity
    have : B * (κ ^ 2 * (ℓ D₁ * ℓ D₁)) = 0 := by linear_combination h0
    exact (mul_eq_zero.1 this).resolve_right hκ2
  have hz : z = -1 := eq_neg_one_of_sq_add_sq_eq_zero hBz
  refine ⟨hz, ?_⟩
  -- now `λ² B' κ'² ℓ'(D)² = 0` for every `D`
  have h2 := hquad D₂
  rw [hBz] at h2
  have hlB : lam ^ 2 * B' = 0 := by
    have : lam ^ 2 * B' * (κ' ^ 2 * ℓ' D₂ ^ 2) = 0 := by linear_combination -h2
    exact (mul_eq_zero.1 this).resolve_right (by positivity)
  -- `λ ≠ 0`, since the profile at `z = -1` is `2`
  have hlam : lam ≠ 0 := by
    intro hl
    have := h 0
    rw [hz, lineDiscProfile_neg_one, hl, zero_mul] at this
    norm_num at this
  have hB'0 : B' = 0 := (mul_eq_zero.1 hlB).resolve_left (pow_ne_zero 2 hlam)
  exact eq_neg_one_of_sq_add_sq_eq_zero hB'0

/-- **Two discs, one common point.** For `ℓ ≠ 0`, `ℓ'` no real multiple of `ℓ` and `κ, κ' ≠ 0`,
the profiles at `z` and `z'` agree up to a positive scale iff both are the cusp point `[R]`. -/
theorem lineDiscProfile_eq_smul_iff {κ κ' : ℝ} {ℓ ℓ' : Λ →+ ℝ} (hκ : κ ≠ 0) (hκ' : κ' ≠ 0)
    (hℓ : ℓ ≠ 0) (hind : ∀ c : ℝ, ℓ' ≠ c • ℓ) {z z' : ℂ} :
    (∃ lam : ℝ, 0 < lam ∧ ∀ D, lineDiscProfile κ ℓ z D = lam * lineDiscProfile κ' ℓ' z' D) ↔
      z = -1 ∧ z' = -1 := by
  constructor
  · rintro ⟨lam, -, h⟩
    exact eq_neg_one_of_lineDiscProfile_eq hκ hκ' hℓ hind h
  · rintro ⟨rfl, rfl⟩
    exact ⟨1, one_pos, fun D ↦ by rw [lineDiscProfile_neg_one, lineDiscProfile_neg_one, one_mul]⟩

end Complex

namespace LinearMap.BilinForm

open Complex

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- The additive map `D ↦ ω·D` on a subgroup `Λ` of `V`, for a bilinear form `b`. -/
def pairingOn (b : LinearMap.BilinForm ℝ V) (Λ : AddSubgroup V) (ω : V) : Λ →+ ℝ :=
  (b ω).toAddMonoidHom.comp Λ.subtype

@[simp]
lemma pairingOn_apply (b : LinearMap.BilinForm ℝ V) (Λ : AddSubgroup V) (ω : V) (D : Λ) :
    pairingOn b Λ ω D = b ω D := rfl

/-- If `Λ` spans `V` and `b` is left-separating (as a nondegenerate form is), then `ω·(-)` on `Λ`
determines `ω`: a relation `ω'·(-) = c ω·(-)` on `Λ` gives `ω' = c ω`. -/
lemma eq_smul_of_pairingOn_eq {b : LinearMap.BilinForm ℝ V}
    (hb : LinearMap.SeparatingLeft b) {Λ : AddSubgroup V}
    (hΛ : Submodule.span ℝ (Λ : Set V) = ⊤) {ω ω' : V} {c : ℝ}
    (h : pairingOn b Λ ω' = c • pairingOn b Λ ω) : ω' = c • ω := by
  have hlin : b ω' = c • b ω := by
    refine LinearMap.ext_on hΛ fun D hD ↦ ?_
    have := DFunLike.congr_fun h ⟨D, hD⟩
    simpa using this
  have : ω' - c • ω = 0 := by
    refine hb _ fun n ↦ ?_
    rw [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, hlin, LinearMap.smul_apply,
      sub_self]
  exact sub_eq_zero.1 this

/-- **Discs of two rays of a Néron–Severi lattice meet only at `[R]`.** Let `b` be a
left-separating form on `V = NS(X)_ℝ` (the intersection form is nondegenerate), `Λ` a subgroup
spanning `V` (the classes of line bundles), and `ω, ω'` linearly independent of positive square.
With `κ = 2/ω²` and `κ' = 2/ω'²`, if the line-bundle profiles of the disc points `z` of `D̄_ω` and
`z'` of `D̄_ω'` are proportional, then both are the cusp point. -/
theorem eq_neg_one_of_lineDiscProfile_eq {b : LinearMap.BilinForm ℝ V}
    (hb : LinearMap.SeparatingLeft b) {Λ : AddSubgroup V}
    (hΛ : Submodule.span ℝ (Λ : Set V) = ⊤) {ω ω' : V}
    (hind : LinearIndependent ℝ ![ω, ω']) (hω : 0 < b ω ω) (hω' : 0 < b ω' ω') {z z' : ℂ}
    {lam : ℝ}
    (h : ∀ D, lineDiscProfile (2 / b ω ω) (pairingOn b Λ ω) z D =
      lam * lineDiscProfile (2 / b ω' ω') (pairingOn b Λ ω') z' D) :
    z = -1 ∧ z' = -1 := by
  have hω0 : ω ≠ 0 := hind.ne_zero 0
  refine Complex.eq_neg_one_of_lineDiscProfile_eq (by positivity) (by positivity) ?_ ?_ h
  · intro h0
    have : ω = (0 : ℝ) • ω := eq_smul_of_pairingOn_eq hb hΛ (by rw [h0, zero_smul])
    exact hω0 (by simpa using this)
  · intro c hc
    have := eq_smul_of_pairingOn_eq hb hΛ hc
    rw [LinearIndependent.pair_iff] at hind
    have := hind (-c) 1 (by rw [this]; module)
    exact one_ne_zero this.2

end LinearMap.BilinForm
