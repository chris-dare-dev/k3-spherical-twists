/-
Copyright (c) 2026 Chris Dare. All rights reserved.
Released under the MIT license.
-/
import K3Twists.LinearAlgebra.Lattice.Arrangement.SignatureTwoOne
import Mathlib.Data.Set.Card
import Mathlib.Topology.Algebra.Module.Basic
import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Visibility in the Klein model of a form of signature `(2, 1)`

Let `B` be a symmetric form on a real space `V`. A vector `x` of negative square is a point `[x]`
of the projective space of negative lines; for `B` of signature `(2, 1)` these lines form a
hyperbolic disc whose geodesics are straight in the Klein model, and the straight segment from
`[x]` to `[δ]`, for `x` and `δ` in one half of the negative cone, is the set of lines of the
vectors `l x + m δ` with `l, m ≥ 0`. A **hole** is the line of a root, a vector of square `-2`.

This file states the lattice part of the lemma "visibility on the cover" for any such form and
any set `R` of roots, with no chart. In the rank-one chart `U ⊕ ⟨2d⟩` of a K3 surface of Picard
rank one the same statements are those of `AlgebraicGeometry.K3.PicardRankOne`, where the
segment is the straight segment from `p` to the puncture of `δ` (`puncture_mem_segment_iff`).

## Segments and obstacles

* `Mukai.OnSegment x δ v`: `v = l x + m δ` with `l, m ≥ 0`;
* `Mukai.SegmentClear R x δ`: every root of `R` on the segment from `x` to `δ` is `δ`;
  `Mukai.obstacles R x δ` is the set of the other roots on it;
* `Mukai.onSegment_bounds`: a root `l x + m δ` on the segment has `m ≤ 1` and
  `l ≤ 1 + 2/(-B(x, x))`, when `B(x, δ) ≤ 0`;
* `Mukai.finite_obstacles`: **only finitely many holes obstruct a segment** when `R` is locally
  finite (its trace on every compact set is finite), for instance the roots of a lattice;
* `Mukai.obstacles_ssubset`: an obstacle `δ'` on the way to `δ` sees fewer obstacles than `δ`,
  so `Mukai.exists_first_obstacle`: **an obstructed segment has a first obstacle**, whose own
  segment is clear.

## The classes on a clear segment

* `Mukai.charge_eq_mul_of_onSegment`: for a charge `Z` vanishing on `x`, an obstacle `δ'` has
  `Z(δ') = μ Z(δ)` with `μ > 0`; `Mukai.apply_neg_of_onSegment`: it pairs negatively with `δ`
  when `B(x, δ) < 0`. Together these contradict `Hom`-vanishing between stable objects of one
  phase;
* `Mukai.eq_singleton_of_segmentClear`: **a sum of roots on a clear segment is a single root.**
  If the segment to `δ` is clear, `ker Z = ℝx`, and `δ = Σ δ_i` is a sum of roots of `R` whose
  charges are positive multiples of `Z(δ)`, the sum has one term.

## Rays to an isotropic vector

* `Mukai.RayClear R x w`: no root lies on the ray from `[x]` to the boundary point `[w]` of an
  isotropic vector `w`;
* `Mukai.finite_rayObstacles`: when every root pairs integrally with `w`, only finitely many
  holes obstruct the ray. The integrality is needed: the roots on the ray are
  `l x + m w` with `l (-B(x, w)) ≤ 1/m`, so they accumulate at the boundary unless `l` is
  bounded below, which `B(w, l x + m w) = l B(x, w) ∈ ℤ ∖ {0}` gives;
* `Mukai.exists_first_rayObstacle`: an obstructed ray has a first obstacle with a clear segment.

No signature hypothesis is needed for these statements: signature `(2, 1)` enters only in the
choice of a half of the negative cone (`Mukai.apply_neg_of_same_half`).

## References

Bayer–Bridgeland, arXiv:1310.8266, §§2, 5 (the rank-one case); Bayer–Lahoz–Macrì–Nuer–Perry–
Stellari, *Stability conditions in families*, Theorem 29.1 (path lifting for the Kuznetsov
component of a cubic fourfold).

## Tags

hole, root, visibility, Klein model, signature, obstacle
-/

open Module

namespace Mukai

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-! ### Segments -/

section Segment

/-- `v` lies on the closed cone spanned by `x` and `δ`: `v = l x + m δ` with `l, m ≥ 0`. For `x`
and `δ` of negative square in one half of the negative cone, the line of a nonzero such `v` is a
point of the straight segment from `[x]` to `[δ]` in the Klein model. -/
def OnSegment (x δ v : V) : Prop :=
  ∃ l m : ℝ, 0 ≤ l ∧ 0 ≤ m ∧ v = l • x + m • δ

/-- **Visibility of a hole.** Every root of `R` on the segment from `x` to `δ` is `δ`. Since `R`
is meant to be symmetric, this covers both representatives of a hole. -/
def SegmentClear (R : Set V) (x δ : V) : Prop :=
  ∀ δ' ∈ R, OnSegment x δ δ' → δ' = δ

/-- The obstacles on the way from `x` to `δ`: the roots of `R` on the segment other than `δ`. -/
def obstacles (R : Set V) (x δ : V) : Set V :=
  {δ' | δ' ∈ R ∧ OnSegment x δ δ' ∧ δ' ≠ δ}

theorem segmentClear_iff_obstacles_eq_empty {R : Set V} {x δ : V} :
    SegmentClear R x δ ↔ obstacles R x δ = ∅ := by
  constructor
  · intro h
    ext v
    simp only [obstacles, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    rintro ⟨hv, hs, hne⟩
    exact hne (h v hv hs)
  · intro h δ' hδ' hs
    by_contra hne
    have : δ' ∈ obstacles R x δ := ⟨hδ', hs, hne⟩
    rw [h] at this
    exact this

theorem onSegment_right (x δ : V) : OnSegment x δ δ :=
  ⟨0, 1, le_rfl, zero_le_one, by simp⟩

/-- Segments are nested: a point on the segment from `x` to a point of the segment from `x` to
`δ` lies on the segment from `x` to `δ`. -/
theorem OnSegment.trans {x δ δ' v : V} (h : OnSegment x δ δ') (h' : OnSegment x δ' v) :
    OnSegment x δ v := by
  obtain ⟨l, m, hl, hm, rfl⟩ := h
  obtain ⟨l', m', hl', hm', rfl⟩ := h'
  exact ⟨l' + m' * l, m' * m, by positivity, by positivity, by module⟩

variable (B : LinearMap.BilinForm ℝ V)

theorem apply_smul_add_smul (hB : ∀ x y, B x y = B y x) (x δ : V) (l m : ℝ) :
    B (l • x + m • δ) (l • x + m • δ) = l ^ 2 * B x x + 2 * l * m * B x δ + m ^ 2 * B δ δ := by
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, hB δ x]
  ring

lemma ne_zero_of_apply_self_neg {x : V} (hx : B x x < 0) : x ≠ 0 := by
  rintro rfl
  simp at hx

/-- **Bounds on an obstacle.** A root `l x + m δ` on the segment from `x` to the root `δ`, with
`B(x, x) < 0` and `B(x, δ) ≤ 0`, has `m ≤ 1` and `l ≤ 1 + 2/(-B(x, x))`: all three terms of
`l²B(x, x) + 2lmB(x, δ) - 2m² = -2` are nonpositive. -/
theorem onSegment_bounds (hB : ∀ x y, B x y = B y x) {x δ v : V} (hx : B x x < 0)
    (hxδ : B x δ ≤ 0) (hδ : B δ δ = -2) (hv : B v v = -2) (h : OnSegment x δ v) :
    ∃ l m : ℝ, 0 ≤ l ∧ l ≤ 1 + 2 / -B x x ∧ 0 ≤ m ∧ m ≤ 1 ∧ v = l • x + m • δ := by
  obtain ⟨l, m, hl, hm, rfl⟩ := h
  rw [apply_smul_add_smul B hB, hδ] at hv
  have hlm : 0 ≤ l * m := mul_nonneg hl hm
  have h1 : l ^ 2 * B x x ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (sq_nonneg l) hx.le
  have h2 : 2 * l * m * B x δ ≤ 0 := by
    have : 0 ≤ 2 * l * m := by positivity
    exact mul_nonpos_of_nonneg_of_nonpos this hxδ
  refine ⟨l, m, hl, ?_, hm, ?_, rfl⟩
  · set N := -B x x with hN
    have hNpos : 0 < N := by linarith
    have hlN : l ^ 2 * N ≤ 2 := by nlinarith
    have h2N : 0 ≤ 2 / N := div_nonneg zero_le_two hNpos.le
    rcases le_or_gt l 1 with hl1 | hl1
    · linarith
    · have : l * N ≤ 2 := by nlinarith
      have : l ≤ 2 / N := (le_div_iff₀ hNpos).mpr this
      linarith
  · nlinarith

section Finite

variable [TopologicalSpace V] [IsTopologicalAddGroup V] [ContinuousSMul ℝ V]

/-- **Finitely many holes obstruct a segment.** If `R` is a locally finite set of roots, only
finitely many roots of `R` lie on the segment from `x` to a root `δ`, for `B(x, x) < 0` and
`B(x, δ) ≤ 0`: by `onSegment_bounds` they lie in the compact image of a rectangle. -/
theorem finite_onSegment (hB : ∀ x y, B x y = B y x) {R : Set V} (hR : ∀ v ∈ R, B v v = -2)
    (hfin : ∀ K : Set V, IsCompact K → (R ∩ K).Finite) {x δ : V} (hx : B x x < 0)
    (hxδ : B x δ ≤ 0) (hδ : B δ δ = -2) : {v | v ∈ R ∧ OnSegment x δ v}.Finite := by
  set K := (fun p : ℝ × ℝ => p.1 • x + p.2 • δ) ''
    (Set.Icc 0 (1 + 2 / -B x x) ×ˢ Set.Icc 0 1)
  have hK : IsCompact K :=
    (isCompact_Icc.prod isCompact_Icc).image (by fun_prop)
  refine (hfin K hK).subset ?_
  rintro v ⟨hv, hs⟩
  obtain ⟨l, m, hl, hl', hm, hm', rfl⟩ := onSegment_bounds B hB hx hxδ hδ (hR _ hv) hs
  exact ⟨hv, (l, m), ⟨⟨hl, hl'⟩, ⟨hm, hm'⟩⟩, rfl⟩

/-- **Finitely many obstacles.** -/
theorem finite_obstacles (hB : ∀ x y, B x y = B y x) {R : Set V} (hR : ∀ v ∈ R, B v v = -2)
    (hfin : ∀ K : Set V, IsCompact K → (R ∩ K).Finite) {x δ : V} (hx : B x x < 0)
    (hxδ : B x δ ≤ 0) (hδ : B δ δ = -2) : (obstacles R x δ).Finite :=
  (finite_onSegment B hB hR hfin hx hxδ hδ).subset fun _ hv => ⟨hv.1, hv.2.1⟩

end Finite

/-- **Two roots on each other's segments are equal**, when no root lies on the line of `x`:
`δ' = l x + m δ` and `δ = l' x + m' δ'` give `(1 - m'm) δ = (l' + m'l) x`, so `m'm = 1`,
`l = l' = 0` and `δ' = m δ` with `m² = 1`. -/
theorem eq_of_onSegment_of_onSegment {x δ δ' : V}
    (hx : B x x < 0) (hxδ : ∀ t : ℝ, t • x ≠ δ) (hδ : B δ δ = -2) (hδ' : B δ' δ' = -2)
    (h : OnSegment x δ δ') (h' : OnSegment x δ' δ) : δ' = δ := by
  obtain ⟨l, m, hl, hm, rfl⟩ := h
  obtain ⟨l', m', hl', hm', heq⟩ := h'
  have key : (1 - m' * m) • δ = (l' + m' * l) • x := by
    calc (1 - m' * m) • δ = δ - (m' * m) • δ := by module
      _ = l' • x + m' • (l • x + m • δ) - (m' * m) • δ := by rw [← heq]
      _ = (l' + m' * l) • x := by module
  by_cases h1 : 1 - m' * m = 0
  · rw [h1, zero_smul, eq_comm, smul_eq_zero] at key
    have hl0 : l' + m' * l = 0 := key.resolve_right (ne_zero_of_apply_self_neg B hx)
    have hm'0 : 0 < m' := by
      rcases hm'.lt_or_eq with h | h
      · exact h
      · rw [← h] at h1; norm_num at h1
    have hl : l = 0 := by
      have : m' * l = 0 := by nlinarith [mul_nonneg hm' hl]
      exact (mul_eq_zero.mp this).resolve_left hm'0.ne'
    subst hl
    rw [zero_smul, zero_add] at hδ' ⊢
    have : B (m • δ) (m • δ) = m ^ 2 * B δ δ := by
      simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]; ring
    rw [this, hδ] at hδ'
    have hm1 : m = 1 := by nlinarith
    rw [hm1, one_smul]
  · exfalso
    apply hxδ ((1 - m' * m)⁻¹ * (l' + m' * l))
    rw [mul_smul, ← key, smul_smul, inv_mul_cancel₀ h1, one_smul]

/-- **Obstacles see fewer obstacles.** If `δ'` obstructs the segment from `x` to `δ`, every
obstacle on the way to `δ'` obstructs the way to `δ`, and `δ'` itself does not obstruct its own
segment. -/
theorem obstacles_ssubset {R : Set V} (hR : ∀ v ∈ R, B v v = -2)
    {x δ δ' : V} (hRx : ∀ v ∈ R, ∀ t : ℝ, t • x ≠ v) (hx : B x x < 0)
    (h : δ' ∈ obstacles R x δ) : obstacles R x δ' ⊂ obstacles R x δ := by
  refine ⟨?_, fun hsup => (hsup h).2.2 rfl⟩
  rintro v ⟨hv, hs, hne⟩
  refine ⟨hv, h.2.1.trans hs, ?_⟩
  rintro rfl
  exact h.2.2 (eq_of_onSegment_of_onSegment B hx (hRx _ hv) (hR _ hv) (hR _ h.1) h.2.1 hs)

/-- **The first obstacle.** If the segment from `x` to `δ` is obstructed and its obstacles are
finite in number (`finite_obstacles`), some obstacle `δ'` is seen from `x` along a clear segment:
take one with the fewest obstacles of its own (`obstacles_ssubset`). -/
theorem exists_first_obstacle {R : Set V}
    (hR : ∀ v ∈ R, B v v = -2) {x δ : V} (hRx : ∀ v ∈ R, ∀ t : ℝ, t • x ≠ v) (hx : B x x < 0)
    (hfin : (obstacles R x δ).Finite) (h : ¬SegmentClear R x δ) :
    ∃ δ' ∈ obstacles R x δ, SegmentClear R x δ' := by
  have hne : (obstacles R x δ).Nonempty := by
    rw [segmentClear_iff_obstacles_eq_empty] at h
    exact Set.nonempty_iff_ne_empty.mpr h
  obtain ⟨δ₁, h₁, hmin⟩ := Set.exists_min_image _ (fun v => (obstacles R x v).ncard) hfin hne
  refine ⟨δ₁, h₁, ?_⟩
  by_contra hc
  rw [segmentClear_iff_obstacles_eq_empty, ← Ne, ← Set.nonempty_iff_ne_empty] at hc
  obtain ⟨δ₂, h₂⟩ := hc
  have hsub := obstacles_ssubset B hR hRx hx h₁
  have hss := obstacles_ssubset B hR hRx hx h₂
  have hlt := Set.ncard_lt_ncard hss (hfin.subset hsub.1)
  have := hmin δ₂ (hsub.1 h₂)
  omega

/-! ### Charges and pairings of obstacles -/

/-- **An obstacle has a charge on the ray of `Z(δ)`.** If `Z(x) = 0` and no root of `R` lies on
the line of `x`, a root `δ' = l x + m δ` on the segment has `Z(δ') = m Z(δ)` with `m > 0`. -/
theorem charge_eq_mul_of_onSegment (Z : V →ₗ[ℝ] ℂ) {x δ v : V} (hZx : Z x = 0)
    (hvx : ∀ t : ℝ, t • x ≠ v) (h : OnSegment x δ v) : ∃ μ : ℝ, 0 < μ ∧ Z v = μ * Z δ := by
  obtain ⟨l, m, hl, hm, rfl⟩ := h
  refine ⟨m, lt_of_le_of_ne hm ?_, by simp [hZx, Complex.real_smul]⟩
  rintro rfl
  exact hvx l (by simp)

/-- **An obstacle pairs negatively with the root it hides**, when `B(x, δ) < 0`: `B(δ, l x + m δ)
= l B(x, δ) - 2m`. -/
theorem apply_neg_of_onSegment (hB : ∀ x y, B x y = B y x) {x δ v : V} (hxδ : B x δ < 0)
    (hδ : B δ δ = -2) (hv : v ≠ 0) (h : OnSegment x δ v) : B δ v < 0 := by
  obtain ⟨l, m, hl, hm, rfl⟩ := h
  simp only [map_add, map_smul, smul_eq_mul, hδ, hB δ x]
  rcases hm.lt_or_eq with hm | rfl
  · nlinarith [mul_nonpos_of_nonneg_of_nonpos hl hxδ.le]
  · rcases hl.lt_or_eq with hl | rfl
    · nlinarith
    · simp at hv

/-- **A sum of roots on a clear segment is a single root** (the lattice step of "visibility on
the cover"). Let the segment from `x` to the root `δ` be clear, with `B(x, δ) < 0`, and let a
charge `Z` have kernel the line of `x` and `Z(δ) ≠ 0`. If `δ = Σ δ_i` is a sum of roots of `R`
whose charges are positive multiples of `Z(δ)`, the sum is the single term `δ`. Write
`δ_i = μ_i δ + t_i x`; then `Σ μ_i = 1` and `Σ t_i = 0`. A positive `t_i` puts `δ_i` on the
segment, so `δ_i = δ` and `t_i = 0`; hence all `t_i` vanish, every `δ_i = μ_i δ` is `δ`, and
there is one term. -/
theorem eq_singleton_of_segmentClear (hB : ∀ x y, B x y = B y x) {R : Set V}
    (hR : ∀ v ∈ R, B v v = -2) {x δ : V} (hxδ : B x δ < 0) (hδ : B δ δ = -2)
    (Z : V →ₗ[ℝ] ℂ) (hker : ∀ v, Z v = 0 → ∃ t : ℝ, v = t • x) (hZδ : Z δ ≠ 0)
    (hclear : SegmentClear R x δ) {L : List V} (hL : ∀ v ∈ L, v ∈ R) (hsum : L.sum = δ)
    (hcharge : ∀ v ∈ L, ∃ μ : ℝ, 0 < μ ∧ Z v = μ * Z δ) : L = [δ] := by
  -- the coefficient of `δ`, as a real-linear functional
  set g : V →ₗ[ℝ] ℝ := Complex.reLm.comp ((Z δ)⁻¹ • Z) with hg
  have hgv : ∀ v, g v = ((Z δ)⁻¹ * Z v).re := fun v => rfl
  have hgδ : g δ = 1 := by rw [hgv, inv_mul_cancel₀ hZδ, Complex.one_re]
  choose! μ hμ hZμ using hcharge
  have hgμ : ∀ v ∈ L, g v = μ v := by
    intro v hv
    rw [hgv, hZμ v hv, ← mul_assoc, mul_comm _ (μ v : ℂ), mul_assoc, inv_mul_cancel₀ hZδ, mul_one,
      Complex.ofReal_re]
  -- the coefficient of `x`
  have hdec : ∀ v ∈ L, ∃ t : ℝ, v = μ v • δ + t • x := by
    intro v hv
    obtain ⟨t, ht⟩ := hker (v - μ v • δ)
      (by rw [map_sub, map_smul, hZμ v hv, Complex.real_smul, sub_self])
    exact ⟨t, by rw [← ht]; abel⟩
  choose! t ht using hdec
  -- `s(v) = B(δ, v) + 2 g(v)` is linear, vanishes on `δ`, and is `t(v) B(x, δ)` on the terms
  set s : V →ₗ[ℝ] ℝ := B δ + (2 : ℝ) • g with hs
  have hsv : ∀ v ∈ L, s v = t v * B x δ := by
    intro v hv
    have hBv : B δ v = μ v * -2 + t v * B x δ := by
      have := congrArg (B δ) (ht v hv)
      rw [this]
      simp only [map_add, map_smul, smul_eq_mul, hδ, hB δ x]
    simp only [hs, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, hgμ v hv, hBv]
    ring
  have hsum0 : (L.map s).sum = 0 := by
    rw [← map_list_sum, hsum]
    simp only [hs, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, hgδ, hδ]
    norm_num
  -- each `t(v) ≤ 0`
  have ht0 : ∀ v ∈ L, t v ≤ 0 := by
    intro v hv
    by_contra hpos
    push Not at hpos
    have hon : OnSegment x δ v :=
      ⟨t v, μ v, hpos.le, (hμ v hv).le, by
        have := ht v hv
        conv_lhs => rw [this]
        abel⟩
    have hvδ := hclear v (hL v hv) hon
    have : s v = 0 := by
      rw [hvδ]
      simp only [hs, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, hgδ, hδ]
      norm_num
    rw [hsv v hv] at this
    rcases mul_eq_zero.mp this with h | h
    · linarith
    · linarith
  have hsnn : ∀ y ∈ L.map s, 0 ≤ y := by
    intro y hy
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hy
    rw [hsv v hv]
    exact mul_nonneg_of_nonpos_of_nonpos (ht0 v hv) hxδ.le
  have hs0 := fun y (hy : y ∈ L.map s) => List.all_zero_of_le_zero_le_of_sum_eq_zero hsnn hsum0 hy
  -- so every term is `δ`
  have hall : ∀ v ∈ L, v = δ := by
    intro v hv
    have hsv0 : s v = 0 := hs0 _ (List.mem_map_of_mem hv)
    rw [hsv v hv] at hsv0
    have htv : t v = 0 := (mul_eq_zero.mp hsv0).resolve_right hxδ.ne
    have hv' : v = μ v • δ := by
      have := ht v hv
      rwa [htv, zero_smul, add_zero] at this
    have hroot := hR v (hL v hv)
    rw [hv'] at hroot
    simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, hδ] at hroot
    have : μ v = 1 := by nlinarith [hμ v hv]
    rw [hv', this, one_smul]
  have hrep : L = List.replicate L.length δ := List.eq_replicate_iff.mpr ⟨rfl, hall⟩
  have hlen : L.length = 1 := by
    have h1 : g L.sum = 1 := by rw [hsum, hgδ]
    rw [hrep, List.sum_replicate, map_nsmul, hgδ, nsmul_eq_mul, mul_one] at h1
    exact_mod_cast h1
  rw [hrep, hlen, List.replicate_one]

/-! ### Rays to an isotropic vector -/

/-- **Visibility of a boundary point.** No root of `R` lies on the ray from `x` towards the
boundary point `[w]` of an isotropic vector `w`. -/
def RayClear (R : Set V) (x w : V) : Prop :=
  ∀ δ' ∈ R, ¬OnSegment x w δ'

section Ray

variable [TopologicalSpace V] [IsTopologicalAddGroup V] [ContinuousSMul ℝ V]

/-- **Finitely many holes obstruct a ray to an integral isotropic vector.** Let `w` be isotropic
with `B(x, w) < 0`, and let every root of the locally finite set `R` pair integrally with `w`.
A root `l x + m w` on the ray has `B(w, ·) = l B(x, w)`, a nonzero integer, so
`l (-B(x, w)) ≥ 1`; then `l²B(x, x) + 2lmB(x, w) = -2` bounds `m ≤ 1` and
`l ≤ 1 + 2/(-B(x, x))`. -/
theorem finite_rayObstacles (hB : ∀ x y, B x y = B y x) {R : Set V}
    (hR : ∀ v ∈ R, B v v = -2) (hfin : ∀ K : Set V, IsCompact K → (R ∩ K).Finite) {x w : V}
    (hx : B x x < 0) (hw : B w w = 0) (hxw : B x w < 0) (hint : ∀ v ∈ R, ∃ n : ℤ, B w v = n) :
    {v | v ∈ R ∧ OnSegment x w v}.Finite := by
  set K := (fun p : ℝ × ℝ => p.1 • x + p.2 • w) ''
    (Set.Icc 0 (1 + 2 / -B x x) ×ˢ Set.Icc 0 1)
  have hK : IsCompact K :=
    (isCompact_Icc.prod isCompact_Icc).image (by fun_prop)
  refine (hfin K hK).subset ?_
  rintro v ⟨hv, l, m, hl, hm, rfl⟩
  refine ⟨hv, (l, m), ⟨⟨hl, ?_⟩, ⟨hm, ?_⟩⟩, rfl⟩ <;>
  · have hroot := hR _ hv
    rw [apply_smul_add_smul B hB, hw] at hroot
    obtain ⟨n, hn⟩ := hint _ hv
    have hBw : B w (l • x + m • w) = l * B x w := by
      simp only [map_add, map_smul, smul_eq_mul, hw, hB w x]; ring
    rw [hBw] at hn
    have hl0 : 0 < l := by
      rcases hl.lt_or_eq with h | rfl
      · exact h
      · norm_num at hroot
    have hn0 : n < 0 := by
      have : l * B x w < 0 := mul_neg_of_pos_of_neg hl0 hxw
      rw [hn] at this
      exact_mod_cast this
    have hn1 : (n : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hn0
    have hlw : 1 ≤ l * -B x w := by linarith
    first
    | (set N := -B x x with hN
       have hNpos : 0 < N := by linarith
       have hlN : l ^ 2 * N ≤ 2 := by nlinarith [mul_nonneg hl hm]
       have h2N : 0 ≤ 2 / N := div_nonneg zero_le_two hNpos.le
       rcases le_or_gt l 1 with hl1 | hl1
       · linarith
       · have : l * N ≤ 2 := by nlinarith
         have : l ≤ 2 / N := (le_div_iff₀ hNpos).mpr this
         linarith)
    | nlinarith [mul_nonneg hl hm, sq_nonneg l]

end Ray

/-- **The first obstacle on a ray.** If the ray from `x` to `w` is obstructed and only finitely
many roots lie on it (`finite_rayObstacles`), some root on it is seen from `x` along a clear
segment. -/
theorem exists_first_rayObstacle {R : Set V}
    (hR : ∀ v ∈ R, B v v = -2) {x w : V} (hRx : ∀ v ∈ R, ∀ t : ℝ, t • x ≠ v) (hx : B x x < 0)
    (hfin : {v | v ∈ R ∧ OnSegment x w v}.Finite) (h : ¬RayClear R x w) :
    ∃ δ' ∈ R, OnSegment x w δ' ∧ SegmentClear R x δ' := by
  have hne : {v | v ∈ R ∧ OnSegment x w v}.Nonempty := by
    simp only [RayClear, not_forall, not_not] at h
    obtain ⟨δ', hδ', hs⟩ := h
    exact ⟨δ', hδ', hs⟩
  obtain ⟨δ₁, h₁, hmin⟩ := Set.exists_min_image _ (fun v => (obstacles R x v).ncard) hfin hne
  refine ⟨δ₁, h₁.1, h₁.2, ?_⟩
  by_contra hc
  rw [segmentClear_iff_obstacles_eq_empty, ← Ne, ← Set.nonempty_iff_ne_empty] at hc
  obtain ⟨δ₂, h₂⟩ := hc
  have hsub : obstacles R x δ₁ ⊆ {v | v ∈ R ∧ OnSegment x w v} :=
    fun v hv => ⟨hv.1, h₁.2.trans hv.2.1⟩
  have hss := obstacles_ssubset B hR hRx hx h₂
  have hlt := Set.ncard_lt_ncard hss (hfin.subset hsub)
  have := hmin δ₂ (hsub h₂)
  omega

end Segment

/-! ### Halves in signature `(2, 1)` -/

/-- **One half of the negative cone.** In signature `(2, 1)`, if `x` and `δ` are both in the half
`B(x₀, ·) < 0` of a vector `x₀` of negative square, and `x` has negative square, then
`B(x, δ) < 0` (`apply_nonpos_of_same_half`). This is the hypothesis `B(x, δ) < 0` of the
statements above for a period point `[x]` and a hole on its side. -/
theorem apply_neg_of_same_half [FiniteDimensional ℝ V] (B : LinearMap.BilinForm ℝ V)
    (hB : ∀ x y, B x y = B y x) (hV : finrank ℝ V = 3) (hsig : sigPos B.toQuadraticMap = 2)
    {x₀ x δ : V}
    (hx₀ : B x₀ x₀ < 0) (hx : B x x < 0) (hδ : B δ δ ≤ 0) (hx₀x : B x₀ x < 0)
    (hx₀δ : B x₀ δ < 0) : B x δ < 0 :=
  (apply_nonpos_of_same_half B hB hV hsig hx₀ hx.le hδ hx₀x hx₀δ).2 hx

/-- **The half of a root.** In signature `(2, 1)`, a root `δ` lies in exactly one half of the
negative cone named by `x₀`: `B(x₀, δ) ≠ 0` (`apply_ne_zero_of_nonpos`). -/
theorem apply_root_ne_zero [FiniteDimensional ℝ V] (B : LinearMap.BilinForm ℝ V)
    (hB : ∀ x y, B x y = B y x) (hV : finrank ℝ V = 3) (hsig : sigPos B.toQuadraticMap = 2)
    {x₀ δ : V}
    (hx₀ : B x₀ x₀ < 0) (hδ : B δ δ = -2) : B x₀ δ ≠ 0 :=
  apply_ne_zero_of_nonpos B hB hV hsig hx₀ (by rw [hδ]; norm_num)
    (ne_zero_of_apply_self_neg B (by rw [hδ]; norm_num))

end Mukai
