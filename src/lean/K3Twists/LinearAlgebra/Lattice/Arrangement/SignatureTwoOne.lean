/-
Copyright (c) 2026 Chris Dare. All rights reserved.
Released under the MIT license.
-/
import K3Twists.LinearAlgebra.Lattice.Arrangement.Lorentzian

/-!
# Roots in signature `(2, 1)`

Let `V` be a real space of dimension three with a symmetric form `B` of signature `(2, 1)`
(`finrank ℝ V = 3`, `sigPos B.toQuadraticMap = 2`). A **root** is a vector of square `-2`. This
file proves the lattice facts behind the rank-one wall layer for every such form, with no
coordinates:

* `Mukai.linearIndependent_of_neg`: **three vectors of negative square with nonnegative mutual
  pairings, positive under one linear functional, are linearly independent.** This holds for any
  bilinear form on any real space.
* `Mukai.finite_and_ncard_le_two_of_charge`: **at most two vectors of negative square with
  nonnegative mutual pairings have charges on one open ray**, for a charge `Z : V → ℂ` that does
  not send `V` into a real line and `dim V = 3`. The charge `Z(v) = B(Ω₁, v) + iB(Ω₂, v)` of a
  positive plane `(Ω₁, Ω₂)` (`Mukai.periodCharge`) is such a charge
  (`Mukai.periodCharge_not_collinear`).
* `Mukai.eq_neg_of_pairing_eq_two`: **two roots of pairing `2` are opposite** in signature
  `(2, 1)`. The sum `u = s + t` is isotropic and orthogonal to `s` (`isotropic_add_of_eq_two`),
  while the orthogonal complement of a nonzero isotropic vector contains no vector of negative
  square (`Mukai.eq_zero_of_isotropic_of_orthogonal`).
* `Mukai.two_lt_abs_pairing`, `Mukai.three_le_abs_of_pairing_eq`: **two roots `t ≠ ±s` pair to
  more than `2` in absolute value**, so to at least `3` when the pairing is an integer. Their span
  is a plane, which is not negative definite since a negative-definite subspace of signature
  `(2, 1)` is a line (`finrank_le_of_negDef`).
* `Mukai.two_lt_pairing_of_charge`: two distinct roots of nonnegative pairing whose charges lie on
  one open ray pair to more than `2`, so their span has no nonzero rational isotropic vector
  (`Quiver.Kronecker.no_null_vector`) when the pairing is an integer.

* `Mukai.mul_apply_self_le_sq`, `Mukai.sq_eq_mul_apply_self_iff`: **reverse Cauchy–Schwarz**,
  `B(v, v) B(w, w) ≤ B(v, w)²` for `B(v, v) < 0`, with equality only on the line of `v`
  (Bayer–Bridgeland, arXiv:1310.8266, Lemma 3.2).
* `Mukai.apply_ne_zero_of_nonpos`, `Mukai.apply_nonpos_of_same_half`,
  `Mukai.apply_self_add_nonpos_of_same_half`: **the closed negative cone without `0` has exactly
  two halves**, `B(v₀, ·) < 0` and `B(v₀, ·) > 0` for any `v₀` of negative square; each is a
  convex cone, two of its vectors pair nonpositively, and negatively when one has negative square.
  The halves are named by a reference vector, with no coordinates.
* `Mukai.SignatureTwoOneModel`: **a real model of signature `(2, 1)`** of an integral form `q`
  on `Λ`, an additive `ι : Λ → V` with `B(ι x, ι y) = q(x, y)`; its classes of square `-2` with
  pairing `2` map to opposite roots, and otherwise pair to at least `3` in absolute value.

All of these fail with two negative directions: in signature `(2, 2)` the roots `s` and `t` of an
`A₁ × A₁` or an `A₂` pair to `0` or `±1`, and the roots `s` and `t = s + u` with `u` isotropic and
orthogonal to `s` pair to `-2` without being opposite.

The file also states the support property of a positive period over any real space
(`Mukai.negDef_ker_periodCharge`, `Mukai.exists_supportProperty_periodCharge`): the kernel of the
charge of a positive plane is negative definite in signature `(2, n)`, and the support property
holds on any locally finite set of classes of square at least `-2` with no nonzero class of charge
zero. These are `Mukai.negDef_orthogonal_of_posPlane` and `Mukai.exists_supportProperty`, with no
assumption on the shape of the lattice.

## References

Bayer–Bridgeland, arXiv:1310.8266, Lemma 3.3 and Proposition 3.4 (at most two stable spherical
objects of one phase on a K3 surface of Picard rank one); Bridgeland, arXiv:math/0307164, §8 (the
period domain).

## Tags

root, signature, hyperbolic plane, positive period, charge, support property
-/

open Module

namespace Mukai

/-! ### The charge of a period -/

section Period

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- The **charge of a period** `(Ω₁, Ω₂)`: `Z(v) = B(Ω₁, v) + i B(Ω₂, v)`. -/
noncomputable def periodCharge (B : LinearMap.BilinForm ℝ V) (Ω₁ Ω₂ : V) : V →ₗ[ℝ] ℂ where
  toFun v := ⟨B Ω₁ v, B Ω₂ v⟩
  map_add' v w := by apply Complex.ext <;> simp
  map_smul' a v := by apply Complex.ext <;> simp

@[simp]
theorem re_periodCharge (B : LinearMap.BilinForm ℝ V) (Ω₁ Ω₂ v : V) :
    (periodCharge B Ω₁ Ω₂ v).re = B Ω₁ v :=
  rfl

@[simp]
theorem im_periodCharge (B : LinearMap.BilinForm ℝ V) (Ω₁ Ω₂ v : V) :
    (periodCharge B Ω₁ Ω₂ v).im = B Ω₂ v :=
  rfl

theorem periodCharge_apply (B : LinearMap.BilinForm ℝ V) (Ω₁ Ω₂ v : V) :
    periodCharge B Ω₁ Ω₂ v = B Ω₁ v + B Ω₂ v * Complex.I := by
  apply Complex.ext <;> simp

theorem periodCharge_eq_zero_iff {B : LinearMap.BilinForm ℝ V} {Ω₁ Ω₂ v : V} :
    periodCharge B Ω₁ Ω₂ v = 0 ↔ B Ω₁ v = 0 ∧ B Ω₂ v = 0 := by
  rw [Complex.ext_iff]
  simp

/-- **The charge of a positive period does not send `V` into a real line.** If
`Z(V) ⊆ ℝu` with `u = a - ib`, then `aB(Ω₂, ·) + bB(Ω₁, ·) = Im(ū Z)` vanishes, so the vector
`w = bΩ₁ + aΩ₂` of the positive plane is orthogonal to itself. -/
theorem periodCharge_not_collinear {B : LinearMap.BilinForm ℝ V} {Ω₁ Ω₂ : V}
    (hΩ : IsPosPlane B Ω₁ Ω₂) (u : ℂ) : ∃ y, ∀ r : ℝ, periodCharge B Ω₁ Ω₂ y ≠ r * u := by
  by_cases hu : u = 0
  · refine ⟨Ω₁, fun r h => ?_⟩
    rw [hu, mul_zero, periodCharge_eq_zero_iff] at h
    have := hΩ 1 0 (Or.inl one_ne_zero)
    simp only [one_smul, zero_smul, add_zero] at this
    linarith [h.1]
  have hw : u.re ≠ 0 ∨ -u.im ≠ 0 := by
    by_contra h
    push Not at h
    exact hu (Complex.ext h.1 (by simpa using h.2))
  have hpos := hΩ (-u.im) u.re (Or.symm hw)
  have hlin : ∀ y, B (-u.im • Ω₁ + u.re • Ω₂) y = u.re * B Ω₂ y - u.im * B Ω₁ y := fun y => by
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
    ring
  refine ⟨-u.im • Ω₁ + u.re • Ω₂, fun r h => ?_⟩
  have hre := congrArg Complex.re h
  have him := congrArg Complex.im h
  simp only [re_periodCharge, im_periodCharge, Complex.re_ofReal_mul,
    Complex.im_ofReal_mul] at hre him
  rw [hlin, hre, him] at hpos
  have : u.re * (r * u.im) - u.im * (r * u.re) = 0 := by ring
  linarith

end Period

/-! ### Three vectors of negative square -/

section Three

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- The sign argument behind `linearIndependent_of_neg`: in three relations
`Σᵢ gᵢ aᵢₖ = 0` with negative diagonal and nonnegative off-diagonal entries, and one relation
`Σᵢ gᵢ xᵢ = 0` with `xᵢ > 0`, every `gᵢ` vanishes. If at most one `gᵢ` is positive and some
`gⱼ` is, the relation at `j` has a negative left side; symmetrically for negative `gᵢ`; and with
all `gᵢ` of one sign the last relation forces them to vanish. -/
theorem eq_zero_of_three_relations_of_neg
    {g₀ g₁ g₂ b₀ b₁ b₂ a₁₀ a₂₀ a₀₁ a₂₁ a₀₂ a₁₂ x₀ x₁ x₂ : ℝ}
    (hb₀ : b₀ < 0) (hb₁ : b₁ < 0) (hb₂ : b₂ < 0)
    (h₁₀ : 0 ≤ a₁₀) (h₂₀ : 0 ≤ a₂₀) (h₀₁ : 0 ≤ a₀₁) (h₂₁ : 0 ≤ a₂₁) (h₀₂ : 0 ≤ a₀₂)
    (h₁₂ : 0 ≤ a₁₂) (hx₀ : 0 < x₀) (hx₁ : 0 < x₁) (hx₂ : 0 < x₂)
    (e₀ : g₀ * b₀ + g₁ * a₁₀ + g₂ * a₂₀ = 0) (e₁ : g₀ * a₀₁ + g₁ * b₁ + g₂ * a₂₁ = 0)
    (e₂ : g₀ * a₀₂ + g₁ * a₁₂ + g₂ * b₂ = 0) (e : g₀ * x₀ + g₁ * x₁ + g₂ * x₂ = 0) :
    g₀ = 0 ∧ g₁ = 0 ∧ g₂ = 0 := by
  rcases lt_trichotomy g₀ 0 with c₀ | c₀ | c₀ <;>
  rcases lt_trichotomy g₁ 0 with c₁ | c₁ | c₁ <;>
  rcases lt_trichotomy g₂ 0 with c₂ | c₂ | c₂ <;>
  first
  | exact ⟨c₀, c₁, c₂⟩
  | (exfalso; subst_vars; nlinarith [mul_pos_of_neg_of_neg c₀ hb₀, mul_pos_of_neg_of_neg c₁ hb₁,
      mul_pos_of_neg_of_neg c₂ hb₂])
  | (exfalso; subst_vars; nlinarith)

/-- **Three vectors of negative square with nonnegative mutual pairings are linearly
independent** when a linear functional `ℓ` is positive on them. The form need not be symmetric,
and the space is arbitrary. -/
theorem linearIndependent_of_neg (B : LinearMap.BilinForm ℝ V) {s : Fin 3 → V}
    (hneg : ∀ i, B (s i) (s i) < 0) (hnonneg : ∀ i j, i ≠ j → 0 ≤ B (s i) (s j))
    (ℓ : V →ₗ[ℝ] ℝ) (hℓ : ∀ i, 0 < ℓ (s i)) : LinearIndependent ℝ s := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  have hℓg := congrArg ℓ hg
  have h₀ := congrArg (fun x => B x (s 0)) hg
  have h₁ := congrArg (fun x => B x (s 1)) hg
  have h₂ := congrArg (fun x => B x (s 2)) hg
  simp only [Fin.sum_univ_three, map_add, map_smul, map_zero, LinearMap.add_apply,
    LinearMap.smul_apply, LinearMap.zero_apply, smul_eq_mul] at hℓg h₀ h₁ h₂
  obtain ⟨z₀, z₁, z₂⟩ := eq_zero_of_three_relations_of_neg (hneg 0) (hneg 1) (hneg 2)
    (hnonneg 1 0 (by decide)) (hnonneg 2 0 (by decide)) (hnonneg 0 1 (by decide))
    (hnonneg 2 1 (by decide)) (hnonneg 0 2 (by decide)) (hnonneg 1 2 (by decide))
    (hℓ 0) (hℓ 1) (hℓ 2) h₀ h₁ h₂ hℓg
  intro i
  fin_cases i
  · exact z₀
  · exact z₁
  · exact z₂

/-- The real functional `v ↦ Re(ū Z(v))`, positive on the vectors whose charges lie on the open
ray of `u`. -/
noncomputable def rayFunctional (Z : V →ₗ[ℝ] ℂ) (u : ℂ) : V →ₗ[ℝ] ℝ :=
  Complex.reLm ∘ₗ (LinearMap.mulLeft ℝ ((starRingEnd ℂ) u)) ∘ₗ Z

theorem rayFunctional_pos {Z : V →ₗ[ℝ] ℂ} {u : ℂ} (hu : u ≠ 0) {v : V} {m : ℝ} (hm : 0 < m)
    (hv : Z v = m * u) : 0 < rayFunctional Z u v := by
  have hu' : 0 < Complex.normSq u := Complex.normSq_pos.2 hu
  change 0 < ((starRingEnd ℂ) u * Z v).re
  rw [hv]
  have : (starRingEnd ℂ) u * (m * u) = ((m * Complex.normSq u : ℝ) : ℂ) := by
    rw [Complex.ofReal_mul, Complex.normSq_eq_conj_mul_self]
    ring
  rw [this, Complex.ofReal_re]
  positivity

/-- **Three vectors of negative square with nonnegative mutual pairings whose charges lie on one
open ray are linearly independent.** -/
theorem linearIndependent_of_charge (B : LinearMap.BilinForm ℝ V) {s : Fin 3 → V}
    (hneg : ∀ i, B (s i) (s i) < 0) (hnonneg : ∀ i j, i ≠ j → 0 ≤ B (s i) (s j))
    (Z : V →ₗ[ℝ] ℂ) {u : ℂ} (hu : u ≠ 0) (hZ : ∀ i, ∃ m : ℝ, 0 < m ∧ Z (s i) = m * u) :
    LinearIndependent ℝ s :=
  linearIndependent_of_neg B hneg hnonneg (rayFunctional Z u) fun i => by
    obtain ⟨m, hm, h⟩ := hZ i
    exact rayFunctional_pos hu hm h

/-- **Three independent vectors with charges on one real line send `V` into that line** when
`dim V = 3`. -/
theorem charge_mem_line_of_linearIndependent (hV : finrank ℝ V = 3) {s : Fin 3 → V}
    (hli : LinearIndependent ℝ s) (Z : V →ₗ[ℝ] ℂ) {u : ℂ} (hZ : ∀ i, ∃ m : ℝ, Z (s i) = m * u)
    (y : V) : ∃ r : ℝ, Z y = r * u := by
  haveI : FiniteDimensional ℝ V := Module.finite_of_finrank_eq_succ hV
  let e := basisOfLinearIndependentOfCardEqFinrank hli (by rw [Fintype.card_fin, hV])
  choose m hm using hZ
  refine ⟨∑ i, e.repr y i * m i, ?_⟩
  conv_lhs => rw [← e.sum_repr y]
  simp only [map_sum, map_smul, Complex.real_smul, Complex.ofReal_sum, Complex.ofReal_mul,
    Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [show e i = s i from congrFun (coe_basisOfLinearIndependentOfCardEqFinrank _ _) i, hm]
  ring

/-- A type into which `Fin 3` does not inject is finite with at most two elements. -/
theorem finite_and_card_le_two_of_forall_not_injective {α : Type*}
    (h : ∀ ι : Fin 3 → α, ¬Function.Injective ι) : Finite α ∧ Nat.card α ≤ 2 := by
  have hfin : Finite α := by
    by_contra hinf
    rw [not_finite_iff_infinite] at hinf
    exact h (Infinite.natEmbedding α ∘ Fin.val)
      ((Infinite.natEmbedding α).injective.comp Fin.val_injective)
  refine ⟨hfin, ?_⟩
  by_contra hcard
  have := Fintype.ofFinite α
  rw [Nat.card_eq_fintype_card] at hcard
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le (α := Fin 3) (β := α)
    (by rw [Fintype.card_fin]; omega)
  exact h e e.injective

/-- **At most two vectors of negative square on one ray** (the lattice form of Bayer–Bridgeland,
Lemma 3.3). Let `dim V = 3` and let `Z : V → ℂ` not send `V` into any real line. A set `S` of
vectors of negative square with nonnegative mutual pairings, whose charges are positive multiples
of one `u ≠ 0`, is finite with at most two elements: three of them would be linearly independent
(`linearIndependent_of_charge`), hence a basis, and `Z` would send `V` into `ℝu`. No signature is
used. -/
theorem finite_and_ncard_le_two_of_charge (B : LinearMap.BilinForm ℝ V) (hV : finrank ℝ V = 3)
    (Z : V →ₗ[ℝ] ℂ) (hZ : ∀ u : ℂ, ∃ y, ∀ r : ℝ, Z y ≠ r * u) {S : Set V} {u : ℂ} (hu : u ≠ 0)
    (hneg : ∀ s ∈ S, B s s < 0) (hnonneg : ∀ s ∈ S, ∀ t ∈ S, s ≠ t → 0 ≤ B s t)
    (hray : ∀ s ∈ S, ∃ m : ℝ, 0 < m ∧ Z s = m * u) : S.Finite ∧ S.ncard ≤ 2 := by
  have key : ∀ ι : Fin 3 → S, ¬Function.Injective ι := by
    intro ι hι
    have hli := linearIndependent_of_charge B (s := fun i => (ι i : V))
      (fun i => hneg _ (ι i).2)
      (fun i j hij => hnonneg _ (ι i).2 _ (ι j).2 fun h => hij (hι (Subtype.ext h)))
      Z hu fun i => hray _ (ι i).2
    obtain ⟨y, hy⟩ := hZ u
    obtain ⟨r, hr⟩ := charge_mem_line_of_linearIndependent hV hli Z
      (fun i => by
        obtain ⟨m, -, hm⟩ := hray _ (ι i).2
        exact ⟨m, hm⟩) y
    exact hy r hr
  obtain ⟨hfin, hcard⟩ := finite_and_card_le_two_of_forall_not_injective key
  exact ⟨Set.finite_coe_iff.mp hfin, by rwa [Nat.card_coe_set_eq] at hcard⟩

end Three

/-! ### Two roots in signature `(2, 1)` -/

section Roots

variable {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]

/-- **In signature `(2, 1)` no nonzero vector of nonpositive square is orthogonal to a vector of
negative square.** If `B(w, w) < 0`, `B(u, u) ≤ 0` and `B(w, u) = 0`, then `B` is negative
semidefinite on the span of `w` and `u`; a positive-definite plane meets that span, so it is a
line and `u = 0`. -/
theorem eq_zero_of_nonpos_of_orthogonal (B : LinearMap.BilinForm ℝ V)
    (hB : ∀ x y, B x y = B y x) (hV : finrank ℝ V = 3) (hsig : sigPos B.toQuadraticMap = 2)
    {u w : V} (hu : B u u ≤ 0) (hw : B w w < 0) (hwu : B w u = 0) : u = 0 := by
  by_contra hu0
  have hli : LinearIndependent ℝ ![w, u] := by
    rw [LinearIndependent.pair_iff]
    intro a b hab
    have h := congrArg (fun x => B x w) hab
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
      hB u w, hwu, mul_zero, add_zero, map_zero, LinearMap.zero_apply] at h
    have ha : a = 0 := (mul_eq_zero.mp h).resolve_right hw.ne
    subst ha
    simp only [zero_smul, zero_add] at hab
    exact ⟨rfl, (smul_eq_zero.mp hab).resolve_right hu0⟩
  have hdim : finrank ℝ (Submodule.span ℝ {w, u}) = 2 := by
    have := finrank_span_eq_card hli
    rwa [Matrix.range_cons_cons_empty, Fintype.card_fin] at this
  have hnonpos : ∀ x ∈ Submodule.span ℝ {w, u}, B.toQuadraticMap x ≤ 0 := by
    intro x hx
    obtain ⟨a, b, rfl⟩ := Submodule.mem_span_pair.mp hx
    simp only [LinearMap.BilinMap.toQuadraticMap_apply, map_add, map_smul, LinearMap.add_apply,
      LinearMap.smul_apply, smul_eq_mul, hB u w, hwu]
    nlinarith [sq_nonneg a, sq_nonneg b, mul_nonneg (sq_nonneg b) (neg_nonneg.mpr hu)]
  have := QuadraticForm.sigPos_add_finrank_le_of_nonpos hnonpos
  rw [hsig, hdim, hV] at this
  omega

/-- **In signature `(2, 1)` a nonzero isotropic vector is orthogonal to no vector of negative
square.** -/
theorem eq_zero_of_isotropic_of_orthogonal (B : LinearMap.BilinForm ℝ V)
    (hB : ∀ x y, B x y = B y x) (hV : finrank ℝ V = 3) (hsig : sigPos B.toQuadraticMap = 2)
    {u w : V} (hu : B u u = 0) (hw : B w w < 0) (hwu : B w u = 0) : u = 0 :=
  eq_zero_of_nonpos_of_orthogonal B hB hV hsig hu.le hw hwu

/-- **The orthogonal complement of a vector of negative square is positive definite** in
signature `(2, 1)`. -/
theorem pos_of_orthogonal_of_neg (B : LinearMap.BilinForm ℝ V) (hB : ∀ x y, B x y = B y x)
    (hV : finrank ℝ V = 3) (hsig : sigPos B.toQuadraticMap = 2) {u w : V} (hw : B w w < 0)
    (hwu : B w u = 0) (hu0 : u ≠ 0) : 0 < B u u := by
  by_contra h
  exact hu0 (eq_zero_of_nonpos_of_orthogonal B hB hV hsig (not_lt.mp h) hw hwu)

omit [FiniteDimensional ℝ V] in
/-- The decomposition `w = tv + u` with `u ⊥ v`, for `B(v, v) ≠ 0`:
`B(v, v) B(w, w) = B(v, w)² + B(v, v) B(u, u)`. -/
theorem mul_apply_self_eq (B : LinearMap.BilinForm ℝ V) (hB : ∀ x y, B x y = B y x) {v w : V}
    (hv : B v v ≠ 0) :
    B v (w - (B v w / B v v) • v) = 0 ∧
      B v v * B w w = B v w ^ 2 +
        B v v * B (w - (B v w / B v v) • v) (w - (B v w / B v v) • v) := by
  constructor
  · simp only [map_sub, map_smul, smul_eq_mul]
    field_simp
    ring
  · simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul,
      hB w v]
    field_simp
    ring

/-- **Reverse Cauchy–Schwarz** in signature `(2, 1)` (Bayer–Bridgeland, arXiv:1310.8266,
Lemma 3.2, in the coordinates of a K3 surface of Picard rank one): if `B(v, v) < 0`, then
`B(v, v) B(w, w) ≤ B(v, w)²`. -/
theorem mul_apply_self_le_sq (B : LinearMap.BilinForm ℝ V) (hB : ∀ x y, B x y = B y x)
    (hV : finrank ℝ V = 3) (hsig : sigPos B.toQuadraticMap = 2) {v : V} (hv : B v v < 0)
    (w : V) : B v v * B w w ≤ B v w ^ 2 := by
  obtain ⟨horth, heq⟩ := mul_apply_self_eq B hB (w := w) hv.ne
  set u := w - (B v w / B v v) • v
  rw [heq]
  rcases eq_or_ne u 0 with hu | hu
  · rw [hu]; simp
  · have := pos_of_orthogonal_of_neg B hB hV hsig hv horth hu
    nlinarith

/-- **The equality case of reverse Cauchy–Schwarz**: for `B(v, v) < 0`,
`B(v, w)² = B(v, v) B(w, w)` exactly when `w` lies on the line of `v`. -/
theorem sq_eq_mul_apply_self_iff (B : LinearMap.BilinForm ℝ V) (hB : ∀ x y, B x y = B y x)
    (hV : finrank ℝ V = 3) (hsig : sigPos B.toQuadraticMap = 2) {v : V} (hv : B v v < 0)
    (w : V) : B v w ^ 2 = B v v * B w w ↔ ∃ c : ℝ, w = c • v := by
  obtain ⟨horth, heq⟩ := mul_apply_self_eq B hB (w := w) hv.ne
  constructor
  · intro h
    refine ⟨B v w / B v v, ?_⟩
    have hu : B (w - (B v w / B v v) • v) (w - (B v w / B v v) • v) = 0 := by
      rw [h] at heq
      have := mul_eq_zero.mp (by linarith : B v v * B (w - (B v w / B v v) • v)
        (w - (B v w / B v v) • v) = 0)
      exact this.resolve_left hv.ne
    exact sub_eq_zero.mp (eq_zero_of_isotropic_of_orthogonal B hB hV hsig hu hv horth)
  · rintro ⟨c, rfl⟩
    simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]
    ring

/-- **A nonzero vector of the closed negative cone pairs nontrivially with every vector of
negative square** in signature `(2, 1)`. So, for a fixed `v₀` with `B(v₀, v₀) < 0`, the closed
negative cone without `0` is the disjoint union of its two halves `B(v₀, ·) < 0` and
`B(v₀, ·) > 0`. -/
theorem apply_ne_zero_of_nonpos (B : LinearMap.BilinForm ℝ V) (hB : ∀ x y, B x y = B y x)
    (hV : finrank ℝ V = 3) (hsig : sigPos B.toQuadraticMap = 2) {v w : V} (hv : B v v < 0)
    (hw : B w w ≤ 0) (hw0 : w ≠ 0) : B v w ≠ 0 := fun h =>
  hw0 (eq_zero_of_nonpos_of_orthogonal B hB hV hsig hw hv h)

/-- **Two vectors of one half of the closed negative cone pair nonpositively, and negatively if
one of them has negative square** (Bayer–Bridgeland, arXiv:1310.8266, Lemma 3.2, where the half
is named by the sign of the rank). The half is named by a reference vector `v₀` of negative
square: `B(v₀, v) < 0` and `B(v₀, w) < 0`. With `v = av₀ + u`, `w = a'v₀ + u'` and `u, u' ⊥ v₀`,
`a, a' > 0`, the bounds `B(u, u) ≤ a²N`, `B(u', u') ≤ a'²N` for `N = -B(v₀, v₀)` and
Cauchy–Schwarz on the positive-definite plane `v₀^⊥` give `B(u, u') ≤ aa'N`. False in signature
`(2, 2)`, where the negative cone is connected. -/
theorem apply_nonpos_of_same_half (B : LinearMap.BilinForm ℝ V) (hB : ∀ x y, B x y = B y x)
    (hV : finrank ℝ V = 3) (hsig : sigPos B.toQuadraticMap = 2) {v₀ v w : V}
    (hv₀ : B v₀ v₀ < 0) (hv : B v v ≤ 0) (hw : B w w ≤ 0) (hv₀v : B v₀ v < 0)
    (hv₀w : B v₀ w < 0) : B v w ≤ 0 ∧ (B v v < 0 → B v w < 0) := by
  obtain ⟨hu, hvdec⟩ := mul_apply_self_eq B hB (w := v) hv₀.ne
  obtain ⟨hu', hwdec⟩ := mul_apply_self_eq B hB (w := w) hv₀.ne
  set a := B v₀ v / B v₀ v₀
  set a' := B v₀ w / B v₀ v₀
  set u := v - a • v₀
  set u' := w - a' • v₀
  have ha : 0 < a := div_pos_of_neg_of_neg hv₀v hv₀
  have ha' : 0 < a' := div_pos_of_neg_of_neg hv₀w hv₀
  have hne : B v₀ v₀ ≠ 0 := hv₀.ne
  have hN : B v₀ v₀ * a = B v₀ v := by simp only [a]; field_simp
  have hN' : B v₀ v₀ * a' = B v₀ w := by simp only [a']; field_simp
  -- `B` is positive semidefinite on `v₀^⊥`
  let K : Submodule ℝ V := LinearMap.ker (B v₀)
  have hK : ∀ x : K, 0 ≤ B.restrict K x x := fun x => by
    rcases eq_or_ne (x : V) 0 with h0 | h0
    · simp [LinearMap.BilinForm.restrict_apply, h0]
    · exact (pos_of_orthogonal_of_neg B hB hV hsig hv₀ x.2 h0).le
  have hCS := LinearMap.BilinForm.apply_mul_apply_le_of_forall_zero_le (B.restrict K) hK
    ⟨u, hu⟩ ⟨u', hu'⟩
  simp only [LinearMap.BilinForm.restrict_apply, LinearMap.domRestrict_apply] at hCS
  rw [hB u' u] at hCS
  have huu : 0 ≤ B u u := hK ⟨u, hu⟩
  have hu'u' : 0 ≤ B u' u' := hK ⟨u', hu'⟩
  have hvw : B v w = a * a' * B v₀ v₀ + B u u' := by
    have e1 : v = a • v₀ + u := by simp [u]
    have e2 : w = a' • v₀ + u' := by simp [u']
    have hu1 : B v₀ u = 0 := hu
    have hu1' : B v₀ u' = 0 := hu'
    rw [e1, e2]
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
      hu1', hB u v₀, hu1]
    ring
  -- `B(v, v) = a² B(v₀, v₀) + B(u, u)`
  have hvv : B v v = a ^ 2 * B v₀ v₀ + B u u := by
    have e : B v₀ v₀ * B v v = B v₀ v₀ * (a ^ 2 * B v₀ v₀ + B u u) := by
      rw [hvdec, ← hN]; ring
    exact mul_left_cancel₀ hv₀.ne e
  have hww : B w w = a' ^ 2 * B v₀ v₀ + B u' u' := by
    have e : B v₀ v₀ * B w w = B v₀ v₀ * (a' ^ 2 * B v₀ v₀ + B u' u') := by
      rw [hwdec, ← hN']; ring
    exact mul_left_cancel₀ hv₀.ne e
  set N := -B v₀ v₀
  have hN0 : 0 < N := by simp only [N]; linarith
  have h1 : B u u ≤ a ^ 2 * N := by simp only [N]; nlinarith
  have h2 : B u' u' ≤ a' ^ 2 * N := by simp only [N]; nlinarith
  have hprod : B u u * B u' u' ≤ (a * a' * N) ^ 2 := by
    calc B u u * B u' u' ≤ (a ^ 2 * N) * (a' ^ 2 * N) :=
          mul_le_mul h1 h2 hu'u' (by positivity)
      _ = (a * a' * N) ^ 2 := by ring
  have hcs : B u u' ≤ a * a' * N := by
    have : B u u' ^ 2 ≤ (a * a' * N) ^ 2 := by rw [sq]; exact hCS.trans hprod
    exact abs_le_of_sq_le_sq' this (by positivity) |>.2
  have hNe : a * a' * N = -(a * a' * B v₀ v₀) := by simp only [N]; ring
  refine ⟨by rw [hvw]; linarith, fun hvneg => ?_⟩
  have h1' : B u u < a ^ 2 * N := by simp only [N]; nlinarith
  rw [hvw]
  rcases eq_or_lt_of_le hu'u' with h0 | hpos
  · have hu'0 : u' = 0 := by
      by_contra hne
      exact (pos_of_orthogonal_of_neg B hB hV hsig hv₀ hu' hne).ne h0
    rw [hu'0, map_zero]
    have : 0 < a * a' := mul_pos ha ha'
    nlinarith
  · have hlt : B u u * B u' u' < (a * a' * N) ^ 2 := by
      calc B u u * B u' u' < (a ^ 2 * N) * B u' u' := mul_lt_mul_of_pos_right h1' hpos
        _ ≤ (a ^ 2 * N) * (a' ^ 2 * N) := mul_le_mul_of_nonneg_left h2 (by positivity)
        _ = (a * a' * N) ^ 2 := by ring
    have : B u u' ^ 2 < (a * a' * N) ^ 2 := by rw [sq]; exact lt_of_le_of_lt hCS hlt
    have := abs_lt_of_sq_lt_sq' this (by positivity) |>.2
    linarith

/-- **Each half of the closed negative cone is closed under addition** in signature `(2, 1)`, so
it is a convex cone; with `apply_ne_zero_of_nonpos`, the closed negative cone without `0` has
exactly these two convex halves. -/
theorem apply_self_add_nonpos_of_same_half (B : LinearMap.BilinForm ℝ V)
    (hB : ∀ x y, B x y = B y x) (hV : finrank ℝ V = 3) (hsig : sigPos B.toQuadraticMap = 2)
    {v₀ v w : V} (hv₀ : B v₀ v₀ < 0) (hv : B v v ≤ 0) (hw : B w w ≤ 0) (hv₀v : B v₀ v < 0)
    (hv₀w : B v₀ w < 0) : B (v + w) (v + w) ≤ 0 ∧ B v₀ (v + w) < 0 := by
  have h := (apply_nonpos_of_same_half B hB hV hsig hv₀ hv hw hv₀v hv₀w).1
  refine ⟨?_, by rw [map_add]; linarith⟩
  simp only [map_add, LinearMap.add_apply, hB w v]
  linarith

/-- **Two roots of pairing two are opposite** in signature `(2, 1)`: `s + t` is isotropic and
orthogonal to the root `s`, so it vanishes. False in signature `(2, 2)`. -/
theorem eq_neg_of_pairing_eq_two (B : LinearMap.BilinForm ℝ V) (hB : ∀ x y, B x y = B y x)
    (hV : finrank ℝ V = 3) (hsig : sigPos B.toQuadraticMap = 2) {s t : V} (hs : B s s = -2)
    (ht : B t t = -2) (hst : B s t = 2) : t = -s := by
  obtain ⟨hu, hus, -⟩ := isotropic_add_of_eq_two B hB hs ht hst
  have h0 := eq_zero_of_isotropic_of_orthogonal B hB hV hsig hu (by rw [hs]; norm_num)
    (by rw [hB]; exact hus)
  exact eq_neg_of_add_eq_zero_right h0

/-- **Two roots `t ≠ ±s` pair to more than `2` in absolute value** in signature `(2, 1)`: their
span is a plane (`linearIndependent_pair_of_sq_ne_four`) and a negative-definite subspace is a
line (`finrank_le_of_negDef`), so `B(s, t)² ≥ 4` (`negDef_span_pair_iff`), and `B(s, t) = ±2`
makes them opposite or equal (`eq_neg_of_pairing_eq_two`). -/
theorem two_lt_abs_pairing (B : LinearMap.BilinForm ℝ V) (hB : ∀ x y, B x y = B y x)
    (hV : finrank ℝ V = 3) (hsig : sigPos B.toQuadraticMap = 2) {s t : V} (hs : B s s = -2)
    (ht : B t t = -2) (hts : t ≠ s) (hts' : t ≠ -s) : 2 < |B s t| := by
  by_contra hle
  push Not at hle
  rcases eq_or_ne (B s t ^ 2) 4 with h4 | h4
  · have h2 : B s t = 2 ∨ B s t = -2 := by
      have : (B s t - 2) * (B s t + 2) = 0 := by linear_combination h4
      rcases mul_eq_zero.mp this with h | h
      · exact Or.inl (by linarith)
      · exact Or.inr (by linarith)
    rcases h2 with h2 | h2
    · exact hts' (eq_neg_of_pairing_eq_two B hB hV hsig hs ht h2)
    · have ht' : B (-t) (-t) = -2 := by simp [ht]
      have h2' : B s (-t) = 2 := by simp [h2]
      have := eq_neg_of_pairing_eq_two B hB hV hsig hs ht' h2'
      exact hts (neg_inj.mp this)
  · have hlt : B s t ^ 2 < 4 := by
      have : B s t ^ 2 ≤ 4 := by
        have := sq_abs (B s t)
        nlinarith [abs_nonneg (B s t)]
      exact lt_of_le_of_ne this h4
    have hli := linearIndependent_pair_of_sq_ne_four B hB hs ht h4
    have hneg := (negDef_span_pair_iff B hB hs ht hli).mpr hlt
    have h1 := finrank_le_of_negDef B _ hneg
    rw [finrank_span_pair_of_sq_ne_four B hB hs ht h4, hV, hsig] at h1
    omega

/-- **Two roots `t ≠ ±s` with an integral pairing `n` have `|n| ≥ 3`** in signature `(2, 1)`. -/
theorem three_le_abs_of_pairing_eq (B : LinearMap.BilinForm ℝ V) (hB : ∀ x y, B x y = B y x)
    (hV : finrank ℝ V = 3) (hsig : sigPos B.toQuadraticMap = 2) {s t : V} (hs : B s s = -2)
    (ht : B t t = -2) (hts : t ≠ s) (hts' : t ≠ -s) {n : ℤ} (hn : B s t = n) : 3 ≤ |n| := by
  have h := two_lt_abs_pairing B hB hV hsig hs ht hts hts'
  rw [hn] at h
  have : (2 : ℝ) < ((|n| : ℤ) : ℝ) := by rwa [Int.cast_abs]
  have : (2 : ℤ) < |n| := by exact_mod_cast this
  omega

/-- **Two distinct roots of nonnegative pairing with charges on one open ray pair to more than
`2`** in signature `(2, 1)`: their charges are not opposite, so `t ≠ -s`. -/
theorem two_lt_pairing_of_charge (B : LinearMap.BilinForm ℝ V) (hB : ∀ x y, B x y = B y x)
    (hV : finrank ℝ V = 3) (hsig : sigPos B.toQuadraticMap = 2) (Z : V →ₗ[ℝ] ℂ) {u : ℂ}
    (hu : u ≠ 0) {s t : V} (hs : B s s = -2) (ht : B t t = -2) (hts : t ≠ s)
    (hnonneg : 0 ≤ B s t) (hZs : ∃ m : ℝ, 0 < m ∧ Z s = m * u)
    (hZt : ∃ m : ℝ, 0 < m ∧ Z t = m * u) : 2 < B s t := by
  have hts' : t ≠ -s := by
    rintro rfl
    obtain ⟨m, hm, hZm⟩ := hZs
    obtain ⟨m', hm', hZm'⟩ := hZt
    rw [map_neg, hZm] at hZm'
    have : ((m + m' : ℝ) : ℂ) * u = 0 := by push_cast; linear_combination -hZm'
    rcases mul_eq_zero.mp this with h | h
    · have : m + m' = 0 := by exact_mod_cast h
      linarith
    · exact hu h
  have := two_lt_abs_pairing B hB hV hsig hs ht hts hts'
  rwa [abs_of_nonneg hnonneg] at this

end Roots

/-! ### A real model of signature `(2, 1)` for an integral form -/

section Model

variable {Λ : Type*} [AddCommGroup Λ] {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- **A real model of signature `(2, 1)`** for an integral form `q` on `Λ`: an additive map `ι`
into a real space of dimension three with a symmetric form `B` of signature `(2, 1)`, such that
`B(ι x, ι y) = q(x, y)`. For a free `Λ` of rank three this is `q ⊗ ℝ`; the map `ι` need not be
injective. -/
structure SignatureTwoOneModel (q : LinearMap.BilinForm ℤ Λ) (B : LinearMap.BilinForm ℝ V)
    (ι : Λ →+ V) : Prop where
  /-- `B` is symmetric. -/
  symm : ∀ x y, B x y = B y x
  /-- `V` has dimension three. -/
  finrank_eq : finrank ℝ V = 3
  /-- `B` has a positive-definite plane, and no positive-definite subspace of dimension three. -/
  sigPos_eq : sigPos B.toQuadraticMap = 2
  /-- `B` restricts to `q`. -/
  form_eq : ∀ x y, B (ι x) (ι y) = q x y

namespace SignatureTwoOneModel

variable {q : LinearMap.BilinForm ℤ Λ} {B : LinearMap.BilinForm ℝ V} {ι : Λ →+ V}

theorem q_symm (h : SignatureTwoOneModel q B ι) (x y : Λ) : q x y = q y x := by
  have := h.form_eq x y
  rw [h.symm, h.form_eq] at this
  exact_mod_cast this.symm

/-- A class of square `-2` maps to a root. -/
theorem form_self_eq (h : SignatureTwoOneModel q B ι) {s : Λ} (hs : q s s = -2) :
    B (ι s) (ι s) = -2 := by
  rw [h.form_eq, hs]
  norm_num

/-- **Two classes of square `-2` and pairing `2` map to opposite roots.** -/
theorem eq_neg_of_pairing_eq_two (h : SignatureTwoOneModel q B ι) {s t : Λ} (hs : q s s = -2)
    (ht : q t t = -2) (hst : q s t = 2) : ι t = -ι s :=
  haveI : FiniteDimensional ℝ V := Module.finite_of_finrank_eq_succ h.finrank_eq
  Mukai.eq_neg_of_pairing_eq_two B h.symm h.finrank_eq h.sigPos_eq (h.form_self_eq hs)
    (h.form_self_eq ht) (by rw [h.form_eq, hst]; norm_num)

/-- **Two classes of square `-2` with `ι t ≠ ±ι s` pair to at least `3` in absolute value.** -/
theorem three_le_abs (h : SignatureTwoOneModel q B ι) {s t : Λ} (hs : q s s = -2)
    (ht : q t t = -2) (hts : ι t ≠ ι s) (hts' : ι t ≠ -ι s) : 3 ≤ |q s t| :=
  haveI : FiniteDimensional ℝ V := Module.finite_of_finrank_eq_succ h.finrank_eq
  Mukai.three_le_abs_of_pairing_eq B h.symm h.finrank_eq h.sigPos_eq (h.form_self_eq hs)
    (h.form_self_eq ht) hts hts' (h.form_eq s t)

/-- **Two classes of square `-2` with nonnegative pairing and `ι t ≠ -ι s` pair to at least
`3`.** (`ι t = ι s` would give the pairing `-2`.) -/
theorem three_le_of_nonneg (h : SignatureTwoOneModel q B ι) {s t : Λ} (hs : q s s = -2)
    (ht : q t t = -2) (hnonneg : 0 ≤ q s t) (hts' : ι t ≠ -ι s) : 3 ≤ q s t := by
  have hts : ι t ≠ ι s := by
    intro e
    have := h.form_eq s t
    rw [e, h.form_self_eq hs] at this
    have : q s t = -2 := by exact_mod_cast this.symm
    omega
  have := h.three_le_abs hs ht hts hts'
  rwa [abs_of_nonneg hnonneg] at this

end SignatureTwoOneModel

end Model

/-! ### The support property of a positive period -/

section Support

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

/-- **The kernel of the charge of a positive period is negative definite** in signature
`(2, n)`, over any real space: the form need not be a Mukai form `R ⊕ N ⊕ R`. -/
theorem negDef_ker_periodCharge (B : LinearMap.BilinForm ℝ V) (hB : ∀ x y, B x y = B y x)
    (hnd : ∀ w, (∀ y, B w y = 0) → w = 0) (hsig : sigPos B.toQuadraticMap ≤ 2) {Ω₁ Ω₂ : V}
    (hΩ : IsPosPlane B Ω₁ Ω₂) {v : V} (hv : periodCharge B Ω₁ Ω₂ v = 0) (hv0 : v ≠ 0) :
    B v v < 0 := by
  rw [periodCharge_eq_zero_iff] at hv
  exact negDef_orthogonal_of_posPlane B hB hnd hsig hΩ hv.1 hv.2 hv0

/-- **The support property of a positive period** in signature `(2, n)`, over any real space:
if the classes `Γ` have finitely many points in every ball and no nonzero class of `Γ` with
`B(v, v) ≥ -2` has charge zero, the support property holds on the classes of `Γ` with
`B(v, v) ≥ -2`. -/
theorem exists_supportProperty_periodCharge (B : LinearMap.BilinForm ℝ V)
    (hB : ∀ x y, B x y = B y x) (hnd : ∀ w, (∀ y, B w y = 0) → w = 0)
    (hsig : sigPos B.toQuadraticMap ≤ 2) {Ω₁ Ω₂ : V} (hΩ : IsPosPlane B Ω₁ Ω₂) {Γ : Set V}
    (hΓ : ∀ R : ℝ, {v | v ∈ Γ ∧ ‖v‖ ≤ R}.Finite)
    (hZ : ∀ v ∈ Γ, v ≠ 0 → -2 ≤ B v v → periodCharge B Ω₁ Ω₂ v ≠ 0) :
    ∃ D, SupportProperty (periodCharge B Ω₁ Ω₂) {v | v ∈ Γ ∧ -2 ≤ B v v} D :=
  exists_supportProperty B (periodCharge B Ω₁ Ω₂)
    (fun _ hv hv0 => negDef_ker_periodCharge B hB hnd hsig hΩ hv hv0) hΓ hZ

end Support

end Mukai
