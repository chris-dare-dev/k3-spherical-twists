/-
Copyright (c) 2026 Chris Dare. All rights reserved.
Released under the MIT license.
-/
import Mathlib.Basic.Real.Basic
import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity

/-!
# Quadratic forms on the null cone

Let `B` be a symmetric bilinear form on a real vector space `V`, with quadratic form
`Q(x) = B(x, x)` and null cone `{Q = 0}`.

* `LinearMap.BilinForm.exists_eq_smul_of_isotropic`: **a quadratic form vanishing on the null
  cone is a multiple of `Q`**, as soon as there is a hyperbolic pair, two null vectors `e`, `f`
  with `B(e, f) ≠ 0`. No nondegeneracy is needed: `V` splits as the span of `e, f` plus the
  orthogonal complement `U` of the pair, and on the null vectors `x e + y f + z` with `z ∈ U` the
  form is a Laurent polynomial in `x` whose coefficients must vanish.
* `LinearMap.BilinForm.exists_orthogonal_pair_nonpos`: if `Q` takes a negative value, every pair
  `a, b` spanning a positive semidefinite space has a nonzero vector `u ⊥ a, b` with `Q(u) ≤ 0`.
  Otherwise the span `W` of the pair would be complementary to its orthogonal complement, positive
  definite there, and `Q ≥ 0` on `W ⊕ W^⊥ = V`.
* `LinearMap.BilinForm.eq_zero_of_sub_eq_smul`: **two positive semidefinite periods differ by no
  multiple of `Q`.** For pairs `(a, b)` and `(a', b')` spanning positive semidefinite spaces, put
  `q(v) = B(a, v)² + B(b, v)²`, the squared modulus of the charge `B(a, ·) + i B(b, ·)`, and `q'`
  likewise. If `B` is nondegenerate, `Q` takes a negative value and `q - q' = c Q`, then `c = 0`.

These are the linear algebra of the mass closure of an abelian surface: the central charges
`Ω = a + i b` of its stability conditions have `B(a, ·) + i B(b, ·)` as charge, and the masses of
its semirigid objects, of isotropic classes, are the moduli of the charge. Recovering `q` from its
values on isotropic classes is the first statement; the second removes the ambiguity `c Q`.
-/

namespace LinearMap.BilinForm

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- A symmetric bilinear form on `x • e + y • f + z`. -/
private lemma apply_add_add_self (γ : LinearMap.BilinForm ℝ V) (hγ : ∀ x y, γ x y = γ y x)
    (e f z : V) (x y : ℝ) :
    γ (x • e + y • f + z) (x • e + y • f + z) =
      x ^ 2 * γ e e + y ^ 2 * γ f f + 2 * x * y * γ e f + 2 * x * γ e z + 2 * y * γ f z +
        γ z z := by
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
    hγ f e, hγ z e, hγ z f]
  ring

/-- **A quadratic form vanishing on the null cone is a multiple of the form.** Let `B` and `β` be
symmetric bilinear forms on a real vector space, and `e`, `f` null vectors of `B` with
`B(e, f) ≠ 0`. If `β(x, x) = 0` whenever `B(x, x) = 0`, then `β = c • B` with
`c = β(e, f) / B(e, f)`. -/
theorem exists_eq_smul_of_isotropic (B β : LinearMap.BilinForm ℝ V) (hB : ∀ x y, B x y = B y x)
    (hβ : ∀ x y, β x y = β y x) {e f : V} (he : B e e = 0) (hf : B f f = 0) (hef : B e f ≠ 0)
    (h : ∀ x, B x x = 0 → β x x = 0) : ∃ c : ℝ, β = c • B := by
  set k := B e f with hk
  set c := β e f / k with hc
  have hβe : β e e = 0 := h e he
  have hβf : β f f = 0 := h f hf
  -- on the orthogonal complement `U` of the pair
  have hU : ∀ z, B e z = 0 → B f z = 0 →
      β e z = 0 ∧ β f z = 0 ∧ β z z = c * B z z := by
    intro z hez hfz
    -- the null vectors `t e - (Q z / (2 t k)) f + z` and `-(Q z / (2 t k)) e + t f + z`
    have hnull₁ : ∀ t : ℝ, t ≠ 0 →
        -(B z z / k) * β e f + 2 * t * β e z - B z z / (t * k) * β f z + β z z = 0 := by
      intro t ht
      have hv := h (t • e + (-(B z z / (2 * t * k))) • f + z) (by
        rw [apply_add_add_self B hB, he, hf, hez, hfz]
        field_simp
        ring)
      rw [← hv, apply_add_add_self β hβ, hβe, hβf]
      field_simp
      ring
    have hnull₂ : ∀ t : ℝ, t ≠ 0 →
        -(B z z / k) * β e f + 2 * t * β f z - B z z / (t * k) * β e z + β z z = 0 := by
      intro t ht
      have hv := h ((-(B z z / (2 * t * k))) • e + t • f + z) (by
        rw [apply_add_add_self B hB, he, hf, hez, hfz]
        field_simp
        ring)
      rw [← hv, apply_add_add_self β hβ, hβe, hβf]
      field_simp
      ring
    have h1 := hnull₁ 1 one_ne_zero
    have h2 := hnull₁ (-1) (by norm_num)
    have h3 := hnull₁ 2 two_ne_zero
    have h1' := hnull₂ 1 one_ne_zero
    have h3' := hnull₂ 2 two_ne_zero
    have hzz : β z z = c * B z z := by
      rw [hc]; linear_combination (h1 + h2) / 2
    have hez' : β e z = 0 := by
      have : 12 * β e z = 0 := by linear_combination 4 * (h3 - h1) + (h1 - h2)
      linarith
    have hfz' : β f z = 0 := by
      have h2' := hnull₂ (-1) (by norm_num)
      have : 12 * β f z = 0 := by linear_combination 4 * (h3' - h1') + (h1' - h2')
      linarith
    exact ⟨hez', hfz', hzz⟩
  refine ⟨c, ?_⟩
  -- the quadratic forms agree
  have hdiag : ∀ v, β v v = c * B v v := by
    intro v
    set α := B v f / k
    set γ' := B v e / k
    set z := v - α • e - γ' • f with hz
    have hv : v = α • e + γ' • f + z := by rw [hz]; abel
    have hez : B e z = 0 := by
      simp only [hz, map_sub, map_smul, smul_eq_mul, he, hB e v, α, γ', ← hk]
      field_simp; ring
    have hfz : B f z = 0 := by
      simp only [hz, map_sub, map_smul, smul_eq_mul, hf, hB f v, hB f e, α, γ', ← hk]
      field_simp; ring
    obtain ⟨h1, h2, h3⟩ := hU z hez hfz
    rw [hv, apply_add_add_self β hβ, apply_add_add_self B hB, hβe, hβf, h1, h2, h3, he, hf,
      hez, hfz, hc]
    field_simp
    ring
  ext x y
  have hxy := hdiag (x + y)
  simp only [map_add, LinearMap.add_apply, hdiag x, hdiag y, hβ y x, hB y x] at hxy
  simp only [LinearMap.smul_apply, smul_eq_mul]
  linarith

/-- **A nonpositive vector orthogonal to a positive semidefinite pair.** If `B(x, x) < 0` for
some `x`, and `a`, `b` span a positive semidefinite space, there is `u ≠ 0` with `B(a, u) = 0`,
`B(b, u) = 0` and `B(u, u) ≤ 0`. -/
theorem exists_orthogonal_pair_nonpos [FiniteDimensional ℝ V] (B : LinearMap.BilinForm ℝ V)
    (hB : ∀ x y, B x y = B y x) {x : V} (hx : B x x < 0) {a b : V}
    (hnn : ∀ s t : ℝ, 0 ≤ B (s • a + t • b) (s • a + t • b)) :
    ∃ u, u ≠ 0 ∧ B a u = 0 ∧ B b u = 0 ∧ B u u ≤ 0 := by
  by_contra! H
  set W := Submodule.span ℝ {a, b}
  have hW : ∀ w ∈ W, 0 ≤ B w w := by
    intro w hw
    obtain ⟨s, t, rfl⟩ := Submodule.mem_span_pair.1 hw
    exact hnn s t
  have hperp : ∀ u ∈ B.orthogonal W, B a u = 0 ∧ B b u = 0 := fun u hu =>
    ⟨(B.mem_orthogonal_iff.1 hu) a (Submodule.subset_span (by simp)),
      (B.mem_orthogonal_iff.1 hu) b (Submodule.subset_span (by simp))⟩
  have hrefl : B.IsRefl := fun x y h => by rw [hB]; exact h
  have hdisj : Disjoint W (B.orthogonal W) := by
    rw [Submodule.disjoint_def]
    intro w hw hw'
    by_contra hne
    have := H w hne (hperp w hw').1 (hperp w hw').2
    have h0 : B w w = 0 := (B.mem_orthogonal_iff.1 hw') w hw
    linarith
  have hcompl := (B.isCompl_orthogonal_iff_disjoint hrefl).2 hdisj
  obtain ⟨w, hw, u, hu, rfl⟩ := Submodule.mem_sup.1 (hcompl.sup_eq_top ▸ Submodule.mem_top :
    x ∈ W ⊔ B.orthogonal W)
  have hwu : B w u = 0 := (B.mem_orthogonal_iff.1 hu) w hw
  have hu' : 0 ≤ B u u := by
    by_cases h0 : u = 0
    · simp [h0]
    · exact (H u h0 (hperp u hu).1 (hperp u hu).2).le
  have : B (w + u) (w + u) = B w w + B u u := by
    simp only [map_add, LinearMap.add_apply, hwu, hB u w]; ring
  linarith [hW w hw]

/-- **Two positive semidefinite periods differ by no multiple of the form.** Let `B` be a
symmetric nondegenerate bilinear form on a finite-dimensional real space taking a negative value,
and let `(a, b)` and `(a', b')` span positive semidefinite spaces. If
`B(a, v)² + B(b, v)² - (B(a', v)² + B(b', v)²) = c B(v, v)` for every `v`, then `c = 0`. -/
theorem eq_zero_of_sub_eq_smul [FiniteDimensional ℝ V] (B : LinearMap.BilinForm ℝ V)
    (hB : ∀ x y, B x y = B y x) (hnd : ∀ w, (∀ y, B w y = 0) → w = 0) {x : V} (hx : B x x < 0)
    {a b a' b' : V} (hnn : ∀ s t : ℝ, 0 ≤ B (s • a + t • b) (s • a + t • b))
    (hnn' : ∀ s t : ℝ, 0 ≤ B (s • a' + t • b') (s • a' + t • b')) {c : ℝ}
    (h : ∀ v, B a v ^ 2 + B b v ^ 2 - (B a' v ^ 2 + B b' v ^ 2) = c * B v v) : c = 0 := by
  -- if `c > 0` for the pair `(a, b)` against `(a', b')`, a contradiction
  have key : ∀ {a b a' b' : V}, (∀ s t : ℝ, 0 ≤ B (s • a' + t • b') (s • a' + t • b')) →
      ∀ {c : ℝ}, 0 < c →
      (∀ v, B a v ^ 2 + B b v ^ 2 - (B a' v ^ 2 + B b' v ^ 2) = c * B v v) → False := by
    intro a b a' b' hnn' c hc h
    obtain ⟨u, hu0, hau, hbu, huu⟩ := exists_orthogonal_pair_nonpos B hB hx hnn'
    have hq := h u
    rw [hau, hbu] at hq
    have hQ : B u u = 0 := by nlinarith [sq_nonneg (B a u), sq_nonneg (B b u)]
    have ha : B a u = 0 := by nlinarith [sq_nonneg (B a u), sq_nonneg (B b u)]
    have hb : B b u = 0 := by nlinarith [sq_nonneg (B a u), sq_nonneg (B b u)]
    refine hu0 (hnd u fun y => ?_)
    -- the polar form at `(u, y)`
    have hy := h (u + y)
    have hy' := h y
    simp only [map_add, LinearMap.add_apply, ha, hb, hau, hbu, hQ, hB y u] at hy hy'
    have : 2 * c * B u y = 0 := by linear_combination hy' - hy
    rcases mul_eq_zero.1 this with h' | h'
    · exact absurd h' (by positivity)
    · exact h'
  rcases lt_trichotomy c 0 with hc | hc | hc
  · exact (key (a := a') (b := b') (a' := a) (b' := b) hnn (neg_pos.2 hc) fun v => by
      linear_combination -(h v)).elim
  · exact hc
  · exact (key hnn' hc h).elim

end LinearMap.BilinForm
