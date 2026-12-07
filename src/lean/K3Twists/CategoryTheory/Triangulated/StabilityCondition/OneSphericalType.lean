/-
Copyright (c) 2026 Chris Dare. All rights reserved.
Released under the MIT license.
-/
import K3Twists.CategoryTheory.Triangulated.StabilityCondition.PhaseSemigroup

/-!
# One spherical type next to an isotropic stable object

In a 2-Calabi–Yau category with a class map `v` to a lattice with a symmetric form `q`, let `S`
and `V` be non-isomorphic stable objects of one phase, `S` of square `-2` and `V` of isotropic
class `u` with `q(v(S), u) ≠ 0`. Then every stable object of that phase whose class is a root in
the plane of `v(S)` and `u` is isomorphic to `S`.

* `LinearMap.BilinForm.neg_of_mem_plane`: the lattice step. For `q(s, s) = -2`, `q(u, u) = 0`,
  `c = q(s, u) > 0`, a root `t` with `q(u, t) ≥ 0` and `n t = a s + b u`, `n > 0`, one has `a > 0`
  and `a q(s, n t) = -a² - n² < 0`, so `q(s, t) < 0`;
* `CategoryTheory.Triangulated.PhaseSemigroupHypotheses.nonempty_iso_of_mem_plane`: the lemma.

Non-isomorphic stable objects `A`, `A'` of one phase have `q(v(A), v(A')) ≥ 0`
(`PhaseSemigroupHypotheses.nonempty_iso_of_pairing_neg`, from Serre duality and Riemann–Roch),
which gives `c > 0`, `q(u, t) ≥ 0` and, from `q(s, t) < 0`, the isomorphism `T ≅ S`. Nothing here
uses a K3 surface; the plane is the rational plane, `n t = a s + b u` with integers.
-/

namespace LinearMap.BilinForm

variable {M : Type*} [AddCommGroup M]

/-- **The lattice step.** For `q(s, s) = -2`, `q(u, u) = 0`, `q(s, u) > 0`, and a root `t` with
`q(u, t) ≥ 0` and `n t = a s + b u` for some `n > 0`, the pairing `q(s, t)` is negative. -/
theorem neg_of_mem_plane (q : LinearMap.BilinForm ℤ M) (hq : ∀ x y, q x y = q y x)
    {s u t : M} {n a b : ℤ} (hn : 0 < n) (hs : q s s = -2) (hu : q u u = 0) (hc : 0 < q s u)
    (ht : q t t = -2) (hut : 0 ≤ q u t) (h : n • t = a • s + b • u) : q s t < 0 := by
  set c := q s u
  have hus : q u s = c := hq u s
  -- `q(u, n t) = a c` and `q(n t, n t) = -2a² + 2abc`
  have h1 : n * q u t = a * c := by
    have := congrArg (q u) h
    simp only [map_smul, map_add, smul_eq_mul, hus, hu] at this
    linear_combination this
  have h2 : n * n * (-2) = -2 * a ^ 2 + 2 * a * b * c := by
    have := congrArg (fun x => q x x) h
    simp only [map_smul, map_add, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
      hs, hu, hus, ht] at this
    linear_combination this
  have h3 : n * q s t = -2 * a + b * c := by
    have := congrArg (q s) h
    simp only [map_smul, map_add, smul_eq_mul, hs] at this
    linear_combination this
  -- `a > 0`
  have ha0 : 0 ≤ a := by
    by_contra hcon
    push Not at hcon
    have h5 : a * c < 0 := mul_neg_of_neg_of_pos hcon hc
    have h6 : 0 ≤ a * c := by rw [← h1]; exact mul_nonneg hn.le hut
    linarith
  have ha : 0 < a := by
    rcases ha0.lt_or_eq with ha | ha
    · exact ha
    · rw [← ha] at h2
      nlinarith
  -- `a · n q(s, t) = -a² - n² < 0`
  have h2' : n * n = a ^ 2 - a * b * c := by
    have h7 : 2 * (n * n - (a ^ 2 - a * b * c)) = 0 := by linear_combination -h2
    have := (mul_eq_zero.1 h7).resolve_left two_ne_zero
    linear_combination this
  have h4 : a * (n * q s t) = -(a ^ 2) - n ^ 2 := by
    rw [h3]
    linear_combination h2'
  have : a * (n * q s t) < 0 := by rw [h4]; nlinarith
  have hnst : n * q s t < 0 := by
    by_contra hcon
    push Not at hcon
    nlinarith
  by_contra hcon
  push Not at hcon
  nlinarith

end LinearMap.BilinForm

universe w u v w'

namespace CategoryTheory.Triangulated

open CategoryTheory Limits

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [HasZeroObject C] [HasShift C ℤ]
  [Preadditive C] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] [Linear k C]
  {Λ : Type w'} [AddCommGroup Λ]

namespace PhaseSemigroupHypotheses

variable {q : LinearMap.BilinForm ℤ Λ} {v : K₀ C →+ Λ} {σ : StabilityCondition.WithClassMap C v}
  {φ : ℝ} (h : PhaseSemigroupHypotheses k C q v σ φ)
include h

/-- Non-isomorphic stable objects of one phase pair nonnegatively. -/
theorem pairing_nonneg_of_not_iso {A A' : C} (hA : σ.slicing.IsStable φ A)
    (hA' : σ.slicing.IsStable φ A') (hne : IsEmpty (A ≅ A')) :
    0 ≤ q (classOf C v A) (classOf C v A') := by
  by_contra hcon
  push Not at hcon
  obtain ⟨e⟩ := h.nonempty_iso_of_pairing_neg hA hA' hcon
  exact hne.false e

/-- **One spherical type.** Let `S` and `V` be stable of phase `φ`, `S` of square `-2`, `V` of
isotropic class `u` with `q(v(S), u) ≠ 0`. Every stable object `T` of phase `φ` whose class is a
root of the rational plane of `v(S)` and `u` is isomorphic to `S`. -/
theorem nonempty_iso_of_mem_plane (hq : ∀ x y, q x y = q y x) {S V T : C}
    (hS : σ.slicing.IsStable φ S) (hV : σ.slicing.IsStable φ V) (hT : σ.slicing.IsStable φ T)
    (hs : q (classOf C v S) (classOf C v S) = -2) (hu : q (classOf C v V) (classOf C v V) = 0)
    (hc : q (classOf C v S) (classOf C v V) ≠ 0)
    (ht : q (classOf C v T) (classOf C v T) = -2)
    (hplane : ∃ n a b : ℤ, n ≠ 0 ∧
      n • classOf C v T = a • classOf C v S + b • classOf C v V) :
    Nonempty (T ≅ S) := by
  -- isomorphic stable objects have equal classes, so these pairs are not isomorphic
  have hSV : IsEmpty (S ≅ V) := ⟨fun e => by
    have := classOf_iso C v e
    rw [this, hu] at hs
    norm_num at hs⟩
  have hVT : IsEmpty (V ≅ T) := ⟨fun e => by
    have := classOf_iso C v e
    rw [this, ht] at hu
    norm_num at hu⟩
  have hc' : 0 < q (classOf C v S) (classOf C v V) :=
    lt_of_le_of_ne (h.pairing_nonneg_of_not_iso hS hV hSV) (Ne.symm hc)
  have hut := h.pairing_nonneg_of_not_iso hV hT hVT
  obtain ⟨n, a, b, hn, hnt⟩ := hplane
  have hneg : q (classOf C v S) (classOf C v T) < 0 := by
    rcases hn.lt_or_gt with hn | hn
    · refine q.neg_of_mem_plane hq (n := -n) (a := -a) (b := -b) (by linarith) hs hu hc' ht hut ?_
      rw [neg_smul, neg_smul, neg_smul, hnt, neg_add]
    · exact q.neg_of_mem_plane hq hn hs hu hc' ht hut hnt
  obtain ⟨e⟩ := h.nonempty_iso_of_pairing_neg hS hT hneg
  exact ⟨e.symm⟩

end PhaseSemigroupHypotheses

end CategoryTheory.Triangulated
