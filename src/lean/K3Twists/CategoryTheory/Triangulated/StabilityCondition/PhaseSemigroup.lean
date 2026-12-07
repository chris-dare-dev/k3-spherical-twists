/-
Copyright (c) 2026 Chris Dare. All rights reserved.
Released under the MIT license.
-/
import K3Twists.CategoryTheory.Triangulated.SerreFunctor.TwoCalabiYau
import DerivedAlgGeo.CategoryTheory.Triangulated.StabilityCondition.Foundation.StabilityCondition
import K3Twists.CategoryTheory.Triangulated.StabilityCondition.Weak.Foundation.Slicing.ExtensionClosure
import K3Twists.CategoryTheory.Triangulated.StabilityCondition.Weak.Foundation.Slicing.ShortStep
import K3Twists.LinearAlgebra.Lattice.PhaseSemigroup

/-!
# Stable objects and the phase semigroup in a 2-Calabi–Yau category

Let `σ` be a stability condition on a `k`-linear 2-Calabi–Yau triangulated category `C`, with
class map `v : K₀(C) → Λ` and a form `q` on `Λ` with `χ = -q ∘ v`. For a phase `φ`, the
generators of the phase are the classes of square at least `-2` whose charge lies on the ray of
phase `φ` (`PhaseSemigroup.phaseGen`). For a K3 surface, `C = D^b(X)`, `v` is the Mukai vector
and `q` the Mukai pairing.

## The statements

* `PhaseSemigroupHypotheses.classes_eq_closure`: **the classes of the nonzero semistable objects
  of phase `φ` are exactly the phase semigroup**, the additive closure of the generators;
* `PhaseSemigroupHypotheses.exists_isStable_iff_not_isDecomposable`: **a root `δ` of the phase
  carries a stable object iff it is not a sum of two elements of the phase semigroup**;
  `PhaseSemigroupHypotheses.isIso_of_isStable` and `nonempty_iso_of_isStable` say such an object
  is unique up to isomorphism, and `selfExtDim_eq_zero_of_isStable` that it is rigid with
  `End = k`;
* `PhaseSemigroupHypotheses.forall_isStable_iff_not_isDecomposable`: **every semistable object of
  phase `φ` of a class `w` of the phase is stable iff `w` is indecomposable**;
  `forall_isStable_iff_forall_root_pos` combines it with the lattice criterion
  (`PhaseSemigroup.PhaseCone.not_isDecomposable_iff_forall_root_pos`) for a primitive isotropic
  class: **iff `q(w, δ) > 0` for every root `δ` of the phase**;
* `PhaseSemigroupHypotheses.pairing_nonneg_of_isStable`: if a stable object of an isotropic class
  `w` of the phase exists, then `q(w, γ) ≥ 0` on the whole phase;
* `PhaseSemigroupHypotheses.forall_root_pos_iff_forall_stable_root_pos` and its nonstrict form:
  **it is enough to test on the classes of the stable spherical objects of the phase.**

The proof of the second statement is the argument of the article: `q(a, δ) + q(b, δ) = -2` makes
one summand, say `a`, pair negatively with `δ`, so `χ(A, S) > 0` for an object `A` of class `a`
and a stable `S` of class `δ`; a nonzero map between them makes `S` a Jordan–Hölder factor of `A`,
`a = δ + r`, and then `b + r = 0` with both charges on the ray.

## The inputs

`PhaseSemigroupHypotheses` takes them as fields, with the sources:

* the 2-Calabi–Yau structure (`TwoCYHypotheses`);
* `finiteLength`: `P(φ)` has finite length, so the class of a nonzero semistable object is a sum
  of classes of stable ones (Bridgeland, arXiv:math/0212237, Lemma 5.2 and the support property;
  Bayer–Bridgeland, arXiv:1310.8266, §2);
* `finrank_end`: a stable object has `End = k` (Schur's lemma in `P(φ)`, `k` algebraically
  closed);
* `hom_of_euler`: `χ(A, S) = -q(v(A), v(S)) > 0` gives a nonzero map `A → S` or `S → A`, by
  Serre duality `ext²(A, S) = hom(S, A)` (Mukai; Huybrechts, *Fourier–Mukai transforms in
  algebraic geometry*, Ch. 10);
* `kernel`, `cokernel`: a nonzero map from an object of `P(φ)` to a stable object of phase `φ` is
  an epimorphism of the abelian category `P(φ)`, and one from a stable object a monomorphism
  (Bridgeland, Lemma 5.2: `P(φ)` is abelian with the stable objects as simple objects);
* `nonempty`: **every generator of the phase is the class of a nonzero semistable object of phase
  `φ`.** This is published for `σ` generic with respect to the class (Bayer–Macrì,
  arXiv:1203.4613, Theorem 6.8, after Toda and Yoshioka; arXiv:1301.6968, Theorem 2.15). The step
  to every `σ` (semistability is a closed condition) has no published proof and no human
  review.

No instance from real objects is built: it needs `D^b(X)` of a K3 surface, which Mathlib does
not have. The consistency model is `K3TwistsTest/PhaseSemigroupModel.lean`; the lattice side of
the Picard-rank-one case is `AlgebraicGeometry/Surface/K3/PicardRankOne/PhaseSemigroup.lean`.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated PhaseSemigroup

universe w' w v u

namespace CategoryTheory.Triangulated

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [HasZeroObject C] [HasShift C ℤ]
  [Preadditive C] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] [Linear k C]
  {Λ : Type w'} [AddCommGroup Λ]

/-- The classes of the stable objects of phase `φ`. -/
def stableClasses {v : K₀ C →+ Λ} (σ : StabilityCondition.WithClassMap C v) (φ : ℝ) : Set Λ :=
  {γ | ∃ S : C, σ.slicing.IsStable φ S ∧ classOf C v S = γ}

variable (k C) in
/-- **The inputs of the phase semigroup theorem** at the phase `φ` of a stability condition `σ`
on a 2-Calabi–Yau category. See the module docstring for the source of each field; `nonempty`
has no published proof at every `σ` and no human review. -/
structure PhaseSemigroupHypotheses (q : LinearMap.BilinForm ℤ Λ) (v : K₀ C →+ Λ)
    (σ : StabilityCondition.WithClassMap C v) (φ : ℝ) : Prop where
  /-- The 2-Calabi–Yau structure. -/
  twoCY : TwoCYHypotheses k C q v
  /-- `P(φ)` has finite length: the class of a nonzero semistable object of phase `φ` is a sum of
  classes of stable objects of phase `φ` (Bridgeland, Lemma 5.2). -/
  finiteLength : ∀ E : C, σ.slicing.P φ E → ¬IsZero E →
    classOf C v E ∈ AddSubsemigroup.closure (stableClasses σ φ)
  /-- Schur's lemma: a stable object has `End = k`. It is a simple object of the abelian category
  `P(φ)` (Bridgeland, arXiv:math/0212237, Lemma 5.2), so its endomorphisms form a
  finite-dimensional division algebra over the algebraically closed field `k`. -/
  finrank_end : ∀ S : C, σ.slicing.IsStable φ S → Module.finrank k (S ⟶ S) = 1
  /-- `χ(A, S) = -q(v(A), v(S)) > 0` gives a nonzero map `A → S` or `S → A` (Serre duality). -/
  hom_of_euler : ∀ A S : C, σ.slicing.P φ A → σ.slicing.P φ S →
    0 < -q (classOf C v A) (classOf C v S) → (∃ f : A ⟶ S, f ≠ 0) ∨ ∃ f : S ⟶ A, f ≠ 0
  /-- A nonzero map to a stable object is an epimorphism of `P(φ)`: its kernel is in `P(φ)`,
  which is abelian (Bridgeland, arXiv:math/0212237, Lemma 5.2). -/
  kernel : ∀ (A S : C) (f : A ⟶ S), σ.slicing.P φ A → σ.slicing.IsStable φ S → f ≠ 0 →
    ∃ (K : C) (i : K ⟶ A) (δ : S ⟶ K⟦(1 : ℤ)⟧),
      Triangle.mk i f δ ∈ distTriang C ∧ σ.slicing.P φ K
  /-- A nonzero map from a stable object is a monomorphism of `P(φ)`: its cokernel is in
  `P(φ)`, which is abelian (Bridgeland, arXiv:math/0212237, Lemma 5.2). -/
  cokernel : ∀ (S A : C) (f : S ⟶ A), σ.slicing.IsStable φ S → σ.slicing.P φ A → f ≠ 0 →
    ∃ (Q : C) (g : A ⟶ Q) (δ : Q ⟶ S⟦(1 : ℤ)⟧),
      Triangle.mk f g δ ∈ distTriang C ∧ σ.slicing.P φ Q
  /-- **Every generator of the phase is realized** by a nonzero semistable object of phase `φ`.
  Published for `σ` generic with respect to the class (Bayer–Macrì, arXiv:1203.4613,
  Theorem 6.8); at every `σ` it has no published proof and no human review. -/
  nonempty : ∀ γ ∈ phaseGen q σ.Z φ, ∃ E : C, σ.slicing.P φ E ∧ ¬IsZero E ∧ classOf C v E = γ

namespace PhaseSemigroupHypotheses

variable {q : LinearMap.BilinForm ℤ Λ} {v : K₀ C →+ Λ} {σ : StabilityCondition.WithClassMap C v}
  {φ : ℝ} (h : PhaseSemigroupHypotheses k C q v σ φ)
include h

omit [Field k] [Linear k C] h in
/-- The charge of a nonzero semistable object of phase `φ` lies on the ray. -/
theorem onRay_of_semistable {E : C} (hE : σ.slicing.P φ E) (hE0 : ¬IsZero E) :
    OnRay σ.Z φ (classOf C v E) := by
  obtain ⟨m, hm, hZ⟩ := σ.compatible φ E hE hE0
  exact ⟨m, hm, hZ⟩

omit h in
/-- A stable object has no negative self-extensions. -/
theorem hom_shift_eq_zero_of_semistable {S : C} (hS : σ.slicing.P φ S) (n : ℤ) (hn : n < 0)
    (f : S ⟶ S⟦n⟧) : f = 0 :=
  σ.slicing.hom_vanishing φ (φ + n) S (S⟦n⟧) (by have : (n : ℝ) < 0 := by exact_mod_cast hn
                                                 linarith)
    hS ((σ.slicing.shift_int C φ S n).mp hS) f

/-- **A stable object is rigid**: `e(S) = 2 + q(v(S), v(S))` by Riemann–Roch, with `End = k`. -/
theorem selfExtDim_eq_of_isStable {S : C} (hS : σ.slicing.IsStable φ S) :
    (selfExtDim k S : ℤ) = 2 + q (classOf C v S) (classOf C v S) :=
  h.twoCY.riemannRoch S (h.finrank_end S hS)
    (fun n hn f => hom_shift_eq_zero_of_semistable hS.1 n hn f)

/-- **The class of a stable object is a generator of the phase**: its square is at least `-2`,
and its charge lies on the ray. -/
theorem mem_phaseGen_of_isStable {S : C} (hS : σ.slicing.IsStable φ S) :
    classOf C v S ∈ phaseGen q σ.Z φ := by
  refine ⟨?_, onRay_of_semistable hS.1 hS.2.1⟩
  have := h.selfExtDim_eq_of_isStable hS
  omega

/-- The square of the class of a stable object is even. -/
theorem even_of_isStable {S : C} (hS : σ.slicing.IsStable φ S) :
    Even (q (classOf C v S) (classOf C v S)) := by
  obtain ⟨r, hr⟩ := h.twoCY.even S
  have := h.selfExtDim_eq_of_isStable hS
  exact ⟨r - 1, by push_cast [hr] at this; omega⟩

/-- A stable class of negative square is a root. -/
theorem isRoot_of_isStable {S : C} (hS : σ.slicing.IsStable φ S)
    (hneg : q (classOf C v S) (classOf C v S) < 0) :
    q (classOf C v S) (classOf C v S) = -2 := by
  have h1 := (h.mem_phaseGen_of_isStable hS).1
  obtain ⟨r, hr⟩ := h.even_of_isStable hS
  omega

/-- The stable classes are generators of the phase. -/
theorem stableClasses_subset : stableClasses σ φ ⊆ phaseGen q σ.Z φ := by
  rintro _ ⟨S, hS, rfl⟩
  exact h.mem_phaseGen_of_isStable hS

/-- The class of a nonzero semistable object of phase `φ` lies in the phase semigroup. -/
theorem mem_closure_of_semistable {E : C} (hE : σ.slicing.P φ E) (hE0 : ¬IsZero E) :
    classOf C v E ∈ AddSubsemigroup.closure (phaseGen q σ.Z φ) :=
  AddSubsemigroup.closure_mono h.stableClasses_subset (h.finiteLength E hE hE0)

omit [Field k] [Linear k C] h in
/-- `P(φ)` is closed under extensions. -/
theorem semistable_ext₂ [IsTriangulated C] {X₁ X₂ X₃ : C} {f : X₁ ⟶ X₂} {g : X₂ ⟶ X₃}
    {δ : X₃ ⟶ X₁⟦(1 : ℤ)⟧} (hT : Triangle.mk f g δ ∈ distTriang C) (h₁ : σ.slicing.P φ X₁)
    (h₃ : σ.slicing.P φ X₃) : σ.slicing.P φ X₂ :=
  σ.slicing.semistable_of_geProp_of_leProp
    (σ.slicing.geProp_ext₂ hT (σ.slicing.geProp_of_semistable C h₁)
      (σ.slicing.geProp_of_semistable C h₃))
    (σ.slicing.leProp_ext₂ hT (σ.slicing.leProp_of_semistable C h₁ le_rfl)
      (σ.slicing.leProp_of_semistable C h₃ le_rfl))

/-- **The classes of the nonzero semistable objects of phase `φ` are the phase semigroup.** -/
theorem classes_eq_closure [IsTriangulated C] :
    {γ | ∃ E : C, σ.slicing.P φ E ∧ ¬IsZero E ∧ classOf C v E = γ} =
      AddSubsemigroup.closure (phaseGen q σ.Z φ) := by
  ext γ
  constructor
  · rintro ⟨E, hE, hE0, rfl⟩
    exact h.mem_closure_of_semistable hE hE0
  · intro hγ
    induction hγ using AddSubsemigroup.closure_induction with
    | mem γ hγ => exact h.nonempty γ hγ
    | add a b _ _ iha ihb =>
      obtain ⟨A, hA, hA0, rfl⟩ := iha
      obtain ⟨B, hB, -, rfl⟩ := ihb
      have hT := binaryBiproductTriangle_distinguished A B
      refine ⟨A ⊞ B, semistable_ext₂ hT hA hB, fun hz => hA0 ?_, ?_⟩
      · exact IsZero.of_mono biprod.inl hz
      · exact classOf_triangle C v _ hT

/-- **A nonzero map between stable objects of one phase is an isomorphism.** -/
theorem isIso_of_isStable {S S' : C} (hS : σ.slicing.IsStable φ S)
    (hS' : σ.slicing.IsStable φ S') {f : S ⟶ S'} (hf : f ≠ 0) : IsIso f := by
  obtain ⟨K, i, δ, hT, hK⟩ := h.kernel S S' f hS.1 hS' hf
  rcases hS.2.2 i f δ hT hK hS'.1 with hK0 | hS'0
  · exact (Triangle.isZero₁_iff_isIso₂ _ hT).mp hK0
  · exact absurd hS'0 hS'.2.1

/-- Two stable objects of phase `φ` whose classes pair negatively are isomorphic. -/
theorem nonempty_iso_of_pairing_neg {S S' : C} (hS : σ.slicing.IsStable φ S)
    (hS' : σ.slicing.IsStable φ S') (hneg : q (classOf C v S) (classOf C v S') < 0) :
    Nonempty (S ≅ S') := by
  rcases h.hom_of_euler S S' hS.1 hS'.1 (by linarith) with ⟨f, hf⟩ | ⟨f, hf⟩
  · have := h.isIso_of_isStable hS hS' hf
    exact ⟨asIso f⟩
  · have := h.isIso_of_isStable hS' hS hf
    exact ⟨(asIso f).symm⟩

/-- **Uniqueness**: two stable objects of phase `φ` with the same root class are isomorphic. -/
theorem nonempty_iso_of_isStable {S S' : C} (hS : σ.slicing.IsStable φ S)
    (hS' : σ.slicing.IsStable φ S') (hcl : classOf C v S = classOf C v S')
    (hroot : q (classOf C v S) (classOf C v S) = -2) : Nonempty (S ≅ S') :=
  h.nonempty_iso_of_pairing_neg hS hS' (by rw [← hcl, hroot]; norm_num)

/-- A stable object of root class is rigid with `End = k`: `Ext¹(S, S) = 0`. -/
theorem selfExtDim_eq_zero_of_isStable {S : C} (hS : σ.slicing.IsStable φ S)
    (hroot : q (classOf C v S) (classOf C v S) = -2) : selfExtDim k S = 0 := by
  have := h.selfExtDim_eq_of_isStable hS
  omega

/-- **A root of the phase carries a stable object iff it is indecomposable in the phase
semigroup.** -/
theorem exists_isStable_iff_not_isDecomposable {δ : Λ} (hδ : δ ∈ phaseGen q σ.Z φ)
    (hδδ : q δ δ = -2) :
    (∃ S : C, σ.slicing.IsStable φ S ∧ classOf C v S = δ) ↔
      ¬IsDecomposable (phaseGen q σ.Z φ) δ := by
  have hS_ray : ∀ g ∈ phaseGen q σ.Z φ, OnRay σ.Z φ g := fun g hg => hg.2
  constructor
  · rintro ⟨S, hS, rfl⟩ ⟨a, ha, b, hb, hab⟩
    set G := phaseGen q σ.Z φ
    set δ' := classOf C v S
    -- a negative pairing with `δ` is carried by a generator
    have claim : ∀ x ∈ AddSubsemigroup.closure G, q x δ' < 0 → ∃ g ∈ G, q g δ' < 0 ∧
        ∃ R : Λ, (R = 0 ∨ R ∈ AddSubsemigroup.closure G) ∧ x = g + R := by
      intro x hx
      induction hx using AddSubsemigroup.closure_induction with
      | mem g hg => exact fun hneg => ⟨g, hg, hneg, 0, Or.inl rfl, by rw [add_zero]⟩
      | add x y hx hy ihx ihy =>
        intro hneg
        rw [map_add, LinearMap.add_apply] at hneg
        by_cases hx' : q x δ' < 0
        · obtain ⟨g, hg, hgn, R, hR, rfl⟩ := ihx hx'
          refine ⟨g, hg, hgn, R + y, Or.inr ?_, by rw [add_assoc]⟩
          rcases hR with rfl | hR
          · rwa [zero_add]
          · exact add_mem hR hy
        · obtain ⟨g, hg, hgn, R, hR, rfl⟩ := ihy (by linarith)
          refine ⟨g, hg, hgn, x + R, Or.inr ?_, by abel⟩
          rcases hR with rfl | hR
          · rwa [add_zero]
          · exact add_mem hx hR
    have hsum : q a δ' + q b δ' = -2 := by
      rw [← LinearMap.add_apply, ← map_add, ← hab, hδδ]
    obtain ⟨a, ha, b, hb, hab, hneg⟩ : ∃ a ∈ AddSubsemigroup.closure G,
        ∃ b ∈ AddSubsemigroup.closure G, δ' = a + b ∧ q a δ' < 0 := by
      by_cases hna : q a δ' < 0
      · exact ⟨a, ha, b, hb, hab, hna⟩
      · exact ⟨b, hb, a, ha, by rw [hab, add_comm], by linarith⟩
    obtain ⟨g, hg, hgneg, R, hR, rfl⟩ := claim a ha hneg
    -- realize `g`; a nonzero map makes `S` a Jordan–Hölder factor: `g = δ + r`
    obtain ⟨A, hA, hA0, hAcl⟩ := h.nonempty g hg
    have hχ : 0 < -q (classOf C v A) (classOf C v S) := by rw [hAcl]; linarith
    obtain ⟨r, hr, hgr⟩ : ∃ r : Λ, (r = 0 ∨ r ∈ AddSubsemigroup.closure G) ∧ g = δ' + r := by
      rcases h.hom_of_euler A S hA hS.1 hχ with ⟨f, hf⟩ | ⟨f, hf⟩
      · obtain ⟨K, i, d, hT, hK⟩ := h.kernel A S f hA hS hf
        have hcl : classOf C v A = classOf C v K + classOf C v S := classOf_triangle C v _ hT
        refine ⟨classOf C v K, ?_, by rw [← hAcl, hcl, add_comm]⟩
        by_cases hK0 : IsZero K
        · exact Or.inl (classOf_isZero C v hK0)
        · exact Or.inr (h.mem_closure_of_semistable hK hK0)
      · obtain ⟨Q, g', d, hT, hQ⟩ := h.cokernel S A f hS hA hf
        have hcl : classOf C v A = classOf C v S + classOf C v Q := classOf_triangle C v _ hT
        refine ⟨classOf C v Q, ?_, by rw [← hAcl, hcl]⟩
        by_cases hQ0 : IsZero Q
        · exact Or.inl (classOf_isZero C v hQ0)
        · exact Or.inr (h.mem_closure_of_semistable hQ hQ0)
    -- then `r + (R + b) = 0`, with `R + b` in the closure
    have hRb : R + b ∈ AddSubsemigroup.closure G := by
      rcases hR with rfl | hR
      · rwa [zero_add]
      · exact add_mem hR hb
    have h0 : r + (R + b) = 0 := by
      have e := hab
      rw [hgr] at e
      have : δ' + (r + (R + b)) = δ' + 0 := by rw [add_zero]; nth_rewrite 2 [e]; abel
      exact add_left_cancel this
    rcases hr with rfl | hr
    · rw [zero_add] at h0
      have := (onRay_of_mem_closure hS_ray hRb).ne_zero
      rw [h0, map_zero] at this
      exact this rfl
    · exact add_ne_zero_of_mem_closure hS_ray hr hRb h0
  · intro hind
    obtain ⟨E, hE, hE0, hcl⟩ := h.nonempty δ hδ
    refine ⟨E, ⟨hE, hE0, ?_⟩, hcl⟩
    intro N Q i p d hT hN hQ
    by_contra hne
    push Not at hne
    apply hind
    refine ⟨classOf C v N, h.mem_closure_of_semistable hN hne.1, classOf C v Q,
      h.mem_closure_of_semistable hQ hne.2, ?_⟩
    rw [← hcl]
    exact classOf_triangle C v _ hT

/-! ### Isotropic classes -/

/-- **Every semistable object of a class of the phase is stable iff the class is
indecomposable.** If `w = a + b`, the direct sum of objects of classes `a` and `b` is semistable
and not stable; a semistable object that is not stable is an extension of two nonzero
semistable objects of the phase. -/
theorem forall_isStable_iff_not_isDecomposable [IsTriangulated C] {w : Λ}
    (hw : w ∈ phaseGen q σ.Z φ) :
    (∀ E : C, σ.slicing.P φ E → classOf C v E = w → σ.slicing.IsStable φ E) ↔
      ¬IsDecomposable (phaseGen q σ.Z φ) w := by
  constructor
  · rintro hall ⟨a, ha, b, hb, rfl⟩
    have ha' : a ∈ {γ | ∃ E : C, σ.slicing.P φ E ∧ ¬IsZero E ∧ classOf C v E = γ} := by
      rw [h.classes_eq_closure]; exact ha
    have hb' : b ∈ {γ | ∃ E : C, σ.slicing.P φ E ∧ ¬IsZero E ∧ classOf C v E = γ} := by
      rw [h.classes_eq_closure]; exact hb
    obtain ⟨A, hA, hA0, rfl⟩ := ha'
    obtain ⟨B, hB, hB0, rfl⟩ := hb'
    have hT := binaryBiproductTriangle_distinguished A B
    have hE := hall (A ⊞ B) (semistable_ext₂ hT hA hB) (classOf_triangle C v _ hT)
    rcases hE.2.2 biprod.inl biprod.snd 0 hT hA hB with h0 | h0
    · exact hA0 h0
    · exact hB0 h0
  · intro hind E hE hcl
    have hE0 : ¬IsZero E := by
      intro hz
      have := hw.2.ne_zero
      rw [← hcl, classOf_isZero C v hz, map_zero] at this
      exact this rfl
    refine ⟨hE, hE0, ?_⟩
    intro N Q i p d hT hN hQ
    by_contra hne
    push Not at hne
    exact hind ⟨_, h.mem_closure_of_semistable hN hne.1, _, h.mem_closure_of_semistable hQ hne.2,
      by rw [← hcl]; exact classOf_triangle C v _ hT⟩

/-- **The criterion for an isotropic class.** For a primitive isotropic class `w` of the phase,
in a torsion-free even lattice whose phase hyperplane satisfies the cone facts: every
semistable object of class `w` and phase `φ` is stable iff `q(w, δ) > 0` for every root `δ` of
the phase. -/
theorem forall_isStable_iff_forall_root_pos [IsTriangulated C] [NoZeroSMulDivisors ℤ Λ]
    (hC : PhaseCone q σ.Z φ) {w : Λ} (hw : w ∈ phaseGen q σ.Z φ) (hww : q w w = 0)
    (hprim : ∀ (n : ℤ) (u : Λ), w = n • u → n = 1 ∨ n = -1) (heven : ∀ x, Even (q x x)) :
    (∀ E : C, σ.slicing.P φ E → classOf C v E = w → σ.slicing.IsStable φ E) ↔
      ∀ δ ∈ phaseGen q σ.Z φ, q δ δ = -2 → 0 < q w δ := by
  rw [h.forall_isStable_iff_not_isDecomposable hw,
    hC.not_isDecomposable_iff_forall_root_pos hw hww hprim heven]

/-- A stable object of a class `w` of nonnegative square pairs nonnegatively with every stable
class of the phase: a negative pairing with a stable `S` of negative square would give a nonzero
map between two stable objects of one phase, so `S ≅ E`. -/
theorem pairing_nonneg_stableClass (hC : PhaseCone q σ.Z φ) {E : C}
    (hE : σ.slicing.IsStable φ E) (hww : 0 ≤ q (classOf C v E) (classOf C v E)) {S : C}
    (hS : σ.slicing.IsStable φ S) : 0 ≤ q (classOf C v E) (classOf C v S) := by
  by_cases hss : 0 ≤ q (classOf C v S) (classOf C v S)
  · exact hC.nonneg _ _ (onRay_of_semistable hE.1 hE.2.1) (onRay_of_semistable hS.1 hS.2.1) hww hss
  · by_contra hneg
    push Not at hneg
    obtain ⟨e⟩ := h.nonempty_iso_of_pairing_neg hS hE (by rw [hC.symm]; exact hneg)
    rw [classOf_iso C v e] at hss
    exact hss hww

/-- **A stable object of an isotropic class forces `q(w, ·) ≥ 0` on the phase.** If a stable
object of class `w` and phase `φ` exists and `q(w, w) = 0`, then `q(w, γ) ≥ 0` for every
generator `γ` of the phase, in particular for every root of the phase. -/
theorem pairing_nonneg_of_isStable (hC : PhaseCone q σ.Z φ) {E : C}
    (hE : σ.slicing.IsStable φ E) (hww : q (classOf C v E) (classOf C v E) = 0) :
    ∀ γ ∈ phaseGen q σ.Z φ, 0 ≤ q (classOf C v E) γ := by
  intro γ hγ
  obtain ⟨D, hD, hD0, rfl⟩ := h.nonempty γ hγ
  refine hC.pairing_nonneg_of_mem_closure (onRay_of_semistable hE.1 hE.2.1) hww.ge
    (fun g hg => ?_) (fun g hg _ => ?_) (h.finiteLength D hD hD0)
  · exact (h.stableClasses_subset hg).2
  · obtain ⟨S, hS, rfl⟩ := hg
    exact h.pairing_nonneg_stableClass hC hE hww.ge hS

/-- **It is enough to test on the stable spheres.** For a class `w` of the forward cone of the
phase, `q(w, δ) > 0` for every root `δ` of the phase iff it holds on the classes of the stable
objects of phase `φ` of root class. -/
theorem forall_root_pos_iff_forall_stable_root_pos (hC : PhaseCone q σ.Z φ) {w : Λ}
    (hw : OnRay σ.Z φ w) (hww : 0 ≤ q w w) :
    (∀ δ ∈ phaseGen q σ.Z φ, q δ δ = -2 → 0 < q w δ) ↔
      ∀ S : C, σ.slicing.IsStable φ S → q (classOf C v S) (classOf C v S) = -2 →
        0 < q w (classOf C v S) := by
  constructor
  · intro hall S hS hroot
    exact hall _ (h.mem_phaseGen_of_isStable hS) hroot
  · intro hall δ hδ hδδ
    obtain ⟨D, hD, hD0, rfl⟩ := h.nonempty δ hδ
    refine (hC.pairing_pos_of_mem_closure hw hww (fun g hg => (h.stableClasses_subset hg).2)
      (fun g hg hneg => ?_) (h.finiteLength D hD hD0)).2 (by rw [hδδ]; norm_num)
    obtain ⟨S, hS, rfl⟩ := hg
    exact hall S hS (h.isRoot_of_isStable hS hneg)

/-- The nonstrict form of `forall_root_pos_iff_forall_stable_root_pos`. -/
theorem forall_root_nonneg_iff_forall_stable_root_nonneg (hC : PhaseCone q σ.Z φ) {w : Λ}
    (hw : OnRay σ.Z φ w) (hww : 0 ≤ q w w) :
    (∀ δ ∈ phaseGen q σ.Z φ, q δ δ = -2 → 0 ≤ q w δ) ↔
      ∀ S : C, σ.slicing.IsStable φ S → q (classOf C v S) (classOf C v S) = -2 →
        0 ≤ q w (classOf C v S) := by
  constructor
  · intro hall S hS hroot
    exact hall _ (h.mem_phaseGen_of_isStable hS) hroot
  · intro hall δ hδ _
    obtain ⟨D, hD, hD0, rfl⟩ := h.nonempty δ hδ
    refine hC.pairing_nonneg_of_mem_closure hw hww (fun g hg => (h.stableClasses_subset hg).2)
      (fun g hg hneg => ?_) (h.finiteLength D hD hD0)
    obtain ⟨S, hS, rfl⟩ := hg
    exact hall S hS (h.isRoot_of_isStable hS hneg)

end PhaseSemigroupHypotheses

end CategoryTheory.Triangulated
