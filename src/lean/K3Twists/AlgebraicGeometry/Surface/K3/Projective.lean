/-
Copyright (c) 2026 Chris Dare. All rights reserved.
Released under the MIT license.
-/
import K3Twists.CategoryTheory.Triangulated.StabilityCondition.StableNormGraph
import K3Twists.CategoryTheory.Triangulated.SerreFunctor.Objects
import Mathlib.CategoryTheory.Idempotents.Basic

/-!
# A projective K3 surface as one structure of hypotheses

`ProjectiveK3Hypotheses` gathers what the theorems on the distinguished component `Stab†(X)` of a
complex projective K3 surface `X` use about `D^b(X)`, its Mukai lattice and `Stab†(X)`, each fact
a field with its source. It extends `StabilitySpaceHypotheses` (the metric, the support property,
the action of autoequivalences, Ikeda subadditivity) by:

* **the category**: `D^b(X)` is `ℂ`-linear, Hom-finite, idempotent complete (Balmer–Schlichting,
  J. Algebra 236 (2001)) and `2`-Calabi–Yau, with Mukai's lemma and Riemann–Roch for simple
  objects (`twoCY`, `serre`); the Euler form descends to the Mukai lattice with Mukai's sign,
  `χ(E, F) = -⟨v(E), v(F)⟩` (Mukai; Huybrechts, *Fourier–Mukai transforms in algebraic
  geometry*, Ch. 10);
* **the lattice**: `N(X)` is free of finite rank, `v` is surjective onto it, the Mukai pairing is
  symmetric and even;
* **a very ample line bundle** `L` with its powers `L^j`: line bundles are spherical and
  indecomposable, `Hom(L^j, L^{j+1}) = H⁰(X, L) ≠ 0`, and `G = 𝒪_X ⊕ L⁻¹ ⊕ L⁻²` is a split
  generator (Orlov, arXiv:0804.1163, Theorem 4);
* **the covering theorem**: the central charge map is a covering of the period domain `P₀⁺(X)`,
  on which no root has charge zero (Bridgeland, arXiv:math/0307164, Theorems 1.1 and 13.3); the
  group `Γ₀` of autoequivalences which preserve `Stab†(X)` and act trivially on cohomology acts
  trivially on classes, contains the even shifts and is transitive on the fibres (the covering is
  normal: Bayer–Bridgeland, arXiv:1310.8266, Theorem 1.1, and the proof of Bridgeland's
  Theorem 13.3);
* **line bundles determine the deck transformations**: an element of `Γ₀` fixing `L^j` for
  `0 ≤ j ≤ n` up to isomorphism, where `X ⊂ ℙⁿ` is the embedding by `|L|`, acts trivially. This is
  the consequence used of a lemma whose proof rests on Beilinson's theorem (Funct. Anal. Appl. 12
  (1978)), on the description of autoequivalences preserving skyscraper sheaves (Huybrechts,
  *Fourier–Mukai transforms*, Corollary 5.23) and on the Torelli theorem (Barth–Peters–Van de
  Ven, *Compact complex surfaces*, Theorem VIII.11.1);
* **the spherical objects**, one from each class up to shift, and **their twists**, exact
  autoequivalences acting on classes by the reflection `x ↦ x + ⟨v(S), x⟩ v(S)` (Seidel–Thomas,
  arXiv:math/0001043);
* **non-empty moduli** at stability conditions generic for a class: a class `m v₀` with `v₀`
  primitive and `v₀² ≥ -2` is the class of a semistable object (Bayer–Macrì, arXiv:1203.4613,
  Theorem 6.8, after Toda and Yoshioka), and the generic stability conditions are dense
  (Bayer–Lahoz–Macrì–Nuer–Perry–Stellari, arXiv:1902.08184, Lemma 12.13);
* **masses determine the point**: two stability conditions at which the spherical objects have
  proportional masses differ by the action of `ℂ` (Kikuta–Koseki–Ouchi, arXiv:2504.12253,
  Theorem 1.2), with the action of `ℂ` given by `cAct`.

The signature `(2, ρ)` of the Mukai lattice and the dg enhancement are not fields: the theorems
of this file and of `Compactification.lean` do not use them.

## Consequences

* `ProjectiveK3Hypotheses.conditionT`, `conditionR`, `conditionF`: the three conditions of the
  finiteness criterion, with the powers `L^j`, `0 ≤ j ≤ n`, as the rigid objects;
* `ProjectiveK3Hypotheses.exists_semistable`: **non-empty moduli at every stability condition**,
  in every phase of the ray of the charge, from the generic statement and the closedness of the
  set where a class is semistable (`StabilitySpaceHypotheses.SemistableClassClosed`, a statement
  of the general theory taken as a hypothesis);
* `ProjectiveK3Hypotheses.sq_classOf_marked`: spherical objects have classes of square `-2`.

## Real objects

No instance is built: neither Mathlib nor this library has the derived category of a K3 surface
or a space of stability conditions on it. The structure is meant to be instantiated from
`D^b(X)` and `Stab†(X)` once they exist. No consistency model is built either: the fields ask
for nonzero spherical objects and nonzero maps between line bundles, which the degenerate
models of the other interfaces (a category of zero objects, a one-point space) do not have.

## Tags

K3 surface, stability condition, covering map, spherical object, Mukai lattice
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated Set

universe u v u'

namespace CategoryTheory.Triangulated.StabilitySpaceHypotheses

variable {C : Type u} [Category.{v} C] [HasZeroObject C] [HasShift C ℤ]
  [Preadditive C] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]
  {Λ : Type u'} [AddCommGroup Λ] {v : K₀ C →+ Λ}
  {Stab : Type*} [PseudoMetricSpace Stab] {Γ : Type*} [Group Γ] [MulAction Γ Stab]
  (I : StabilitySpaceHypotheses C v Stab Γ)

/-- `w` is the class of a nonzero semistable object at `σ`. -/
def IsSemistableClass (σ : Stab) (w : Λ) : Prop :=
  ∃ (φ : ℝ) (E : C), (I.cond σ).slicing.P φ E ∧ ¬IsZero E ∧ classOf C v E = w

/-- **Semistable classes form a closed condition**: if `w` is the class of a semistable object
at a dense set of points of the component, it is at every point. A statement of the general
theory (it follows from the support property and the metric), taken as a hypothesis. -/
def SemistableClassClosed : Prop :=
  ∀ w : Λ, Dense {σ | I.IsSemistableClass σ w} → ∀ σ, I.IsSemistableClass σ w

end CategoryTheory.Triangulated.StabilitySpaceHypotheses

namespace AlgebraicGeometry.K3

open CategoryTheory.Triangulated CategoryTheory.SerreFunctor
open CategoryTheory.Triangulated.WeakStabilityCondition.StabilityCondition.GroupAction

variable {C : Type u} [Category.{v} C] [HasZeroObject C] [HasShift C ℤ]
  [Preadditive C] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] [Linear ℂ C]
  {Λ : Type u'} [AddCommGroup Λ]

/-- `w` is primitive: it is not a multiple `n u` with `|n| ≥ 2`. -/
def IsPrimitiveClass (w : Λ) : Prop :=
  w ≠ 0 ∧ ∀ (n : ℤ) (u : Λ), w = n • u → n = 1 ∨ n = -1

variable (C) in
/-- **A complex projective K3 surface**: `C = D^b(X)` with the Mukai vector `v` to the Mukai
lattice `Λ = N(X)` with its pairing `q`, the distinguished component `Stab = Stab†(X)` and a
group `Γ` of autoequivalences preserving it; `Mark` indexes the spherical objects up to shift.
See the module docstring for the source of each field. -/
structure ProjectiveK3Hypotheses (q : LinearMap.BilinForm ℤ Λ) (v : K₀ C →+ Λ)
    (Stab : Type*) [PseudoMetricSpace Stab] (Γ : Type*) [Group Γ] [MulAction Γ Stab]
    (Mark : Type*) extends StabilitySpaceHypotheses C v Stab Γ where
  /-- `D^b(X)` is Hom-finite, `2`-Calabi–Yau, with Mukai's lemma and Riemann–Roch. -/
  twoCY : TwoCYHypotheses ℂ C q v
  /-- `D^b(X)` is idempotent complete (Balmer–Schlichting). -/
  idempotentComplete : IsIdempotentComplete C
  /-- `χ(E, F) = -⟨v(E), v(F)⟩` (Riemann–Roch). -/
  eulerDescends : EulerDescends ℂ q v
  /-- The Mukai lattice is free. -/
  free : Module.Free ℤ Λ
  /-- The Mukai lattice has finite rank. -/
  finite : Module.Finite ℤ Λ
  /-- The Mukai vector is onto `N(X)`. -/
  surjective_v : Function.Surjective v
  /-- The Mukai pairing is symmetric. -/
  symm : ∀ x y, q x y = q y x
  /-- The Mukai pairing is even. -/
  even : ∀ x, Even (q x x)
  /-- A Serre functor of `D^b(X)`. -/
  serreData : SerreFunctorData ℂ C
  /-- The Serre functor is the shift by two: `ω_X` is trivial. -/
  serre_iso : Nonempty (serreData.S ≅ shiftFunctor C (2 : ℤ))
  /-- The powers `L^j` of a very ample line bundle `L`. -/
  lineBundle : ℤ → C
  /-- `X ⊂ ℙⁿ` is the embedding by the complete linear system of `L`. -/
  n : ℕ
  /-- A line bundle on a K3 surface is spherical. -/
  lineBundle_spherical : ∀ j, IsSphericalObject serreData 2 (lineBundle j)
  /-- A line bundle is indecomposable. -/
  lineBundle_indecomposable : ∀ j, Indecomposable (lineBundle j)
  /-- `Hom(L^j, L^{j+1}) = H⁰(X, L) ≠ 0`. -/
  hom_lineBundle_ne_zero : ∀ j, ∃ f : lineBundle j ⟶ lineBundle (j + 1), f ≠ 0
  /-- The generator `G = 𝒪_X ⊕ L⁻¹ ⊕ L⁻²`. -/
  G : C
  generator_iso : Nonempty (G ≅ lineBundle 0 ⊞ lineBundle (-1) ⊞ lineBundle (-2))
  /-- `G` is a split generator (Orlov, arXiv:0804.1163, Theorem 4). -/
  isSplitGenerator : IsSplitGenerator G
  /-- The period domain `P₀⁺(X)`: the component of the charges whose real and imaginary parts
  span a positive definite plane, with the root hyperplanes removed. -/
  periodDomain : Set (Λ → ℂ)
  charge_mem_periodDomain : ∀ σ, ⇑(cond σ).Z ∈ periodDomain
  /-- **Bridgeland's covering theorem** (arXiv:math/0307164, Theorems 1.1 and 13.3): the
  central charge map is a covering map onto `P₀⁺(X)`. -/
  isCoveringMap_period :
    IsCoveringMap (fun σ => (⟨⇑(cond σ).Z, charge_mem_periodDomain σ⟩ : periodDomain))
  /-- The covering is onto `P₀⁺(X)`. -/
  surjective_period : ∀ Z ∈ periodDomain, ∃ σ, ⇑(cond σ).Z = Z
  /-- No root has charge zero on `P₀⁺(X)`. -/
  ne_zero_of_root : ∀ Z ∈ periodDomain, ∀ δ : Λ, q δ δ = -2 → Z δ ≠ 0
  /-- The deck group `Γ₀`: autoequivalences preserving `Stab†(X)` and acting trivially on
  `H*(X, ℤ)`. -/
  deck : Subgroup Γ
  /-- `Γ₀` acts trivially on classes and contains the even shifts. -/
  deck_isDeckLike : toStabilitySpaceHypotheses.IsDeckLike deck
  /-- **Normality of the covering** (Bayer–Bridgeland, arXiv:1310.8266, Theorem 1.1; the proof
  of Bridgeland, arXiv:math/0307164, Theorem 13.3): `Γ₀` is transitive on the fibres. -/
  deck_transitive : toStabilitySpaceHypotheses.ConditionT deck
  /-- **Line bundles determine the deck transformations** (Beilinson; Huybrechts, Corollary
  5.23; the Torelli theorem): an element of `Γ₀` fixing `L^j`, `0 ≤ j ≤ n`, acts trivially. -/
  deck_fixes_lineBundles :
    toStabilitySpaceHypotheses.ConditionF deck (fun j : Fin (n + 1) => lineBundle j)
  /-- The spherical objects, one from each class up to shift. -/
  marked : Mark → C
  marked_spherical : ∀ i, IsSphericalObject serreData 2 (marked i)
  exists_marked : ∀ E : C, IsSphericalObject serreData 2 E →
    ∃ (i : Mark) (m : ℤ), Nonempty (E ≅ (marked i)⟦m⟧)
  marked_unique : ∀ (i j : Mark) (m : ℤ), Nonempty (marked i ≅ (marked j)⟦m⟧) → i = j
  /-- The spherical twist `T_S` (Seidel–Thomas, arXiv:math/0001043). -/
  twist : ∀ S : C, IsSphericalObject serreData 2 S → TriEquiv C
  /-- `T_S` acts on classes by the reflection in `v(S)`. -/
  classOf_twist : ∀ (S : C) (hS : IsSphericalObject serreData 2 S) (E : C),
    classOf C v ((twist S hS).e.functor.obj E) =
      classOf C v E + q (classOf C v S) (classOf C v E) • classOf C v S
  /-- Stability conditions generic with respect to a class. -/
  IsGeneric : Stab → Λ → Prop
  /-- The generic stability conditions are dense (Bayer–Lahoz–Macrì–Nuer–Perry–Stellari,
  arXiv:1902.08184, Lemma 12.13). -/
  dense_isGeneric : ∀ w, Dense {σ | IsGeneric σ w}
  /-- **Non-empty moduli at generic stability conditions** (Bayer–Macrì, arXiv:1203.4613,
  Theorem 6.8): a class `m v₀`, `m > 0`, `v₀` primitive with `v₀² ≥ -2`, is the class of a
  nonzero semistable object. -/
  exists_semistable_of_generic : ∀ (σ : Stab) (m : ℕ) (w₀ : Λ), 0 < m → IsPrimitiveClass w₀ →
    -2 ≤ q w₀ w₀ → IsGeneric σ (m • w₀) →
      toStabilitySpaceHypotheses.IsSemistableClass σ (m • w₀)
  /-- The action of `ℂ` on `Stab`: `λ` multiplies the charge by `e^{-iπλ}`. -/
  cAct : ℂ → Stab → Stab
  charge_cAct : ∀ (t : ℂ) (σ : Stab) (x : Λ),
    (cond (cAct t σ)).Z x = Complex.exp (-Real.pi * Complex.I * t) * (cond σ).Z x
  /-- **Masses determine the point up to `ℂ`** (Kikuta–Koseki–Ouchi, arXiv:2504.12253,
  Theorem 1.2): if the spherical objects have proportional masses at `σ` and `τ`, then `τ` is
  in the `ℂ`-orbit of `σ`. -/
  masses_determine : ∀ σ τ : Stab, (∃ c : ℝ, 0 < c ∧
      ∀ i, (cond τ).mass (marked i) = c * (cond σ).mass (marked i)) → ∃ t : ℂ, cAct t σ = τ

namespace ProjectiveK3Hypotheses

variable {q : LinearMap.BilinForm ℤ Λ} {v : K₀ C →+ Λ} {Stab : Type*} [PseudoMetricSpace Stab]
  {Γ : Type*} [Group Γ] [MulAction Γ Stab] {Mark : Type*}
  (K : ProjectiveK3Hypotheses C q v Stab Γ Mark)

/-- **Condition (T)**: the deck group is transitive on the fibres of the central charge map. -/
theorem conditionT : K.ConditionT K.deck := K.deck_transitive

/-- **Condition (F)** for the powers `L^j`, `0 ≤ j ≤ n`. -/
theorem conditionF : K.ConditionF K.deck (fun j : Fin (K.n + 1) => K.lineBundle j) :=
  K.deck_fixes_lineBundles

omit [HasZeroObject C] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]
  [Linear ℂ C] in
/-- A nonzero map gives a nonzero map to the shift by zero. -/
private theorem exists_ne_zero_shift_zero {A B : C} {f : A ⟶ B} (hf : f ≠ 0) :
    ∃ g : A ⟶ B⟦(0 : ℤ)⟧, g ≠ 0 := by
  refine ⟨f ≫ (shiftFunctorZero C ℤ).inv.app B, fun h => hf ?_⟩
  have := congrArg (· ≫ (shiftFunctorZero C ℤ).hom.app B) h
  simpa using this

/-- **Condition (R)** for the powers `L^j`, `0 ≤ j ≤ n`: they are indecomposable and rigid, and
consecutive powers are joined by a nonzero map. -/
theorem conditionR : ConditionR ℂ (fun j : Fin (K.n + 1) => K.lineBundle j) := by
  refine ⟨fun j => ⟨K.lineBundle_indecomposable j,
    selfExtDim_eq_zero_of_isSphericalObject (K.lineBundle_spherical j)⟩, ?_⟩
  set r : Fin (K.n + 1) → Fin (K.n + 1) → Prop := fun a b =>
    (∃ (m : ℤ) (f : K.lineBundle (a : ℕ) ⟶ (K.lineBundle (b : ℕ))⟦m⟧), f ≠ 0) ∨
      ∃ (m : ℤ) (f : K.lineBundle (b : ℕ) ⟶ (K.lineBundle (a : ℕ))⟦m⟧), f ≠ 0 with hr
  have hsw : Function.swap r = r := by
    funext a b; exact propext ⟨fun h => h.symm, fun h => h.symm⟩
  have hstep : ∀ (a : ℕ) (ha : a + 1 < K.n + 1), r ⟨a, by omega⟩ ⟨a + 1, ha⟩ := by
    intro a ha
    obtain ⟨f, hf⟩ := K.hom_lineBundle_ne_zero a
    obtain ⟨g, hg⟩ := exists_ne_zero_shift_zero hf
    refine Or.inl ⟨0, ?_⟩
    simp only [Fin.val_mk]
    push_cast
    exact ⟨g, hg⟩
  have hzero : ∀ (a : ℕ) (ha : a < K.n + 1), Relation.ReflTransGen r 0 ⟨a, ha⟩ := by
    intro a
    induction a with
    | zero => intro _; exact Relation.ReflTransGen.refl
    | succ a ih =>
      intro ha
      exact (ih (by omega)).tail (hstep a ha)
  intro i j
  have hi := (hzero i i.2).swap
  rw [hsw] at hi
  exact hi.trans (hzero j j.2)

/-- A spherical object has a class of square `-2`. -/
theorem sq_classOf_marked (i : Mark) :
    q (classOf C v (K.marked i)) (classOf C v (K.marked i)) = -2 := by
  obtain ⟨D, ⟨e⟩⟩ := K.twoCY.serre
  have hS := K.marked_spherical i
  have hS' : IsSphericalObject D 2 (K.marked i) :=
    { vanishing := hS.vanishing
      end_one := hS.end_one
      top_one := hS.top_one
      serre_shift := ⟨e.app _⟩ }
  exact K.twoCY.sq_classOf_eq_neg_two hS'

/-- Two phases with the same ray of charges differ by an even integer. -/
private theorem exists_int_of_exp_eq {φ ψ m r : ℝ} (hm : 0 < m) (hr : 0 < r)
    (h : (m : ℂ) * Complex.exp ((Real.pi * φ : ℝ) * Complex.I) =
      (r : ℂ) * Complex.exp ((Real.pi * ψ : ℝ) * Complex.I)) :
    ∃ k : ℤ, ψ = φ + 2 * k := by
  have hn := congrArg norm h
  simp only [norm_mul, Complex.norm_real, Complex.norm_exp_ofReal_mul_I, mul_one,
    Real.norm_eq_abs, abs_of_pos hm, abs_of_pos hr] at hn
  subst hn
  have hm' : (m : ℂ) ≠ 0 := by exact_mod_cast hm.ne'
  have he := mul_left_cancel₀ hm' h
  rw [Complex.exp_eq_exp_iff_exists_int] at he
  obtain ⟨k, hk⟩ := he
  refine ⟨-k, ?_⟩
  have hk' := congrArg Complex.im hk
  simp only [Complex.ofReal_mul, Complex.add_im, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.intCast_re, Complex.intCast_im,
    Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat] at hk'
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  push_cast
  field_simp at hk'
  have : Real.pi * (φ - ψ - 2 * k) = 0 := by linarith
  rcases mul_eq_zero.mp this with h | h
  · exact absurd h hpi
  · linarith

/-- **Non-empty moduli at every stability condition.** For `σ ∈ Stab†(X)`, a class `w = m v₀`
with `m > 0`, `v₀` primitive and `v₀² ≥ -2`, and a phase `φ` with `Z_σ(w) ∈ ℝ_{>0} e^{iπφ}`, there
is a nonzero `σ`-semistable object of class `w` and phase `φ`. The generic statement is a field;
the passage to every `σ` is the closedness of semistable classes. -/
theorem exists_semistable (hcl : K.SemistableClassClosed) (σ : Stab) {m : ℕ} {w₀ : Λ}
    (hm : 0 < m) (hw₀ : IsPrimitiveClass w₀) (hsq : -2 ≤ q w₀ w₀) (φ : ℝ)
    (hφ : ∃ r : ℝ, 0 < r ∧
      (K.cond σ).Z (m • w₀) = (r : ℂ) * Complex.exp ((Real.pi * φ : ℝ) * Complex.I)) :
    ∃ E : C, (K.cond σ).slicing.P φ E ∧ ¬IsZero E ∧ classOf C v E = m • w₀ := by
  have hdense : Dense {σ | K.IsSemistableClass σ (m • w₀)} :=
    (K.dense_isGeneric (m • w₀)).mono fun τ hτ =>
      K.exists_semistable_of_generic τ m w₀ hm hw₀ hsq hτ
  obtain ⟨ψ, E, hE, hE0, hcl'⟩ := hcl (m • w₀) hdense σ
  obtain ⟨m', hm', hZ⟩ := (K.cond σ).compatible ψ E hE hE0
  obtain ⟨r, hr, hZφ⟩ := hφ
  have hZ' : (K.cond σ).Z (classOf C v E) =
      (m' : ℂ) * Complex.exp ((Real.pi * ψ : ℝ) * Complex.I) := hZ
  rw [hcl', hZφ] at hZ'
  obtain ⟨k, hk⟩ := exists_int_of_exp_eq hm' hr hZ'.symm
  refine ⟨E⟦2 * k⟧, ?_, ?_, ?_⟩
  · have := ((K.cond σ).slicing.shift_int C ψ E (2 * k)).mp hE
    have hφ' : φ = ψ + ((2 * k : ℤ) : ℝ) := by push_cast; linarith
    rw [hφ']; exact this
  · intro h
    exact hE0 (IsZero.of_iso ((shiftFunctor C (-(2 * k))).map_isZero h)
      ((shiftFunctorCompIsoId C (2 * k) (-(2 * k)) (by omega)).app E).symm)
  · rw [← hcl']
    simp only [classOf, K₀.of_shift_int]
    rw [show Int.natAbs (2 * k) = 2 * Int.natAbs k by omega, pow_mul]
    simp

end ProjectiveK3Hypotheses

end AlgebraicGeometry.K3
