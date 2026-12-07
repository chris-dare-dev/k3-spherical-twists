/-
Copyright (c) 2026 Chris Dare. All rights reserved.
Released under the MIT license.
-/
import Mathlib.Topology.MetricSpace.Pseudo.Defs

/-!
# Stacks of semistable objects: an interface which names what Lean lacks

Let `σ` be a stability condition on the derived category of a smooth projective variety, `v` a
class and `φ` a phase. The semistable objects of class `v` and phase `φ` are the complex points of
a substack `𝔐_σ(v, φ)` of Lieblich's stack of universally gluable perfect complexes. Two
conditions on families of objects of phase `φ` give it a proper good moduli space:

* **(O)** semistability is open in families: `𝔐_σ(v, φ)` is an open substack of finite type;
* **(C)** a family of semistable objects over a punctured smooth curve acquires a semistable limit
  after a finite base change.

Lean does not have algebraic stacks, Lieblich's stack, good moduli spaces or the test stacks
`Θ_R` and `ST̄_R`. This file states the theorems about them over an interface,
`SemistableModuliInterface`, whose fields are:

* the types of algebraic stacks and algebraic spaces over `ℂ`, the stacks `𝔐_σ(v, φ)`, and the
  properties of a stack and a space which the theorems use; each field is named as the planned
  definition of `derived-alg-geo-lean` (milestones STK3, algebraic stacks; STK4, properness and
  the test stacks, `IsThetaReductive`, `IsSComplete`; GM1, `IsGoodModuliSpace`; GM2, the existence
  theorem; MOD2, Lieblich's stack);
* conditions (O) and (C), as predicates;
* two theorems of the literature, as fields with their sources: the existence theorem of
  Alper–Halpern-Leistner–Heinloth and its properness criterion.

The theorems of the paper about these stacks are stated as propositions about an interface
(`SemistableModuliInterface.DiagonalStatement` and the others below), not as fields, so that
nothing unproved is assumed. Where one of them follows formally from others and the quoted
theorems, the reduction is proved here.

## Main results

* `SemistableModuliInterface.existenceStatement_of`: **the existence theorem from its four
  inputs.** If, under (O) and (C) for the phase `φ`, the stacks `𝔐_σ(v, φ)` have affine diagonal,
  are S-complete and Θ-reductive, and are universally closed, then each has a proper good moduli
  space, by the existence theorem and the properness criterion of
  Alper–Halpern-Leistner–Heinloth.
* `SemistableModuliInterface.isClosed_setOf_conditionC_of`: **limits exist on a closed set.** If
  the existence of limits at a stability condition follows from their existence at nearby ones
  (`LimitsNearbyStatement`), then on a set `S` of stability conditions at which (O) holds, the
  points at which (C) holds form a closed subset of `S`.

## Real objects

`SemistableModuliInterface.trivial` is a consistency model: every predicate is true and every
space is proper. An instance from real stacks waits for the milestones named above.

## Tags

moduli stack, good moduli space, Θ-reductive, S-complete, semistable object
-/

noncomputable section

open Topology

universe u v w

/-- **An interface for the stacks of semistable objects.** `Stab` is the space of stability
conditions, `Λ` the lattice of classes. -/
structure SemistableModuliInterface (Stab : Type u) (Λ : Type v) where
  /-- Algebraic stacks over `ℂ` (`derived-alg-geo-lean`, milestone STK3). -/
  Stack : Type w
  /-- Algebraic spaces over `ℂ`. -/
  Space : Type w
  /-- The stack `𝔐_σ(v, φ)` of semistable objects of class `v` and phase `φ`, a substack of
  Lieblich's stack of universally gluable perfect complexes (milestone MOD2). -/
  moduli : Stab → Λ → ℝ → Stack
  /-- Condition (O) at `(σ, v, φ)`: `𝔐_σ(v, φ)` is an open substack of finite type. -/
  ConditionO : Stab → Λ → ℝ → Prop
  /-- Condition (C) at `(σ, v, φ)`: families of semistable objects of class `v` and phase `φ`
  over a punctured smooth curve have semistable limits after a finite base change. -/
  ConditionC : Stab → Λ → ℝ → Prop
  /-- A stack of finite type over `ℂ` (STK3). -/
  IsFiniteType : Stack → Prop
  /-- A stack with affine diagonal (STK3). -/
  HasAffineDiagonal : Stack → Prop
  /-- A Θ-reductive stack (Alper–Halpern-Leistner–Heinloth, arXiv:1812.01128v5,
  Definition 3.10; milestone STK4). -/
  IsThetaReductive : Stack → Prop
  /-- An S-complete stack (arXiv:1812.01128v5, Definition 3.38; milestone STK4). -/
  IsSComplete : Stack → Prop
  /-- A universally closed stack over `ℂ` (milestone STK4). -/
  UniversallyClosed : Stack → Prop
  /-- `M` is a good moduli space of `𝔛` (Alper, arXiv:0804.2242, Definition 4.1; milestone GM1). -/
  IsGoodModuliSpace : Stack → Space → Prop
  /-- A separated algebraic space. -/
  IsSeparated : Space → Prop
  /-- A proper algebraic space over `ℂ`. -/
  IsProper : Space → Prop
  /-- Condition (O) makes `𝔐_σ(v, φ)` of finite type; this is part of the condition. -/
  isFiniteType_of_conditionO : ∀ σ v φ, ConditionO σ v φ → IsFiniteType (moduli σ v φ)
  /-- **The existence theorem** (Alper–Halpern-Leistner–Heinloth, arXiv:1812.01128v5,
  Theorem A): a stack of finite type over `ℂ` with affine diagonal which is Θ-reductive and
  S-complete has a separated good moduli space (milestone GM2). -/
  exists_goodModuliSpace : ∀ 𝔛, IsFiniteType 𝔛 → HasAffineDiagonal 𝔛 → IsThetaReductive 𝔛 →
    IsSComplete 𝔛 → ∃ M, IsGoodModuliSpace 𝔛 M ∧ IsSeparated M
  /-- **The properness criterion** (arXiv:1812.01128v5, Theorem A and Proposition 3.48 (3)):
  a separated good moduli space of a stack of finite type is proper if the stack is universally
  closed (milestone GM2). -/
  isProper_of_universallyClosed : ∀ 𝔛 M, IsFiniteType 𝔛 → IsGoodModuliSpace 𝔛 M →
    IsSeparated M → UniversallyClosed 𝔛 → IsProper M

namespace SemistableModuliInterface

variable {Stab : Type u} {Λ : Type v} (I : SemistableModuliInterface.{u, v, w} Stab Λ)

/-! ### The statements of the theorems about the stacks -/

/-- Under (O) for the phase `φ`, the stacks `𝔐_σ(u, φ)` have affine diagonal. -/
def DiagonalStatement : Prop :=
  ∀ σ φ, (∀ u, I.ConditionO σ u φ) → ∀ u, I.HasAffineDiagonal (I.moduli σ u φ)

/-- Under (O) for the phase `φ`, the stacks `𝔐_σ(v, φ)` are S-complete: two families over a
discrete valuation ring with isomorphic generic fibres extend uniquely to `ST̄_R`. -/
def SCompleteStatement : Prop :=
  ∀ σ φ, (∀ u, I.ConditionO σ u φ) → ∀ v, I.IsSComplete (I.moduli σ v φ)

/-- Under (O) and (C) for the phase `φ`, the stacks `𝔐_σ(v, φ)` are Θ-reductive: a family over a
discrete valuation ring with a filtration of its generic fibre extends to `Θ_R`. -/
def ThetaReductiveStatement : Prop :=
  ∀ σ φ, (∀ u, I.ConditionO σ u φ) → (∀ u, I.ConditionC σ u φ) → ∀ v,
    I.IsThetaReductive (I.moduli σ v φ)

/-- Condition (C) at `(σ, u, φ)` makes `𝔐_σ(u, φ)` universally closed over `ℂ`. -/
def UniversallyClosedStatement : Prop :=
  ∀ σ u φ, I.ConditionC σ u φ → I.UniversallyClosed (I.moduli σ u φ)

/-- **The existence theorem.** Under (O) and (C) for the phase `φ` and every class, the stack
`𝔐_σ(v, φ)` has affine diagonal, is Θ-reductive and S-complete, and has a proper good moduli
space. -/
def ExistenceStatement : Prop :=
  ∀ σ φ, (∀ u, I.ConditionO σ u φ) → (∀ u, I.ConditionC σ u φ) → ∀ v,
    I.HasAffineDiagonal (I.moduli σ v φ) ∧ I.IsThetaReductive (I.moduli σ v φ) ∧
      I.IsSComplete (I.moduli σ v φ) ∧
        ∃ M, I.IsGoodModuliSpace (I.moduli σ v φ) M ∧ I.IsProper M

/-- **The existence theorem from its four inputs**, through the existence theorem and the
properness criterion of Alper–Halpern-Leistner–Heinloth. -/
theorem existenceStatement_of (hD : I.DiagonalStatement) (hS : I.SCompleteStatement)
    (hΘ : I.ThetaReductiveStatement) (hU : I.UniversallyClosedStatement) :
    I.ExistenceStatement := by
  intro σ φ hO hC v
  have hft := I.isFiniteType_of_conditionO σ v φ (hO v)
  have hd := hD σ φ hO v
  have hθ := hΘ σ φ hO hC v
  have hs := hS σ φ hO v
  obtain ⟨M, hM, hsep⟩ := I.exists_goodModuliSpace _ hft hd hθ hs
  exact ⟨hd, hθ, hs, M, hM,
    I.isProper_of_universallyClosed _ M hft hM hsep (hU σ v φ (hC v))⟩

section Limits

variable [PseudoMetricSpace Stab]

/-- **Limits from a nearby stability condition**, in the form used for closedness: every point `σ`
and phase `φ` have a radius `η > 0` such that, if (O) holds at `σ` for the phase `φ` and (C) holds
at some `τ` with `d(σ, τ) < η` for every class and phase, then (C) holds at `(σ, v, φ)`. The
theorem of the paper asks for (C) at `τ` only for finitely many classes and the phases near `φ`;
this is the case of it which closedness uses. -/
def LimitsNearbyStatement : Prop :=
  ∀ σ (v : Λ) φ, ∃ η > 0, ∀ τ, dist σ τ < η → (∀ u, I.ConditionO σ u φ) →
    (∀ u ψ, I.ConditionC τ u ψ) → I.ConditionC σ v φ

/-- **The points at which limits exist form a closed set**, on a set `S` of stability conditions
at every point of which (O) holds for every class and phase. -/
theorem isClosed_setOf_conditionC_of (hL : I.LimitsNearbyStatement) {S : Set Stab}
    (hO : ∀ σ ∈ S, ∀ u φ, I.ConditionO σ u φ) :
    IsClosed {σ : S | ∀ u ψ, I.ConditionC σ.1 u ψ} := by
  refine isClosed_iff_clusterPt.mpr fun σ hσ v φ => ?_
  obtain ⟨η, hη, hnear⟩ := hL σ.1 v φ
  have hmem : σ.1 ∈ closure (Subtype.val '' {σ : S | ∀ u ψ, I.ConditionC σ.1 u ψ}) :=
    image_closure_subset_closure_image continuous_subtype_val
      ⟨σ, mem_closure_iff_clusterPt.mpr hσ, rfl⟩
  obtain ⟨_, ⟨τ, hτ, rfl⟩, hd⟩ := Metric.mem_closure_iff.mp hmem η hη
  exact hnear τ.1 hd (fun u => hO σ.1 σ.2 u φ) hτ

end Limits

/-! ### A consistency model -/

/-- The **trivial interface**: one stack and one space, and every predicate true. -/
def trivial (Stab : Type u) (Λ : Type v) : SemistableModuliInterface.{u, v, 0} Stab Λ where
  Stack := Unit
  Space := Unit
  moduli _ _ _ := ()
  ConditionO _ _ _ := True
  ConditionC _ _ _ := True
  IsFiniteType _ := True
  HasAffineDiagonal _ := True
  IsThetaReductive _ := True
  IsSComplete _ := True
  UniversallyClosed _ := True
  IsGoodModuliSpace _ _ := True
  IsSeparated _ := True
  IsProper _ := True
  isFiniteType_of_conditionO _ _ _ _ := True.intro
  exists_goodModuliSpace _ _ _ _ _ := ⟨(), True.intro, True.intro⟩
  isProper_of_universallyClosed _ _ _ _ _ _ := True.intro

theorem existenceStatement_trivial (Stab : Type u) (Λ : Type v) :
    (trivial Stab Λ).ExistenceStatement :=
  (trivial Stab Λ).existenceStatement_of (fun _ _ _ _ => True.intro)
    (fun _ _ _ _ => True.intro) (fun _ _ _ _ _ => True.intro) (fun _ _ _ _ => True.intro)

end SemistableModuliInterface
