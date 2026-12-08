/-
Copyright (c) 2026 Chris Dare. All rights reserved.
Released under the MIT license.
-/
import K3Twists.AlgebraicGeometry.Moduli.Semistable.Interface

/-!
# The two valuative conditions: Θ-reductive and S-complete stacks

Let `R` be a discrete valuation ring containing `ℂ`, with uniformizer `ϖ`. The test stacks of
Alper–Halpern-Leistner–Heinloth are the quotient stacks `Θ_R = [Spec R[x] / 𝔾_m]` and
`ST̄_R = [Spec R[s, t]/(st - ϖ) / 𝔾_m]`, each with a closed point `0` over the closed point of
`Spec R`. An algebraic stack `𝔜` is **Θ-reductive** if every morphism `Θ_R ∖ 0 → 𝔜` extends
uniquely to `Θ_R`, and **S-complete** if every morphism `ST̄_R ∖ 0 → 𝔜` extends uniquely to
`ST̄_R` (arXiv:1812.01128v5, Definitions 3.10 and 3.38).

Lean has neither quotient stacks nor these test stacks. This file adds to
`SemistableModuliInterface` a second interface, `SemistableModuliInterface.TestStacks`, whose
fields are:

* the discrete valuation rings containing `ℂ`, their extensions, the extensions in which a
  uniformizer remains a uniformizer, and the rings which are complete with algebraically closed
  residue field; every ring has an extension of the last kind in which a uniformizer remains a
  uniformizer (EGA 0_III, 10.3.1);
* for each ring `R` and stack `𝔜`, the isomorphism classes of morphisms from `Θ_R`, `Θ_R ∖ 0`,
  `ST̄_R` and `ST̄_R ∖ 0` to `𝔜`, with restriction to the complement of `0` and pull-back along
  extensions of the ring;
* the definitions of Θ-reductive and S-complete stacks, as the bijectivity of restriction;
* **the extension lemma** for a locally noetherian stack with affine diagonal: restriction to the
  complement of `0` is injective on isomorphism classes, and a morphism from the complement of
  `0` extends as soon as its pull-back to an extension of the ring extends (for `ST̄`, an
  extension in which a uniformizer remains a uniformizer) (arXiv:1812.01128v5,
  Propositions 3.17 (2) and 3.41 (2), and the first step of the proof of the former: the
  functions on a normal noetherian scheme of dimension two minus a closed point extend).

## Main results

* `SemistableModuliInterface.TestStacks.sCompleteStatement_of`: **S-completeness from the
  complete rings.** If the stacks `𝔐_σ(v, φ)` have affine diagonal under (O), and every morphism
  `ST̄_R ∖ 0 → 𝔐_σ(v, φ)` extends when `R` is complete with algebraically closed residue field,
  then the stacks are S-complete.
* `SemistableModuliInterface.TestStacks.thetaReductiveStatement_of`: **Θ-reductivity from the
  complete rings**, where the extension over a complete ring may be found after a further
  extension of the ring.
* `SemistableModuliInterface.TestStacks.existenceStatement_of`: the existence of a proper good
  moduli space from these two statements, affine diagonal and universal closedness.

What is left is the content of the two statements over complete rings: the chain of elementary
modifications joining two families with isomorphic generic fibres, which is a graded object over
`R[s, t]/(st - ϖ)`, and the saturation of a filtration of the generic fibre. Their homological
algebra over the abstract setting of families over a discrete valuation ring is in
`CategoryTheory.Triangulated.DVRFibreHypotheses`; the passage from graded objects to morphisms
from the test stacks waits for quotient stacks.

## Real objects

`SemistableModuliInterface.TestStacks.trivial` is a consistency model over the trivial interface.
An instance from real stacks waits for quotient stacks and the test stacks (milestone STK4 of
`derived-alg-geo-lean`).

## Tags

Θ-reductive, S-complete, test stack, good moduli space, valuative criterion
-/

noncomputable section

universe u v w w'

namespace SemistableModuliInterface

variable {Stab : Type u} {Λ : Type v} (I : SemistableModuliInterface.{u, v, w} Stab Λ)

/-- **The test stacks of Alper–Halpern-Leistner–Heinloth over an interface.** The types of
morphisms are isomorphism classes of morphisms of stacks. -/
structure TestStacks where
  /-- Discrete valuation rings containing `ℂ`. -/
  DVR : Type w'
  /-- `R'` is an extension of discrete valuation rings of `R`. -/
  IsExtension : DVR → DVR → Prop
  /-- `R'` is an extension of `R` in which a uniformizer of `R` remains a uniformizer. -/
  KeepsUniformizer : DVR → DVR → Prop
  /-- `R` is complete with algebraically closed residue field. -/
  IsCompleteAlgClosed : DVR → Prop
  /-- A locally noetherian stack (milestone STK3). -/
  IsLocallyNoetherian : I.Stack → Prop
  isExtension_of_keepsUniformizer : ∀ R R', KeepsUniformizer R R' → IsExtension R R'
  /-- Every discrete valuation ring containing `ℂ` has an extension which is complete with
  algebraically closed residue field and in which a uniformizer remains a uniformizer
  (Grothendieck, EGA 0_III, 10.3.1). -/
  exists_keepsUniformizer : ∀ R, ∃ R', KeepsUniformizer R R' ∧ IsCompleteAlgClosed R'
  /-- A stack of finite type over `ℂ` is locally noetherian. -/
  isLocallyNoetherian_of_isFiniteType : ∀ 𝔛, I.IsFiniteType 𝔛 → IsLocallyNoetherian 𝔛
  /-- Morphisms `Θ_R → 𝔛`, up to isomorphism. -/
  ThetaMor : DVR → I.Stack → Type w'
  /-- Morphisms `Θ_R ∖ 0 → 𝔛`, up to isomorphism. -/
  ThetaPuncMor : DVR → I.Stack → Type w'
  /-- Morphisms `ST̄_R → 𝔛`, up to isomorphism. -/
  STMor : DVR → I.Stack → Type w'
  /-- Morphisms `ST̄_R ∖ 0 → 𝔛`, up to isomorphism: pairs of families over `R` with an
  isomorphism of their generic fibres. -/
  STPuncMor : DVR → I.Stack → Type w'
  /-- Restriction to `Θ_R ∖ 0`. -/
  thetaRes : ∀ {R 𝔛}, ThetaMor R 𝔛 → ThetaPuncMor R 𝔛
  /-- Restriction to `ST̄_R ∖ 0`. -/
  stRes : ∀ {R 𝔛}, STMor R 𝔛 → STPuncMor R 𝔛
  /-- Pull-back of a morphism from `Θ_R ∖ 0` along an extension `R ⊆ R'`. -/
  thetaPull : ∀ {R R' 𝔛}, IsExtension R R' → ThetaPuncMor R 𝔛 → ThetaPuncMor R' 𝔛
  /-- Pull-back of a morphism from `ST̄_R ∖ 0` along an extension in which a uniformizer remains
  a uniformizer; then `ST̄_{R'}` is the base change of `ST̄_R`. -/
  stPull : ∀ {R R' 𝔛}, KeepsUniformizer R R' → STPuncMor R 𝔛 → STPuncMor R' 𝔛
  /-- **Θ-reductive stacks** (arXiv:1812.01128v5, Definition 3.10): every morphism from
  `Θ_R ∖ 0` extends uniquely to `Θ_R`. -/
  isThetaReductive_iff : ∀ 𝔛, I.IsThetaReductive 𝔛 ↔
    ∀ R, Function.Bijective (thetaRes : ThetaMor R 𝔛 → ThetaPuncMor R 𝔛)
  /-- **S-complete stacks** (arXiv:1812.01128v5, Definition 3.38): every morphism from
  `ST̄_R ∖ 0` extends uniquely to `ST̄_R`. -/
  isSComplete_iff : ∀ 𝔛, I.IsSComplete 𝔛 ↔
    ∀ R, Function.Bijective (stRes : STMor R 𝔛 → STPuncMor R 𝔛)
  /-- **Uniqueness of extensions from `Θ_R`** for a locally noetherian stack with affine
  diagonal: the isomorphisms between two morphisms are the sections of an affine morphism, and
  sections over the complement of `0` extend because `R[x]` is normal of dimension two
  (arXiv:1812.01128v5, the first step of the proof of Proposition 3.17). -/
  thetaRes_injective : ∀ 𝔛 R, IsLocallyNoetherian 𝔛 → I.HasAffineDiagonal 𝔛 →
    Function.Injective (thetaRes : ThetaMor R 𝔛 → ThetaPuncMor R 𝔛)
  /-- **Uniqueness of extensions from `ST̄_R`**, by the same argument for the normal ring
  `R[s, t]/(st - ϖ)` (arXiv:1812.01128v5, Proposition 3.41). -/
  stRes_injective : ∀ 𝔛 R, IsLocallyNoetherian 𝔛 → I.HasAffineDiagonal 𝔛 →
    Function.Injective (stRes : STMor R 𝔛 → STPuncMor R 𝔛)
  /-- **Descent of extensions from `Θ`** (arXiv:1812.01128v5, Proposition 3.17 (2)): a morphism
  `Θ_R ∖ 0 → 𝔛` extends if its pull-back to an extension of `R` does. -/
  exists_thetaRes_of_pull : ∀ 𝔛 R R' (h : IsExtension R R') (f : ThetaPuncMor R 𝔛),
    IsLocallyNoetherian 𝔛 → I.HasAffineDiagonal 𝔛 →
      (∃ g : ThetaMor R' 𝔛, thetaRes g = thetaPull h f) → ∃ g : ThetaMor R 𝔛, thetaRes g = f
  /-- **Descent of extensions from `ST̄`** (arXiv:1812.01128v5, Proposition 3.41 (2)), along an
  extension in which a uniformizer remains a uniformizer. -/
  exists_stRes_of_pull : ∀ 𝔛 R R' (h : KeepsUniformizer R R') (f : STPuncMor R 𝔛),
    IsLocallyNoetherian 𝔛 → I.HasAffineDiagonal 𝔛 →
      (∃ g : STMor R' 𝔛, stRes g = stPull h f) → ∃ g : STMor R 𝔛, stRes g = f

namespace TestStacks

variable {I} (T : TestStacks.{u, v, w, w'} I)

/-! ### The extension lemma -/

/-- **The extension lemma for `Θ`.** For a locally noetherian stack with affine diagonal,
restriction from `Θ_R` to `Θ_R ∖ 0` is injective on isomorphism classes, and a morphism from
`Θ_R ∖ 0` extends, uniquely, as soon as its pull-back to an extension of `R` extends. -/
theorem theta_extension {𝔛 : I.Stack} (hN : T.IsLocallyNoetherian 𝔛)
    (hD : I.HasAffineDiagonal 𝔛) {R R' : T.DVR} (h : T.IsExtension R R')
    (f : T.ThetaPuncMor R 𝔛) (hf : ∃ g : T.ThetaMor R' 𝔛, T.thetaRes g = T.thetaPull h f) :
    ∃! g : T.ThetaMor R 𝔛, T.thetaRes g = f := by
  obtain ⟨g, hg⟩ := T.exists_thetaRes_of_pull 𝔛 R R' h f hN hD hf
  exact ⟨g, hg, fun g' hg' => T.thetaRes_injective 𝔛 R hN hD (hg'.trans hg.symm)⟩

/-- **The extension lemma for `ST̄`.** For a locally noetherian stack with affine diagonal,
restriction from `ST̄_R` to `ST̄_R ∖ 0` is injective on isomorphism classes, and a morphism from
`ST̄_R ∖ 0` extends, uniquely, as soon as its pull-back to an extension of `R` in which a
uniformizer remains a uniformizer extends. -/
theorem st_extension {𝔛 : I.Stack} (hN : T.IsLocallyNoetherian 𝔛)
    (hD : I.HasAffineDiagonal 𝔛) {R R' : T.DVR} (h : T.KeepsUniformizer R R')
    (f : T.STPuncMor R 𝔛) (hf : ∃ g : T.STMor R' 𝔛, T.stRes g = T.stPull h f) :
    ∃! g : T.STMor R 𝔛, T.stRes g = f := by
  obtain ⟨g, hg⟩ := T.exists_stRes_of_pull 𝔛 R R' h f hN hD hf
  exact ⟨g, hg, fun g' hg' => T.stRes_injective 𝔛 R hN hD (hg'.trans hg.symm)⟩

/-! ### The statements over complete rings -/

/-- **Extension over a complete ring for `ST̄`.** Under (O) for the phase `φ`, every morphism
`ST̄_R ∖ 0 → 𝔐_σ(v, φ)`, that is, two families over `R` with an isomorphism of their generic
fibres, extends to `ST̄_R` when `R` is complete with algebraically closed residue field. This is
the chain of elementary modifications of the two families, as a graded object over
`R[s, t]/(st - ϖ)`. -/
def STCompleteStatement : Prop :=
  ∀ σ φ, (∀ u, I.ConditionO σ u φ) → ∀ v R, T.IsCompleteAlgClosed R →
    ∀ f : T.STPuncMor R (I.moduli σ v φ), ∃ g, T.stRes g = f

/-- **Extension over a complete ring for `Θ`.** Under (O) and (C) for the phase `φ`, every
morphism `Θ_R ∖ 0 → 𝔐_σ(v, φ)`, that is, a family over `R` with a filtration of its generic
fibre, extends to `Θ_{R'}` after an extension `R ⊆ R'`, when `R` is complete with algebraically
closed residue field. This is the saturation of the filtration. -/
def ThetaCompleteStatement : Prop :=
  ∀ σ φ, (∀ u, I.ConditionO σ u φ) → (∀ u, I.ConditionC σ u φ) → ∀ v R,
    T.IsCompleteAlgClosed R → ∀ f : T.ThetaPuncMor R (I.moduli σ v φ),
      ∃ R', ∃ h : T.IsExtension R R', ∃ g, T.thetaRes g = T.thetaPull h f

/-! ### S-completeness and Θ-reductivity -/

/-- **S-completeness from the complete rings.** If under (O) the stacks `𝔐_σ(v, φ)` have affine
diagonal, and morphisms from `ST̄_R ∖ 0` extend over complete rings with algebraically closed
residue field, then the stacks `𝔐_σ(v, φ)` are S-complete. -/
theorem sCompleteStatement_of (hD : I.DiagonalStatement) (hS : T.STCompleteStatement) :
    I.SCompleteStatement := by
  intro σ φ hO v
  have hN := T.isLocallyNoetherian_of_isFiniteType _ (I.isFiniteType_of_conditionO σ v φ (hO v))
  have hd := hD σ φ hO v
  refine (T.isSComplete_iff _).mpr fun R => ⟨T.stRes_injective _ R hN hd, fun f => ?_⟩
  obtain ⟨R', hR', hc⟩ := T.exists_keepsUniformizer R
  exact T.exists_stRes_of_pull _ R R' hR' f hN hd (hS σ φ hO v R' hc (T.stPull hR' f))

/-- **Θ-reductivity from the complete rings.** If under (O) the stacks `𝔐_σ(v, φ)` have affine
diagonal, and under (O) and (C) morphisms from `Θ_R ∖ 0` extend over complete rings with
algebraically closed residue field after a further extension, then the stacks `𝔐_σ(v, φ)` are
Θ-reductive. -/
theorem thetaReductiveStatement_of (hD : I.DiagonalStatement) (hΘ : T.ThetaCompleteStatement) :
    I.ThetaReductiveStatement := by
  intro σ φ hO hC v
  have hN := T.isLocallyNoetherian_of_isFiniteType _ (I.isFiniteType_of_conditionO σ v φ (hO v))
  have hd := hD σ φ hO v
  refine (T.isThetaReductive_iff _).mpr fun R => ⟨T.thetaRes_injective _ R hN hd, fun f => ?_⟩
  obtain ⟨R₁, hR₁, hc⟩ := T.exists_keepsUniformizer R
  have h₁ := T.isExtension_of_keepsUniformizer R R₁ hR₁
  obtain ⟨R₂, h₂, hg⟩ := hΘ σ φ hO hC v R₁ hc (T.thetaPull h₁ f)
  exact T.exists_thetaRes_of_pull _ R R₁ h₁ f hN hd
    (T.exists_thetaRes_of_pull _ R₁ R₂ h₂ _ hN hd hg)

/-- **The existence theorem from the valuative statements.** Under (O) and (C) for the phase
`φ`, the stack `𝔐_σ(v, φ)` has affine diagonal, is Θ-reductive and S-complete, and has a proper
good moduli space, given affine diagonal, the two statements over complete rings, and universal
closedness. -/
theorem existenceStatement_of (hD : I.DiagonalStatement) (hS : T.STCompleteStatement)
    (hΘ : T.ThetaCompleteStatement) (hU : I.UniversallyClosedStatement) :
    I.ExistenceStatement :=
  I.existenceStatement_of hD (T.sCompleteStatement_of hD hS) (T.thetaReductiveStatement_of hD hΘ)
    hU

/-! ### A consistency model -/

/-- The **trivial test stacks** over the trivial interface: one ring, one morphism of each kind,
and every predicate true. -/
def trivial (Stab : Type u) (Λ : Type v) : TestStacks.{u, v, 0, 0} (.trivial Stab Λ) where
  DVR := Unit
  IsExtension _ _ := True
  KeepsUniformizer _ _ := True
  IsCompleteAlgClosed _ := True
  IsLocallyNoetherian _ := True
  isExtension_of_keepsUniformizer _ _ _ := True.intro
  exists_keepsUniformizer _ := ⟨(), True.intro, True.intro⟩
  isLocallyNoetherian_of_isFiniteType _ _ := True.intro
  ThetaMor _ _ := Unit
  ThetaPuncMor _ _ := Unit
  STMor _ _ := Unit
  STPuncMor _ _ := Unit
  thetaRes _ := ()
  stRes _ := ()
  thetaPull _ _ := ()
  stPull _ _ := ()
  isThetaReductive_iff _ := iff_of_true True.intro fun _ =>
    ⟨fun _ _ _ => rfl, fun _ => ⟨(), rfl⟩⟩
  isSComplete_iff _ := iff_of_true True.intro fun _ => ⟨fun _ _ _ => rfl, fun _ => ⟨(), rfl⟩⟩
  thetaRes_injective _ _ _ _ _ _ _ := rfl
  stRes_injective _ _ _ _ _ _ _ := rfl
  exists_thetaRes_of_pull _ _ _ _ _ _ _ _ := ⟨(), rfl⟩
  exists_stRes_of_pull _ _ _ _ _ _ _ _ := ⟨(), rfl⟩

theorem existenceStatement_trivial (Stab : Type u) (Λ : Type v) :
    (SemistableModuliInterface.trivial Stab Λ).ExistenceStatement :=
  (trivial Stab Λ).existenceStatement_of (fun _ _ _ _ => True.intro)
    (fun _ _ _ _ _ _ _ => ⟨(), rfl⟩) (fun _ _ _ _ _ _ _ _ => ⟨(), True.intro, (), rfl⟩)
    (fun _ _ _ _ => True.intro)

end TestStacks

end SemistableModuliInterface
