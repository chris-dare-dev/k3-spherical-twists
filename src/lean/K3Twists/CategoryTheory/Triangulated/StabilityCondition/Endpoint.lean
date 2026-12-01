/-
Copyright (c) 2026 Chris Dare. All rights reserved.
Released under the MIT license.
-/
import K3Twists.CategoryTheory.Triangulated.ExtComparison
import K3Twists.CategoryTheory.Triangulated.StabilityCondition.Weak.Foundation.Slicing.ExtensionClosure
import K3Twists.CategoryTheory.Triangulated.StabilityCondition.Weak.Foundation.Slicing.Schur

/-!
# The endpoint lemma: a whole HN block at the top phase of a wall

Let `𝒞 = Filt(S_i, P_λ)` be a category of objects filtered by objects `S_i` and `P_λ` that are
stable for a stability condition `τ`, the `S_i` of phase `h` and the `P_λ` of phases below `h`.
For `E ∈ 𝒞` let `tE ⊆ E` be a subobject filtered by the `S_i` with quotient `R = E / tE` that
receives no nonzero map from any `S_i` (in the abelian category where `𝒞` lives, `tE` is the
largest subobject filtered by the `S_i`). The **endpoint lemma** says that `tE → E` is the whole
HN block of `E` of phase `h` at `τ`: `tE` is semistable of phase `h`, and `R` has all its phases
below `h`. So the largest subobject filtered by the high generators computes the top arrow of
the HN filtration at every length, with no bound on the length of `E`.

## Main results

* `ObjectProperty.hom_eq_zero_of_extensionClosure_right`,
  `ObjectProperty.hom_eq_zero_of_extensionClosure_left`: a morphism into (out of) an object
  filtered by objects of `P` vanishes when every morphism into (out of) the objects of `P` does;
  the dévissage along a filtration that the endpoint lemma uses.
* `Slicing.gtProp_of_geProp_of_hom_eq_zero`: an object of phases at least `h` with no nonzero
  map to a semistable object of phase `h` has phases above `h`, the dual of
  `Slicing.ltProp_of_leProp_of_hom_eq_zero`.
* `Slicing.isCoreflection_endpoint`: **the endpoint lemma for a slicing.** In a distinguished
  triangle `T → E → R → T⟦1⟧` with `T` semistable of phase `h`, `R` of phases at most `h`, and no
  nonzero map from a semistable object of phase `h` to `R`, the map `T → E` is the coreflection
  of `E` into the objects of phases at least `h`, and `R` has phases below `h`;
  `Slicing.isCoreflection_endpoint_dual` is the dual statement for the lowest phase.
* `PreStabilityCondition.WithClassMap.isCoreflection_endpoint`: **the endpoint lemma with
  generators.** For a prestability condition, high generators stable of phase `h`, low
  generators of phases below `h`, `T` filtered by the high generators, `R` filtered by all
  generators and receiving no nonzero map from a high generator: `T → E` is the phase-`h` block
  of `E` and `R` has phases below `h`. Schur's lemma
  (`PreStabilityCondition.WithClassMap.hom_eq_zero_of_isStable`) does the work that the
  comparison of a stable object of phase `h` with the generators does in the source.

## Hypotheses

The proof in the source takes a stable object `D` of phase `h` inside the top HN factor of `R`.
That a nonzero semistable object of phase `h` is filtered by stable objects of phase `h` (a
Jordan–Hölder filtration in the slice `P(h)`, which is of finite length for a locally finite
stability condition by Bridgeland, arXiv:math/0212237, Lemma 5.2) is not in the library, so the
generator form takes it as the hypothesis `hJH`. Everything else is proved.

## Not formalized here

The corollary through a projective generator `G` of the high class (the block is the image of
`G ⊗ Hom(G, E) → E` in the old heart) needs the old heart as an abelian category with the
generators as its simple objects; it is not stated.

## Tags

slicing, Harder–Narasimhan filtration, endpoint lemma, stable object, wall
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated

universe u v u'

namespace CategoryTheory

variable {C : Type u} [Category.{v} C] [HasZeroObject C] [HasShift C ℤ]
  [Preadditive C] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]

namespace ObjectProperty

/-- **Dévissage into a filtered object.** If every morphism from `X` to an object of `P`
vanishes, so does every morphism from `X` to an object filtered by objects of `P`. -/
theorem hom_eq_zero_of_extensionClosure_right {P : ObjectProperty C} {X : C}
    (h : ∀ ⦃G : C⦄, P G → ∀ f : X ⟶ G, f = 0) {Y : C} (hY : P.extensionClosure Y)
    (f : X ⟶ Y) : f = 0 := by
  induction hY with
  | of_prop hG => exact h hG f
  | of_isZero hZ => exact hZ.eq_of_tgt _ _
  | ext T hT _ _ ih₁ ih₃ =>
    obtain ⟨g, hg⟩ := Triangle.coyoneda_exact₂ T hT f (ih₃ _)
    rw [hg, ih₁ g, zero_comp]

/-- **Dévissage out of a filtered object.** If every morphism from an object of `P` to `Y`
vanishes, so does every morphism from an object filtered by objects of `P` to `Y`. -/
theorem hom_eq_zero_of_extensionClosure_left {P : ObjectProperty C} {Y : C}
    (h : ∀ ⦃G : C⦄, P G → ∀ f : G ⟶ Y, f = 0) {X : C} (hX : P.extensionClosure X)
    (f : X ⟶ Y) : f = 0 := by
  induction hX with
  | of_prop hG => exact h hG f
  | of_isZero hZ => exact hZ.eq_of_src _ _
  | ext T hT _ _ ih₁ ih₃ =>
    obtain ⟨g, hg⟩ := Triangle.yoneda_exact₂ T hT f (ih₁ _)
    rw [hg, ih₃ g, comp_zero]

end ObjectProperty

namespace Triangulated

namespace Slicing

variable [IsTriangulated C] (s : Slicing C)

/-- The objects filtered by objects of `P` have phases at most `t` when the objects of `P` do. -/
theorem leProp_of_extensionClosure {P : ObjectProperty C} {t : ℝ} (hP : P ≤ s.leProp C t)
    {X : C} (hX : P.extensionClosure X) : s.leProp C t X := by
  induction hX with
  | of_prop hG => exact hP _ hG
  | of_isZero hZ => exact s.leProp_of_isZero C hZ t
  | ext T hT _ _ ih₁ ih₃ => exact s.leProp_ext₂ (t := t) hT ih₁ ih₃

/-- The objects filtered by objects of `P` have phases at least `t` when the objects of `P` do. -/
theorem geProp_of_extensionClosure {P : ObjectProperty C} {t : ℝ} (hP : P ≤ s.geProp C t)
    {X : C} (hX : P.extensionClosure X) : s.geProp C t X := by
  induction hX with
  | of_prop hG => exact hP _ hG
  | of_isZero hZ => exact s.geProp_of_isZero C hZ t
  | ext T hT _ _ ih₁ ih₃ => exact s.geProp_ext₂ (t := t) hT ih₁ ih₃

/-- Objects filtered by semistable objects of phase `t` are semistable of phase `t`. -/
theorem semistable_of_extensionClosure {P : ObjectProperty C} {t : ℝ} (hP : P ≤ s.P t)
    {X : C} (hX : P.extensionClosure X) : s.P t X :=
  s.semistable_of_geProp_of_leProp
    (s.geProp_of_extensionClosure (fun _ hG ↦ s.geProp_of_semistable C (hP _ hG)) hX)
    (s.leProp_of_extensionClosure (fun _ hG ↦ s.leProp_of_semistable C (hP _ hG) le_rfl) hX)

/-- **No bottom factor.** An object `R` of phases at least `h` that has no nonzero morphism to a
semistable object of phase `h` has phases above `h`. -/
theorem gtProp_of_geProp_of_hom_eq_zero {h : ℝ} {R : C} (hR : s.geProp C h R)
    (hHom : ∀ ⦃D : C⦄, s.P h D → ∀ f : R ⟶ D, f = 0) : s.gtProp C h R := by
  refine (s.gtProp_iff_hom_eq_zero (t := h)).2 fun Y hY f ↦ ?_
  obtain ⟨Y₁, Y₂, a, b, c, hT, h₁, h₂⟩ := s.exists_split_geProp_ltProp h Y
  obtain ⟨g, hg⟩ := Triangle.coyoneda_exact₂ _ hT f (s.hom_eq_zero_of_geProp_ltProp hR h₂ _)
  have hY₁ : s.leProp C h Y₁ :=
    s.leProp_ext₂ (inv_rot_of_distTriang _ hT)
      (s.leProp_shift_neg_one (s.leProp_of_ltProp C _ h₂)) hY
  rw [hg, hHom (s.semistable_of_geProp_of_leProp h₁ hY₁) g, zero_comp]

/-- **The endpoint lemma for a slicing.** Let `T → E → R → T⟦1⟧` be distinguished, with `T`
semistable of phase `h`, `R` of phases at most `h`, and no nonzero morphism from a semistable
object of phase `h` to `R`. Then `T → E` is the coreflection of `E` into the objects of phases at
least `h` (the whole HN block of `E` of phase `h`, with `E` of phases at most `h`), and `R` has
phases below `h`. -/
theorem isCoreflection_endpoint {h : ℝ} {T E R : C} {u : T ⟶ E} {p : E ⟶ R}
    {δ : R ⟶ T⟦(1 : ℤ)⟧} (hT : Triangle.mk u p δ ∈ distTriang C) (hTh : s.P h T)
    (hR : s.leProp C h R) (hHom : ∀ ⦃D : C⦄, s.P h D → ∀ f : D ⟶ R, f = 0) :
    (s.geProp C h).IsCoreflection u ∧ s.ltProp C h R ∧ s.leProp C h E := by
  have hR' := s.ltProp_of_leProp_of_hom_eq_zero hR fun _ hD f ↦ hHom hD f
  exact ⟨s.isCoreflection_geProp_of_top hT (s.geProp_of_semistable C hTh) hR', hR',
    s.leProp_ext₂ hT (s.leProp_of_semistable C hTh le_rfl) hR⟩

/-- **The endpoint lemma for the lowest phase.** Let `R → E → Q → R⟦1⟧` be distinguished, with
`Q` semistable of phase `h`, `R` of phases at least `h`, and no nonzero morphism from `R` to a
semistable object of phase `h`. Then `R → E` is the coreflection of `E` into the objects of
phases above `h`, so `E → Q` is the whole HN block of `E` of phase `h`, and `E` has phases at
least `h`. -/
theorem isCoreflection_endpoint_dual {h : ℝ} {R E Q : C} {u : R ⟶ E} {p : E ⟶ Q}
    {δ : Q ⟶ R⟦(1 : ℤ)⟧} (hT : Triangle.mk u p δ ∈ distTriang C) (hQ : s.P h Q)
    (hR : s.geProp C h R) (hHom : ∀ ⦃D : C⦄, s.P h D → ∀ f : R ⟶ D, f = 0) :
    (s.gtProp C h).IsCoreflection u ∧ s.gtProp C h R ∧ s.geProp C h E := by
  have hR' := s.gtProp_of_geProp_of_hom_eq_zero hR hHom
  exact ⟨s.isCoreflection_gtProp_of_triangle hT hR' (s.leProp_of_semistable C hQ le_rfl), hR',
    s.geProp_ext₂ hT hR (s.geProp_of_semistable C hQ)⟩

end Slicing

namespace PreStabilityCondition.WithClassMap

variable [IsTriangulated C] {Λ : Type u'} [AddCommGroup Λ] {v : K₀ C →+ Λ}

/-- A stable object `D` of phase `h` has only zero morphisms to an object `R` filtered by high
generators (stable of phase `h`) and low generators (of phases below `h`) when `R` receives no
nonzero morphism from a high generator. By Schur's lemma `D` is isomorphic to a high generator
or has no nonzero morphism to any generator. -/
theorem hom_eq_zero_of_isStable_of_extensionClosure (σ : WithClassMap C v) {h : ℝ}
    {H L : ObjectProperty C} (hH : H ≤ σ.slicing.IsStable h) (hL : L ≤ σ.slicing.ltProp C h)
    {R : C} (hR : (H ⊔ L).extensionClosure R) (hRH : ∀ ⦃G : C⦄, H G → ∀ f : G ⟶ R, f = 0)
    {D : C} (hD : σ.slicing.IsStable h D) (f : D ⟶ R) : f = 0 := by
  by_cases hiso : ∃ G, H G ∧ Nonempty (D ≅ G)
  · obtain ⟨G, hG, ⟨e⟩⟩ := hiso
    rw [← Category.id_comp f, ← e.hom_inv_id, Category.assoc, hRH hG (e.inv ≫ f), comp_zero]
  · push Not at hiso
    refine ObjectProperty.hom_eq_zero_of_extensionClosure_right (fun G hG g ↦ ?_) hR f
    rcases hG with hG | hG
    · exact σ.hom_eq_zero_of_isStable hD (hH _ hG)
        ⟨fun e ↦ (hiso G hG).false e⟩ g
    · exact σ.slicing.hom_eq_zero_of_geProp_ltProp
        (σ.slicing.geProp_of_semistable C hD.1) (hL _ hG) g

/-- **The endpoint lemma.** Let `σ` be a prestability condition, `H` a class of objects stable of
phase `h` (the high generators) and `L` a class of objects of phases below `h` (the low
generators), and let the semistable objects of phase `h` be filtered by stable ones (`hJH`). Let
`T → E → R → T⟦1⟧` be distinguished with `T` filtered by high generators, `R` filtered by all
generators, and no nonzero morphism from a high generator to `R`. Then `T → E` is the whole HN
block of `E` of phase `h`: it is the coreflection into the objects of phases at least `h`, `T`
is semistable of phase `h`, `R` has phases below `h` and `E` has phases at most `h`. -/
theorem isCoreflection_endpoint (σ : WithClassMap C v) {h : ℝ} {H L : ObjectProperty C}
    (hH : H ≤ σ.slicing.IsStable h) (hL : L ≤ σ.slicing.ltProp C h)
    (hJH : σ.slicing.P h ≤ ObjectProperty.extensionClosure (σ.slicing.IsStable h))
    {T E R : C} {u : T ⟶ E} {p : E ⟶ R} {δ : R ⟶ T⟦(1 : ℤ)⟧}
    (hT : Triangle.mk u p δ ∈ distTriang C) (hTH : H.extensionClosure T)
    (hR : (H ⊔ L).extensionClosure R) (hRH : ∀ ⦃G : C⦄, H G → ∀ f : G ⟶ R, f = 0) :
    (σ.slicing.geProp C h).IsCoreflection u ∧ σ.slicing.P h T ∧ σ.slicing.ltProp C h R ∧
      σ.slicing.leProp C h E := by
  have hTh : σ.slicing.P h T :=
    σ.slicing.semistable_of_extensionClosure (fun _ hG ↦ (hH _ hG).1) hTH
  have hRle : σ.slicing.leProp C h R := by
    refine σ.slicing.leProp_of_extensionClosure (fun G hG ↦ ?_) hR
    rcases hG with hG | hG
    · exact σ.slicing.leProp_of_semistable C (hH _ hG).1 le_rfl
    · exact σ.slicing.leProp_of_ltProp C _ (hL _ hG)
  have hHom : ∀ ⦃D : C⦄, σ.slicing.P h D → ∀ f : D ⟶ R, f = 0 := fun D hD f ↦
    ObjectProperty.hom_eq_zero_of_extensionClosure_left
      (fun _ hS g ↦ σ.hom_eq_zero_of_isStable_of_extensionClosure hH hL hR hRH hS g) (hJH _ hD) f
  obtain ⟨h₁, h₂, h₃⟩ := σ.slicing.isCoreflection_endpoint hT hTh hRle hHom
  exact ⟨h₁, hTh, h₂, h₃⟩

end PreStabilityCondition.WithClassMap

end Triangulated

end CategoryTheory
