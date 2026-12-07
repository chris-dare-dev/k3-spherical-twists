/-
Copyright (c) 2026 Chris Dare. All rights reserved.
Released under the MIT license.
-/
import DerivedAlgGeo.CategoryTheory.Linear.SerreFunctor.Basic
import K3Twists.CategoryTheory.Triangulated.StabilityCondition.Mass.CutLoss
import K3Twists.CategoryTheory.Triangulated.StabilityCondition.Mass.RankZero
import K3Twists.CategoryTheory.Triangulated.StabilityCondition.Mass.TwistMassBound

/-!
# The mass of a string of a spherical object

Let `A` be a spherical object of a `k`-linear triangulated category with Serre functor `⟦2⟧`, and
`Λ_n` (`n ≥ 0`) the objects of the thick subcategory of `A` with a filtration by
`A⟦1⟧, A, …, A⟦2 - n⟧` (`Λ_0 = 0`, `Λ_1 = A⟦1⟧`). Suppose that

* (a) every endomorphism of `Λ_n` is a scalar multiple of the identity, and
* (b) there are distinguished triangles
  `Λ_n → Λ_{n+1} ⊞ Λ_{n-1}⟦-1⟧ → Λ_n⟦-1⟧ →w Λ_n⟦1⟧`.

Then the mass of `Λ_n` has no cancellation between its factors: for every prestability condition
with a class map, `m(Λ_n) = n m(A)` (`PreStabilityCondition.WithClassMap.mass_string`), with no
semistability assumption on `A`.

The proof is Serre duality. For an object `Q` whose endomorphisms are zero or invertible and any
`w : Q ⟶ S Q`, and any coreflection `ι : Q_{≥t} → Q`, either `Q` is a retract of `Q_{≥t}`, so of
phases at least `t`, or every composite `g ≫ ι` with `g : Q ⟶ Q_{≥t}` vanishes and then
`ι ≫ w` pairs to zero with every such `g`, so vanishes
(`PreStabilityCondition.WithClassMap.cutVanishes_of_endo`). With `Q = Λ_n⟦-1⟧` this makes every
cut composite of the triangle (b) vanish, so the mass is additive on it
(`PreStabilityCondition.WithClassMap.mass_eq_add_of_forall_cutVanishes`), and
`m(Λ_{n+1}) + m(Λ_{n-1}) = 2 m(Λ_n)`.

Statements (a) and (b) are computations with dg modules over the dual numbers `k[ε]/(ε²)`,
`deg ε = 2`, transported to the thick subcategory of `A` by a fully faithful functor; neither
library has dg modules, so they are hypotheses here.

With the cells of `TwistConeHypotheses` as the string, this gives the twist estimate
`|m(T_A^k E) - |k| m(A) h̄_A(E)| ≤ m(E)` for every object `E ≅ F ⊞ I` and every `k ≠ 0`
(`TwistConeHypotheses.abs_mass_twist_sub_le_of_string`).
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated SerreFunctor

universe w u v u'

namespace CategoryTheory.Triangulated

variable {C : Type u} [Category.{v} C] [HasZeroObject C] [HasShift C ℤ]
  [Preadditive C] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] [IsTriangulated C]

namespace PreStabilityCondition.WithClassMap

variable {Λ : Type u'} [AddCommGroup Λ] {v : K₀ C →+ Λ} (σ : WithClassMap C v)
  {k : Type w} [Field k] [Linear k C]

/-- **The cut composites into a shift of an object with scalar endomorphisms vanish.** Let `Q`
and `U` be objects with `U⟦1⟧ ≅ S Q` for a Serre functor `S`, such that `U` has phases at least
`t` whenever `Q` does, and every endomorphism of `Q` is zero or invertible. Then every map
`w : Q ⟶ U⟦1⟧` satisfies flag reassembly: its cut composites vanish at every phase. -/
theorem cutVanishes_of_endo (D : SerreFunctorData k C) {Q U : C} (e : U⟦(1 : ℤ)⟧ ≅ D.S.obj Q)
    (hQU : ∀ t, σ.slicing.geProp C t Q → σ.slicing.geProp C t U)
    (hEnd : ∀ φ : Q ⟶ Q, φ = 0 ∨ IsIso φ) (w : Q ⟶ U⟦(1 : ℤ)⟧) (t : ℝ) :
    σ.slicing.CutVanishes t w := by
  obtain ⟨U₁, U₂, ιU, πU, εU, hTU, hU₁, hU₂⟩ := σ.slicing.exists_split_geProp_ltProp t U
  obtain ⟨Q₁, ιQ, hιQ⟩ := σ.slicing.exists_isCoreflection_geProp t Q
  refine ⟨U₁, U₂, ιU, πU, εU, Q₁, ιQ, hTU, hU₁, hU₂, hιQ, ?_⟩
  by_cases hsplit : ∃ g : Q ⟶ Q₁, IsIso (g ≫ ιQ)
  · -- `Q` is a retract of `Q₁`, so it has phases at least `t`, and so has `U`
    obtain ⟨g, hg⟩ := hsplit
    have hQ : σ.slicing.geProp C t Q := by
      rw [σ.slicing.geProp_iff_hom_eq_zero]
      intro Y hY f
      have h0 : ιQ ≫ f = 0 := σ.slicing.hom_eq_zero_of_geProp_ltProp hιQ.prop hY _
      calc f = inv (g ≫ ιQ) ≫ (g ≫ ιQ) ≫ f := by simp
        _ = 0 := by simp [h0]
    have hπ : πU = 0 := σ.slicing.hom_eq_zero_of_geProp_ltProp (hQU t hQ) hU₂ _
    simp [hπ]
  · -- otherwise `ιQ ≫ w` pairs to zero with every `g : Q ⟶ Q₁`
    push Not at hsplit
    have hw : ιQ ≫ w ≫ e.hom = 0 := by
      apply D.pairing_separating_right Q Q₁
      intro g
      have h0 : g ≫ ιQ = 0 := (hEnd _).resolve_right (hsplit g)
      rw [D.pairing_eq_trace_comp, ← Category.assoc g, h0]
      simp
    have : ιQ ≫ w = 0 := by
      simpa using congrArg (· ≫ e.inv) hw
    simp [reassoc_of% this]

omit [HasZeroObject C] [Pretriangulated C] [IsTriangulated C] in
/-- If every endomorphism of `U` is a scalar multiple of the identity, every endomorphism of
`U⟦n⟧` is zero or invertible. -/
theorem shift_endo_eq_zero_or_isIso {U : C} (hEnd : ∀ φ : U ⟶ U, ∃ c : k, φ = c • 𝟙 U) (n : ℤ)
    (φ : U⟦n⟧ ⟶ U⟦n⟧) : φ = 0 ∨ IsIso φ := by
  obtain ⟨c, hc⟩ := hEnd ((shiftFunctor C n).preimage φ)
  have hφ : φ = (shiftFunctor C n).map (c • 𝟙 U) := by
    rw [← hc, Functor.map_preimage]
  by_cases h : c = 0
  · left; rw [hφ, h, zero_smul, Functor.map_zero]
  · right
    have : IsIso (c • 𝟙 U) := ⟨⟨c⁻¹ • 𝟙 U, by simp [smul_smul, h], by simp [smul_smul, h]⟩⟩
    rw [hφ]; infer_instance

/-- **The mass of a string.** Let `S ≅ ⟦2⟧` be a Serre functor and `Λ : ℕ → C` a family with
`Λ_0 = 0` and `Λ_1 ≅ A⟦1⟧`, whose members of positive index have scalar endomorphisms (a) and fit
into distinguished triangles `Λ_n → Λ_{n+1} ⊞ Λ_{n-1}⟦-1⟧ → Λ_n⟦-1⟧ → Λ_n⟦1⟧` (b). Then
`m(Λ_n) = n m(A)` for every `n`. -/
theorem mass_string (D : SerreFunctorData k C) (eS : D.S ≅ shiftFunctor C (2 : ℤ)) {A : C}
    (L : ℕ → C) (h0 : IsZero (L 0)) (h1 : L 1 ≅ A⟦(1 : ℤ)⟧)
    (hEnd : ∀ n, 1 ≤ n → ∀ φ : L n ⟶ L n, ∃ c : k, φ = c • 𝟙 (L n))
    (htri : ∀ n, 1 ≤ n → ∃ (f : L n ⟶ L (n + 1) ⊞ (L (n - 1))⟦(-1 : ℤ)⟧)
      (g : L (n + 1) ⊞ (L (n - 1))⟦(-1 : ℤ)⟧ ⟶ (L n)⟦(-1 : ℤ)⟧)
      (w : (L n)⟦(-1 : ℤ)⟧ ⟶ (L n)⟦(1 : ℤ)⟧), Triangle.mk f g w ∈ distTriang C)
    (n : ℕ) : σ.mass (L n) = n * σ.mass A := by
  -- the recursion `m(Λ_{n+1}) + m(Λ_{n-1}) = 2 m(Λ_n)`
  have hrec : ∀ n, 1 ≤ n → σ.mass (L (n + 1)) + σ.mass (L (n - 1)) = 2 * σ.mass (L n) := by
    intro n hn
    obtain ⟨f, g, w, hT⟩ := htri n hn
    have e : (L n)⟦(1 : ℤ)⟧ ≅ D.S.obj ((L n)⟦(-1 : ℤ)⟧) :=
      (shiftFunctorAdd' C (-1 : ℤ) 2 1 (by norm_num)).app (L n) ≪≫
        (eS.app ((L n)⟦(-1 : ℤ)⟧)).symm
    have hQU : ∀ t, σ.slicing.geProp C t ((L n)⟦(-1 : ℤ)⟧) → σ.slicing.geProp C t (L n) := by
      intro t ht
      have := σ.slicing.geProp_shift C t _ 1 ht
      have h' := (σ.slicing.geProp C (t + 1)).prop_of_iso (shiftNegShift (L n) (1 : ℤ)) this
      exact σ.slicing.geProp_anti C (by norm_num) _ h'
    have hcut := fun t => σ.cutVanishes_of_endo D e hQU
      (shift_endo_eq_zero_or_isIso (hEnd n hn) (-1)) w t
    have hadd := σ.mass_eq_add_of_forall_cutVanishes hT hcut
    simp only [σ.mass_biprod, σ.mass_shift] at hadd
    linarith
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases n with _ | _ | n
    · simp [σ.mass_of_isZero h0]
    · simp [σ.mass_iso h1, σ.mass_shift]
    · have := hrec (n + 1) (by omega)
      simp only [Nat.add_sub_cancel] at this
      rw [ih (n + 1) (by omega), ih n (by omega)] at this
      push_cast at this ⊢
      linarith

end PreStabilityCondition.WithClassMap

open PreStabilityCondition

namespace TwistConeHypotheses

variable {Λ : Type u'} [AddCommGroup Λ] {v : K₀ C →+ Λ} {σ : WithClassMap C v}
  (H : TwistConeHypotheses (C := C)) {k : Type w} [Field k] [Linear k C]

/-- **The twist estimate from the string.** If the cells `Λ_n` of `TwistConeHypotheses` have
scalar endomorphisms and fit into the triangles `Λ_n → Λ_{n+1} ⊞ Λ_{n-1}⟦-1⟧ → Λ_n⟦-1⟧`, in a
category with Serre functor `⟦2⟧`, then for every object `E ≅ F ⊞ I` with `F` a probe on whose
summand `I` the twist acts by `⟦-k⟧`, and every integer `k ≠ 0`,
`|m_σ(T_A^k E) - |k| m_σ(A) h(F)| ≤ m_σ(E)`. -/
theorem abs_mass_twist_sub_le_of_string (D : SerreFunctor.SerreFunctorData k C)
    (eS : D.S ≅ shiftFunctor C (2 : ℤ))
    (hEnd : ∀ n, 1 ≤ n → ∀ φ : H.cell n ⟶ H.cell n, ∃ c : k, φ = c • 𝟙 (H.cell n))
    (htri : ∀ n, 1 ≤ n → ∃ (f : H.cell n ⟶ H.cell (n + 1) ⊞ (H.cell (n - 1))⟦(-1 : ℤ)⟧)
      (g : H.cell (n + 1) ⊞ (H.cell (n - 1))⟦(-1 : ℤ)⟧ ⟶ (H.cell n)⟦(-1 : ℤ)⟧)
      (w : (H.cell n)⟦(-1 : ℤ)⟧ ⟶ (H.cell n)⟦(1 : ℤ)⟧), Triangle.mk f g w ∈ distTriang C)
    {E F I : C} (hF : H.IsProbe F) (eE : E ≅ F ⊞ I) {k' : ℤ} (hk : k' ≠ 0)
    (eT : H.twist k' E ≅ H.twist k' F ⊞ I⟦-k'⟧) :
    |σ.mass (H.twist k' E) - |k'| * σ.mass H.centre * H.hom F| ≤ σ.mass E :=
  H.abs_mass_twist_sub_le_of_iso_biprod σ.massSubadditive
    (fun n => σ.mass_string D eS H.cell H.isZero_cell_zero H.cellOneIso hEnd htri n) hF eE hk eT

end TwistConeHypotheses

end CategoryTheory.Triangulated
