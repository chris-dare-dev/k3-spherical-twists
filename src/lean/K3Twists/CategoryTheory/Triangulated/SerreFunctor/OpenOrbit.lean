/-
Copyright (c) 2026 Chris Dare. All rights reserved.
Released under the MIT license.
-/
import K3Twists.CategoryTheory.Triangulated.SerreFunctor.MukaiDefect

/-!
# The open orbit of an extension class with zero defect

Let `A → M → B → A⟦1⟧` be a distinguished triangle with `Hom(A, B) = 0` in a Hom-finite
`k`-linear pretriangulated category with a Serre functor naturally isomorphic to `⟦2⟧`. If
`dim Ext¹(M, M) = dim Ext¹(A, A) + dim Ext¹(B, B)`, Mukai's lemma with its defect makes the tangent
space of the orbit of the extension class `ξ ∈ V = Hom(B, A⟦1⟧)` under `Aut A × Aut B` all of `V`
(`orbitTangent_eq_top_of_selfExtDim_eq`). The orbit is then open, and an open orbit of the
connected group `Aut A × Aut B` in the irreducible variety `V` is unique. This step is the input
`OpenOrbitInput`: for finite-dimensional algebras `R₁`, `R₂` acting on `V` on commuting sides, two
vectors whose orbit maps have surjective differentials at the identity lie in one orbit of
`R₁ˣ × R₂ˣ`. It holds over an algebraically closed field of characteristic zero, where the orbit
map of a point with surjective differential is dominant, so its orbit contains a dense open subset
of `V` (Borel, *Linear algebraic groups*, Proposition I.1.8 and AG.10.1; Humphreys, *Linear
algebraic groups*, §8.3 and §4.3).

From it:

* `nonempty_iso_obj₂_of_selfExtDim_eq`: two distinguished triangles `A → M → B` and
  `A → M' → B` with `Hom(A, B) = 0` and zero defect, `e(M) = e(A) + e(B) = e(M')`, have
  isomorphic middle terms.

## Main definitions

* `OpenOrbitInput`: the input on orbits of units of finite-dimensional algebras.
* `endShiftAction`, `endOpAction`: the actions `v ↦ a⟦1⟧ ∘ v` of `End A` and `v ↦ v ∘ b` of
  `(End B)ᵐᵒᵖ` on `Hom(B, A⟦1⟧)`.

## References

* A. Borel, *Linear algebraic groups*, 2nd ed., Graduate Texts in Mathematics 126 (1991),
  Proposition I.1.8.
* J. E. Humphreys, *Linear algebraic groups*, Graduate Texts in Mathematics 21 (1975), §8.3.

## Tags

open orbit, extension class, Mukai's lemma, rigid object
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated

universe w v u

namespace CategoryTheory.Triangulated

/-- **Open orbits of the units of two algebras acting on commuting sides** (input). Let `R₁`,
`R₂` be finite-dimensional `k`-algebras acting `k`-linearly on a finite-dimensional space `V`
through `ρ₁`, `ρ₂` with commuting images. If at `ξ` and at `ξ'` the differentials
`(a, b) ↦ ρ₁ a ξ + ρ₂ b ξ` of the orbit maps of `R₁ˣ × R₂ˣ` are surjective, then `ξ'` lies in the
orbit of `ξ`. Over an algebraically closed field of characteristic zero each such orbit contains
a dense open subset of the irreducible variety `V`, so two of them meet (Borel, *Linear algebraic
groups*, Proposition I.1.8 and AG.10.1). -/
def OpenOrbitInput (k : Type w) [Field k] : Prop :=
  ∀ (R₁ R₂ V : Type v) [Ring R₁] [Ring R₂] [AddCommGroup V] [Algebra k R₁] [Algebra k R₂]
    [Module k V] [FiniteDimensional k R₁] [FiniteDimensional k R₂] [FiniteDimensional k V]
    (ρ₁ : R₁ →ₐ[k] Module.End k V) (ρ₂ : R₂ →ₐ[k] Module.End k V),
    (∀ a b, Commute (ρ₁ a) (ρ₂ b)) → ∀ ξ ξ' : V,
      (∀ x : V, ∃ a b, ρ₁ a ξ + ρ₂ b ξ = x) → (∀ x : V, ∃ a b, ρ₁ a ξ' + ρ₂ b ξ' = x) →
      ∃ (u₁ : R₁ˣ) (u₂ : R₂ˣ), ρ₁ u₁ (ρ₂ u₂ ξ) = ξ'

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [HasShift C ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Linear k C] [∀ n : ℤ, (shiftFunctor C n).Linear k]

/-- The action of `End A` on `Hom(B, A⟦1⟧)`, `a ↦ (v ↦ v ≫ a⟦1⟧)`. -/
def endShiftAction (A B : C) : End A →ₐ[k] Module.End k (B ⟶ A⟦(1 : ℤ)⟧) where
  toFun a := Linear.rightComp k B (a.asHom⟦(1 : ℤ)⟧')
  map_one' := by ext v; simp
  map_mul' a b := by ext v; simp
  map_zero' := by ext v; simp
  map_add' a b := by ext v; simp
  commutes' r := by
    ext v
    simp [Algebra.algebraMap_eq_smul_one, Functor.map_smul]

@[simp]
theorem endShiftAction_apply (A B : C) (a : End A) (v : B ⟶ A⟦(1 : ℤ)⟧) :
    endShiftAction k A B a v = v ≫ a.asHom⟦(1 : ℤ)⟧' :=
  rfl

/-- The action of `(End B)ᵐᵒᵖ` on `Hom(B, A⟦1⟧)`, `b ↦ (v ↦ b ≫ v)`. -/
def endOpAction (A B : C) : (End B)ᵐᵒᵖ →ₐ[k] Module.End k (B ⟶ A⟦(1 : ℤ)⟧) where
  toFun b := Linear.leftComp k (A⟦(1 : ℤ)⟧) b.unop.asHom
  map_one' := by ext v; simp
  map_mul' a b := by ext v; simp
  map_zero' := by ext v; simp
  map_add' a b := by ext v; simp
  commutes' r := by
    ext v
    simp [Algebra.algebraMap_eq_smul_one]

omit [∀ n : ℤ, (shiftFunctor C n).Additive] [∀ n : ℤ, (shiftFunctor C n).Linear k] in
@[simp]
theorem endOpAction_apply (A B : C) (b : (End B)ᵐᵒᵖ) (v : B ⟶ A⟦(1 : ℤ)⟧) :
    endOpAction k A B b v = b.unop.asHom ≫ v :=
  rfl

theorem commute_endShiftAction_endOpAction (A B : C) (a : End A) (b : (End B)ᵐᵒᵖ) :
    Commute (endShiftAction k A B a) (endOpAction k A B b) := by
  ext v
  simp

variable [HasZeroObject C] [Pretriangulated C] [SerreFunctor.HomFinite k C]

/-- **Zero defect determines the middle term**, from the input `OpenOrbitInput`. Let
`A → M → B → A⟦1⟧` and `A' → M' → B' → A'⟦1⟧` be distinguished triangles with `A ≅ A'`, `B ≅ B'`
and `Hom(A, B) = 0`, in a Hom-finite `k`-linear pretriangulated category with a Serre functor
naturally isomorphic to `⟦2⟧`. If `dim Ext¹(M, M) = dim Ext¹(A, A) + dim Ext¹(B, B)` and
`dim Ext¹(M', M') = dim Ext¹(A', A') + dim Ext¹(B', B')`, then `M ≅ M'`. -/
theorem nonempty_iso_obj₂_of_selfExtDim_eq (hOO : OpenOrbitInput.{w, v} k)
    (D : SerreFunctor.SerreFunctorData k C) (e : D.S ≅ shiftFunctor C (2 : ℤ))
    {T T' : Triangle C} (hT : T ∈ distTriang C) (hT' : T' ∈ distTriang C)
    (α : T.obj₁ ≅ T'.obj₁) (β : T.obj₃ ≅ T'.obj₃) (h₁₃ : ∀ f : T.obj₁ ⟶ T.obj₃, f = 0)
    (heq : selfExtDim k T.obj₂ = selfExtDim k T.obj₁ + selfExtDim k T.obj₃)
    (heq' : selfExtDim k T'.obj₂ = selfExtDim k T'.obj₁ + selfExtDim k T'.obj₃) :
    Nonempty (T.obj₂ ≅ T'.obj₂) := by
  -- move `T'` onto the outer objects of `T`
  let T'' : Triangle C := Triangle.mk (α.hom ≫ T'.mor₁) (T'.mor₂ ≫ β.inv)
    (β.hom ≫ T'.mor₃ ≫ α.inv⟦(1 : ℤ)⟧')
  have iso : T'' ≅ T' := Triangle.isoMk _ _ α (Iso.refl _) β (by simp [T''])
    (by simp [T'']) (by simp [T'', ← Functor.map_comp])
  have hT'' : T'' ∈ distTriang C := isomorphic_distinguished _ hT' _ iso
  have heq'' : selfExtDim k T''.obj₂ = selfExtDim k T''.obj₁ + selfExtDim k T''.obj₃ := by
    change selfExtDim k T'.obj₂ = selfExtDim k T.obj₁ + selfExtDim k T.obj₃
    rw [heq', selfExtDim_congr k α, selfExtDim_congr k β]
  have h₃₁ := SerreFunctor.SerreFunctorData.hom_shift_two_eq_zero D (e.app T.obj₁) h₁₃
  have htop := orbitTangent_eq_top_of_selfExtDim_eq k hT h₁₃ h₃₁ heq
  have htop'' := orbitTangent_eq_top_of_selfExtDim_eq k (T := T'') hT'' h₁₃ h₃₁ heq''
  -- the full tangent spaces in terms of the two actions
  have hfull : ∀ (S : Triangle C) (_ : S.obj₁ = T.obj₁) (_ : S.obj₃ = T.obj₃),
      orbitTangent k S = ⊤ → ∀ x : S.obj₃ ⟶ S.obj₁⟦(1 : ℤ)⟧, ∃ (a : End S.obj₁)
        (b : (End S.obj₃)ᵐᵒᵖ), endShiftAction k _ _ a S.mor₃ + endOpAction k _ _ b S.mor₃ = x := by
    intro S _ _ hS x
    have hx : x ∈ orbitTangent k S := hS ▸ Submodule.mem_top
    obtain ⟨a, b, hab⟩ := (mem_orbitTangent_iff k S x).mp hx
    exact ⟨End.of a, MulOpposite.op (End.of b), by simpa using hab⟩
  haveI : FiniteDimensional k (End T.obj₁) := Module.Finite.equiv End.linearEquiv.symm
  haveI : FiniteDimensional k (End T.obj₃) := Module.Finite.equiv End.linearEquiv.symm
  haveI : FiniteDimensional k (End T.obj₃)ᵐᵒᵖ :=
    Module.Finite.equiv (MulOpposite.opLinearEquiv k)
  obtain ⟨u₁, u₂, hu⟩ := hOO (End T.obj₁) (End T.obj₃)ᵐᵒᵖ (T.obj₃ ⟶ T.obj₁⟦(1 : ℤ)⟧)
    (endShiftAction k _ _) (endOpAction k _ _) (commute_endShiftAction_endOpAction k _ _)
    T.mor₃ T''.mor₃ (hfull T rfl rfl htop) (hfull T'' rfl rfl htop'')
  simp only [endShiftAction_apply, endOpAction_apply] at hu
  haveI : IsIso (u₁ : End T.obj₁).asHom := (isUnit_iff_isIso _).mp u₁.isUnit
  haveI : IsIso (u₂ : (End T.obj₃)ᵐᵒᵖ).unop.asHom := (isUnit_iff_isIso _).mp u₂.isUnit.unop
  -- a morphism of triangles `T → T''` with invertible outer components
  obtain ⟨f, hf₁, hf₂⟩ := complete_distinguished_triangle_morphism₂ T T'' hT hT''
    (u₁ : End T.obj₁).asHom (inv (u₂ : (End T.obj₃)ᵐᵒᵖ).unop.asHom)
    (by rw [← hu]; simp)
  let φ : T ⟶ T'' := Triangle.homMk _ _ _ f _ hf₁ hf₂ (by rw [← hu]; simp)
  haveI : IsIso φ.hom₂ := isIso₂_of_isIso₁₃ φ hT hT''
    (inferInstanceAs (IsIso (u₁ : End T.obj₁).asHom))
    (inferInstanceAs (IsIso (inv (u₂ : (End T.obj₃)ᵐᵒᵖ).unop.asHom)))
  exact ⟨asIso φ.hom₂⟩

end CategoryTheory.Triangulated
