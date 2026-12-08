/-
Copyright (c) 2026 Chris Dare. All rights reserved.
Released under the MIT license.
-/
import K3Twists.CategoryTheory.Triangulated.StabilityCondition.WallEuler

/-!
# The defect in Mukai's lemma for an extension inside a slice

Let `A → M → B → A⟦1⟧` be a distinguished triangle whose three vertices lie in one slice `P(φ)`
of a slicing, with `Hom(A, B) = 0`, and write `ξ : B → A⟦1⟧` for its third morphism. The
*tangent space* of the extension class is

  `T_ξ = {ξ ∘ β + α⟦1⟧ ∘ ξ : α ∈ End A, β ∈ End B} ⊆ Hom(B, A⟦1⟧)`,

the image of the infinitesimal action of `Aut A × Aut B` on the extension classes. This file
proves, in the triangulated category and without any formality hypothesis:

* `Slicing.finrank_end_add_finrank_extTangent`: the endomorphisms of the middle term satisfy
  `dim End M + dim T_ξ = dim End A + dim End B + dim Hom(B, A)`. Only the long exact Hom sequences
  of the triangle and the vanishing of morphisms of negative degree inside the slice are used.
* `PreStabilityCondition.WithClassMap.selfExtDim_eq_add_extDefect`: if moreover the category has
  a Serre functor with `S X ≅ X⟦2⟧` for the three vertices and the Euler form descends along the
  class map, then
  `dim Ext¹(M, M) = dim Ext¹(A, A) + dim Ext¹(B, B) + 2 dim (Ext¹(B, A) / T_ξ)`.
* `PreStabilityCondition.WithClassMap.selfExtDim_eq_add_iff`: equality in Mukai's inequality holds
  exactly when `T_ξ` is all of `Ext¹(B, A)`;
  `PreStabilityCondition.WithClassMap.rigid_of_rigid_extension`: a rigid middle term has rigid
  `A` and `B` and `T_ξ = Ext¹(B, A)`.

That a class with `T_ξ = Ext¹(B, A)` has an open orbit under `Aut A × Aut B`, and that two such
classes therefore lie in one orbit, is a statement on algebraic group actions which is not proved
here.

## Tags

Mukai's lemma, extension, tangent space, orbit, Serre duality, Euler form, slice
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated Module

universe w v u u'

namespace CategoryTheory.Triangulated

variable {C : Type u} [Category.{v} C] [HasZeroObject C] [HasShift C ℤ]
  [Preadditive C] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]
  {k : Type w} [Field k] [Linear k C] [∀ n : ℤ, (shiftFunctor C n).Linear k]

/-- The map `End A → Hom(B, A⟦1⟧)`, `α ↦ α⟦1⟧ ∘ ξ`, for a triangle `A → M → B → A⟦1⟧`. -/
def extTangentLeft (T : Triangle C) : (T.obj₁ ⟶ T.obj₁) →ₗ[k] (T.obj₃ ⟶ T.obj₁⟦(1 : ℤ)⟧) :=
  Linear.leftComp k _ T.mor₃ ∘ₗ (shiftFunctor C (1 : ℤ)).mapLinearMap k

/-- The map `End B → Hom(B, A⟦1⟧)`, `β ↦ ξ ∘ β`, for a triangle `A → M → B → A⟦1⟧`. -/
def extTangentRight (T : Triangle C) : (T.obj₃ ⟶ T.obj₃) →ₗ[k] (T.obj₃ ⟶ T.obj₁⟦(1 : ℤ)⟧) :=
  Linear.rightComp k T.obj₃ T.mor₃

/-- **The tangent space of an extension class**: for a triangle `A → M → B → A⟦1⟧` with third
morphism `ξ`, the subspace `{α⟦1⟧ ∘ ξ + ξ ∘ β}` of `Hom(B, A⟦1⟧)`, the tangent space at `ξ` of its
orbit under `Aut A × Aut B`. -/
def extTangent (T : Triangle C) : Submodule k (T.obj₃ ⟶ T.obj₁⟦(1 : ℤ)⟧) :=
  LinearMap.range (extTangentLeft (k := k) T) ⊔ LinearMap.range (extTangentRight (k := k) T)

omit [HasZeroObject C] [Pretriangulated C] in
@[simp]
theorem extTangentLeft_apply (T : Triangle C) (α : T.obj₁ ⟶ T.obj₁) :
    extTangentLeft (k := k) T α = T.mor₃ ≫ α⟦(1 : ℤ)⟧' :=
  rfl

omit [HasZeroObject C] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]
  [∀ n : ℤ, (shiftFunctor C n).Linear k] in
@[simp]
theorem extTangentRight_apply (T : Triangle C) (β : T.obj₃ ⟶ T.obj₃) :
    extTangentRight (k := k) T β = β ≫ T.mor₃ :=
  rfl

section Slicing

variable [SerreFunctor.HomFinite k C]

omit [∀ n : ℤ, (shiftFunctor C n).Linear k] [SerreFunctor.HomFinite k C] in
private theorem eq_zero_of_phase_lt (s : Slicing C) {φ : ℝ} {X Y : C} (hX : s.P φ X)
    (hY : s.P φ Y) (f : X⟦(1 : ℤ)⟧ ⟶ Y) : f = 0 :=
  s.hom_vanishing (φ + ((1 : ℤ) : ℝ)) φ _ Y (by push_cast; linarith)
    ((s.shift_int C φ X 1).1 hX) hY f

omit [∀ n : ℤ, (shiftFunctor C n).Linear k] [SerreFunctor.HomFinite k C] in
/-- In a triangle of one slice, `x ↦ x ≫ i` is injective on `Hom(X, A)` for `X` in the slice. -/
private theorem comp_mor₁_injective (s : Slicing C) {φ : ℝ} (T : Triangle C)
    (hT : T ∈ distTriang C) (hB : s.P φ T.obj₃) {X : C} (hX : s.P φ X) {x : X ⟶ T.obj₁}
    (hx : x ≫ T.mor₁ = 0) : x = 0 := by
  apply (shiftFunctor C (1 : ℤ)).map_injective
  obtain ⟨g, hg⟩ := Triangle.coyoneda_exact₁ T hT (x⟦(1 : ℤ)⟧')
    (by rw [← Functor.map_comp, hx, Functor.map_zero])
  rw [hg, eq_zero_of_phase_lt s hX hB g, zero_comp, Functor.map_zero]

variable (s : Slicing C) {φ : ℝ} (T : Triangle C) (hT : T ∈ distTriang C)
  (hA : s.P φ T.obj₁) (hM : s.P φ T.obj₂) (hB : s.P φ T.obj₃)
  (hAB : ∀ f : T.obj₁ ⟶ T.obj₃, f = 0)

include hT hA hM hB hAB in
/-- **The endomorphisms of an extension inside a slice.** For a distinguished triangle
`A → M → B → A⟦1⟧` of objects of one slice with `Hom(A, B) = 0`,
`dim End M + dim T_ξ = dim End A + dim End B + dim Hom(B, A)`. -/
theorem Slicing.finrank_end_add_finrank_extTangent :
    finrank k (T.obj₂ ⟶ T.obj₂) + finrank k (extTangent (k := k) T) =
      finrank k (T.obj₁ ⟶ T.obj₁) + finrank k (T.obj₃ ⟶ T.obj₃) +
        finrank k (T.obj₃ ⟶ T.obj₁) := by
  set ψA := extTangentLeft (k := k) T
  set ψB := extTangentRight (k := k) T
  -- `Φ : End M → Hom(A, M)`, `f ↦ i ≫ f`.
  let Φ : (T.obj₂ ⟶ T.obj₂) →ₗ[k] (T.obj₁ ⟶ T.obj₂) := Linear.leftComp k _ T.mor₁
  -- `P : Hom(B, M) → End M`, `g ↦ p ≫ g`, injective with range `ker Φ`.
  let P : (T.obj₃ ⟶ T.obj₂) →ₗ[k] (T.obj₂ ⟶ T.obj₂) := Linear.leftComp k _ T.mor₂
  have hP : Function.Injective P := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro g hg
    obtain ⟨h, rfl⟩ := Triangle.yoneda_exact₃ T hT g hg
    rw [eq_zero_of_phase_lt s hA hM h, comp_zero]
  have hkerΦ : LinearMap.ker Φ = LinearMap.range P := by
    ext f
    simp only [LinearMap.mem_ker, LinearMap.mem_range]
    constructor
    · intro hf
      obtain ⟨g, rfl⟩ := Triangle.yoneda_exact₂ T hT f hf
      exact ⟨g, rfl⟩
    · rintro ⟨g, rfl⟩
      change T.mor₁ ≫ T.mor₂ ≫ g = 0
      rw [comp_distTriang_mor_zero₁₂_assoc _ hT, zero_comp]
  -- `Q : Hom(B, M) → End B`, `g ↦ g ≫ p`, with kernel `Hom(B, A)` and range `ker ψB`.
  let Q : (T.obj₃ ⟶ T.obj₂) →ₗ[k] (T.obj₃ ⟶ T.obj₃) := Linear.rightComp k _ T.mor₂
  let I : (T.obj₃ ⟶ T.obj₁) →ₗ[k] (T.obj₃ ⟶ T.obj₂) := Linear.rightComp k _ T.mor₁
  have hI : Function.Injective I := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    exact fun x hx ↦ comp_mor₁_injective s T hT hB hB hx
  have hkerQ : LinearMap.ker Q = LinearMap.range I := by
    ext g
    simp only [LinearMap.mem_ker, LinearMap.mem_range]
    constructor
    · intro hg
      obtain ⟨x, rfl⟩ := Triangle.coyoneda_exact₂ T hT g hg
      exact ⟨x, rfl⟩
    · rintro ⟨x, rfl⟩
      change (x ≫ T.mor₁) ≫ T.mor₂ = 0
      rw [Category.assoc, comp_distTriang_mor_zero₁₂ _ hT, comp_zero]
  have hrangeQ : LinearMap.range Q = LinearMap.ker ψB := by
    ext β
    simp only [LinearMap.mem_ker, LinearMap.mem_range]
    constructor
    · rintro ⟨g, rfl⟩
      change (g ≫ T.mor₂) ≫ T.mor₃ = 0
      rw [Category.assoc, comp_distTriang_mor_zero₂₃ _ hT, comp_zero]
    · intro hβ
      obtain ⟨g, rfl⟩ := Triangle.coyoneda_exact₃ T hT β hβ
      exact ⟨g, rfl⟩
  -- `J : End A → Hom(A, M)`, `α ↦ α ≫ i`, injective; `range Φ` is the image of
  -- `K = ψA⁻¹(range ψB)`.
  let J : (T.obj₁ ⟶ T.obj₁) →ₗ[k] (T.obj₁ ⟶ T.obj₂) := Linear.rightComp k _ T.mor₁
  have hJ : Function.Injective J := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    exact fun x hx ↦ comp_mor₁_injective s T hT hB hA hx
  let K := (LinearMap.range ψB).comap ψA
  have hrangeΦ : LinearMap.range Φ = K.map J := by
    ext y
    simp only [LinearMap.mem_range, Submodule.mem_map]
    -- every `y : A → M` is `α ≫ i`, since `Hom(A, B) = 0`.
    obtain ⟨α, rfl⟩ := Triangle.coyoneda_exact₂ T hT y (hAB _)
    constructor
    · rintro ⟨f, hf⟩
      refine ⟨α, ?_, rfl⟩
      have h0 : (T.mor₃ ≫ α⟦(1 : ℤ)⟧') ≫ T.mor₁⟦(1 : ℤ)⟧' = 0 := by
        rw [Category.assoc, ← Functor.map_comp]
        rw [← hf]
        change T.mor₃ ≫ (shiftFunctor C (1 : ℤ)).map (T.mor₁ ≫ f) = 0
        rw [Functor.map_comp, ← Category.assoc, comp_distTriang_mor_zero₃₁ _ hT, zero_comp]
      obtain ⟨β, hβ⟩ := Triangle.coyoneda_exact₁ T hT _ h0
      exact ⟨β, hβ.symm⟩
    · rintro ⟨α', ⟨β, hβ⟩, hα'⟩
      have hα : α' = α := hJ (by simpa [J] using hα')
      subst hα
      have hβ' : β ≫ T.mor₃ = T.mor₃ ≫ α'⟦(1 : ℤ)⟧' := hβ
      have h0 : T.mor₃ ≫ (α' ≫ T.mor₁)⟦(1 : ℤ)⟧' = 0 := by
        rw [Functor.map_comp, ← Category.assoc, ← hβ', Category.assoc,
          comp_distTriang_mor_zero₃₁ _ hT, comp_zero]
      obtain ⟨g, hg⟩ := Triangle.yoneda_exact₃ _ (rot_of_distTriang _ hT) _ h0
      let g' : T.obj₂⟦(1 : ℤ)⟧ ⟶ T.obj₂⟦(1 : ℤ)⟧ := g
      have hg' : (α' ≫ T.mor₁)⟦(1 : ℤ)⟧' = -(T.mor₁⟦(1 : ℤ)⟧' ≫ g') := by
        rw [hg]
        exact Preadditive.neg_comp _ _
      obtain ⟨h, hh⟩ := (shiftFunctor C (1 : ℤ)).map_surjective g'
      refine ⟨-h, (shiftFunctor C (1 : ℤ)).map_injective ?_⟩
      change (shiftFunctor C (1 : ℤ)).map (T.mor₁ ≫ (-h)) = _
      rw [hg', Functor.map_comp, (shiftFunctor C (1 : ℤ)).map_neg, hh]
      exact Preadditive.comp_neg _ _
  -- the dimension of `K`.
  have hK : finrank k K + finrank k (LinearMap.range ψA) =
      finrank k (T.obj₁ ⟶ T.obj₁) + finrank k ↥(LinearMap.range ψA ⊓ LinearMap.range ψB) := by
    have h1 := LinearMap.finrank_range_add_finrank_ker (ψA.domRestrict K)
    have h2 : LinearMap.range (ψA.domRestrict K) = LinearMap.range ψA ⊓ LinearMap.range ψB := by
      rw [LinearMap.range_domRestrict, Submodule.map_comap_eq]
    have h3 : finrank k (LinearMap.ker (ψA.domRestrict K)) = finrank k (LinearMap.ker ψA) := by
      rw [LinearMap.ker_domRestrict]
      exact (Submodule.comapSubtypeEquivOfLe
        (fun x hx ↦ by simp [K, LinearMap.mem_ker.1 hx])).finrank_eq
    have h4 := LinearMap.finrank_range_add_finrank_ker ψA
    rw [h2, h3] at h1
    omega
  have hsup := Submodule.finrank_sup_add_finrank_inf_eq (LinearMap.range ψA)
    (LinearMap.range ψB)
  have e1 := LinearMap.finrank_range_add_finrank_ker Φ
  have e2 : finrank k (LinearMap.ker Φ) = finrank k (T.obj₃ ⟶ T.obj₂) := by
    rw [hkerΦ, LinearMap.finrank_range_of_inj hP]
  have e3 := LinearMap.finrank_range_add_finrank_ker Q
  rw [hkerQ, LinearMap.finrank_range_of_inj hI, hrangeQ] at e3
  have e4 : finrank k (LinearMap.range Φ) = finrank k K := by
    rw [hrangeΦ]
    exact (Submodule.equivMapOfInjective J hJ K).symm.finrank_eq
  have e5 := LinearMap.finrank_range_add_finrank_ker ψB
  change finrank k (T.obj₂ ⟶ T.obj₂) +
      finrank k (LinearMap.range ψA ⊔ LinearMap.range ψB : Submodule k _) = _
  omega

end Slicing

/-! ### The defect formula -/

namespace PreStabilityCondition.WithClassMap

variable [SerreFunctor.HomFinite k C] (D : SerreFunctor.SerreFunctorData k C)
  {Λ : Type u'} [AddCommGroup Λ] {v : K₀ C →+ Λ} (σ : WithClassMap C v)
  (q : LinearMap.BilinForm ℤ Λ)
  (hχ : ∀ E F : C, euler k E F = -q (classOf C v E) (classOf C v F))
  {φ : ℝ} (T : Triangle C) (hT : T ∈ distTriang C)
  (hA : σ.slicing.P φ T.obj₁) (hM : σ.slicing.P φ T.obj₂) (hB : σ.slicing.P φ T.obj₃)
  (eA : D.S.obj T.obj₁ ≅ T.obj₁⟦(2 : ℤ)⟧) (eM : D.S.obj T.obj₂ ≅ T.obj₂⟦(2 : ℤ)⟧)
  (eB : D.S.obj T.obj₃ ≅ T.obj₃⟦(2 : ℤ)⟧)
  (hAB : ∀ f : T.obj₁ ⟶ T.obj₃, f = 0)

include hχ hT hA hM hB eA eM eB hAB

/-- **The defect in Mukai's lemma.** Let `A → M → B → A⟦1⟧` be a distinguished triangle of objects
of one slice with `Hom(A, B) = 0`, in a category with a Serre functor with `S X ≅ X⟦2⟧` for the
three vertices, and suppose that the Euler form is `-q` of the classes. Then
`dim Ext¹(M, M) = dim Ext¹(A, A) + dim Ext¹(B, B) + 2 (dim Ext¹(B, A) - dim T_ξ)`. -/
theorem selfExtDim_eq_add_extDefect :
    (selfExtDim k T.obj₂ : ℤ) = selfExtDim k T.obj₁ + selfExtDim k T.obj₃ +
      2 * ((finrank k (T.obj₃ ⟶ T.obj₁⟦(1 : ℤ)⟧) : ℤ) - finrank k (extTangent (k := k) T)) := by
  have hend := σ.slicing.finrank_end_add_finrank_extTangent (k := k) T hT hA hM hB hAB
  have hzAB : finrank k (T.obj₁ ⟶ T.obj₃) = 0 :=
    Module.finrank_zero_iff.2 ⟨fun f g ↦ (hAB f).trans (hAB g).symm⟩
  have xM := σ.finrank_ext_one_eq_of_semistable D q hχ hM hM eM
  have xA := σ.finrank_ext_one_eq_of_semistable D q hχ hA hA eA
  have xB := σ.finrank_ext_one_eq_of_semistable D q hχ hB hB eB
  have xBA := σ.finrank_ext_one_eq_of_semistable D q hχ hB hA eB
  have xAB := σ.finrank_ext_one_eq_of_semistable D q hχ hA hB eA
  have hsymm := finrank_ext_one_symm D eA T.obj₃
  rw [classOf_triangle C v T hT] at xM
  simp only [map_add, LinearMap.add_apply] at xM
  rw [hzAB] at xAB xBA
  rw [hsymm] at xAB
  simp only [selfExtDim]
  have hend' : (finrank k (T.obj₂ ⟶ T.obj₂) : ℤ) + finrank k (extTangent (k := k) T) =
      finrank k (T.obj₁ ⟶ T.obj₁) + finrank k (T.obj₃ ⟶ T.obj₃) +
        finrank k (T.obj₃ ⟶ T.obj₁) := by exact_mod_cast hend
  push_cast at xAB xBA
  linarith

/-- **Equality in Mukai's lemma**: under the hypotheses of `selfExtDim_eq_add_extDefect`,
`dim Ext¹(M, M) = dim Ext¹(A, A) + dim Ext¹(B, B)` exactly when the tangent space `T_ξ` is all of
`Ext¹(B, A)`. -/
theorem selfExtDim_eq_add_iff :
    selfExtDim k T.obj₂ = selfExtDim k T.obj₁ + selfExtDim k T.obj₃ ↔
      extTangent (k := k) T = ⊤ := by
  have h := σ.selfExtDim_eq_add_extDefect D q hχ T hT hA hM hB eA eM eB hAB
  constructor
  · intro he
    apply Submodule.eq_top_of_finrank_eq
    have : (finrank k (extTangent (k := k) T) : ℤ) = finrank k (T.obj₃ ⟶ T.obj₁⟦(1 : ℤ)⟧) := by
      rw [he] at h
      push_cast at h
      linarith
    exact_mod_cast this
  · intro he
    rw [he, finrank_top] at h
    have : (selfExtDim k T.obj₂ : ℤ) = selfExtDim k T.obj₁ + selfExtDim k T.obj₃ := by
      rw [h]
      ring
    exact_mod_cast this

/-- **A rigid extension has rigid ends and a full tangent space**: under the hypotheses of
`selfExtDim_eq_add_extDefect`, if `Ext¹(M, M) = 0` then `Ext¹(A, A) = 0`, `Ext¹(B, B) = 0` and
`T_ξ = Ext¹(B, A)`. -/
theorem rigid_of_rigid_extension (hrig : selfExtDim k T.obj₂ = 0) :
    selfExtDim k T.obj₁ = 0 ∧ selfExtDim k T.obj₃ = 0 ∧ extTangent (k := k) T = ⊤ := by
  have h := σ.selfExtDim_eq_add_extDefect D q hχ T hT hA hM hB eA eM eB hAB
  have hle : finrank k (extTangent (k := k) T) ≤ finrank k (T.obj₃ ⟶ T.obj₁⟦(1 : ℤ)⟧) :=
    Submodule.finrank_le _
  rw [hrig] at h
  have hA0 : selfExtDim k T.obj₁ = 0 := by
    have : (finrank k (extTangent (k := k) T) : ℤ) ≤ finrank k (T.obj₃ ⟶ T.obj₁⟦(1 : ℤ)⟧) := by
      exact_mod_cast hle
    have : (selfExtDim k T.obj₁ : ℤ) ≤ 0 := by
      have := (selfExtDim k T.obj₃).cast_nonneg (α := ℤ)
      push_cast at h
      linarith
    exact_mod_cast le_antisymm this (Nat.cast_nonneg _)
  have hB0 : selfExtDim k T.obj₃ = 0 := by
    have : (finrank k (extTangent (k := k) T) : ℤ) ≤ finrank k (T.obj₃ ⟶ T.obj₁⟦(1 : ℤ)⟧) := by
      exact_mod_cast hle
    have : (selfExtDim k T.obj₃ : ℤ) ≤ 0 := by
      push_cast at h
      linarith
    exact_mod_cast le_antisymm this (Nat.cast_nonneg _)
  refine ⟨hA0, hB0, ?_⟩
  rw [← σ.selfExtDim_eq_add_iff D q hχ T hT hA hM hB eA eM eB hAB, hrig, hA0, hB0]

end PreStabilityCondition.WithClassMap

end CategoryTheory.Triangulated
