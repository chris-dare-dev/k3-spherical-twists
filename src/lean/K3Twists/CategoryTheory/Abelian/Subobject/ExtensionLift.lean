/-
Copyright (c) 2026 Chris Dare. All rights reserved.
Released under the MIT license.
-/
import Mathlib.Algebra.Homology.DerivedCategory.Ext.ExactSequences
import Mathlib.CategoryTheory.Abelian.Pseudoelements
import Mathlib.CategoryTheory.Subobject.Lattice
import Mathlib.CategoryTheory.Subobject.Limits

/-!
# A subobject of an extension with a prescribed kernel part and image

Let `S : 0 → A → E → B → 0` be a short exact sequence in an abelian category, with class
`e ∈ Ext¹(B, A)`, and let `A' ⊆ A` and `B' ⊆ B` be subobjects, with inclusion `j : B' → B` and
quotient map `q : A → A / A'`. A **lift** of `(A', B')` is a subobject `U ⊆ E` with
`U ⊓ A = A'` and image `B'` in `B` (`ShortComplex.IsSubobjectLift`).

* `ShortComplex.ShortExact.exists_section_iff_extClass_eq_zero`: a short exact sequence has a
  section exactly when its class in `Ext¹` vanishes;
* `ShortComplex.subobjectLiftComplex`: the short exact sequence
  `0 → A / A' → p⁻¹(B') / A' → B' → 0`, the pullback of `S` along `j` divided by `A'`, whose class
  is `q_* j^* e` (`ShortComplex.ShortExact.extClass_subobjectLiftComplex`);
* `ShortComplex.ShortExact.subobjectLiftEquiv`: **the lifts are in bijection with the sections of
  this sequence**, a section `s` going to the inverse image in `p⁻¹(B')` of the image of `s`;
* `ShortComplex.ShortExact.exists_isSubobjectLift_iff`: **a lift exists iff `q_* j^* e = 0` in
  `Ext¹(B', A / A')`**;
* `ShortComplex.ShortExact.sectionEquivHom`, `ShortComplex.ShortExact.subobjectLiftEquivHom`: the
  sections of a short exact sequence `0 → X₁ → X₂ → X₃ → 0`, hence the lifts, form a torsor under
  `Hom(X₃, X₁)`: once one `s₀` is fixed, `s ↦ h` with `s = s₀ + h ≫ f` is a bijection;
* `ShortComplex.ShortExact.existsUnique_isSubobjectLift_iff`: **there is exactly one lift iff
  `q_* j^* e = 0` and `Hom(B', A / A') = 0`**.

The proofs chase pseudoelements (`Mathlib.CategoryTheory.Abelian.Pseudoelements`); a subobject is
determined by the pseudoelements that factor through it.

## Tags

extension, subobject, splitting, Ext, torsor
-/

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian

universe w v u

namespace CategoryTheory

variable {C : Type u} [Category.{v} C] [Abelian C]

open Abelian.Pseudoelement

attribute [local instance] Abelian.Pseudoelement.objectToSort Abelian.Pseudoelement.homToFun

private theorem pcomp {P Q R : C} (f : P ⟶ Q) (g : Q ⟶ R) (a : Pseudoelement P) :
    (f ≫ g) a = g (f a) :=
  Abelian.Pseudoelement.comp_apply f g a

omit [Abelian C] in
/-- A section is a monomorphism. -/
private theorem mono_of_section {X Y : C} {s : X ⟶ Y} {g : Y ⟶ X} (h : s ≫ g = 𝟙 X) :
    Mono s :=
  have := IsSplitMono.mk' ⟨g, h⟩
  inferInstance

namespace Subobject

/-! ### Subobjects through their pseudoelements -/

/-- A pseudoelement of `Y` lies in the subobject `X` if it factors through `X.arrow`. -/
private def PMem {Y : C} (X : Subobject Y) (y : Pseudoelement Y) : Prop :=
  ∃ x : Pseudoelement (X : C), X.arrow x = y

private theorem pmem_mk {Y Z : C} (g : Z ⟶ Y) [Mono g] (y : Pseudoelement Y) :
    PMem (mk g) y ↔ ∃ z, g z = y := by
  constructor
  · rintro ⟨x, rfl⟩
    exact ⟨(underlyingIso g).hom x, by rw [← pcomp, underlyingIso_hom_comp_eq_mk]⟩
  · rintro ⟨z, rfl⟩
    exact ⟨(underlyingIso g).inv z, by rw [← pcomp, underlyingIso_arrow]⟩

private theorem pmem_imageSubobject {Y Z : C} (g : Z ⟶ Y) (y : Pseudoelement Y) :
    PMem (imageSubobject g) y ↔ ∃ z, g z = y := by
  constructor
  · rintro ⟨x, rfl⟩
    obtain ⟨z, rfl⟩ := pseudo_surjective_of_epi (factorThruImageSubobject g) x
    exact ⟨z, by rw [← pcomp, imageSubobject_arrow_comp]⟩
  · rintro ⟨z, rfl⟩
    exact ⟨factorThruImageSubobject g z, by rw [← pcomp, imageSubobject_arrow_comp]⟩

private theorem pmem_exists {Y W : C} (f : Y ⟶ W) (X : Subobject Y) (w : Pseudoelement W) :
    PMem ((«exists» f).obj X) w ↔ ∃ y, PMem X y ∧ f y = w := by
  rw [exists_eq_imageSubobject, pmem_imageSubobject]
  constructor
  · rintro ⟨z, rfl⟩
    exact ⟨X.arrow z, ⟨z, rfl⟩, (pcomp _ _ _).symm⟩
  · rintro ⟨_, ⟨z, rfl⟩, rfl⟩
    exact ⟨z, pcomp _ _ _⟩

private theorem pmem_map {Y W : C} (f : Y ⟶ W) [Mono f] (X : Subobject Y) (w : Pseudoelement W) :
    PMem ((map f).obj X) w ↔ ∃ y, PMem X y ∧ f y = w := by
  rw [← exists_iso_map, pmem_exists]

private theorem pmem_inf {Y : C} (X X' : Subobject Y) (y : Pseudoelement Y) :
    PMem (X ⊓ X') y ↔ PMem X y ∧ PMem X' y := by
  constructor
  · rintro ⟨x, rfl⟩
    exact ⟨⟨ofLE (X ⊓ X') X _root_.inf_le_left x, by rw [← pcomp, ofLE_arrow]⟩,
      ⟨ofLE (X ⊓ X') X' _root_.inf_le_right x, by rw [← pcomp, ofLE_arrow]⟩⟩
  · rintro ⟨⟨x, rfl⟩, ⟨x', hx'⟩⟩
    obtain ⟨s, hs, -⟩ := pseudo_pullback (f := X.arrow) (g := X'.arrow) hx'.symm
    refine ⟨(inf_isPullback X X').isoPullback.inv s, ?_⟩
    rw [← ofLE_arrow (h := (_root_.inf_le_left : X ⊓ X' ≤ X)), pcomp,
      ← pcomp (inf_isPullback X X').isoPullback.inv (ofLE (X ⊓ X') X _root_.inf_le_left),
      IsPullback.isoPullback_inv_fst, hs]

private theorem le_of_pmem {Y : C} {X X' : Subobject Y} (h : ∀ y, PMem X y → PMem X' y) :
    X ≤ X' := by
  have hz : X.arrow ≫ cokernel.π X'.arrow = 0 := zero_morphism_ext _ fun a => by
    obtain ⟨x', hx'⟩ := h (X.arrow a) ⟨a, rfl⟩
    rw [pcomp, ← hx', ← pcomp, cokernel.condition, Pseudoelement.zero_apply]
  exact le_of_comm (monoLift X'.arrow X.arrow hz) (monoLift_comp _ _ _)

private theorem pmem_of_le {Y : C} {X X' : Subobject Y} (h : X ≤ X') {y : Pseudoelement Y}
    (hy : PMem X y) : PMem X' y := by
  obtain ⟨x, rfl⟩ := hy
  exact ⟨ofLE X X' h x, by rw [← pcomp, ofLE_arrow]⟩

private theorem ext_pmem {Y : C} {X X' : Subobject Y} (h : ∀ y, PMem X y ↔ PMem X' y) :
    X = X' :=
  le_antisymm (le_of_pmem fun y => (h y).1) (le_of_pmem fun y => (h y).2)

end Subobject

open Subobject

private theorem pseudo_id_apply {P : C} (a : Pseudoelement P) : (𝟙 P) a = a :=
  Quotient.inductionOn a fun _ => by rw [pseudoApply_mk', Category.comp_id]; rfl

namespace ShortComplex

/-! ### Sections and `Ext¹` -/

section ExtClass

variable [HasExt.{w} C] {T : ShortComplex C}

/-- **A short exact sequence has a section iff its class in `Ext¹` vanishes.** -/
theorem ShortExact.exists_section_iff_extClass_eq_zero (hT : T.ShortExact) :
    (∃ s : T.X₃ ⟶ T.X₂, s ≫ T.g = 𝟙 T.X₃) ↔ hT.extClass = 0 := by
  constructor
  · rintro ⟨s, hs⟩
    rw [← Ext.mk₀_id_comp hT.extClass, ← hs, ← Ext.mk₀_comp_mk₀_assoc, hT.comp_extClass,
      Ext.comp_zero]
  · intro h
    obtain ⟨x₂, hx₂⟩ := Ext.covariant_sequence_exact₃ _ hT (Ext.mk₀ (𝟙 T.X₃)) (zero_add 1)
      (by rw [Ext.mk₀_id_comp, h])
    refine ⟨Ext.homEquiv₀ x₂, (Ext.mk₀_bijective _ _).1 ?_⟩
    rw [← Ext.mk₀_comp_mk₀, Ext.mk₀_homEquiv₀_apply, hx₂]

end ExtClass

/-! ### The torsor of sections -/

/-- **The sections of a short exact sequence form a torsor under `Hom(X₃, X₁)`.** Once one
section `s₀` is fixed, a section `s` goes to the map `h` with `s = s₀ + h ≫ f`. -/
noncomputable def ShortExact.sectionEquivHom {T : ShortComplex C} (hT : T.ShortExact)
    (s₀ : {s : T.X₃ ⟶ T.X₂ // s ≫ T.g = 𝟙 T.X₃}) :
    {s : T.X₃ ⟶ T.X₂ // s ≫ T.g = 𝟙 T.X₃} ≃ (T.X₃ ⟶ T.X₁) :=
  have := hT.mono_f
  { toFun := fun s => hT.exact.lift (s.1 - s₀.1) (by rw [Preadditive.sub_comp, s.2, s₀.2, sub_self])
    invFun := fun h => ⟨s₀.1 + h ≫ T.f, by
      rw [Preadditive.add_comp, s₀.2, Category.assoc, T.zero, Limits.comp_zero, add_zero]⟩
    left_inv := fun s => Subtype.ext (by
      dsimp only
      rw [Exact.lift_f, add_sub_cancel])
    right_inv := fun h => by
      rw [← cancel_mono T.f, Exact.lift_f]
      dsimp only
      rw [add_sub_cancel_left] }

theorem ShortExact.sectionEquivHom_symm_apply {T : ShortComplex C} (hT : T.ShortExact)
    (s₀ : {s : T.X₃ ⟶ T.X₂ // s ≫ T.g = 𝟙 T.X₃}) (h : T.X₃ ⟶ T.X₁) :
    ((hT.sectionEquivHom s₀).symm h).1 = s₀.1 + h ≫ T.f := rfl

/-! ### Lifts of a pair of subobjects -/

variable (S : ShortComplex C) [Mono S.f] (A' : Subobject S.X₁) (B' : Subobject S.X₃)

/-- **A lift of `(A', B')`**: a subobject `U` of `S.X₂` with `U ⊓ A = A'` (with `A` the image of
`S.f`) and image `B'` in `S.X₃`. -/
def IsSubobjectLift (U : Subobject S.X₂) : Prop :=
  U ⊓ Subobject.mk S.f = (Subobject.map S.f).obj A' ∧ («exists» S.g).obj U = B'

/-- The map `A → p⁻¹(B')`, with `p⁻¹(B')` the pullback of `S.g` along the inclusion of `B'`. -/
noncomputable def toSubobjectLiftPullback : S.X₁ ⟶ pullback S.g B'.arrow :=
  pullback.lift S.f 0 (by rw [S.zero, Limits.zero_comp])

omit [Mono S.f] in
@[reassoc (attr := simp)]
theorem toSubobjectLiftPullback_fst : S.toSubobjectLiftPullback B' ≫ pullback.fst _ _ = S.f :=
  pullback.lift_fst _ _ _

omit [Mono S.f] in
@[reassoc (attr := simp)]
theorem toSubobjectLiftPullback_snd : S.toSubobjectLiftPullback B' ≫ pullback.snd _ _ = 0 :=
  pullback.lift_snd _ _ _

instance : Mono (S.toSubobjectLiftPullback B') :=
  mono_of_mono_fac (S.toSubobjectLiftPullback_fst B')

/-- The map `A / A' → p⁻¹(B') / A'`. -/
noncomputable def subobjectLiftQuotF :
    cokernel A'.arrow ⟶ cokernel (A'.arrow ≫ S.toSubobjectLiftPullback B') :=
  cokernel.desc _ (S.toSubobjectLiftPullback B' ≫ cokernel.π _)
    (by rw [← Category.assoc, cokernel.condition])

/-- The map `p⁻¹(B') / A' → B'`. -/
noncomputable def subobjectLiftQuotG :
    cokernel (A'.arrow ≫ S.toSubobjectLiftPullback B') ⟶ (B' : C) :=
  cokernel.desc _ (pullback.snd _ _) (by simp)

omit [Mono S.f] in
@[reassoc (attr := simp)]
theorem π_subobjectLiftQuotF : cokernel.π A'.arrow ≫ S.subobjectLiftQuotF A' B' =
    S.toSubobjectLiftPullback B' ≫ cokernel.π _ :=
  cokernel.π_desc _ _ _

omit [Mono S.f] in
@[reassoc (attr := simp)]
theorem π_subobjectLiftQuotG : cokernel.π (A'.arrow ≫ S.toSubobjectLiftPullback B') ≫
    S.subobjectLiftQuotG A' B' = pullback.snd _ _ :=
  cokernel.π_desc _ _ _

/-- **The extension `0 → A / A' → p⁻¹(B') / A' → B' → 0`**: the pullback of `S` along
`B' → S.X₃`, divided by `A'`. -/
noncomputable abbrev subobjectLiftComplex : ShortComplex C :=
  ShortComplex.mk (S.subobjectLiftQuotF A' B') (S.subobjectLiftQuotG A' B') (by ext; simp)

/-- The pullback `A → p⁻¹(B') → B'` of `S` along `B' → S.X₃`. -/
noncomputable abbrev subobjectLiftPullbackComplex : ShortComplex C :=
  ShortComplex.mk (S.toSubobjectLiftPullback B') (pullback.snd S.g B'.arrow) (by simp)

variable {S}

omit [Mono S.f] in
private theorem exists_toSubobjectLiftPullback (hS : S.ShortExact)
    (p : Pseudoelement (pullback S.g B'.arrow)) (hp : pullback.snd S.g B'.arrow p = 0) :
    ∃ a, S.toSubobjectLiftPullback B' a = p := by
  have hg : S.g (pullback.fst S.g B'.arrow p) = 0 := by
    rw [← pcomp, pullback.condition, pcomp, hp, Pseudoelement.apply_zero]
  obtain ⟨a, ha⟩ := pseudo_exact_of_exact hS.exact _ hg
  exact ⟨a, pseudo_injective_of_mono (pullback.fst S.g B'.arrow)
    (by rw [← pcomp, toSubobjectLiftPullback_fst]; exact ha)⟩

theorem ShortExact.subobjectLiftPullbackComplex (hS : S.ShortExact) :
    (S.subobjectLiftPullbackComplex B').ShortExact := by
  have := hS.epi_g
  have : Epi (pullback.snd S.g B'.arrow) := Abelian.epi_pullback_of_epi_f _ _
  exact { exact := exact_of_pseudo_exact _ fun p hp => exists_toSubobjectLiftPullback B' hS p hp }

theorem ShortExact.subobjectLiftComplex (hS : S.ShortExact) :
    (S.subobjectLiftComplex A' B').ShortExact := by
  have := hS.epi_g
  have : Epi (pullback.snd S.g B'.arrow) := Abelian.epi_pullback_of_epi_f _ _
  have : Epi (S.subobjectLiftQuotG A' B') :=
    epi_of_epi_fac (S.π_subobjectLiftQuotG A' B')
  have : Mono (S.subobjectLiftQuotF A' B') := by
    refine mono_of_zero_of_map_zero _ fun x hx => ?_
    obtain ⟨a, rfl⟩ := pseudo_surjective_of_epi (cokernel.π A'.arrow) x
    rw [← pcomp, π_subobjectLiftQuotF, pcomp] at hx
    obtain ⟨y, hy⟩ := pseudo_exact_of_exact
      (ShortComplex.exact_cokernel (A'.arrow ≫ S.toSubobjectLiftPullback B')) _ hx
    have hy' : S.toSubobjectLiftPullback B' (A'.arrow y) = S.toSubobjectLiftPullback B' a := by
      rw [← pcomp]; exact hy
    rw [← pseudo_injective_of_mono _ hy', ← pcomp, cokernel.condition,
      Pseudoelement.zero_apply]
  refine { exact := exact_of_pseudo_exact _ fun m hm => ?_ }
  obtain ⟨p, rfl⟩ := pseudo_surjective_of_epi
    (cokernel.π (A'.arrow ≫ S.toSubobjectLiftPullback B')) m
  change S.subobjectLiftQuotG A' B' _ = 0 at hm
  rw [← pcomp, π_subobjectLiftQuotG] at hm
  obtain ⟨a, rfl⟩ := exists_toSubobjectLiftPullback B' hS p hm
  exact ⟨cokernel.π A'.arrow a, by
    change S.subobjectLiftQuotF A' B' _ = _
    rw [← pcomp, π_subobjectLiftQuotF, pcomp]⟩

/-- **The class of the extension `0 → A / A' → p⁻¹(B') / A' → B' → 0` is `q_* j^* e`.** -/
theorem ShortExact.extClass_subobjectLiftComplex [HasExt.{w} C] (hS : S.ShortExact) :
    (hS.subobjectLiftComplex A' B').extClass =
      ((Ext.mk₀ B'.arrow).comp hS.extClass (zero_add 1)).comp
        (Ext.mk₀ (cokernel.π A'.arrow)) (add_zero 1) := by
  have h₁ := ShortExact.extClass_naturality (hS.subobjectLiftPullbackComplex B') hS
    { τ₁ := 𝟙 S.X₁, τ₂ := pullback.fst S.g B'.arrow, τ₃ := B'.arrow
      comm₁₂ := by simp
      comm₂₃ := pullback.condition }
  have h₂ := ShortExact.extClass_naturality (hS.subobjectLiftPullbackComplex B')
    (hS.subobjectLiftComplex A' B')
    { τ₁ := cokernel.π A'.arrow, τ₂ := cokernel.π _, τ₃ := 𝟙 (B' : C)
      comm₁₂ := by simp
      comm₂₃ := by simp }
  dsimp only at h₁ h₂
  rw [Ext.comp_mk₀_id] at h₁
  rw [Ext.mk₀_id_comp] at h₂
  rw [← h₂, h₁]

/-! ### Lifts and sections -/

section Lifts

variable {A'} {B'}

local notation "π" => cokernel.π (A'.arrow ≫ S.toSubobjectLiftPullback B')

/-- The sections of `p⁻¹(B') / A' → B'`. -/
private abbrev Sect (S : ShortComplex C) (A' : Subobject S.X₁) (B' : Subobject S.X₃) :=
  {s : (B' : C) ⟶ cokernel (A'.arrow ≫ S.toSubobjectLiftPullback B') //
    s ≫ S.subobjectLiftQuotG A' B' = 𝟙 _}

private instance (s : Sect S A' B') : Mono s.1 := mono_of_section s.2

/-- The lift of a section `s`: the inverse image in `p⁻¹(B')` of the image of `s`. -/
private noncomputable def liftOfSection (s : Sect S A' B') : Subobject S.X₂ :=
  Subobject.mk (pullback.fst π s.1 ≫ pullback.fst S.g B'.arrow)

omit [Mono S.f] in
private theorem pmem_liftOfSection (s : Sect S A' B') (e : Pseudoelement S.X₂) :
    PMem (liftOfSection s) e ↔
      ∃ p, pullback.fst S.g B'.arrow p = e ∧ ∃ b, s.1 b = π p := by
  rw [liftOfSection, pmem_mk]
  constructor
  · rintro ⟨v, rfl⟩
    exact ⟨pullback.fst π s.1 v, (pcomp _ _ _).symm, pullback.snd π s.1 v, by
      rw [← pcomp, ← pcomp, pullback.condition]⟩
  · rintro ⟨p, rfl, b, hb⟩
    obtain ⟨v, hv, -⟩ := pseudo_pullback hb.symm
    exact ⟨v, by rw [pcomp, hv]⟩

omit [Mono S.f] in
private theorem arrow_comp_π : A'.arrow ≫ S.toSubobjectLiftPullback B' ≫ π = 0 := by
  rw [← Category.assoc, cokernel.condition]

private theorem isSubobjectLift_liftOfSection (hS : S.ShortExact) (s : Sect S A' B') :
    S.IsSubobjectLift A' B' (liftOfSection s) := by
  have := (hS.subobjectLiftComplex A' B').mono_f
  have hmono : Mono (S.subobjectLiftQuotF A' B') := this
  constructor
  · refine ext_pmem fun e => ?_
    rw [pmem_inf, pmem_liftOfSection, pmem_mk, pmem_map]
    constructor
    · rintro ⟨⟨p, rfl, b, hb⟩, a, ha⟩
      have hp : S.toSubobjectLiftPullback B' a = p := pseudo_injective_of_mono
        (pullback.fst S.g B'.arrow) (by rw [← pcomp, toSubobjectLiftPullback_fst, ha])
      subst hp
      have hb0 : b = 0 := by
        rw [← pseudo_id_apply b, ← s.2, pcomp, hb, ← pcomp, ← pcomp,
          π_subobjectLiftQuotG, toSubobjectLiftPullback_snd, Pseudoelement.zero_apply]
      subst hb0
      rw [Pseudoelement.apply_zero] at hb
      have hqa : S.subobjectLiftQuotF A' B' (cokernel.π A'.arrow a) = 0 := by
        rw [← pcomp, π_subobjectLiftQuotF, pcomp, ← hb]
      have hqa' : cokernel.π A'.arrow a = 0 :=
        zero_of_map_zero _ (pseudo_injective_of_mono _) _ hqa
      obtain ⟨a', ha'⟩ := pseudo_exact_of_exact (ShortComplex.exact_cokernel A'.arrow) a hqa'
      exact ⟨a, ⟨a', ha'⟩, ha⟩
    · rintro ⟨y, ⟨a', rfl⟩, rfl⟩
      refine ⟨⟨S.toSubobjectLiftPullback B' (A'.arrow a'), by
        rw [← pcomp, toSubobjectLiftPullback_fst], 0, ?_⟩, A'.arrow a', rfl⟩
      rw [Pseudoelement.apply_zero, ← pcomp, ← pcomp, arrow_comp_π,
        Pseudoelement.zero_apply]
  · refine ext_pmem fun b => ?_
    rw [pmem_exists]
    constructor
    · rintro ⟨e, he, rfl⟩
      rw [pmem_liftOfSection] at he
      obtain ⟨p, rfl, -⟩ := he
      exact ⟨pullback.snd S.g B'.arrow p, by rw [← pcomp, ← pcomp, pullback.condition]⟩
    · rintro ⟨b', rfl⟩
      obtain ⟨p, hp⟩ := pseudo_surjective_of_epi π (s.1 b')
      refine ⟨pullback.fst S.g B'.arrow p, (pmem_liftOfSection s _).2 ⟨p, rfl, b', hp.symm⟩, ?_⟩
      have hsnd : pullback.snd S.g B'.arrow p = b' := by
        rw [← π_subobjectLiftQuotG, pcomp, hp, ← pcomp, s.2, pseudo_id_apply]
      rw [← pcomp, pullback.condition, pcomp, hsnd]

omit [Mono S.f] in
private theorem liftOfSection_injective :
    Function.Injective (liftOfSection (S := S) (A' := A') (B' := B')) := by
  rintro s t h
  let e := isoOfMkEqMk _ _ h
  have he : e.hom ≫ pullback.fst π t.1 = pullback.fst π s.1 := by
    rw [← cancel_mono (pullback.fst S.g B'.arrow), Category.assoc]
    exact ofMkLEMk_comp _
  have hsnd (r : Sect S A' B') :
      pullback.snd π r.1 = pullback.fst π r.1 ≫ π ≫ S.subobjectLiftQuotG A' B' := by
    rw [← Category.assoc, pullback.condition, Category.assoc, r.2, Category.comp_id]
  have h' : pullback.snd π s.1 = e.hom ≫ pullback.snd π t.1 := by
    rw [hsnd s, hsnd t, ← he, Category.assoc]
  have hst : pullback.snd π s.1 ≫ s.1 = pullback.snd π s.1 ≫ t.1 := by
    calc pullback.snd π s.1 ≫ s.1 = pullback.fst π s.1 ≫ π := pullback.condition.symm
      _ = e.hom ≫ pullback.fst π t.1 ≫ π := by rw [← he, Category.assoc]
      _ = e.hom ≫ pullback.snd π t.1 ≫ t.1 := by rw [pullback.condition]
      _ = pullback.snd π s.1 ≫ t.1 := by rw [h', Category.assoc]
  have : Epi (pullback.snd π s.1) := Abelian.epi_pullback_of_epi_f _ _
  exact Subtype.ext ((cancel_epi _).1 hst)

private theorem exists_liftOfSection (hS : S.ShortExact) {U : Subobject S.X₂}
    (hU : S.IsSubobjectLift A' B' U) : ∃ s, liftOfSection (S := S) (A' := A') (B' := B') s = U := by
  obtain ⟨hinf, himg⟩ := hU
  have hc : imageSubobject (U.arrow ≫ S.g) = B' := by rw [← exists_eq_imageSubobject]; exact himg
  let c : (U : C) ⟶ B' := factorThruImageSubobject (U.arrow ≫ S.g) ≫ (isoOfEq _ _ hc).hom
  have hcB : c ≫ B'.arrow = U.arrow ≫ S.g := by
    simp only [c, Category.assoc, isoOfEq_hom, ofLE_arrow, imageSubobject_arrow_comp]
  have : Epi c := by dsimp only [c]; infer_instance
  clear_value c
  let u : (U : C) ⟶ pullback S.g B'.arrow := pullback.lift U.arrow c hcB.symm
  have hu : u ≫ pullback.fst _ _ = U.arrow := pullback.lift_fst _ _ _
  -- the elements of `A'`, sent into `p⁻¹(B')`, come from `U`
  have hA' : ∀ a', ∃ w, u w = S.toSubobjectLiftPullback B' (A'.arrow a') := by
    intro a'
    have hmem : PMem ((Subobject.map S.f).obj A') (S.f (A'.arrow a')) :=
      (pmem_map _ _ _).2 ⟨A'.arrow a', ⟨a', rfl⟩, rfl⟩
    obtain ⟨w, hw⟩ := pmem_of_le (hinf ▸ _root_.inf_le_left) hmem
    exact ⟨w, pseudo_injective_of_mono (pullback.fst S.g B'.arrow) (by
      rw [← pcomp u (pullback.fst S.g B'.arrow), hu, hw,
        ← pcomp (S.toSubobjectLiftPullback B'), toSubobjectLiftPullback_fst])⟩
  have hw : kernel.ι c ≫ u ≫ π = 0 := zero_morphism_ext _ fun x => by
    have hcy : c (kernel.ι c x) = 0 := by
      rw [← pcomp, kernel.condition, Pseudoelement.zero_apply]
    have hg : S.g (U.arrow (kernel.ι c x)) = 0 := by
      rw [← pcomp, ← hcB, pcomp, hcy, Pseudoelement.apply_zero]
    obtain ⟨a, ha⟩ := pseudo_exact_of_exact hS.exact _ hg
    have hmem : PMem (U ⊓ Subobject.mk S.f) (U.arrow (kernel.ι c x)) :=
      (pmem_inf _ _ _).2 ⟨⟨_, rfl⟩, (pmem_mk _ _).2 ⟨a, ha⟩⟩
    rw [hinf, pmem_map] at hmem
    obtain ⟨_, ⟨a', rfl⟩, ha'⟩ := hmem
    have hux : u (kernel.ι c x) = S.toSubobjectLiftPullback B' (A'.arrow a') :=
      pseudo_injective_of_mono (pullback.fst S.g B'.arrow) (by
        rw [← pcomp u (pullback.fst S.g B'.arrow), hu,
          ← pcomp (S.toSubobjectLiftPullback B'), toSubobjectLiftPullback_fst, ha'])
    rw [pcomp, pcomp, hux, ← pcomp, ← pcomp, arrow_comp_π,
      Pseudoelement.zero_apply]
  let σ := epiDesc c (u ≫ π) hw
  have hσc : c ≫ σ = u ≫ π := comp_epiDesc _ _ _
  have hσ : σ ≫ S.subobjectLiftQuotG A' B' = 𝟙 _ := by
    rw [← cancel_epi c, ← Category.assoc, hσc, Category.assoc, π_subobjectLiftQuotG,
      pullback.lift_snd, Category.comp_id]
  refine ⟨⟨σ, hσ⟩, ext_pmem fun e => ?_⟩
  rw [pmem_liftOfSection]
  constructor
  · rintro ⟨p, rfl, b, hb⟩
    obtain ⟨x, rfl⟩ := pseudo_surjective_of_epi c b
    have h1 : π p = π (u x) := by rw [← hb, ← pcomp c σ, hσc, pcomp]
    obtain ⟨z, hz0, hz⟩ := sub_of_eq_image π p (u x) h1
    obtain ⟨a', ha'⟩ := pseudo_exact_of_exact
      (ShortComplex.exact_cokernel (A'.arrow ≫ S.toSubobjectLiftPullback B')) z hz0
    obtain ⟨w, hw⟩ := hA' a'
    have hz' : cokernel.π u z = 0 := by
      have : z = u w := by rw [hw, ← pcomp]; exact ha'.symm
      rw [this, ← pcomp, cokernel.condition, Pseudoelement.zero_apply]
    have hp : cokernel.π u p = 0 := by
      rw [← hz _ (cokernel.π u) (by rw [← pcomp, cokernel.condition, Pseudoelement.zero_apply]),
        hz']
    obtain ⟨w', hw'⟩ := pseudo_exact_of_exact (ShortComplex.exact_cokernel u) p hp
    refine ⟨w', ?_⟩
    change u w' = p at hw'
    rw [← hw', ← pcomp, hu]
  · rintro ⟨x, rfl⟩
    exact ⟨u x, by rw [← pcomp, hu], c x, by rw [← pcomp, hσc, pcomp]⟩

/-- **The lifts of `(A', B')` are in bijection with the sections of
`0 → A / A' → p⁻¹(B') / A' → B' → 0`**: a section `s` goes to the inverse image in `p⁻¹(B')` of
the image of `s`. -/
noncomputable def ShortExact.subobjectLiftEquiv (hS : S.ShortExact) :
    {s : (B' : C) ⟶ cokernel (A'.arrow ≫ S.toSubobjectLiftPullback B') //
      s ≫ S.subobjectLiftQuotG A' B' = 𝟙 _} ≃ {U // S.IsSubobjectLift A' B' U} :=
  Equiv.ofBijective (fun s => ⟨liftOfSection s, isSubobjectLift_liftOfSection hS s⟩)
    ⟨fun _ _ h => liftOfSection_injective (congrArg Subtype.val h),
      fun U => (exists_liftOfSection hS U.2).imp fun _ h => Subtype.ext h⟩

/-- **The lifts of `(A', B')` form a torsor under `Hom(B', A / A')`**: once one lift `U₀` is
fixed, the lifts are in bijection with `Hom(B', A / A')`, the lift of the section `s₀ + h ≫ f`
going to `h`, with `s₀` the section of `U₀`. -/
noncomputable def ShortExact.subobjectLiftEquivHom (hS : S.ShortExact)
    (U₀ : {U // S.IsSubobjectLift A' B' U}) :
    {U // S.IsSubobjectLift A' B' U} ≃ ((B' : C) ⟶ cokernel A'.arrow) :=
  (hS.subobjectLiftEquiv (A' := A') (B' := B')).symm.trans
    ((hS.subobjectLiftComplex A' B').sectionEquivHom ((hS.subobjectLiftEquiv).symm U₀))

variable [HasExt.{w} C]

/-- **A lift of `(A', B')` exists iff `q_* j^* e = 0` in `Ext¹(B', A / A')`.** -/
theorem ShortExact.exists_isSubobjectLift_iff (hS : S.ShortExact) :
    (∃ U, S.IsSubobjectLift A' B' U) ↔
      ((Ext.mk₀ B'.arrow).comp hS.extClass (zero_add 1)).comp
        (Ext.mk₀ (cokernel.π A'.arrow)) (add_zero 1) = 0 := by
  rw [← hS.extClass_subobjectLiftComplex A' B',
    ← (hS.subobjectLiftComplex A' B').exists_section_iff_extClass_eq_zero]
  constructor
  · rintro ⟨U, hU⟩
    exact ⟨_, ((hS.subobjectLiftEquiv).symm ⟨U, hU⟩).2⟩
  · rintro ⟨s, hs⟩
    exact ⟨_, ((hS.subobjectLiftEquiv) ⟨s, hs⟩).2⟩

/-- **There is exactly one lift of `(A', B')` iff `q_* j^* e = 0` and `Hom(B', A / A') = 0`.** -/
theorem ShortExact.existsUnique_isSubobjectLift_iff (hS : S.ShortExact) :
    (∃! U, S.IsSubobjectLift A' B' U) ↔
      ((Ext.mk₀ B'.arrow).comp hS.extClass (zero_add 1)).comp
        (Ext.mk₀ (cokernel.π A'.arrow)) (add_zero 1) = 0 ∧
      ∀ h : (B' : C) ⟶ cokernel A'.arrow, h = 0 := by
  constructor
  · rintro ⟨U, hU, huniq⟩
    refine ⟨(hS.exists_isSubobjectLift_iff (A' := A') (B' := B')).1 ⟨U, hU⟩, fun h => ?_⟩
    have : Subsingleton {U // S.IsSubobjectLift A' B' U} :=
      ⟨fun V W => Subtype.ext ((huniq _ V.2).trans (huniq _ W.2).symm)⟩
    have := (hS.subobjectLiftEquivHom ⟨U, hU⟩).symm.injective.subsingleton
    exact Subsingleton.elim _ _
  · rintro ⟨hext, hhom⟩
    obtain ⟨U, hU⟩ := (hS.exists_isSubobjectLift_iff (A' := A') (B' := B')).2 hext
    refine ⟨U, hU, fun V hV => ?_⟩
    exact congrArg Subtype.val ((hS.subobjectLiftEquivHom ⟨U, hU⟩).injective
      (a₁ := ⟨V, hV⟩) (a₂ := ⟨U, hU⟩) ((hhom _).trans (hhom _).symm))

end Lifts

end ShortComplex

end CategoryTheory
