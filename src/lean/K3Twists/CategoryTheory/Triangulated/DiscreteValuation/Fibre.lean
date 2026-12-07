/-
Copyright (c) 2026 Chris Dare. All rights reserved.
Released under the MIT license.
-/
import K3Twists.CategoryTheory.Triangulated.DiscreteValuation.ElementaryModification
import K3Twists.CategoryTheory.Triangulated.TStructure.AbelianSubcategory
import Mathlib.CategoryTheory.Triangulated.Functor
import Mathlib.Basic.Real.Basic

/-!
# Families over a discrete valuation ring with their two fibres

Let `R` be a discrete valuation ring with uniformizer `ϖ`, residue field `κ` and fraction field
`K`, and let `X_R` be a family over `Spec R` with closed fibre `i : X_κ → X_R`. This file extends
the setting `DVRFamilyHypotheses` (the derived category `D` of `X_R`, the pushforward `i_*`, the
uniformizer, the families `𝒫_R` of one phase and the objects `𝒫_κ` of that phase over `κ`) by the
two fibre functors and the standard facts on them which the proofs about elementary modifications
use:

* the closed fibre `Li^* : D ⥤ D_κ`, left adjoint to `i_*`, and the generic fibre
  `(-)_K : D ⥤ D_K`, all three functors triangulated;
* the **counit triangle** `Q[1] → Li^* i_* Q → Q → Q[2]` for `Q ∈ 𝒫_κ` (the object `Li^* i_* Q` is
  an extension of `Q` by `Q[1]`);
* the **cone of `ϖ`**: `E --ϖ--> E --η--> i_* E_κ → E[1]` is distinguished, `η` the unit;
* `ϖ` is zero on closed fibres, and acts on the generic fibre through a natural transformation
  of the identity of `D_K` (the scalar `ϖ ∈ K`); the generic fibre of `i_* Q` is zero;
* `𝒫_R` is defined by the closed fibre: `E ∈ 𝒫_R` if and only if `E_κ ∈ 𝒫_κ`;
* `𝒫_κ` is an abelian subcategory in the sense of Beilinson–Bernstein–Deligne whose short exact
  sequences are the triangles (`ObjectProperty.IsAbelianSubcategory`);
* **morphisms of families** (base change for `Hom` and `Hom¹`): `Hom(E, F)` has no `ϖ`-torsion,
  injects into `Hom(E_K, F_K)`, and every morphism `E_K → F_K`, or `E_K → F_K[1]`, becomes the
  generic fibre of a morphism after multiplication by a power of `ϖ`; `ϖ` is an invertible scalar
  over `K`, compatible with the shift;
* a **mass** on `𝒫_κ`, additive on short exact sequences and positive on nonzero objects.

## Main results

* `DVRFibreHypotheses.elementaryModification_mem`: **the elementary modification is a family.**
  If `V → E_κ --q--> Q` is a short exact sequence of `𝒫_κ` and `E' --s--> E --p--> i_* Q` a
  triangle, `p` adjoint to `q`, then `E' ∈ 𝒫_R`, `s_K` is an isomorphism, and there is a short
  exact sequence `Q → E'_κ → V` whose second morphism followed by `V → E_κ` is `s_κ`.
* `DVRFibreHypotheses.elementaryModification_t`: the unique `t : E → E'` with `t ≫ s = ϖ`
  satisfies `s ≫ t = ϖ`, and its cone is `i_* V`.

## Tags

discrete valuation ring, elementary modification, closed fibre, generic fibre, triangulated
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated

universe v₁ v₂ v₃ u₁ u₂ u₃

namespace CategoryTheory.Pretriangulated

variable {C : Type u₁} [Category.{v₁} C] [HasZeroObject C] [HasShift C ℤ] [Preadditive C]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]

omit [HasZeroObject C] [Pretriangulated C] in
/-- A morphism `X[1] → Y` vanishes if every morphism `X → Y[-1]` does. -/
theorem eq_zero_of_shift_one {X Y : C} (h : ∀ z : X ⟶ Y⟦(-1 : ℤ)⟧, z = 0)
    (y : X⟦(1 : ℤ)⟧ ⟶ Y) : y = 0 := by
  have h0 := h ((shiftFunctorCompIsoId C (1 : ℤ) (-1) (by norm_num)).inv.app X ≫ y⟦(-1 : ℤ)⟧')
  have : y⟦(-1 : ℤ)⟧' = 0 := by
    rw [← cancel_epi ((shiftFunctorCompIsoId C (1 : ℤ) (-1) (by norm_num)).inv.app X), h0,
      comp_zero]
  exact (shiftFunctor C (-1 : ℤ)).map_injective (by rw [this, Functor.map_zero])

/-- **Desuspending the third vertex.** A distinguished triangle `A --f--> B --g--> Y[1] → A[1]`
gives a distinguished triangle `Y --j--> A --f--> B → Y[1]`. -/
theorem exists_distTriang_of_shift_obj₃ {A B Y : C} {f : A ⟶ B} {g : B ⟶ Y⟦(1 : ℤ)⟧}
    {h : Y⟦(1 : ℤ)⟧ ⟶ A⟦(1 : ℤ)⟧} (hT : Triangle.mk f g h ∈ distTriang C) :
    ∃ (j : Y ⟶ A) (δ : B ⟶ Y⟦(1 : ℤ)⟧), Triangle.mk j f δ ∈ distTriang C := by
  obtain ⟨Z, j₀, δ₀, hZ⟩ := distinguished_cocone_triangle₁ f
  obtain ⟨e, -, -⟩ := exists_iso_of_arrow_iso _ _ (rot_of_distTriang _ hZ) hT (Iso.refl _)
  let ε : Z ≅ Y := (shiftFunctor C (1 : ℤ)).preimageIso (Triangle.π₃.mapIso e)
  refine ⟨ε.inv ≫ j₀, δ₀ ≫ ε.hom⟦(1 : ℤ)⟧', isomorphic_distinguished _ hZ _
    (Triangle.isoMk _ _ ε.symm (Iso.refl _) (Iso.refl _) (by simp) (by simp) ?_)⟩
  simp [← Functor.map_comp]

end CategoryTheory.Pretriangulated

namespace CategoryTheory.Triangulated

/-- The `n`-fold composite `f ≫ ⋯ ≫ f` of an endomorphism. -/
def iterComp {C : Type u₁} [Category.{v₁} C] {X : C} (f : X ⟶ X) : ℕ → (X ⟶ X)
  | 0 => 𝟙 X
  | n + 1 => f ≫ iterComp f n

variable (D : Type u₁) [Category.{v₁} D] [HasZeroObject D] [HasShift D ℤ] [Preadditive D]
  [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D]
  (Dκ : Type u₂) [Category.{v₂} Dκ] [HasZeroObject Dκ] [HasShift Dκ ℤ] [Preadditive Dκ]
  [∀ n : ℤ, (shiftFunctor Dκ n).Additive] [Pretriangulated Dκ]
  (DK : Type u₃) [Category.{v₃} DK] [HasZeroObject DK] [HasShift DK ℤ] [Preadditive DK]
  [∀ n : ℤ, (shiftFunctor DK n).Additive] [Pretriangulated DK]

/-- **Families over a discrete valuation ring with their two fibres.** `D`, `Dκ`, `DK` stand for
the derived categories of `X_R`, of the closed fibre `X_κ` and of the generic fibre `X_K`;
`iPull` is `Li^*`, `gen` the restriction to the generic fibre. The fields are the standard facts
listed in the module docstring. -/
structure DVRFibreHypotheses extends DVRFamilyHypotheses D Dκ where
  /-- The closed fibre `Li^*`. -/
  iPull : D ⥤ Dκ
  /-- The generic fibre `(-)_K`. -/
  gen : D ⥤ DK
  [iPull_commShift : iPull.CommShift ℤ]
  [iPull_isTriangulated : iPull.IsTriangulated]
  [iStar_commShift : iStar.CommShift ℤ]
  [iStar_isTriangulated : iStar.IsTriangulated]
  [gen_commShift : gen.CommShift ℤ]
  [gen_isTriangulated : gen.IsTriangulated]
  /-- The adjunction `Li^* ⊣ i_*`. -/
  adj : iPull ⊣ iStar
  /-- The objects of one phase over `κ` form an abelian subcategory whose short exact sequences
  are the triangles. -/
  [Pκ_isAbelianSubcategory : Pκ.IsAbelianSubcategory]
  /-- A family lies in `𝒫_R` exactly when its closed fibre lies in `𝒫_κ`. -/
  PR_iff : ∀ E : D, PR E ↔ Pκ (iPull.obj E)
  /-- The counit triangle `Q[1] → Li^* i_* Q → Q → Q[2]`. -/
  exists_counit_distTriang : ∀ Q : Dκ, Pκ Q → ∃ (a : Q⟦(1 : ℤ)⟧ ⟶ iPull.obj (iStar.obj Q))
    (b : Q ⟶ Q⟦(1 : ℤ)⟧⟦(1 : ℤ)⟧), Triangle.mk a (adj.counit.app Q) b ∈ distTriang Dκ
  /-- The cone of `ϖ` on `E` is `i_* E_κ`, through the unit. -/
  exists_ϖ_distTriang : ∀ E : D, ∃ δ : iStar.obj (iPull.obj E) ⟶ E⟦(1 : ℤ)⟧,
    Triangle.mk (ϖ.app E) (adj.unit.app E) δ ∈ distTriang D
  /-- `ϖ` is zero on closed fibres. -/
  iPull_map_ϖ : ∀ E : D, iPull.map (ϖ.app E) = 0
  /-- The scalar `ϖ` over `K`. -/
  ϖK : 𝟭 DK ⟶ 𝟭 DK
  /-- `ϖ` is invertible over `K`. -/
  isIso_ϖK_app : ∀ X : DK, IsIso (ϖK.app X)
  /-- The scalar `ϖ` commutes with the shift. -/
  shift_map_ϖK : ∀ X : DK, (ϖK.app X)⟦(1 : ℤ)⟧' = ϖK.app (X⟦(1 : ℤ)⟧)
  /-- `ϖ` acts on generic fibres as the scalar `ϖ`. -/
  gen_map_ϖ : ∀ E : D, gen.map (ϖ.app E) = ϖK.app (gen.obj E)
  /-- The generic fibre of an object supported on the closed fibre is zero. -/
  isZero_gen_iStar : ∀ Q : Dκ, IsZero (gen.obj (iStar.obj Q))
  /-- `Hom(E, F)` has no `ϖ`-torsion. -/
  eq_zero_of_ϖ_comp : ∀ ⦃E F : D⦄, PR E → PR F → ∀ h : E ⟶ F, ϖ.app E ≫ h = 0 → h = 0
  /-- `Hom(E, F) → Hom(E_K, F_K)` is injective. -/
  gen_map_injective : ∀ ⦃E F : D⦄, PR E → PR F →
    Function.Injective (fun h : E ⟶ F => gen.map h)
  /-- `Hom(E, F) ⊗_R K = Hom(E_K, F_K)`: every morphism of generic fibres is, up to a power of
  `ϖ`, the generic fibre of a morphism. -/
  exists_gen_map_eq : ∀ ⦃E F : D⦄, PR E → PR F → ∀ ψ : gen.obj E ⟶ gen.obj F,
    ∃ (a : ℕ) (f : E ⟶ F), gen.map f = iterComp (ϖK.app (gen.obj E)) a ≫ ψ
  /-- `Hom(E, F[1]) ⊗_R K = Hom(E_K, F_K[1])`: every extension of generic fibres is, up to a
  power of `ϖ`, the generic fibre of an extension. -/
  exists_gen_map_shift_eq : ∀ ⦃E F : D⦄, PR E → PR F → ∀ ψ : gen.obj E ⟶ (gen.obj F)⟦(1 : ℤ)⟧,
    ∃ (a : ℕ) (f : E ⟶ F⟦(1 : ℤ)⟧), gen.map f ≫ (gen.commShiftIso (1 : ℤ)).hom.app F =
      iterComp (ϖK.app (gen.obj E)) a ≫ ψ
  /-- A mass on `𝒫_κ`. -/
  massκ : Dκ → ℝ
  /-- The mass is additive on short exact sequences. -/
  mass_add : ∀ ⦃X₁ X₂ X₃ : Dκ⦄ (f : X₁ ⟶ X₂) (g : X₂ ⟶ X₃) (h : X₃ ⟶ X₁⟦(1 : ℤ)⟧),
    Triangle.mk f g h ∈ distTriang Dκ → Pκ X₁ → Pκ X₂ → Pκ X₃ →
    (massκ X₂ : ℝ) = massκ X₁ + massκ X₃
  /-- The mass is positive on nonzero objects. -/
  mass_pos : ∀ Q : Dκ, Pκ Q → ¬ IsZero Q → 0 < massκ Q

namespace DVRFibreHypotheses

variable {D Dκ DK} (H : DVRFibreHypotheses D Dκ DK)

attribute [instance] iPull_commShift iPull_isTriangulated iStar_commShift iStar_isTriangulated
  gen_commShift gen_isTriangulated Pκ_isAbelianSubcategory

/-- A short exact sequence of `𝒫_κ`, as a distinguished triangle with vertices in `𝒫_κ`. -/
def IsShortExact {X₁ X₂ X₃ : Dκ} (f : X₁ ⟶ X₂) (g : X₂ ⟶ X₃) : Prop :=
  H.Pκ X₁ ∧ H.Pκ X₂ ∧ H.Pκ X₃ ∧ ∃ δ : X₃ ⟶ X₁⟦(1 : ℤ)⟧, Triangle.mk f g δ ∈ distTriang Dκ

/-- The morphism `E → i_* Q` adjoint to `q : E_κ → Q`. -/
abbrev adjoint {E : D} {Q : Dκ} (q : H.iPull.obj E ⟶ Q) : E ⟶ H.iStar.obj Q :=
  H.adj.homEquiv _ _ q

theorem adjoint_eq {E : D} {Q : Dκ} (q : H.iPull.obj E ⟶ Q) :
    H.adjoint q = H.adj.unit.app E ≫ H.iStar.map q :=
  H.adj.homEquiv_unit E Q q

theorem iPull_map_adjoint_comp_counit {E : D} {Q : Dκ} (q : H.iPull.obj E ⟶ Q) :
    H.iPull.map (H.adjoint q) ≫ H.adj.counit.app Q = q := by
  have h := H.adj.homEquiv_counit E Q (H.adjoint q)
  rw [Equiv.symm_apply_apply] at h
  exact h.symm

/-- Two morphisms `i_* E_κ → X` which agree on `E` (through the unit) are equal, if every
morphism `E → X[-1]` vanishes. -/
theorem eq_of_unit_comp_eq {E : D} {X : D} (h0 : ∀ z : E ⟶ X⟦(-1 : ℤ)⟧, z = 0)
    {a b : H.iStar.obj (H.iPull.obj E) ⟶ X} (hab : H.adj.unit.app E ≫ a = H.adj.unit.app E ≫ b) :
    a = b := by
  obtain ⟨δ, hδ⟩ := H.exists_ϖ_distTriang E
  obtain ⟨y, hy⟩ := Triangle.yoneda_exact₃ _ hδ (a - b)
    (by dsimp; rw [Preadditive.comp_sub, hab, sub_self])
  rw [← sub_eq_zero, hy, eq_zero_of_shift_one h0 y, comp_zero]

/-- A morphism `X → F` which vanishes after the unit `F → i_* F_κ` is divisible by `ϖ`. -/
theorem exists_eq_comp_ϖ {X F : D} (f : X ⟶ F) (hf : f ≫ H.adj.unit.app F = 0) :
    ∃ g : X ⟶ F, f = g ≫ H.ϖ.app F := by
  obtain ⟨δ, hδ⟩ := H.exists_ϖ_distTriang F
  exact Triangle.coyoneda_exact₂ _ hδ f hf

/-- Composition with `ϖ` on the right is injective on morphisms of families. -/
theorem eq_of_comp_ϖ_eq {E F : D} (hE : H.PR E) (hF : H.PR F) {f g : E ⟶ F}
    (h : f ≫ H.ϖ.app F = g ≫ H.ϖ.app F) : f = g := by
  have hn : ∀ x : E ⟶ F, x ≫ H.ϖ.app F = H.ϖ.app E ≫ x := fun x => by
    simpa using H.ϖ.naturality x
  rw [← sub_eq_zero]
  refine H.eq_zero_of_ϖ_comp hE hF _ ?_
  rw [Preadditive.comp_sub, ← hn, ← hn, h, sub_self]

/-- `Hom(E, i_* Q[n]) = 0` for `n < 0`, from the adjunction. -/
theorem hom_iStar_shift_eq_zero' {E : D} {Q : Dκ} (hE : H.PR E) (hQ : H.Pκ Q) (n : ℤ)
    (hn : n < 0) (f : E ⟶ (H.iStar.obj Q)⟦n⟧) : f = 0 :=
  H.hom_iStar_shift_eq_zero hE hQ n hn f

section Modification

variable [IsTriangulated Dκ]

variable {E E' : D} {V Q : Dκ} {ι : V ⟶ H.iPull.obj E} {q : H.iPull.obj E ⟶ Q}
  {s : E' ⟶ E} {δ : H.iStar.obj Q ⟶ E'⟦(1 : ℤ)⟧}

/-- **The elementary modification is a family** (part (a)). Let
`V --ι--> E_κ --q--> Q` be a short exact sequence of `𝒫_κ`, and let `E' --s--> E --p--> i_* Q` be a
triangle with `p` adjoint to `q`. Then `E' ∈ 𝒫_R`, `s_K` is an isomorphism, and there is a short
exact sequence `Q --j--> E'_κ --π--> V` of `𝒫_κ` with `π ≫ ι = s_κ`. -/
theorem elementaryModification_mem (hq : H.IsShortExact ι q)
    (hT : Triangle.mk s (H.adjoint q) δ ∈ distTriang D) :
    H.PR E' ∧ IsIso (H.gen.map s) ∧
      ∃ (j : Q ⟶ H.iPull.obj E') (π : H.iPull.obj E' ⟶ V),
        H.IsShortExact j π ∧ π ≫ ι = H.iPull.map s := by
  obtain ⟨hV, -, hQ, δ₀, hT₀⟩ := hq
  obtain ⟨a, b, hab⟩ := H.exists_counit_distTriang Q hQ
  have hκ := H.iPull.map_distinguished _ hT
  have comm : H.iPull.map (H.adjoint q) ≫ H.adj.counit.app Q = q :=
    H.iPull_map_adjoint_comp_counit q
  let O := Triangulated.someOctahedron' comm hκ hab hT₀
  obtain ⟨j, δ', hj⟩ := exists_distTriang_of_shift_obj₃ O.mem
  have hQ1 : H.Pκ (Q⟦(1 : ℤ)⟧⟦(-1 : ℤ)⟧) :=
    H.Pκ.prop_of_iso ((shiftFunctorCompIsoId Dκ (1 : ℤ) (-1) (by norm_num)).symm.app Q) hQ
  have hE'κ : H.Pκ (H.iPull.obj E') := H.Pκ.ext_of_isTriangulatedClosed₂ _ hj hQ hV
  refine ⟨(H.PR_iff E').2 hE'κ, ?_, j, O.m₁, ⟨hQ, hE'κ, hV, δ', hj⟩, O.comm₁⟩
  exact (Triangle.isZero₃_iff_isIso₁ _ (H.gen.map_distinguished _ hT)).1
    (H.isZero_gen_iStar Q)

omit [IsTriangulated Dκ] in
/-- The closed fibre of `E` lies in `𝒫_κ` when it is the middle of a short exact sequence. -/
theorem mem_of_isShortExact (hq : H.IsShortExact ι q) : H.PR E :=
  (H.PR_iff E).2 hq.2.1

/-- **The morphism `t`** (part (b)). Under the hypotheses of `elementaryModification_mem`, there is
a unique `t : E → E'` with `t ≫ s = ϖ`; it satisfies `s ≫ t = ϖ`, and every cone of `t` is
isomorphic to `i_* V`. -/
theorem elementaryModification_t [IsTriangulated D] (hq : H.IsShortExact ι q)
    (hT : Triangle.mk s (H.adjoint q) δ ∈ distTriang D) :
    ∃! t : E ⟶ E', t ≫ s = H.ϖ.app E ∧ s ≫ t = H.ϖ.app E' ∧
      ∀ ⦃C : D⦄ (v : E' ⟶ C) (w : C ⟶ E⟦(1 : ℤ)⟧), Triangle.mk t v w ∈ distTriang D →
        Nonempty (C ≅ H.iStar.obj V) := by
  have hE := H.mem_of_isShortExact hq
  have hq' := hq
  obtain ⟨hV, -, hQ, δ₀, hT₀⟩ := hq'
  have hE' := (H.elementaryModification_mem hq hT).1
  obtain ⟨t, ht, ht'⟩ := H.existsUnique_comp_eq_ϖ hT hE hQ
  refine ⟨t, ⟨ht, H.comp_eq_ϖ_of_comp_eq_ϖ hT hE' hQ ht, fun C v w hC => ?_⟩,
    fun t' h' => ht' t' h'.1⟩
  obtain ⟨δϖ, hϖ⟩ := H.exists_ϖ_distTriang E
  let O := Triangulated.someOctahedron ht hC hT hϖ
  have hm₃ : O.m₃ = H.iStar.map q :=
    H.eq_of_unit_comp_eq (H.hom_iStar_shift_eq_zero hE hQ (-1) (by norm_num))
      (by rw [O.comm₃, adjoint_eq])
  have hS := H.iStar.map_distinguished _ hT₀
  obtain ⟨e, -, -⟩ := exists_iso_of_arrow_iso _ _ (rot_of_distTriang _ O.mem)
    (rot_of_distTriang _ hS) (Arrow.isoMk (Iso.refl _) (Iso.refl _) (by
      dsimp; rw [hm₃]; exact (Category.id_comp _).trans (Category.comp_id _).symm))
  exact ⟨(shiftFunctor D (1 : ℤ)).preimageIso (Triangle.π₃.mapIso e)⟩

/-- **The elementary modification is unique** (part (c)): two triangles `E'ᵢ --sᵢ--> E --p--> i_* Q`
give isomorphic `E'₁ ≅ E'₂` over `E`, by a unique isomorphism. -/
theorem elementaryModification_unique (hq : H.IsShortExact ι q) {E'₂ : D} {s₂ : E'₂ ⟶ E}
    {δ₂ : H.iStar.obj Q ⟶ E'₂⟦(1 : ℤ)⟧} (hT : Triangle.mk s (H.adjoint q) δ ∈ distTriang D)
    (hT₂ : Triangle.mk s₂ (H.adjoint q) δ₂ ∈ distTriang D) :
    ∃ e : E' ≅ E'₂, e.hom ≫ s₂ = s ∧ ∀ f : E' ⟶ E'₂, f ≫ s₂ = s → f = e.hom :=
  H.existsUnique_iso_of_cocone hT hT₂ (H.elementaryModification_mem hq hT).1
    (H.elementaryModification_mem hq hT₂).1 hq.2.2.1

end Modification

end DVRFibreHypotheses

end CategoryTheory.Triangulated
