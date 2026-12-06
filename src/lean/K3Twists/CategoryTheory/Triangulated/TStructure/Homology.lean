/-
Copyright (c) 2026 Chris Dare. All rights reserved.
Released under the MIT license.
-/
import K3Twists.CategoryTheory.Triangulated.TStructure.HeartAbelian
import Mathlib.CategoryTheory.Abelian.Exact
import Mathlib.CategoryTheory.Preadditive.Yoneda.Basic
import Mathlib.CategoryTheory.Triangulated.HomologicalFunctor
import Mathlib.CategoryTheory.Triangulated.TStructure.TruncLEGT
import Mathlib.CategoryTheory.Triangulated.Yoneda

/-!
# The cohomology functor `H⁰` of a t-structure is homological

Let `t` be a t-structure on a triangulated category `C` and `H` a heart of `t`
(`TStructure.Heart`), abelian by `TStructure.heartAbelian'`. The cohomology functor
`H⁰ = τ_{≤0} τ_{≥0} : C ⥤ H` (`TStructure.homology₀`) is homological: it sends every
distinguished triangle `X → Y → Z → X⟦1⟧` to an exact sequence `H⁰ X → H⁰ Y → H⁰ Z`
(`TStructure.isHomological_homology₀`; Beilinson–Bernstein–Deligne, *Faisceaux pervers*,
Théorème 1.3.6). With Mathlib's shift sequences, `Hⁿ X = H⁰ (X⟦n⟧)` and the long exact sequence
of a triangle are then `Functor.shift` and `Functor.homologySequence_exact₁`,
`Functor.homologySequence_exact₂`, `Functor.homologySequence_exact₃`.

The proof follows Beilinson–Bernstein–Deligne in three steps, on the full subcategory of heart
objects:

* on a triangle with all three vertices `≤ 0`, `H⁰ = τ_{≥0}` is a left adjoint to the inclusion of
  the heart into `C^{≤0}`, so `H⁰` sends the second morphism to a cokernel;
* an octahedron on `X → τ_{≤0} Y → Y` reduces a triangle with `X ≤ 0` to that case;
* an octahedron on the truncation `τ_{<1} X → X → τ_{≥1} X` reduces any triangle to one with
  first vertex `≤ 0`, with isomorphisms on the first two terms of the image sequence and a
  monomorphism on the third.

The statement on any heart `H` follows through the equivalence between `H` and the full
subcategory of heart objects.

## Main definitions

* `TStructure.homology₀`: the functor `H⁰ : C ⥤ H`.
* `TStructure.homology₀CompιHeartIso`: `H⁰ X ≅ τ_{≤0} τ_{≥0} X` in `C`.

## Main results

* `TStructure.isHomological_homology₀`: `H⁰` is homological.

Mathlib has the truncation functors and the heart of a t-structure, but no cohomology functor
`H⁰`; this file is written so that it can move next to `Mathlib/CategoryTheory/Triangulated/
TStructure/Heart.lean`. The proof is adapted from derived-alg-geo-lean (MIT).

## Tags

t-structure, heart, cohomology, homological functor, triangulated category

-/

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

noncomputable section

open CategoryTheory Limits Pretriangulated
open scoped ZeroObject

universe v' u' v u

namespace CategoryTheory.Triangulated.TStructure

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasZeroObject C] [HasShift C ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]

section Truncations

variable (t : TStructure C)

@[reassoc]
private theorem truncGE_map_comp_descTruncGE
    {X Y Z : C} (g : X ⟶ Y) (f : Y ⟶ Z) (n : ℤ) [t.IsGE Z n] :
    (t.truncGE n).map g ≫ t.descTruncGE f n = t.descTruncGE (g ≫ f) n := by
  apply t.from_truncGE_obj_ext
  rw [← Category.assoc, t.truncGEπ_naturality]
  calc
    (g ≫ (t.truncGEπ n).app Y) ≫ t.descTruncGE f n = g ≫ f := by
      simp [Category.assoc]
    _ = (t.truncGEπ n).app X ≫ t.descTruncGE (g ≫ f) n :=
      (t.π_descTruncGE (f := g ≫ f) (n := n)).symm

/-- The octahedron of a truncation triangle `τ<a X₁ → X₁ → τ≥a X₁` and a distinguished triangle
`X₁ → X₂ → X₃`, with its commutativities. -/
private theorem exists_truncLT_octahedral_split [IsTriangulated C]
    {X₁ X₂ X₃ : C} {f : X₁ ⟶ X₂} {g : X₂ ⟶ X₃} {δ : X₃ ⟶ X₁⟦(1 : ℤ)⟧}
    (hT : Triangle.mk f g δ ∈ distTriang C) (a : ℤ) :
    ∃ (Z : C) (v : X₂ ⟶ Z) (w : Z ⟶ ((t.truncLT a).obj X₁)⟦(1 : ℤ)⟧)
      (m₁ : (t.truncGE a).obj X₁ ⟶ Z) (m₃ : Z ⟶ X₃),
      Triangle.mk ((t.truncLTι a).app X₁ ≫ f) v w ∈ distTriang C ∧
      Triangle.mk m₁ m₃
        (δ ≫ (shiftFunctor C (1 : ℤ)).map ((t.truncGEπ a).app X₁)) ∈ distTriang C ∧
      (t.truncGEπ a).app X₁ ≫ m₁ = f ≫ v ∧
      m₁ ≫ w = (t.truncGEδLT a).app X₁ ∧
      v ≫ m₃ = g := by
  obtain ⟨Z, v, w, hCone⟩ := distinguished_cocone_triangle ((t.truncLTι a).app X₁ ≫ f)
  let oct := Triangulated.someOctahedron rfl
    (t.triangleLTGE_distinguished a X₁) hT hCone
  exact ⟨Z, v, w, oct.m₁, oct.m₃, hCone, by simpa using oct.mem,
    oct.comm₁, oct.comm₂, oct.comm₃⟩

end Truncations

omit [HasShift C ℤ] [HasZeroObject C] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] in
private theorem isZero_of_obj_isZero {P : ObjectProperty C} {X : P.FullSubcategory}
    (hX : IsZero X.obj) : IsZero X :=
  (IsZero.iff_id_eq_zero X).2 (P.ι.map_injective (by
    rw [Functor.map_id, Functor.map_zero]
    exact hX.eq_of_src _ _))

/-! ### The normal form `τ≤0 (τ≥0 X)` on the full subcategory of heart objects -/

section FullSubcategory

variable [IsTriangulated C]

attribute [local instance] heartFullSubcategoryAbelian'


/-- Degree-zero cohomology in the normal form `τ≤0(τ≥0 X)`. -/
private noncomputable def h0Obj (t : TStructure C) (X : C) :
    t.heart.FullSubcategory :=
  ⟨(t.truncLEGE 0 0).obj X, by
    rw [t.mem_heart_iff]
    constructor
    · exact show t.IsLE ((t.truncLE 0).obj ((t.truncGE 0).obj X)) 0 by infer_instance
    · let : t.IsGE ((t.truncGE 0).obj X) 0 := by infer_instance
      exact show t.IsGE ((t.truncLE 0).obj ((t.truncGE 0).obj X)) 0 by infer_instance⟩

/-- The alternative degree-zero normal form as a functor. -/
private noncomputable def h0Functor (t : TStructure C) :
    C ⥤ t.heart.FullSubcategory where
  obj := h0Obj t
  map {X Y} f := ObjectProperty.homMk ((t.truncLEGE 0 0).map f)
  map_id X := by
    ext
    simp [h0Obj, TStructure.truncLEGE]
  map_comp f g := by
    ext
    simp [h0Obj, TStructure.truncLEGE]

private instance h0Functor_additive (t : TStructure C) :
    Functor.Additive (h0Functor t) where
  map_add := by
    intro X Y f g
    ext
    change (t.truncLE 0).map ((t.truncGE 0).map (f + g)) =
      (t.truncLE 0).map ((t.truncGE 0).map f) +
        (t.truncLE 0).map ((t.truncGE 0).map g)
    simp [Functor.map_add]


/-! ## Exactness on nonpositive triangles -/

/-- For a nonpositive object, the defining inclusion of the alternative
degree-zero normal form into `τ≥0 X` is an isomorphism. -/
private noncomputable def h0ObjObjIsoTruncGEOfIsLE
    (t : TStructure C) (X : C) [t.IsLE X 0] :
    (h0Obj t X).obj ≅ (t.truncGE 0).obj X := by
  have hLE : t.IsLE ((t.truncGE 0).obj X) 0 := by infer_instance
  exact @asIso _ _ _ _ ((t.truncLEι 0).app ((t.truncGE 0).obj X))
    ((t.isLE_iff_isIso_truncLEι_app 0 ((t.truncGE 0).obj X)).mp hLE)

/-- Read a morphism from alternative `H⁰` to a heart object as an ambient
morphism from a nonpositive object. -/
private noncomputable def fromH0ObjHomOfIsLE
    (t : TStructure C) {X : C} [t.IsLE X 0]
    (E : t.heart.FullSubcategory) (f : h0Obj t X ⟶ E) :
    X ⟶ E.obj :=
  (t.truncGEπ 0).app X ≫
    (h0ObjObjIsoTruncGEOfIsLE t X).inv ≫ f.hom

/-- Construct a morphism from alternative `H⁰` to a heart object from an
ambient morphism whose source is nonpositive. -/
private noncomputable def toH0ObjHomOfIsLE
    (t : TStructure C) {X : C} [t.IsLE X 0]
    (E : t.heart.FullSubcategory) (f : X ⟶ E.obj) :
    h0Obj t X ⟶ E :=
  letI : t.IsGE E.obj 0 := (t.mem_heart_iff E.obj).mp E.property |>.2
  ObjectProperty.homMk
    ((h0ObjObjIsoTruncGEOfIsLE t X).hom ≫
      t.descTruncGE f 0)

@[simp]
private theorem fromH0ObjHomOfIsLE_toH0ObjHomOfIsLE
    (t : TStructure C) {X : C} [t.IsLE X 0]
    (E : t.heart.FullSubcategory) (f : X ⟶ E.obj) :
    fromH0ObjHomOfIsLE t E
      (toH0ObjHomOfIsLE t E f) = f := by
  let : t.IsGE E.obj 0 := (t.mem_heart_iff E.obj).mp E.property |>.2
  simp only [fromH0ObjHomOfIsLE,
    toH0ObjHomOfIsLE, ObjectProperty.homMk_hom,
    Iso.inv_hom_id_assoc]
  exact t.π_descTruncGE f 0

@[simp]
private theorem toH0ObjHomOfIsLE_fromH0ObjHomOfIsLE
    (t : TStructure C) {X : C} [t.IsLE X 0]
    (E : t.heart.FullSubcategory) (f : h0Obj t X ⟶ E) :
    toH0ObjHomOfIsLE t E
      (fromH0ObjHomOfIsLE t E f) = f := by
  let : t.IsGE E.obj 0 := (t.mem_heart_iff E.obj).mp E.property |>.2
  apply ObjectProperty.hom_ext
  change
    (h0ObjObjIsoTruncGEOfIsLE t X).hom ≫
        t.descTruncGE
          ((t.truncGEπ 0).app X ≫
            (h0ObjObjIsoTruncGEOfIsLE t X).inv ≫ f.hom) 0 =
      f.hom
  calc
    _ = (h0ObjObjIsoTruncGEOfIsLE t X).hom ≫
        ((h0ObjObjIsoTruncGEOfIsLE t X).inv ≫ f.hom) := by
      congr 1
      apply t.from_truncGE_obj_ext
      rw [t.π_descTruncGE]
      rfl
    _ = f.hom := by simp

@[simp]
private theorem fromH0ObjHomOfIsLE_zero
    (t : TStructure C) {X : C} [t.IsLE X 0]
    (E : t.heart.FullSubcategory) :
    fromH0ObjHomOfIsLE t E
      (0 : h0Obj t X ⟶ E) = 0 := by
  simp [fromH0ObjHomOfIsLE]

@[reassoc]
private theorem toH0ObjHomOfIsLE_comp
    (t : TStructure C) {X Y : C} [t.IsLE X 0] [t.IsLE Y 0]
    (E : t.heart.FullSubcategory) (f : X ⟶ Y) (g : Y ⟶ E.obj) :
    toH0ObjHomOfIsLE t E (f ≫ g) =
      (h0Functor t).map f ≫
        toH0ObjHomOfIsLE t E g := by
  let : t.IsGE E.obj 0 := (t.mem_heart_iff E.obj).mp E.property |>.2
  apply ObjectProperty.hom_ext
  change
    (h0ObjObjIsoTruncGEOfIsLE t X).hom ≫
        t.descTruncGE (f ≫ g) 0 =
      (t.truncLE 0).map ((t.truncGE 0).map f) ≫
        (h0ObjObjIsoTruncGEOfIsLE t Y).hom ≫
          t.descTruncGE g 0
  rw [← truncGE_map_comp_descTruncGE t f g 0]
  simp [h0ObjObjIsoTruncGEOfIsLE]

@[reassoc]
private theorem fromH0ObjHomOfIsLE_naturality
    (t : TStructure C) {X Y : C} [t.IsLE X 0] [t.IsLE Y 0]
    (E : t.heart.FullSubcategory) (f : X ⟶ Y)
    (g : h0Obj t Y ⟶ E) :
    fromH0ObjHomOfIsLE t E
        ((h0Functor t).map f ≫ g) =
      f ≫ fromH0ObjHomOfIsLE t E g := by
  have hEq := toH0ObjHomOfIsLE_comp t E f
    (fromH0ObjHomOfIsLE t E g)
  rw [toH0ObjHomOfIsLE_fromH0ObjHomOfIsLE] at hEq
  have hEq' := congrArg (fromH0ObjHomOfIsLE t E) hEq
  simpa using hEq'.symm

/-- Alternative `H⁰` sends a distinguished triangle contained in `D^{≤0}`
to an exact short complex. -/
private theorem h0Functor_map_distinguished_exact_of_isLE
    (t : TStructure C) (T : Triangle C) (hT : T ∈ distTriang C)
    [t.IsLE T.obj₁ 0] [t.IsLE T.obj₂ 0] [t.IsLE T.obj₃ 0] :
    ((shortComplexOfDistTriangle T hT).map
      (h0Functor t)).Exact := by
  let S := (shortComplexOfDistTriangle T hT).map
    (h0Functor t)
  apply ShortComplex.exact_of_g_is_cokernel
  have kernel_condition {E : t.heart.FullSubcategory}
      (k : S.X₂ ⟶ E) (hk : S.f ≫ k = 0) :
      T.mor₁ ≫ fromH0ObjHomOfIsLE t (X := T.obj₂) E k = 0 := by
    have hk₀ : (h0Functor t).map T.mor₁ ≫ k = 0 := by
      simpa [S] using hk
    have hnat := fromH0ObjHomOfIsLE_naturality t
      (X := T.obj₁) (Y := T.obj₂) E T.mor₁ k
    calc
      T.mor₁ ≫ fromH0ObjHomOfIsLE t (X := T.obj₂) E k =
          fromH0ObjHomOfIsLE t (X := T.obj₁) E
            ((h0Functor t).map T.mor₁ ≫ k) := hnat.symm
      _ = fromH0ObjHomOfIsLE t (X := T.obj₁) E 0 :=
        congrArg (fun q : h0Obj t T.obj₁ ⟶ E =>
          fromH0ObjHomOfIsLE t (X := T.obj₁) E q) hk₀
      _ = 0 := fromH0ObjHomOfIsLE_zero t (X := T.obj₁) E
  let desc : ∀ {E : t.heart.FullSubcategory} (k : S.X₂ ⟶ E)
      (hk : S.f ≫ k = 0), S.X₃ ⟶ E :=
    fun {E} k hk => toH0ObjHomOfIsLE t (X := T.obj₃) E
      ((T.yoneda_exact₂ hT
        (fromH0ObjHomOfIsLE t (X := T.obj₂) E k)
        (kernel_condition k hk)).choose)
  refine CokernelCofork.IsColimit.ofπ S.g S.zero desc ?_ ?_
  · intro E k hk
    let k' := fromH0ObjHomOfIsLE t (X := T.obj₂) E k
    let l' := (T.yoneda_exact₂ hT k' (kernel_condition k hk)).choose
    have hl' := (T.yoneda_exact₂ hT k' (kernel_condition k hk)).choose_spec
    have hfac :
        fromH0ObjHomOfIsLE t (X := T.obj₂) E (S.g ≫ desc k hk) =
          fromH0ObjHomOfIsLE t (X := T.obj₂) E k := by
      rw [show desc k hk =
        toH0ObjHomOfIsLE t (X := T.obj₃) E l' by rfl]
      rw [show S.g = (h0Functor t).map T.mor₂ by rfl]
      have hnat := fromH0ObjHomOfIsLE_naturality t
        (X := T.obj₂) (Y := T.obj₃) E T.mor₂
        (toH0ObjHomOfIsLE t (X := T.obj₃) E l')
      calc
        _ = T.mor₂ ≫ fromH0ObjHomOfIsLE t (X := T.obj₃) E
              (toH0ObjHomOfIsLE t (X := T.obj₃) E l') := hnat
        _ = T.mor₂ ≫ l' := by
          rw [fromH0ObjHomOfIsLE_toH0ObjHomOfIsLE]
        _ = fromH0ObjHomOfIsLE t (X := T.obj₂) E k := by
          simpa [k', l'] using hl'.symm
    have hfac' := congrArg
      (toH0ObjHomOfIsLE t (X := T.obj₂) E) hfac
    simpa using hfac'
  · intro E k hk m hm
    let k' := fromH0ObjHomOfIsLE t (X := T.obj₂) E k
    let l' := (T.yoneda_exact₂ hT k' (kernel_condition k hk)).choose
    have hm₀ : (h0Functor t).map T.mor₂ ≫ m = k := by
      simpa [S] using hm
    have hm' := congrArg
      (fromH0ObjHomOfIsLE t (X := T.obj₂) E) hm₀
    have hm'' :
        T.mor₂ ≫ fromH0ObjHomOfIsLE t (X := T.obj₃) E m = k' := by
      have hnat := fromH0ObjHomOfIsLE_naturality t
        (X := T.obj₂) (Y := T.obj₃) E T.mor₂ m
      exact hnat.symm.trans (by simpa [k'] using hm')
    have hl' := (T.yoneda_exact₂ hT k' (kernel_condition k hk)).choose_spec
    have hzero :
        T.mor₂ ≫
          (fromH0ObjHomOfIsLE t (X := T.obj₃) E m - l') = 0 := by
      rw [Preadditive.comp_sub, hm'', ← hl']
      simp
    obtain ⟨q, hq⟩ := T.yoneda_exact₃ hT
      (fromH0ObjHomOfIsLE t (X := T.obj₃) E m - l') hzero
    have hqzero : q = 0 := by
      let : t.IsLE (T.obj₁⟦(1 : ℤ)⟧) (-1) :=
        t.isLE_shift T.obj₁ 0 1 (-1) (by lia)
      let : t.IsGE E.obj 0 := (t.mem_heart_iff E.obj).mp E.property |>.2
      exact t.zero q (-1) 0 (by lia)
    have hmEq : fromH0ObjHomOfIsLE t (X := T.obj₃) E m = l' := by
      rw [← sub_eq_zero]
      simpa [hqzero] using hq
    have hmEq' := congrArg
      (toH0ObjHomOfIsLE t (X := T.obj₃) E) hmEq
    simpa [desc, l'] using hmEq'

/-! ## Reduction to a nonpositive source -/

/-- `H⁰` sends the canonical map `τ≤0 X ⟶ X` to an isomorphism. -/
private theorem isIso_h0Functor_map_truncLEι
    (t : TStructure C) (X : C) :
    IsIso ((h0Functor t).map ((t.truncLEι 0).app X)) := by
  have h : IsIso ((t.truncLEGE 0 0).map ((t.truncLEι 0).app X)) := by
    have hnat := (t.truncGELEIsoLEGE 0 0).hom.naturality ((t.truncLEι 0).app X)
    have h₁ : IsIso ((t.truncGELE 0 0).map ((t.truncLEι 0).app X)) := by
      dsimp [TStructure.truncGELE]
      infer_instance
    have h₂ : IsIso ((t.truncGELEIsoLEGE 0 0).hom.app ((t.truncLE 0).obj X) ≫
        (t.truncLEGE 0 0).map ((t.truncLEι 0).app X)) := by
      rw [← hnat]
      infer_instance
    exact IsIso.of_isIso_comp_left ((t.truncGELEIsoLEGE 0 0).hom.app ((t.truncLE 0).obj X)) _
  have : IsIso ((t.heart.ι).map ((h0Functor t).map ((t.truncLEι 0).app X))) := h
  exact isIso_of_fully_faithful t.heart.ι _

/-- Alternative `H⁰` sends a distinguished triangle with nonpositive source
to an exact short complex. -/
private theorem h0Functor_map_distinguished_exact_of_obj₁_isLE
    (t : TStructure C) (T : Triangle C) (hT : T ∈ distTriang C)
    [t.IsLE T.obj₁ 0] :
    ((shortComplexOfDistTriangle T hT).map
      (h0Functor t)).Exact := by
  let a : T.obj₁ ⟶ (t.truncLE 0).obj T.obj₂ :=
    t.liftTruncLE T.mor₁ 0
  obtain ⟨Q, q, d, hQ⟩ := distinguished_cocone_triangle a
  let oct := Triangulated.someOctahedron (t.liftTruncLE_ι T.mor₁ 0)
    hQ (t.triangleLEGT_distinguished 0 T.obj₂) hT
  have hQLE : t.IsLE Q 0 := by
    let : t.IsLE (T.obj₁⟦(1 : ℤ)⟧) (-1) :=
      t.isLE_shift T.obj₁ 0 1 (-1) (by lia)
    have hAshLE : t.IsLE (T.obj₁⟦(1 : ℤ)⟧) 0 :=
      t.isLE_of_le _ (-1) 0
    exact t.isLE₂ (Triangle.mk a q d).rotate
      (rot_of_distTriang _ hQ) 0 (by dsimp; infer_instance) (by
        dsimp
        exact hAshLE)
  let TQ := oct.triangle
  let TX₃ := (t.triangleLEGT 0).obj T.obj₃
  obtain ⟨e, he⟩ := t.triangle_iso_exists oct.mem
    (t.triangleLEGT_distinguished 0 T.obj₃) (Iso.refl T.obj₃) 0 1
    (by simpa [TQ] using hQLE)
    (by dsimp [TQ, oct]; exact t.isGE_truncGT_obj T.obj₂ 0 1)
    (by dsimp [TX₃]; exact t.isLE_truncLE_obj T.obj₃ 0 0)
    (by dsimp [TX₃]; exact t.isGE_truncGT_obj T.obj₃ 0 1)
  let eQ : Q ≅ (t.truncLE 0).obj T.obj₃ := Triangle.π₁.mapIso e
  have heQ : oct.m₁ = eQ.hom ≫ (t.truncLEι 0).app T.obj₃ := by
    have hecomm := e.hom.comm₁
    change oct.m₁ ≫ e.hom.hom₂ =
      eQ.hom ≫ (t.truncLEι 0).app T.obj₃ at hecomm
    rw [he] at hecomm
    simpa using hecomm
  have hq : q ≫ eQ.hom = (t.truncLE 0).map T.mor₂ := by
    apply t.to_truncLE_obj_ext
    rw [Category.assoc, ← heQ]
    exact oct.comm₁.trans (by
      simp)
  let Tle : Triangle C :=
    Triangle.mk a ((t.truncLE 0).map T.mor₂) (eQ.inv ≫ d)
  have hTle : Tle ∈ distTriang C := by
    refine isomorphic_distinguished _ hQ Tle ?_
    exact (Triangle.isoMk (Triangle.mk a q d) Tle
      (Iso.refl _) (Iso.refl _) eQ
      (by simp [Tle])
      (by simpa [Tle] using hq)
      (by simp [Tle])).symm
  let hTleLE₁ : t.IsLE Tle.obj₁ 0 := by
    dsimp [Tle]
    infer_instance
  let hTleLE₂ : t.IsLE Tle.obj₂ 0 := by
    dsimp [Tle]
    infer_instance
  let hTleLE₃ : t.IsLE Tle.obj₃ 0 := by
    dsimp [Tle]
    infer_instance
  have hExactLE :
      ((shortComplexOfDistTriangle Tle hTle).map
        (h0Functor t)).Exact :=
    h0Functor_map_distinguished_exact_of_isLE t Tle hTle
  let Sle := (shortComplexOfDistTriangle Tle hTle).map
    (h0Functor t)
  let S := (shortComplexOfDistTriangle T hT).map
    (h0Functor t)
  let hIso₂ : IsIso ((h0Functor t).map
      ((t.truncLEι 0).app T.obj₂)) :=
    isIso_h0Functor_map_truncLEι t T.obj₂
  let hIso₃ : IsIso ((h0Functor t).map
      ((t.truncLEι 0).app T.obj₃)) :=
    isIso_h0Functor_map_truncLEι t T.obj₃
  let e₂ := @asIso _ _ _ _
    ((h0Functor t).map ((t.truncLEι 0).app T.obj₂)) hIso₂
  let e₃ := @asIso _ _ _ _
    ((h0Functor t).map ((t.truncLEι 0).app T.obj₃)) hIso₃
  let eS : Sle ≅ S := ShortComplex.isoMk
    (Iso.refl _) e₂ e₃
    (by
      dsimp [Sle, S, e₂, e₃, Tle]
      simp only [Category.id_comp]
      rw [← Functor.map_comp]
      exact congrArg ((h0Functor t).map)
        (by simp [a]))
    (by
      dsimp [Sle, S, e₂, e₃, Tle]
      simp only [← Functor.map_comp]
      simp)
  exact (ShortComplex.exact_iff_of_iso eS).mp
    (by simpa [Sle] using hExactLE)

/-! ## The strictly positive source -/

/-- A morphism from a heart object into `X` factors canonically through the
alternative degree-zero normal form. -/
private noncomputable def toH0ObjHom
    (t : TStructure C) (E : t.heart.FullSubcategory) {X : C}
    (f : E.obj ⟶ X) : E ⟶ h0Obj t X :=
  letI : t.IsLE E.obj 0 := (t.mem_heart_iff _).mp E.property |>.1
  ObjectProperty.homMk
    (t.liftTruncLE (f ≫ (t.truncGEπ 0).app X) 0)

@[reassoc (attr := simp)]
private theorem toH0ObjHom_hom
    (t : TStructure C) (E : t.heart.FullSubcategory) {X : C}
    (f : E.obj ⟶ X) :
    (toH0ObjHom t E f).hom ≫
        (t.truncLEι 0).app ((t.truncGE 0).obj X) =
      f ≫ (t.truncGEπ 0).app X := by
  let : t.IsLE E.obj 0 := (t.mem_heart_iff _).mp E.property |>.1
  change t.liftTruncLE (f ≫ (t.truncGEπ 0).app X) 0 ≫
      (t.truncLEι 0).app ((t.truncGE 0).obj X) =
    f ≫ (t.truncGEπ 0).app X
  simp

private theorem hom_ext_toH0Obj
    (t : TStructure C) (E : t.heart.FullSubcategory) {X : C}
    {β₁ β₂ : E ⟶ h0Obj t X}
    (hβ :
      β₁.hom ≫ (t.truncLEι 0).app ((t.truncGE 0).obj X) =
        β₂.hom ≫ (t.truncLEι 0).app ((t.truncGE 0).obj X)) :
    β₁ = β₂ := by
  let : t.IsLE E.obj 0 := (t.mem_heart_iff _).mp E.property |>.1
  ext
  exact t.to_truncLE_obj_ext hβ

private theorem toH0ObjHom_eq
    (t : TStructure C) (E : t.heart.FullSubcategory) {X : C}
    (f : E.obj ⟶ X) (β : E ⟶ h0Obj t X)
    (hβ :
      β.hom ≫ (t.truncLEι 0).app ((t.truncGE 0).obj X) =
        f ≫ (t.truncGEπ 0).app X) :
    β = toH0ObjHom t E f := by
  apply hom_ext_toH0Obj t E
  rw [hβ, toH0ObjHom_hom t E f]

@[reassoc]
private theorem toH0ObjHom_comp_map
    (t : TStructure C) (E : t.heart.FullSubcategory) {X Y : C}
    (f : E.obj ⟶ X) (g : X ⟶ Y) :
    toH0ObjHom t E f ≫
        (h0Functor t).map g =
      toH0ObjHom t E (f ≫ g) := by
  apply hom_ext_toH0Obj t E
  rw [toH0ObjHom_hom t E (f ≫ g)]
  let lhs :=
    (toH0ObjHom t E f).hom ≫
      (t.truncLE 0).map ((t.truncGE 0).map g) ≫
        (t.truncLEι 0).app ((t.truncGE 0).obj Y)
  let mid :=
    (toH0ObjHom t E f).hom ≫
      (t.truncLEι 0).app ((t.truncGE 0).obj X) ≫
        (t.truncGE 0).map g
  let rhs := f ≫ (t.truncGEπ 0).app X ≫ (t.truncGE 0).map g
  have h₁ : lhs = mid := by
    simpa only [lhs, mid, Category.assoc, Functor.id_map] using
      congrArg (fun k => (toH0ObjHom t E f).hom ≫ k)
        ((t.truncLEι 0).naturality ((t.truncGE 0).map g))
  have h₂ : mid = rhs := by
    dsimp [mid, rhs]
    rw [← Category.assoc, ← Category.assoc]
    exact congrArg (fun k => k ≫ (t.truncGE 0).map g)
      (toH0ObjHom_hom t E f)
  have h₃ : rhs = f ≫ g ≫ (t.truncGEπ 0).app Y := by
    simpa only [rhs, Category.assoc] using
      congrArg (fun k => f ≫ k) (t.truncGEπ_naturality 0 g)
  simp [h0Functor, TStructure.truncLEGE, Category.assoc]

@[simp]
private theorem toH0ObjHom_zero
    (t : TStructure C) (E : t.heart.FullSubcategory) {X : C} :
    toH0ObjHom t E (0 : E.obj ⟶ X) = 0 := by
  apply hom_ext_toH0Obj t E
  rw [toH0ObjHom_hom t E (0 : E.obj ⟶ X)]
  simp

@[simp]
private theorem toH0ObjHom_add
    (t : TStructure C) (E : t.heart.FullSubcategory) {X : C}
    (f g : E.obj ⟶ X) :
    toH0ObjHom t E (f + g) =
      toH0ObjHom t E f +
        toH0ObjHom t E g := by
  apply hom_ext_toH0Obj t E
  rw [toH0ObjHom_hom t E (f + g)]
  rw [Preadditive.add_comp]
  change
    f ≫ (t.truncGEπ 0).app X + g ≫ (t.truncGEπ 0).app X =
      ((toH0ObjHom t E f).hom +
        (toH0ObjHom t E g).hom) ≫
          (t.truncLEι 0).app ((t.truncGE 0).obj X)
  rw [Preadditive.add_comp]
  rw [toH0ObjHom_hom t E f,
    toH0ObjHom_hom t E g]

/-- If the lower obstruction vanishes, a morphism into alternative `H⁰`
lifts to an ambient morphism. -/
private theorem exists_toH0ObjHom_eq_of_obstruction_zero
    (t : TStructure C) (E : t.heart.FullSubcategory) {X : C}
    (β : E ⟶ h0Obj t X)
    (hβ :
      β.hom ≫ (t.truncLEι 0).app ((t.truncGE 0).obj X) ≫
          (t.truncGEδLT 0).app X = 0) :
    ∃ f : E.obj ⟶ X, β = toH0ObjHom t E f := by
  let b : E.obj ⟶ (t.truncGE 0).obj X :=
    β.hom ≫ (t.truncLEι 0).app ((t.truncGE 0).obj X)
  have hb : b ≫ (t.truncGEδLT 0).app X = 0 := by
    simpa [b, Category.assoc] using hβ
  obtain ⟨f, hf⟩ := Triangle.coyoneda_exact₃ _
    (t.triangleLTGE_distinguished 0 X) b hb
  refine ⟨f, toH0ObjHom_eq t E f β ?_⟩
  simpa [b] using hf

/-- Vanishing after alternative `H⁰(g)` can be tested after the defining
inclusion into `τ≥0`. -/
private theorem comp_h0Functor_map_eq_zero_iff
    (t : TStructure C) (E : t.heart.FullSubcategory) {X Y : C}
    (β : E ⟶ h0Obj t X) (g : X ⟶ Y) :
    β ≫ (h0Functor t).map g = 0 ↔
      β.hom ≫ (t.truncLEι 0).app ((t.truncGE 0).obj X) ≫
        (t.truncGE 0).map g = 0 := by
  constructor
  · intro hβ
    have hβ' : β.hom ≫ (t.truncLE 0).map ((t.truncGE 0).map g) = 0 := by
      simpa [h0Functor, h0Obj,
        TStructure.truncLEGE] using congrArg (fun f => f.hom) hβ
    have hβ'' :
        β.hom ≫ (t.truncLE 0).map ((t.truncGE 0).map g) ≫
          (t.truncLEι 0).app ((t.truncGE 0).obj Y) = 0 := by
      simpa [Category.assoc] using
        congrArg (fun k => k ≫
          (t.truncLEι 0).app ((t.truncGE 0).obj Y)) hβ'
    calc
      β.hom ≫ (t.truncLEι 0).app ((t.truncGE 0).obj X) ≫
          (t.truncGE 0).map g =
        β.hom ≫ (t.truncLE 0).map ((t.truncGE 0).map g) ≫
          (t.truncLEι 0).app ((t.truncGE 0).obj Y) := by
            simp
      _ = 0 := hβ''
  · intro hβ
    apply hom_ext_toH0Obj t E
    have hcomp :
        (β ≫ (h0Functor t).map g).hom ≫
            (t.truncLEι 0).app ((t.truncGE 0).obj Y) =
          β.hom ≫ (t.truncLEι 0).app ((t.truncGE 0).obj X) ≫
            (t.truncGE 0).map g := by
      simp [h0Functor, h0Obj, TStructure.truncLEGE, Category.assoc]
    have hzero :
        β.hom ≫ (t.truncLEι 0).app ((t.truncGE 0).obj X) ≫
            (t.truncGE 0).map g =
          0 ≫ (t.truncLEι 0).app ((t.truncGE 0).obj Y) := by
      simp [hβ]
    exact hcomp.trans hzero

private theorem toH0ObjHom_eq_zero_iff
    (t : TStructure C) (E : t.heart.FullSubcategory) {X : C}
    (f : E.obj ⟶ X) :
    toH0ObjHom t E f = 0 ↔
      f ≫ (t.truncGEπ 0).app X = 0 := by
  constructor
  · intro hf
    simpa [hf] using (toH0ObjHom_hom t E f).symm
  · intro hf
    apply hom_ext_toH0Obj t E
    simp [hf]

/-- Alternative degree-zero cohomology vanishes on `D^{≥1}`. -/
private theorem isZero_h0Obj_of_isGE_one
    (t : TStructure C) {X : C} [t.IsGE X 1] :
    IsZero (h0Obj t X) := by
  refine isZero_of_obj_isZero ?_
  change IsZero ((t.truncLE 0).obj ((t.truncGE 0).obj X))
  exact t.isZero_truncLE_obj_of_isGE 0 1 rfl ((t.truncGE 0).obj X)

/-- If `τ<0` maps the second triangle arrow isomorphically, applying
alternative `H⁰` and evaluating at a heart object is exact. -/
private theorem h0Functor_preadditiveCoyoneda_exact_of_isIso_truncLT_map
    (t : TStructure C) {A Z X₃ : C}
    {m₁ : A ⟶ Z} {m₃ : Z ⟶ X₃} {δ : X₃ ⟶ A⟦(1 : ℤ)⟧}
    (hT : Triangle.mk m₁ m₃ δ ∈ distTriang C)
    (hm₃LT : IsIso ((t.truncLT 0).map m₃))
    (E : t.heart.FullSubcategory) :
    ((shortComplexOfDistTriangle (Triangle.mk m₁ m₃ δ) hT).map
      (h0Functor t ⋙
        preadditiveCoyoneda.obj (Opposite.op E))).Exact := by
  rw [ShortComplex.ab_exact_iff]
  intro β hβ
  let := hm₃LT
  have hkernel :
      β.hom ≫ (t.truncLEι 0).app ((t.truncGE 0).obj Z) ≫
          (t.truncGE 0).map m₃ = 0 :=
    (comp_h0Functor_map_eq_zero_iff t E β m₃).mp hβ
  have hkernel' :
      β.hom ≫ (t.truncLEι 0).app ((t.truncGE 0).obj Z) ≫
          (t.truncGE 0).map m₃ ≫ (t.truncGEδLT 0).app X₃ = 0 := by
    simpa [Category.assoc] using
      congrArg (fun k => k ≫ (t.truncGEδLT 0).app X₃) hkernel
  have hobsComp :
      β.hom ≫ (t.truncLEι 0).app ((t.truncGE 0).obj Z) ≫
          (t.truncGEδLT 0).app Z ≫
            ((t.truncLT 0).map m₃)⟦(1 : ℤ)⟧' = 0 := by
    calc
      _ = β.hom ≫ (t.truncLEι 0).app ((t.truncGE 0).obj Z) ≫
          (t.truncGE 0).map m₃ ≫ (t.truncGEδLT 0).app X₃ := by
            simp
      _ = 0 := hkernel'
  have hobs :
      β.hom ≫ (t.truncLEι 0).app ((t.truncGE 0).obj Z) ≫
          (t.truncGEδLT 0).app Z = 0 := by
    have hobsComp' :
        β.hom ≫ (t.truncLEι 0).app ((t.truncGE 0).obj Z) ≫
            (t.truncGEδLT 0).app Z ≫
              ((t.truncLT 0).map m₃)⟦(1 : ℤ)⟧' =
          0 ≫ ((t.truncLT 0).map m₃)⟦(1 : ℤ)⟧' := by
      simpa using hobsComp
    have hobsComp'' :
        (β.hom ≫ (t.truncLEι 0).app ((t.truncGE 0).obj Z) ≫
            (t.truncGEδLT 0).app Z) ≫
              ((t.truncLT 0).map m₃)⟦(1 : ℤ)⟧' =
          0 ≫ ((t.truncLT 0).map m₃)⟦(1 : ℤ)⟧' := by
      simpa [Category.assoc] using hobsComp'
    exact (cancel_mono (((t.truncLT 0).map m₃)⟦(1 : ℤ)⟧')).1 hobsComp''
  obtain ⟨f, hfβ⟩ :=
    exists_toH0ObjHom_eq_of_obstruction_zero t E β hobs
  change E.obj ⟶ Z at f
  have hfm₃π : f ≫ m₃ ≫ (t.truncGEπ 0).app X₃ = 0 := by
    have hβ' :
        toH0ObjHom t E f ≫
            (h0Functor t).map m₃ = 0 := by
      simpa [hfβ] using hβ
    have hzeroTo :
        toH0ObjHom t E (f ≫ m₃) = 0 := by
      calc
        _ = toH0ObjHom t E f ≫
            (h0Functor t).map m₃ := by
              symm
              exact toH0ObjHom_comp_map t E f m₃
        _ = 0 := hβ'
    simpa [Category.assoc] using
      (toH0ObjHom_eq_zero_iff t E (f ≫ m₃)).mp hzeroTo
  obtain ⟨u, hu⟩ := Triangle.coyoneda_exact₂ _
    (t.triangleLTGE_distinguished 0 X₃) (f ≫ m₃)
    (by simpa using hfm₃π)
  change E.obj ⟶ (t.truncLT 0).obj X₃ at u
  let u' : E.obj ⟶ (t.truncLT 0).obj Z :=
    u ≫ inv ((t.truncLT 0).map m₃)
  have hu' :
      u' ≫ (t.truncLTι 0).app Z ≫ m₃ = f ≫ m₃ := by
    have hu₁ :
        u' ≫ (t.truncLTι 0).app Z ≫ m₃ =
          u' ≫ (t.truncLT 0).map m₃ ≫ (t.truncLTι 0).app X₃ := by
      simp
    have hu₂ :
        u' ≫ (t.truncLT 0).map m₃ ≫ (t.truncLTι 0).app X₃ =
          u ≫ (t.truncLTι 0).app X₃ := by
      dsimp [u']
      simp only [Category.assoc, IsIso.inv_hom_id_assoc]
    have hu₃ : u ≫ (t.truncLTι 0).app X₃ = f ≫ m₃ := by
      simpa using hu.symm
    exact hu₁.trans (hu₂.trans hu₃)
  let n : E.obj ⟶ Z := u' ≫ (t.truncLTι 0).app Z
  have hn : n ≫ m₃ = f ≫ m₃ := by
    simpa [n] using hu'
  let f' : E.obj ⟶ Z := f + (-n)
  have hf'm₃ : f' ≫ m₃ = 0 := by
    simp [f', hn]
  have hu'zero : toH0ObjHom t E n = 0 := by
    have hz :
        (t.truncLTι 0).app Z ≫ (t.truncGEπ 0).app Z = 0 :=
      comp_distTriang_mor_zero₁₂ _ (t.triangleLTGE_distinguished 0 Z)
    apply (toH0ObjHom_eq_zero_iff t E n).2
    simp [n, Category.assoc]
  have hnegzero : toH0ObjHom t E (-n) = 0 := by
    apply (toH0ObjHom_eq_zero_iff t E (-n)).2
    simpa using congrArg Neg.neg
      ((toH0ObjHom_eq_zero_iff t E n).mp hu'zero)
  obtain ⟨a, ha⟩ := Triangle.coyoneda_exact₂ _ hT f' hf'm₃
  have hf'Eq :
      toH0ObjHom t E f' =
        toH0ObjHom t E f := by
    apply hom_ext_toH0Obj t E
    simp [f', hnegzero]
  have hfβ' : toH0ObjHom t E f = β := by
    simpa using hfβ.symm
  have hcomp₁ :
      toH0ObjHom t E a ≫
          (h0Functor t).map m₁ =
        toH0ObjHom t E (a ≫ m₁) :=
    toH0ObjHom_comp_map t E a m₁
  have hcomp₂ :
      toH0ObjHom t E (a ≫ m₁) =
        toH0ObjHom t E f' := by
    simpa using congrArg (toH0ObjHom t E) ha.symm
  refine ⟨toH0ObjHom t E a, ?_⟩
  exact hcomp₁.trans (hcomp₂.trans (hf'Eq.trans hfβ'))

/-- If the first vertex is in `D^{≥1}`, evaluation of alternative `H⁰` on
the triangle is exact. -/
private theorem h0Functor_preadditiveCoyoneda_exact_of_isGE_one
    (t : TStructure C) {A Z X₃ : C} [t.IsGE A 1]
    {m₁ : A ⟶ Z} {m₃ : Z ⟶ X₃} {δ : X₃ ⟶ A⟦(1 : ℤ)⟧}
    (hT : Triangle.mk m₁ m₃ δ ∈ distTriang C)
    (E : t.heart.FullSubcategory) :
    ((shortComplexOfDistTriangle (Triangle.mk m₁ m₃ δ) hT).map
      (h0Functor t ⋙
        preadditiveCoyoneda.obj (Opposite.op E))).Exact := by
  let : t.IsGE A 0 := t.isGE_of_ge A 0 1 (by lia)
  have hm₃LT : IsIso ((t.truncLT 0).map m₃) := by
    let T : Triangle C := Triangle.mk m₁ m₃ δ
    have hrot : T.rotate ∈ distTriang C := by
      simpa [T] using rot_of_distTriang _ hT
    have hGE : t.IsGE (T.rotate.obj₃) 0 := by
      change t.IsGE (A⟦(1 : ℤ)⟧) 0
      simpa [T] using t.isGE_shift A 1 1 0 (by lia)
    simpa [T] using t.isIso₁_truncLT_map_of_isGE T.rotate hrot 0 hGE
  exact h0Functor_preadditiveCoyoneda_exact_of_isIso_truncLT_map
    t hT hm₃LT E

/-- If the first vertex is strictly positive, alternative `H⁰` maps the
second triangle arrow to a monomorphism. -/
private theorem mono_h0Functor_map_mor₂_of_obj₁_isGE_one
    (t : TStructure C) (T : Triangle C) (hT : T ∈ distTriang C)
    [t.IsGE T.obj₁ 1] :
    Mono ((h0Functor t).map T.mor₂) := by
  constructor
  intro E u v huv
  let F := preadditiveCoyoneda.obj (Opposite.op E)
  let S := (shortComplexOfDistTriangle T hT).map
    (h0Functor t ⋙ F)
  let : t.IsGE (shortComplexOfDistTriangle T hT).X₁ 1 := by
    dsimp
    infer_instance
  have hTriangle : Triangle.mk T.mor₁ T.mor₂ T.mor₃ = T := by
    cases T
    rfl
  have hExact : S.Exact := by
    simpa [S, F, hTriangle] using
      h0Functor_preadditiveCoyoneda_exact_of_isGE_one
        t (A := T.obj₁) (Z := T.obj₂) (X₃ := T.obj₃) hT E
  have hzeroObj : IsZero S.X₁ := by
    exact F.map_isZero (isZero_h0Obj_of_isGE_one t)
  have hzero : S.f = 0 := hzeroObj.eq_of_src _ _
  let : Mono S.g := hExact.mono_g hzero
  exact (AddCommGrpCat.mono_iff_injective S.g).mp inferInstance
    (by simpa [S, F] using huv)

/-! ## Unconditional homologicality -/

/-- The alternative degree-zero normal form is a homological functor. -/
private theorem h0Functor_isHomological
    (t : TStructure C) :
    Functor.IsHomological (h0Functor t) := by
  refine ⟨fun T hT => ?_⟩
  obtain ⟨Z, v, w, m₁, m₃, h13, h23, _hm₁, _hmw, hm₃⟩ :=
    exists_truncLT_octahedral_split t hT 1
  let Tle : Triangle C :=
    Triangle.mk ((t.truncLTι 1).app T.obj₁ ≫ T.mor₁) v w
  let Tge : Triangle C :=
    Triangle.mk m₁ m₃
      (T.mor₃ ≫ (shiftFunctor C (1 : ℤ)).map
        ((t.truncGEπ 1).app T.obj₁))
  let : t.IsLE Tle.obj₁ 0 := by
    dsimp [Tle]
    exact t.isLE_truncLT_obj T.obj₁ 1 0 (by lia)
  have hExactLE :
      ((shortComplexOfDistTriangle Tle h13).map
        (h0Functor t)).Exact :=
    h0Functor_map_distinguished_exact_of_obj₁_isLE
      t Tle h13
  let : t.IsGE Tge.obj₁ 1 := by
    dsimp [Tge]
    exact t.isGE_truncGE_obj T.obj₁ 1 1
  let hmono₃ : Mono ((h0Functor t).map m₃) :=
    mono_h0Functor_map_mor₂_of_obj₁_isGE_one
      t Tge h23
  let Sle := (shortComplexOfDistTriangle Tle h13).map
    (h0Functor t)
  let S := (shortComplexOfDistTriangle T hT).map
    (h0Functor t)
  have hIso₁ : IsIso ((h0Functor t).map
      ((t.truncLTι 1).app T.obj₁)) := by
    have h := isIso_h0Functor_map_truncLEι t T.obj₁
    norm_num [TStructure.truncLE, TStructure.truncLEι] at h
    exact h
  let α : Sle ⟶ S :=
    { τ₁ := (h0Functor t).map
        ((t.truncLTι 1).app T.obj₁)
      τ₂ := 𝟙 _
      τ₃ := (h0Functor t).map m₃
      comm₁₂ := by
        dsimp [Sle, S, Tle]
        simp only [Category.comp_id, ← Functor.map_comp]
      comm₂₃ := by
        dsimp [Sle, S, Tle]
        simp only [Category.id_comp, ← Functor.map_comp]
        exact congrArg ((h0Functor t).map) hm₃.symm }
  have : IsIso α.τ₁ := by
    dsimp [α]
    exact hIso₁
  have : Epi α.τ₁ := by infer_instance
  have : IsIso α.τ₂ := by
    dsimp [α]
    exact Iso.isIso_hom (Iso.refl _)
  have : Mono α.τ₃ := by
    dsimp [α]
    exact hmono₃
  exact (ShortComplex.exact_iff_of_epi_of_isIso_of_mono α).mp
    (by simpa [Sle] using hExactLE)


end FullSubcategory

/-! ### `H⁰` with values in any heart -/

section Heart

variable [IsTriangulated C] (t : TStructure C) (H : Type u') [Category.{v'} H] [Preadditive H]
  [t.Heart H]

/-- **The cohomology functor `H⁰ : C ⥤ H`** of a t-structure `t` with values in a heart `H`:
`H⁰ X = τ_{≤0} τ_{≥0} X`, lifted along the inclusion `t.ιHeart`. -/
def homology₀ : C ⥤ H :=
  Functor.essImage.liftFunctor (t.truncLEGE 0 0) t.ιHeart fun X ↦ by
    rw [t.essImage_ιHeart H]
    exact (h0Obj t X).property

/-- `H⁰ X` is `τ_{≤0} τ_{≥0} X` in `C`. -/
def homology₀CompιHeartIso : t.homology₀ H ⋙ t.ιHeart ≅ t.truncLEGE 0 0 :=
  Functor.essImage.liftFunctorCompIso _ _ _

instance : (t.homology₀ H).Additive := by
  have : (t.homology₀ H ⋙ t.ιHeart).Additive :=
    Functor.additive_of_iso (t.homology₀CompιHeartIso H).symm
  exact Functor.additive_of_comp_faithful _ t.ιHeart

/-- The comparison of the full subcategory of heart objects with the heart `H`. -/
private def fromHeartFullSubcategory : t.heart.FullSubcategory ⥤ H :=
  Functor.essImage.liftFunctor t.heart.ι t.ιHeart fun X ↦ by
    rw [t.essImage_ιHeart H]
    exact X.property

private def fromHeartFullSubcategoryCompιHeartIso :
    fromHeartFullSubcategory t H ⋙ t.ιHeart ≅ t.heart.ι :=
  Functor.essImage.liftFunctorCompIso _ _ _

private instance : (fromHeartFullSubcategory t H).Faithful :=
  Functor.Faithful.of_comp_iso (fromHeartFullSubcategoryCompιHeartIso t H)

private instance : (fromHeartFullSubcategory t H).Full :=
  Functor.Full.of_comp_faithful_iso (fromHeartFullSubcategoryCompιHeartIso t H)

private instance : (fromHeartFullSubcategory t H).EssSurj where
  mem_essImage Y := ⟨⟨t.ιHeart.obj Y, t.ιHeart_obj_mem Y⟩,
    ⟨t.ιHeart.preimageIso ((fromHeartFullSubcategoryCompιHeartIso t H).app _)⟩⟩

private instance : (fromHeartFullSubcategory t H).IsEquivalence where

private instance : (fromHeartFullSubcategory t H).Additive := by
  have : (fromHeartFullSubcategory t H ⋙ t.ιHeart).Additive :=
    Functor.additive_of_iso (fromHeartFullSubcategoryCompιHeartIso t H).symm
  exact Functor.additive_of_comp_faithful _ t.ιHeart

private def h0FunctorCompIso :
    h0Functor t ⋙ fromHeartFullSubcategory t H ≅ t.homology₀ H :=
  (Functor.FullyFaithful.whiskeringRight
    (Functor.FullyFaithful.ofFullyFaithful t.ιHeart) C).preimageIso
    (Functor.associator _ _ _ ≪≫
      Functor.isoWhiskerLeft _ (fromHeartFullSubcategoryCompιHeartIso t H) ≪≫
        (t.homology₀CompιHeartIso H).symm)

/-- **`H⁰` is a homological functor** (Beilinson–Bernstein–Deligne, *Faisceaux pervers*,
Théorème 1.3.6): for every distinguished triangle `X → Y → Z → X⟦1⟧` the sequence
`H⁰ X → H⁰ Y → H⁰ Z` is exact in the heart `H`, with its abelian structure `t.heartAbelian' H`. -/
theorem isHomological_homology₀ :
    letI := t.heartAbelian' H
    (t.homology₀ H).IsHomological := by
  let := t.heartAbelian' H
  let := heartFullSubcategoryAbelian' t
  have := h0Functor_isHomological t
  have : (h0Functor t ⋙ fromHeartFullSubcategory t H).IsHomological :=
    { exact := fun T hT ↦ (Functor.map_distinguished_exact (h0Functor t) T hT).map
        (fromHeartFullSubcategory t H) }
  exact Functor.IsHomological.of_iso (h0FunctorCompIso t H)

/-- A morphism from an object `≤ 0` to an object `≥ 0` is zero when its `H⁰` is: it factors as
`A → τ_{≥0} A ≅ H⁰ A → H⁰ B ≅ τ_{≤0} B → B`. -/
theorem eq_zero_of_homology₀_map_eq_zero {A B : C} [t.IsLE A 0] [t.IsGE B 0] (f : A ⟶ B)
    (hf : (t.homology₀ H).map f = 0) : f = 0 := by
  have h₁ : (t.truncLEGE 0 0).map f = 0 := by
    have hnat : (t.homology₀CompιHeartIso H).hom.app A ≫ (t.truncLEGE 0 0).map f = 0 := by
      rw [← (t.homology₀CompιHeartIso H).hom.naturality f, Functor.comp_map, hf,
        Functor.map_zero, zero_comp]
    rwa [← cancel_epi ((t.homology₀CompιHeartIso H).hom.app A), comp_zero]
  have h₂ : (t.truncGE 0).map f = 0 := by
    have hnat := (t.truncLEι 0).naturality ((t.truncGE 0).map f)
    dsimp [TStructure.truncLEGE] at h₁ hnat
    rw [h₁, zero_comp] at hnat
    rw [← cancel_epi ((t.truncLEι 0).app ((t.truncGE 0).obj A)), ← hnat, comp_zero]
  have hnat := (t.truncGEπ 0).naturality f
  dsimp at hnat
  rw [h₂, comp_zero] at hnat
  rw [← cancel_mono ((t.truncGEπ 0).app B), hnat, zero_comp]

end Heart

end CategoryTheory.Triangulated.TStructure
