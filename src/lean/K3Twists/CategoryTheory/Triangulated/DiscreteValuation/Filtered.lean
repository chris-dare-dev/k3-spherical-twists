/-
Copyright (c) 2026 Chris Dare. All rights reserved.
Released under the MIT license.
-/
import K3Twists.CategoryTheory.Triangulated.DiscreteValuation.Chain

/-!
# Elementary modifications of a triangle of families

Let `F → E → Q` be a distinguished triangle of families over a discrete valuation ring `R` and
`E'` the elementary modification of the middle term along a surjection `q : E_κ → Q̄`. Then there
is a distinguished triangle `F' → E' → Q'` of families with a morphism to `F → E → Q` which is
`E' → E` in the middle and an isomorphism over `K`: `F'` is the elementary modification of `F`
along the surjection of `F_κ` onto the image `Ī` of `F_κ` in `Q̄`, and `Q'` that of `Q` along the
induced surjection `Q_κ → Q̄/Ī`.

The proof replaces the 3 × 3 lemma of Beilinson–Bernstein–Deligne (*Faisceaux pervers*,
Proposition 1.1.11) by three octahedra: on `E → i_* Q̄ → i_*(Q̄/Ī)`, on `E → Q → i_*(Q̄/Ī)`, and
on the composite `E' → W → Q'` through the common cocone `W` of the diagonal.

## Main results

* `DVRFibreHypotheses.exists_isShortExact_of_comp_eq`: in `𝒫_κ`, if `b ≫ q̄ = q ≫ π` with `q`
  and `π` surjective, then `q̄` is surjective with kernel in `𝒫_κ`.
* `DVRFibreHypotheses.exists_modification_triangle`: **the modification of a triangle.**

## Tags

discrete valuation ring, elementary modification, octahedral axiom, filtration
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated

universe v₁ v₂ v₃ u₁ u₂ u₃

namespace CategoryTheory.Triangulated

variable {D : Type u₁} [Category.{v₁} D] [HasZeroObject D] [HasShift D ℤ] [Preadditive D]
  [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D] [IsTriangulated D]
  {Dκ : Type u₂} [Category.{v₂} Dκ] [HasZeroObject Dκ] [HasShift Dκ ℤ] [Preadditive Dκ]
  [∀ n : ℤ, (shiftFunctor Dκ n).Additive] [Pretriangulated Dκ] [IsTriangulated Dκ]
  {DK : Type u₃} [Category.{v₃} DK] [HasZeroObject DK] [HasShift DK ℤ] [Preadditive DK]
  [∀ n : ℤ, (shiftFunctor DK n).Additive] [Pretriangulated DK]

namespace DVRFibreHypotheses

variable (H : DVRFibreHypotheses D Dκ DK)

omit [IsTriangulated D] in
/-- **Surjections in `𝒫_κ`.** If `x --> X --q--> Q` and `I --i--> Q --π--> L` are short exact,
`Y ∈ 𝒫_κ`, and `b ≫ q̄ = q ≫ π` for `b : X → Y` and `q̄ : Y → L`, then `q̄` is surjective with
kernel in `𝒫_κ`. -/
theorem exists_isShortExact_of_comp_eq {V X Q I L Y : Dκ} {x : V ⟶ X} {q : X ⟶ Q}
    {i : I ⟶ Q} {π : Q ⟶ L} (hq : H.IsShortExact x q) (hπ : H.IsShortExact i π) (hY : H.Pκ Y)
    (b : X ⟶ Y) (qb : Y ⟶ L) (hfac : b ≫ qb = q ≫ π) :
    ∃ (K : Dκ) (k : K ⟶ Y), H.IsShortExact k qb := by
  let _ := ObjectProperty.IsAbelianSubcategory.abelian H.Pκ
  obtain ⟨hV, hX, hQ, δ₁, h₁⟩ := hq
  obtain ⟨hI, -, hL, δ₂, h₂⟩ := hπ
  let X' : H.Pκ.FullSubcategory := ⟨X, hX⟩
  let Q' : H.Pκ.FullSubcategory := ⟨Q, hQ⟩
  let L' : H.Pκ.FullSubcategory := ⟨L, hL⟩
  let Y' : H.Pκ.FullSubcategory := ⟨Y, hY⟩
  have e₁ := (ObjectProperty.IsAbelianSubcategory.shortExact_of_distTriang
    (X₁ := ⟨V, hV⟩) (X₂ := X') (X₃ := Q') (f := ObjectProperty.homMk x)
    (g := ObjectProperty.homMk q) h₁).epi_g
  have e₂ := (ObjectProperty.IsAbelianSubcategory.shortExact_of_distTriang
    (X₁ := ⟨I, hI⟩) (X₂ := Q') (X₃ := L') (f := ObjectProperty.homMk i)
    (g := ObjectProperty.homMk π) h₂).epi_g
  have : Epi ((ObjectProperty.homMk b : X' ⟶ Y') ≫ (ObjectProperty.homMk qb : Y' ⟶ L')) := by
    have : (ObjectProperty.homMk b : X' ⟶ Y') ≫ (ObjectProperty.homMk qb : Y' ⟶ L') =
        (ObjectProperty.homMk q : X' ⟶ Q') ≫ (ObjectProperty.homMk π : Q' ⟶ L') := by
      ext; exact hfac
    rw [this]; infer_instance
  have : Epi (ObjectProperty.homMk qb : Y' ⟶ L') := epi_of_epi (ObjectProperty.homMk b : X' ⟶ Y') _
  obtain ⟨K, k, δ, hT⟩ := Triangulated.AbelianSubcategory.exists_distinguished_triangle_of_epi
    (ObjectProperty.IsAbelianSubcategory.hom_shift_eq_zero (P := H.Pκ))
    (ObjectProperty.IsAbelianSubcategory.admissible (P := H.Pκ)) (ObjectProperty.homMk qb : Y' ⟶ L')
  exact ⟨K.obj, k.hom, K.property, hY, hL, δ, hT⟩

omit [IsTriangulated D] [IsTriangulated Dκ] in
/-- The closed fibre of a triangle of families is a short exact sequence of `𝒫_κ`. -/
theorem isShortExact_iPull {F E Q : D} {a : F ⟶ E} {b : E ⟶ Q} {c : Q ⟶ F⟦(1 : ℤ)⟧}
    (hT : Triangle.mk a b c ∈ distTriang D) (hF : H.PR F) (hE : H.PR E) (hQ : H.PR Q) :
    H.IsShortExact (H.iPull.map a) (H.iPull.map b) :=
  ⟨(H.PR_iff F).1 hF, (H.PR_iff E).1 hE, (H.PR_iff Q).1 hQ, _, H.iPull.map_distinguished _ hT⟩

omit [IsTriangulated D] [IsTriangulated Dκ] in
theorem comp_adjoint {X Y : D} {Z : Dκ} (f : X ⟶ Y) (q : H.iPull.obj Y ⟶ Z) :
    f ≫ H.adjoint q = H.adjoint (H.iPull.map f ≫ q) :=
  (H.adj.homEquiv_naturality_left f q).symm

omit [IsTriangulated D] [IsTriangulated Dκ] in
theorem adjoint_comp_map {X : D} {Y Z : Dκ} (q : H.iPull.obj X ⟶ Y) (g : Y ⟶ Z) :
    H.adjoint q ≫ H.iStar.map g = H.adjoint (q ≫ g) :=
  (H.adj.homEquiv_naturality_right q g).symm

omit [IsTriangulated D] [IsTriangulated Dκ] in
/-- Replacing the third vertex of a distinguished triangle by an isomorphic object. -/
theorem distTriang_of_iso₃ {X Y Z Z' : D} {f : X ⟶ Y} {g : Y ⟶ Z} {h : Z ⟶ X⟦(1 : ℤ)⟧}
    (hT : Triangle.mk f g h ∈ distTriang D) (e : Z ≅ Z') :
    Triangle.mk f (g ≫ e.hom) (e.inv ≫ h) ∈ distTriang D :=
  isomorphic_distinguished _ hT _ (Triangle.isoMk _ _ (Iso.refl _) (Iso.refl _) e.symm
    (by simp) (by simp) (by simp))

/-- **The modification of a triangle.** Let `F --a--> E --b--> Q --c--> F[1]` be a distinguished
triangle of families, `V --ι--> E_κ --q--> Q̄` a short exact sequence of `𝒫_κ`, and
`E' --s--> E --p--> i_* Q̄` the elementary modification of `E` along `q`. Then there are a
distinguished triangle `F' --a'--> E' --b'--> Q' --c'--> F'[1]` of families and a morphism
`(s_F, s, s_Q)` from it to the first triangle whose components are isomorphisms over `K`. -/
theorem exists_modification_triangle {F E Q E' : D} {a : F ⟶ E} {b : E ⟶ Q}
    {c : Q ⟶ F⟦(1 : ℤ)⟧} (hT : Triangle.mk a b c ∈ distTriang D) (hF : H.PR F) (hE : H.PR E)
    (hQ : H.PR Q) {V Qb : Dκ} {ι : V ⟶ H.iPull.obj E} {q : H.iPull.obj E ⟶ Qb}
    (hq : H.IsShortExact ι q) {s : E' ⟶ E} {δ : H.iStar.obj Qb ⟶ E'⟦(1 : ℤ)⟧}
    (hs : Triangle.mk s (H.adjoint q) δ ∈ distTriang D) :
    ∃ (F' Q' : D) (a' : F' ⟶ E') (b' : E' ⟶ Q') (c' : Q' ⟶ F'⟦(1 : ℤ)⟧) (sF : F' ⟶ F)
      (sQ : Q' ⟶ Q), Triangle.mk a' b' c' ∈ distTriang D ∧ H.PR F' ∧ H.PR Q' ∧
        a' ≫ s = sF ≫ a ∧ b' ≫ sQ = s ≫ b ∧ c' ≫ sF⟦(1 : ℤ)⟧' = sQ ≫ c ∧
        IsIso (H.gen.map sF) ∧ IsIso (H.gen.map sQ) := by
  have hκ := H.isShortExact_iPull hT hF hE hQ
  have hFκ := hκ.1
  have hQb := hq.2.2.1
  -- the image `Ib` of `F_κ` in `Qb`, and `Qb/Ib`
  obtain ⟨Ib, K, L, qF, iIb, kF, π, δ₁, δ₂, hIb, hK, hL, hfac, h₁, h₂⟩ :=
    ObjectProperty.IsAbelianSubcategory.exists_image_factorization hFκ hQb
      (H.iPull.map a ≫ q)
  have hqF : H.IsShortExact kF qF := ⟨hK, hFκ, hIb, δ₁, h₁⟩
  have hπ : H.IsShortExact iIb π := ⟨hIb, hQb, hL, δ₂, h₂⟩
  -- the surjection `qb : Q_κ → Qb/Ib`
  obtain ⟨-, -, -, δκ, hTκ⟩ := hκ
  have h0 : H.iPull.map a ≫ q ≫ π = 0 := by
    have hz : iIb ≫ π = 0 := comp_distTriang_mor_zero₁₂ _ h₂
    rw [← Category.assoc, ← hfac, Category.assoc, hz, comp_zero]
  obtain ⟨qb, hqb⟩ := Triangle.yoneda_exact₂ _ hTκ (q ≫ π) h0
  dsimp at hqb
  obtain ⟨KQ, kQ, hkQ⟩ := H.exists_isShortExact_of_comp_eq hq hπ ((H.PR_iff Q).1 hQ)
    (H.iPull.map b) qb hqb.symm
  -- the elementary modifications of `F` and `Q`
  obtain ⟨Q', sQ, δQ, hsQ⟩ := distinguished_cocone_triangle₁ (H.adjoint qb)
  have hQ' := (H.elementaryModification_mem hkQ hsQ).1
  -- the diagonal `d : E → i_*(Qb/Ib)` and its cocone `W`
  let d := H.adjoint q ≫ H.iStar.map π
  have hd : b ≫ H.adjoint qb = d := by
    rw [comp_adjoint, ← hqb]
    exact (H.adjoint_comp_map q π).symm
  obtain ⟨W, w, δW, hW⟩ := distinguished_cocone_triangle₁ d
  have hπ' := H.iStar.map_distinguished _ h₂
  let O₁ := Triangulated.someOctahedron' rfl hs hπ' hW
  let O₂ := Triangulated.someOctahedron' hd hT hsQ hW
  -- the cocone of `m₁ : E' → W`, whose third morphism is `m₃` up to an isomorphism
  obtain ⟨Z, v, w', hZ⟩ := distinguished_cocone_triangle₁ O₁.m₁
  obtain ⟨eZ, -, heZ⟩ := exists_iso_of_arrow_iso _ _ (rot_of_distTriang _ hZ) O₁.mem (Iso.refl _)
  have hw' : w' ≫ eZ.hom.hom₃ = O₁.m₃ := by
    have := eZ.hom.comm₂
    rw [heZ] at this
    exact this.trans (Category.id_comp _)
  obtain ⟨F', a', δF, hF'⟩ := distinguished_cocone_triangle₁ (O₁.m₁ ≫ O₂.m₃)
  let O₃ := Triangulated.someOctahedron' rfl hZ O₂.mem hF'
  -- the row of `F`
  have hFrow₀ := distTriang_of_iso₃ (rot_of_distTriang _ O₃.mem) (Triangle.π₃.mapIso eZ)
  have hmor : (O₂.m₁ ≫ w') ≫ (Triangle.π₃.mapIso eZ).hom = O₂.m₁ ≫ O₁.m₃ :=
    (Category.assoc _ _ _).trans (congrArg (O₂.m₁ ≫ ·) hw')
  obtain ⟨δF', hFrow⟩ : ∃ δF', Triangle.mk O₃.m₃ (O₂.m₁ ≫ O₁.m₃) δF' ∈ distTriang D :=
    ⟨_, hmor ▸ hFrow₀⟩
  have hpF : O₂.m₁ ≫ O₁.m₃ = H.adjoint qF := by
    have h₄ : O₁.m₃ ≫ H.iStar.map iIb = w ≫ H.adjoint q := O₁.comm₄
    have h₅ : O₂.m₁ ≫ w = a := O₂.comm₁
    have key : (O₂.m₁ ≫ O₁.m₃) ≫ H.iStar.map iIb = H.adjoint qF ≫ H.iStar.map iIb := by
      rw [Category.assoc, h₄, ← Category.assoc, h₅, comp_adjoint, ← hfac, adjoint_comp_map]
    have key' := congrArg (H.adj.homEquiv _ _).symm key
    rw [H.adj.homEquiv_naturality_right_symm, H.adj.homEquiv_naturality_right_symm,
      Equiv.symm_apply_apply] at key'
    have := eq_of_comp_eq_of_isShortExact' (H := H) hπ hFκ key'
    rw [← this]
    exact ((H.adj.homEquiv _ _).apply_symm_apply _).symm
  rw [hpF] at hFrow
  obtain ⟨hF'R, hgenF, -⟩ := H.elementaryModification_mem hqF hFrow
  -- the commutative square and the third morphism
  have hsq : a' ≫ s = O₃.m₃ ≫ a := by
    have h₁ : O₁.m₁ ≫ w = s := O₁.comm₁
    have h₂ : O₂.m₁ ≫ w = a := O₂.comm₁
    have h₄ : O₃.m₃ ≫ O₂.m₁ = a' ≫ O₁.m₁ := O₃.comm₄
    calc a' ≫ s = (a' ≫ O₁.m₁) ≫ w := by rw [Category.assoc, h₁]
      _ = O₃.m₃ ≫ a := by rw [← h₄, Category.assoc, h₂]
  obtain ⟨c₃, hc₃, hc₃'⟩ := complete_distinguished_triangle_morphism _ _ hF' hT O₃.m₃ s hsq
  let φ : Triangle.mk a' (O₁.m₁ ≫ O₂.m₃) δF ⟶ Triangle.mk a b c :=
    { hom₁ := O₃.m₃, hom₂ := s, hom₃ := c₃, comm₁ := hsq, comm₂ := hc₃, comm₃ := hc₃' }
  have hgens := (H.elementaryModification_mem hq hs).2.1
  have hgen₃ : IsIso (H.gen.map c₃) :=
    isIso₃_of_isIso₁₂ (H.gen.mapTriangle.map φ) (H.gen.map_distinguished _ hF')
      (H.gen.map_distinguished _ hT) hgenF hgens
  refine ⟨F', Q', a', _, δF, O₃.m₃, c₃, hF', hF'R, hQ', hsq, hc₃, hc₃', hgenF, hgen₃⟩

end DVRFibreHypotheses

end CategoryTheory.Triangulated
