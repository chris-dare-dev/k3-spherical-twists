/-
Copyright (c) 2026 Chris Dare. All rights reserved.
Released under the MIT license.
-/
import K3Twists.CategoryTheory.Triangulated.StabilityCondition.MassAdditivity
import K3Twists.CategoryTheory.Triangulated.StabilityCondition.MassDefect
import K3Twists.CategoryTheory.Triangulated.StabilityCondition.Mass.Parameter
import K3Twists.CategoryTheory.Triangulated.StabilityCondition.Weak.Foundation.Slicing.ConeHNStrict

/-!
# Reassembly of the mass along a chain

Let `0 = F₀ → F₁ → ⋯ → F_n = E` be a chain of maps with cones `D_i`, given as a Postnikov tower of
`E` with distinguished triangles `F_{i-1} → F_i → D_i → F_{i-1}⟦1⟧`. By Ikeda subadditivity each
step has a nonnegative defect `m(F_{i-1}) + m(D_i) - m(F_i)`, and these defects add up to
`Σ_i m(D_i) - m(E)` (`PreStabilityCondition.WithClassMap.sum_massDefect_eq`). So

  `m(E) ≤ Σ_i m(D_i)`, with equality exactly when for every `i` and every `t` the cut composite
  `(D_i)_{≥t} → D_i → F_{i-1}⟦1⟧ → (F_{i-1})_{<t}⟦1⟧` vanishes

(`PreStabilityCondition.WithClassMap.mass_le_sum_of_postnikovTower`,
`PreStabilityCondition.WithClassMap.mass_eq_sum_iff_forall_cutVanishes`): the iterated form of
the criterion for one triangle
(`PreStabilityCondition.WithClassMap.forall_cutVanishes_iff_mass_eq_add`).

**The filtrations by phase.** For a real `φ`, the *part of phase `φ`* of an object `G` is
`G_φ = (G_{≥φ})_{≤φ}`; it lies in `P(φ)` and is unique up to isomorphism (`Slicing.IsPhasePart`).
It is the HN factor of phase `φ` (zero if there is none); this identification is not stated
here. When the cut composites of a distinguished
triangle `U → E → Q → U⟦1⟧` vanish, the parts of phase `φ` form a distinguished triangle
`U_φ → E_φ → Q_φ → U_φ⟦1⟧` in `P(φ)` (`Slicing.exists_isPhasePart_triangle`; Bapat–Deopurkar–
Licata, Proposition A.9). Along a chain with `m(E) = Σ_i m(D_i)` this gives, for every `φ`, a
filtration `0 = (F₀)_φ → (F₁)_φ → ⋯ → (F_n)_φ = E_φ` in `P(φ)` with successive quotients
`(D_1)_φ, …, (D_n)_φ` (`Slicing.exists_isPhasePart_filtration`,
`PreStabilityCondition.WithClassMap.exists_isPhasePart_filtration_of_mass_eq_sum`).

Mathlib has no `3 × 3` lemma, and the triangle of parts of phase `φ` is not obtained from one:
the triangle is first truncated at the cut `(≥ φ, < φ)` (`Slicing.cut_criterion`); an octahedron
and `Slicing.forall_cutVanishesGt_iff` show that the truncated triangle has a vanishing cut
composite at the strict cut `φ`; and a second octahedron, on the composite
`(U_{≥φ})_{≤φ} → E' → E'_{≤φ}` with `E' = cofib(U_{>φ} → E_{≥φ})`, gives the triangle of the
`(> φ, ≤ φ)` bottoms of the truncated triangle.

## Main definitions

* `Slicing.IsPhasePart`: `X` is the part of phase `φ` of `E`.
* `PreStabilityCondition.WithClassMap.massDefect`: the defect of one step of a chain.

## Main results

* `PreStabilityCondition.WithClassMap.sum_massDefect_eq`
* `PreStabilityCondition.WithClassMap.mass_le_sum_of_postnikovTower`
* `PreStabilityCondition.WithClassMap.mass_eq_sum_iff_forall_cutVanishes`
* `Slicing.exists_isPhasePart_triangle`: the parts of phase `φ` of a rectifiable triangle.
* `Slicing.exists_isPhasePart_filtration`,
  `PreStabilityCondition.WithClassMap.exists_isPhasePart_filtration_of_mass_eq_sum`: the
  filtration of `E_φ` by the `(D_i)_φ`.

## References

* A. Bapat, A. Deopurkar, A. Licata, *Spherical objects and stability conditions on 2-CY quiver
  categories*, arXiv:2006.15722, Appendix A (rectifiable triangles).

## Tags

mass, Postnikov tower, cut, reassembly, phase, octahedron
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated

universe u v u'

namespace CategoryTheory.Triangulated

variable {C : Type u} [Category.{v} C] [Limits.HasZeroObject C] [HasShift C ℤ]
  [Preadditive C] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] [IsTriangulated C]

/-! ### The part of phase `φ` -/

namespace Slicing

/-- `X` is a **part of phase `φ`** of `E`: `X = (E_{≥φ})_{≤φ}`. There are a coreflection
`E₁ → E` into `P(≥ φ)` and a distinguished triangle `E₁ → X → V⟦1⟧ → E₁⟦1⟧` with `V` of phases
above `φ` and `X` of phases at most `φ` (the rotation of the `(> φ, ≤ φ)` truncation
`V → E₁ → X` of `E₁`). Such an `X` lies in `P(φ)` (`Slicing.IsPhasePart.semistable`), exists
(`Slicing.exists_isPhasePart`) and is unique up to isomorphism
(`Slicing.IsPhasePart.nonempty_iso`). -/
def IsPhasePart (s : Slicing C) (φ : ℝ) (E X : C) : Prop :=
  ∃ (E₁ V : C) (ι : E₁ ⟶ E) (π : E₁ ⟶ X) (w : X ⟶ V⟦(1 : ℤ)⟧) (k : V⟦(1 : ℤ)⟧ ⟶ E₁⟦(1 : ℤ)⟧),
    (s.geProp C φ).IsCoreflection ι ∧ Triangle.mk π w k ∈ distTriang C ∧ s.gtProp C φ V ∧
      s.leProp C φ X

variable {s : Slicing C} {φ : ℝ}

/-- A part of phase `φ` is semistable of phase `φ`. -/
theorem IsPhasePart.semistable {E X : C} (h : s.IsPhasePart φ E X) : s.P φ X := by
  obtain ⟨E₁, V, ι, π, w, k, hι, hT, hV, hX⟩ := h
  exact s.semistable_of_geProp_of_leProp
    (s.geProp_ext₂ hT hι.prop (s.geProp_of_gtProp C _ (s.gtProp_shift_one hV))) hX

/-- Every object has a part of phase `φ`. -/
theorem exists_isPhasePart (s : Slicing C) (φ : ℝ) (E : C) : ∃ X, s.IsPhasePart φ E X := by
  obtain ⟨E₁, ι, hι⟩ := s.exists_isCoreflection_geProp φ E
  obtain ⟨V, X, k, π, w, hT, hV, hX⟩ := s.exists_split_gtProp_leProp φ E₁
  exact ⟨X, E₁, V, ι, π, w, -k⟦(1 : ℤ)⟧', hι, rot_of_distTriang _ hT, hV, hX⟩

omit [IsTriangulated C] in
/-- In a triangle `E₁ → X → V⟦1⟧ → E₁⟦1⟧` with `V` of phases above `φ`, composition with
`E₁ → X` is a bijection `Hom(X, S) ≃ Hom(E₁, S)` for `S` of phases at most `φ`. -/
private lemma comp_bijective_of_rotTriang {E₁ X V : C} {π : E₁ ⟶ X} {w : X ⟶ V⟦(1 : ℤ)⟧}
    {k : V⟦(1 : ℤ)⟧ ⟶ E₁⟦(1 : ℤ)⟧} (hT : Triangle.mk π w k ∈ distTriang C)
    (hV : s.gtProp C φ V) {S : C} (hS : s.leProp C φ S) :
    Function.Bijective fun g : X ⟶ S => π ≫ g := by
  constructor
  · intro g g' hg
    simp only at hg
    obtain ⟨y, hy⟩ := Triangle.yoneda_exact₂ _ hT (g - g')
      (show π ≫ (g - g') = 0 by rw [Preadditive.comp_sub, hg, sub_self])
    rw [s.hom_eq_zero_of_gtProp_leProp (s.gtProp_shift_one hV) hS y, comp_zero,
      sub_eq_zero] at hy
    exact hy
  · intro f
    have hV' : s.gtProp C φ ((V⟦(1 : ℤ)⟧)⟦(-1 : ℤ)⟧) :=
      (s.gtProp C φ).prop_of_iso
        ((shiftFunctorCompIsoId C (1 : ℤ) (-1) (by norm_num)).app V).symm hV
    obtain ⟨g, hg⟩ := Triangle.yoneda_exact₂ _ (inv_rot_of_distTriang _ hT) f
      (s.hom_eq_zero_of_gtProp_leProp hV' hS _)
    exact ⟨g, hg.symm⟩

omit [IsTriangulated C] in
/-- **Uniqueness.** Two parts of phase `φ` of `E` are isomorphic. -/
theorem IsPhasePart.nonempty_iso {E X X' : C} (h : s.IsPhasePart φ E X)
    (h' : s.IsPhasePart φ E X') : Nonempty (X ≅ X') := by
  obtain ⟨E₁, V, ι, π, w, k, hι, hT, hV, hX⟩ := h
  obtain ⟨E₁', V', ι', π', w', k', hι', hT', hV', hX'⟩ := h'
  let e : E₁ ≅ E₁' := hι.isoOfIsCoreflection hι'
  have b := comp_bijective_of_rotTriang hT hV hX'
  have b' := comp_bijective_of_rotTriang hT' hV' hX
  obtain ⟨a, ha⟩ := b.2 (e.hom ≫ π')
  obtain ⟨a', ha'⟩ := b'.2 (e.inv ≫ π)
  simp only at ha ha'
  refine ⟨⟨a, a', ?_, ?_⟩⟩
  · apply (comp_bijective_of_rotTriang hT hV hX).1
    simp only [reassoc_of% ha, ha', Iso.hom_inv_id_assoc, Category.comp_id]
  · apply (comp_bijective_of_rotTriang hT' hV' hX').1
    simp only [reassoc_of% ha', ha, Iso.inv_hom_id_assoc, Category.comp_id]

omit [IsTriangulated C] in
/-- A part of phase `φ` of `E` is one of any object isomorphic to `E`. -/
theorem IsPhasePart.of_iso {E E' X : C} (h : s.IsPhasePart φ E X) (e : E ≅ E') :
    s.IsPhasePart φ E' X := by
  obtain ⟨E₁, V, ι, π, w, k, hι, hT, hV, hX⟩ := h
  refine ⟨E₁, V, ι ≫ e.hom, π, w, k, ⟨hι.prop, fun A hA ↦ ?_⟩, hT, hV, hX⟩
  have hb : Function.Bijective fun g : A ⟶ E => g ≫ e.hom :=
    ⟨fun g g' hg ↦ by simpa using congrArg (· ≫ e.inv) hg, fun y ↦ ⟨y ≫ e.inv, by simp⟩⟩
  have := hb.comp (hι.bijective hA)
  convert this using 1
  funext g
  simp

omit [IsTriangulated C] in
/-- The part of phase `φ` of a zero object is zero. -/
theorem IsPhasePart.isZero {E X : C} (h : s.IsPhasePart φ E X) (hE : IsZero E) : IsZero X := by
  obtain ⟨E₁, V, ι, π, w, k, hι, hT, hV, hX⟩ := h
  have hE₁ : IsZero E₁ :=
    (IsZero.iff_id_eq_zero _).2 (hι.hom_ext hι.prop (hE.eq_of_tgt _ _))
  have : IsIso w := (Triangle.isZero₁_iff_isIso₂ _ hT).1 hE₁
  refine (IsZero.iff_id_eq_zero _).2 ?_
  rw [← IsIso.hom_inv_id w, s.hom_eq_zero_of_gtProp_leProp (s.gtProp_shift_one hV) hX (inv w),
    comp_zero]

omit [HasZeroObject C] [HasShift C ℤ] [Preadditive C] [∀ n : ℤ, (shiftFunctor C n).Additive]
  [Pretriangulated C] [IsTriangulated C] in
/-- A coreflection into `P` followed by a coreflection into a larger class `P'` is a coreflection
into `P`. -/
private lemma isCoreflection_comp_of_le {P P' : ObjectProperty C} (hle : P ≤ P') {A B D : C}
    {ε₁ : A ⟶ B} {ε₂ : B ⟶ D} (h₁ : P.IsCoreflection ε₁) (h₂ : P'.IsCoreflection ε₂) :
    P.IsCoreflection (ε₁ ≫ ε₂) := by
  refine ⟨h₁.prop, fun X hX ↦ ?_⟩
  have := (h₂.bijective (hle _ hX)).comp (h₁.bijective hX)
  convert this using 1
  funext g
  simp

/-- **The bottoms of a triangle at a strict cut.** Let `U → E → Q →δ U⟦1⟧` be distinguished, let
`V → U → W` be the `(> t, ≤ t)` truncation of `U` and `Q₁ → Q → Q₂` that of `Q`, and suppose the
cut composite `Q₁ → Q → U⟦1⟧ → W⟦1⟧` vanishes. Then there are `(> t, ≤ t)` truncations
`E → X_E` and `Q → X_Q` (given as rotated triangles) and a distinguished triangle
`W → X_E → X_Q → W⟦1⟧`. The proof is the octahedron of `W → E' → E'_{≤t}`, where
`E' = cofib(V → E)`. -/
private theorem exists_bottom_triangle (s : Slicing C) {t : ℝ} {U E Q : C} {u : U ⟶ E}
    {e : E ⟶ Q} {δ : Q ⟶ U⟦(1 : ℤ)⟧} (hT : Triangle.mk u e δ ∈ distTriang C)
    {V W : C} {k : V ⟶ U} {π : U ⟶ W} {ε : W ⟶ V⟦(1 : ℤ)⟧}
    (hU : Triangle.mk k π ε ∈ distTriang C) (hV : s.gtProp C t V) (hW : s.leProp C t W)
    {Q₁ Q₂ : C} {ιQ : Q₁ ⟶ Q} {πQ : Q ⟶ Q₂} {εQ : Q₂ ⟶ Q₁⟦(1 : ℤ)⟧}
    (hQ : Triangle.mk ιQ πQ εQ ∈ distTriang C) (hQ₁ : s.gtProp C t Q₁)
    (hQ₂ : s.leProp C t Q₂) (hd : ιQ ≫ δ ≫ π⟦(1 : ℤ)⟧' = 0) :
    ∃ (XE XQ VE VQ : C) (pE : E ⟶ XE) (wE : XE ⟶ VE⟦(1 : ℤ)⟧) (kE : VE⟦(1 : ℤ)⟧ ⟶ E⟦(1 : ℤ)⟧)
      (pQ : Q ⟶ XQ) (wQ : XQ ⟶ VQ⟦(1 : ℤ)⟧) (kQ : VQ⟦(1 : ℤ)⟧ ⟶ Q⟦(1 : ℤ)⟧)
      (f : W ⟶ XE) (g : XE ⟶ XQ) (h : XQ ⟶ W⟦(1 : ℤ)⟧),
      Triangle.mk pE wE kE ∈ distTriang C ∧ s.gtProp C t VE ∧ s.leProp C t XE ∧
        Triangle.mk pQ wQ kQ ∈ distTriang C ∧ s.gtProp C t VQ ∧ s.leProp C t XQ ∧
          Triangle.mk f g h ∈ distTriang C := by
  obtain ⟨E', p, w, m₁, m₃, hE', hM, -, -, -, -⟩ := exists_cofib_triangles hT hU
  obtain ⟨E'₁, E'₂, ι', π', ε', hS, h₁, h₂⟩ := s.exists_split_gtProp_leProp t E'
  have hι' := s.isCoreflection_gtProp_of_triangle hS h₁ h₂
  have hιQ := s.isCoreflection_gtProp_of_triangle hQ hQ₁ hQ₂
  let κ : E'₁ ⟶ Q₁ := hιQ.lift h₁ (ι' ≫ m₃)
  have hκ : κ ≫ ιQ = ι' ≫ m₃ := hιQ.lift_comp h₁ _
  have : IsIso κ := (s.isIso_cutMap_iff_gtProp hM hW hι' hιQ hκ).2 hd
  obtain ⟨E₁, f', g', ιE, w', -, hB₂, -, -, hE₁, -⟩ := s.exists_gtProp_pullback hE' hV hS h₁ h₂
  obtain ⟨N, v₁₃, w₁₃, h₁₃⟩ := distinguished_cocone_triangle (m₁ ≫ π')
  let o := Triangulated.someOctahedron rfl hM (rot_of_distTriang _ hS) h₁₃
  have hN : s.leProp C t N := by
    refine s.leProp_iff_hom_eq_zero.2 fun X hX f ↦ ?_
    have h0 : o.m₃ ≫ (-ι'⟦(1 : ℤ)⟧') ≫ m₃⟦(1 : ℤ)⟧' = 0 := comp_distTriang_mor_zero₂₃ _ o.mem
    have h3 : (f ≫ o.m₃) ≫ (ι' ≫ m₃)⟦(1 : ℤ)⟧' = 0 := by
      calc (f ≫ o.m₃) ≫ (ι' ≫ m₃)⟦(1 : ℤ)⟧' =
          -(f ≫ o.m₃ ≫ (-ι'⟦(1 : ℤ)⟧') ≫ m₃⟦(1 : ℤ)⟧') := by simp
        _ = 0 := by rw [h0, comp_zero, neg_zero]
    have h4 : ((f ≫ o.m₃) ≫ κ⟦(1 : ℤ)⟧') ≫ ιQ⟦(1 : ℤ)⟧' = 0 := by
      rw [Category.assoc, ← Functor.map_comp, hκ, h3]
    obtain ⟨y, hy⟩ := Triangle.coyoneda_exact₁ _ hQ _ h4
    rw [s.hom_eq_zero_of_gtProp_leProp hX hQ₂ y, zero_comp] at hy
    have h5 : f ≫ o.m₃ = 0 := (cancel_mono (κ⟦(1 : ℤ)⟧')).1 (by rw [hy, zero_comp])
    obtain ⟨g, hg⟩ := Triangle.coyoneda_exact₂ _ o.mem f h5
    have hg' : g = hιQ.lift hX g ≫ inv κ ≫ ι' ≫ m₃ := by
      rw [← hκ, IsIso.inv_hom_id_assoc, hιQ.lift_comp]
    have h00 : ι' ≫ π' = 0 := comp_distTriang_mor_zero₁₂ _ hS
    change f = g ≫ o.m₁ at hg
    have hc1 : m₃ ≫ o.m₁ = π' ≫ v₁₃ := o.comm₁
    rw [hg, hg', Category.assoc, Category.assoc, Category.assoc, hc1, reassoc_of% h00,
      zero_comp, comp_zero, comp_zero]
  exact ⟨E'₂, N, E₁, E'₁, p ≫ π', w', -ιE⟦(1 : ℤ)⟧', o.m₁, o.m₃, _, m₁ ≫ π', v₁₃, w₁₃,
    rot_of_distTriang _ hB₂, hE₁, h₂, o.mem, h₁, hN, h₁₃⟩

/-- **The parts of phase `φ` of a rectifiable triangle form a triangle.** Let
`U → E → Q →δ U⟦1⟧` be distinguished with all cut composites `Q_{≥t} → Q → U⟦1⟧ → U_{<t}⟦1⟧`
zero. For every real `φ` there are parts of phase `φ` of `U`, `E`, `Q` (in `P(φ)`) forming a
distinguished triangle `U_φ → E_φ → Q_φ → U_φ⟦1⟧`: a short exact sequence in the abelian
category `P(φ)` (Bapat–Deopurkar–Licata, Proposition A.9).

The proof truncates the triangle at `(≥ φ, < φ)` (`Slicing.cut_criterion`), shows that the
truncated triangle has a vanishing cut composite at the strict cut `φ` (an octahedron and
`Slicing.forall_cutVanishesGt_iff`), and takes its bottoms at that cut. -/
theorem exists_isPhasePart_triangle (s : Slicing C) (φ : ℝ) {U E Q : C} {u : U ⟶ E}
    {e : E ⟶ Q} {δ : Q ⟶ U⟦(1 : ℤ)⟧} (hT : Triangle.mk u e δ ∈ distTriang C)
    (hcut : ∀ t, s.CutVanishes t δ) :
    ∃ (XU XE XQ : C) (f : XU ⟶ XE) (g : XE ⟶ XQ) (h : XQ ⟶ XU⟦(1 : ℤ)⟧),
      s.IsPhasePart φ U XU ∧ s.IsPhasePart φ E XE ∧ s.IsPhasePart φ Q XQ ∧
        Triangle.mk f g h ∈ distTriang C := by
  obtain ⟨U₁, U₂, ιU, πU, εU, hU, hU₁, hU₂⟩ := s.exists_split_geProp_ltProp φ U
  obtain ⟨Q₁, ιQ, hιQ⟩ := s.exists_isCoreflection_geProp φ Q
  obtain ⟨E₁, ιE, hιE⟩ := s.exists_isCoreflection_geProp φ E
  have hιU := s.isCoreflection_geProp_of_top hU hU₁ hU₂
  obtain ⟨U₁', U₂', ιU', πU', εU', Q₁', ιQ', hU', hU₁', -, hQ', h0⟩ := hcut φ
  have hd : ιQ ≫ δ ≫ πU⟦(1 : ℤ)⟧' = 0 :=
    cut_comp_eq_zero_of_factor δ hU' πU (s.zero_of_geProp_ltProp_at C φ hU₁' hU₂ _) ιQ' ιQ
      (hQ'.lift hιQ.prop ιQ) (hQ'.lift_comp _ _) h0
  obtain ⟨a, b, c, hT₁, -, -, hc⟩ := ((s.cut_criterion hT hU hU₁ hU₂ hιQ hιE).out 1 3).1 hd
  obtain ⟨V, W, k, π₁, ε₁, hV₁, hV, hW⟩ := s.exists_split_gtProp_leProp φ U₁
  obtain ⟨Q₁₁, Q₁₂, q, πq, εq, hq, hq₁, hq₂⟩ := s.exists_split_gtProp_leProp φ Q₁
  have hd₁ : q ≫ c ≫ π₁⟦(1 : ℤ)⟧' = 0 := by
    obtain ⟨R, v₁₃, w₁₃, h₁₃⟩ := distinguished_cocone_triangle (k ≫ ιU)
    let o := Triangulated.someOctahedron rfl hV₁ hU h₁₃
    have hgt : (s.gtProp C φ).IsCoreflection (k ≫ ιU) :=
      isCoreflection_comp_of_le (s.geProp_of_gtProp C)
        (s.isCoreflection_gtProp_of_triangle hV₁ hV hW) hιU
    obtain ⟨A₁, A₂, ιA, πA, εA, B₁, ιB, hA, hA₁, -, hB, h0'⟩ :=
      (s.forall_cutVanishesGt_iff δ).2 hcut φ
    have h00 : k ≫ ιU ≫ v₁₃ = 0 := by simpa using comp_distTriang_mor_zero₁₂ _ h₁₃
    have hz : (q ≫ ιQ) ≫ δ ≫ v₁₃⟦(1 : ℤ)⟧' = 0 :=
      cut_comp_eq_zero_of_factor δ hA v₁₃
        (by rw [← hgt.lift_comp hA₁ ιA, Category.assoc, Category.assoc, h00, comp_zero]) ιB (q ≫ ιQ)
        (hB.lift hq₁ (q ≫ ιQ)) (hB.lift_comp _ _) h0'
    have h5 : (q ≫ c ≫ π₁⟦(1 : ℤ)⟧') ≫ o.m₁⟦(1 : ℤ)⟧' = 0 := by
      have hc1 : π₁ ≫ o.m₁ = ιU ≫ v₁₃ := o.comm₁
      rw [Category.assoc, Category.assoc, ← Functor.map_comp, hc1, Functor.map_comp,
        reassoc_of% hc]
      simpa using hz
    obtain ⟨y, hy⟩ := Triangle.coyoneda_exact₁ _ o.mem _ h5
    rw [hy, s.zero_of_geProp_ltProp_at C φ (s.geProp_of_gtProp C _ hq₁) hU₂ y, zero_comp]
  obtain ⟨XE, XQ, VE, VQ, pE, wE, kE, pQ, wQ, kQ, f, g, h, hE, hVE, hXE, hQ, hVQ, hXQ, hF⟩ :=
    exists_bottom_triangle s hT₁ hV₁ hV hW hq hq₁ hq₂ hd₁
  exact ⟨W, XE, XQ, f, g, h, ⟨U₁, V, ιU, π₁, ε₁, -k⟦(1 : ℤ)⟧', hιU, rot_of_distTriang _ hV₁,
    hV, hW⟩, ⟨E₁, VE, ιE, pE, wE, kE, hιE, hE, hVE, hXE⟩,
    ⟨Q₁, VQ, ιQ, pQ, wQ, kQ, hιQ, hQ, hVQ, hXQ⟩, hF⟩

/-- **The filtration of the part of phase `φ` along a rectifiable chain.** Let
`0 = F₀ → F₁ → ⋯ → F_n = E` be a chain with cones `D_i` (a Postnikov tower of `E`) all of whose
steps have vanishing cut composites. For every real `φ`, the parts of phase `φ` `X_j` of the `F_j`
and `Y_i` of the `D_i` lie in `P(φ)`, `X_0 = 0`, `X_n` is the part of phase `φ` of `E`, and each
step gives a distinguished triangle `X_{i-1} → X_i → Y_i → X_{i-1}⟦1⟧`: `E_φ` has a filtration in
`P(φ)` with successive quotients `(D_1)_φ, …, (D_n)_φ`. -/
theorem exists_isPhasePart_filtration (s : Slicing C) {E : C} (T : PostnikovTower C E)
    (hcut : ∀ i t, s.CutVanishes t (T.triangle i).mor₃) (φ : ℝ) :
    ∃ (X : Fin (T.n + 1) → C) (Y : Fin T.n → C),
      (∀ j, s.IsPhasePart φ (T.chain.obj j) (X j)) ∧ (∀ i, s.IsPhasePart φ (T.factor i) (Y i)) ∧
        (∀ j, s.P φ (X j)) ∧ IsZero (X 0) ∧ s.IsPhasePart φ E (X (Fin.last T.n)) ∧
          ∀ i : Fin T.n, ∃ (f : X i.castSucc ⟶ X i.succ) (g : X i.succ ⟶ Y i)
            (h : Y i ⟶ (X i.castSucc)⟦(1 : ℤ)⟧), Triangle.mk f g h ∈ distTriang C := by
  choose X hX using fun j : Fin (T.n + 1) ↦ s.exists_isPhasePart φ (T.chain.obj j)
  choose Y hY using fun i : Fin T.n ↦ s.exists_isPhasePart φ (T.factor i)
  refine ⟨X, Y, hX, hY, fun j ↦ (hX j).semistable, (hX 0).isZero T.base_isZero,
    (hX _).of_iso (Classical.choice T.top_iso), fun i ↦ ?_⟩
  obtain ⟨XU, XE, XQ, f, g, h, hU, hE, hQ, hF⟩ :=
    s.exists_isPhasePart_triangle φ (u := (T.triangle i).mor₁) (e := (T.triangle i).mor₂)
      (T.triangle_dist i) (hcut i)
  obtain ⟨e₁⟩ := T.triangle_obj₁ i
  obtain ⟨e₂⟩ := T.triangle_obj₂ i
  obtain ⟨eU⟩ := (hX i.castSucc).nonempty_iso (hU.of_iso e₁)
  obtain ⟨eE⟩ := (hX i.succ).nonempty_iso (hE.of_iso e₂)
  obtain ⟨eQ⟩ := (hY i).nonempty_iso hQ
  refine ⟨eU.hom ≫ f ≫ eE.inv, eE.hom ≫ g ≫ eQ.inv, eQ.hom ≫ h ≫ eU.inv⟦(1 : ℤ)⟧',
    isomorphic_distinguished _ hF _ (Triangle.isoMk _ _ eU eE eQ (by simp) (by simp) ?_)⟩
  simp only [Triangle.mk_mor₃, Category.assoc, ← Functor.map_comp, Iso.inv_hom_id,
    Functor.map_id, Category.comp_id]

end Slicing

namespace PreStabilityCondition.WithClassMap

variable {Λ : Type u'} [AddCommGroup Λ] {v : K₀ C →+ Λ} (σ : WithClassMap C v)

/-- The defect `m(F_{i-1}) + m(D_i) - m(F_i)` of the `i`-th triangle of a Postnikov tower. -/
def massDefect {E : C} (T : PostnikovTower C E) (i : Fin T.n) : ℝ :=
  σ.mass (T.triangle i).obj₁ + σ.mass (T.factor i) - σ.mass (T.triangle i).obj₂

/-- Each defect is nonnegative (Ikeda subadditivity). -/
theorem massDefect_nonneg {E : C} (T : PostnikovTower C E) (i : Fin T.n) :
    0 ≤ σ.massDefect T i := by
  have := σ.mass_le_add_of_distTriang _ (T.triangle_dist i)
  simp only [massDefect, PostnikovTower.factor]
  linarith

omit [IsTriangulated C] in
/-- **The defects add up**: `Σ_i (m(F_{i-1}) + m(D_i) - m(F_i)) = Σ_i m(D_i) - m(E)`. -/
theorem sum_massDefect_eq {E : C} (T : PostnikovTower C E) :
    ∑ i, σ.massDefect T i = ∑ i, σ.mass (T.factor i) - σ.mass E := by
  classical
  have step : ∀ m (hm : m ≤ T.n), σ.mass (T.chain.obj' m (by omega)) =
      ∑ k : Fin T.n, if k.val < m then σ.mass (T.factor k) - σ.massDefect T k else 0 := by
    intro m
    induction m with
    | zero =>
      intro _
      exact (σ.mass_of_isZero T.base_isZero).trans (by simp)
    | succ m ih =>
      intro hm
      let k₀ : Fin T.n := ⟨m, by omega⟩
      obtain ⟨e₁⟩ := T.triangle_obj₁ k₀
      obtain ⟨e₂⟩ := T.triangle_obj₂ k₀
      have h₂ : σ.mass (T.chain.obj' (m + 1) (by omega)) =
          σ.mass (T.chain.obj' m (by omega)) + (σ.mass (T.factor k₀) - σ.massDefect T k₀) := by
        rw [← σ.mass_iso e₂, ← σ.mass_iso e₁]
        simp only [massDefect]
        ring
      rw [h₂, ih (by omega), show (∑ k : Fin T.n,
          if k.val < m + 1 then σ.mass (T.factor k) - σ.massDefect T k else 0) =
          ∑ k : Fin T.n, ((if k.val < m then σ.mass (T.factor k) - σ.massDefect T k else 0) +
            if k = k₀ then σ.mass (T.factor k) - σ.massDefect T k else 0) from
        Finset.sum_congr rfl fun k _ ↦ by
          by_cases h : k.val < m
          · have : k ≠ k₀ := fun h' ↦ by simp [h', k₀] at h
            simp [h, this, show k.val < m + 1 by omega]
          · by_cases h' : k = k₀
            · subst h'
              simp [k₀]
            · have : ¬ k.val < m + 1 := fun h'' ↦ h' (Fin.ext (by simp [k₀]; omega))
              simp [h, h', this]]
      rw [Finset.sum_add_distrib, Finset.sum_ite_eq' Finset.univ k₀]
      simp
  obtain ⟨eE⟩ := T.top_iso
  have h := step T.n le_rfl
  rw [σ.mass_iso eE] at h
  rw [h, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp [k.isLt]

/-- **The mass of `E` is at most the sum of the masses of the cones of a chain** ending at `E`. -/
theorem mass_le_sum_of_postnikovTower {E : C} (T : PostnikovTower C E) :
    σ.mass E ≤ ∑ i, σ.mass (T.factor i) := by
  have h := σ.sum_massDefect_eq T
  have := Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) ↦ σ.massDefect_nonneg T i
  linarith

/-- **Reassembly by phase.** For a chain `0 = F₀ → F₁ → ⋯ → F_n = E` with cones `D_i` (a Postnikov
tower of `E`), `m(E) = Σ_i m(D_i)` exactly when, for every `i` and every real `t`, the cut
composite `(D_i)_{≥t} → D_i → F_{i-1}⟦1⟧ → (F_{i-1})_{<t}⟦1⟧` vanishes. -/
theorem mass_eq_sum_iff_forall_cutVanishes {E : C} (T : PostnikovTower C E) :
    σ.mass E = ∑ i, σ.mass (T.factor i) ↔
      ∀ i t, σ.slicing.CutVanishes t (T.triangle i).mor₃ := by
  have hstep : ∀ i, (∀ t, σ.slicing.CutVanishes t (T.triangle i).mor₃) ↔
      σ.massDefect T i = 0 := fun i ↦ by
    rw [σ.forall_cutVanishes_iff_mass_eq_add (T.triangle_dist i)]
    simp only [massDefect, PostnikovTower.factor]
    constructor <;> intro h <;> linarith
  rw [forall_congr' hstep]
  have h := σ.sum_massDefect_eq T
  constructor
  · intro hE i
    exact (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ σ.massDefect_nonneg T i).1
      (by linarith) i (Finset.mem_univ _)
  · intro h0
    have : ∑ i, σ.massDefect T i = 0 := Finset.sum_eq_zero fun i _ ↦ h0 i
    linarith

/-- **Reassembly by phase, the filtrations.** If `m(E) = Σ_i m(D_i)` for a chain
`0 = F₀ → ⋯ → F_n = E` with cones `D_i`, then for every real `φ` the part of phase `φ` of `E` has a
filtration in `P(φ)` with successive quotients the parts of phase `φ` of `D_1, …, D_n`
(`Slicing.exists_isPhasePart_filtration`). -/
theorem exists_isPhasePart_filtration_of_mass_eq_sum {E : C} (T : PostnikovTower C E)
    (hm : σ.mass E = ∑ i, σ.mass (T.factor i)) (φ : ℝ) :
    ∃ (X : Fin (T.n + 1) → C) (Y : Fin T.n → C),
      (∀ j, σ.slicing.IsPhasePart φ (T.chain.obj j) (X j)) ∧
        (∀ i, σ.slicing.IsPhasePart φ (T.factor i) (Y i)) ∧ (∀ j, σ.slicing.P φ (X j)) ∧
          IsZero (X 0) ∧ σ.slicing.IsPhasePart φ E (X (Fin.last T.n)) ∧
            ∀ i : Fin T.n, ∃ (f : X i.castSucc ⟶ X i.succ) (g : X i.succ ⟶ Y i)
              (h : Y i ⟶ (X i.castSucc)⟦(1 : ℤ)⟧), Triangle.mk f g h ∈ distTriang C :=
  σ.slicing.exists_isPhasePart_filtration T ((σ.mass_eq_sum_iff_forall_cutVanishes T).1 hm) φ

end PreStabilityCondition.WithClassMap

end CategoryTheory.Triangulated
