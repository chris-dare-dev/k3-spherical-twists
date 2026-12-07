/-
Copyright (c) 2026 Chris Dare. All rights reserved.
Released under the MIT license.
-/
import K3Twists.CategoryTheory.Triangulated.ExtComparison
import K3Twists.CategoryTheory.Triangulated.SerreFunctor.CompositionTrace
import K3Twists.CategoryTheory.Triangulated.SerreFunctor.Objects
import K3Twists.CategoryTheory.Triangulated.StabilityCondition.Weak.Foundation.Slicing.Schur

/-!
# The Euler form on a slice of a 2-Calabi–Yau category

Let `σ = (Z, P)` be a prestability condition with class map `v : K₀ C → Λ` on a `k`-linear
triangulated category with a Serre functor `S`, and let `q` be a bilinear form on `Λ` through
which the Euler form descends with Mukai's sign, `χ(E, F) = -q(v E, v F)`.

* `hom_shift_eq_zero_of_neg`: between two objects of one slice `P(φ)` there are no morphisms of
  negative degree.
* `finrank_ext_one_eq_of_semistable`: **for `E, F` in `P(φ)` with `S E ≅ E⟦2⟧`,
  `dim Hom(E, F⟦1⟧) = dim Hom(E, F) + dim Hom(F, E) + q(v E, v F)`.** By Serre duality the Euler
  sum has only the degrees `0, 1, 2`, and degree two is dual to `Hom(F, E)`.
* `IsSphericalObject.euler_self`: a `2`-spherical object has `χ(S, S) = 2`.
* `classOf_eq_of_extensionClosure`: an iterated extension of `S₁` and `S₂` has class
  `d₁ v(S₁) + d₂ v(S₂)` with `d₁, d₂ ≥ 0`, its **dimension vector**.
* `finrank_ext_one_eq_wall`: **the Euler form of the wall category.** Let `S₁, S₂` be
  non-isomorphic `2`-spherical objects stable of phase `φ` and `g = dim Hom(S₁, S₂⟦1⟧)`. For
  objects `E, F` of `P(φ)` with dimension vectors `d, e` and `S E ≅ E⟦2⟧`,
  `dim Hom(E, F⟦1⟧) = dim Hom(E, F) + dim Hom(F, E) - χ(d, e)`, where
  `χ(d, e) = 2d₁e₁ + 2d₂e₂ - g(d₁e₂ + d₂e₁)`; in particular
  `dim Hom(E, E⟦1⟧) = 2 dim Hom(E, E) - 2(d₁² + d₂² - g d₁d₂)`.

## Tags

Euler form, Serre duality, spherical object, stability condition, wall, dimension vector
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated Module

universe w v u u'

namespace CategoryTheory.Triangulated

variable {C : Type u} [Category.{v} C] [HasZeroObject C] [HasShift C ℤ]
  [Preadditive C] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]

namespace Slicing

/-- **No morphisms of negative degree inside a slice**: for `E, F` of phase `φ` and `i < 0`,
every `E → F⟦i⟧` vanishes, since `F⟦i⟧` has phase `φ + i < φ`. -/
theorem hom_shift_eq_zero_of_neg (s : Slicing C) {φ : ℝ} {E F : C} (hE : s.P φ E)
    (hF : s.P φ F) {i : ℤ} (hi : i < 0) (f : E ⟶ F⟦i⟧) : f = 0 :=
  s.hom_vanishing φ (φ + i) E (F⟦i⟧) (by linarith [show (i : ℝ) < 0 by exact_mod_cast hi])
    hE ((s.shift_int C φ F i).1 hF) f

end Slicing

/-! ### Iterated extensions and dimension vectors -/

section DimVec

variable {Λ : Type u'} [AddCommGroup Λ] (v : K₀ C →+ Λ)

/-- **The dimension vector of an iterated extension.** Every object of the extension closure of
`{S₁, S₂}` has class `d₁ v(S₁) + d₂ v(S₂)` for some natural numbers `d₁, d₂`. -/
theorem classOf_eq_of_extensionClosure {S₁ S₂ E : C}
    (hE : ObjectProperty.extensionClosure (fun X ↦ X = S₁ ∨ X = S₂) E) :
    ∃ d₁ d₂ : ℕ, classOf C v E = d₁ • classOf C v S₁ + d₂ • classOf C v S₂ := by
  induction hE with
  | of_prop hX =>
    rcases hX with rfl | rfl
    · exact ⟨1, 0, by simp⟩
    · exact ⟨0, 1, by simp⟩
  | of_isZero hX => exact ⟨0, 0, by simp [classOf_isZero C v hX]⟩
  | ext T hT _ _ ih₁ ih₃ =>
    obtain ⟨a₁, a₂, ha⟩ := ih₁
    obtain ⟨b₁, b₂, hb⟩ := ih₃
    refine ⟨a₁ + b₁, a₂ + b₂, ?_⟩
    rw [classOf_triangle C v T hT, ha, hb, add_nsmul, add_nsmul]
    abel

end DimVec

/-! ### Euler sums -/

section Euler

variable (k : Type w) [Field k] [Linear k C] [∀ n : ℤ, (shiftFunctor C n).Linear k]
  [SerreFunctor.HomFinite k C]

omit [HasZeroObject C] [Pretriangulated C] [∀ n : ℤ, (shiftFunctor C n).Additive]
  [∀ n : ℤ, (shiftFunctor C n).Linear k] [HasShift C ℤ] in
private theorem finrank_eq_zero_of_forall' {X Y : C} (h : ∀ f : X ⟶ Y, f = 0) :
    finrank k (X ⟶ Y) = 0 :=
  Module.finrank_zero_iff.2 ⟨fun f g ↦ (h f).trans (h g).symm⟩

omit [HasZeroObject C] [Pretriangulated C] [∀ n : ℤ, (shiftFunctor C n).Linear k]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [SerreFunctor.HomFinite k C] in
private theorem finrank_shift_zero (X Y : C) : finrank k (X ⟶ Y⟦(0 : ℤ)⟧) = finrank k (X ⟶ Y) :=
  (Linear.homCongr k (Iso.refl X) ((shiftFunctorZero C ℤ).app Y)).finrank_eq

omit [HasZeroObject C] [Pretriangulated C] [∀ n : ℤ, (shiftFunctor C n).Linear k]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [SerreFunctor.HomFinite k C] in
/-- An Euler sum whose terms vanish outside `{0, 1, 2}`. -/
private theorem euler_eq_of_support {X Y : C}
    (h : ∀ i : ℤ, i ≠ 0 → i ≠ 1 → i ≠ 2 → finrank k (X ⟶ Y⟦i⟧) = 0) :
    euler k X Y = finrank k (X ⟶ Y) - finrank k (X ⟶ Y⟦(1 : ℤ)⟧) +
      finrank k (X ⟶ Y⟦(2 : ℤ)⟧) := by
  rw [euler, finsum_eq_sum_of_support_subset (s := {0, 1, 2})]
  · rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton,
      finrank_shift_zero]
    simp only [Int.negOnePow_zero, Int.negOnePow_one, Units.val_one, Units.val_neg, one_mul,
      neg_mul]
    rw [show (2 : ℤ) = 1 + 1 by norm_num, Int.negOnePow_add, Int.negOnePow_one]
    simp
    ring
  · intro i hi
    simp only [Function.mem_support] at hi
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff]
    by_contra hne
    push Not at hne
    exact hi (by rw [h i hne.1 hne.2.1 hne.2.2]; simp)

variable {k} (D : SerreFunctor.SerreFunctorData k C)

/-- **The Euler sum inside a slice.** For `E, F` of phase `φ` with `S E ≅ E⟦2⟧`,
`dim Hom(E, F⟦1⟧) = dim Hom(E, F) + dim Hom(F, E) - χ(E, F)`. -/
theorem Slicing.finrank_ext_one_eq_sub_euler (s : Slicing C) {φ : ℝ} {E F : C}
    (hE : s.P φ E) (hF : s.P φ F) (eE : D.S.obj E ≅ E⟦(2 : ℤ)⟧) :
    (finrank k (E ⟶ F⟦(1 : ℤ)⟧) : ℤ) =
      finrank k (E ⟶ F) + finrank k (F ⟶ E) - euler k E F := by
  have h2 : finrank k (E ⟶ F⟦(2 : ℤ)⟧) = finrank k (F ⟶ E) := by
    rw [D.finrank_hom_shift_eq eE F 2, show (2 : ℤ) - 2 = 0 by norm_num, finrank_shift_zero]
  rw [euler_eq_of_support k fun i h0 h1 h2 ↦ ?_, h2]
  · ring
  rcases lt_or_gt_of_ne h0 with hneg | hpos
  · exact finrank_eq_zero_of_forall' k (s.hom_shift_eq_zero_of_neg hE hF hneg)
  · rw [D.finrank_hom_shift_eq eE F i]
    exact finrank_eq_zero_of_forall' k (s.hom_shift_eq_zero_of_neg hF hE (by lia))

omit [HasZeroObject C] [Pretriangulated C] [∀ n : ℤ, (shiftFunctor C n).Linear k]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [SerreFunctor.HomFinite k C] in
/-- **A `2`-spherical object has Euler characteristic `2`.** -/
theorem _root_.CategoryTheory.SerreFunctor.IsSphericalObject.euler_self {S : C}
    (hS : SerreFunctor.IsSphericalObject D 2 S) : euler k S S = 2 := by
  rw [euler_eq_of_support k fun i h0 h1 h2 ↦ hS.finrank_hom_eq_zero i h0 (by exact_mod_cast h2)]
  rw [hS.finrank_end, hS.finrank_hom_eq_zero 1 one_ne_zero (by norm_num)]
  have := hS.finrank_top
  push_cast at this
  rw [this]
  norm_num

omit [HasZeroObject C] [Pretriangulated C] in
/-- `dim Hom(E, F⟦1⟧) = dim Hom(F, E⟦1⟧)` when `S E ≅ E⟦2⟧`. -/
theorem finrank_ext_one_symm {E : C} (eE : D.S.obj E ≅ E⟦(2 : ℤ)⟧) (F : C) :
    finrank k (E ⟶ F⟦(1 : ℤ)⟧) = finrank k (F ⟶ E⟦(1 : ℤ)⟧) := by
  rw [D.finrank_hom_shift_eq eE F 1, show (2 : ℤ) - 1 = 1 by norm_num]

end Euler

/-! ### The wall category -/

namespace PreStabilityCondition.WithClassMap

variable [IsTriangulated C] {k : Type w} [Field k] [Linear k C]
  [∀ n : ℤ, (shiftFunctor C n).Linear k] [SerreFunctor.HomFinite k C]
  (D : SerreFunctor.SerreFunctorData k C)
  {Λ : Type u'} [AddCommGroup Λ] {v : K₀ C →+ Λ} (σ : WithClassMap C v)
  (q : LinearMap.BilinForm ℤ Λ)

omit [IsTriangulated C] in
/-- **The Euler form on a slice**, with `χ = -q ∘ v`: for `E, F` of phase `φ` with
`S E ≅ E⟦2⟧`, `dim Hom(E, F⟦1⟧) = dim Hom(E, F) + dim Hom(F, E) + q(v E, v F)`. -/
theorem finrank_ext_one_eq_of_semistable
    (hχ : ∀ E F : C, euler k E F = -q (classOf C v E) (classOf C v F)) {φ : ℝ} {E F : C}
    (hE : σ.slicing.P φ E) (hF : σ.slicing.P φ F) (eE : D.S.obj E ≅ E⟦(2 : ℤ)⟧) :
    (finrank k (E ⟶ F⟦(1 : ℤ)⟧) : ℤ) =
      finrank k (E ⟶ F) + finrank k (F ⟶ E) + q (classOf C v E) (classOf C v F) := by
  rw [σ.slicing.finrank_ext_one_eq_sub_euler D hE hF eE, hχ]
  ring

/-- **The Gram matrix of two stable spherical objects of one phase.** For non-isomorphic
`S₁, S₂` stable of phase `φ` with `S₁` `2`-spherical: `q(v S₁, v S₁) = -2` and
`q(v S₁, v S₂) = dim Hom(S₁, S₂⟦1⟧) ≥ 0`. -/
theorem gram_of_isStable
    (hχ : ∀ E F : C, euler k E F = -q (classOf C v E) (classOf C v F)) {φ : ℝ} {S₁ S₂ : C}
    (h₁ : SerreFunctor.IsSphericalObject D 2 S₁)
    (hs₁ : σ.slicing.IsStable φ S₁) (hs₂ : σ.slicing.IsStable φ S₂) (hne : IsEmpty (S₁ ≅ S₂)) :
    q (classOf C v S₁) (classOf C v S₁) = -2 ∧
      q (classOf C v S₁) (classOf C v S₂) = finrank k (S₁ ⟶ S₂⟦(1 : ℤ)⟧) := by
  refine ⟨by rw [← neg_neg (q _ _), ← hχ, h₁.euler_self], ?_⟩
  have e₁ : D.S.obj S₁ ≅ S₁⟦((2 : ℕ) : ℤ)⟧ := h₁.serre_shift.some
  have := σ.finrank_ext_one_eq_of_semistable D q hχ hs₁.1 hs₂.1 e₁
  have z₁ : finrank k (S₁ ⟶ S₂) = 0 := Module.finrank_zero_iff.2
    ⟨fun f g ↦ (σ.hom_eq_zero_of_isStable hs₁ hs₂ hne f).trans
      (σ.hom_eq_zero_of_isStable hs₁ hs₂ hne g).symm⟩
  have hne' : IsEmpty (S₂ ≅ S₁) := ⟨fun e ↦ hne.false e.symm⟩
  have z₂ : finrank k (S₂ ⟶ S₁) = 0 := Module.finrank_zero_iff.2
    ⟨fun f g ↦ (σ.hom_eq_zero_of_isStable hs₂ hs₁ hne' f).trans
      (σ.hom_eq_zero_of_isStable hs₂ hs₁ hne' g).symm⟩
  rw [z₁, z₂] at this
  push_cast at this
  linarith

/-- **The Euler form of the wall category** (with dimension vectors). Let `S₁, S₂` be
non-isomorphic `2`-spherical objects stable of phase `φ`, `g = dim Hom(S₁, S₂⟦1⟧)`, and let
`E, F` have phase `φ`, classes `d₁ v(S₁) + d₂ v(S₂)` and `e₁ v(S₁) + e₂ v(S₂)`, and
`S E ≅ E⟦2⟧`. Then `dim Hom(E, F⟦1⟧) = dim Hom(E, F) + dim Hom(F, E) - χ(d, e)` with
`χ(d, e) = 2d₁e₁ + 2d₂e₂ - g(d₁e₂ + d₂e₁)`. The form `q` need not be symmetric. -/
theorem finrank_ext_one_eq_wall
    (hχ : ∀ E F : C, euler k E F = -q (classOf C v E) (classOf C v F)) {φ : ℝ} {S₁ S₂ E F : C}
    (h₁ : SerreFunctor.IsSphericalObject D 2 S₁) (h₂ : SerreFunctor.IsSphericalObject D 2 S₂)
    (hs₁ : σ.slicing.IsStable φ S₁) (hs₂ : σ.slicing.IsStable φ S₂) (hne : IsEmpty (S₁ ≅ S₂))
    (hE : σ.slicing.P φ E) (hF : σ.slicing.P φ F) (eE : D.S.obj E ≅ E⟦(2 : ℤ)⟧)
    {d₁ d₂ e₁ e₂ : ℤ} (hd : classOf C v E = d₁ • classOf C v S₁ + d₂ • classOf C v S₂)
    (he : classOf C v F = e₁ • classOf C v S₁ + e₂ • classOf C v S₂) :
    (finrank k (E ⟶ F⟦(1 : ℤ)⟧) : ℤ) =
      finrank k (E ⟶ F) + finrank k (F ⟶ E) -
        (2 * d₁ * e₁ + 2 * d₂ * e₂ - (finrank k (S₁ ⟶ S₂⟦(1 : ℤ)⟧) : ℤ) * (d₁ * e₂ + d₂ * e₁)) := by
  obtain ⟨g11, g12⟩ := σ.gram_of_isStable D q hχ h₁ hs₁ hs₂ hne
  have hne' : IsEmpty (S₂ ≅ S₁) := ⟨fun e ↦ hne.false e.symm⟩
  obtain ⟨g22, g21⟩ := σ.gram_of_isStable D q hχ h₂ hs₂ hs₁ hne'
  have e₁ : D.S.obj S₁ ≅ S₁⟦((2 : ℕ) : ℤ)⟧ := h₁.serre_shift.some
  rw [← finrank_ext_one_symm D e₁] at g21
  rw [σ.finrank_ext_one_eq_of_semistable D q hχ hE hF eE, hd, he]
  simp only [map_add, map_zsmul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
    g11, g12, g21, g22]
  ring

/-- **The self-extensions of a wall object**: with the hypotheses of `finrank_ext_one_eq_wall`,
`dim Hom(E, E⟦1⟧) = 2 dim Hom(E, E) - 2(d₁² + d₂² - g d₁d₂)`. -/
theorem finrank_ext_one_self_eq_wall
    (hχ : ∀ E F : C, euler k E F = -q (classOf C v E) (classOf C v F)) {φ : ℝ} {S₁ S₂ E : C}
    (h₁ : SerreFunctor.IsSphericalObject D 2 S₁) (h₂ : SerreFunctor.IsSphericalObject D 2 S₂)
    (hs₁ : σ.slicing.IsStable φ S₁) (hs₂ : σ.slicing.IsStable φ S₂) (hne : IsEmpty (S₁ ≅ S₂))
    (hE : σ.slicing.P φ E) (eE : D.S.obj E ≅ E⟦(2 : ℤ)⟧)
    {d₁ d₂ : ℤ} (hd : classOf C v E = d₁ • classOf C v S₁ + d₂ • classOf C v S₂) :
    (finrank k (E ⟶ E⟦(1 : ℤ)⟧) : ℤ) =
      2 * finrank k (E ⟶ E) -
        2 * (d₁ ^ 2 + d₂ ^ 2 - (finrank k (S₁ ⟶ S₂⟦(1 : ℤ)⟧) : ℤ) * d₁ * d₂) := by
  rw [σ.finrank_ext_one_eq_wall D q hχ h₁ h₂ hs₁ hs₂ hne hE hE eE hd hd]
  ring

end PreStabilityCondition.WithClassMap

end CategoryTheory.Triangulated
