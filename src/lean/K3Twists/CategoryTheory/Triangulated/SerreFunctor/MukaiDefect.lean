/-
Copyright (c) 2026 Chris Dare. All rights reserved.
Released under the MIT license.
-/
import K3Twists.CategoryTheory.Triangulated.SerreFunctor.CompositionTrace
import K3Twists.CategoryTheory.Triangulated.SerreFunctor.MukaiLemma

/-!
# Mukai's lemma with its defect

Let `A → M → B → A⟦1⟧` be a distinguished triangle `T` (maps `i`, `p`, `ξ`) in a Hom-finite
`k`-linear pretriangulated category with `Hom(A, B) = 0`. Write `V = Hom(B, A⟦1⟧)`, which holds
the extension class `ξ`, and consider the two linear maps

* `κ : V → Hom(M, M⟦1⟧)`, `v ↦ i⟦1⟧ ∘ v ∘ p` (`mukaiKappa`);
* `τ : Hom(M, M⟦1⟧) → Hom(A, B⟦1⟧)`, `f ↦ p⟦1⟧ ∘ f ∘ i` (`mukaiTau`),

and the tangent space `T_ξ = {a⟦1⟧ ∘ ξ + ξ ∘ b | a ∈ End A, b ∈ End B}` of the orbit of `ξ` under
`Aut A × Aut B` (`orbitTangent`).

* `ker_mukaiKappa`: `ker κ = T_ξ`. Only `Hom(A, B) = 0` is used.
* `selfExtDim_eq_add_finrank_range`: if moreover `Hom(B, A⟦2⟧) = 0`, then
  `dim Ext¹(M, M) = dim Ext¹(A, A) + dim Ext¹(B, B) + rank κ + rank τ`. The kernel of
  `f ↦ (f ∘ i, p⟦1⟧ ∘ f)` is the image of `κ`, and on the kernel of `τ` its image is
  `Ext¹(A, A) × Ext¹(B, B)`.
* `finrank_range_mukaiTau_eq`: with a Serre functor naturally isomorphic to `⟦2⟧`, `τ` is
  the transpose of `κ` for the composition–trace pairings, so `rank τ = rank κ`.
* `selfExtDim_eq_add_two_mul`: **Mukai's lemma with its defect**,
  `dim Ext¹(M, M) = dim Ext¹(A, A) + dim Ext¹(B, B) + 2 dim (V ⧸ T_ξ)`.
* `orbitTangent_eq_top_of_selfExtDim_eq`: if `dim Ext¹(M, M) = dim Ext¹(A, A) +
  dim Ext¹(B, B)`, then `T_ξ = V`; this needs only `Hom(B, A⟦2⟧) = 0`.

## References

* S. Mukai, *On the moduli space of bundles on K3 surfaces I*, in *Vector bundles on algebraic
  varieties*, Tata Inst. Fund. Res. Stud. Math. 11 (1987).
* A. Bayer, T. Bridgeland, *Derived automorphism groups of K3 surfaces of Picard rank 1*,
  arXiv:1310.8266, Lemma 2.5.

## Tags

Mukai's lemma, Serre duality, self-extensions, orbit, tangent space
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated

universe w v u

namespace CategoryTheory.Triangulated

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [HasZeroObject C] [HasShift C ℤ]
  [Preadditive C] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] [Linear k C]

section Maps

variable (T : Triangle C)

/-- The map `κ : Hom(B, A⟦1⟧) → Hom(M, M⟦1⟧)`, `v ↦ i⟦1⟧ ∘ v ∘ p`, of a triangle
`A → M → B → A⟦1⟧`. -/
def mukaiKappa : (T.obj₃ ⟶ T.obj₁⟦(1 : ℤ)⟧) →ₗ[k] (T.obj₂ ⟶ T.obj₂⟦(1 : ℤ)⟧) :=
  Linear.rightComp k T.obj₂ (T.mor₁⟦(1 : ℤ)⟧') ∘ₗ Linear.leftComp k (T.obj₁⟦(1 : ℤ)⟧) T.mor₂

omit [HasZeroObject C] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] in
@[simp]
theorem mukaiKappa_apply (v : T.obj₃ ⟶ T.obj₁⟦(1 : ℤ)⟧) :
    mukaiKappa k T v = T.mor₂ ≫ v ≫ T.mor₁⟦(1 : ℤ)⟧' := by
  simp [mukaiKappa]

/-- The map `τ : Hom(M, M⟦1⟧) → Hom(A, B⟦1⟧)`, `f ↦ p⟦1⟧ ∘ f ∘ i`, of a triangle
`A → M → B → A⟦1⟧`. -/
def mukaiTau : (T.obj₂ ⟶ T.obj₂⟦(1 : ℤ)⟧) →ₗ[k] (T.obj₁ ⟶ T.obj₃⟦(1 : ℤ)⟧) :=
  Linear.leftComp k (T.obj₃⟦(1 : ℤ)⟧) T.mor₁ ∘ₗ Linear.rightComp k T.obj₂ (T.mor₂⟦(1 : ℤ)⟧')

omit [HasZeroObject C] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] in
@[simp]
theorem mukaiTau_apply (f : T.obj₂ ⟶ T.obj₂⟦(1 : ℤ)⟧) :
    mukaiTau k T f = T.mor₁ ≫ f ≫ T.mor₂⟦(1 : ℤ)⟧' := by
  simp [mukaiTau]

variable [∀ n : ℤ, (shiftFunctor C n).Linear k]

/-- The map `(a, b) ↦ a⟦1⟧ ∘ ξ + ξ ∘ b` from `End A × End B` to `Hom(B, A⟦1⟧)`: the differential
at the identity of the action of `Aut A × Aut B` on the extension class `ξ`. -/
def orbitMap : ((T.obj₁ ⟶ T.obj₁) × (T.obj₃ ⟶ T.obj₃)) →ₗ[k] (T.obj₃ ⟶ T.obj₁⟦(1 : ℤ)⟧) :=
  LinearMap.coprod
    (Linear.leftComp k (T.obj₁⟦(1 : ℤ)⟧) T.mor₃ ∘ₗ (shiftFunctor C (1 : ℤ)).mapLinearMap k)
    (Linear.rightComp k T.obj₃ T.mor₃)

omit [HasZeroObject C] [Pretriangulated C] in
@[simp]
theorem orbitMap_apply (x : (T.obj₁ ⟶ T.obj₁) × (T.obj₃ ⟶ T.obj₃)) :
    orbitMap k T x = T.mor₃ ≫ x.1⟦(1 : ℤ)⟧' + x.2 ≫ T.mor₃ := by
  simp [orbitMap]

/-- The tangent space `T_ξ = {a⟦1⟧ ∘ ξ + ξ ∘ b}` of the orbit of the extension class `ξ` of a
triangle `A → M → B → A⟦1⟧` under `Aut A × Aut B`. -/
def orbitTangent : Submodule k (T.obj₃ ⟶ T.obj₁⟦(1 : ℤ)⟧) :=
  LinearMap.range (orbitMap k T)

omit [HasZeroObject C] [Pretriangulated C] in
theorem mem_orbitTangent_iff (v : T.obj₃ ⟶ T.obj₁⟦(1 : ℤ)⟧) :
    v ∈ orbitTangent k T ↔
      ∃ (a : T.obj₁ ⟶ T.obj₁) (b : T.obj₃ ⟶ T.obj₃), T.mor₃ ≫ a⟦(1 : ℤ)⟧' + b ≫ T.mor₃ = v := by
  simp [orbitTangent]

end Maps

section Kernel

variable [∀ n : ℤ, (shiftFunctor C n).Linear k] {T : Triangle C} (hT : T ∈ distTriang C)
include hT

/-- **The kernel of `κ` is the tangent space of the orbit**: for a distinguished triangle
`A → M → B → A⟦1⟧` with `Hom(A, B) = 0`, `ker κ = T_ξ`. -/
theorem ker_mukaiKappa (h₁₃ : ∀ f : T.obj₁ ⟶ T.obj₃, f = 0) :
    LinearMap.ker (mukaiKappa k T) = orbitTangent k T := by
  ext v
  rw [LinearMap.mem_ker, mukaiKappa_apply, mem_orbitTangent_iff]
  constructor
  · intro hv
    obtain ⟨g, hg⟩ := Triangle.coyoneda_exact₁ T hT (T.mor₂ ≫ v) (by simpa using hv)
    obtain ⟨b, rfl⟩ := Triangle.yoneda_exact₂ T hT g (h₁₃ _)
    obtain ⟨c, hc⟩ := Triangle.yoneda_exact₃ T hT (v - b ≫ T.mor₃)
      (by rw [Preadditive.comp_sub, hg, Category.assoc, sub_self])
    obtain ⟨a, rfl⟩ := (shiftFunctor C (1 : ℤ)).map_surjective c
    exact ⟨a, b, by rw [← hc]; abel⟩
  · rintro ⟨a, b, rfl⟩
    simp only [Preadditive.add_comp, Preadditive.comp_add, Category.assoc]
    rw [comp_distTriang_mor_zero₃₁ T hT, comp_zero, comp_zero, add_zero,
      ← Category.assoc T.mor₂, comp_distTriang_mor_zero₂₃ T hT, zero_comp]

end Kernel

section Dimension

variable [∀ n : ℤ, (shiftFunctor C n).Linear k] [SerreFunctor.HomFinite k C] {T : Triangle C}
  (hT : T ∈ distTriang C)
include hT

/-- In the shifted triangle, a map `A → M⟦1⟧` killed by `p⟦1⟧` factors through `i⟦1⟧`. -/
private theorem exists_of_comp_mor₂_shift_eq_zero {X : C} (x : X ⟶ T.obj₂⟦(1 : ℤ)⟧)
    (hx : x ≫ T.mor₂⟦(1 : ℤ)⟧' = 0) : ∃ a : X ⟶ T.obj₁⟦(1 : ℤ)⟧, x = a ≫ T.mor₁⟦(1 : ℤ)⟧' := by
  have hT' := Triangle.shift_distinguished T hT 1
  have e₁ : ((Triangle.shiftFunctor C 1).obj T).mor₁ = -(T.mor₁⟦(1 : ℤ)⟧') := by
    simp [Triangle.shiftFunctor]
  have e₂ : ((Triangle.shiftFunctor C 1).obj T).mor₂ = -(T.mor₂⟦(1 : ℤ)⟧') := by
    simp [Triangle.shiftFunctor]
  obtain ⟨g, hg⟩ := Triangle.coyoneda_exact₂ ((Triangle.shiftFunctor C 1).obj T) hT' x
    (by rw [e₂]; exact (Preadditive.comp_neg x _).trans (neg_eq_zero.mpr hx))
  rw [e₁] at hg
  exact ⟨-g, hg.trans ((Preadditive.comp_neg _ _).trans (Preadditive.neg_comp _ _).symm)⟩

omit [∀ n : ℤ, (shiftFunctor C n).Linear k] in
/-- **Mukai's lemma with both ranks**: for a distinguished triangle `A → M → B → A⟦1⟧` with
`Hom(A, B) = 0` and `Hom(B, A⟦2⟧) = 0`, `dim Ext¹(M, M) = dim Ext¹(A, A) + dim Ext¹(B, B) +
rank κ + rank τ`. -/
theorem selfExtDim_eq_add_finrank_range (h₁₃ : ∀ f : T.obj₁ ⟶ T.obj₃, f = 0)
    (h₃₁ : ∀ g : T.obj₃ ⟶ (T.obj₁⟦(1 : ℤ)⟧)⟦(1 : ℤ)⟧, g = 0) :
    selfExtDim k T.obj₂ = selfExtDim k T.obj₁ +
      selfExtDim k T.obj₃ + Module.finrank k (LinearMap.range (mukaiKappa k T)) +
      Module.finrank k (LinearMap.range (mukaiTau k T)) := by
  let L := LinearMap.prodMap (Linear.rightComp k T.obj₁ (T.mor₁⟦(1 : ℤ)⟧'))
    (Linear.leftComp k (T.obj₃⟦(1 : ℤ)⟧) T.mor₂)
  let π := LinearMap.prod (Linear.leftComp k (T.obj₂⟦(1 : ℤ)⟧) T.mor₁)
    (Linear.rightComp k T.obj₂ (T.mor₂⟦(1 : ℤ)⟧'))
  have hπ (f : T.obj₂ ⟶ T.obj₂⟦(1 : ℤ)⟧) : π f = (T.mor₁ ≫ f, f ≫ T.mor₂⟦(1 : ℤ)⟧') := rfl
  have hL (x : (T.obj₁ ⟶ T.obj₁⟦(1 : ℤ)⟧) × (T.obj₃ ⟶ T.obj₃⟦(1 : ℤ)⟧)) :
      L x = (x.1 ≫ T.mor₁⟦(1 : ℤ)⟧', T.mor₂ ≫ x.2) := rfl
  have hLinj : Function.Injective L := by
    intro x y hxy
    simp only [hL, Prod.mk.injEq] at hxy
    exact Prod.ext (comp_mor₁_shift_injective (k := k) T hT h₁₃ hxy.1)
      (mor₂_comp_injective (k := k) T hT h₁₃ hxy.2)
  have hsq : T.mor₁⟦(1 : ℤ)⟧' ≫ T.mor₂⟦(1 : ℤ)⟧' = 0 := by
    rw [← Functor.map_comp, comp_distTriang_mor_zero₁₂ T hT, Functor.map_zero]
  -- the kernel of `π` is the image of `κ`
  have hkerπ : LinearMap.ker π = LinearMap.range (mukaiKappa k T) := by
    ext g
    rw [LinearMap.mem_ker, hπ, Prod.mk_eq_zero, LinearMap.mem_range]
    constructor
    · rintro ⟨h1, h2⟩
      obtain ⟨h, rfl⟩ := Triangle.yoneda_exact₂ T hT g h1
      obtain ⟨c, hc⟩ := Triangle.yoneda_exact₃ T hT (h ≫ T.mor₂⟦(1 : ℤ)⟧')
        (by simpa using h2)
      obtain ⟨c', rfl⟩ := (shiftFunctor C (1 : ℤ)).map_surjective c
      rw [h₁₃ c', Functor.map_zero, comp_zero] at hc
      obtain ⟨w, rfl⟩ := exists_of_comp_mor₂_shift_eq_zero hT h hc
      exact ⟨w, by simp⟩
    · rintro ⟨w, rfl⟩
      simp only [mukaiKappa_apply, Category.assoc, hsq, comp_zero, and_true]
      rw [← Category.assoc, comp_distTriang_mor_zero₁₂ T hT, zero_comp]
  -- on the kernel of `τ`, the image of `π` is the image of `L`
  have hrange :
      LinearMap.range (π.domRestrict (LinearMap.ker (mukaiTau k T))) = LinearMap.range L := by
    apply le_antisymm
    · rintro _ ⟨⟨f, hf⟩, rfl⟩
      rw [LinearMap.mem_ker, mukaiTau_apply] at hf
      obtain ⟨a, ha⟩ := exists_of_comp_mor₂_shift_eq_zero hT (T.mor₁ ≫ f)
        (by simpa using hf)
      have hT' := Triangle.shift_distinguished T hT 1
      have e₁ : ((Triangle.shiftFunctor C 1).obj T).mor₁ = -(T.mor₁⟦(1 : ℤ)⟧') := by
        simp [Triangle.shiftFunctor]
      have e₂ : ((Triangle.shiftFunctor C 1).obj T).mor₂ = -(T.mor₂⟦(1 : ℤ)⟧') := by
        simp [Triangle.shiftFunctor]
      obtain ⟨c, hc, -⟩ := complete_distinguished_triangle_morphism T
        ((Triangle.shiftFunctor C 1).obj T) hT hT' (-a) f
        (by rw [e₁]; exact ha.trans (Preadditive.neg_comp_neg a _).symm)
      rw [e₂] at hc
      refine LinearMap.mem_range.mpr ⟨(a, -c), ?_⟩
      rw [hL]
      simp only [LinearMap.domRestrict_apply, hπ, Prod.mk.injEq]
      refine ⟨ha.symm, ?_⟩
      exact (Preadditive.comp_neg _ _).trans ((congrArg Neg.neg hc).trans
        ((congrArg Neg.neg (Preadditive.comp_neg _ _)).trans (neg_neg _)))
    · rintro _ ⟨⟨a, b⟩, rfl⟩
      have hT' := Triangle.shift_distinguished T hT 1
      obtain ⟨f, hf₁, hf₂⟩ := complete_distinguished_triangle_morphism₂ T
        ((Triangle.shiftFunctor C 1).obj T) hT hT' (-a) (-b)
        (h₃₁ _ |>.trans (h₃₁ _).symm)
      have e₁ : ((Triangle.shiftFunctor C 1).obj T).mor₁ = -(T.mor₁⟦(1 : ℤ)⟧') := by
        simp [Triangle.shiftFunctor]
      have e₂ : ((Triangle.shiftFunctor C 1).obj T).mor₂ = -(T.mor₂⟦(1 : ℤ)⟧') := by
        simp [Triangle.shiftFunctor]
      rw [e₁] at hf₁
      rw [e₂] at hf₂
      have hf₁' : T.mor₁ ≫ f = a ≫ T.mor₁⟦(1 : ℤ)⟧' :=
        hf₁.trans (Preadditive.neg_comp_neg _ _)
      have hf₂' : T.mor₂ ≫ b = f ≫ T.mor₂⟦(1 : ℤ)⟧' :=
        neg_inj.mp ((Preadditive.comp_neg _ _).symm.trans (hf₂.trans (Preadditive.comp_neg _ _)))
      let f' : T.obj₂ ⟶ T.obj₂⟦(1 : ℤ)⟧ := f
      have hfK : f' ∈ LinearMap.ker (mukaiTau k T) := by
        refine LinearMap.mem_ker.mpr ?_
        rw [mukaiTau_apply]
        refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ T.mor₂⟦(1 : ℤ)⟧') hf₁').trans ?_)
        simp only [Category.assoc, hsq, comp_zero]
      refine LinearMap.mem_range.mpr ⟨⟨f', hfK⟩, ?_⟩
      rw [hL]
      simp only [LinearMap.domRestrict_apply, hπ]
      exact Prod.ext hf₁' hf₂'.symm
  have hkerK : LinearMap.ker π ≤ LinearMap.ker (mukaiTau k T) := by
    intro g hg
    rw [LinearMap.mem_ker, hπ, Prod.mk_eq_zero] at hg
    rw [LinearMap.mem_ker, mukaiTau_apply, ← Category.assoc, hg.1, zero_comp]
  have hdimK : Module.finrank k (LinearMap.ker (mukaiTau k T)) =
      Module.finrank k (LinearMap.range (mukaiKappa k T)) +
      (selfExtDim k T.obj₁ + selfExtDim k T.obj₃) := by
    have h := LinearMap.finrank_range_add_finrank_ker (π.domRestrict (LinearMap.ker (mukaiTau k T)))
    rw [hrange, LinearMap.finrank_range_of_inj hLinj, Module.finrank_prod,
      LinearMap.ker_domRestrict, (Submodule.comapSubtypeEquivOfLe hkerK).finrank_eq,
      hkerπ] at h
    unfold selfExtDim
    lia
  have h := LinearMap.finrank_range_add_finrank_ker (mukaiTau k T)
  unfold selfExtDim at hdimK ⊢
  lia

omit [∀ n : ℤ, (shiftFunctor C n).Linear k] in
/-- **Mukai's inequality with the defect of `κ`**: `dim Ext¹(A, A) + dim Ext¹(B, B) + rank κ ≤
dim Ext¹(M, M)`, for `Hom(A, B) = 0` and `Hom(B, A⟦2⟧) = 0`. -/
theorem selfExtDim_add_finrank_range_le (h₁₃ : ∀ f : T.obj₁ ⟶ T.obj₃, f = 0)
    (h₃₁ : ∀ g : T.obj₃ ⟶ (T.obj₁⟦(1 : ℤ)⟧)⟦(1 : ℤ)⟧, g = 0) :
    selfExtDim k T.obj₁ + selfExtDim k T.obj₃ +
      Module.finrank k (LinearMap.range (mukaiKappa k T)) ≤ selfExtDim k T.obj₂ := by
  rw [selfExtDim_eq_add_finrank_range k hT h₁₃ h₃₁]
  lia

/-- **Zero defect gives a full tangent space**: if `dim Ext¹(M, M) = dim Ext¹(A, A) +
dim Ext¹(B, B)`, `Hom(A, B) = 0` and `Hom(B, A⟦2⟧) = 0`, then `T_ξ = Hom(B, A⟦1⟧)`. -/
theorem orbitTangent_eq_top_of_selfExtDim_eq (h₁₃ : ∀ f : T.obj₁ ⟶ T.obj₃, f = 0)
    (h₃₁ : ∀ g : T.obj₃ ⟶ (T.obj₁⟦(1 : ℤ)⟧)⟦(1 : ℤ)⟧, g = 0)
    (heq : selfExtDim k T.obj₂ =
      selfExtDim k T.obj₁ + selfExtDim k T.obj₃) :
    orbitTangent k T = ⊤ := by
  have h := selfExtDim_add_finrank_range_le k hT h₁₃ h₃₁
  have h0 : Module.finrank k (LinearMap.range (mukaiKappa k T)) = 0 := by lia
  rw [← ker_mukaiKappa k hT h₁₃, LinearMap.ker_eq_top]
  exact LinearMap.range_eq_bot.mp (Submodule.finrank_eq_zero.mp h0)

end Dimension

section Transpose

variable [∀ n : ℤ, (shiftFunctor C n).Linear k] [SerreFunctor.HomFinite k C]
  (D : SerreFunctor.SerreFunctorData k C) (e : D.S ≅ shiftFunctor C (2 : ℤ))

/-- The composition–trace pairing `Hom(X, Y⟦1⟧) × Hom(Y, X⟦1⟧) → k`, `(u, w) ↦ tr(w⟦1⟧ ∘ u)`, as a
bilinear map, for a Serre functor naturally isomorphic to `⟦2⟧`. -/
def mukaiPairing (X Y : C) : (X ⟶ Y⟦(1 : ℤ)⟧) →ₗ[k] (Y ⟶ X⟦(1 : ℤ)⟧) →ₗ[k] k :=
  LinearMap.mk₂ k (fun u w => D.trace X (u ≫ w⟦(1 : ℤ)⟧' ≫
      (shiftFunctorAdd' C 1 1 2 (by norm_num)).inv.app X ≫ e.inv.app X))
    (fun u u' w => by simp [Preadditive.add_comp])
    (fun c u w => by simp)
    (fun u w w' => by simp [Preadditive.add_comp])
    (fun c u w => by simp)

omit [HasZeroObject C] [Pretriangulated C] [SerreFunctor.HomFinite k C] in
theorem mukaiPairing_apply (X Y : C) (u : X ⟶ Y⟦(1 : ℤ)⟧) (w : Y ⟶ X⟦(1 : ℤ)⟧) :
    mukaiPairing k D e X Y u w = D.trace X (u ≫ w⟦(1 : ℤ)⟧' ≫
      (shiftFunctorAdd' C 1 1 2 (by norm_num)).inv.app X ≫ e.inv.app X) :=
  rfl

omit [HasZeroObject C] [Pretriangulated C] [SerreFunctor.HomFinite k C] in
theorem mukaiPairing_eq_compTrace (X Y : C) (u : X ⟶ Y⟦(1 : ℤ)⟧) (w : Y ⟶ X⟦(1 : ℤ)⟧) :
    mukaiPairing k D e X Y u w = D.compTrace (e.app X) u w := by
  simp [mukaiPairing_apply, SerreFunctor.SerreFunctorData.compTrace, ShiftedHom.comp]

omit [HasZeroObject C] [Pretriangulated C] [SerreFunctor.HomFinite k C] in
theorem mukaiPairing_injective (X Y : C) : Function.Injective (mukaiPairing k D e X Y) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro u hu
  refine D.compTrace_separating_left (e.app X) u fun w => ?_
  rw [← mukaiPairing_eq_compTrace, hu, LinearMap.zero_apply]

omit [HasZeroObject C] [Pretriangulated C] [SerreFunctor.HomFinite k C] in
theorem mukaiPairing_flip_injective (X Y : C) :
    Function.Injective (mukaiPairing k D e X Y).flip := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro w hw
  refine D.compTrace_separating_right (e.app X) w fun u => ?_
  rw [← mukaiPairing_eq_compTrace, ← LinearMap.flip_apply, hw, LinearMap.zero_apply]

omit [HasZeroObject C] [Pretriangulated C] [SerreFunctor.HomFinite k C] in
/-- **`τ` is the transpose of `κ`**: `⟨τ f, v⟩_A = ⟨f, κ v⟩_M` for the composition–trace pairings.
The proof moves `i` through the natural isomorphism `S ≅ ⟦2⟧` and uses the cyclicity of the Serre
trace. -/
theorem mukaiPairing_mukaiTau (T : Triangle C) (f : T.obj₂ ⟶ T.obj₂⟦(1 : ℤ)⟧)
    (v : T.obj₃ ⟶ T.obj₁⟦(1 : ℤ)⟧) :
    mukaiPairing k D e T.obj₁ T.obj₃ (mukaiTau k T f) v =
      mukaiPairing k D e T.obj₂ T.obj₂ f (mukaiKappa k T v) := by
  rw [mukaiPairing_apply, mukaiPairing_apply, mukaiTau_apply, mukaiKappa_apply]
  have h₁ := (shiftFunctorAdd' C (1 : ℤ) 1 2 (by norm_num)).inv.naturality T.mor₁
  have h₂ := e.inv.naturality T.mor₁
  simp only [Functor.comp_map] at h₁
  have : f ≫ (T.mor₂ ≫ v ≫ T.mor₁⟦(1 : ℤ)⟧')⟦(1 : ℤ)⟧' ≫
      (shiftFunctorAdd' C 1 1 2 (by norm_num)).inv.app T.obj₂ ≫ e.inv.app T.obj₂ =
      (f ≫ T.mor₂⟦(1 : ℤ)⟧' ≫ v⟦(1 : ℤ)⟧' ≫
        (shiftFunctorAdd' C 1 1 2 (by norm_num)).inv.app T.obj₁ ≫ e.inv.app T.obj₁) ≫
        D.S.map T.mor₁ := by
    simp only [Functor.map_comp, Category.assoc]
    rw [reassoc_of% h₁, h₂]
  rw [this, D.trace_comp]
  simp only [Category.assoc]

omit [HasZeroObject C] [Pretriangulated C] in
/-- `rank f ≤ rank f'` when `g ∘ f = f' ∘ g'` with `g` injective. -/
private theorem finrank_range_le_of_comp {V₁ V₂ W₁ W₂ : Type*} [AddCommGroup V₁] [Module k V₁]
    [AddCommGroup V₂] [Module k V₂] [AddCommGroup W₁] [Module k W₁] [AddCommGroup W₂]
    [Module k W₂] [FiniteDimensional k W₂]
    {f : V₁ →ₗ[k] V₂} {g : V₂ →ₗ[k] W₂} {g' : V₁ →ₗ[k] W₁} {f' : W₁ →ₗ[k] W₂}
    (hg : Function.Injective g) (h : g ∘ₗ f = f' ∘ₗ g') :
    Module.finrank k (LinearMap.range f) ≤ Module.finrank k (LinearMap.range f') := by
  rw [(Submodule.equivMapOfInjective g hg (LinearMap.range f)).finrank_eq,
    ← LinearMap.range_comp, h]
  exact Submodule.finrank_mono (LinearMap.range_comp_le_range _ _)

omit [HasZeroObject C] [Pretriangulated C] in
include D e in
/-- **`rank τ = rank κ`** for a Serre functor naturally isomorphic to `⟦2⟧`. -/
theorem finrank_range_mukaiTau_eq (T : Triangle C) :
    Module.finrank k (LinearMap.range (mukaiTau k T)) =
      Module.finrank k (LinearMap.range (mukaiKappa k T)) := by
  -- `⟨−, −⟩_A ∘ τ = κᵀ ∘ ⟨−, −⟩_M` and `⟨−, −⟩_M ᵀ ∘ κ = τᵀ ∘ ⟨−, −⟩_A ᵀ`
  have h₁ : mukaiPairing k D e T.obj₁ T.obj₃ ∘ₗ mukaiTau k T =
      (mukaiKappa k T).dualMap ∘ₗ mukaiPairing k D e T.obj₂ T.obj₂ := by
    ext f v
    exact mukaiPairing_mukaiTau k D e T f v
  have h₂ : (mukaiPairing k D e T.obj₂ T.obj₂).flip ∘ₗ mukaiKappa k T =
      (mukaiTau k T).dualMap ∘ₗ (mukaiPairing k D e T.obj₁ T.obj₃).flip := by
    ext v f
    exact (mukaiPairing_mukaiTau k D e T f v).symm
  have hle₁ := finrank_range_le_of_comp k (mukaiPairing_injective k D e _ _) h₁
  have hle₂ := finrank_range_le_of_comp k (mukaiPairing_flip_injective k D e _ _) h₂
  rw [LinearMap.finrank_range_dualMap_eq_finrank_range] at hle₁ hle₂
  exact le_antisymm hle₁ hle₂

include D e in
/-- **Mukai's lemma with its defect.** In a Hom-finite `k`-linear pretriangulated category with a
Serre functor naturally isomorphic to `⟦2⟧`, let `A → M → B → A⟦1⟧` be a distinguished triangle
with `Hom(A, B) = 0`. Then `dim Ext¹(M, M) = dim Ext¹(A, A) + dim Ext¹(B, B) + 2 dim (V ⧸ T_ξ)`,
for `V = Hom(B, A⟦1⟧)` and `T_ξ` the tangent space of the orbit of the extension class. -/
theorem selfExtDim_eq_add_two_mul {T : Triangle C} (hT : T ∈ distTriang C)
    (h₁₃ : ∀ f : T.obj₁ ⟶ T.obj₃, f = 0) :
    selfExtDim k T.obj₂ = selfExtDim k T.obj₁ +
      selfExtDim k T.obj₃ +
      2 * Module.finrank k ((T.obj₃ ⟶ T.obj₁⟦(1 : ℤ)⟧) ⧸ orbitTangent k T) := by
  rw [selfExtDim_eq_add_finrank_range k hT h₁₃
      (SerreFunctor.SerreFunctorData.hom_shift_two_eq_zero D (e.app T.obj₁) h₁₃),
    finrank_range_mukaiTau_eq k D e T, ← ker_mukaiKappa k hT h₁₃,
    (LinearMap.quotKerEquivRange (mukaiKappa k T)).finrank_eq]
  ring

end Transpose

end CategoryTheory.Triangulated
