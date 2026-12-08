/-
Copyright (c) 2026 Chris Dare. All rights reserved.
Released under the MIT license.
-/
import K3Twists.CategoryTheory.Triangulated.DiscreteValuation.Fibre

/-!
# Chains of elementary modifications

Let `E₁` and `E₂` be families over a discrete valuation ring `R` whose generic fibres are
identified by an isomorphism `ψ : E₁_K ≅ E₂_K`. They are joined by a finite chain of elementary
modifications: starting from `F₀ = E₁` and a morphism `f₀ : E₁ → E₂` with `(f₀)_K = ϖ^a ψ`, each
step replaces `F` by the elementary modification `F'` of `F` along the surjection of `F_κ` onto
the image `Q` of `f_κ : F_κ → E₂_κ`, and `f` by the morphism `f' : F' → E₂` with `s ≫ f = f' ϖ`.
After finitely many steps `f` is an isomorphism.

This file works over the abstract setting `DVRFibreHypotheses`.

## Main definitions and results

* `DVRFibreHypotheses.ModificationStep F f`: one step, with the image `Q` of `f_κ`, the
  modification `F' --s--> F` along `F_κ → Q`, the morphism `t : F → F'` of the modification and
  the new morphism `f' : F' → E₂`, with `s ≫ f = f' ≫ ϖ` and `t ≫ f' = f`.
* `DVRFibreHypotheses.ModificationChain F f`: a finite sequence of steps ending with an
  isomorphism.
* `DVRFibreHypotheses.exists_modificationChain`: **two families with isomorphic generic fibres are
  joined by a chain of elementary modifications.**
* `DVRFibreHypotheses.ModificationStep.exists_image_le`: the images grow along the chain, and the
  inclusions intertwine the surjections with `t_κ`.

## Tags

discrete valuation ring, elementary modification, Langton, chain
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated

universe v₁ v₂ v₃ u₁ u₂ u₃

namespace CategoryTheory.Triangulated

section IterComp

variable {C : Type u₁} [Category.{v₁} C]

@[simp]
theorem iterComp_zero {X : C} (f : X ⟶ X) : iterComp f 0 = 𝟙 X := rfl

theorem iterComp_succ {X : C} (f : X ⟶ X) (n : ℕ) : iterComp f (n + 1) = f ≫ iterComp f n := rfl

theorem comp_iterComp {X : C} (f : X ⟶ X) (n : ℕ) : f ≫ iterComp f n = iterComp f n ≫ f := by
  induction n with
  | zero => simp
  | succ n ih => rw [iterComp_succ, Category.assoc, ih]

theorem iterComp_succ' {X : C} (f : X ⟶ X) (n : ℕ) :
    iterComp f (n + 1) = iterComp f n ≫ f := by
  rw [iterComp_succ, comp_iterComp]

theorem iterComp_add {X : C} (f : X ⟶ X) (a b : ℕ) :
    iterComp f (a + b) = iterComp f a ≫ iterComp f b := by
  induction a with
  | zero => simp
  | succ a ih => rw [Nat.add_right_comm, iterComp_succ, ih, iterComp_succ, Category.assoc]

/-- Powers of the components of a natural endomorphism of the identity commute with morphisms. -/
theorem iterComp_app_comp (α : 𝟭 C ⟶ 𝟭 C) {X Y : C} (h : X ⟶ Y) (n : ℕ) :
    iterComp (α.app X) n ≫ h = h ≫ iterComp (α.app Y) n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [iterComp_succ, iterComp_succ, Category.assoc, ih, ← Category.assoc,
      (by have := α.naturality h; simp at this; exact this.symm : α.app X ≫ h = h ≫ α.app Y),
      Category.assoc]

theorem Functor.map_iterComp {D : Type u₂} [Category.{v₂} D] (F : C ⥤ D) {X : C} (f : X ⟶ X)
    (n : ℕ) : F.map (iterComp f n) = iterComp (F.map f) n := by
  induction n with
  | zero => simp
  | succ n ih => rw [iterComp_succ, F.map_comp, ih, iterComp_succ]

end IterComp

variable {D : Type u₁} [Category.{v₁} D] [HasZeroObject D] [HasShift D ℤ] [Preadditive D]
  [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D] [IsTriangulated D]
  {Dκ : Type u₂} [Category.{v₂} Dκ] [HasZeroObject Dκ] [HasShift Dκ ℤ] [Preadditive Dκ]
  [∀ n : ℤ, (shiftFunctor Dκ n).Additive] [Pretriangulated Dκ] [IsTriangulated Dκ]
  {DK : Type u₃} [Category.{v₃} DK] [HasZeroObject DK] [HasShift DK ℤ] [Preadditive DK]
  [∀ n : ℤ, (shiftFunctor DK n).Additive] [Pretriangulated DK]

namespace DVRFibreHypotheses

variable (H : DVRFibreHypotheses D Dκ DK)

/-- **One step of the chain.** For a family `F` and a morphism `f : F → E₂`: the image
`F_κ --q--> Q --j--> E₂_κ` of `f_κ` (with kernel `V` and cokernel `W`), the elementary
modification `F' --s--> F --p--> i_* Q` along `q`, the morphism `t : F → F'` with
`t ≫ s = ϖ = s ≫ t`, and `f' : F' → E₂` with `s ≫ f = f' ≫ ϖ` and `t ≫ f' = f`. -/
structure ModificationStep {E₂ : D} (F : D) (f : F ⟶ E₂) where
  /-- The elementary modification. -/
  F' : D
  /-- The image of `f_κ`. -/
  Q : Dκ
  /-- The kernel of `f_κ`. -/
  V : Dκ
  /-- The cokernel of `f_κ`. -/
  W : Dκ
  /-- The surjection of `F_κ` onto the image. -/
  q : H.iPull.obj F ⟶ Q
  /-- The inclusion of the image. -/
  j : Q ⟶ H.iPull.obj E₂
  /-- The inclusion of the kernel. -/
  ι : V ⟶ H.iPull.obj F
  /-- The projection to the cokernel. -/
  π : H.iPull.obj E₂ ⟶ W
  /-- The morphism `F' → F`. -/
  s : F' ⟶ F
  /-- The connecting morphism of the modification. -/
  δQ : H.iStar.obj Q ⟶ F'⟦(1 : ℤ)⟧
  /-- The morphism `F → F'` with `t ≫ s = ϖ`. -/
  t : F ⟶ F'
  /-- The new morphism to `E₂`. -/
  f' : F' ⟶ E₂
  mem : H.PR F'
  fac : q ≫ j = H.iPull.map f
  isShortExact_q : H.IsShortExact ι q
  isShortExact_j : H.IsShortExact j π
  distTriang_s : Triangle.mk s (H.adjoint q) δQ ∈ distTriang D
  t_comp_s : t ≫ s = H.ϖ.app F
  s_comp_t : s ≫ t = H.ϖ.app F'
  s_comp_f : s ≫ f = f' ≫ H.ϖ.app E₂
  t_comp_f' : t ≫ f' = f

/-- **A chain of elementary modifications** from `F` with a morphism `f : F → E₂`: a finite
sequence of `ModificationStep`s ending with an isomorphism. -/
inductive ModificationChain {E₂ : D} : (F : D) → (F ⟶ E₂) → Type (max u₁ u₂ v₁ v₂)
  /-- The chain ends where `f` is an isomorphism. -/
  | done {F : D} (f : F ⟶ E₂) (hf : IsIso f) : ModificationChain F f
  /-- One step, followed by a chain from the modification. -/
  | cons {F : D} {f : F ⟶ E₂} (S : H.ModificationStep F f) (rest : ModificationChain S.F' S.f') :
      ModificationChain F f

namespace ModificationChain

variable {H} {E₂ : D}

/-- The number of steps. -/
def length : {F : D} → {f : F ⟶ E₂} → H.ModificationChain F f → ℕ
  | _, _, done _ _ => 0
  | _, _, cons _ rest => rest.length + 1

end ModificationChain

variable {H}

omit [IsTriangulated D] [IsTriangulated Dκ] in
/-- Morphisms out of a short exact sequence's third term are determined on the middle term. -/
theorem eq_of_comp_eq_of_isShortExact {X₁ X₂ X₃ Y : Dκ} {a : X₁ ⟶ X₂} {b : X₂ ⟶ X₃}
    (h : H.IsShortExact a b) (hY : H.Pκ Y) {u v : X₃ ⟶ Y} (huv : b ≫ u = b ≫ v) : u = v := by
  obtain ⟨h₁, -, -, δ, hT⟩ := h
  obtain ⟨y, hy⟩ := Triangle.yoneda_exact₃ _ hT (u - v)
    (by dsimp; rw [Preadditive.comp_sub, huv, sub_self])
  have : y = 0 := eq_zero_of_shift_one (fun z =>
    H.Pκ_isAbelianSubcategory.hom_shift_eq_zero (X := ⟨_, h₁⟩) (Y := ⟨_, hY⟩) z (by norm_num)) y
  rw [← sub_eq_zero, hy, this, comp_zero]

omit [IsTriangulated D] [IsTriangulated Dκ] in
/-- Morphisms into the first term of a short exact sequence are determined after composing with
the first morphism. -/
theorem eq_of_comp_eq_of_isShortExact' {X₁ X₂ X₃ Y : Dκ} {a : X₁ ⟶ X₂} {b : X₂ ⟶ X₃}
    (h : H.IsShortExact a b) (hY : H.Pκ Y) {u v : Y ⟶ X₁} (huv : u ≫ a = v ≫ a) : u = v := by
  obtain ⟨-, -, h₃, δ, hT⟩ := h
  exact eq_of_comp_mor₁_eq_of_distTriang hT (fun z =>
    H.Pκ_isAbelianSubcategory.hom_shift_eq_zero (X := ⟨_, hY⟩) (Y := ⟨_, h₃⟩) z (by norm_num))
    huv

variable (H) in
/-- **One step** of the chain, from `f : F → E₂` and `g : E₂ → F` with
`f ≫ g = ϖ^(m+1)` and `g ≫ f = ϖ^(m+1)`: the step, and `g' : E₂ → F'` with
`f' ≫ g' = ϖ^m` and `g' ≫ f' = ϖ^m`. -/
theorem exists_step {F E₂ : D} (hF : H.PR F) (hE₂ : H.PR E₂) (f : F ⟶ E₂) (g : E₂ ⟶ F)
    (m : ℕ) (hfg : f ≫ g = iterComp (H.ϖ.app F) (m + 1))
    (hgf : g ≫ f = iterComp (H.ϖ.app E₂) (m + 1)) :
    ∃ (S : H.ModificationStep F f) (g' : E₂ ⟶ S.F'),
      S.f' ≫ g' = iterComp (H.ϖ.app S.F') m ∧ g' ≫ S.f' = iterComp (H.ϖ.app E₂) m := by
  obtain ⟨Q, V, W, q, j, ι, π, δ₁, δ₂, hQ, hV, hW, hfac, h₁, h₂⟩ :=
    ObjectProperty.IsAbelianSubcategory.exists_image_factorization
      ((H.PR_iff F).1 hF) ((H.PR_iff E₂).1 hE₂) (H.iPull.map f)
  have hFκ := (H.PR_iff F).1 hF
  have hE₂κ := (H.PR_iff E₂).1 hE₂
  have hq : H.IsShortExact ι q := ⟨hV, hFκ, hQ, δ₁, h₁⟩
  have hj : H.IsShortExact j π := ⟨hQ, hE₂κ, hW, δ₂, h₂⟩
  obtain ⟨F', s, δs, hT⟩ := distinguished_cocone_triangle₁ (H.adjoint q)
  have hF' := (H.elementaryModification_mem hq hT).1
  obtain ⟨t, ⟨hts, hst, -⟩, -⟩ := H.elementaryModification_t hq hT
  -- the morphism `f'`
  have hfu : f ≫ H.adj.unit.app E₂ = H.adjoint q ≫ H.iStar.map j := by
    rw [adjoint_eq, Category.assoc, ← H.iStar.map_comp, hfac]
    simp
  have hz : s ≫ H.adjoint q = 0 := comp_distTriang_mor_zero₁₂ _ hT
  obtain ⟨f', hf'⟩ := H.exists_eq_comp_ϖ (s ≫ f) (by
    rw [Category.assoc, hfu, ← Category.assoc, hz, zero_comp])
  -- the morphism `g'`
  have hgq : H.iPull.map g ≫ q = 0 := by
    refine H.eq_of_comp_eq_of_isShortExact' hj hE₂κ ?_
    rw [Category.assoc, hfac, ← H.iPull.map_comp, hgf, iterComp_succ, H.iPull.map_comp,
      H.iPull_map_ϖ, zero_comp, zero_comp]
  have hgp : g ≫ H.adjoint q = 0 := by
    rw [← H.adj.homEquiv_naturality_left, hgq, adjoint_eq] at *
    rw [H.adj.homEquiv_unit, Functor.map_zero, comp_zero]
  obtain ⟨g', hg'⟩ := Triangle.coyoneda_exact₂ _ hT g hgp
  dsimp at hg'
  have hϖ : ∀ {X Y : D} (h : X ⟶ Y), H.ϖ.app X ≫ h = h ≫ H.ϖ.app Y := fun h => by
    have := H.ϖ.naturality h; simp at this; exact this.symm
  let S : H.ModificationStep F f :=
    { F' := F'
      Q := Q
      V := V
      W := W
      q := q
      j := j
      ι := ι
      π := π
      s := s
      δQ := δs
      t := t
      f' := f'
      mem := hF'
      fac := hfac
      isShortExact_q := hq
      isShortExact_j := hj
      distTriang_s := hT
      t_comp_s := hts
      s_comp_t := hst
      s_comp_f := hf'
      t_comp_f' := by
        refine H.eq_of_comp_ϖ_eq hF hE₂ ?_
        rw [Category.assoc, ← hf', ← Category.assoc, hts, hϖ]
        rfl }
  refine ⟨S,
    g', ?_, ?_⟩
  · dsimp
    -- `f' ≫ g ≫ ... `: first `f' ≫ g = ϖ^m ≫ s`
    have h1 : f' ≫ g = iterComp (H.ϖ.app F') m ≫ s := by
      refine H.eq_zero_of_ϖ_comp hF' hF _ ?_ |> sub_eq_zero.mp
      rw [Preadditive.comp_sub, ← Category.assoc, hϖ, Category.assoc, ← Category.assoc f',
        ← hf', Category.assoc, hfg, ← Category.assoc, ← iterComp_succ, iterComp_app_comp,
        iterComp_succ']
      exact sub_self _
    refine H.eq_of_comp_eq hT hQ hF' ?_
    rw [Category.assoc, ← hg', h1]
  · dsimp
    refine H.eq_of_comp_ϖ_eq hE₂ hE₂ ?_
    rw [Category.assoc, ← hf', ← Category.assoc, ← hg', hgf, iterComp_succ']

/-- **The chain from a pair of morphisms whose composites are powers of `ϖ`.** -/
theorem nonempty_modificationChain {E₂ : D} (hE₂ : H.PR E₂) :
    ∀ (m : ℕ) {F : D} (_ : H.PR F) (f : F ⟶ E₂) (g : E₂ ⟶ F),
      f ≫ g = iterComp (H.ϖ.app F) m → g ≫ f = iterComp (H.ϖ.app E₂) m →
        Nonempty (H.ModificationChain F f)
  | 0, _, _, f, g, hfg, hgf => ⟨.done f ⟨g, hfg, hgf⟩⟩
  | m + 1, _, hF, f, g, hfg, hgf => by
    obtain ⟨S, g', h₁, h₂⟩ := exists_step H hF hE₂ f g m hfg hgf
    obtain ⟨rest⟩ := nonempty_modificationChain hE₂ m S.mem S.f' g' h₁ h₂
    exact ⟨.cons S rest⟩

/-- **Two families with isomorphic generic fibres are joined by a chain of elementary
modifications.** For families `E₁`, `E₂` and an isomorphism `ψ : E₁_K ≅ E₂_K` there are `a : ℕ`, a
morphism `f : E₁ → E₂` whose generic fibre is `ϖ^a ψ`, and a chain of elementary modifications
from `(E₁, f)` ending with an isomorphism. -/
theorem exists_modificationChain {E₁ E₂ : D} (hE₁ : H.PR E₁) (hE₂ : H.PR E₂)
    (ψ : H.gen.obj E₁ ≅ H.gen.obj E₂) :
    ∃ (a : ℕ) (f : E₁ ⟶ E₂), H.gen.map f = iterComp (H.ϖK.app (H.gen.obj E₁)) a ≫ ψ.hom ∧
      Nonempty (H.ModificationChain E₁ f) := by
  obtain ⟨a, f, hf⟩ := H.exists_gen_map_eq hE₁ hE₂ ψ.hom
  obtain ⟨b, g, hg⟩ := H.exists_gen_map_eq hE₂ hE₁ ψ.inv
  have hgen : ∀ (X : D) (n : ℕ), H.gen.map (iterComp (H.ϖ.app X) n) =
      iterComp (H.ϖK.app (H.gen.obj X)) n := fun X n => by
    rw [Functor.map_iterComp, H.gen_map_ϖ]
  refine ⟨a, f, hf, nonempty_modificationChain hE₂ (a + b) hE₁ f g ?_ ?_⟩
  · refine H.gen_map_injective hE₁ hE₁ ?_
    dsimp only
    rw [H.gen.map_comp, hf, hg, hgen, iterComp_add, Category.assoc, ← Category.assoc ψ.hom,
      ← iterComp_app_comp, Category.assoc, ψ.hom_inv_id]
    simp
  · refine H.gen_map_injective hE₂ hE₂ ?_
    dsimp only
    rw [H.gen.map_comp, hf, hg, hgen, Nat.add_comm, iterComp_add, Category.assoc,
      ← Category.assoc ψ.inv, ← iterComp_app_comp, Category.assoc, ψ.inv_hom_id]
    simp

namespace ModificationStep

variable {E₂ : D} {F : D} {f : F ⟶ E₂}

omit [IsTriangulated D] [IsTriangulated Dκ] in
/-- **The images grow along the chain.** If `S` is a step from `f : F → E₂` and
`F'_κ --q'--> Q' --j'--> E₂_κ` is a factorization of `f'_κ` with `j'` a monomorphism of `𝒫_κ`
(the image of the next step, or `E₂_κ` itself at the end), then the image `Q` of `f_κ` is
contained in `Q'`: there is `ι : Q → Q'` with `ι ≫ j' = j` and `q ≫ ι = t_κ ≫ q'`. -/
theorem exists_image_le (S : H.ModificationStep F f) {Q' W' : Dκ}
    (q' : H.iPull.obj S.F' ⟶ Q') (j' : Q' ⟶ H.iPull.obj E₂) {π' : H.iPull.obj E₂ ⟶ W'}
    (hj' : H.IsShortExact j' π') (hfac' : q' ≫ j' = H.iPull.map S.f') :
    ∃ ι' : S.Q ⟶ Q', ι' ≫ j' = S.j ∧ S.q ≫ ι' = H.iPull.map S.t ≫ q' := by
  have hV := S.isShortExact_q.1
  have hQ := S.isShortExact_q.2.2.1
  have hE₂κ := S.isShortExact_j.2.1
  have hκ : H.iPull.map S.t ≫ q' ≫ j' = S.q ≫ S.j := by
    rw [hfac', ← H.iPull.map_comp, S.t_comp_f', S.fac]
  obtain ⟨-, -, -, δ, hT⟩ := S.isShortExact_q
  have hz : S.ι ≫ S.q = 0 := comp_distTriang_mor_zero₁₂ _ hT
  have h0 : S.ι ≫ H.iPull.map S.t ≫ q' = 0 := by
    refine H.eq_of_comp_eq_of_isShortExact' hj' hV ?_
    rw [Category.assoc, Category.assoc, hκ, ← Category.assoc, hz, zero_comp, zero_comp]
  obtain ⟨ι', hι'⟩ := Triangle.yoneda_exact₂ _ hT _ h0
  dsimp at hι'
  refine ⟨ι', ?_, hι'.symm⟩
  refine H.eq_of_comp_eq_of_isShortExact S.isShortExact_q hE₂κ ?_
  rw [← Category.assoc, ← hι', Category.assoc, hκ]

end ModificationStep

end DVRFibreHypotheses

end CategoryTheory.Triangulated
