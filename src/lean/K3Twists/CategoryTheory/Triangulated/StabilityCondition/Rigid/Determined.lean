/-
Copyright (c) 2026 Chris Dare. All rights reserved.
Released under the MIT license.
-/
import K3Twists.CategoryTheory.Triangulated.SerreFunctor.OpenOrbit
import K3Twists.CategoryTheory.Triangulated.StabilityCondition.Rigid.Finiteness

/-!
# Rigid objects are determined by their ordered semistable factors

Let `C` be a Hom-finite `k`-linear pretriangulated category with a Serre functor naturally
isomorphic to `⟦2⟧`, and let `0 = M₀ → M₁ → ⋯ → Mₙ ≅ M` be an HN filtration of `M` for a phase
predicate with no maps from higher to lower phase, with factors `A_i` in the triangles
`M_i → M_{i+1} → A_i`.

* `selfExtDim_chain_le`: `dim Ext¹(M_j, M_j) ≤ dim Ext¹(M, M)` for every prefix `M_j`; so the
  prefixes of a rigid object are rigid (`selfExtDim_chain_eq_zero_of_rigid`).
* `exists_selfExtDim_eq_sum_add_two_mul_of_serre`: `dim Ext¹(M, M) = ∑ dim Ext¹(A_i, A_i) + 2d`
  for a natural number `d`, the sum of the defects of the triangles of the filtration; no evenness
  of `dim Ext¹` is assumed.
* `nonempty_iso_of_rigid_of_hnFiltration`: given the input `OpenOrbitInput`, two rigid objects
  with HN filtrations of the same length and isomorphic factors in each place are isomorphic. The
  induction runs along the prefixes: at each step the triangle `M_j → M_{j+1} → A_j` has zero
  defect, so its middle term is fixed by its outer terms.
* `PreStabilityCondition.WithClassMap.rigidDeterminedByFactors_of_openOrbit`: the statement
  `RigidDeterminedByFactors` at every prestability condition.
* `PreStabilityCondition.WithClassMap.exists_finite_rigid_of_mass_le_of_openOrbit`: finitely many
  indecomposable rigid objects of bounded mass, up to shift, assuming only that rigid semistable
  objects are determined by their phase and class.

## Tags

rigid object, Harder–Narasimhan filtration, open orbit, Mukai's lemma
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated

universe w w' v u

namespace CategoryTheory.Triangulated

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [HasZeroObject C] [HasShift C ℤ]
  [Preadditive C] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] [Linear k C]
  [SerreFunctor.HomFinite k C] (D : SerreFunctor.SerreFunctorData k C)
  (e : D.S ≅ shiftFunctor C (2 : ℤ)) {P : ℝ → ObjectProperty C}
  (hvan : ∀ φ₁ φ₂ A B, φ₂ < φ₁ → P φ₁ A → P φ₂ B → ∀ f : A ⟶ B, f = 0)

include hvan in
/-- The triangles of an HN filtration have `Hom(M_i, A_i) = 0`. -/
private theorem hnTriangle_hom_eq_zero {E : C} (F : HNFiltration C P E) (i : Fin F.n)
    (f : (F.triangle i).obj₁ ⟶ (F.triangle i).obj₃) : f = 0 :=
  PostnikovTower.triangle_hom_eq_zero F.toPostnikovTower (fun i j hji =>
    hvan (F.φ j) (F.φ i) _ _ (F.hφ hji) (F.semistable j) (F.semistable i)) i f

include e hvan

/-- **The prefixes of an HN filtration have no more self-extensions than the object.** -/
theorem selfExtDim_chain_le {E : C} (F : HNFiltration C P E) (j : ℕ) (hj : j ≤ F.n) :
    selfExtDim k (F.chain.obj' j hj) ≤ selfExtDim k E := by
  suffices h : ∀ m j (hj : j ≤ F.n), j + m = F.n → selfExtDim k (F.chain.obj' j hj) ≤
      selfExtDim k E from h _ j hj (Nat.add_sub_cancel' hj)
  intro m
  induction m with
  | zero =>
    intro j hj hjm
    have : F.chain.obj' j hj = F.chain.right := congrArg F.chain.obj (Fin.ext (by simp; lia))
    rw [this, selfExtDim_congr k F.top_iso.some]
  | succ m ih =>
    intro j hj hjm
    have hT := selfExtDim_add_le_of_serre D e _ (F.triangle_dist ⟨j, by lia⟩)
      (hnTriangle_hom_eq_zero hvan F ⟨j, by lia⟩)
    rw [selfExtDim_congr k (F.triangle_obj₁ ⟨j, by lia⟩).some,
      selfExtDim_congr k (F.triangle_obj₂ ⟨j, by lia⟩).some] at hT
    exact (Nat.le_of_add_right_le hT).trans (ih (j + 1) (by lia) (by lia))

/-- **The prefixes of the HN filtration of a rigid object are rigid.** -/
theorem selfExtDim_chain_eq_zero_of_rigid {E : C} (hE : selfExtDim k E = 0)
    (F : HNFiltration C P E) (j : ℕ) (hj : j ≤ F.n) : selfExtDim k (F.chain.obj' j hj) = 0 :=
  Nat.eq_zero_of_le_zero (hE ▸ selfExtDim_chain_le D e hvan F j hj)

variable [∀ n : ℤ, (shiftFunctor C n).Linear k]

/-- **The defect of an HN filtration is even**: `dim Ext¹(E, E) = ∑ dim Ext¹(A_i, A_i) + 2d`, with
`d` the sum of the dimensions `dim (V_i ⧸ T_{ξ_i})` of the triangles of the filtration. No
evenness of `dim Ext¹` is assumed. -/
theorem exists_selfExtDim_eq_sum_add_two_mul_of_serre {E : C} (F : HNFiltration C P E) :
    ∃ d : ℕ, selfExtDim k E = ∑ i, selfExtDim k (F.factor i) + 2 * d := by
  have key : ∀ j (hj : j ≤ F.n), ∃ d : ℕ, selfExtDim k (F.chain.obj' j hj) =
      ∑ i : Fin j, selfExtDim k (F.factor ⟨i, by lia⟩) + 2 * d := by
    intro j
    induction j with
    | zero =>
      intro hj
      refine ⟨0, ?_⟩
      simp only [Finset.univ_eq_empty, Finset.sum_empty, mul_zero, add_zero]
      have h0 : IsZero (F.chain.obj' 0 hj) := F.base_isZero
      haveI : Subsingleton (F.chain.obj' 0 hj ⟶ (F.chain.obj' 0 hj)⟦(1 : ℤ)⟧) :=
        ⟨fun a b => h0.eq_of_src a b⟩
      exact Module.finrank_zero_of_subsingleton
    | succ j ih =>
      intro hj
      obtain ⟨d, hd⟩ := ih (by lia)
      let i : Fin F.n := ⟨j, by lia⟩
      have hT := selfExtDim_eq_add_two_mul k D e (F.triangle_dist i)
        (hnTriangle_hom_eq_zero hvan F i)
      rw [selfExtDim_congr k (F.triangle_obj₁ i).some,
        selfExtDim_congr k (F.triangle_obj₂ i).some] at hT
      refine ⟨d + Module.finrank k (((F.triangle i).obj₃ ⟶ (F.triangle i).obj₁⟦(1 : ℤ)⟧) ⧸
        orbitTangent k (F.triangle i)), ?_⟩
      rw [Fin.sum_univ_castSucc]
      simp only [Fin.val_castSucc, Fin.val_last]
      change _ = _ + selfExtDim k (F.triangle i).obj₃ + _
      rw [hT, hd]
      ring
  obtain ⟨d, hd⟩ := key F.n le_rfl
  refine ⟨d, ?_⟩
  have : F.chain.obj' F.n le_rfl = F.chain.right := rfl
  rw [← selfExtDim_congr k F.top_iso.some, ← this, hd]

/-- **A rigid object is determined by its ordered semistable factors**, from the input
`OpenOrbitInput`: two rigid objects with HN filtrations of the same length whose factors are
isomorphic in each place are isomorphic. -/
theorem nonempty_iso_of_rigid_of_hnFiltration (hOO : OpenOrbitInput.{w, v} k) {M M' : C}
    (hM : selfExtDim k M = 0) (hM' : selfExtDim k M' = 0) (F : HNFiltration C P M)
    (G : HNFiltration C P M') (h : F.n = G.n)
    (hfac : ∀ j, Nonempty (F.factor j ≅ G.factor (Fin.cast h j))) : Nonempty (M ≅ M') := by
  have key : ∀ j (hj : j ≤ F.n),
      Nonempty (F.chain.obj' j hj ≅ G.chain.obj' j (h ▸ hj)) := by
    intro j
    induction j with
    | zero =>
      intro hj
      exact ⟨(F.base_isZero : IsZero (F.chain.obj' 0 hj)).iso G.base_isZero⟩
    | succ j ih =>
      intro hj
      obtain ⟨ι⟩ := ih (by lia)
      let TF := F.triangle ⟨j, by lia⟩
      let TG := G.triangle ⟨j, by lia⟩
      let α : TF.obj₁ ≅ TG.obj₁ :=
        (F.triangle_obj₁ ⟨j, by lia⟩).some ≪≫ ι ≪≫ (G.triangle_obj₁ ⟨j, by lia⟩).some.symm
      let β : TF.obj₃ ≅ TG.obj₃ := (hfac ⟨j, by lia⟩).some
      have h₁ : selfExtDim k TF.obj₁ = 0 := by
        rw [selfExtDim_congr k (F.triangle_obj₁ ⟨j, by lia⟩).some]
        exact selfExtDim_chain_eq_zero_of_rigid D e hvan hM F _ _
      have h₂ : selfExtDim k TF.obj₂ = 0 := by
        rw [selfExtDim_congr k (F.triangle_obj₂ ⟨j, by lia⟩).some]
        exact selfExtDim_chain_eq_zero_of_rigid D e hvan hM F _ _
      have h₃ : selfExtDim k TF.obj₃ = 0 :=
        selfExtDim_factor_eq_zero_of_rigid D e hvan hM F ⟨j, by lia⟩
      have g₁ : selfExtDim k TG.obj₁ = 0 := by
        rw [selfExtDim_congr k (G.triangle_obj₁ ⟨j, by lia⟩).some]
        exact selfExtDim_chain_eq_zero_of_rigid D e hvan hM' G _ _
      have g₂ : selfExtDim k TG.obj₂ = 0 := by
        rw [selfExtDim_congr k (G.triangle_obj₂ ⟨j, by lia⟩).some]
        exact selfExtDim_chain_eq_zero_of_rigid D e hvan hM' G _ _
      have g₃ : selfExtDim k TG.obj₃ = 0 :=
        selfExtDim_factor_eq_zero_of_rigid D e hvan hM' G ⟨j, by lia⟩
      obtain ⟨κ⟩ := nonempty_iso_obj₂_of_selfExtDim_eq k hOO D e (F.triangle_dist _)
        (G.triangle_dist _) α β (hnTriangle_hom_eq_zero hvan F _) (by rw [h₁, h₂, h₃])
        (by rw [g₁, g₂, g₃])
      exact ⟨(F.triangle_obj₂ ⟨j, by lia⟩).some.symm ≪≫ κ ≪≫ (G.triangle_obj₂ ⟨j, by lia⟩).some⟩
  obtain ⟨ι⟩ := key F.n le_rfl
  have hG : G.chain.obj' F.n (h ▸ le_rfl) = G.chain.right :=
    congrArg G.chain.obj (Fin.ext (by simp [h]))
  exact ⟨F.top_iso.some.symm ≪≫ ι ≪≫ eqToIso hG ≪≫ G.top_iso.some⟩

end CategoryTheory.Triangulated

namespace CategoryTheory.Triangulated.PreStabilityCondition.WithClassMap

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [HasZeroObject C] [HasShift C ℤ]
  [Preadditive C] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] [IsTriangulated C]
  [Linear k C] [∀ n : ℤ, (shiftFunctor C n).Linear k] [SerreFunctor.HomFinite k C]
  {Λ : Type w'} [AddCommGroup Λ] {v : K₀ C →+ Λ} (σ : WithClassMap C v)

omit [IsTriangulated C] in
/-- **Rigid objects are determined by their ordered semistable factors** at every prestability
condition, from the input `OpenOrbitInput`. -/
theorem rigidDeterminedByFactors_of_openOrbit (hOO : OpenOrbitInput.{w, v} k)
    (D : SerreFunctor.SerreFunctorData k C) (e : D.S ≅ shiftFunctor C (2 : ℤ)) :
    RigidDeterminedByFactors k σ :=
  fun _ _ hM hM' F G h _ _ hfac =>
    nonempty_iso_of_rigid_of_hnFiltration D e σ.slicing.hom_vanishing hOO hM hM' F G h hfac

/-- **Finitely many rigid objects of bounded mass, up to shift**, from the input
`OpenOrbitInput` and the statement that rigid semistable objects are determined by their phase
and class: `exists_finite_rigid_of_mass_le` with its first determination statement proved. -/
theorem exists_finite_rigid_of_mass_le_of_openOrbit (hOO : OpenOrbitInput.{w, v} k)
    (D : SerreFunctor.SerreFunctorData k C) (e : D.S ≅ shiftFunctor C (2 : ℤ))
    (hss : RigidSemistableDeterminedByClass k σ) {N : Λ → ℝ} {K : ℝ} (hK : σ.HasSupport N K)
    (hN : ∀ r : ℝ, {x | N x ≤ r}.Finite)
    (hs₀ : ∃ s₀ : ℝ, 0 < s₀ ∧ ∀ φ X, σ.slicing.P φ X → ¬IsZero X → s₀ ≤ ‖σ.charge X‖)
    (T : ℝ) :
    ∃ S : Set C, S.Finite ∧ ∀ E : C, Indecomposable E → selfExtDim k E = 0 → σ.mass E ≤ T →
      ∃ F ∈ S, ∃ a : ℤ, Nonempty (E ≅ F⟦a⟧) :=
  σ.exists_finite_rigid_of_mass_le D e (σ.rigidDeterminedByFactors_of_openOrbit hOO D e) hss hK
    hN hs₀ T

end CategoryTheory.Triangulated.PreStabilityCondition.WithClassMap
