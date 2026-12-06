/-
Copyright (c) 2026 Chris Dare. All rights reserved.
Released under the MIT license.
-/
import DerivedAlgGeo.CategoryTheory.Linear.SerreFunctor.Basic
import K3Twists.CategoryTheory.Triangulated.HomDefect
import DerivedAlgGeo.CategoryTheory.Triangulated.PostnikovTower
/-!
# Hom groups that split along a triangle or a tower

Let `C` be a `k`-linear Hom-finite pretriangulated category. Applying `Hom(S, -)` to a
distinguished triangle `K → E → Q → K⟦1⟧` gives a long exact sequence whose connecting maps
`Hom(S, Q⟦i⟧) → Hom(S, K⟦i + 1⟧)` are the only obstruction to additivity of dimensions. This
file records when they vanish for degree reasons, and the same for `Hom(-, X)`.

## Covariant: degrees that do not meet

* `Pretriangulated.Triangle.finrank_hom_obj₂_eq_add`: if for each `i` one of `Hom(S, Q⟦i⟧)` and
  `Hom(S, K⟦i + 1⟧)` is zero, then `dim Hom(S, E⟦j⟧) = dim Hom(S, K⟦j⟧) + dim Hom(S, Q⟦j⟧)`.
* `Triangulated.PostnikovTower.finrank_hom_eq_sum`: along a Postnikov tower whose factor `j` has
  `Hom(S, -⟦q⟧)` supported on a set `D_j`, with `q + 1 ∉ D_{j'}` for `q ∈ D_j` and every earlier
  factor `j' < j`, the dimensions add up in every degree.
* `Triangulated.PostnikovTower.finrank_hom_eq_sum_of_degrees`, **Ext along a tower with
  separated degrees**: for a tower with factors `X₁, …, X_n, Z`, with `Hom(S, X_j⟦i⟧) = 0` for
  `i ≠ p + j - 1` and `Hom(S, Z⟦i⟧) = 0` for `i ∉ {p + n - 1, p + n}`,
  `dim Hom(S, E⟦i⟧) = ∑_j dim Hom(S, X_j⟦i⟧) + dim Hom(S, Z⟦i⟧)` for every `i`.
* `Int.not_concentrated_of_halfTurn`: the arithmetic step that rules out one degree when the
  tower is one string of `C^{⊕ g₂}` followed by `Z`, given the half-turn identity
  `|χ(S₁, S₂)| = g₁g₂ - |χ(S₁, Z)|` of the Mukai lattice.

## Contravariant: a count through a quotient

* `Pretriangulated.Triangle.finrank_hom_obj₂_eq_add_of_factor`: for a distinguished triangle
  `U → E → T → U⟦1⟧` and an object `X` with `Hom(U⟦1⟧, X) = 0`, if every map `U → X` factors
  through some `π : U → P` with `Hom(T, P⟦1⟧) = 0`, then
  `dim Hom(E, X) = dim Hom(T, X) + dim Hom(U, X)`: every map `U → X` extends over `E`.
* `Pretriangulated.Triangle.finrank_hom_obj₂_eq_add_mul_of_biproduct`: the case
  `U = S₀^{⊕ g}`, `π = π₀^{⊕ g}`, `X = O⟦1⟧` with `Hom(S₀, O) = 0`: then
  `dim Hom(E, O⟦1⟧) = dim Hom(T, O⟦1⟧) + g · dim Hom(S₀, O⟦1⟧)`. This is the count behind the
  corrected `h¹` of Liu's Example 9.3
  (`AlgebraicGeometry/Surface/K3/PicardRankOne/LiuExample.lean`).

## Tags

long exact sequence, Postnikov tower, Ext groups, degree separation
-/

noncomputable section

open CategoryTheory Limits Module

namespace CategoryTheory

namespace Pretriangulated

variable {k : Type*} [Field k] {C : Type*} [Category C] [HasZeroObject C] [HasShift C ℤ]
  [Preadditive C] [∀ n : ℤ, (CategoryTheory.shiftFunctor C n).Additive] [Pretriangulated C]
  [CategoryTheory.Linear k C] [SerreFunctor.HomFinite k C]

namespace Triangle

variable (k) in
/-- **A triangle on which `Hom(S, -)` splits.** If for every `i` one of `Hom(S, Q⟦i⟧)` and
`Hom(S, K⟦i + 1⟧)` vanishes, every connecting map vanishes and
`dim Hom(S, E⟦j⟧) = dim Hom(S, K⟦j⟧) + dim Hom(S, Q⟦j⟧)`. -/
theorem finrank_hom_obj₂_eq_add {T : Triangle C} (hT : T ∈ distTriang C) (S : C)
    (hδ : ∀ i : ℤ, (∀ g : S ⟶ T.obj₃⟦i⟧, g = 0) ∨ (∀ g : S ⟶ T.obj₁⟦i + 1⟧, g = 0)) (j : ℤ) :
    finrank k (S ⟶ T.obj₂⟦j⟧) = finrank k (S ⟶ T.obj₁⟦j⟧) + finrank k (S ⟶ T.obj₃⟦j⟧) := by
  have _ : ∀ (X : C) (i : ℤ), FiniteDimensional k (ShiftedHom S X i) :=
    fun X i ↦ inferInstanceAs (FiniteDimensional k (S ⟶ X⟦i⟧))
  have hc : ∀ i, T.homConnecting k S i = 0 := fun i ↦ by
    refine LinearMap.ext fun g ↦ ?_
    rcases hδ i with h | h
    · simp [h g]
    · exact h _
  obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by ring⟩
  have hker : LinearMap.ker (T.homMor₁ k S (i + 1)) = ⊥ := by
    rw [← range_homConnecting k S hT i, hc i, LinearMap.range_zero]
  have hrange : LinearMap.range (T.homMor₂ k S (i + 1)) = ⊤ := by
    rw [range_homMor₂ k S hT, hc, LinearMap.ker_zero]
  have h1 := LinearMap.finrank_range_add_finrank_ker (T.homMor₂ k S (i + 1))
  rw [hrange, ← range_homMor₁ k S hT,
    LinearMap.finrank_range_of_inj (LinearMap.ker_eq_bot.1 hker), finrank_top] at h1
  change finrank k (ShiftedHom S T.obj₂ (i + 1)) =
    finrank k (ShiftedHom S T.obj₁ (i + 1)) + finrank k (ShiftedHom S T.obj₃ (i + 1))
  lia

variable (k) in
/-- **Every map out of `U` extends over `E` when it factors through a quotient that `T` cannot
reach.** For a distinguished triangle `U → E → T → U⟦1⟧` and an object `X` with
`Hom(U⟦1⟧, X) = 0`, if every map `U → X` factors through `π : U → P` and `Hom(T, P⟦1⟧) = 0`, then
`dim Hom(E, X) = dim Hom(T, X) + dim Hom(U, X)`. -/
theorem finrank_hom_obj₂_eq_add_of_factor {U E T P X : C} {u : U ⟶ E} {v : E ⟶ T}
    {w : T ⟶ U⟦(1 : ℤ)⟧} (hT : Triangle.mk u v w ∈ distTriang C)
    (h₀ : ∀ h : U⟦(1 : ℤ)⟧ ⟶ X, h = 0) (π : U ⟶ P)
    (hfac : ∀ f : U ⟶ X, ∃ f' : P ⟶ X, f = π ≫ f') (hTP : ∀ h : T ⟶ P⟦(1 : ℤ)⟧, h = 0) :
    finrank k (E ⟶ X) = finrank k (T ⟶ X) + finrank k (U ⟶ X) := by
  -- `π` extends over `E`: the obstruction is a map `T⟦-1⟧ → P`, and there are none.
  have hzero : ∀ h : T⟦(-1 : ℤ)⟧ ⟶ P, h = 0 := fun h ↦ by
    apply (CategoryTheory.shiftFunctor C (1 : ℤ)).map_injective
    have := hTP ((shiftFunctorCompIsoId C (-1 : ℤ) 1 (by lia)).inv.app T ≫ h⟦(1 : ℤ)⟧')
    rw [Functor.map_zero]
    exact (cancel_epi _).1 (this.trans comp_zero.symm)
  obtain ⟨g₀, hg₀⟩ : ∃ g₀ : E ⟶ P, π = u ≫ g₀ :=
    yoneda_exact₂ _ (inv_rot_of_distTriang _ hT) π (hzero _)
  let Φ : (E ⟶ X) →ₗ[k] (U ⟶ X) := Linear.leftComp k X u
  let Ψ : (T ⟶ X) →ₗ[k] (E ⟶ X) := Linear.leftComp k X v
  have hΦ : LinearMap.range Φ = ⊤ := by
    refine LinearMap.range_eq_top.2 fun f ↦ ?_
    obtain ⟨f', rfl⟩ := hfac f
    refine ⟨g₀ ≫ f', ?_⟩
    change u ≫ g₀ ≫ f' = π ≫ f'
    rw [hg₀, Category.assoc]
  have hΨ : Function.Injective Ψ := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro h hh
    obtain ⟨h', rfl⟩ := yoneda_exact₃ _ hT h hh
    rw [h₀ h', comp_zero]
  have hex : LinearMap.range Ψ = LinearMap.ker Φ := by
    ext g
    constructor
    · rintro ⟨h, rfl⟩
      change u ≫ v ≫ h = 0
      have h0 : u ≫ v = 0 := comp_distTriang_mor_zero₁₂ _ hT
      rw [← Category.assoc, h0, zero_comp]
    · intro hg
      obtain ⟨g', rfl⟩ := yoneda_exact₂ _ hT g hg
      exact ⟨g', rfl⟩
  have h1 := LinearMap.finrank_range_add_finrank_ker Φ
  rw [hΦ, finrank_top, ← hex, LinearMap.finrank_range_of_inj hΨ] at h1
  lia

omit [HasZeroObject C] [∀ n : ℤ, (CategoryTheory.shiftFunctor C n).Additive] [Pretriangulated C]
  [SerreFunctor.HomFinite k C] in
variable (k) in
/-- `Hom(⨁_{j < g} S₀, X) ≃ Hom(S₀, X)^g`, `k`-linearly. -/
def biproductHomLinearEquiv {g : ℕ} (S₀ X : C) [HasBiproduct fun _ : Fin g ↦ S₀] :
    ((⨁ fun _ : Fin g ↦ S₀) ⟶ X) ≃ₗ[k] (Fin g → (S₀ ⟶ X)) where
  toFun φ j := biproduct.ι (fun _ : Fin g ↦ S₀) j ≫ φ
  map_add' _ _ := by
    ext j
    simp
  map_smul' _ _ := by
    ext j
    simp
  invFun ψ := biproduct.desc ψ
  left_inv φ := by
    ext j
    simp
  right_inv ψ := by
    ext j
    simp

variable (k) in
/-- **The count through a quotient, for a sum of copies.** Let `S₀^{⊕ g} → E → T → S₀^{⊕ g}⟦1⟧`
be distinguished, `Hom(S₀, O) = 0`, every map `S₀ → O⟦1⟧` factor through `π₀ : S₀ → T'`, and
`Hom(T, T'⟦1⟧) = 0`. Then `dim Hom(E, O⟦1⟧) = dim Hom(T, O⟦1⟧) + g · dim Hom(S₀, O⟦1⟧)`. -/
theorem finrank_hom_obj₂_eq_add_mul_of_biproduct {g : ℕ} {S₀ E T T' O : C}
    {u : (⨁ fun _ : Fin g ↦ S₀) ⟶ E} {v : E ⟶ T} {w : T ⟶ (⨁ fun _ : Fin g ↦ S₀)⟦(1 : ℤ)⟧}
    (hT : Triangle.mk u v w ∈ distTriang C) (hS₀O : ∀ h : S₀ ⟶ O, h = 0) (π₀ : S₀ ⟶ T')
    (hfac : ∀ f : S₀ ⟶ O⟦(1 : ℤ)⟧, ∃ f' : T' ⟶ O⟦(1 : ℤ)⟧, f = π₀ ≫ f')
    (hTT' : ∀ h : T ⟶ T'⟦(1 : ℤ)⟧, h = 0) :
    finrank k (E ⟶ O⟦(1 : ℤ)⟧) = finrank k (T ⟶ O⟦(1 : ℤ)⟧) + g * finrank k (S₀ ⟶ O⟦(1 : ℤ)⟧) := by
  rw [finrank_hom_obj₂_eq_add_of_factor k hT (P := ⨁ fun _ : Fin g ↦ T') ?_
    (biproduct.map fun _ ↦ π₀) ?_ ?_, (biproductHomLinearEquiv k S₀ _).finrank_eq,
    Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  · intro h
    obtain ⟨h', rfl⟩ := (CategoryTheory.shiftFunctor C (1 : ℤ)).map_surjective h
    rw [show h' = 0 from biproduct.hom_ext' _ _ fun j ↦ by rw [comp_zero]; exact hS₀O _,
      Functor.map_zero]
  · intro f
    choose f' hf' using fun j ↦ hfac (biproduct.ι (fun _ : Fin g ↦ S₀) j ≫ f)
    refine ⟨biproduct.desc f', biproduct.hom_ext' _ _ fun j ↦ ?_⟩
    rw [hf' j, biproduct.ι_map_assoc, biproduct.ι_desc]
  · intro h
    let e := (CategoryTheory.shiftFunctor C (1 : ℤ)).mapBiproduct fun _ : Fin g ↦ T'
    rw [← cancel_mono e.hom, zero_comp]
    exact biproduct.hom_ext _ _ fun j ↦ by rw [zero_comp]; exact hTT' _

end Triangle

end Pretriangulated

namespace Triangulated.PostnikovTower

open Pretriangulated

variable {k : Type*} [Field k] {C : Type*} [Category C] [HasZeroObject C] [HasShift C ℤ]
  [Preadditive C] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] [Linear k C]
  [SerreFunctor.HomFinite k C]

omit [HasZeroObject C] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]
  [SerreFunctor.HomFinite k C] in
private theorem finrank_shift_congr (S : C) {X Y : C} (e : X ≅ Y) (q : ℤ) :
    finrank k (S ⟶ X⟦q⟧) = finrank k (S ⟶ Y⟦q⟧) :=
  (Linear.homCongr k (Iso.refl S) ((shiftFunctor C q).mapIso e)).finrank_eq

omit [HasZeroObject C] [HasShift C ℤ] [∀ n : ℤ, (shiftFunctor C n).Additive]
  [Pretriangulated C] in
private theorem forall_eq_zero_of_finrank_eq_zero {S X : C} (h : finrank k (S ⟶ X) = 0)
    (f : S ⟶ X) : f = 0 :=
  (Module.finrank_zero_iff.1 h).elim f 0

variable (k) in
/-- **Hom groups along a tower with separated degrees.** Let the factor `j` of a Postnikov tower
of `E` have `Hom(S, -⟦q⟧)` supported on `D_j`, and suppose that `q ∈ D_j` forces `q + 1 ∉ D_{j'}`
for every earlier factor `j' < j`. Then `dim Hom(S, E⟦q⟧) = ∑_j dim Hom(S, factor_j⟦q⟧)` for every
`q`. -/
theorem finrank_hom_eq_sum {E : C} (P : PostnikovTower C E) (S : C) (D : Fin P.n → Set ℤ)
    (hD : ∀ j q, q ∉ D j → ∀ g : S ⟶ (P.factor j)⟦q⟧, g = 0)
    (hsep : ∀ j j' : Fin P.n, j' < j → ∀ q ∈ D j, q + 1 ∉ D j') (q : ℤ) :
    finrank k (S ⟶ E⟦q⟧) = ∑ j, finrank k (S ⟶ (P.factor j)⟦q⟧) := by
  let f : ℤ → ℕ → ℕ := fun q j ↦
    if h : j < P.n then finrank k (S ⟶ (P.factor ⟨j, h⟩)⟦q⟧) else 0
  have key : ∀ m (hm : m ≤ P.n) (q : ℤ),
      finrank k (S ⟶ (P.chain.obj' m hm)⟦q⟧) = ∑ j ∈ Finset.range m, f q j := by
    intro m
    induction m with
    | zero =>
      intro _ q
      rw [Finset.sum_range_zero]
      have : Subsingleton (S ⟶ (P.chain.obj' 0 (Nat.zero_le _))⟦q⟧) :=
        ⟨fun a b ↦ ((shiftFunctor C q).map_isZero P.base_isZero).eq_of_tgt a b⟩
      exact Module.finrank_zero_of_subsingleton
    | succ m ih =>
      intro hm q
      let i : Fin P.n := ⟨m, by lia⟩
      have hT := P.triangle_dist i
      obtain ⟨e₁⟩ := P.triangle_obj₁ i
      obtain ⟨e₂⟩ := P.triangle_obj₂ i
      have hδ : ∀ q' : ℤ, (∀ g : S ⟶ (P.triangle i).obj₃⟦q'⟧, g = 0) ∨
          (∀ g : S ⟶ (P.triangle i).obj₁⟦q' + 1⟧, g = 0) := by
        intro q'
        by_cases hq : q' ∈ D i
        · right
          refine forall_eq_zero_of_finrank_eq_zero (k := k) ?_
          rw [finrank_shift_congr S e₁, ih (by lia)]
          refine Finset.sum_eq_zero fun j hj ↦ ?_
          have hj : j < m := Finset.mem_range.1 hj
          simp only [f, show j < P.n by lia, ↓reduceDIte]
          have : Subsingleton (S ⟶ (P.factor ⟨j, by lia⟩)⟦q' + 1⟧) :=
            ⟨fun a b ↦ by
              rw [hD _ _ (hsep i ⟨j, by lia⟩ (Fin.mk_lt_mk.2 hj) q' hq) a,
                hD _ _ (hsep i ⟨j, by lia⟩ (Fin.mk_lt_mk.2 hj) q' hq) b]⟩
          exact Module.finrank_zero_of_subsingleton
        · exact Or.inl (hD i q' hq)
      rw [← finrank_shift_congr S e₂, Triangle.finrank_hom_obj₂_eq_add k hT S hδ q,
        finrank_shift_congr S e₁, ih (by lia), Finset.sum_range_succ]
      simp only [f, show m < P.n by lia, ↓reduceDIte]
      rfl
  obtain ⟨eE⟩ := P.top_iso
  rw [← finrank_shift_congr S eE, show P.chain.right = P.chain.obj' P.n le_rfl from rfl,
    key P.n le_rfl q, ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [f, j.isLt, ↓reduceDIte]

variable (k) in
/-- **Ext along a tower with separated degrees.** Let `E` have a Postnikov tower with factors
`X₁, …, X_n, Z` (the factors `0, …, n - 1`, then `n`), let `Hom(S, X_j⟦i⟧)` vanish for
`i ≠ p + j - 1` and `Hom(S, Z⟦i⟧)` vanish for `i ∉ {p + n - 1, p + n}`. Then
`dim Hom(S, E⟦i⟧) = ∑_j dim Hom(S, X_j⟦i⟧) + dim Hom(S, Z⟦i⟧)` for every `i`: no connecting map
can be nonzero, because each would raise the degree by one from a later factor to an earlier one,
whose degrees are lower. -/
theorem finrank_hom_eq_sum_of_degrees {E : C} (P : PostnikovTower C E) (S : C) {n : ℕ}
    (hn : P.n = n + 1) (p : ℤ)
    (hX : ∀ j : Fin P.n, (j : ℕ) < n → ∀ i : ℤ, i ≠ p + j → ∀ g : S ⟶ (P.factor j)⟦i⟧, g = 0)
    (hZ : ∀ j : Fin P.n, (j : ℕ) = n → ∀ i : ℤ, i ≠ p + n - 1 → i ≠ p + n →
      ∀ g : S ⟶ (P.factor j)⟦i⟧, g = 0) (i : ℤ) :
    finrank k (S ⟶ E⟦i⟧) = ∑ j, finrank k (S ⟶ (P.factor j)⟦i⟧) := by
  classical
  refine finrank_hom_eq_sum k P S
    (fun j ↦ if (j : ℕ) < n then {p + j} else {p + n - 1, p + n}) (fun j q hq ↦ ?_)
    (fun j j' hjj' q hq ↦ ?_) i
  · by_cases hj : (j : ℕ) < n
    · simp only [hj, ↓reduceIte, Set.mem_singleton_iff] at hq
      exact hX j hj q hq
    · simp only [hj, ↓reduceIte, Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hq
      exact hZ j (by lia) q hq.1 hq.2
  · have hj' : (j' : ℕ) < n := by
      have := Fin.lt_def.1 hjj'
      lia
    simp only [hj', ↓reduceIte, Set.mem_singleton_iff]
    have hlt : (j' : ℤ) < j := by exact_mod_cast Fin.lt_def.1 hjj'
    by_cases hj : (j : ℕ) < n
    · simp only [hj, ↓reduceIte, Set.mem_singleton_iff] at hq
      lia
    · simp only [hj, ↓reduceIte, Set.mem_insert_iff, Set.mem_singleton_iff] at hq
      have : (j' : ℤ) < n := by exact_mod_cast hj'
      lia

end Triangulated.PostnikovTower

end CategoryTheory

/-- **One bend costs a degree.** Let the tower of `S₂` be one string of copies of `C` followed by
`Z`, so that `Ext*(S₁, S₂)` has dimension `G + x` in degree `p` and `y` in degree `p + 1`, where
`G = g₁g₂ > 0` comes from the string and `x`, `y` are the dimensions of `Ext*(S₁, Z)` in these two
degrees, with `|χ(S₁, Z)| = |x - y| > 0`. If the half-turn identity of the Mukai lattice gives
`|χ(S₁, S₂)| = G - |χ(S₁, Z)|`, then both degrees are nonzero. -/
theorem Int.not_concentrated_of_halfTurn {G x y : ℤ} (hG : 0 < G) (hx : 0 ≤ x)
    (hxy : 0 < |x - y|) (hL : |G + x - y| = G - |x - y|) : 0 < G + x ∧ y ≠ 0 := by
  refine ⟨by lia, fun hy ↦ ?_⟩
  subst hy
  simp only [sub_zero, abs_of_nonneg hx] at hL hxy
  rw [abs_of_nonneg (by lia)] at hL
  lia
