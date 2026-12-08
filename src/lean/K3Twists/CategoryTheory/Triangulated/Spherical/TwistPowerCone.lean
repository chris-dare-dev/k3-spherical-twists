/-
Copyright (c) 2026 Chris Dare. All rights reserved.
Released under the MIT license.
-/
import K3Twists.CategoryTheory.Triangulated.Spherical.ThickDevissage
import K3Twists.CategoryTheory.Triangulated.SphericalTwist.Realizes
import K3Twists.CategoryTheory.Triangulated.StabilityCondition.Weak.Foundation.Slicing.DivisibilityObstruction

/-!
# The module of a summand-free object and the cone of a twist power

Let `S` be a spherical object of a `k`-linear triangulated category `C`, and let `F : C ⥤ D`
stand for `Ψ = RHom(S, -)`, with values in the derived category of dg modules over
`R = k[ε]/(ε²)`, `|ε| = 2`. Write `𝐤 = R/(ε)` for the residue module and `L_n` for the fibre of
`tⁿ : 𝐤 → 𝐤⟦-n⟧`. This file proves, for any `k`-linear triangulated functor `F` bijective against
the shifts of `S` (`Functor.IsHomBijectiveAt`), the counting and cone statements that follow from
the classification of the dg modules over `R`:

* `Functor.finrank_hom_shift_eq_card`: if `F E ≅ ⨁ᵢ 𝐤⟦-dᵢ⟧`, `F S ≅ R` and `Hom(R, 𝐤⟦n⟧)` is
  `k` in degree `0` and zero otherwise, then `dim Hom(S, E⟦n⟧) = #{i | dᵢ = n}`: the `dᵢ` are the
  degrees of a homogeneous basis of `Hom^•(S, E)`.
* `Functor.exists_iso_biproduct_residue`: if moreover `E` has no nonzero direct summand in
  `thick(S)` and `F E` is a finite sum of shifts of `𝐤` and of the `L_n` (the classification),
  then `F E ≅ ⨁ᵢ 𝐤⟦-dᵢ⟧` with the `dᵢ` the degrees of a homogeneous basis of `Hom^•(S, E)`.
* `Functor.finrank_hom_cell`, `Functor.finsum_finrank_hom_cell`: for `Λ` in `thick(S)` with
  `F Λ ≅ L`, `dim Hom(E, Λ⟦j⟧) = Σᵢ dim Hom(𝐤, L⟦j + dᵢ⟧)`, so
  `h(E, Λ) = h(𝐤, L) · h(S, E)`; with `L = L_n⟦1⟧` and `h(𝐤, L_n) = n` this is
  `h(E, Λ_n) = n h(S, E)`, and `h(S, E) = h(E, S)` by the pairing of a `2`-spherical object
  (`Functor.finsum_finrank_hom_cell_of_duality`).
* `TwistFunctor.exists_distTriang_powUnitApp_iso_biproduct`: **the cone of `E → T_S^m E`.** Let
  `Θ` be an additive endofunctor of `D` commuting with shifts, with a unit `θ : 𝟭 ⟶ Θ`
  commuting with shifts, and let `F ∘ T_S ≅ Θ ∘ F` with `F(η_E) = θ_{F E}`. If the copower
  `Hom^•(S, E) ⊗ S` lies in `thick(S)`, the cone of `θ^m` at `𝐤` is `L`, `Λ ∈ thick(S)` has
  `F Λ ≅ L` and `F E ≅ ⨁ᵢ 𝐤⟦-dᵢ⟧`, then the cone of `η^m_E : E → T_S^m E` is `⨁ᵢ Λ⟦-dᵢ⟧`.

## Implementation notes

Neither Mathlib nor this library has the derived category of dg modules, so `F`, `Θ`, `θ`, the
residue module `𝐤`, the modules `L` and the comparison `F ∘ T_S ≅ Θ ∘ F` are hypotheses. On `D(R)`,
`Θ N` is the cone of the action map `N ⊗ R → N` and `θ` the inclusion of `N`; that `RHom(S, -)`
carries `T_S` to `Θ` and the unit of `T_S` to `θ` is the step of the argument that has no proof in
this library. The cone of `θ^m` at `𝐤` is `L_m⟦1⟧` because `Θ 𝐤 ≅ 𝐤⟦-1⟧`, `Hom(𝐤, 𝐤⟦-m⟧)` is
spanned by `t^m` and `θ^m_𝐤 ≠ 0`; these are statements about `D(R)`, and enter as the hypothesis
on `θ` at `𝐤`.

## Tags

spherical object, twist functor, cone, dg module, residue module, dévissage
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated Module

universe v₁ v₂ u₁ u₂

namespace CategoryTheory

namespace Limits

variable {D : Type u₂} [Category.{v₂} D] [Preadditive D] [HasFiniteBiproducts D]
  [HasBinaryBiproducts D]

/-- **A biproduct over `Option ι`** is the summand at `none` plus the biproduct over `ι`. -/
def biproductOptionIso {ι : Type} [Fintype ι] (f : Option ι → D) :
    ⨁ f ≅ f none ⊞ ⨁ fun i ↦ f (some i) where
  hom := biprod.lift (biproduct.π f none) (biproduct.lift fun i ↦ biproduct.π f (some i))
  inv := biprod.desc (biproduct.ι f none) (biproduct.desc fun i ↦ biproduct.ι f (some i))
  hom_inv_id := by
    ext j j'
    simp only [biprod.lift_desc_assoc, Preadditive.add_comp, Preadditive.comp_add,
      Category.assoc, biproduct.lift_desc_assoc, Preadditive.sum_comp, Preadditive.comp_sum]
    rcases j with _ | j <;> rcases j' with _ | j'
    · simp
    · simp
    · simp
    · rw [Finset.sum_eq_single j' (fun b _ hb ↦ by
        rw [biproduct.ι_π_ne_assoc _ (show some j' ≠ some b by simpa using hb.symm),
          zero_comp]) (by simp)]
      simp
  inv_hom_id := by
    apply biprod.hom_ext' <;> apply biprod.hom_ext
    · simp
    · ext; simp
    · ext; simp
    · ext a b
      rcases eq_or_ne a b with rfl | h
      · simp
      · simp only [Category.assoc, biprod.inr_desc_assoc, biprod.lift_snd, biproduct.ι_desc_assoc,
          biproduct.lift_π, Category.id_comp, biprod.inr_snd_assoc]
        rw [biproduct.ι_π_ne _ (show some b ≠ some a by simpa using h.symm),
          biproduct.ι_π_ne _ h.symm]

omit [HasBinaryBiproducts D] in
/-- A biproduct over an empty type is zero. -/
theorem biproduct.isZero_of_isEmpty {ι : Type} [Fintype ι] [IsEmpty ι] (f : ι → D) :
    IsZero (⨁ f) := by
  rw [IsZero.iff_id_eq_zero]
  ext i
  exact isEmptyElim i

end Limits

namespace ObjectProperty

variable {D : Type u₂} [Category.{v₂} D] [Preadditive D] [HasFiniteBiproducts D]
  [HasBinaryBiproducts D]

/-- **A finite direct sum of shifts of one object is an indexed biproduct of its shifts.** -/
theorem exists_iso_biproduct_of_sumClosure [HasShift D ℤ] {k₀ X : D}
    (hX : ObjectProperty.sumClosure (fun Y ↦ ∃ d : ℤ, Nonempty (Y ≅ k₀⟦d⟧)) X) :
    ∃ (ι : Type) (_ : Fintype ι) (d : ι → ℤ), Nonempty (X ≅ ⨁ fun i ↦ k₀⟦-d i⟧) := by
  induction hX with
  | of_isZero hX =>
    exact ⟨PEmpty, inferInstance, PEmpty.elim,
      ⟨hX.iso (biproduct.isZero_of_isEmpty _)⟩⟩
  | @biprod A X Y hA _ e ih =>
    obtain ⟨a, ⟨eA⟩⟩ := hA
    obtain ⟨ι, _, d, ⟨eY⟩⟩ := ih
    refine ⟨Option ι, inferInstance, fun i ↦ i.elim (-a) d, ⟨?_⟩⟩
    refine e ≪≫ biprod.mapIso (eA ≪≫ eqToIso (by simp)) eY ≪≫
      (biproductOptionIso (fun i : Option ι ↦ k₀⟦-(i.elim (-a) d)⟧)).symm

end ObjectProperty

namespace Functor

variable {C : Type u₁} [Category.{v₁} C] [Preadditive C] [HasZeroObject C] [HasShift C ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]
  {D : Type u₂} [Category.{v₂} D] [Preadditive D] [HasZeroObject D] [HasShift D ℤ]
  [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D]
  {F : C ⥤ D} [F.CommShift ℤ]

omit [Preadditive C] [Preadditive D] [HasZeroObject C] [∀ n : ℤ, (shiftFunctor C n).Additive]
  [Pretriangulated C]
  [HasZeroObject D] [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D] in
/-- Bijectivity against the shifts of `S` is bijectivity against the shifts of every object of
`{S}`. -/
theorem forall_singleton_of_isHomBijectiveAt {S : C} (hS : ∀ a : ℤ, F.IsHomBijectiveAt (S⟦a⟧)) :
    ∀ ⦃S' : C⦄, ObjectProperty.singleton S S' → ∀ a : ℤ, F.IsHomBijectiveAt (S'⟦a⟧) := by
  rintro S' hS'
  obtain rfl := (ObjectProperty.singleton_iff S S').1 hS'
  exact hS

omit [F.CommShift ℤ] in
theorem thickClosure_singleton_self (S : C) : (ObjectProperty.singleton S).thickClosure S :=
  .of_prop ((ObjectProperty.singleton_iff S S).2 rfl)

variable {k : Type*} [Field k] [CategoryTheory.Linear k C] [CategoryTheory.Linear k D]
  [∀ X Y : D, Module.Finite k (X ⟶ Y)]
  [F.IsTriangulated] [F.Additive] [F.Linear k]

omit [∀ X Y : D, Module.Finite k (X ⟶ Y)] in
/-- `F` is a `k`-linear isomorphism on `Hom(K, E)` for `K` in `thick(S)`. -/
theorem finrank_hom_eq_of_thickClosure_left {S : C} (hS : ∀ a : ℤ, F.IsHomBijectiveAt (S⟦a⟧))
    {K : C} (hK : (ObjectProperty.singleton S).thickClosure K) (E : C) :
    finrank k (K ⟶ E) = finrank k (F.obj K ⟶ F.obj E) :=
  (LinearEquiv.ofBijective (F.mapLinearMap k)
    (map_bijective_of_thickClosure_left (forall_singleton_of_isHomBijectiveAt hS) hK E)).finrank_eq

omit [∀ X Y : D, Module.Finite k (X ⟶ Y)] in
/-- `F` is a `k`-linear isomorphism on `Hom(E, K)` for `K` in `thick(S)`. -/
theorem finrank_hom_eq_of_thickClosure_right {S : C} (hS : ∀ a : ℤ, F.IsHomBijectiveAt (S⟦a⟧))
    {K : C} (hK : (ObjectProperty.singleton S).thickClosure K) (E : C) :
    finrank k (E ⟶ K) = finrank k (F.obj E ⟶ F.obj K) :=
  (LinearEquiv.ofBijective (F.mapLinearMap k)
    (map_bijective_of_thickClosure_right (forall_singleton_of_isHomBijectiveAt hS) hK E)).finrank_eq

/-- **The degrees of the residue summands are the degrees of `Hom^•(S, E)`.** Let `F` be
bijective against the shifts of `S`, with `F S ≅ R`, and let `Hom(R, 𝐤⟦n⟧)` be one-dimensional
for `n = 0` and zero otherwise. If `F E ≅ ⨁ᵢ 𝐤⟦-dᵢ⟧`, then `dim Hom(S, E⟦n⟧)` is the number of
indices `i` with `dᵢ = n`.

For `F = RHom(S, -)` this is the last step of the proof that the module of a summand-free object is
`⨁ᵢ 𝐤⟦-dᵢ⟧` with the `dᵢ` the degrees of a homogeneous basis of `Hom^•(S, E)`: `Hom(R, M⟦n⟧)` is
the cohomology of `M` in degree `n`, and `𝐤` is one-dimensional in degree `0`. -/
theorem finrank_hom_shift_eq_card {S : C} (hS : ∀ a : ℤ, F.IsHomBijectiveAt (S⟦a⟧)) {R k₀ : D}
    (eS : F.obj S ≅ R) (hR : ∀ n : ℤ, finrank k (R ⟶ k₀⟦n⟧) = if n = 0 then 1 else 0)
    {E : C} {ι : Type} [Fintype ι] (d : ι → ℤ) (eE : F.obj E ≅ ⨁ fun i ↦ k₀⟦-d i⟧) (n : ℤ) :
    finrank k (S ⟶ E⟦n⟧) = Fintype.card {i // d i = n} := by
  have e₁ : F.obj (E⟦n⟧) ≅ ⨁ fun i ↦ k₀⟦-d i + n⟧ :=
    (F.commShiftIso n).app E ≪≫ (shiftFunctor D n).mapIso eE ≪≫
      (shiftFunctor D n).mapBiproduct _ ≪≫
      biproduct.mapIso fun i ↦ ((shiftFunctorAdd D (-d i) n).app k₀).symm
  rw [finrank_hom_eq_of_thickClosure_left hS (thickClosure_singleton_self S),
    (Linear.homCongr k eS e₁).finrank_eq,
    (Linear.biproductHomLinearEquiv k _ R).finrank_eq, Module.finrank_pi_fintype]
  simp only [hR, neg_add_eq_zero]
  rw [Finset.sum_boole, Fintype.card_subtype]
  simp [eq_comm]

/-- **The module of a summand-free object, with its degrees.** Let `F` be bijective against the
shifts of `S`, with `F S ≅ R` and `Hom(R, 𝐤⟦n⟧)` one-dimensional for `n = 0` and zero otherwise,
and let `L n` be nonzero iterated extensions of shifts of `F S`. If `E` has no nonzero direct
summand in `thick(S)` and `F E` is a finite direct sum of shifts of `𝐤` and of the `L n`, then
`F E ≅ ⨁ᵢ 𝐤⟦-dᵢ⟧`, where `#{i | dᵢ = n} = dim Hom(S, E⟦n⟧)` for every `n`: the `dᵢ` are the
degrees of a homogeneous basis of `Hom^•(S, E)`.

For `F = RHom(S, -)`, `R = k[ε]/(ε²)` with `|ε| = 2`, `𝐤` its residue module and `L n` the fibre
of `tⁿ : 𝐤 → 𝐤⟦-n⟧`, the hypothesis `hc` is the classification of the dg modules over `R` with
finite-dimensional cohomology (Barbacovi–Kikuta, *Spherical twists, relations and the center of
autoequivalence groups of K3 surfaces*, Proposition 6.7). -/
theorem exists_iso_biproduct_residue {S : C} (hS : ∀ a : ℤ, F.IsHomBijectiveAt (S⟦a⟧))
    {R k₀ : D} (eS : F.obj S ≅ R)
    (hR : ∀ n : ℤ, finrank k (R ⟶ k₀⟦n⟧) = if n = 0 then 1 else 0)
    {ι : Type*} {L : ι → D}
    (hL : ∀ n, ObjectProperty.extensionClosure
      (fun Y ↦ ∃ a : ℤ, Nonempty (Y ≅ (F.obj S)⟦a⟧)) (L n))
    (hL0 : ∀ n, ¬ IsZero (L n))
    {E : C} (hE : ∀ K E' : C, (ObjectProperty.singleton S).thickClosure K →
      Nonempty (E ≅ K ⊞ E') → IsZero K)
    (hc : ObjectProperty.sumClosure ((fun Y ↦ ∃ d : ℤ, Nonempty (Y ≅ k₀⟦d⟧)) ⊔
      fun Y ↦ ∃ (n : ι) (d : ℤ), Nonempty (Y ≅ (L n)⟦d⟧)) (F.obj E)) :
    ∃ (κ : Type) (_ : Fintype κ) (d : κ → ℤ), Nonempty (F.obj E ≅ ⨁ fun i ↦ k₀⟦-d i⟧) ∧
      ∀ n : ℤ, finrank k (S ⟶ E⟦n⟧) = Fintype.card {i // d i = n} := by
  obtain ⟨κ, _, d, ⟨e⟩⟩ := ObjectProperty.exists_iso_biproduct_of_sumClosure
    (sumClosure_residue_of_forall_isZero hS hL hL0 hE hc)
  exact ⟨κ, inferInstance, d, ⟨e⟩, finrank_hom_shift_eq_card hS eS hR d e⟩

/-- **Morphisms into an object of `thick(S)`, degree by degree.** Let `F` be bijective against
the shifts of `S`, `Λ` in `thick(S)` with `F Λ ≅ L`, and `F E ≅ ⨁ᵢ 𝐤⟦-dᵢ⟧`. Then
`dim Hom(E, Λ⟦j⟧) = Σᵢ dim Hom(𝐤, L⟦j + dᵢ⟧)`. -/
theorem finrank_hom_cell [∀ n : ℤ, (shiftFunctor D n).Linear k] {S : C}
    (hS : ∀ a : ℤ, F.IsHomBijectiveAt (S⟦a⟧)) {k₀ L : D} {Λ : C}
    (hΛ : (ObjectProperty.singleton S).thickClosure Λ) (eΛ : F.obj Λ ≅ L)
    {E : C} {ι : Type} [Fintype ι] (d : ι → ℤ) (eE : F.obj E ≅ ⨁ fun i ↦ k₀⟦-d i⟧) (j : ℤ) :
    finrank k (E ⟶ Λ⟦j⟧) = ∑ i, finrank k (k₀ ⟶ L⟦j + d i⟧) := by
  have e₁ : F.obj (Λ⟦j⟧) ≅ L⟦j⟧ := (F.commShiftIso j).app Λ ≪≫ (shiftFunctor D j).mapIso eΛ
  rw [finrank_hom_eq_of_thickClosure_right hS (hΛ.shift j),
    (Linear.homCongr k eE e₁).finrank_eq,
    (Linear.homBiproductLinearEquiv k _ _).finrank_eq, Module.finrank_pi_fintype]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hbij : Function.Bijective
      ((shiftFunctor D (d i)).mapLinearMap k : (k₀⟦-d i⟧ ⟶ L⟦j⟧) →ₗ[k] _) :=
    ⟨(shiftFunctor D (d i)).map_injective, (shiftFunctor D (d i)).map_surjective⟩
  rw [(LinearEquiv.ofBijective _ hbij).finrank_eq]
  exact (Linear.homCongr k ((shiftFunctorCompIsoId D (-d i) (d i) (neg_add_cancel _)).app k₀)
      ((shiftFunctorAdd D j (d i)).app L).symm).finrank_eq

/-- `Σ_n #{i | dᵢ = n} = #ι`, as a finite sum over `ℤ`. -/
theorem finsum_card_fiber {ι : Type} [Fintype ι] (d : ι → ℤ) :
    ∑ᶠ n : ℤ, Fintype.card {i // d i = n} = Fintype.card ι := by
  classical
  rw [finsum_eq_sum_of_support_subset (s := Finset.univ.image d)]
  · simp_rw [Fintype.card_subtype]
    rw [← Finset.card_eq_sum_card_image d Finset.univ, Finset.card_univ]
  · intro n hn
    rw [Function.mem_support] at hn
    obtain ⟨⟨i, hi⟩⟩ := Fintype.card_pos_iff.1 (Nat.pos_of_ne_zero hn)
    simpa using ⟨i, hi⟩

/-- **The total dimension of `Hom^•(E, Λ)`.** In the setting of `Functor.finrank_hom_cell`, with
`h(𝐤, L) = Σ_j dim Hom(𝐤, L⟦j⟧) = N` positive and `#{i | dᵢ = n} = dim Hom(S, E⟦n⟧)`,
`h(E, Λ) = N · h(S, E)`.

For `L = L_n⟦1⟧` with `L_n` the fibre of `tⁿ : 𝐤 → 𝐤⟦-n⟧`, `h(𝐤, L_n) = n`, and `Λ = Λ_n`, this is
`h(E, Λ_n) = n h(S, E)` for `E` with no nonzero direct summand in `thick(S)`. -/
theorem finsum_finrank_hom_cell [∀ n : ℤ, (shiftFunctor D n).Linear k] {S : C}
    (hS : ∀ a : ℤ, F.IsHomBijectiveAt (S⟦a⟧)) {k₀ L : D}
    {Λ : C} (hΛ : (ObjectProperty.singleton S).thickClosure Λ) (eΛ : F.obj Λ ≅ L)
    {E : C} {ι : Type} [Fintype ι] (d : ι → ℤ) (eE : F.obj E ≅ ⨁ fun i ↦ k₀⟦-d i⟧)
    (hd : ∀ n : ℤ, finrank k (S ⟶ E⟦n⟧) = Fintype.card {i // d i = n})
    {N : ℕ} (hN : ∑ᶠ j : ℤ, finrank k (k₀ ⟶ L⟦j⟧) = N) (hN0 : 0 < N) :
    ∑ᶠ j : ℤ, finrank k (E ⟶ Λ⟦j⟧) = N * ∑ᶠ n : ℤ, finrank k (S ⟶ E⟦n⟧) := by
  have hfin : (Function.support fun j : ℤ ↦ finrank k (k₀ ⟶ L⟦j⟧)).Finite := by
    by_contra h
    rw [finsum_of_infinite_support h] at hN
    omega
  simp_rw [hd, finsum_card_fiber, finrank_hom_cell hS hΛ eΛ d eE]
  rw [finsum_sum_comm]
  · have hshift : ∀ c : ℤ, ∑ᶠ j : ℤ, finrank k (k₀ ⟶ L⟦j + c⟧) = N := fun c ↦ by
      rw [← hN]
      exact finsum_comp_equiv (Equiv.addRight c) (f := fun j ↦ finrank k (k₀ ⟶ L⟦j⟧))
    simp_rw [hshift, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_comm]
  · intro i _
    exact hfin.preimage (Equiv.addRight (d i)).injective.injOn

/-- **`h(E, Λ) = N · h(E, S)` under the pairing of a spherical object.** If
`dim Hom(S, E⟦n⟧) = dim Hom(E, S⟦2 - n⟧)` for every `n`, as for a `2`-spherical object in a
`2`-Calabi–Yau category, the count of `Functor.finsum_finrank_hom_cell` is `N · h(E, S)`. -/
theorem finsum_finrank_hom_cell_of_duality [∀ n : ℤ, (shiftFunctor D n).Linear k] {S : C}
    (hS : ∀ a : ℤ, F.IsHomBijectiveAt (S⟦a⟧))
    {k₀ L : D} {Λ : C} (hΛ : (ObjectProperty.singleton S).thickClosure Λ) (eΛ : F.obj Λ ≅ L)
    {E : C} {ι : Type} [Fintype ι] (d : ι → ℤ) (eE : F.obj E ≅ ⨁ fun i ↦ k₀⟦-d i⟧)
    (hd : ∀ n : ℤ, finrank k (S ⟶ E⟦n⟧) = Fintype.card {i // d i = n})
    {N : ℕ} (hN : ∑ᶠ j : ℤ, finrank k (k₀ ⟶ L⟦j⟧) = N) (hN0 : 0 < N)
    (hdual : ∀ n : ℤ, finrank k (S ⟶ E⟦n⟧) = finrank k (E ⟶ S⟦2 - n⟧)) :
    ∑ᶠ j : ℤ, finrank k (E ⟶ Λ⟦j⟧) = N * ∑ᶠ n : ℤ, finrank k (E ⟶ S⟦n⟧) := by
  rw [finsum_finrank_hom_cell hS hΛ eΛ d eE hd hN hN0]
  congr 1
  simp_rw [hdual]
  exact finsum_comp_equiv (Equiv.subLeft (2 : ℤ)) (f := fun n ↦ finrank k (E ⟶ S⟦n⟧))

end Functor

namespace ObjectProperty

variable {C : Type u₁} [Category.{v₁} C] [Preadditive C] [HasZeroObject C] [HasShift C ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]

instance (P : ObjectProperty C) : P.thickClosure.IsTriangulated where

end ObjectProperty

namespace Pretriangulated

variable {D : Type u₂} [Category.{v₂} D] [Preadditive D] [HasZeroObject D] [HasShift D ℤ]
  [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D]

/-- `Z` is **a cone of** `f`: there is a distinguished triangle `X → Y → Z → X⟦1⟧` with first map
`f`. -/
def IsConeObject {X Y : D} (f : X ⟶ Y) (Z : D) : Prop :=
  ∃ (g : Y ⟶ Z) (h : Z ⟶ X⟦(1 : ℤ)⟧), Triangle.mk f g h ∈ distTriang D

namespace IsConeObject

theorem of_distTriang (T : Triangle D) (hT : T ∈ distTriang D) : IsConeObject T.mor₁ T.obj₃ :=
  ⟨T.mor₂, T.mor₃, hT⟩

/-- Cones of isomorphic arrows are isomorphic. -/
theorem nonempty_iso {X Y X' Y' Z Z' : D} {f : X ⟶ Y} {f' : X' ⟶ Y'} (h : IsConeObject f Z)
    (h' : IsConeObject f' Z') (e : Arrow.mk f ≅ Arrow.mk f') : Nonempty (Z ≅ Z') := by
  obtain ⟨g, k, hT⟩ := h
  obtain ⟨g', k', hT'⟩ := h'
  obtain ⟨e', -⟩ := exists_iso_of_arrow_iso _ _ hT hT' e
  exact ⟨Triangle.π₃.mapIso e'⟩

theorem of_iso {X Y Z Z' : D} {f : X ⟶ Y} (h : IsConeObject f Z) (i : Z ≅ Z') :
    IsConeObject f Z' := by
  obtain ⟨g, k, hT⟩ := h
  refine ⟨g ≫ i.hom, i.inv ≫ k, isomorphic_distinguished _ hT _ ?_⟩
  exact Triangle.isoMk _ _ (Iso.refl _) (Iso.refl _) i.symm (by simp) (by simp) (by simp)

theorem of_arrowIso {X Y X' Y' Z : D} {f : X ⟶ Y} {f' : X' ⟶ Y'} (h : IsConeObject f Z)
    (e : Arrow.mk f ≅ Arrow.mk f') : IsConeObject f' Z := by
  obtain ⟨Z', g', k', hT'⟩ := distinguished_cocone_triangle f'
  obtain ⟨i⟩ := h.nonempty_iso ⟨g', k', hT'⟩ e
  exact IsConeObject.of_iso ⟨g', k', hT'⟩ i.symm

/-- The cone of `f⟦a⟧'` is the shift of the cone of `f`. -/
theorem shift {X Y Z : D} {f : X ⟶ Y} (h : IsConeObject f Z) (a : ℤ) :
    IsConeObject (f⟦a⟧') (Z⟦a⟧) := by
  obtain ⟨g, k, hT⟩ := h
  have h₁ : IsConeObject ((a.negOnePow : ℤ) • f⟦a⟧') (Z⟦a⟧) :=
    of_distTriang _ (Triangle.shift_distinguished _ hT a)
  refine h₁.of_arrowIso (Arrow.isoMk (Iso.refl _)
    { hom := (a.negOnePow : ℤ) • 𝟙 _
      inv := (a.negOnePow : ℤ) • 𝟙 _
      hom_inv_id := by simp [smul_smul, ← Units.val_mul]
      inv_hom_id := by simp [smul_smul, ← Units.val_mul] } ?_)
  simp [smul_smul, ← Units.val_mul]

/-- **The cone of a natural map at a finite biproduct** is the biproduct of the cones. -/
theorem biproduct {G : D ⥤ D} [G.Additive] (θ : 𝟭 D ⟶ G) {ι : Type} [Fintype ι] (N Z : ι → D)
    (h : ∀ i, IsConeObject (θ.app (N i)) (Z i)) : IsConeObject (θ.app (⨁ N)) (⨁ Z) := by
  choose g k hT using h
  have h₁ : IsConeObject (Limits.Pi.map fun i ↦ θ.app (N i)) (∏ᶜ Z) :=
    of_distTriang _ (productTriangle_distinguished (fun i ↦ Triangle.mk _ (g i) (k i)) hT)
  refine (h₁.of_iso (biproduct.isoProduct Z).symm).of_arrowIso (Iso.symm (Arrow.isoMk
    (biproduct.isoProduct N) (G.mapBiproduct N ≪≫ biproduct.isoProduct _) ?_))
  dsimp
  refine Limits.Pi.hom_ext _ _ fun j ↦ ?_
  simp only [biproduct.isoProduct_hom, Category.assoc, Limits.Pi.map_π, Pi.lift_comp_π_assoc,
    Functor.mapBiproduct_hom]
  erw [Pi.lift_comp_π, biproduct.lift_π]
  exact θ.naturality (biproduct.π N j)

end IsConeObject

end Pretriangulated

/-! ### Powers of a pointed endofunctor -/

namespace Functor

variable {D : Type u₂} [Category.{v₂} D]

/-- The power `G^m` of an endofunctor. -/
def pointedPow (G : D ⥤ D) : ℕ → D ⥤ D
  | 0 => 𝟭 D
  | m + 1 => pointedPow G m ⋙ G

/-- The composite `N → G^m N` of `m` copies of a unit `θ : 𝟭 ⟶ G`. -/
def pointedPowUnitApp {G : D ⥤ D} (θ : 𝟭 D ⟶ G) : (m : ℕ) → (N : D) → (N ⟶ (G.pointedPow m).obj N)
  | 0, N => 𝟙 N
  | m + 1, N => pointedPowUnitApp θ m N ≫ θ.app ((G.pointedPow m).obj N)

theorem pointedPowUnitApp_naturality {G : D ⥤ D} (θ : 𝟭 D ⟶ G) (m : ℕ) {N N' : D} (f : N ⟶ N') :
    f ≫ pointedPowUnitApp θ m N' = pointedPowUnitApp θ m N ≫ (G.pointedPow m).map f := by
  induction m with
  | zero => simp [pointedPowUnitApp, pointedPow]
  | succ m ih =>
    simp only [pointedPowUnitApp, pointedPow, Functor.comp_map]
    rw [reassoc_of% ih, Category.assoc]
    congr 1
    exact θ.naturality _

/-- The composite of `m` copies of `θ`, as a natural transformation `𝟭 ⟶ G^m`. -/
@[simps]
def pointedPowUnit {G : D ⥤ D} (θ : 𝟭 D ⟶ G) (m : ℕ) : 𝟭 D ⟶ G.pointedPow m where
  app := pointedPowUnitApp θ m
  naturality _ _ f := pointedPowUnitApp_naturality θ m f

instance pointedPow_additive [Preadditive D] (G : D ⥤ D) [G.Additive] :
    ∀ m, (G.pointedPow m).Additive
  | 0 => inferInstanceAs (𝟭 D).Additive
  | m + 1 => by
    haveI := pointedPow_additive G m
    exact inferInstanceAs (G.pointedPow m ⋙ G).Additive

/-- **`θ^m` commutes with shifts**, for a unit `θ` commuting with shifts. -/
theorem exists_pointedPowUnitApp_shift [HasShift D ℤ] {G : D ⥤ D} [G.CommShift ℤ]
    (θ : 𝟭 D ⟶ G) [NatTrans.CommShift θ ℤ] (m : ℕ) (N : D) (a : ℤ) :
    ∃ e : (G.pointedPow m).obj (N⟦a⟧) ≅ ((G.pointedPow m).obj N)⟦a⟧,
      pointedPowUnitApp θ m (N⟦a⟧) ≫ e.hom = (pointedPowUnitApp θ m N)⟦a⟧' := by
  induction m with
  | zero => exact ⟨Iso.refl _, by simp [pointedPowUnitApp, pointedPow]⟩
  | succ m ih =>
    obtain ⟨e, he⟩ := ih
    refine ⟨G.mapIso e ≪≫ (G.commShiftIso a).app _, ?_⟩
    have hc := NatTrans.shift_app_comm θ a ((G.pointedPow m).obj N)
    simp only [Functor.commShiftIso_id_hom_app, Functor.id_obj] at hc
    simp only [pointedPowUnitApp, pointedPow, Iso.trans_hom, Functor.mapIso_hom, Iso.app_hom,
      Functor.map_comp, Category.assoc, Functor.comp_obj]
    rw [← θ.naturality_assoc, Functor.id_map, reassoc_of% he, ← hc]
    simp

end Functor

namespace Triangulated.SphericalTwist.TwistFunctor

variable {k : Type*} [Field k]
  {C : Type u₁} [Category.{v₁} C] [Preadditive C] [CategoryTheory.Linear k C] [HasZeroObject C]
  [HasShift C ℤ] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] [HomFiniteBounded k C]
  {D : Type u₂} [Category.{v₂} D] [Preadditive D] [HasZeroObject D] [HasShift D ℤ]
  [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D]
  {F : C ⥤ D} [F.CommShift ℤ] [F.IsTriangulated]
  {n : ℤ} {S : C} (X : TwistFunctor k C n S)

omit [F.CommShift ℤ] [F.IsTriangulated] [Preadditive D] [HasShift D ℤ] [HasZeroObject D]
  [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D] in
/-- **`F` carries the powers of the unit of `T_S` to those of `θ`**, if it does so for the unit:
from `F ∘ T_S ≅ Θ ∘ F` with `F(η_E) = θ_{F E}`, `F(η^m_E) = θ^m_{F E}` up to an isomorphism
`F(T_S^m E) ≅ Θ^m (F E)`. -/
theorem exists_map_powUnitApp_comp {Θ : D ⥤ D} {θ : 𝟭 D ⟶ Θ} (α : X.T ⋙ F ≅ F ⋙ Θ)
    (hα : ∀ E, F.map (X.π.app E) ≫ α.hom.app E = θ.app (F.obj E)) (m : ℕ) (E : C) :
    ∃ e : F.obj ((X.pow m).obj E) ≅ (Θ.pointedPow m).obj (F.obj E),
      F.map (X.powUnitApp m E) ≫ e.hom = Functor.pointedPowUnitApp θ m (F.obj E) := by
  induction m with
  | zero => exact ⟨Iso.refl _, by simp [Functor.pointedPowUnitApp, Functor.pointedPow]⟩
  | succ m ih =>
    obtain ⟨e, he⟩ := ih
    refine ⟨α.app _ ≪≫ Θ.mapIso e, ?_⟩
    show F.map (X.powUnitApp m E ≫ X.π.app _) ≫ α.hom.app _ ≫ Θ.map e.hom = _
    rw [F.map_comp, Category.assoc, reassoc_of% (hα _), ← θ.naturality, Functor.id_map,
      reassoc_of% he]
    rfl

omit [F.CommShift ℤ] [F.IsTriangulated] in
/-- **The cone of `E → T_S^m E` lies in `thick(S)`**, when the copower `Hom^•(S, E) ⊗ S` does for
every `E`. -/
theorem trW_powUnitApp [IsTriangulated C]
    (hcop : ∀ E, (ObjectProperty.singleton S).thickClosure (X.copower.obj E)) (m : ℕ) (E : C) :
    (ObjectProperty.singleton S).thickClosure.trW (X.powUnitApp m E) := by
  induction m with
  | zero => exact MorphismProperty.id_mem _ _
  | succ m ih =>
    rw [X.powUnitApp_succ]
    refine MorphismProperty.comp_mem _ _ _ ih ?_
    exact (ObjectProperty.trW_iff' _ _).2 ⟨_, _, _, X.distinguished _, hcop _⟩

/-- **The cone of a power of the twist** (for `F = RHom(S, -)`). Let `F` be bijective against the
shifts of `S`, let `Θ` be an additive endofunctor of `D` commuting with shifts with a unit
`θ : 𝟭 ⟶ Θ` commuting with shifts, and let `F ∘ T_S ≅ Θ ∘ F` with `F(η_E) = θ_{F E}`. Suppose
that the copower `Hom^•(S, E) ⊗ S` lies in `thick(S)` for every `E`, that `L` is a cone of
`θ^m : 𝐤 → Θ^m 𝐤`, and that `Λ` in `thick(S)` has `F Λ ≅ L`. If `F E ≅ ⨁ᵢ 𝐤⟦-dᵢ⟧`, then the cone of
`η^m_E : E → T_S^m E` is `⨁ᵢ Λ⟦-dᵢ⟧`.

For `F = RHom(S, -)` with values in dg modules over `R = k[ε]/(ε²)`, `|ε| = 2`, `Θ N` is the cone of
the action map `N ⊗ R → N`, `𝐤` is the residue module, `L = L_m⟦1⟧` with `L_m` the fibre of
`t^m : 𝐤 → 𝐤⟦-m⟧`, and `Λ = Λ_m`. When `E` has no nonzero direct summand in `thick(S)`, the
decomposition `F E ≅ ⨁ᵢ 𝐤⟦-dᵢ⟧` with the `dᵢ` the degrees of a homogeneous basis of `Hom^•(S, E)`
is `Functor.exists_iso_biproduct_residue`. -/
theorem exists_distTriang_powUnitApp_iso_biproduct [IsTriangulated C]
    (hcop : ∀ E, (ObjectProperty.singleton S).thickClosure (X.copower.obj E))
    (hS : ∀ a : ℤ, F.IsHomBijectiveAt (S⟦a⟧))
    {Θ : D ⥤ D} [Θ.Additive] [Θ.CommShift ℤ] {θ : 𝟭 D ⟶ Θ} [NatTrans.CommShift θ ℤ]
    (α : X.T ⋙ F ≅ F ⋙ Θ) (hα : ∀ E, F.map (X.π.app E) ≫ α.hom.app E = θ.app (F.obj E))
    {m : ℕ} {k₀ L : D} (hL : IsConeObject (Functor.pointedPowUnitApp θ m k₀) L)
    {Λ : C} (hΛ : (ObjectProperty.singleton S).thickClosure Λ) (eΛ : F.obj Λ ≅ L)
    {E : C} {ι : Type} [Fintype ι] (d : ι → ℤ) (eE : F.obj E ≅ ⨁ fun i ↦ k₀⟦-d i⟧) :
    ∃ (Q : C) (g : (X.pow m).obj E ⟶ Q) (h : Q ⟶ E⟦(1 : ℤ)⟧),
      Triangle.mk (X.powUnitApp m E) g h ∈ distTriang C ∧
        Nonempty (Q ≅ ⨁ fun i ↦ Λ⟦-d i⟧) := by
  obtain ⟨Q, g, h, hT, hQ⟩ :=
    (ObjectProperty.trW_iff _ _).1 (X.trW_powUnitApp hcop m E)
  refine ⟨Q, g, h, hT, ?_⟩
  have h₁ : IsConeObject (F.map (X.powUnitApp m E)) (F.obj Q) :=
    IsConeObject.of_distTriang _ (F.map_distinguished _ hT)
  obtain ⟨e₁, he₁⟩ := X.exists_map_powUnitApp_comp α hα m E
  have A₁ : Arrow.mk (F.map (X.powUnitApp m E)) ≅
      Arrow.mk (Functor.pointedPowUnitApp θ m (⨁ fun i ↦ k₀⟦-d i⟧)) :=
    Arrow.isoMk' _ (Functor.pointedPowUnitApp θ m (F.obj E)) (Iso.refl _) e₁ (by simp [he₁]) ≪≫
      Arrow.isoMk' _ _ eE ((Θ.pointedPow m).mapIso eE)
        (Functor.pointedPowUnitApp_naturality θ m eE.hom)
  have h₂ : IsConeObject (Functor.pointedPowUnitApp θ m (⨁ fun i ↦ k₀⟦-d i⟧))
      (⨁ fun i ↦ L⟦-d i⟧) := by
    refine IsConeObject.biproduct (Functor.pointedPowUnit θ m) _ _ fun i ↦ ?_
    obtain ⟨e, he⟩ := Functor.exists_pointedPowUnitApp_shift θ m k₀ (-d i)
    exact (hL.shift (-d i)).of_arrowIso
      (Arrow.isoMk' _ _ (Iso.refl _) e (by simpa using he.symm)).symm
  obtain ⟨e₂⟩ := h₁.nonempty_iso h₂ A₁
  have e₃ : (⨁ fun i ↦ L⟦-d i⟧) ≅ F.obj (⨁ fun i ↦ Λ⟦-d i⟧) :=
    biproduct.mapIso (fun i ↦ ((F.commShiftIso (-d i)).app Λ ≪≫
      (shiftFunctor D (-d i)).mapIso eΛ).symm) ≪≫ (F.mapBiproduct _).symm
  have hB : (ObjectProperty.singleton S).thickClosure (⨁ fun i ↦ Λ⟦-d i⟧) :=
    ObjectProperty.prop_of_isLimit_fan _ (biproduct.isLimit _) fun i ↦ hΛ.shift _
  exact Functor.nonempty_iso_of_thickClosure (Functor.forall_singleton_of_isHomBijectiveAt hS)
    hB hQ (e₂ ≪≫ e₃)

end Triangulated.SphericalTwist.TwistFunctor

end CategoryTheory
