/-
Copyright (c) 2026 Chris Dare. All rights reserved.
Released under the MIT license.
-/
import K3Twists.CategoryTheory.Triangulated.SerreFunctor.CompositionTrace
import K3Twists.CategoryTheory.Triangulated.StabilityCondition.Mass.CutLoss
import K3Twists.CategoryTheory.Triangulated.StabilityCondition.Mass.Rank

/-!
# Morphisms of rank zero

Let `σ` be a prestability condition with a class map on a triangulated category and
`r(f) = (m(U) + m(V) - m(C_f)) / 2` the rank of a morphism `f : U ⟶ V`
(`PreStabilityCondition.WithClassMap.rank`). This file proves:

* `PreStabilityCondition.WithClassMap.rank_eq_zero_iff_forall_comp`: `r(f) = 0` exactly when
  `a ≫ f ≫ b = 0` for every `a : X ⟶ U` with `X` of phases at least `t` and every `b : V ⟶ Y`
  with `Y` of phases below `t + 1`, for every real `t`: the composites
  `U_{≥t} → U → V → V_{<t+1}` vanish;
* `PreStabilityCondition.WithClassMap.rankZero`: so the morphisms of rank zero form a submodule
  of `U ⟶ V` in an `R`-linear category, stable under composition on either side
  (`rank_comp_eq_zero_left`, `rank_comp_eq_zero_right`);
* `PreStabilityCondition.WithClassMap.rank_add_rank_le`: **Sylvester's inequality**
  `r(u) + r(v) ≤ m(Y) + r(u ≫ v)` for `u : X ⟶ Y` and `v : Y ⟶ Z`, from the octahedral axiom and
  Ikeda subadditivity;
* `PreStabilityCondition.WithClassMap.rank_le_mass_of_rank_inl_comp_eq_zero`,
  `PreStabilityCondition.WithClassMap.rank_le_mass_of_rank_comp_snd_eq_zero`: if the restriction
  of `f : U' ⊞ U'' ⟶ V` to `U'` has rank zero, then `r(f) ≤ m(U'')`; if the component of
  `f : U ⟶ V' ⊞ V''` in `V''` has rank zero, then `r(f) ≤ m(V')`;
* `PreStabilityCondition.WithClassMap.rank_biproduct_desc_le`,
  `PreStabilityCondition.WithClassMap.rank_biproduct_lift_le`: a map out of (into) a finite
  biproduct whose components on a set of summands have rank zero has rank at most the mass of
  the other summands;
* `PreStabilityCondition.WithClassMap.mem_rankZero_of_forall_pairing_eq_zero`,
  `PreStabilityCondition.WithClassMap.finrank_quotient_rankZero_add_le`: **opposite arrows**. For
  a Serre functor `S` which is full and raises phases by at least two (as the shift `⟦2⟧` does in
  a 2-Calabi–Yau category), the annihilator of the rank-zero maps `N ⊆ (U ⟶ V)` under the Serre
  pairing `(U ⟶ V) × (V ⟶ S U) → k` consists of maps of rank zero, so the codimensions of `N`
  and of the rank-zero maps `N' ⊆ (V ⟶ S U)` add up to at most `dim (U ⟶ V)`.

The name *rank* follows Chuang–Lazarev, *Rank functions on triangulated categories*
(arXiv:2111.12287); nothing is quoted from that paper.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated

universe w u v u'

namespace CategoryTheory.Triangulated

variable {C : Type u} [Category.{v} C] [HasZeroObject C] [HasShift C ℤ]
  [Preadditive C] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] [IsTriangulated C]

namespace PreStabilityCondition.WithClassMap

variable {Λ : Type u'} [AddCommGroup Λ] {v : K₀ C →+ Λ} (σ : WithClassMap C v)

/-! ### Rank zero as the vanishing of composites across a gap of one -/

/-- **Rank zero.** `r(f) = 0` exactly when, for every real `t`, every map `a : X ⟶ U` from an
object of phases at least `t` and every map `b : V ⟶ Y` to an object of phases below `t + 1`,
the composite `a ≫ f ≫ b` vanishes. -/
theorem rank_eq_zero_iff_forall_comp {U V : C} (f : U ⟶ V) :
    σ.rank f = 0 ↔ ∀ (t : ℝ) (X Y : C), σ.slicing.geProp C t X → σ.slicing.ltProp C (t + 1) Y →
      ∀ (a : X ⟶ U) (b : V ⟶ Y), a ≫ f ≫ b = 0 := by
  obtain ⟨g, h, hT⟩ := exists_coneObj_distTriang f
  rw [σ.rank_eq_zero_iff hT]
  constructor
  · intro hcut t X Y hX hY a b
    obtain ⟨V₁, V₂, ιV, πV, εV, Q₁, ιQ, hTV, hV₁, hV₂, hιQ, hzero⟩ := hcut (t + 1)
    -- `a⟦1⟧` factors through the coreflection of `U⟦1⟧`
    have hX1 : σ.slicing.geProp C (t + 1) (X⟦(1 : ℤ)⟧) := by
      simpa using σ.slicing.geProp_shift C t X 1 hX
    obtain ⟨c, hc⟩ : ∃ c, c ≫ ιQ = a⟦(1 : ℤ)⟧' := ⟨hιQ.lift hX1 _, hιQ.lift_comp hX1 _⟩
    -- `b` factors through the truncation `V → V₂`
    have hb : ιV ≫ b = 0 := σ.slicing.hom_eq_zero_of_geProp_ltProp hV₁ hY _
    obtain ⟨d, hd⟩ := Triangle.yoneda_exact₂ _ hTV b hb
    apply (shiftFunctor C (1 : ℤ)).map_injective
    simp only [Triangle.mk_obj₂, Triangle.mk_obj₃, Triangle.mk_mor₂] at hd
    have : (a ≫ f ≫ b)⟦(1 : ℤ)⟧' = -(c ≫ (ιQ ≫ (-f⟦(1 : ℤ)⟧') ≫ πV⟦(1 : ℤ)⟧') ≫ d⟦(1 : ℤ)⟧') := by
      rw [hd]
      simp only [Functor.map_comp, ← hc, Category.assoc, Preadditive.neg_comp,
        Preadditive.comp_neg, neg_neg]
    rw [this, hzero]
    simp
  · intro hcomp t
    obtain ⟨V₁, V₂, ιV, πV, εV, hTV, hV₁, hV₂⟩ := σ.slicing.exists_split_geProp_ltProp t V
    obtain ⟨Q₁, ιQ, hιQ⟩ := σ.slicing.exists_isCoreflection_geProp t (U⟦(1 : ℤ)⟧)
    refine ⟨V₁, V₂, ιV, πV, εV, Q₁, ιQ, hTV, hV₁, hV₂, hιQ, ?_⟩
    have hQ₁ : σ.slicing.geProp C (t - 1) (Q₁⟦(-1 : ℤ)⟧) := by
      have := σ.slicing.geProp_shift C t Q₁ (-1) hιQ.prop
      simpa [sub_eq_add_neg] using this
    let a : Q₁⟦(-1 : ℤ)⟧ ⟶ U :=
      (shiftFunctor C (1 : ℤ)).preimage ((shiftNegShift Q₁ (1 : ℤ)).hom ≫ ιQ)
    have ha : a⟦(1 : ℤ)⟧' = (shiftNegShift Q₁ (1 : ℤ)).hom ≫ ιQ := Functor.map_preimage _ _
    have hV₂' : σ.slicing.ltProp C (t - 1 + 1) V₂ := by simpa using hV₂
    have h0 := hcomp (t - 1) _ _ hQ₁ hV₂' a πV
    have : ιQ = (shiftNegShift Q₁ (1 : ℤ)).inv ≫ a⟦(1 : ℤ)⟧' := by
      rw [ha, Iso.inv_hom_id_assoc]
    have key : a⟦(1 : ℤ)⟧' ≫ (-f⟦(1 : ℤ)⟧') ≫ πV⟦(1 : ℤ)⟧' = -((a ≫ f ≫ πV)⟦(1 : ℤ)⟧') := by
      simp [Functor.map_comp]
    rw [this, Category.assoc, key, h0, Functor.map_zero, neg_zero, Limits.comp_zero]

/-- A map of rank zero stays of rank zero after precomposition. -/
theorem rank_comp_eq_zero_right {W U V : C} (g : W ⟶ U) {f : U ⟶ V} (hf : σ.rank f = 0) :
    σ.rank (g ≫ f) = 0 := by
  rw [rank_eq_zero_iff_forall_comp] at hf ⊢
  intro t X Y hX hY a b
  simpa using hf t X Y hX hY (a ≫ g) b

/-- A map of rank zero stays of rank zero after postcomposition. -/
theorem rank_comp_eq_zero_left {U V W : C} {f : U ⟶ V} (hf : σ.rank f = 0) (g : V ⟶ W) :
    σ.rank (f ≫ g) = 0 := by
  rw [rank_eq_zero_iff_forall_comp] at hf ⊢
  intro t X Y hX hY a b
  simpa using hf t X Y hX hY a (g ≫ b)

/-- The zero map has rank zero. -/
theorem rank_zero_hom (U V : C) : σ.rank (0 : U ⟶ V) = 0 := by
  rw [rank_eq_zero_iff_forall_comp]
  intro t X Y _ _ a b
  simp

/-- A sum of maps of rank zero has rank zero. -/
theorem rank_add_eq_zero {U V : C} {f g : U ⟶ V} (hf : σ.rank f = 0) (hg : σ.rank g = 0) :
    σ.rank (f + g) = 0 := by
  rw [rank_eq_zero_iff_forall_comp] at hf hg ⊢
  intro t X Y hX hY a b
  simp [Preadditive.add_comp, Preadditive.comp_add, hf t X Y hX hY a b, hg t X Y hX hY a b]

section Linear

variable (R : Type w) [Semiring R] [Linear R C]

/-- **The subspace of morphisms of rank zero** in `U ⟶ V`. -/
def rankZero (U V : C) : Submodule R (U ⟶ V) where
  carrier := {f | σ.rank f = 0}
  add_mem' := σ.rank_add_eq_zero
  zero_mem' := σ.rank_zero_hom U V
  smul_mem' r f hf := by
    simp only [Set.mem_ofPred_eq] at hf ⊢
    rw [rank_eq_zero_iff_forall_comp] at hf ⊢
    intro t X Y hX hY a b
    simp [Linear.smul_comp, Linear.comp_smul, hf t X Y hX hY a b]

variable {R}

@[simp]
theorem mem_rankZero {U V : C} {f : U ⟶ V} : f ∈ σ.rankZero R U V ↔ σ.rank f = 0 := Iff.rfl

end Linear

/-! ### Sylvester's inequality and maps out of and into biproducts -/

/-- **Sylvester's inequality** for the rank: `r(u) + r(v) ≤ m(Y) + r(u ≫ v)` for `u : X ⟶ Y`
and `v : Y ⟶ Z`. The octahedral axiom gives a triangle `C_u → C_{u ≫ v} → C_v`, and the mass of
its middle term is at most the sum of the other two. -/
theorem rank_add_rank_le {X Y Z : C} (u : X ⟶ Y) (w : Y ⟶ Z) :
    σ.rank u + σ.rank w ≤ σ.mass Y + σ.rank (u ≫ w) := by
  obtain ⟨g₁, h₁, hT₁⟩ := exists_coneObj_distTriang u
  obtain ⟨g₂, h₂, hT₂⟩ := exists_coneObj_distTriang w
  obtain ⟨g₃, h₃, hT₃⟩ := exists_coneObj_distTriang (u ≫ w)
  let O := Triangulated.someOctahedron rfl hT₁ hT₂ hT₃
  have hs := σ.massSubadditive _ O.mem
  simp only [Triangle.mk_obj₁, Triangle.mk_obj₂, Triangle.mk_obj₃] at hs
  rw [σ.rank_mk hT₁, σ.rank_mk hT₂, σ.rank_mk hT₃]
  linarith

/-- The inclusion `U' ⟶ U' ⊞ U''` has rank `m(U')`. -/
theorem rank_inl (U' U'' : C) : σ.rank (biprod.inl : U' ⟶ U' ⊞ U'') = σ.mass U' := by
  have hT : Triangle.mk (biprod.inl : U' ⟶ U' ⊞ U'') biprod.snd 0 ∈ distTriang C :=
    binaryBiproductTriangle_distinguished U' U''
  rw [σ.rank_mk hT, σ.mass_biprod]; ring

/-- The projection `V' ⊞ V'' ⟶ V''` has rank `m(V'')`. -/
theorem rank_snd (V' V'' : C) : σ.rank (biprod.snd : V' ⊞ V'' ⟶ V'') = σ.mass V'' := by
  have hT : Triangle.mk (biprod.snd : V' ⊞ V'' ⟶ V'') 0 (-(biprod.inl : V' ⟶ V' ⊞ V'')⟦(1 : ℤ)⟧')
      ∈ distTriang C :=
    rot_of_distTriang _ (binaryBiproductTriangle_distinguished V' V'')
  rw [σ.rank_mk hT, σ.mass_biprod, σ.mass_shift]; ring

/-- **A map whose restriction to a summand has rank zero.** If `f : U' ⊞ U'' ⟶ V` and its
restriction `biprod.inl ≫ f` to `U'` has rank zero, then `r(f) ≤ m(U'')`. -/
theorem rank_le_mass_of_rank_inl_comp_eq_zero {U' U'' V : C} (f : U' ⊞ U'' ⟶ V)
    (hf : σ.rank (biprod.inl ≫ f) = 0) : σ.rank f ≤ σ.mass U'' := by
  have := σ.rank_add_rank_le (biprod.inl : U' ⟶ U' ⊞ U'') f
  rw [σ.rank_inl, hf, σ.mass_biprod] at this
  linarith

/-- **A map whose component in a summand has rank zero.** If `f : U ⟶ V' ⊞ V''` and its
component `f ≫ biprod.snd` in `V''` has rank zero, then `r(f) ≤ m(V')`. -/
theorem rank_le_mass_of_rank_comp_snd_eq_zero {U V' V'' : C} (f : U ⟶ V' ⊞ V'')
    (hf : σ.rank (f ≫ biprod.snd) = 0) : σ.rank f ≤ σ.mass V' := by
  have := σ.rank_add_rank_le f (biprod.snd : V' ⊞ V'' ⟶ V'')
  rw [σ.rank_snd, hf, σ.mass_biprod] at this
  linarith

/-! ### Maps out of and into finite biproducts -/

omit [IsTriangulated C] in
/-- An isomorphism has rank the mass of its source. -/
theorem rank_of_isIso {U V : C} (f : U ⟶ V) [IsIso f] : σ.rank f = σ.mass U := by
  obtain ⟨g, h, hT⟩ := exists_coneObj_distTriang f
  have hZ : IsZero (coneObj f) := (Triangle.isZero₃_iff_isIso₁ _ hT).2 (by simpa)
  rw [rank, σ.mass_of_isZero hZ, ← σ.mass_iso (asIso f)]
  ring

/-- Precomposing with an isomorphism does not raise the rank. -/
theorem rank_comp_le_of_isIso {X Y Z : C} (φ : X ⟶ Y) [IsIso φ] (g : Y ⟶ Z) :
    σ.rank (φ ≫ g) ≤ σ.rank g := by
  have := σ.rank_add_rank_le (inv φ) (φ ≫ g)
  rw [σ.rank_of_isIso (inv φ), IsIso.inv_hom_id_assoc, σ.mass_iso (asIso φ)] at this
  linarith

/-- Postcomposing with an isomorphism does not raise the rank. -/
theorem rank_comp_le_of_isIso' {X Y Z : C} (g : X ⟶ Y) (φ : Y ⟶ Z) [IsIso φ] :
    σ.rank (g ≫ φ) ≤ σ.rank g := by
  have := σ.rank_add_rank_le (g ≫ φ) (inv φ)
  rw [σ.rank_of_isIso (inv φ), Category.assoc, IsIso.hom_inv_id, Category.comp_id] at this
  linarith

omit [IsTriangulated C] in
/-- A finite biproduct is the biproduct of the summands where `p` holds and those where it
fails. -/
private def biproductSplitIso {ι : Type*} [Fintype ι] (P : ι → C) (p : ι → Prop)
    [DecidablePred p] :
    ⨁ P ≅ (⨁ Subtype.restrict p P) ⊞ ⨁ Subtype.restrict (fun i ↦ ¬ p i) P where
  hom := biprod.lift (biproduct.toSubtype P p) (biproduct.toSubtype P _)
  inv := biprod.desc (biproduct.fromSubtype P p) (biproduct.fromSubtype P _)
  hom_inv_id := by
    ext i j
    simp only [biprod.lift_desc, Preadditive.comp_add, Preadditive.add_comp, Category.assoc,
      biproduct.ι_toSubtype_assoc, biproduct.fromSubtype_π, Category.id_comp]
    rcases eq_or_ne i j with rfl | hij
    · by_cases hi : p i <;> simp [hi] <;> rfl
    · by_cases hi : p i <;> by_cases hj : p j <;> simp [hi, hj, Ne.symm hij]
  inv_hom_id := by
    ext ⟨i, hi⟩ ⟨j, hj⟩ <;>
      simp [hi]

/-- **A map out of a finite biproduct whose components in `p` have rank zero** has rank at most
the mass of the other summands: if `r(e_i) = 0` whenever `p i`, then
`r(⨁ P ⟶ V) ≤ ∑_{¬ p i} m(P i)`. -/
theorem rank_biproduct_desc_le {ι : Type*} [Fintype ι] {P : ι → C} {V : C} (e : ∀ i, P i ⟶ V)
    (p : ι → Prop) [DecidablePred p] (he : ∀ i, p i → σ.rank (e i) = 0) :
    σ.rank (biproduct.desc e) ≤ ∑ i with ¬ p i, σ.mass (P i) := by
  set φ := biproductSplitIso P p
  have h1 : σ.rank (biproduct.desc e) ≤ σ.rank (φ.inv ≫ biproduct.desc e) := by
    simpa using σ.rank_comp_le_of_isIso φ.hom (φ.inv ≫ biproduct.desc e)
  have h0 : σ.rank (biprod.inl ≫ φ.inv ≫ biproduct.desc e) = 0 := by
    have : biprod.inl ≫ φ.inv ≫ biproduct.desc e =
        biproduct.desc fun i : Subtype p ↦ e i := by
      ext i
      simp [φ, biproductSplitIso, biproduct.ι_fromSubtype_assoc]
    rw [this, biproduct.desc_eq]
    exact Finset.sum_induction _ (fun f ↦ σ.rank f = 0) (fun _ _ ↦ σ.rank_add_eq_zero)
      (σ.rank_zero_hom _ _) fun i _ ↦ σ.rank_comp_eq_zero_right _ (he i i.2)
  refine h1.trans ((σ.rank_le_mass_of_rank_inl_comp_eq_zero _ h0).trans_eq ?_)
  rw [σ.mass_biproduct]
  exact (Finset.sum_subtype _ (by simp) fun i ↦ σ.mass (P i)).symm

/-- **A map into a finite biproduct whose components in `p` have rank zero** has rank at most
the mass of the other summands: if `r(e_i) = 0` whenever `p i`, then
`r(U ⟶ ⨁ P) ≤ ∑_{¬ p i} m(P i)`. -/
theorem rank_biproduct_lift_le {ι : Type*} [Fintype ι] {P : ι → C} {U : C} (e : ∀ i, U ⟶ P i)
    (p : ι → Prop) [DecidablePred p] (he : ∀ i, p i → σ.rank (e i) = 0) :
    σ.rank (biproduct.lift e) ≤ ∑ i with ¬ p i, σ.mass (P i) := by
  set φ := biproductSplitIso P fun i ↦ ¬ p i
  have h1 : σ.rank (biproduct.lift e) ≤ σ.rank (biproduct.lift e ≫ φ.hom) := by
    simpa using σ.rank_comp_le_of_isIso' (biproduct.lift e ≫ φ.hom) φ.inv
  have h0 : σ.rank ((biproduct.lift e ≫ φ.hom) ≫ biprod.snd) = 0 := by
    have : (biproduct.lift e ≫ φ.hom) ≫ biprod.snd =
        biproduct.lift fun i : {i // ¬ ¬ p i} ↦ e i := by
      ext i
      simp only [φ, biproductSplitIso, Category.assoc, biprod.lift_snd, biproduct.toSubtype_π]
      rw [biproduct.lift_π]
      exact (biproduct.lift_π (f := Subtype.restrict (fun i ↦ ¬ ¬ p i) P) (fun j ↦ e j) i).symm
    rw [this, biproduct.lift_eq]
    exact Finset.sum_induction _ (fun f ↦ σ.rank f = 0) (fun _ _ ↦ σ.rank_add_eq_zero)
      (σ.rank_zero_hom _ _) fun i _ ↦ σ.rank_comp_eq_zero_left (he i (not_not.1 i.2)) _
  refine h1.trans ((σ.rank_le_mass_of_rank_comp_snd_eq_zero _ h0).trans_eq ?_)
  rw [σ.mass_biproduct]
  exact (Finset.sum_subtype _ (by simp) fun i ↦ σ.mass (P i)).symm

/-! ### Opposite arrows -/

section Serre

open SerreFunctor

variable {k : Type w} [Field k] [Linear k C] (D : SerreFunctorData k C)

/-- **Opposite arrows.** Let the Serre functor `S` be full and raise phases by two:
`S X` has phases at least `t + 2` when `X` has phases at least `t` (as for `S = ⟦2⟧`). If
`g : V ⟶ S U` pairs to zero with every map `U ⟶ V` of rank zero, then `g` has rank zero. -/
theorem mem_rankZero_of_forall_pairing_eq_zero [D.S.Full] [D.S.Faithful]
    (hS : ∀ (t : ℝ) (X : C), σ.slicing.geProp C t X → σ.slicing.geProp C (t + 2) (D.S.obj X))
    {U V : C} {g : V ⟶ D.S.obj U}
    (hg : ∀ f ∈ σ.rankZero k U V, D.pairing U V f g = 0) :
    g ∈ σ.rankZero k V (D.S.obj U) := by
  rw [mem_rankZero, rank_eq_zero_iff_forall_comp]
  intro t X Y hX hY a b
  apply D.pairing_separating_left
  intro x
  -- `b ≫ x = S h'` for a map `h' : U ⟶ X`
  obtain ⟨h', hh'⟩ : ∃ h' : U ⟶ X, D.S.map h' = b ≫ x := ⟨D.S.preimage _, D.S.map_preimage _⟩
  -- `h' ≫ a : U ⟶ V` has rank zero
  have hrank : h' ≫ a ∈ σ.rankZero k U V := by
    rw [mem_rankZero, rank_eq_zero_iff_forall_comp]
    intro t' X' Y' hX' hY' a' b'
    rcases le_or_gt (t' + 1) t with hle | hlt
    · have : a ≫ b' = 0 :=
        σ.slicing.hom_eq_zero_of_geProp_ltProp hX (σ.slicing.ltProp_mono C hle Y' hY') _
      simp [this]
    · have h0 : a' ≫ h' = 0 := by
        apply D.S.map_injective
        have hSX' : σ.slicing.geProp C (t + 1) (D.S.obj X') :=
          σ.slicing.geProp_anti C (by linarith) _ (hS t' X' hX')
        rw [Functor.map_comp, hh', ← Category.assoc,
          σ.slicing.hom_eq_zero_of_geProp_ltProp hSX' hY (D.S.map a' ≫ b)]
        simp
      simp [reassoc_of% h0]
  have h1 := hg _ hrank
  rw [D.pairing_eq_trace_comp] at h1
  rw [D.pairing_eq_trace_comp]
  calc D.trace X ((a ≫ g ≫ b) ≫ x) = D.trace X (a ≫ (g ≫ D.S.map h')) := by
        simp [hh']
    _ = D.trace V ((g ≫ D.S.map h') ≫ D.S.map a) := (D.trace_comp a _).symm
    _ = D.trace V (g ≫ D.S.map (h' ≫ a)) := by rw [Functor.map_comp, Category.assoc]
    _ = D.trace U ((h' ≫ a) ≫ g) := D.trace_comp _ _
    _ = 0 := h1

/-- **The codimensions of the rank-zero maps in opposite directions.** Under the hypotheses of
`mem_rankZero_of_forall_pairing_eq_zero`, with finite-dimensional Hom spaces, the codimension of
the rank-zero maps in `U ⟶ V` and that of the rank-zero maps in `V ⟶ S U` add up to at most
`dim (U ⟶ V)`. -/
theorem finrank_quotient_rankZero_add_le [HomFinite k C] [D.S.Full] [D.S.Faithful]
    (hS : ∀ (t : ℝ) (X : C), σ.slicing.geProp C t X → σ.slicing.geProp C (t + 2) (D.S.obj X))
    (U V : C) :
    Module.finrank k ((U ⟶ V) ⧸ σ.rankZero k U V) +
      Module.finrank k ((V ⟶ D.S.obj U) ⧸ σ.rankZero k V (D.S.obj U)) ≤
        Module.finrank k (U ⟶ V) := by
  set N := σ.rankZero k U V
  set N' := σ.rankZero k V (D.S.obj U)
  -- the annihilator of `N`, transported to `V ⟶ S U` by Serre duality
  set A : Submodule k (V ⟶ D.S.obj U) := N.dualAnnihilator.map (D.eta U V).toLinearMap
  have hA : A ≤ N' := by
    rintro _ ⟨φ, hφ, rfl⟩
    apply σ.mem_rankZero_of_forall_pairing_eq_zero D hS
    intro f hf
    rw [SerreFunctorData.pairing_apply]
    simpa using (Submodule.mem_dualAnnihilator φ).1 hφ f hf
  have hAdim : Module.finrank k A = Module.finrank k N.dualAnnihilator :=
    (Submodule.equivMapOfInjective _ (D.eta U V).injective _).finrank_eq.symm
  have h1 := Subspace.finrank_add_finrank_dualAnnihilator_eq N
  have h2 := Submodule.finrank_quotient_add_finrank N
  have h3 := Submodule.finrank_quotient_add_finrank N'
  have h4 := Submodule.finrank_mono hA
  have h5 := D.finrank_hom_eq U V
  omega

end Serre

end PreStabilityCondition.WithClassMap

end CategoryTheory.Triangulated
