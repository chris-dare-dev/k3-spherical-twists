/-
Copyright (c) 2026 Chris Dare. All rights reserved.
Released under the MIT license.
-/
import K3Twists.RepresentationTheory.Quiver.Kronecker.Budget
import K3Twists.RepresentationTheory.Quiver.Kronecker.ExtDuality

/-!
# Cuts at the level of classes: short exact sequences in the preprojective model

A cut of a representation `N` of the doubled Kronecker quiver is a short exact sequence
`0 → A → N → B → 0` of representations with `Hom(A, B) = 0`. Mukai's equality with its defect
(`finrank_Ext1_extension`) counts `e(N) = dim Ext¹(N, N)` against `e(A)`, `e(B)` and the rank of
`κ : Ext¹(B, A) → Ext¹(N, N)`, `v ↦ i v p`. This file works with the classes themselves, through the
maps `κ` and `τ : Ext¹(N, N) → Ext¹(A, B)`, `θ ↦ p θ i`, on one-cocycles:

* `DoubledRep.ShortExact`: a short exact sequence of representations with a splitting of the
  vector spaces at each vertex (`ShortExact.ofExact` chooses one), and `ShortExact.isoExtension`,
  the isomorphism of `N` with the extension of `B` by `A` whose class is `r N_a s`, compatible with
  `i` and `p`;
* `DoubledRep.ShortExact.selfExtDim_eq_add_iff`: **`e(N) = e(A) + e(B)` exactly when `κ = 0`**;
* `DoubledRep.ShortExact.map₁_mem_coboundaries₁_of_forall`: by duality (`ExtDuality.lean`),
  `κ = 0` exactly when `τ = 0`;
* `DoubledRep.ShortExact.exists_cocycle_map₁_eq`: **every class of `A` extends to a class of `N`
  compatible with the cut**, `θ i = i α`, when `Hom(A, B) = 0` (the obstruction lies in
  `Ext²(B, A)`, dual to `Hom(A, B)`);
* `DoubledRep.ShortExact.exists_sub_mem_coboundaries₁` and
  `DoubledRep.ShortExact.mem_coboundaries₁_of_map₁_mem`: the exactness of
  `Ext¹(X, A) → Ext¹(X, N) → Ext¹(X, B)` in the middle, and the injectivity of the first map when
  `Hom(X, B) = 0`;
* `DoubledRep.ShortExact.map₁_φ_mem_coboundaries₁`: **a cut with `e(N) = e(A) + e(B)` and rigid
  `A`**: every class of `N` restricts to zero on `A`;
* `DoubledRep.ShortExact.exists_not_mem_coboundaries₁`: **a cut with `e(N) ≠ e(A) + e(B)`**: some
  class of `N` has `p θ i ≠ 0`;
* `DoubledRep.ShortExact.Hom_eq_bot_of_target`, `DoubledRep.ShortExact.Hom_eq_bot_of_source`:
  `Hom` vanishes by dévissage along a short exact sequence;
* `DoubledRep.subquotientShortExact`: for subrepresentations `P ≤ Q ≤ R` of `M`, the short exact
  sequence `0 → Q/P → R/P → R/Q → 0`.

These are the class-level statements behind Mukai's lemma for a cut (Bayer–Bridgeland,
arXiv:1310.8266, Lemma 2.5): the map `κ`, the classes compatible with a cut, and the extension of
the classes of `A` to them, in the quiver model of a wall, where they are statements about
matrices.

## Tags

preprojective algebra, Kronecker quiver, extension, Ext, short exact sequence, Mukai's lemma
-/

namespace Quiver.Kronecker.DoubledRep

open Module

/-! ### Splittings of vector spaces -/

section Split

variable {k : Type*} [Field k] {V W U : Type*} [AddCommGroup V] [Module k V] [AddCommGroup W]
  [Module k W] [AddCommGroup U] [Module k U]

/-- A short exact sequence `0 → V → W → U → 0` of vector spaces has a retraction `r` of the first
map and a section `s` of the second with `r s = 0` and `φ r + s ψ = 1`. -/
theorem exists_splitting {φ : V →ₗ[k] W} {ψ : W →ₗ[k] U} (hφ : Function.Injective φ)
    (hψ : Function.Surjective ψ) (hex : ∀ y, ψ y = 0 ↔ ∃ x, φ x = y) :
    ∃ (r : W →ₗ[k] V) (s : U →ₗ[k] W), (∀ x, r (φ x) = x) ∧ (∀ z, ψ (s z) = z) ∧
      (∀ x, ψ (φ x) = 0) ∧ (∀ z, r (s z) = 0) ∧ ∀ y, φ (r y) + s (ψ y) = y := by
  obtain ⟨r₀, hr₀⟩ := φ.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hφ)
  obtain ⟨s, hs⟩ := ψ.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hψ)
  have hψφ : ∀ x, ψ (φ x) = 0 := fun x ↦ (hex _).2 ⟨x, rfl⟩
  have hψs : ∀ z, ψ (s z) = z := fun z ↦ LinearMap.congr_fun hs z
  have hr₀φ : ∀ x, r₀ (φ x) = x := fun x ↦ LinearMap.congr_fun hr₀ x
  refine ⟨r₀ ∘ₗ (LinearMap.id - s ∘ₗ ψ), s, fun x ↦ ?_, hψs, hψφ, fun z ↦ ?_, fun y ↦ ?_⟩
  · simp [hψφ, hr₀φ]
  · simp [hψs]
  · obtain ⟨x, hx⟩ := (hex (y - s (ψ y))).1 (by simp [hψs])
    simp only [LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.id_apply]
    rw [← hx, hr₀φ, hx, sub_add_cancel]

end Split

variable {k ι : Type*} [Field k]
  {V₀ V₁ W₀ W₁ U₀ U₁ : Type*} [AddCommGroup V₀] [Module k V₀] [AddCommGroup V₁] [Module k V₁]
  [AddCommGroup W₀] [Module k W₀] [AddCommGroup W₁] [Module k W₁]
  [AddCommGroup U₀] [Module k U₀] [AddCommGroup U₁] [Module k U₁]

/-- A short exact sequence `0 → A → N → B → 0` of representations: morphisms `φ : A → N` and
`ψ : N → B`, with a retraction `r` of `φ` and a section `s` of `ψ` at each vertex (linear maps,
not morphisms) such that `r s = 0` and `φ r + s ψ = 1`. -/
structure ShortExact (A : DoubledRep k ι V₀ V₁) (N : DoubledRep k ι W₀ W₁)
    (B : DoubledRep k ι U₀ U₁) where
  /-- The inclusion `A → N`. -/
  φ : (V₀ →ₗ[k] W₀) × (V₁ →ₗ[k] W₁)
  /-- The projection `N → B`. -/
  ψ : (W₀ →ₗ[k] U₀) × (W₁ →ₗ[k] U₁)
  /-- A retraction of the inclusion at each vertex. -/
  r : (W₀ →ₗ[k] V₀) × (W₁ →ₗ[k] V₁)
  /-- A section of the projection at each vertex. -/
  s : (U₀ →ₗ[k] W₀) × (U₁ →ₗ[k] W₁)
  φ_mem : φ ∈ Hom A N
  ψ_mem : ψ ∈ Hom N B
  r_φ₀ (x : V₀) : r.1 (φ.1 x) = x
  r_φ₁ (x : V₁) : r.2 (φ.2 x) = x
  ψ_s₀ (z : U₀) : ψ.1 (s.1 z) = z
  ψ_s₁ (z : U₁) : ψ.2 (s.2 z) = z
  ψ_φ₀ (x : V₀) : ψ.1 (φ.1 x) = 0
  ψ_φ₁ (x : V₁) : ψ.2 (φ.2 x) = 0
  r_s₀ (z : U₀) : r.1 (s.1 z) = 0
  r_s₁ (z : U₁) : r.2 (s.2 z) = 0
  φ_r_add_s_ψ₀ (y : W₀) : φ.1 (r.1 y) + s.1 (ψ.1 y) = y
  φ_r_add_s_ψ₁ (y : W₁) : φ.2 (r.2 y) + s.2 (ψ.2 y) = y

namespace ShortExact

attribute [simp] r_φ₀ r_φ₁ ψ_s₀ ψ_s₁ ψ_φ₀ ψ_φ₁ r_s₀ r_s₁

variable {A : DoubledRep k ι V₀ V₁} {N : DoubledRep k ι W₀ W₁} {B : DoubledRep k ι U₀ U₁}

/-- A short exact sequence of representations, with splittings chosen at the vertices. -/
noncomputable def ofExact (φ : (V₀ →ₗ[k] W₀) × (V₁ →ₗ[k] W₁))
    (ψ : (W₀ →ₗ[k] U₀) × (W₁ →ₗ[k] U₁)) (hφ : φ ∈ Hom A N) (hψ : ψ ∈ Hom N B)
    (inj₀ : Function.Injective φ.1) (inj₁ : Function.Injective φ.2)
    (surj₀ : Function.Surjective ψ.1) (surj₁ : Function.Surjective ψ.2)
    (ex₀ : ∀ y, ψ.1 y = 0 ↔ ∃ x, φ.1 x = y) (ex₁ : ∀ y, ψ.2 y = 0 ↔ ∃ x, φ.2 x = y) :
    ShortExact A N B :=
  have h₀ := exists_splitting inj₀ surj₀ ex₀
  have h₁ := exists_splitting inj₁ surj₁ ex₁
  { φ := φ
    ψ := ψ
    r := (h₀.choose, h₁.choose)
    s := (h₀.choose_spec.choose, h₁.choose_spec.choose)
    φ_mem := hφ
    ψ_mem := hψ
    r_φ₀ := h₀.choose_spec.choose_spec.1
    r_φ₁ := h₁.choose_spec.choose_spec.1
    ψ_s₀ := h₀.choose_spec.choose_spec.2.1
    ψ_s₁ := h₁.choose_spec.choose_spec.2.1
    ψ_φ₀ := h₀.choose_spec.choose_spec.2.2.1
    ψ_φ₁ := h₁.choose_spec.choose_spec.2.2.1
    r_s₀ := h₀.choose_spec.choose_spec.2.2.2.1
    r_s₁ := h₁.choose_spec.choose_spec.2.2.2.1
    φ_r_add_s_ψ₀ := h₀.choose_spec.choose_spec.2.2.2.2
    φ_r_add_s_ψ₁ := h₁.choose_spec.choose_spec.2.2.2.2 }

variable (E : ShortExact A N B)

@[simp]
lemma A_φ (i : ι) (x : V₀) : N.A i (E.φ.1 x) = E.φ.2 (A.A i x) :=
  (LinearMap.congr_fun ((E.φ_mem i).1) x).symm

@[simp]
lemma B_φ (i : ι) (x : V₁) : N.B i (E.φ.2 x) = E.φ.1 (A.B i x) :=
  (LinearMap.congr_fun ((E.φ_mem i).2) x).symm

@[simp]
lemma ψ_A (i : ι) (y : W₀) : E.ψ.2 (N.A i y) = B.A i (E.ψ.1 y) :=
  LinearMap.congr_fun ((E.ψ_mem i).1) y

@[simp]
lemma ψ_B (i : ι) (y : W₁) : E.ψ.1 (N.B i y) = B.B i (E.ψ.2 y) :=
  LinearMap.congr_fun ((E.ψ_mem i).2) y

/-! ### The extension class and the isomorphism with the extension -/

/-- The class of the extension, `ξ_a = r ∘ N_a ∘ s`. -/
def extClass : (ι → U₀ →ₗ[k] V₁) × (ι → U₁ →ₗ[k] V₀) :=
  (fun i ↦ E.r.2 ∘ₗ N.A i ∘ₗ E.s.1, fun i ↦ E.r.1 ∘ₗ N.B i ∘ₗ E.s.2)

/-- The splitting `W₀ ≃ V₀ × U₀`, `y ↦ (r y, ψ y)`. -/
def equiv₀ : W₀ ≃ₗ[k] V₀ × U₀ :=
  .ofLinearMap (E.r.1.prod E.ψ.1) (E.φ.1.coprod E.s.1)
    (LinearMap.ext fun p ↦ Prod.ext (by simp) (by simp))
    (LinearMap.ext fun y ↦ E.φ_r_add_s_ψ₀ y)

/-- The splitting `W₁ ≃ V₁ × U₁`, `y ↦ (r y, ψ y)`. -/
def equiv₁ : W₁ ≃ₗ[k] V₁ × U₁ :=
  .ofLinearMap (E.r.2.prod E.ψ.2) (E.φ.2.coprod E.s.2)
    (LinearMap.ext fun p ↦ Prod.ext (by simp) (by simp))
    (LinearMap.ext fun y ↦ E.φ_r_add_s_ψ₁ y)

@[simp]
lemma equiv₀_apply (y : W₀) : E.equiv₀ y = (E.r.1 y, E.ψ.1 y) := rfl

@[simp]
lemma equiv₁_apply (y : W₁) : E.equiv₁ y = (E.r.2 y, E.ψ.2 y) := rfl

@[simp]
lemma equiv₀_symm_apply (p : V₀ × U₀) : E.equiv₀.symm p = E.φ.1 p.1 + E.s.1 p.2 := rfl

@[simp]
lemma equiv₁_symm_apply (p : V₁ × U₁) : E.equiv₁.symm p = E.φ.2 p.1 + E.s.2 p.2 := rfl

/-- **A short exact sequence is an extension.** The splitting identifies `N` with the extension
of `B` by `A` whose class is `ξ_a = r N_a s`; under it `φ` is the inclusion of the first factor and
`ψ` the projection to the second. -/
def isoExtension : Iso N (extension A B E.extClass) where
  e₀ := E.equiv₀
  e₁ := E.equiv₁
  comm_A i y := by
    refine Prod.ext ?_ (by simp)
    conv_lhs => rw [equiv₁_apply, ← E.φ_r_add_s_ψ₀ y]
    simp [extClass]
  comm_B i y := by
    refine Prod.ext ?_ (by simp)
    conv_lhs => rw [equiv₀_apply, ← E.φ_r_add_s_ψ₁ y]
    simp [extClass]

variable [Fintype ι]

/-- The class of the extension is a cocycle when `N` satisfies the relations. -/
lemma extClass_mem_cocycles₁ (hN : N.IsPreprojective) : E.extClass ∈ cocycles₁ B A :=
  ((isPreprojective_extension_iff A B E.extClass).mp (E.isoExtension.isPreprojective hN)).2.2

/-! ### Composition with the inclusion -/

section Injective

variable {T₀ T₁ : Type*} [AddCommGroup T₀] [Module k T₀] [AddCommGroup T₁] [Module k T₁]

omit [Fintype ι] in
lemma map₁_id_φ_injective :
    Function.Injective (map₁ (ι := ι) ((LinearMap.id : T₀ →ₗ[k] T₀), (LinearMap.id : T₁ →ₗ[k] T₁))
      E.φ) := by
  intro c c' h
  refine Prod.ext (funext fun i ↦ LinearMap.ext fun x ↦ ?_)
    (funext fun i ↦ LinearMap.ext fun x ↦ ?_)
  · simpa using congrArg E.r.2 (LinearMap.congr_fun (congr_fun (congrArg Prod.fst h) i) x)
  · simpa using congrArg E.r.1 (LinearMap.congr_fun (congr_fun (congrArg Prod.snd h) i) x)

omit [Fintype ι] in
lemma map₀_id_φ_injective :
    Function.Injective (map₀ ((LinearMap.id : T₀ →ₗ[k] T₀), (LinearMap.id : T₁ →ₗ[k] T₁))
      E.φ) := by
  intro c c' h
  refine Prod.ext (LinearMap.ext fun x ↦ ?_) (LinearMap.ext fun x ↦ ?_)
  · simpa using congrArg E.r.1 (LinearMap.congr_fun (congrArg Prod.fst h) x)
  · simpa using congrArg E.r.2 (LinearMap.congr_fun (congrArg Prod.snd h) x)

variable {X : DoubledRep k ι T₀ T₁}

omit [Fintype ι] in
/-- **`Ext¹(X, A) → Ext¹(X, N)` is injective when `Hom(X, B) = 0`.** If `i v = d h`, then `p h` is
a morphism `X → B`, hence zero, so `h` factors through `A`. -/
theorem mem_coboundaries₁_of_map₁_mem (hXB : Hom X B = ⊥)
    {v : (ι → T₀ →ₗ[k] V₁) × (ι → T₁ →ₗ[k] V₀)}
    (hv : map₁ (LinearMap.id, LinearMap.id) E.φ v ∈ coboundaries₁ X N) :
    v ∈ coboundaries₁ X A := by
  obtain ⟨h, hh⟩ := hv
  have hψh : map₀ (LinearMap.id, LinearMap.id) E.ψ h = 0 := by
    have hmem : map₀ (LinearMap.id, LinearMap.id) E.ψ h ∈ Hom X B := by
      rw [← ker_d₀₁, LinearMap.mem_ker, d₀₁_map₀ (id_mem_Hom X) E.ψ_mem, hh]
      refine Prod.ext (funext fun i ↦ LinearMap.ext fun x ↦ ?_)
        (funext fun i ↦ LinearMap.ext fun x ↦ ?_) <;> simp
    rw [hXB] at hmem
    exact (Submodule.mem_bot k).mp hmem
  have h₀ : ∀ x, E.ψ.1 (h.1 x) = 0 := fun x ↦ by
    simpa using LinearMap.congr_fun (congrArg Prod.fst hψh) x
  have h₁ : ∀ x, E.ψ.2 (h.2 x) = 0 := fun x ↦ by
    simpa using LinearMap.congr_fun (congrArg Prod.snd hψh) x
  refine ⟨map₀ (LinearMap.id, LinearMap.id) E.r h, E.map₁_id_φ_injective ?_⟩
  rw [← d₀₁_map₀ (id_mem_Hom X) E.φ_mem, ← hh]
  congr 1
  refine Prod.ext (LinearMap.ext fun x ↦ ?_) (LinearMap.ext fun x ↦ ?_)
  · simpa [h₀ x] using E.φ_r_add_s_ψ₀ (h.1 x)
  · simpa [h₁ x] using E.φ_r_add_s_ψ₁ (h.2 x)

/-- **Exactness of `Ext¹(X, A) → Ext¹(X, N) → Ext¹(X, B)` in the middle.** If `p v` is a
coboundary, then `v` is `i α` up to a coboundary, for a cocycle `α` of `(X, A)`. -/
theorem exists_sub_mem_coboundaries₁ (hX : X.IsPreprojective) (hN : N.IsPreprojective)
    {v : (ι → T₀ →ₗ[k] W₁) × (ι → T₁ →ₗ[k] W₀)} (hv : v ∈ cocycles₁ X N)
    (hψv : map₁ (LinearMap.id, LinearMap.id) E.ψ v ∈ coboundaries₁ X B) :
    ∃ α ∈ cocycles₁ X A, v - map₁ (LinearMap.id, LinearMap.id) E.φ α ∈ coboundaries₁ X N := by
  obtain ⟨g, hg⟩ := hψv
  set h := map₀ (LinearMap.id, LinearMap.id) E.s g
  set w := v - d₀₁ X N h with hw_def
  have hw : map₁ (LinearMap.id, LinearMap.id) E.ψ w = 0 := by
    rw [hw_def, map_sub, ← d₀₁_map₀ (id_mem_Hom X) E.ψ_mem, ← hg, sub_eq_zero]
    congr 1
    refine Prod.ext (LinearMap.ext fun x ↦ ?_) (LinearMap.ext fun x ↦ ?_) <;> simp [h]
  have hφw : map₁ (LinearMap.id, LinearMap.id) E.φ (map₁ (LinearMap.id, LinearMap.id) E.r w) =
      w := by
    refine Prod.ext (funext fun i ↦ LinearMap.ext fun x ↦ ?_)
      (funext fun i ↦ LinearMap.ext fun x ↦ ?_)
    · have h0 : E.ψ.2 (w.1 i x) = 0 := by
        simpa using LinearMap.congr_fun (congr_fun (congrArg Prod.fst hw) i) x
      simpa [h0] using E.φ_r_add_s_ψ₁ (w.1 i x)
    · have h0 : E.ψ.1 (w.2 i x) = 0 := by
        simpa using LinearMap.congr_fun (congr_fun (congrArg Prod.snd hw) i) x
      simpa [h0] using E.φ_r_add_s_ψ₀ (w.2 i x)
  have hwc : w ∈ cocycles₁ X N := sub_mem hv (coboundaries₁_le_cocycles₁ hX hN ⟨h, rfl⟩)
  refine ⟨map₁ (LinearMap.id, LinearMap.id) E.r w, ?_, ?_⟩
  · rw [mem_cocycles₁]
    apply E.map₀_id_φ_injective
    rw [map_zero, ← d₁₂_map₁ (id_mem_Hom X) E.φ_mem, hφw, mem_cocycles₁.mp hwc]
  · rw [hφw, hw_def, sub_sub_cancel]
    exact ⟨h, rfl⟩

end Injective

/-! ### Mukai's equality in terms of `κ` -/

section Mukai

omit [Fintype ι] in
/-- If `End(A) ξ + ξ End(B)` spans `Ext¹(B, A)`, every cocycle lies in it up to a coboundary. -/
theorem cocycles₁_le_orbitTangent_of_orbitSpan_eq_top {A : DoubledRep k ι V₀ V₁}
    {B : DoubledRep k ι U₀ U₁} {ξ : (ι → U₀ →ₗ[k] V₁) × (ι → U₁ →ₗ[k] V₀)} [Fintype ι]
    (h : orbitSpan A B ξ = ⊤) : cocycles₁ B A ≤ orbitTangent A B ξ := by
  intro v hv
  have hmem : (Submodule.Quotient.mk ⟨v, hv⟩ : Ext1 B A) ∈ orbitSpan A B ξ := h ▸ Submodule.mem_top
  obtain ⟨t, ht, hteq⟩ := hmem
  rw [Submodule.mkQ_apply, Submodule.Quotient.eq] at hteq
  have h₁ : (t : (ι → U₀ →ₗ[k] V₁) × (ι → U₁ →ₗ[k] V₀)) - v ∈ coboundaries₁ B A := hteq
  have h₂ := sub_mem (show (t : (ι → U₀ →ₗ[k] V₁) × (ι → U₁ →ₗ[k] V₀)) ∈ orbitTangent A B ξ
    from ht) (coboundaries₁_le_orbitTangent h₁)
  rwa [sub_sub_cancel] at h₂

omit [Fintype ι] in
/-- `κ` read through the isomorphism with the extension: `u (i v p) u⁻¹ = inl v snd`. -/
lemma map₁_isoExtension_map₁ (v : (ι → U₀ →ₗ[k] V₁) × (ι → U₁ →ₗ[k] V₀)) :
    map₁ ((E.isoExtension.symm.e₀ : V₀ × U₀ →ₗ[k] W₀), (E.isoExtension.symm.e₁ : V₁ × U₁ →ₗ[k] W₁))
      ((E.isoExtension.e₀ : W₀ →ₗ[k] V₀ × U₀), (E.isoExtension.e₁ : W₁ →ₗ[k] V₁ × U₁))
      (map₁ E.ψ E.φ v) = pushPull v := by
  refine Prod.ext (funext fun i ↦ LinearMap.ext fun x ↦ ?_)
    (funext fun i ↦ LinearMap.ext fun x ↦ ?_) <;>
  simp [isoExtension, Iso.symm]

omit [Fintype ι] in
lemma map₁_isoExtension_pushPull (v : (ι → U₀ →ₗ[k] V₁) × (ι → U₁ →ₗ[k] V₀)) :
    map₁ ((E.isoExtension.e₀ : W₀ →ₗ[k] V₀ × U₀), (E.isoExtension.e₁ : W₁ →ₗ[k] V₁ × U₁))
      ((E.isoExtension.symm.e₀ : V₀ × U₀ →ₗ[k] W₀), (E.isoExtension.symm.e₁ : V₁ × U₁ →ₗ[k] W₁))
      (pushPull v) = map₁ E.ψ E.φ v := by
  refine Prod.ext (funext fun i ↦ LinearMap.ext fun x ↦ ?_)
    (funext fun i ↦ LinearMap.ext fun x ↦ ?_) <;>
  simp [isoExtension, Iso.symm]

variable [FiniteDimensional k V₀] [FiniteDimensional k V₁] [FiniteDimensional k W₀]
  [FiniteDimensional k W₁] [FiniteDimensional k U₀] [FiniteDimensional k U₁]

/-- **Mukai's equality, with the defect read as `κ`.** For a short exact sequence with
`Hom(A, B) = 0`, `e(N) = e(A) + e(B)` exactly when `v ↦ i v p` sends every cocycle of `(B, A)` to
a coboundary of `N`, that is, when `κ : Ext¹(B, A) → Ext¹(N, N)` vanishes. -/
theorem selfExtDim_eq_add_iff (hA : A.IsPreprojective) (hN : N.IsPreprojective)
    (hB : B.IsPreprojective) (hAB : Hom A B = ⊥) :
    selfExtDim N = selfExtDim A + selfExtDim B ↔
      ∀ v ∈ cocycles₁ B A, map₁ E.ψ E.φ v ∈ coboundaries₁ N N := by
  have hξ := E.extClass_mem_cocycles₁ hN
  have hM := finrank_Ext1_extension hA hB hξ hAB
  rw [E.isoExtension.selfExtDim_eq]
  unfold selfExtDim
  rw [hM]
  constructor
  · intro h v hv
    have hc : finrank k (Ext1 B A ⧸ orbitSpan A B E.extClass) = 0 := by omega
    have htop : orbitSpan A B E.extClass = ⊤ :=
      Submodule.Quotient.subsingleton_iff.mp ((finrank_eq_zero_iff_of_free k _).mp hc)
    have := pushPull_mem_coboundaries₁_of_mem_orbitTangent
      (cocycles₁_le_orbitTangent_of_orbitSpan_eq_top htop hv)
    rw [← E.map₁_isoExtension_pushPull]
    exact map₁_mem_coboundaries₁ E.isoExtension.mem_Hom E.isoExtension.symm.mem_Hom this
  · intro h
    have hle : cocycles₁ B A ≤ orbitTangent A B E.extClass := fun v hv ↦
      mem_orbitTangent_of_pushPull_mem hAB (by
        rw [← E.map₁_isoExtension_map₁]
        exact map₁_mem_coboundaries₁ E.isoExtension.symm.mem_Hom E.isoExtension.mem_Hom (h v hv))
    have htop : orbitSpan A B E.extClass = ⊤ := by
      rw [orbitSpan, Submodule.comap_subtype_eq_top.mpr hle, Submodule.map_top,
        Submodule.range_mkQ]
    have hc : finrank k (Ext1 B A ⧸ orbitSpan A B E.extClass) = 0 := by
      have : Subsingleton (Ext1 B A ⧸ orbitSpan A B E.extClass) :=
        Submodule.Quotient.subsingleton_iff.mpr htop
      exact finrank_zero_of_subsingleton
    omega

include E in
/-- **Mukai's inequality** for a short exact sequence with `Hom(A, B) = 0`. -/
theorem selfExtDim_add_le (hA : A.IsPreprojective) (hN : N.IsPreprojective)
    (hB : B.IsPreprojective) (hAB : Hom A B = ⊥) :
    selfExtDim A + selfExtDim B ≤ selfExtDim N := by
  rw [E.isoExtension.selfExtDim_eq]
  exact DoubledRep.selfExtDim_add_le hA hB (E.extClass_mem_cocycles₁ hN) hAB

/-- **`κ = 0` exactly when `τ = 0`**, by the duality of `Ext¹`: if `i v p` is a coboundary for
every cocycle `v` of `(B, A)`, then `p θ i` is a coboundary for every cocycle `θ` of `N`. -/
theorem map₁_mem_coboundaries₁_of_forall
    (h : ∀ v ∈ cocycles₁ B A, map₁ E.ψ E.φ v ∈ coboundaries₁ N N) {θ}
    (hθ : θ ∈ cocycles₁ N N) : map₁ E.φ E.ψ θ ∈ coboundaries₁ A B :=
  DoubledRep.map₁_mem_coboundaries₁_of_forall h hθ

/-- The converse: if `p θ i` is a coboundary for every cocycle `θ` of `N`, then `κ = 0`. -/
theorem map₁_mem_coboundaries₁_of_forall'
    (h : ∀ θ ∈ cocycles₁ N N, map₁ E.φ E.ψ θ ∈ coboundaries₁ A B) {v}
    (hv : v ∈ cocycles₁ B A) : map₁ E.ψ E.φ v ∈ coboundaries₁ N N :=
  DoubledRep.map₁_mem_coboundaries₁_of_forall h hv

end Mukai

/-! ### Lifting classes along a cut -/

section Lift

omit [Fintype ι] in
/-- `d₁₂(B, A)` is onto when `Hom(A, B) = 0`: by duality its rank is that of `d₀₁(A, B)`, whose
kernel is `Hom(A, B)`. So `Ext²(B, A) = 0`. -/
theorem range_d₁₂_eq_top [Fintype ι] [FiniteDimensional k V₀] [FiniteDimensional k V₁]
    [FiniteDimensional k U₀] [FiniteDimensional k U₁] {A : DoubledRep k ι V₀ V₁}
    {B : DoubledRep k ι U₀ U₁} (hAB : Hom A B = ⊥) : LinearMap.range (d₁₂ B A) = ⊤ := by
  refine Submodule.eq_top_of_finrank_eq ?_
  rw [finrank_range_d₁₂]
  have h := LinearMap.finrank_range_add_finrank_ker (d₀₁ A B)
  rw [ker_d₀₁, hAB, finrank_bot, add_zero] at h
  rw [h]
  simp only [Module.finrank_prod, Module.finrank_linearMap]
  ring

variable [FiniteDimensional k V₀] [FiniteDimensional k V₁] [FiniteDimensional k U₀]
  [FiniteDimensional k U₁]

/-- **Every class of `A` extends along a cut.** If `Hom(A, B) = 0`, for every cocycle `α` of `A`
there is a cocycle `θ` of `N` with `θ i = i α`. The cochain `i α r` fails to be a cocycle by
`i c p` for some `c`; since `d₁₂(B, A)` is onto, `c` is a differential `d η`, and
`θ = i α r - i η p` is a cocycle. -/
theorem exists_cocycle_map₁_eq (hAB : Hom A B = ⊥)
    {α : (ι → V₀ →ₗ[k] V₁) × (ι → V₁ →ₗ[k] V₀)} (hα : α ∈ cocycles₁ A A) :
    ∃ θ ∈ cocycles₁ N N, map₁ E.φ (LinearMap.id, LinearMap.id) θ =
      map₁ (LinearMap.id, LinearMap.id) E.φ α := by
  set θ₀ := map₁ E.r E.φ α
  set D := d₁₂ N N θ₀
  have hθ₀ : map₁ E.φ (LinearMap.id, LinearMap.id) θ₀ =
      map₁ (LinearMap.id, LinearMap.id) E.φ α := by
    refine Prod.ext (funext fun i ↦ LinearMap.ext fun x ↦ ?_)
      (funext fun i ↦ LinearMap.ext fun x ↦ ?_) <;> simp [θ₀]
  have hDφ : map₀ E.φ (LinearMap.id, LinearMap.id) D = 0 := by
    rw [← d₁₂_map₁ E.φ_mem (id_mem_Hom N), hθ₀, d₁₂_map₁ (id_mem_Hom A) E.φ_mem,
      mem_cocycles₁.mp hα, map_zero]
  have hψD : map₀ (LinearMap.id, LinearMap.id) E.ψ D = 0 := by
    rw [← d₁₂_map₁ (id_mem_Hom N) E.ψ_mem]
    have : map₁ (LinearMap.id, LinearMap.id) E.ψ θ₀ = 0 := by
      refine Prod.ext (funext fun i ↦ LinearMap.ext fun x ↦ ?_)
        (funext fun i ↦ LinearMap.ext fun x ↦ ?_) <;> simp [θ₀]
    rw [this, map_zero]
  obtain ⟨η, hη⟩ : ∃ η, d₁₂ B A η = -map₀ E.s E.r D :=
    LinearMap.range_eq_top.mp (range_d₁₂_eq_top hAB) _
  have hD₀ : ∀ x, D.1 (E.φ.1 x) = 0 := fun x ↦ by
    simpa using LinearMap.congr_fun (congrArg Prod.fst hDφ) x
  have hD₁ : ∀ x, D.2 (E.φ.2 x) = 0 := fun x ↦ by
    simpa using LinearMap.congr_fun (congrArg Prod.snd hDφ) x
  have hψD₀ : ∀ x, E.ψ.1 (D.1 x) = 0 := fun x ↦ by
    simpa using LinearMap.congr_fun (congrArg Prod.fst hψD) x
  have hψD₁ : ∀ x, E.ψ.2 (D.2 x) = 0 := fun x ↦ by
    simpa using LinearMap.congr_fun (congrArg Prod.snd hψD) x
  refine ⟨θ₀ + map₁ E.ψ E.φ η, ?_, ?_⟩
  · rw [mem_cocycles₁, map_add, d₁₂_map₁ E.ψ_mem E.φ_mem, hη, map_neg, add_neg_eq_zero]
    refine Prod.ext (LinearMap.ext fun x ↦ ?_) (LinearMap.ext fun x ↦ ?_)
    · have e₁ := E.φ_r_add_s_ψ₀ x
      have e₂ := E.φ_r_add_s_ψ₀ (D.1 (E.s.1 (E.ψ.1 x)))
      rw [hψD₀, map_zero, add_zero] at e₂
      simp only [map₀_apply, LinearMap.comp_apply]
      conv_lhs => rw [← e₁]
      rw [map_add, hD₀, zero_add, e₂]
    · have e₁ := E.φ_r_add_s_ψ₁ x
      have e₂ := E.φ_r_add_s_ψ₁ (D.2 (E.s.2 (E.ψ.2 x)))
      rw [hψD₁, map_zero, add_zero] at e₂
      simp only [map₀_apply, LinearMap.comp_apply]
      conv_lhs => rw [← e₁]
      rw [map_add, hD₁, zero_add, e₂]
  · rw [map_add, hθ₀, add_eq_left]
    refine Prod.ext (funext fun i ↦ LinearMap.ext fun x ↦ ?_)
      (funext fun i ↦ LinearMap.ext fun x ↦ ?_) <;> simp

end Lift

/-! ### The types of a cut -/

section Types

variable [FiniteDimensional k V₀] [FiniteDimensional k V₁] [FiniteDimensional k W₀]
  [FiniteDimensional k W₁] [FiniteDimensional k U₀] [FiniteDimensional k U₁]

/-- **A cut with `e(N) = e(A) + e(B)` and rigid `A`.** Every class of `N` restricts to zero on
`A`: `θ i` is a coboundary for every cocycle `θ` of `N`. (Here `κ = 0`, so `τ = 0` by duality,
so `θ i = i α` up to a coboundary, and `α` is a coboundary since `A` is rigid.) -/
theorem map₁_φ_mem_coboundaries₁ (hA : A.IsPreprojective) (hN : N.IsPreprojective)
    (hB : B.IsPreprojective) (hAB : Hom A B = ⊥) (hrig : selfExtDim A = 0)
    (he : selfExtDim N = selfExtDim A + selfExtDim B)
    {θ : (ι → W₀ →ₗ[k] W₁) × (ι → W₁ →ₗ[k] W₀)} (hθ : θ ∈ cocycles₁ N N) :
    map₁ E.φ (LinearMap.id, LinearMap.id) θ ∈ coboundaries₁ A N := by
  have hτ := E.map₁_mem_coboundaries₁_of_forall ((E.selfExtDim_eq_add_iff hA hN hB hAB).mp he) hθ
  have hv := map₁_mem_cocycles₁ E.φ_mem (id_mem_Hom N) hθ
  obtain ⟨α, hα, hsub⟩ := E.exists_sub_mem_coboundaries₁ hA hN hv (by
    convert hτ using 1
    refine Prod.ext (funext fun i ↦ LinearMap.ext fun x ↦ ?_)
      (funext fun i ↦ LinearMap.ext fun x ↦ ?_) <;> rfl)
  have hαB : α ∈ coboundaries₁ A A :=
    (subsingleton_Ext1_iff A A).mp ((finrank_eq_zero_iff_of_free k _).mp hrig) hα
  have := add_mem hsub (map₁_mem_coboundaries₁ (id_mem_Hom A) E.φ_mem hαB)
  rwa [sub_add_cancel] at this

/-- **A cut with `e(N) ≠ e(A) + e(B)`.** Some class of `N` does not vanish under `τ`: there is a
cocycle `θ` of `N` with `p θ i` not a coboundary. (Otherwise `τ = 0`, so `κ = 0` by duality, and
Mukai's equality has no defect.) -/
theorem exists_not_mem_coboundaries₁ (hA : A.IsPreprojective) (hN : N.IsPreprojective)
    (hB : B.IsPreprojective) (hAB : Hom A B = ⊥)
    (he : selfExtDim N ≠ selfExtDim A + selfExtDim B) :
    ∃ θ ∈ cocycles₁ N N, map₁ E.φ E.ψ θ ∉ coboundaries₁ A B := by
  by_contra h
  push Not at h
  exact he ((E.selfExtDim_eq_add_iff hA hN hB hAB).mpr fun v hv ↦
    E.map₁_mem_coboundaries₁_of_forall' h hv)

end Types

/-! ### Dévissage of `Hom` -/

section Devissage

variable {T₀ T₁ : Type*} [AddCommGroup T₀] [Module k T₀] [AddCommGroup T₁] [Module k T₁]
  {X : DoubledRep k ι T₀ T₁}

omit [Fintype ι] in
include E in
/-- `Hom(X, N) = 0` when `Hom(X, A) = 0` and `Hom(X, B) = 0`. -/
theorem Hom_eq_bot_of_target (hXA : Hom X A = ⊥) (hXB : Hom X B = ⊥) : Hom X N = ⊥ := by
  refine (Submodule.eq_bot_iff _).mpr fun f hf ↦ ?_
  have hψf : (E.ψ.1 ∘ₗ f.1, E.ψ.2 ∘ₗ f.2) = 0 := by
    have := comp_mem_Hom hf E.ψ_mem
    rwa [hXB, Submodule.mem_bot] at this
  have h₀ : ∀ x, E.ψ.1 (f.1 x) = 0 := fun x ↦ LinearMap.congr_fun (congrArg Prod.fst hψf) x
  have h₁ : ∀ x, E.ψ.2 (f.2 x) = 0 := fun x ↦ LinearMap.congr_fun (congrArg Prod.snd hψf) x
  have hf₀ : ∀ x, E.φ.1 (E.r.1 (f.1 x)) = f.1 x := fun x ↦ by
    simpa [h₀ x] using E.φ_r_add_s_ψ₀ (f.1 x)
  have hf₁ : ∀ x, E.φ.2 (E.r.2 (f.2 x)) = f.2 x := fun x ↦ by
    simpa [h₁ x] using E.φ_r_add_s_ψ₁ (f.2 x)
  have hrf : (E.r.1 ∘ₗ f.1, E.r.2 ∘ₗ f.2) ∈ Hom X A := fun i ↦ by
    refine ⟨LinearMap.ext fun x ↦ ?_, LinearMap.ext fun x ↦ ?_⟩
    · have := LinearMap.congr_fun ((hf i).1) x
      simp only [LinearMap.comp_apply] at this ⊢
      rw [this]
      conv_lhs => rw [← hf₀ x]
      rw [A_φ, r_φ₁]
    · have := LinearMap.congr_fun ((hf i).2) x
      simp only [LinearMap.comp_apply] at this ⊢
      rw [this]
      conv_lhs => rw [← hf₁ x]
      rw [B_φ, r_φ₀]
  rw [hXA, Submodule.mem_bot] at hrf
  refine Prod.ext (LinearMap.ext fun x ↦ ?_) (LinearMap.ext fun x ↦ ?_)
  · rw [← hf₀ x]
    simpa using congrArg E.φ.1 (LinearMap.congr_fun (congrArg Prod.fst hrf) x)
  · rw [← hf₁ x]
    simpa using congrArg E.φ.2 (LinearMap.congr_fun (congrArg Prod.snd hrf) x)

omit [Fintype ι] in
include E in
/-- `Hom(N, X) = 0` when `Hom(A, X) = 0` and `Hom(B, X) = 0`. -/
theorem Hom_eq_bot_of_source (hAX : Hom A X = ⊥) (hBX : Hom B X = ⊥) : Hom N X = ⊥ := by
  refine (Submodule.eq_bot_iff _).mpr fun f hf ↦ ?_
  have hfφ : (f.1 ∘ₗ E.φ.1, f.2 ∘ₗ E.φ.2) = 0 := by
    have := comp_mem_Hom E.φ_mem hf
    rwa [hAX, Submodule.mem_bot] at this
  have h₀ : ∀ x, f.1 (E.φ.1 x) = 0 := fun x ↦ LinearMap.congr_fun (congrArg Prod.fst hfφ) x
  have h₁ : ∀ x, f.2 (E.φ.2 x) = 0 := fun x ↦ LinearMap.congr_fun (congrArg Prod.snd hfφ) x
  have hf₀ : ∀ y, f.1 y = f.1 (E.s.1 (E.ψ.1 y)) := fun y ↦ by
    conv_lhs => rw [← E.φ_r_add_s_ψ₀ y]
    rw [map_add, h₀, zero_add]
  have hf₁ : ∀ y, f.2 y = f.2 (E.s.2 (E.ψ.2 y)) := fun y ↦ by
    conv_lhs => rw [← E.φ_r_add_s_ψ₁ y]
    rw [map_add, h₁, zero_add]
  have hfs : (f.1 ∘ₗ E.s.1, f.2 ∘ₗ E.s.2) ∈ Hom B X := fun i ↦ by
    refine ⟨LinearMap.ext fun z ↦ ?_, LinearMap.ext fun z ↦ ?_⟩
    · have := LinearMap.congr_fun ((hf i).1) (E.s.1 z)
      simp only [LinearMap.comp_apply] at this ⊢
      rw [← this, hf₁ (N.A i (E.s.1 z)), ψ_A, ψ_s₀]
    · have := LinearMap.congr_fun ((hf i).2) (E.s.2 z)
      simp only [LinearMap.comp_apply] at this ⊢
      rw [← this, hf₀ (N.B i (E.s.2 z)), ψ_B, ψ_s₁]
  rw [hBX, Submodule.mem_bot] at hfs
  refine Prod.ext (LinearMap.ext fun y ↦ ?_) (LinearMap.ext fun y ↦ ?_)
  · rw [hf₀ y]
    exact LinearMap.congr_fun (congrArg Prod.fst hfs) _
  · rw [hf₁ y]
    exact LinearMap.congr_fun (congrArg Prod.snd hfs) _

end Devissage

end ShortExact

/-! ### The short exact sequence of three subrepresentations -/

section Subquotient

variable {M : DoubledRep k ι V₀ V₁} {P Q R : M.subreps}

/-- The map `Q / P → R / P` induced by `Q ≤ R`. -/
def subquotientInclusion (hQR : Q ≤ R) :
    (((Q : Submodule k V₀ × Submodule k V₁).1 ⧸ (M.subrepOf P Q).1.1) →ₗ[k]
        ((R : Submodule k V₀ × Submodule k V₁).1 ⧸ (M.subrepOf P R).1.1)) ×
      (((Q : Submodule k V₀ × Submodule k V₁).2 ⧸ (M.subrepOf P Q).1.2) →ₗ[k]
        ((R : Submodule k V₀ × Submodule k V₁).2 ⧸ (M.subrepOf P R).1.2)) :=
  (Submodule.mapQ _ _ (Submodule.inclusion hQR.1) fun _ hx ↦ hx,
    Submodule.mapQ _ _ (Submodule.inclusion hQR.2) fun _ hx ↦ hx)

/-- The map `R / P → R / Q` induced by `P ≤ Q`. -/
def subquotientProjection (hPQ : P ≤ Q) :
    (((R : Submodule k V₀ × Submodule k V₁).1 ⧸ (M.subrepOf P R).1.1) →ₗ[k]
        ((R : Submodule k V₀ × Submodule k V₁).1 ⧸ (M.subrepOf Q R).1.1)) ×
      (((R : Submodule k V₀ × Submodule k V₁).2 ⧸ (M.subrepOf P R).1.2) →ₗ[k]
        ((R : Submodule k V₀ × Submodule k V₁).2 ⧸ (M.subrepOf Q R).1.2)) :=
  (Submodule.mapQ _ _ LinearMap.id fun _ hx ↦ hPQ.1 hx,
    Submodule.mapQ _ _ LinearMap.id fun _ hx ↦ hPQ.2 hx)

lemma subquotientInclusion_mem_Hom (hQR : Q ≤ R) :
    subquotientInclusion (P := P) hQR ∈ Hom (M.subquotient P Q) (M.subquotient P R) := fun i ↦
  ⟨LinearMap.ext fun x ↦ by induction x using Submodule.Quotient.induction_on with | H x => rfl,
    LinearMap.ext fun x ↦ by induction x using Submodule.Quotient.induction_on with | H x => rfl⟩

lemma subquotientProjection_mem_Hom (hPQ : P ≤ Q) :
    subquotientProjection (R := R) hPQ ∈ Hom (M.subquotient P R) (M.subquotient Q R) := fun i ↦
  ⟨LinearMap.ext fun x ↦ by induction x using Submodule.Quotient.induction_on with | H x => rfl,
    LinearMap.ext fun x ↦ by induction x using Submodule.Quotient.induction_on with | H x => rfl⟩

/-- The inclusions of subquotients compose. -/
lemma subquotientInclusion_comp {T : M.subreps} (hQR : Q ≤ R) (hRT : R ≤ T) :
    ((subquotientInclusion (P := P) hRT).1 ∘ₗ (subquotientInclusion hQR).1,
        (subquotientInclusion (P := P) hRT).2 ∘ₗ (subquotientInclusion hQR).2) =
      subquotientInclusion (hQR.trans hRT) :=
  Prod.ext (LinearMap.ext fun x ↦ by
      induction x using Submodule.Quotient.induction_on with | H x => rfl)
    (LinearMap.ext fun x ↦ by
      induction x using Submodule.Quotient.induction_on with | H x => rfl)

private lemma subquotient_exact {V : Type*} [AddCommGroup V] [Module k V]
    {p q r : Submodule k V} (hpq : p ≤ q) (hqr : q ≤ r) :
    Function.Injective (Submodule.mapQ (p.comap q.subtype) (p.comap r.subtype)
        (Submodule.inclusion hqr) fun _ hx ↦ hx) ∧
      Function.Surjective (Submodule.mapQ (p.comap r.subtype) (q.comap r.subtype)
        LinearMap.id fun _ hx ↦ hpq hx) ∧
      ∀ y, Submodule.mapQ (p.comap r.subtype) (q.comap r.subtype) LinearMap.id
          (fun _ hx ↦ hpq hx) y = 0 ↔
        ∃ x, Submodule.mapQ (p.comap q.subtype) (p.comap r.subtype) (Submodule.inclusion hqr)
          (fun _ hx ↦ hx) x = y := by
  refine ⟨?_, ?_, ?_⟩
  · rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro x hx
    induction x using Submodule.Quotient.induction_on with
    | H x =>
      change Submodule.Quotient.mk (Submodule.inclusion hqr x) = 0 at hx
      rw [Submodule.Quotient.mk_eq_zero] at hx
      exact (Submodule.Quotient.mk_eq_zero _).mpr hx
  · intro z
    induction z using Submodule.Quotient.induction_on with
    | H z => exact ⟨Submodule.Quotient.mk z, rfl⟩
  · intro y
    induction y using Submodule.Quotient.induction_on with
    | H y =>
      rw [Submodule.mapQ_apply, Submodule.Quotient.mk_eq_zero]
      constructor
      · intro hy
        exact ⟨Submodule.Quotient.mk ⟨y, hy⟩, rfl⟩
      · rintro ⟨x, hx⟩
        induction x using Submodule.Quotient.induction_on with
        | H x =>
          change Submodule.Quotient.mk (Submodule.inclusion hqr x) = Submodule.Quotient.mk y at hx
          rw [Submodule.Quotient.eq] at hx
          have hx' : ((Submodule.inclusion hqr x - y : r) : V) ∈ p := hx
          have : ((y : r) : V) = (x : V) - ((Submodule.inclusion hqr x - y : r) : V) := by
            simp
          change ((y : r) : V) ∈ q
          rw [this]
          exact sub_mem x.2 (hpq hx')

/-- **The short exact sequence `0 → Q/P → R/P → R/Q → 0`** of subquotients, for subrepresentations
`P ≤ Q ≤ R`. -/
noncomputable def subquotientShortExact (hPQ : P ≤ Q) (hQR : Q ≤ R) :
    ShortExact (M.subquotient P Q) (M.subquotient P R) (M.subquotient Q R) :=
  have h₀ := subquotient_exact (V := V₀) hPQ.1 hQR.1
  have h₁ := subquotient_exact (V := V₁) hPQ.2 hQR.2
  .ofExact (subquotientInclusion hQR) (subquotientProjection hPQ)
    (subquotientInclusion_mem_Hom hQR) (subquotientProjection_mem_Hom hPQ) h₀.1 h₁.1 h₀.2.1
    h₁.2.1 h₀.2.2 h₁.2.2

@[simp]
lemma subquotientShortExact_φ (hPQ : P ≤ Q) (hQR : Q ≤ R) :
    (subquotientShortExact hPQ hQR).φ = subquotientInclusion hQR := rfl

end Subquotient

end Quiver.Kronecker.DoubledRep
