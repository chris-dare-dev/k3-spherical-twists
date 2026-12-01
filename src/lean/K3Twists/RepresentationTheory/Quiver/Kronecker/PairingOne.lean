/-
Copyright (c) 2026 Chris Dare. All rights reserved.
Released under the MIT license.
-/
import K3Twists.RepresentationTheory.Quiver.Kronecker.Budget

/-!
# Pairing one: every representation is a sum of four, and `e = 2ab`

At a wall between two spherical objects `S` and `T` with `dim Ext¹(S, T) = 1` the wall category
is the category of modules over the preprojective algebra of the quiver with one arrow `x` from
vertex `0` (for `S`) to vertex `1` (for `T`) and one arrow `x*` back, with `x* x = 0` and
`x x* = 0`. Every such module is a direct sum of copies of four: the simples `S` and `T`, and the
two modules of length two, one with `x` an isomorphism `k → k` (socle `T`, top `S`) and one with
`x*` an isomorphism (socle `S`, top `T`). Write `S^a ⊕ T^b ⊕ P^c ⊕ Q^d` for the sum with `c`
copies of the first and `d` of the second. This file proves the decomposition, computes the
endomorphisms, and gives the dimension of the self-extensions:

  `e(S^a ⊕ T^b ⊕ P^c ⊕ Q^d) = 2ab`.

So such a module is rigid exactly when `ab = 0` and semirigid exactly when `a = b = 1`; a
semirigid module is `S ⊕ T ⊕ P^c ⊕ Q^d`, the split kind with the two summands `S` and `T` that
carry its one extension.

## Main definitions

* `DoubledRep.pairingOne k ι S T P Q`: the representation on `S × P × Q` (vertex `0`) and
  `T × P × Q` (vertex `1`) with `A (s, p, q) = (0, p, 0)` and `B (t, p, q) = (0, 0, q)`: the sum
  `S^a ⊕ T^b ⊕ P^c ⊕ Q^d` with `a, b, c, d` the dimensions of `S, T, P, Q`, written without
  choosing bases.

## Main results

* `DoubledRep.pairingOne_isPreprojective`: the relations hold.
* `DoubledRep.homEquivBlocks`, `DoubledRep.finrank_Hom_pairingOne`: an endomorphism is given by
  ten free blocks, so
  `dim End = a² + b² + c² + d² + ac + ad + bc + bd + 2cd` for `a, b, c, d` the dimensions of
  `S, T, P, Q`.
* `DoubledRep.selfExtDim_pairingOne`: **`e = 2ab`**, from Riemann–Roch (`selfExtDim_eq`) with
  `q(x) = x₀² + x₁² - x₀ x₁`.
* `DoubledRep.nonempty_iso_pairingOne`: **the decomposition.** With one arrow each way, every
  finite-dimensional representation with the relations is isomorphic to `pairingOne` on
  `k^a, k^b, k^c, k^d` with `c = rk A`, `d = rk B`, `a = dim V₀ - c - d`, `b = dim V₁ - c - d`.
  The proof chooses complements of `ker A` in `V₀` and of `ker B` in `V₁`, and of `im B` in
  `ker A` and of `im A` in `ker B`.
* `DoubledRep.selfExtDim_eq_of_unique`, `DoubledRep.selfExtDim_eq_zero_iff_of_unique`,
  `DoubledRep.selfExtDim_eq_two_iff_of_unique`: `e = 2ab` for every such representation, so it
  is rigid iff `ab = 0` and semirigid iff `a = b = 1`.

## Not formalized here

The HN filtrations of `S^a ⊕ T^b ⊕ P^c ⊕ Q^d` on the two sides of the wall, with three
factors on each side, and the list of a semirigid layer on the far side are not stated here.

## Tags

preprojective algebra, Kronecker quiver, pairing one, normal form, semirigid
-/

namespace Quiver.Kronecker.DoubledRep

open Module

section NormalForm

variable (k ι : Type*) [Field k]
  (S T P Q : Type*) [AddCommGroup S] [Module k S] [AddCommGroup T] [Module k T]
  [AddCommGroup P] [Module k P] [AddCommGroup Q] [Module k Q]

/-- The arrow `A (s, p, q) = (0, p, 0)` of the normal form. -/
def pairingOneA : S × P × Q →ₗ[k] T × P × Q where
  toFun x := (0, x.2.1, 0)
  map_add' x y := by simp
  map_smul' c x := by simp

/-- The arrow `B (t, p, q) = (0, 0, q)` of the normal form. -/
def pairingOneB : T × P × Q →ₗ[k] S × P × Q where
  toFun y := (0, 0, y.2.2)
  map_add' x y := by simp
  map_smul' c x := by simp

/-- **The normal form at pairing one**: `S^a ⊕ T^b ⊕ P^c ⊕ Q^d` on `S × P × Q`, `T × P × Q`,
with `A (s, p, q) = (0, p, 0)` and `B (t, p, q) = (0, 0, q)`. Every arrow is the same map; the
representation is meant for `ι` with one element. -/
def pairingOne : DoubledRep k ι (S × P × Q) (T × P × Q) where
  A _ := pairingOneA k S T P Q
  B _ := pairingOneB k S T P Q

variable {k ι S T P Q}

@[simp]
lemma pairingOne_A_apply (i : ι) (x : S × P × Q) :
    (pairingOne k ι S T P Q).A i x = (0, x.2.1, 0) := rfl

@[simp]
lemma pairingOne_B_apply (i : ι) (y : T × P × Q) :
    (pairingOne k ι S T P Q).B i y = (0, 0, y.2.2) := rfl

/-- The relations `B A = 0` and `A B = 0` hold in the normal form. -/
theorem pairingOne_isPreprojective [Fintype ι] : (pairingOne k ι S T P Q).IsPreprojective := by
  refine ⟨Finset.sum_eq_zero fun _ _ ↦ ?_, Finset.sum_eq_zero fun _ _ ↦ ?_⟩ <;>
    ext <;> simp

end NormalForm

/-! ### Endomorphisms of the normal form -/

section Endomorphisms

variable {k ι : Type*} [Field k]
  {S T P Q : Type*} [AddCommGroup S] [Module k S] [AddCommGroup T] [Module k T]
  [AddCommGroup P] [Module k P] [AddCommGroup Q] [Module k Q]

variable (k S T P Q) in
/-- The ten free blocks of an endomorphism of the normal form: at vertex `0` the blocks
`S → S`, `P → S`, `P → P`, `S → Q`, `P → Q`, `Q → Q`, and at vertex `1` the blocks `T → T`,
`Q → T`, `T → P`, `Q → P`. -/
abbrev Blocks :=
  (S →ₗ[k] S) × (P →ₗ[k] S) × (P →ₗ[k] P) × (S →ₗ[k] Q) × (P →ₗ[k] Q) × (Q →ₗ[k] Q) ×
    (T →ₗ[k] T) × (Q →ₗ[k] T) × (T →ₗ[k] P) × (Q →ₗ[k] P)

/-- The endomorphism at vertex `0` assembled from blocks. -/
def blocksMap₀ (b : Blocks k S T P Q) : S × P × Q →ₗ[k] S × P × Q where
  toFun x := (b.1 x.1 + b.2.1 x.2.1, b.2.2.1 x.2.1,
    b.2.2.2.1 x.1 + b.2.2.2.2.1 x.2.1 + b.2.2.2.2.2.1 x.2.2)
  map_add' x y := by
    ext <;> simp <;> abel
  map_smul' c x := by simp

/-- The endomorphism at vertex `1` assembled from blocks; its `P → P` and `Q → Q` blocks are
those at vertex `0`. -/
def blocksMap₁ (b : Blocks k S T P Q) : T × P × Q →ₗ[k] T × P × Q where
  toFun y := (b.2.2.2.2.2.2.1 y.1 + b.2.2.2.2.2.2.2.1 y.2.2,
    b.2.2.2.2.2.2.2.2.1 y.1 + b.2.2.1 y.2.1 + b.2.2.2.2.2.2.2.2.2 y.2.2, b.2.2.2.2.2.1 y.2.2)
  map_add' x y := by
    ext <;> simp <;> abel
  map_smul' c x := by simp

/-- An element of `S × P × Q` is the sum of its three components. -/
private lemma eq_add₃ {A B C : Type*} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
    (x : A × B × C) : x = (x.1, 0, 0) + (0, x.2.1, 0) + (0, 0, x.2.2) := by
  ext <;> simp

theorem blocks_mem_Hom (b : Blocks k S T P Q) :
    (blocksMap₀ b, blocksMap₁ b) ∈ Hom (pairingOne k ι S T P Q) (pairingOne k ι S T P Q) := by
  intro i
  refine ⟨LinearMap.ext fun x ↦ ?_, LinearMap.ext fun y ↦ ?_⟩ <;>
    simp [blocksMap₀, blocksMap₁]

variable [Nonempty ι]

/-- The equations of an endomorphism `(h₀, h₁)` of the normal form, read on the components:
the blocks `S → P`, `Q → P`, `Q → S` of `h₀` and `P → T`, `T → Q`, `P → Q` of `h₁` vanish, and
the `P → P` and `Q → Q` blocks of `h₀` and `h₁` agree. -/
private lemma hom_components {h : (S × P × Q →ₗ[k] S × P × Q) × (T × P × Q →ₗ[k] T × P × Q)}
    (hh : h ∈ Hom (pairingOne k ι S T P Q) (pairingOne k ι S T P Q)) :
    (∀ s, (h.1 (s, 0, 0)).2.1 = 0) ∧ (∀ q, (h.1 (0, 0, q)).2.1 = 0) ∧
      (∀ q, (h.1 (0, 0, q)).1 = 0) ∧ (∀ p, (h.2 (0, p, 0)).1 = 0) ∧
      (∀ t, (h.2 (t, 0, 0)).2.2 = 0) ∧ (∀ p, (h.2 (0, p, 0)).2.2 = 0) ∧
      (∀ p, (h.2 (0, p, 0)).2.1 = (h.1 (0, p, 0)).2.1) ∧
      (∀ q, (h.1 (0, 0, q)).2.2 = (h.2 (0, 0, q)).2.2) := by
  obtain ⟨i⟩ := ‹Nonempty ι›
  have hA x := LinearMap.congr_fun (hh i).1 x
  have hB y := LinearMap.congr_fun (hh i).2 y
  simp only [LinearMap.comp_apply, pairingOne_A_apply, pairingOne_B_apply] at hA hB
  refine ⟨fun s ↦ ?_, fun q ↦ ?_, fun q ↦ ?_, fun p ↦ ?_, fun t ↦ ?_, fun p ↦ ?_, fun p ↦ ?_,
    fun q ↦ ?_⟩
  · simpa [Prod.mk_zero_zero] using (congrArg (fun z ↦ z.2.1) (hA (s, 0, 0))).symm
  · simpa [Prod.mk_zero_zero] using (congrArg (fun z ↦ z.2.1) (hA (0, 0, q))).symm
  · simpa [Prod.mk_zero_zero] using congrArg (fun z ↦ z.1) (hB (0, 0, q))
  · simpa [Prod.mk_zero_zero] using congrArg (fun z ↦ z.1) (hA (0, p, 0))
  · simpa [Prod.mk_zero_zero] using (congrArg (fun z ↦ z.2.2) (hB (t, 0, 0))).symm
  · simpa [Prod.mk_zero_zero] using congrArg (fun z ↦ z.2.2) (hA (0, p, 0))
  · simpa [Prod.mk_zero_zero] using congrArg (fun z ↦ z.2.1) (hA (0, p, 0))
  · simpa [Prod.mk_zero_zero] using congrArg (fun z ↦ z.2.2) (hB (0, 0, q))

/-- The blocks of an endomorphism: the composites of `h₀`, `h₁` with the inclusions of and the
projections to the summands. -/
def blocksOf (h : (S × P × Q →ₗ[k] S × P × Q) × (T × P × Q →ₗ[k] T × P × Q)) :
    Blocks k S T P Q :=
  (LinearMap.fst k S (P × Q) ∘ₗ h.1 ∘ₗ LinearMap.inl k S (P × Q),
    LinearMap.fst k S (P × Q) ∘ₗ h.1 ∘ₗ LinearMap.inr k S (P × Q) ∘ₗ LinearMap.inl k P Q,
    LinearMap.fst k P Q ∘ₗ LinearMap.snd k S (P × Q) ∘ₗ h.1 ∘ₗ LinearMap.inr k S (P × Q) ∘ₗ
      LinearMap.inl k P Q,
    LinearMap.snd k P Q ∘ₗ LinearMap.snd k S (P × Q) ∘ₗ h.1 ∘ₗ LinearMap.inl k S (P × Q),
    LinearMap.snd k P Q ∘ₗ LinearMap.snd k S (P × Q) ∘ₗ h.1 ∘ₗ LinearMap.inr k S (P × Q) ∘ₗ
      LinearMap.inl k P Q,
    LinearMap.snd k P Q ∘ₗ LinearMap.snd k S (P × Q) ∘ₗ h.1 ∘ₗ LinearMap.inr k S (P × Q) ∘ₗ
      LinearMap.inr k P Q,
    LinearMap.fst k T (P × Q) ∘ₗ h.2 ∘ₗ LinearMap.inl k T (P × Q),
    LinearMap.fst k T (P × Q) ∘ₗ h.2 ∘ₗ LinearMap.inr k T (P × Q) ∘ₗ LinearMap.inr k P Q,
    LinearMap.fst k P Q ∘ₗ LinearMap.snd k T (P × Q) ∘ₗ h.2 ∘ₗ LinearMap.inl k T (P × Q),
    LinearMap.fst k P Q ∘ₗ LinearMap.snd k T (P × Q) ∘ₗ h.2 ∘ₗ LinearMap.inr k T (P × Q) ∘ₗ
      LinearMap.inr k P Q)

variable (k ι S T P Q) in
/-- **The endomorphisms of the normal form are its blocks**: `End(pairingOne)` is linearly
equivalent to the ten free blocks. -/
noncomputable def homEquivBlocks :
    Hom (pairingOne k ι S T P Q) (pairingOne k ι S T P Q) ≃ₗ[k] Blocks k S T P Q where
  toFun h := blocksOf h.1
  map_add' h h' := by
    simp only [blocksOf, Submodule.coe_add, Prod.fst_add, Prod.snd_add, LinearMap.add_comp,
      LinearMap.comp_add, Prod.mk_add_mk]
  map_smul' c h := by
    simp only [blocksOf, Submodule.coe_smul, Prod.smul_fst, Prod.smul_snd, LinearMap.smul_comp,
      LinearMap.comp_smul, Prod.smul_mk, RingHom.id_apply]
  invFun b := ⟨(blocksMap₀ b, blocksMap₁ b), blocks_mem_Hom b⟩
  left_inv h := by
    obtain ⟨h, hh⟩ := h
    obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈⟩ := hom_components hh
    simp only [Prod.mk_zero_zero] at h₁ h₅
    refine Subtype.ext (Prod.ext (LinearMap.ext fun x ↦ ?_) (LinearMap.ext fun y ↦ ?_))
    · conv_rhs => rw [eq_add₃ x, map_add, map_add]
      ext <;> simp [blocksOf, blocksMap₀, h₁, h₂, h₃, Prod.mk_zero_zero]
    · conv_rhs => rw [eq_add₃ y, map_add, map_add]
      ext <;> simp [blocksOf, blocksMap₁, h₄, h₅, h₆, h₇, h₈, Prod.mk_zero_zero]
  right_inv b := by
    simp only [blocksOf]
    ext <;> simp [blocksMap₀, blocksMap₁]

variable [FiniteDimensional k S] [FiniteDimensional k T] [FiniteDimensional k P]
  [FiniteDimensional k Q]

/-- **The dimension of `End` of the normal form**:
`dim End = a² + b² + c² + d² + ac + ad + bc + bd + 2cd` for `a, b, c, d` the dimensions of
`S, T, P, Q`. -/
theorem finrank_Hom_pairingOne :
    finrank k (Hom (pairingOne k ι S T P Q) (pairingOne k ι S T P Q)) =
      finrank k S * finrank k S + finrank k P * finrank k S + finrank k P * finrank k P +
        finrank k S * finrank k Q + finrank k P * finrank k Q + finrank k Q * finrank k Q +
        finrank k T * finrank k T + finrank k Q * finrank k T + finrank k T * finrank k P +
        finrank k Q * finrank k P := by
  rw [(homEquivBlocks k ι S T P Q).finrank_eq]
  simp only [Module.finrank_prod, Module.finrank_linearMap]
  ring

/-- **`e = 2ab` at pairing one.** The normal form `S^a ⊕ T^b ⊕ P^c ⊕ Q^d` has
`dim Ext¹(M, M) = 2ab`, for `a = dim S` and `b = dim T`. -/
theorem selfExtDim_pairingOne [Fintype ι] (hι : Fintype.card ι = 1) :
    selfExtDim (pairingOne k ι S T P Q) = 2 * finrank k S * finrank k T := by
  have h := selfExtDim_eq (pairingOne_isPreprojective (k := k) (ι := ι) (S := S) (T := T)
    (P := P) (Q := Q))
  rw [finrank_Hom_pairingOne, hι] at h
  simp only [Module.finrank_prod] at h
  push_cast at h
  have h' : (selfExtDim (pairingOne k ι S T P Q) : ℤ) = 2 * finrank k S * finrank k T := by
    rw [h]; ring
  exact_mod_cast h'

end Endomorphisms

/-! ### The decomposition -/

section Decomposition

variable {k : Type*} [Field k] {V : Type*} [AddCommGroup V] [Module k V] [FiniteDimensional k V]

/-- A complement of `U` inside `W ⊇ U`, parametrized by `k^m` with `m = dim W - dim U`: an
injective map `k^m → V` into `W` whose image meets `U` only in `0`. -/
private theorem exists_complement {U W : Submodule k V} (hUW : U ≤ W) {m : ℕ}
    (hm : m = finrank k W - finrank k U) :
    ∃ σ : (Fin m → k) →ₗ[k] V, Function.Injective σ ∧ (∀ x, σ x ∈ W) ∧
      ∀ x, σ x ∈ U → x = 0 := by
  obtain ⟨C, hC⟩ := Submodule.exists_isCompl (U.comap W.subtype)
  have hU : finrank k (U.comap W.subtype) = finrank k U := by
    rw [← Submodule.finrank_map_subtype_eq, Submodule.map_comap_subtype, inf_eq_right.2 hUW]
  have hCm : finrank k (Fin m → k) = finrank k C := by
    have := Submodule.finrank_add_eq_of_isCompl hC
    rw [Module.finrank_fin_fun, hm]
    omega
  let e := LinearEquiv.ofFinrankEq (Fin m → k) C hCm
  refine ⟨W.subtype ∘ₗ C.subtype ∘ₗ e.toLinearMap, ?_, fun x ↦ (C.subtype (e x)).2,
    fun x hx ↦ ?_⟩
  · exact W.injective_subtype.comp (C.injective_subtype.comp e.injective)
  · have h1 : (C.subtype (e x)) ∈ U.comap W.subtype := hx
    have h2 : (e x : W) ∈ U.comap W.subtype ⊓ C := ⟨h1, (e x).2⟩
    rw [hC.inf_eq_bot, Submodule.mem_bot] at h2
    exact e.injective (Subtype.ext (by simpa using h2))

variable {ι V₀ V₁ : Type*} [Unique ι] [AddCommGroup V₀] [Module k V₀] [AddCommGroup V₁]
  [Module k V₁] [FiniteDimensional k V₀] [FiniteDimensional k V₁]

/-- **The decomposition at pairing one.** With one arrow each way, a finite-dimensional
representation `M` with the relations `B A = 0`, `A B = 0` is isomorphic to the normal form
`S^a ⊕ T^b ⊕ P^c ⊕ Q^d`, with `c = rk A`, `d = rk B`, `a = dim V₀ - c - d` and
`b = dim V₁ - c - d`. -/
theorem nonempty_iso_pairingOne {M : DoubledRep k ι V₀ V₁} (hM : M.IsPreprojective) :
    Nonempty (Iso (pairingOne k ι
      (Fin (finrank k V₀ - finrank k (LinearMap.range (M.A default)) -
        finrank k (LinearMap.range (M.B default))) → k)
      (Fin (finrank k V₁ - finrank k (LinearMap.range (M.A default)) -
        finrank k (LinearMap.range (M.B default))) → k)
      (Fin (finrank k (LinearMap.range (M.A default))) → k)
      (Fin (finrank k (LinearMap.range (M.B default))) → k)) M) := by
  set A := M.A default
  set B := M.B default
  have hBA : B ∘ₗ A = 0 := by simpa using hM.1
  have hAB : A ∘ₗ B = 0 := by simpa using hM.2
  have hBA' x : B (A x) = 0 := LinearMap.congr_fun hBA x
  have hAB' y : A (B y) = 0 := LinearMap.congr_fun hAB y
  set c := finrank k (LinearMap.range A)
  set d := finrank k (LinearMap.range B)
  have hkA := LinearMap.finrank_range_add_finrank_ker A
  have hkB := LinearMap.finrank_range_add_finrank_ker B
  have hBle : LinearMap.range B ≤ LinearMap.ker A := by
    rintro _ ⟨y, rfl⟩; exact hAB' y
  have hAle : LinearMap.range A ≤ LinearMap.ker B := by
    rintro _ ⟨x, rfl⟩; exact hBA' x
  have hd0 := Submodule.finrank_mono hBle
  have hc1 := Submodule.finrank_mono hAle
  obtain ⟨σ, hσi, hσW, hσU⟩ := exists_complement hBle
    (m := finrank k V₀ - c - d) (by omega)
  obtain ⟨χ, hχi, -, hχU⟩ := exists_complement (le_top : LinearMap.ker A ≤ ⊤)
    (m := c) (by rw [finrank_top]; omega)
  obtain ⟨υ, hυi, -, hυU⟩ := exists_complement (le_top : LinearMap.ker B ≤ ⊤)
    (m := d) (by rw [finrank_top]; omega)
  obtain ⟨τ, hτi, hτW, hτU⟩ := exists_complement hAle
    (m := finrank k V₁ - c - d) (by omega)
  let φ₀ : (Fin (finrank k V₀ - c - d) → k) × (Fin c → k) × (Fin d → k) →ₗ[k] V₀ :=
    σ ∘ₗ LinearMap.fst _ _ _ + χ ∘ₗ LinearMap.fst _ _ _ ∘ₗ LinearMap.snd _ _ _ +
      B ∘ₗ υ ∘ₗ LinearMap.snd _ _ _ ∘ₗ LinearMap.snd _ _ _
  let φ₁ : (Fin (finrank k V₁ - c - d) → k) × (Fin c → k) × (Fin d → k) →ₗ[k] V₁ :=
    τ ∘ₗ LinearMap.fst _ _ _ + A ∘ₗ χ ∘ₗ LinearMap.fst _ _ _ ∘ₗ LinearMap.snd _ _ _ +
      υ ∘ₗ LinearMap.snd _ _ _ ∘ₗ LinearMap.snd _ _ _
  have hφ₀ x : φ₀ x = σ x.1 + χ x.2.1 + B (υ x.2.2) := rfl
  have hφ₁ y : φ₁ y = τ y.1 + A (χ y.2.1) + υ y.2.2 := rfl
  have hσA x : A (σ x) = 0 := hσW x
  have hτB x : B (τ x) = 0 := hτW x
  have inj₀ : Function.Injective φ₀ := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    rintro ⟨s, p, q⟩ hx
    rw [LinearMap.mem_ker, hφ₀] at hx
    have hp : p = 0 := by
      refine hχU p ?_
      have := congrArg A hx
      simpa [hσA, hAB'] using this
    subst hp
    simp only [map_zero, add_zero] at hx
    have hs : s = 0 := hσU s ⟨-υ q, by rw [map_neg, eq_neg_of_add_eq_zero_right hx, neg_neg]⟩
    subst hs
    simp only [map_zero, zero_add] at hx
    have hq : q = 0 := hυU q hx
    simp [hq]
  have inj₁ : Function.Injective φ₁ := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    rintro ⟨t, p, q⟩ hx
    rw [LinearMap.mem_ker, hφ₁] at hx
    have hq : q = 0 := by
      refine hυU q ?_
      have := congrArg B hx
      simpa [hτB, hBA'] using this
    subst hq
    simp only [map_zero, add_zero] at hx
    have ht : t = 0 := hτU t ⟨-χ p, by rw [map_neg, eq_neg_of_add_eq_zero_left hx]⟩
    subst ht
    simp only [map_zero, zero_add] at hx
    have hp : p = 0 := hχU p hx
    simp [hp]
  have hdim₀ : finrank k ((Fin (finrank k V₀ - c - d) → k) × (Fin c → k) × (Fin d → k)) =
      finrank k V₀ := by
    simp only [Module.finrank_prod, Module.finrank_fin_fun]; omega
  have hdim₁ : finrank k ((Fin (finrank k V₁ - c - d) → k) × (Fin c → k) × (Fin d → k)) =
      finrank k V₁ := by
    simp only [Module.finrank_prod, Module.finrank_fin_fun]; omega
  let e₀ := LinearEquiv.ofBijective φ₀
    ⟨inj₀, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim₀).1 inj₀⟩
  let e₁ := LinearEquiv.ofBijective φ₁
    ⟨inj₁, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim₁).1 inj₁⟩
  refine ⟨⟨e₀, e₁, fun i x ↦ ?_, fun i y ↦ ?_⟩⟩
  · rw [Subsingleton.elim i default]
    change φ₁ _ = A (φ₀ x)
    simp [hφ₀, hφ₁, hσA, hAB']
  · rw [Subsingleton.elim i default]
    change φ₀ _ = B (φ₁ y)
    simp [hφ₀, hφ₁, hτB, hBA']

/-- **`e = 2ab` for every representation at pairing one**: with `c = rk A`, `d = rk B`,
`a = dim V₀ - c - d` and `b = dim V₁ - c - d`, `dim Ext¹(M, M) = 2ab`. -/
theorem selfExtDim_eq_of_unique {M : DoubledRep k ι V₀ V₁} (hM : M.IsPreprojective) :
    selfExtDim M = 2 * (finrank k V₀ - finrank k (LinearMap.range (M.A default)) -
        finrank k (LinearMap.range (M.B default))) *
      (finrank k V₁ - finrank k (LinearMap.range (M.A default)) -
        finrank k (LinearMap.range (M.B default))) := by
  obtain ⟨u⟩ := nonempty_iso_pairingOne hM
  rw [← u.selfExtDim_eq, selfExtDim_pairingOne Fintype.card_unique, Module.finrank_fin_fun,
    Module.finrank_fin_fun]

/-- At pairing one a representation is **rigid** exactly when `a = 0` or `b = 0`. -/
theorem selfExtDim_eq_zero_iff_of_unique {M : DoubledRep k ι V₀ V₁} (hM : M.IsPreprojective) :
    selfExtDim M = 0 ↔
      finrank k V₀ - finrank k (LinearMap.range (M.A default)) -
          finrank k (LinearMap.range (M.B default)) = 0 ∨
        finrank k V₁ - finrank k (LinearMap.range (M.A default)) -
          finrank k (LinearMap.range (M.B default)) = 0 := by
  rw [selfExtDim_eq_of_unique hM, mul_assoc, Nat.mul_eq_zero, Nat.mul_eq_zero]
  simp

/-- At pairing one a representation is **semirigid** exactly when `a = b = 1`: it is
`S ⊕ T ⊕ P^c ⊕ Q^d`, a split layer whose one extension is between `S` and `T`. -/
theorem selfExtDim_eq_two_iff_of_unique {M : DoubledRep k ι V₀ V₁} (hM : M.IsPreprojective) :
    selfExtDim M = 2 ↔
      finrank k V₀ - finrank k (LinearMap.range (M.A default)) -
          finrank k (LinearMap.range (M.B default)) = 1 ∧
        finrank k V₁ - finrank k (LinearMap.range (M.A default)) -
          finrank k (LinearMap.range (M.B default)) = 1 := by
  rw [selfExtDim_eq_of_unique hM, mul_assoc]
  generalize finrank k V₀ - finrank k (LinearMap.range (M.A default)) -
    finrank k (LinearMap.range (M.B default)) = a
  generalize finrank k V₁ - finrank k (LinearMap.range (M.A default)) -
    finrank k (LinearMap.range (M.B default)) = b
  constructor
  · intro h
    have hab : a * b = 1 := by omega
    exact ⟨Nat.dvd_one.1 ⟨_, hab.symm⟩, Nat.dvd_one.1 ⟨_, (mul_comm _ _).trans hab |>.symm⟩⟩
  · rintro ⟨ha, hb⟩
    rw [ha, hb]
    rfl

end Decomposition

end Quiver.Kronecker.DoubledRep
