/-
Copyright (c) 2026 Chris Dare. All rights reserved.
Released under the MIT license.
-/
import K3Twists.LinearAlgebra.Lattice.Arithmetic.Orthogonal
import Mathlib.LinearAlgebra.Matrix.BilinearForm
import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
import Mathlib.LinearAlgebra.StdBasis

/-!
# Rational models of a lattice, and orthogonal complements of degenerate sublattices

`LinearAlgebra/Lattice/Arithmetic/Orthogonal.lean` states `N^⊥⊥ = N`, `N_κ = M_κ^⊥` and
`M_κ ≤ M'` for an abstract lattice `L` with a form `B`, when the sublattice involved is spanned by a
family with nonzero Gram determinant. This file removes that hypothesis, by ranks over `ℚ`.

## The bridge

A **rational model** of `(L, B)` (`IntegralLattice.RationalModel`) is an additive map `φ` of `L`
into a `ℚ`-vector space `V` whose image spans, with a `ℚ`-bilinear form on `V` restricting to
`B`. This is the model of `LinearAlgebra/Lattice/Arithmetic/Gluing.lean`, a lattice inside a
vector space, seen from the abstract lattice.

* `RationalModel.exists_zsmul_eq`: every vector of `span_ℚ φ(S)` has a nonzero integral multiple
  in `φ(S)`;
* `RationalModel.injective`, `RationalModel.nondegenerate`: if `B` is symmetric and nondegenerate
  on `L`, then `φ` is injective and the rational form is nondegenerate; `RationalModel.form_comm`:
  it is symmetric with `B`;
* `RationalModel.ofBasis`: a lattice with a finite basis has a rational model, by the Gram matrix
  on `ℚ^ι`.

## Degenerate sublattices

For `L` free of finite rank with `B` symmetric and nondegenerate on `L`, and no hypothesis on the
form restricted to the sublattice:

* `orthogonal_orthogonal_eq_of_isSaturated`: **`N^⊥⊥ = N` for every saturated `N`**. In the
  rational model `W^⊥⊥ = W` for `W = span_ℚ N` (Mathlib's `orthogonal_orthogonal`, by ranks), and
  a vector of `W^⊥` separating `x` from `W` has an integral multiple in `L`;
* `orthogonal_kahlerM_of_isSaturated`: **`N_κ = M_κ^⊥`**;
* `kahlerM_le_of_isSaturated`: **`M_κ ≤ M'` for every saturated `M'` whose real span contains
  `κ`**.
-/

namespace IntegralLattice

variable {L : Type*} [AddCommGroup L] (B : LinearMap.BilinForm ℤ L)

/-- A **rational model** of a lattice `(L, B)`: an additive map `φ : L → V` to a `ℚ`-vector space
whose image spans `V`, and a `ℚ`-bilinear form on `V` with `form (φ x) (φ y) = B x y`. -/
structure RationalModel (V : Type*) [AddCommGroup V] [Module ℚ V] where
  /-- The map of the lattice into the vector space. -/
  toHom : L →+ V
  /-- The rational form. -/
  form : LinearMap.BilinForm ℚ V
  /-- The rational form restricts to `B`. -/
  form_apply : ∀ x y, form (toHom x) (toHom y) = B x y
  /-- The image of the lattice spans. -/
  span_eq_top : Submodule.span ℚ (Set.range toHom) = ⊤

namespace RationalModel

variable {B} {V : Type*} [AddCommGroup V] [Module ℚ V] (M : RationalModel B V)

/-- **Clearing denominators.** Every vector of `span_ℚ φ(S)` has a nonzero integral multiple in
`φ(S)`. -/
theorem exists_zsmul_eq (S : AddSubgroup L) {v : V}
    (hv : v ∈ Submodule.span ℚ (M.toHom '' (S : Set L))) :
    ∃ m : ℤ, m ≠ 0 ∧ ∃ s ∈ S, M.toHom s = m • v := by
  induction hv using Submodule.span_induction with
  | mem v hv =>
    obtain ⟨s, hs, rfl⟩ := hv
    exact ⟨1, one_ne_zero, s, hs, by simp⟩
  | zero => exact ⟨1, one_ne_zero, 0, S.zero_mem, by simp⟩
  | add v w _ _ hv hw =>
    obtain ⟨m, hm, s, hs, hsv⟩ := hv
    obtain ⟨n, hn, t, ht, htw⟩ := hw
    refine ⟨m * n, mul_ne_zero hm hn, n • s + m • t, S.add_mem (S.zsmul_mem hs n)
      (S.zsmul_mem ht m), ?_⟩
    rw [map_add, map_zsmul, map_zsmul, hsv, htw, smul_add, smul_smul, smul_smul, mul_comm n m]
  | smul q v _ hv =>
    obtain ⟨m, hm, s, hs, hsv⟩ := hv
    refine ⟨q.den * m, mul_ne_zero (by exact_mod_cast q.den_ne_zero) hm, q.num • s,
      S.zsmul_mem hs _, ?_⟩
    rw [map_zsmul, hsv]
    simp only [← Int.cast_smul_eq_zsmul ℚ, smul_smul]
    congr 1
    push_cast
    rw [← Rat.mul_den_eq_num q]
    ring

/-- Every vector of `V` has a nonzero integral multiple in `φ(L)`. -/
theorem exists_zsmul_eq_toHom (v : V) : ∃ m : ℤ, m ≠ 0 ∧ ∃ x : L, M.toHom x = m • v := by
  have hv : v ∈ Submodule.span ℚ (M.toHom '' ((⊤ : AddSubgroup L) : Set L)) := by
    rw [AddSubgroup.coe_top, Set.image_univ, M.span_eq_top]
    exact Submodule.mem_top
  obtain ⟨m, hm, x, -, hx⟩ := M.exists_zsmul_eq ⊤ hv
  exact ⟨m, hm, x, hx⟩

omit M in
lemma eq_zero_of_zsmul_eq_zero {m : ℤ} (hm : m ≠ 0) {v : V} (h : m • v = 0) : v = 0 := by
  rw [← Int.cast_smul_eq_zsmul ℚ] at h
  exact (smul_eq_zero.mp h).resolve_left (by exact_mod_cast hm)

/-- **The rational form is symmetric** when `B` is. -/
theorem form_comm (hB : ∀ x y, B x y = B y x) (v w : V) : M.form v w = M.form w v := by
  obtain ⟨m, hm, x, hx⟩ := M.exists_zsmul_eq_toHom v
  obtain ⟨n, hn, y, hy⟩ := M.exists_zsmul_eq_toHom w
  have h : (B x y : ℚ) = B y x := by exact_mod_cast hB x y
  rw [← M.form_apply, ← M.form_apply, hx, hy, ← Int.cast_smul_eq_zsmul ℚ,
    ← Int.cast_smul_eq_zsmul ℚ] at h
  simp only [map_smul, LinearMap.smul_apply, smul_eq_mul] at h
  have hmn : (m : ℚ) * n ≠ 0 := mul_ne_zero (by exact_mod_cast hm) (by exact_mod_cast hn)
  exact mul_left_cancel₀ hmn (by linear_combination h)

/-- **`φ` is injective** when `B` is nondegenerate on `L`. -/
theorem injective (hnd : ∀ x, (∀ y, B x y = 0) → x = 0) : Function.Injective M.toHom := by
  intro a b hab
  rw [← sub_eq_zero]
  refine hnd _ fun y => ?_
  have : (B (a - b) y : ℚ) = 0 := by
    rw [← M.form_apply, map_sub, hab, sub_self, map_zero, LinearMap.zero_apply]
  exact_mod_cast this

/-- The rational form is separating on the left when `B` is nondegenerate on `L`. -/
theorem separatingLeft (hnd : ∀ x, (∀ y, B x y = 0) → x = 0) : M.form.SeparatingLeft := by
  intro v hv
  obtain ⟨m, hm, x, hx⟩ := M.exists_zsmul_eq_toHom v
  have hx0 : x = 0 := hnd x fun y => by
    have : (B x y : ℚ) = 0 := by
      rw [← M.form_apply, hx, ← Int.cast_smul_eq_zsmul ℚ, map_smul, LinearMap.smul_apply, hv,
        smul_zero]
    exact_mod_cast this
  rw [hx0, map_zero] at hx
  exact eq_zero_of_zsmul_eq_zero hm hx.symm

/-- **The rational form is nondegenerate** when `B` is symmetric and nondegenerate on `L`. -/
theorem nondegenerate (hB : ∀ x y, B x y = B y x) (hnd : ∀ x, (∀ y, B x y = 0) → x = 0) :
    M.form.Nondegenerate :=
  ⟨M.separatingLeft hnd, fun w hw => M.separatingLeft hnd w fun v => by
    rw [M.form_comm hB]; exact hw v⟩

include M in
/-- **`N^⊥⊥ = N` for a saturated `N`**, in a lattice with a rational model of finite dimension and
a symmetric nondegenerate form; no hypothesis on the form restricted to `N`. -/
theorem orthogonal_orthogonal_eq [FiniteDimensional ℚ V] (hB : ∀ x y, B x y = B y x)
    (hnd : ∀ x, (∀ y, B x y = 0) → x = 0) {N : Submodule ℤ L} (hsat : IsSaturated N) :
    B.orthogonal (B.orthogonal N) = N := by
  refine le_antisymm (fun x hx => ?_) fun x hx w hw => by rw [hB]; exact hw x hx
  by_contra hxN
  set W := Submodule.span ℚ (M.toHom '' (N : Set L))
  -- `φ x ∉ W`, by saturation
  have hxW : M.toHom x ∉ W := by
    intro hmem
    obtain ⟨m, hm, s, hs, hsx⟩ := M.exists_zsmul_eq N.toAddSubgroup hmem
    rw [← map_zsmul] at hsx
    exact hxN (hsat m x hm (M.injective hnd hsx ▸ hs))
  -- a vector of `W^⊥` that does not vanish on `φ x`
  have hrefl : M.form.IsRefl := fun v w h => by rw [M.form_comm hB]; exact h
  rw [← LinearMap.BilinForm.orthogonal_orthogonal (M.nondegenerate hB hnd) hrefl W] at hxW
  simp only [LinearMap.BilinForm.mem_orthogonal_iff, not_forall] at hxW
  obtain ⟨u, hu, hux⟩ := hxW
  obtain ⟨k, hk, y, hy⟩ := M.exists_zsmul_eq_toHom u
  -- its integral multiple `y` lies in `N^⊥` and pairs nontrivially with `x`
  have hyN : y ∈ B.orthogonal N := by
    intro n hn
    change B n y = 0
    have hq : (B n y : ℚ) = 0 := by
      have : M.form (M.toHom n) u = 0 := hu _ (Submodule.subset_span ⟨n, hn, rfl⟩)
      rw [← M.form_apply, hy, ← Int.cast_smul_eq_zsmul ℚ, map_smul, smul_eq_mul, this, mul_zero]
    exact_mod_cast hq
  apply hux
  have h : (B y x : ℚ) = 0 := by exact_mod_cast (hx y hyN : B y x = 0)
  rw [← M.form_apply, hy, ← Int.cast_smul_eq_zsmul ℚ, map_smul,
    LinearMap.smul_apply, smul_eq_mul] at h
  exact (mul_eq_zero.mp h).resolve_left (by exact_mod_cast hk)

/-- The map of a lattice with a finite basis to `ℚ^ι`, by coordinates. -/
noncomputable def coordHom {ι : Type*} (b : Module.Basis ι ℤ L) : L →+ (ι → ℚ) where
  toFun x i := (b.repr x i : ℚ)
  map_zero' := by ext; simp
  map_add' x y := by ext; simp

omit [Module ℚ V] in
variable (B) in
/-- `B(x, y) = ∑ xᵢ B(bᵢ, bⱼ) yⱼ` in a finite basis. -/
lemma apply_eq_sum_repr {ι : Type*} [Fintype ι] (b : Module.Basis ι ℤ L) (x y : L) :
    B x y = ∑ i, ∑ j, b.repr x i * B (b i) (b j) * b.repr y j := by
  conv_lhs => rw [← b.sum_repr x, ← b.sum_repr y]
  simp only [map_sum, LinearMap.sum_apply, map_zsmul, LinearMap.smul_apply,
    smul_eq_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

variable (B) in
/-- **A lattice with a finite basis has a rational model**: `ℚ^ι` with the Gram matrix of `B`. -/
noncomputable def ofBasis {ι : Type*} [Fintype ι] [DecidableEq ι] (b : Module.Basis ι ℤ L) :
    RationalModel B (ι → ℚ) where
  toHom := coordHom b
  form := Matrix.toBilin' (Matrix.of fun i j => (B (b i) (b j) : ℚ))
  form_apply x y := by
    rw [Matrix.toBilin'_apply, apply_eq_sum_repr B b x y]
    push_cast
    rfl
  span_eq_top := by
    refine eq_top_iff.mpr ((Pi.basisFun ℚ ι).span_eq ▸ Submodule.span_mono ?_)
    rintro _ ⟨i, rfl⟩
    refine ⟨b i, funext fun j => ?_⟩
    simp [coordHom, Pi.basisFun_apply, Finsupp.single_apply, Pi.single_apply, eq_comm]

end RationalModel

/-! ### Degenerate sublattices -/

/-- **`N^⊥⊥ = N` for every saturated `N`** in a lattice free of finite rank with a symmetric
nondegenerate form, with no hypothesis on the form restricted to `N`. -/
theorem orthogonal_orthogonal_eq_of_isSaturated [Module.Free ℤ L] [Module.Finite ℤ L]
    (hB : ∀ x y, B x y = B y x) (hnd : ∀ x, (∀ y, B x y = 0) → x = 0) {N : Submodule ℤ L}
    (hsat : IsSaturated N) : B.orthogonal (B.orthogonal N) = N := by
  classical
  exact (RationalModel.ofBasis B (Module.Free.chooseBasis ℤ L)).orthogonal_orthogonal_eq hB hnd
    hsat

variable {V : Type*} [AddCommGroup V] [Module ℝ V] {BV : LinearMap.BilinForm ℝ V} {ι : L →+ V}
  {κ : V}

/-- **`N_κ = M_κ^⊥`** in a lattice free of finite rank with a symmetric nondegenerate form, with no
hypothesis on the form restricted to `N_κ`. -/
theorem orthogonal_kahlerM_of_isSaturated [Module.Free ℤ L] [Module.Finite ℤ L]
    (hB : ∀ x y, B x y = B y x) (hnd : ∀ x, (∀ y, B x y = 0) → x = 0) :
    B.orthogonal (kahlerM B BV ι κ) = kahlerN BV ι κ :=
  orthogonal_orthogonal_eq_of_isSaturated B hB hnd isSaturated_kahlerN

/-- **`M_κ` is contained in every saturated `M'` whose real span contains `κ`**, in a lattice free
of finite rank with a symmetric nondegenerate form, with no hypothesis on the form restricted to
`M'`: `M'^⊥ ⊆ N_κ`, so `M_κ = N_κ^⊥ ⊆ M'^⊥⊥ = M'`. -/
theorem kahlerM_le_of_isSaturated [Module.Free ℤ L] [Module.Finite ℤ L]
    (hBV : ∀ x y, BV x y = BV y x) (hι : ∀ x y, BV (ι x) (ι y) = B x y)
    (hB : ∀ x y, B x y = B y x) (hnd : ∀ x, (∀ y, B x y = 0) → x = 0) {M' : Submodule ℤ L}
    (hsat : IsSaturated M') (hκ : κ ∈ Submodule.span ℝ (ι '' (M' : Set L))) :
    kahlerM B BV ι κ ≤ M' := by
  rw [← orthogonal_orthogonal_eq_of_isSaturated B hB hnd hsat]
  have hle : B.orthogonal M' ≤ kahlerN BV ι κ := by
    intro y hy
    rw [mem_kahlerN, hBV]
    refine Submodule.span_induction (p := fun z _ => BV (ι y) z = 0) ?_ ?_ ?_ ?_ hκ
    · rintro _ ⟨x, hx, rfl⟩
      rw [hι, hB]; exact_mod_cast hy x hx
    · simp
    · intro a b _ _ ha hb; rw [map_add, ha, hb, add_zero]
    · intro a b _ hb; rw [map_smul, hb, smul_zero]
  intro x hx w hw
  exact hx w (hle hw)

end IntegralLattice
