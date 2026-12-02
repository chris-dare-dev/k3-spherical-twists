/-
Copyright (c) 2026 Chris Dare. All rights reserved.
Released under the MIT license.
-/
import K3Twists.LinearAlgebra.Matrix.SpecialLinearGroup.DeckRepresentation
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.PresentedGroup
import Mathlib.Tactic.Group

/-!
# A free basis of the kernel in `ℤ/k * ℤ`

Let `G = ⟨x, y ∣ xᵏ⟩ ≅ ℤ/k * ℤ`, `χ : G → ℤ/k` with `x, y ↦ 1`, and
`T i = yⁱ x y^{-i-1}`. Then `T 0 T 1 ⋯ T (k - 1) = y^{-k}`, and for `k ≥ 1` the elements
`T 0, …, T (k - 1)` generate the kernel of `χ` (a Reidemeister–Schreier computation with the
transversal `1, y, …, y^{k-1}`, done by hand: every element of `G` is `κ yʲ` with `κ` in the
subgroup they generate).

For `k = 3` they generate it freely. With `x = Θ = L T_𝒪` and `y = L` this is the group of a
double plane modulo the shifts, `T i` is the twist along `L^{i+1}`, and the deck matrices give a
faithful representation: `N(x) = u N₀`, `N(y) = u` send `T i` to `u N(T_i) u⁻¹`, where `N` is the
faithful deck representation of the free group on three twists
(`DoublePlaneDeck.deckRep_injective`). Freeness for every `k ≥ 1`, in particular `k = 4`, is
`CyclicFreeProduct.kernelBasis_injective` in
`GroupTheory/PresentedGroup/CyclicFreeProductKernel.lean`.

## Main results

* `CyclicFreeProduct.prod_range_T`: `T 0 ⋯ T (k - 1) = y^{-k}`.
* `CyclicFreeProduct.range_kernelBasis`: the `T i`, `i < k`, generate `ker χ`.
* `CyclicFreeProduct.kernelBasis_injective_three`: for `k = 3` they are a free basis.
-/

open scoped MatrixGroups

/-- `⟨x, y ∣ xᵏ⟩ ≅ ℤ/k * ℤ`, with `x = of 0` and `y = of 1`. -/
abbrev CyclicFreeProduct (k : ℕ) :=
  PresentedGroup ({FreeGroup.of (0 : Fin 2) ^ k} : Set (FreeGroup (Fin 2)))

namespace CyclicFreeProduct

variable {k : ℕ}

/-- The generator of order dividing `k`. -/
def x : CyclicFreeProduct k := PresentedGroup.of 0

/-- The generator of infinite order. -/
def y : CyclicFreeProduct k := PresentedGroup.of 1

theorem x_pow : (x : CyclicFreeProduct k) ^ k = 1 := by
  have := PresentedGroup.one_of_mem (rels := ({FreeGroup.of (0 : Fin 2) ^ k} :
    Set (FreeGroup (Fin 2)))) (Set.mem_singleton _)
  rwa [map_pow] at this

/-- The homomorphism `x ↦ a`, `y ↦ b`, for `aᵏ = 1`. -/
def lift {G : Type*} [Group G] (a b : G) (h : a ^ k = 1) : CyclicFreeProduct k →* G :=
  PresentedGroup.toGroup (f := ![a, b]) (by
    rintro r rfl
    simpa using h)

@[simp] lemma lift_x {G : Type*} [Group G] (a b : G) (h : a ^ k = 1) : lift a b h x = a :=
  PresentedGroup.toGroup.of _

@[simp] lemma lift_y {G : Type*} [Group G] (a b : G) (h : a ^ k = 1) : lift a b h y = b :=
  PresentedGroup.toGroup.of _

/-- `χ : G → ℤ/k`, `x, y ↦ 1`. -/
def chi : CyclicFreeProduct k →* Multiplicative (ZMod k) :=
  lift (Multiplicative.ofAdd 1) (Multiplicative.ofAdd 1) (by
    rw [← ofAdd_nsmul, nsmul_eq_mul, mul_one, ZMod.natCast_self, ofAdd_zero])

/-- `T i = yⁱ x y^{-i-1}`. -/
def T (i : ℤ) : CyclicFreeProduct k := y ^ i * x * y ^ (-i - 1)

theorem chi_T (i : ℤ) : chi (T (k := k) i) = 1 := by
  simp only [T, map_mul, map_zpow, chi, lift_x, lift_y, ← ofAdd_zsmul, ← ofAdd_add]
  rw [← ofAdd_zero]
  congr 1
  simp only [zsmul_eq_mul, mul_one]
  push_cast; ring

theorem prod_range_T' (n : ℕ) :
    ((List.range n).map fun i : ℕ => T (k := k) i).prod = x ^ n * y ^ (-(n : ℤ)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.prod_append, ih, List.map_singleton,
      List.prod_singleton, T, pow_succ]
    push_cast
    rw [show -(n : ℤ) - 1 = -(n + 1 : ℤ) by ring]
    group

/-- `T 0 T 1 ⋯ T (k - 1) = y^{-k}`. -/
theorem prod_range_T : ((List.range k).map fun i : ℕ => T (k := k) i).prod = y ^ (-(k : ℤ)) := by
  rw [prod_range_T', x_pow, one_mul]

/-- The map from the free group on `k` letters sending the `i`-th letter to `T i`. -/
def kernelBasis (k : ℕ) : FreeGroup (Fin k) →* CyclicFreeProduct k :=
  FreeGroup.lift fun i => T (i : ℤ)

lemma T_add (i j : ℤ) : T (k := k) (i + j) = y ^ j * T i * y ^ (-j) := by
  simp only [T]
  rw [show -(i + j) - 1 = (-i - 1) + -j by ring, zpow_add, zpow_add]
  group

theorem range_kernelBasis_le : (kernelBasis k).range ≤ chi.ker :=
  FreeGroup.range_lift_le (by rintro _ ⟨i, rfl⟩; exact chi_T _)

lemma T_fin_mem (i : ℕ) (hi : i < k) : T (k := k) i ∈ (kernelBasis k).range :=
  ⟨FreeGroup.of ⟨i, hi⟩, FreeGroup.lift_apply_of⟩

lemma y_pow_mem : y ^ (k : ℤ) ∈ (kernelBasis k).range := by
  have h : y ^ (-(k : ℤ)) ∈ (kernelBasis k).range := by
    rw [← prod_range_T]
    refine (kernelBasis k).range.list_prod_mem fun g hg => ?_
    obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hg
    exact T_fin_mem i (List.mem_range.1 hi)
  simpa [zpow_neg] using inv_mem h

lemma T_mem (hk : 0 < k) (i : ℤ) : T (k := k) i ∈ (kernelBasis k).range := by
  have hk' : (0 : ℤ) < k := by exact_mod_cast hk
  have h0 := Int.emod_nonneg i hk'.ne'
  have h1 := Int.emod_lt_of_pos i hk'
  have hy : y ^ ((k : ℤ) * (i / k)) ∈ (kernelBasis k).range := by
    rw [zpow_mul]; exact zpow_mem y_pow_mem _
  rw [← Int.emod_add_mul_ediv i k, T_add]
  refine mul_mem (mul_mem hy ?_) (by rw [zpow_neg]; exact inv_mem hy)
  have := T_fin_mem (k := k) (i % k).toNat (by omega)
  rwa [Int.toNat_of_nonneg h0] at this

lemma conj_mem (hk : 0 < k) (j : ℤ) {g : CyclicFreeProduct k} (hg : g ∈ (kernelBasis k).range) :
    y ^ j * g * y ^ (-j) ∈ (kernelBasis k).range := by
  obtain ⟨w, rfl⟩ := hg
  induction w using FreeGroup.induction_on with
  | one => simp
  | of i =>
    have := T_mem hk ((i : ℕ) + j)
    rw [T_add] at this
    rwa [kernelBasis, FreeGroup.lift_apply_of]
  | inv_of i h =>
    have := inv_mem h
    rw [map_inv]
    convert this using 1
    group
  | mul a b ha hb =>
    have := mul_mem ha hb
    rw [map_mul]
    convert this using 1
    group

/-- Every element of `G` is `κ yʲ` with `κ` in the subgroup generated by the `T i`. -/
theorem exists_mul_zpow (hk : 0 < k) (g : CyclicFreeProduct k) :
    ∃ κ ∈ (kernelBasis k).range, ∃ j : ℤ, g = κ * y ^ j := by
  let S : Subgroup (CyclicFreeProduct k) :=
    { carrier := {g | ∃ κ ∈ (kernelBasis k).range, ∃ j : ℤ, g = κ * y ^ j}
      mul_mem' := by
        rintro _ _ ⟨κ, hκ, j, rfl⟩ ⟨κ', hκ', j', rfl⟩
        exact ⟨κ * (y ^ j * κ' * y ^ (-j)), mul_mem hκ (conj_mem hk j hκ'), j + j', by group⟩
      one_mem' := ⟨1, one_mem _, 0, by simp⟩
      inv_mem' := by
        rintro _ ⟨κ, hκ, j, rfl⟩
        exact ⟨y ^ (-j) * κ⁻¹ * y ^ (- -j), conj_mem hk (-j) (inv_mem hκ), -j, by group⟩ }
  refine PresentedGroup.generated_by _ S (fun i => ?_) g
  fin_cases i
  · refine ⟨T 0, T_mem hk 0, 1, ?_⟩
    simp only [T]
    group
    rfl
  · exact ⟨1, one_mem _, 1, by simp; rfl⟩

/-- **The `T i`, `i < k`, generate `ker χ`.** -/
theorem range_kernelBasis (hk : 0 < k) : (kernelBasis k).range = chi.ker := by
  refine le_antisymm range_kernelBasis_le fun g hg => ?_
  obtain ⟨κ, hκ, j, rfl⟩ := exists_mul_zpow hk g
  have hκ' : chi κ = 1 := range_kernelBasis_le hκ
  have hj : chi (y ^ j : CyclicFreeProduct k) = 1 := by
    rw [MonoidHom.mem_ker, map_mul, hκ', one_mul] at hg; exact hg
  rw [map_zpow, chi, lift_y, ← ofAdd_zsmul, ← ofAdd_zero] at hj
  have hj' := Multiplicative.ofAdd.injective hj
  rw [zsmul_eq_mul, mul_one, ZMod.intCast_zmod_eq_zero_iff_dvd] at hj'
  obtain ⟨q, rfl⟩ := hj'
  rw [zpow_mul]
  exact mul_mem hκ (zpow_mem y_pow_mem _)

/-! ### Freeness for `k = 3` -/

/-- The deck matrices: `x ↦ N(Θ) = u N₀`, `y ↦ u`. -/
def deckHom : CyclicFreeProduct 3 →* SL(2, ℤ) :=
  lift DoublePlaneDeck.theta DoublePlaneDeck.cuspU DoublePlaneDeck.theta_pow_three

theorem deckHom_T (i : ℤ) :
    deckHom (T i) =
      DoublePlaneDeck.cuspU * DoublePlaneDeck.deckGen i * DoublePlaneDeck.cuspU⁻¹ := by
  simp only [T, map_mul, map_zpow, deckHom, lift_x, lift_y, DoublePlaneDeck.theta]
  rw [← DoublePlaneDeck.cuspU_zpow_conj i]
  group

theorem deckHom_comp_kernelBasis :
    deckHom.comp (kernelBasis 3) =
      (MulAut.conj DoublePlaneDeck.cuspU).toMonoidHom.comp DoublePlaneDeck.deckRep := by
  refine FreeGroup.ext_hom _ _ fun i => ?_
  simp only [MonoidHom.comp_apply, kernelBasis, FreeGroup.lift_apply_of, deckHom_T,
    DoublePlaneDeck.deckRep_of, MulEquiv.coe_toMonoidHom, MulAut.conj_apply]

/-- **For `k = 3` the `T i` are a free basis of `ker χ`**, by the faithful deck matrices. -/
theorem kernelBasis_injective_three : Function.Injective (kernelBasis 3) := by
  have h : Function.Injective (deckHom.comp (kernelBasis 3)) := by
    rw [deckHom_comp_kernelBasis]
    exact (MulAut.conj _).injective.comp DoublePlaneDeck.deckRep_injective
  rw [MonoidHom.coe_comp] at h
  exact h.of_comp

end CyclicFreeProduct
