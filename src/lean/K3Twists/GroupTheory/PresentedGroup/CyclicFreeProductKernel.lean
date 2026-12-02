/-
Copyright (c) 2026 Chris Dare. All rights reserved.
Released under the MIT license.
-/
import K3Twists.GroupTheory.PresentedGroup.CyclicFreeProduct
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.GroupTheory.SemidirectProduct

/-!
# The kernel of `ℤ/k * ℤ → ℤ/k` is free on the `T i`

Let `G = ⟨x, y ∣ xᵏ⟩` and `T i = yⁱ x y^{-i-1}`. For every `k ≥ 1` the elements
`T 0, …, T (k - 1)` are a free basis of the kernel of `χ : G → ℤ/k`, `x, y ↦ 1`. That they generate
it is `CyclicFreeProduct.range_kernelBasis`; here they are shown to be free.

The proof writes down the group that Reidemeister–Schreier predicts. Let `F` be free on
`t 0, …, t (k - 1)`, `P = t 0 ⋯ t (k - 1)`, and `σ` the automorphism of `F` with
`σ (t i) = t (i + 1)` for `i < k - 1` and `σ (t (k - 1)) = P⁻¹ (t 0) P` (conjugation by `y` on the
kernel). Then `σ P = P` and `σᵏ` is conjugation by `P⁻¹`, so `c = (P, k)` is central in `F ⋊_σ ℤ`.
In the quotient `Q = (F ⋊_σ ℤ) / ⟨c⟩` the elements `(t 0, 1)` and `(1, 1)` satisfy `(t 0, 1)ᵏ = c`,
so `x ↦ (t 0, 1)`, `y ↦ (1, 1)` is a homomorphism `G → Q`. It sends `T i` to the class of `t i`, and
`F → Q` is injective because `⟨c⟩` meets `F` trivially.

For `k = 3` this gives `CyclicFreeProduct.kernelBasis_injective_three` again without the deck
matrices; `k = 4` is the case of a quartic surface, where `Θ` has order four.

## Main results

* `CyclicFreeProduct.kernelBasis_injective`: for `k ≥ 1` the `T i`, `i < k`, are free.
* `CyclicFreeProduct.kernelBasis_injective_four`: the case `k = 4`.
* `CyclicFreeProduct.kernelBasisEquiv`: the free group on `k` letters is isomorphic to `ker χ`.
-/

namespace CyclicFreeProduct

namespace KernelModel

open FreeGroup (of)
open Fin.NatCast

variable (n : ℕ)

/-- The product `t 0 ⋯ t n` of all letters of the free group on `n + 1` letters. -/
def P : FreeGroup (Fin (n + 1)) :=
  ((List.range (n + 1)).map fun i : ℕ => of (i : Fin (n + 1))).prod

lemma natCast_fin_of_lt {i : ℕ} (hi : i < n + 1) : (i : Fin (n + 1)) = ⟨i, hi⟩ :=
  Fin.ext (by simp [Nat.mod_eq_of_lt hi])

lemma P_eq_mul_last :
    P n = ((List.range n).map fun i : ℕ => of (i : Fin (n + 1))).prod * of (Fin.last n) := by
  rw [P, List.range_succ, List.map_append, List.prod_append, List.map_singleton,
    List.prod_singleton, Fin.natCast_eq_last]

lemma P_eq_zero_mul :
    P n = of 0 * ((List.range n).map fun i : ℕ => of ((i + 1 : ℕ) : Fin (n + 1))).prod := by
  rw [P, List.range_succ_eq_map, List.map_cons, List.prod_cons, List.map_map]
  rfl

/-- The images of the letters under `σ`. -/
def shiftFun (i : Fin (n + 1)) : FreeGroup (Fin (n + 1)) :=
  if h : (i : ℕ) < n then of ⟨i + 1, by omega⟩ else (P n)⁻¹ * of 0 * P n

/-- The images of the letters under `σ⁻¹`. -/
def unshiftFun (i : Fin (n + 1)) : FreeGroup (Fin (n + 1)) :=
  if h : (i : ℕ) = 0 then P n * of (Fin.last n) * (P n)⁻¹ else of ⟨i - 1, by omega⟩

/-- `σ`: conjugation by `y` on the kernel, written on the free group. -/
def shift : FreeGroup (Fin (n + 1)) →* FreeGroup (Fin (n + 1)) := FreeGroup.lift (shiftFun n)

/-- The inverse of `σ`. -/
def unshift : FreeGroup (Fin (n + 1)) →* FreeGroup (Fin (n + 1)) := FreeGroup.lift (unshiftFun n)

lemma shift_of_lt {i : ℕ} (hi : i < n) :
    shift n (of (i : Fin (n + 1))) = of ((i + 1 : ℕ) : Fin (n + 1)) := by
  rw [shift, FreeGroup.lift_apply_of, shiftFun, natCast_fin_of_lt n (by omega : i < n + 1),
    natCast_fin_of_lt n (by omega : i + 1 < n + 1), dite_eq_left hi]

lemma shift_last : shift n (of (Fin.last n)) = (P n)⁻¹ * of 0 * P n := by
  rw [shift, FreeGroup.lift_apply_of, shiftFun, dite_eq_right (by simp)]

lemma unshift_succ {i : ℕ} (hi : i < n) :
    unshift n (of ((i + 1 : ℕ) : Fin (n + 1))) = of (i : Fin (n + 1)) := by
  rw [unshift, FreeGroup.lift_apply_of, unshiftFun, natCast_fin_of_lt n (by omega : i < n + 1),
    natCast_fin_of_lt n (by omega : i + 1 < n + 1), dite_eq_right (by simp)]
  simp

lemma unshift_zero : unshift n (of 0) = P n * of (Fin.last n) * (P n)⁻¹ := by
  rw [unshift, FreeGroup.lift_apply_of, unshiftFun, dite_eq_left (by simp)]

/-- `σ P = P`. -/
theorem shift_P : shift n (P n) = P n := by
  have h : shift n (P n) =
      ((List.range n).map fun i : ℕ => of ((i + 1 : ℕ) : Fin (n + 1))).prod *
        ((P n)⁻¹ * of 0 * P n) := by
    conv_lhs => rw [P_eq_mul_last]
    rw [map_mul, map_list_prod, List.map_map, shift_last]
    congr 2
    refine List.map_congr_left fun i hi => ?_
    exact shift_of_lt n (List.mem_range.1 hi)
  rw [h]
  conv_rhs => rw [P_eq_zero_mul]
  conv_lhs => rw [P_eq_zero_mul]
  group

/-- `σ⁻¹ P = P`. -/
theorem unshift_P : unshift n (P n) = P n := by
  have h : unshift n (P n) = P n * of (Fin.last n) * (P n)⁻¹ *
      ((List.range n).map fun i : ℕ => of (i : Fin (n + 1))).prod := by
    conv_lhs => rw [P_eq_zero_mul]
    rw [map_mul, map_list_prod, List.map_map, unshift_zero]
    congr 2
    refine List.map_congr_left fun i hi => ?_
    exact unshift_succ n (List.mem_range.1 hi)
  rw [h]
  conv_rhs => rw [P_eq_mul_last]
  conv_lhs => rw [P_eq_mul_last]
  group

lemma fin_cases_zero_or_succ (i : Fin (n + 1)) :
    i = 0 ∨ ∃ j : ℕ, j < n ∧ i = ((j + 1 : ℕ) : Fin (n + 1)) := by
  rcases Nat.eq_zero_or_pos i with h | h
  · exact Or.inl (Fin.ext h)
  · refine Or.inr ⟨i - 1, by omega, ?_⟩
    rw [natCast_fin_of_lt n (by omega)]
    exact Fin.ext (by simp; omega)

lemma fin_cases_lt_or_last (i : Fin (n + 1)) :
    i = Fin.last n ∨ ∃ j : ℕ, j < n ∧ i = (j : Fin (n + 1)) := by
  rcases lt_or_eq_of_le (Nat.lt_succ_iff.1 i.2) with h | h
  · exact Or.inr ⟨i, h, (natCast_fin_of_lt n (by omega)).symm⟩
  · exact Or.inl (Fin.ext h)

theorem shift_comp_unshift : (shift n).comp (unshift n) = MonoidHom.id _ := by
  refine FreeGroup.ext_hom _ _ fun i => ?_
  rcases fin_cases_zero_or_succ n i with rfl | ⟨j, hj, rfl⟩
  · simp only [MonoidHom.comp_apply, unshift_zero, map_mul, map_inv, shift_P, shift_last,
      MonoidHom.id_apply]
    group
  · simp only [MonoidHom.comp_apply, unshift_succ n hj, shift_of_lt n hj, MonoidHom.id_apply]

theorem unshift_comp_shift : (unshift n).comp (shift n) = MonoidHom.id _ := by
  refine FreeGroup.ext_hom _ _ fun i => ?_
  rcases fin_cases_lt_or_last n i with rfl | ⟨j, hj, rfl⟩
  · simp only [MonoidHom.comp_apply, shift_last, map_mul, map_inv, unshift_P, unshift_zero,
      MonoidHom.id_apply]
    group
  · simp only [MonoidHom.comp_apply, shift_of_lt n hj, unshift_succ n hj, MonoidHom.id_apply]

/-- `σ` as an automorphism. -/
def shiftAut : MulAut (FreeGroup (Fin (n + 1))) :=
  MonoidHom.toMulEquiv (shift n) (unshift n) (unshift_comp_shift n) (shift_comp_unshift n)

lemma shiftAut_apply (w : FreeGroup (Fin (n + 1))) : shiftAut n w = shift n w := rfl

lemma shiftAut_zpow_P (z : ℤ) : (shiftAut n ^ z) (P n) = P n := by
  have h1 : shiftAut n (P n) = P n := shift_P n
  have h2 : (shiftAut n)⁻¹ (P n) = P n := by
    conv_lhs => rw [← h1]
    exact (shiftAut n).symm_apply_apply _
  induction z using Int.induction_on with
  | zero => rfl
  | succ m ih => rw [zpow_add_one, MulAut.mul_apply, h1, ih]
  | pred m ih => rw [zpow_sub_one, MulAut.mul_apply, h2, ih]

/-- `σʲ (t i) = t (i + j)` while `i + j ≤ n`. -/
lemma shiftAut_pow_of (i j : ℕ) (h : i + j ≤ n) :
    (shiftAut n ^ j) (of (i : Fin (n + 1))) = of ((i + j : ℕ) : Fin (n + 1)) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [pow_succ', MulAut.mul_apply, ih (by omega), shiftAut_apply, shift_of_lt n (by omega),
      Nat.add_assoc]

/-- `σⁿ⁺¹` is conjugation by `P⁻¹`. -/
theorem shiftAut_pow_succ (w : FreeGroup (Fin (n + 1))) :
    (shiftAut n ^ (n + 1)) w = (P n)⁻¹ * w * P n := by
  suffices h : (MulEquiv.toMonoidHom (shiftAut n ^ (n + 1))) =
      (MulEquiv.toMonoidHom (MulAut.conj (P n)⁻¹)) by
    have := DFunLike.congr_fun h w
    simpa using this
  refine FreeGroup.ext_hom _ _ fun i => ?_
  simp only [MulEquiv.coe_toMonoidHom, MulAut.conj_apply, inv_inv]
  obtain ⟨j, hj, rfl⟩ : ∃ j : ℕ, j < n + 1 ∧ i = (j : Fin (n + 1)) :=
    ⟨i, i.2, (Fin.cast_val_eq_self i).symm⟩
  have h1 : (shiftAut n ^ (n - j)) (of (j : Fin (n + 1))) = of (Fin.last n) := by
    rw [shiftAut_pow_of n j (n - j) (by omega), ← Fin.natCast_eq_last]
    congr 2; omega
  have h2 : (shiftAut n ^ j) (of 0) = of (j : Fin (n + 1)) := by
    have := shiftAut_pow_of n 0 j (by omega)
    simpa using this
  have h3 : (shiftAut n ^ j) (P n) = P n := by
    have := shiftAut_zpow_P n j; rwa [zpow_natCast] at this
  have hpow : shiftAut n ^ (n + 1) = shiftAut n ^ j * (shiftAut n * shiftAut n ^ (n - j)) := by
    rw [← pow_succ', ← pow_add]; congr 1; omega
  rw [hpow, MulAut.mul_apply, MulAut.mul_apply, h1, shiftAut_apply, shift_last, map_mul, map_mul,
    map_inv, h2, h3]

/-- The action of `ℤ` on `F` through `σ`. -/
def act : Multiplicative ℤ →* MulAut (FreeGroup (Fin (n + 1))) := zpowersHom _ (shiftAut n)

lemma act_apply (m : Multiplicative ℤ) (w : FreeGroup (Fin (n + 1))) :
    act n m w = (shiftAut n ^ m.toAdd) w := by
  simp [act]

/-- The group `F ⋊_σ ℤ`. -/
abbrev S := FreeGroup (Fin (n + 1)) ⋊[act n] Multiplicative ℤ

/-- The central element `c = (P, n + 1)`. -/
def c : S n := ⟨P n, Multiplicative.ofAdd ((n + 1 : ℕ) : ℤ)⟩

theorem c_comm (g : S n) : g * c n = c n * g := by
  ext
  · simp only [SemidirectProduct.mul_left, c, act_apply, shiftAut_zpow_P, toAdd_ofAdd,
      zpow_natCast, shiftAut_pow_succ]
    group
  · show g.right * (c n).right = (c n).right * g.right
    exact mul_comm _ _

/-- The subgroup generated by `c`, normal because `c` is central. -/
def N : Subgroup (S n) := Subgroup.zpowers (c n)

instance : (N n).Normal where
  conj_mem a ha g := by
    obtain ⟨z, rfl⟩ := Subgroup.mem_zpowers_iff.1 ha
    rw [((Commute.zpow_right (c_comm n g) z)).eq, mul_inv_cancel_right]
    exact Subgroup.zpow_mem_zpowers _ _

/-- The generator `(t 0, 1)`, the image of `x`. -/
def x₀ : S n := ⟨of 0, Multiplicative.ofAdd 1⟩

lemma x₀_pow (j : ℕ) (hj : j ≤ n + 1) :
    x₀ n ^ j = ⟨((List.range j).map fun i : ℕ => of (i : Fin (n + 1))).prod,
      Multiplicative.ofAdd (j : ℤ)⟩ := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [pow_succ, ih (by omega)]
    ext
    · simp only [SemidirectProduct.mul_left, x₀, act_apply, toAdd_ofAdd, zpow_natCast,
        List.range_succ, List.map_append, List.prod_append, List.map_singleton,
        List.prod_singleton]
      congr 1
      have := shiftAut_pow_of n 0 j (by omega)
      simpa using this
    · simp only [SemidirectProduct.mul_right, x₀, ← ofAdd_add]
      push_cast; rfl

lemma x₀_pow_succ : x₀ n ^ (n + 1) = c n := by
  rw [x₀_pow n (n + 1) le_rfl]; rfl

/-- The homomorphism `G → (F ⋊_σ ℤ) / ⟨c⟩`, `x ↦ (t 0, 1)`, `y ↦ (1, 1)`. -/
def model : CyclicFreeProduct (n + 1) →* S n ⧸ N n :=
  lift (QuotientGroup.mk (x₀ n)) (QuotientGroup.mk (SemidirectProduct.inr (Multiplicative.ofAdd 1)))
    (by
      rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff, x₀_pow_succ]
      exact Subgroup.mem_zpowers _)

lemma model_comp_kernelBasis :
    (model n).comp (kernelBasis (n + 1)) =
      (QuotientGroup.mk' (N n)).comp SemidirectProduct.inl := by
  refine FreeGroup.ext_hom _ _ fun i => ?_
  simp only [MonoidHom.comp_apply, kernelBasis, FreeGroup.lift_apply_of, T, map_mul, map_zpow,
    model, lift_x, lift_y, QuotientGroup.mk'_apply]
  rw [← QuotientGroup.mk_zpow, ← QuotientGroup.mk_zpow, ← QuotientGroup.mk_mul,
    ← QuotientGroup.mk_mul]
  congr 1
  have hi : (i : Fin (n + 1)) = ((i : ℕ) : Fin (n + 1)) := (Fin.cast_val_eq_self i).symm
  ext
  · simp only [SemidirectProduct.mul_left, ← map_zpow, SemidirectProduct.left_inr,
      SemidirectProduct.right_inr, x₀, act_apply, SemidirectProduct.left_inl, one_mul]
    simp only [toAdd_zpow, toAdd_ofAdd, smul_eq_mul, mul_one, map_one, mul_one]
    have := shiftAut_pow_of n 0 i (by omega)
    rw [zpow_natCast]
    simpa [← hi] using this
  · simp only [SemidirectProduct.mul_right, ← map_zpow, SemidirectProduct.right_inr, x₀,
      SemidirectProduct.right_inl]
    rw [← zpow_add_one, ← zpow_add]
    simp

lemma mk_comp_inl_injective :
    Function.Injective ((QuotientGroup.mk' (N n)).comp
      (SemidirectProduct.inl : FreeGroup (Fin (n + 1)) →* S n)) := by
  rw [injective_iff_map_eq_one]
  intro w hw
  rw [MonoidHom.comp_apply, QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff] at hw
  obtain ⟨z, hz⟩ := Subgroup.mem_zpowers_iff.1 hw
  have hr := congrArg SemidirectProduct.right hz
  rw [SemidirectProduct.right_inl, ← SemidirectProduct.rightHom_eq_right, map_zpow,
    SemidirectProduct.rightHom_eq_right, c, ← ofAdd_zsmul, ← ofAdd_zero] at hr
  have hz0 : z = 0 := by
    have := Multiplicative.ofAdd.injective hr
    rw [smul_eq_mul] at this
    rcases mul_eq_zero.1 this with h | h
    · exact h
    · omega
  rw [hz0, zpow_zero] at hz
  exact SemidirectProduct.inl_injective hz.symm

end KernelModel

/-- **The `T i`, `i < k`, are a free basis of `ker χ`** for every `k ≥ 1`. -/
theorem kernelBasis_injective {k : ℕ} (hk : 0 < k) : Function.Injective (kernelBasis k) := by
  obtain ⟨n, rfl⟩ : ∃ n, k = n + 1 := ⟨k - 1, by omega⟩
  have h := KernelModel.mk_comp_inl_injective n
  rw [← KernelModel.model_comp_kernelBasis, MonoidHom.coe_comp] at h
  exact h.of_comp

/-- **For `k = 4` the `T i` are a free basis of `ker χ`**: the twists `T_0, …, T_3` of a quartic
surface generate the kernel freely. -/
theorem kernelBasis_injective_four : Function.Injective (kernelBasis 4) :=
  kernelBasis_injective (by norm_num)

/-- For `k ≥ 1`, the free group on `k` letters is isomorphic to `ker χ` through the `T i`. -/
noncomputable def kernelBasisEquiv {k : ℕ} (hk : 0 < k) : FreeGroup (Fin k) ≃* (chi.ker :
    Subgroup (CyclicFreeProduct k)) :=
  (MonoidHom.ofInjective (kernelBasis_injective hk)).trans
    (MulEquiv.subgroupCongr (range_kernelBasis hk))

@[simp] lemma kernelBasisEquiv_apply {k : ℕ} (hk : 0 < k) (w : FreeGroup (Fin k)) :
    (kernelBasisEquiv hk w : CyclicFreeProduct k) = kernelBasis k w := rfl

end CyclicFreeProduct
