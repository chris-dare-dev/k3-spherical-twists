/-
Copyright (c) 2026 Chris Dare. All rights reserved.
Released under the MIT license.
-/
import K3Twists.LinearAlgebra.Lattice.Mukai.Support

/-!
# The normal disc of a root hyperplane

Let `V` be a finite-dimensional real normed space with a bilinear form `B`, `Z_W : V → ℂ` a
real-linear charge whose kernel is negative definite for `B` (in signature `(2, n)` this is the
charge of a positive period, `Mukai.negDef_ker_realCharge`), and `δ ∈ V` a root killed by `Z_W`:
`Z_W(δ) = 0`, `B(δ, δ) = -2`. The **normal disc** of `Z_W` is the family of charges

```
Z_z(v) = Z_W(v) - (z/2) B(δ, v),        z ∈ ℂ,
```

the charges of the periods `W - zδ/2`. Its co-ordinate is the charge of the root:
`Z_z(δ) = z` (`normalDiscCharge_root`), and `Z_0 = Z_W`.

Let `Γ ⊆ V` be the classes, with finitely many points in every ball. Suppose that `Z_W` is a
**smooth point** of the root hyperplane: the only classes `v ∈ Γ` with `B(v, v) ≥ -2` killed by
`Z_W` are `0` and `±δ`. For an even lattice this follows from the condition that the only roots
killed by `Z_W` are `±δ` (`eq_zero_or_of_even`): a nonzero class in the kernel has negative even
square at least `-2`. Then (`exists_normalDisc_supportBound`) there are `0 < ρ < ε'` and `K > 0`
such that, for `|z| ≤ ρ`, the charge `Z_z` lies in any prescribed neighbourhood of `Z_W` (so the
period stays in the open positive period domain), and every class `v ∈ Γ ∖ {0, ±δ}` with
`B(v, v) ≥ -2` has

```
|Z_z(v)| ≥ ε'        and        ‖v‖ ≤ K |Z_z(v)|.
```

In particular, for `0 < |z| ≤ ρ` no class of `Γ ∖ {0}` with `B(v, v) ≥ -2` is killed by `Z_z`
(`normalDiscCharge_ne_zero`): the punctured disc misses every root hyperplane. The norm `‖·‖` is
any norm on `V`; all norms on `V` are equivalent, so the statement for one norm gives it for every
other with a different constant `K`.

The proof is the punctured support bound at `Z_W` (`Mukai.exists_punctured_supportBound`), applied
on a ball of charges containing the normal disc of radius `ρ`, with the least norm of a nonzero
class for the lower bound `ε'`.

## Main definitions

* `Mukai.normalDiscCharge B Z_W δ z`: the charge `Z_z`.

## Main results

* `Mukai.normalDiscCharge_root`, `Mukai.norm_normalDiscCharge_sub_le`.
* `Mukai.exists_normalDisc_supportBound`: the gap and the support bound on the normal disc.
* `Mukai.normalDiscCharge_ne_zero`: the punctured disc kills no class with `B(v, v) ≥ -2`.
-/

noncomputable section

open Filter Topology

namespace Mukai

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

/-- The **charge at the point `z` of the normal disc**: `Z_z(v) = Z_W(v) - (z/2) B(δ, v)`. -/
def normalDiscCharge (B : LinearMap.BilinForm ℝ V) (ZW : V →L[ℝ] ℂ) (δ : V) (z : ℂ) :
    V →L[ℝ] ℂ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v ↦ ZW v - z / 2 * (B δ v : ℂ)
      map_add' := fun x y ↦ by simp only [map_add, Complex.ofReal_add]; ring
      map_smul' := fun c x ↦ by
        simp only [map_smul, smul_eq_mul, Complex.real_smul, Complex.ofReal_mul,
          RingHom.id_apply]
        ring }

@[simp]
theorem normalDiscCharge_apply (B : LinearMap.BilinForm ℝ V) (ZW : V →L[ℝ] ℂ) (δ : V) (z : ℂ)
    (v : V) : normalDiscCharge B ZW δ z v = ZW v - z / 2 * (B δ v : ℂ) := rfl

/-- The co-ordinate of the normal disc is the charge of the root: `Z_z(δ) = z`. -/
theorem normalDiscCharge_root {B : LinearMap.BilinForm ℝ V} {ZW : V →L[ℝ] ℂ} {δ : V}
    (hZδ : ZW δ = 0) (hδ : B δ δ = -2) (z : ℂ) : normalDiscCharge B ZW δ z δ = z := by
  rw [normalDiscCharge_apply, hZδ, hδ]
  push_cast
  ring

/-- The centre of the normal disc is `Z_W`. -/
@[simp]
theorem normalDiscCharge_zero (B : LinearMap.BilinForm ℝ V) (ZW : V →L[ℝ] ℂ) (δ : V) :
    normalDiscCharge B ZW δ 0 = ZW := by
  ext v; simp

/-- **The disc stays near its centre**: `‖Z_z - Z_W‖ ≤ (|z|/2) ‖B(δ, -)‖`. -/
theorem norm_normalDiscCharge_sub_le (B : LinearMap.BilinForm ℝ V) (ZW : V →L[ℝ] ℂ) (δ : V)
    (z : ℂ) :
    ‖normalDiscCharge B ZW δ z - ZW‖ ≤ ‖z‖ / 2 * ‖LinearMap.toContinuousLinearMap (B δ)‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
  have h1 : (normalDiscCharge B ZW δ z - ZW) v = -(z / 2 * (B δ v : ℂ)) := by simp
  have h2 : |B δ v| ≤ ‖LinearMap.toContinuousLinearMap (B δ)‖ * ‖v‖ := by
    have := (LinearMap.toContinuousLinearMap (B δ)).le_opNorm v
    simpa [Real.norm_eq_abs] using this
  rw [h1, norm_neg, norm_mul, norm_div, Complex.norm_real, Real.norm_eq_abs,
    show ‖(2 : ℂ)‖ = 2 by simp]
  calc ‖z‖ / 2 * |B δ v| ≤ ‖z‖ / 2 * (‖LinearMap.toContinuousLinearMap (B δ)‖ * ‖v‖) :=
        mul_le_mul_of_nonneg_left h2 (by positivity)
    _ = _ := by ring

omit [FiniteDimensional ℝ V] in
/-- **Smoothness from evenness.** If the kernel of `Z_W` is negative definite, every class has
even square, and the only roots of `Γ` killed by `Z_W` are `±δ`, then the only classes of `Γ` with
`B(v, v) ≥ -2` killed by `Z_W` are `0` and `±δ`. -/
theorem eq_zero_or_of_even {B : LinearMap.BilinForm ℝ V} {ZW : V →L[ℝ] ℂ} {δ : V} {Γ : Set V}
    (hB : ∀ v, ZW v = 0 → v ≠ 0 → B v v < 0) (heven : ∀ v ∈ Γ, ∃ n : ℤ, B v v = 2 * n)
    (hsmooth : ∀ v ∈ Γ, ZW v = 0 → B v v = -2 → v = δ ∨ v = -δ) :
    ∀ v ∈ Γ, ZW v = 0 → -2 ≤ B v v → v = 0 ∨ v = δ ∨ v = -δ := by
  intro v hv hZ h2
  by_cases h0 : v = 0
  · exact Or.inl h0
  · right
    refine hsmooth v hv hZ ?_
    obtain ⟨n, hn⟩ := heven v hv
    have hneg := hB v hZ h0
    rw [hn] at hneg h2 ⊢
    have h1 : n < 0 := by exact_mod_cast (show (n : ℝ) < 0 by linarith)
    have h3 : -1 ≤ n := by exact_mod_cast (show (-1 : ℝ) ≤ n by linarith)
    have : n = -1 := by omega
    rw [this]; norm_num

/-- **The gap and the support bound on the normal disc.** Let the kernel of `Z_W` be negative
definite for `B`, let `Γ` have finitely many points in every ball, and let the only classes of `Γ`
with `B(v, v) ≥ -2` killed by `Z_W` be `0` and `±δ`. For every neighbourhood `U` of `Z_W` there
are `0 < ρ < ε'` and `K > 0` such that for `|z| ≤ ρ` the charge `Z_z` lies in `U`, and every class
`v ∈ Γ ∖ {0, ±δ}` with `B(v, v) ≥ -2` has `ε' ≤ |Z_z(v)|` and `‖v‖ ≤ K |Z_z(v)|`. -/
theorem exists_normalDisc_supportBound (B : LinearMap.BilinForm ℝ V) (ZW : V →L[ℝ] ℂ)
    (hB : ∀ v, ZW v = 0 → v ≠ 0 → B v v < 0) {Γ : Set V}
    (hΓ : ∀ R : ℝ, {v | v ∈ Γ ∧ ‖v‖ ≤ R}.Finite) (δ : V)
    (hsmooth : ∀ v ∈ Γ, ZW v = 0 → -2 ≤ B v v → v = 0 ∨ v = δ ∨ v = -δ)
    {U : Set (V →L[ℝ] ℂ)} (hU : U ∈ 𝓝 ZW) :
    ∃ ρ ε' K : ℝ, 0 < ρ ∧ ρ < ε' ∧ 0 < K ∧
      (∀ z : ℂ, ‖z‖ ≤ ρ → normalDiscCharge B ZW δ z ∈ U) ∧
      ∀ z : ℂ, ‖z‖ ≤ ρ → ∀ v ∈ Γ, -2 ≤ B v v → v ≠ 0 → v ≠ δ → v ≠ -δ →
        ε' ≤ ‖normalDiscCharge B ZW δ z v‖ ∧ ‖v‖ ≤ K * ‖normalDiscCharge B ZW δ z v‖ := by
  obtain ⟨η, hη, K₀, hK₀⟩ := exists_punctured_supportBound B ZW hB hΓ
  obtain ⟨r, hr, hrU⟩ := Metric.mem_nhds_iff.1 hU
  set K := max K₀ 1 with hK
  have hKpos : 0 < K := lt_of_lt_of_le one_pos (le_max_right _ _)
  -- the least norm `λ` of a nonzero class
  obtain ⟨lam, hlam, hlamle⟩ : ∃ lam > 0, ∀ v ∈ Γ, v ≠ 0 → lam ≤ ‖v‖ := by
    set F := {v | v ∈ Γ ∧ ‖v‖ ≤ 1 ∧ v ≠ 0}
    have hF : F.Finite := (hΓ 1).subset fun v hv ↦ ⟨hv.1, hv.2.1⟩
    rcases F.eq_empty_or_nonempty with hFe | hFne
    · refine ⟨1, one_pos, fun v hv hv0 ↦ ?_⟩
      by_contra h
      have : v ∈ F := ⟨hv, (not_le.1 h).le, hv0⟩
      rw [hFe] at this; exact this
    · obtain ⟨v₀, hv₀, hmin⟩ := Set.exists_min_image F (fun v ↦ ‖v‖) hF hFne
      refine ⟨min 1 ‖v₀‖, lt_min one_pos (norm_pos_iff.2 hv₀.2.2), fun v hv hv0 ↦ ?_⟩
      by_cases h1 : ‖v‖ ≤ 1
      · exact (min_le_right _ _).trans (hmin v ⟨hv, h1, hv0⟩)
      · exact (min_le_left _ _).trans (not_le.1 h1).le
  set ε' := lam / K with hε'
  have hε'pos : 0 < ε' := div_pos hlam hKpos
  set c := ‖LinearMap.toContinuousLinearMap (B δ)‖
  have hc : 0 ≤ c := norm_nonneg _
  set ρ := min (min (η / (c + 1)) (r / (c + 1))) (ε' / 2) with hρ
  have hρpos : 0 < ρ := lt_min (lt_min (by positivity) (by positivity)) (by positivity)
  -- the disc of radius `ρ` lies in the ball of radius `min η r` about `Z_W`
  have hdisc : ∀ z : ℂ, ‖z‖ ≤ ρ → ‖normalDiscCharge B ZW δ z - ZW‖ < min η r := by
    intro z hz
    have h1 := norm_normalDiscCharge_sub_le B ZW δ z
    have hρ1 : ρ ≤ min η r / (c + 1) := by
      rw [← min_div_div_right (by positivity)]
      exact min_le_left _ _
    have h2 : ‖z‖ / 2 * c ≤ min η r / (c + 1) / 2 * c :=
      mul_le_mul_of_nonneg_right (by linarith) hc
    have h3 : min η r / (c + 1) / 2 * c < min η r := by
      have hm : 0 < min η r := lt_min hη hr
      rw [div_div, div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
      nlinarith
    linarith
  refine ⟨ρ, ε', K, hρpos, (min_le_right _ _).trans_lt (by linarith), hKpos, fun z hz ↦ ?_,
    fun z hz v hv h2 h0 hδ hnδ ↦ ?_⟩
  · apply hrU
    rw [Metric.mem_ball, dist_eq_norm]
    exact (hdisc z hz).trans_le (min_le_right _ _)
  · have hZW : ZW v ≠ 0 := fun h ↦ by
      rcases hsmooth v hv h h2 with h' | h' | h' <;> contradiction
    have hbound : ‖v‖ ≤ K * ‖normalDiscCharge B ZW δ z v‖ :=
      (hK₀ _ ((hdisc z hz).trans_le (min_le_left _ _)) v hv h2 hZW).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
    refine ⟨?_, hbound⟩
    rw [hε', div_le_iff₀ hKpos, mul_comm]
    exact (hlamle v hv h0).trans hbound

/-- **The punctured disc misses the root hyperplanes.** In the situation of
`exists_normalDisc_supportBound`, with `Z_W(δ) = 0` and `B(δ, δ) = -2`: for `0 < |z| ≤ ρ` no
nonzero class of `Γ` with `B(v, v) ≥ -2` is killed by `Z_z`. -/
theorem normalDiscCharge_ne_zero {B : LinearMap.BilinForm ℝ V} {ZW : V →L[ℝ] ℂ} {δ : V}
    (hZδ : ZW δ = 0) (hδ : B δ δ = -2) {Γ : Set V} {ρ ε' : ℝ} (hε' : 0 < ε')
    (hgap : ∀ z : ℂ, ‖z‖ ≤ ρ → ∀ v ∈ Γ, -2 ≤ B v v → v ≠ 0 → v ≠ δ → v ≠ -δ →
      ε' ≤ ‖normalDiscCharge B ZW δ z v‖)
    {z : ℂ} (hz0 : z ≠ 0) (hz : ‖z‖ ≤ ρ) {v : V} (hv : v ∈ Γ) (h2 : -2 ≤ B v v) (h0 : v ≠ 0) :
    normalDiscCharge B ZW δ z v ≠ 0 := by
  by_cases hvδ : v = δ
  · rw [hvδ, normalDiscCharge_root hZδ hδ]; exact hz0
  by_cases hvnδ : v = -δ
  · rw [hvnδ, map_neg, normalDiscCharge_root hZδ hδ]; exact neg_ne_zero.2 hz0
  intro h
  have := hgap z hz v hv h2 h0 hvδ hvnδ
  rw [h, norm_zero] at this
  linarith

end Mukai
