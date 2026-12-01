/-
Copyright (c) 2026 Chris Dare. All rights reserved.
Released under the MIT license.
-/
import Mathlib.Algebra.Module.Projective
import Mathlib.LinearAlgebra.BilinearForm.DualLattice
import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.LinearAlgebra.Projection

/-!
# The gluing criterion for `-1` on a sublattice

Let `L` be a lattice in a finite-dimensional vector space `V` over a field `K` of characteristic
zero (for instance `ℚ`), with a symmetric form `B` that is integral on `L` and **unimodular**:
every `ℤ`-linear functional on `L` is `B(ℓ, ·)` for some `ℓ ∈ L`. Let `N ≤ L` be **saturated**
(`L ∩ span_K N = N`) with `B` nondegenerate on `W = span_K N`, so that `V = W ⊕ W^⊥`. The
`K`-linear map `ρ` that is `-1` on `W` and `+1` on `W^⊥` (`gluingInvolution`) preserves `L` iff
the discriminant group `N^∨/N` of `N` is killed by two:

  `ρ(L) ⊆ L ↔ ∀ x ∈ W ∩ N^∨, 2x ∈ N` (`mapsTo_iff_two_smul_mem`),

where `N^∨ = {x : B(x, N) ⊆ ℤ}` is Mathlib's `LinearMap.BilinForm.dualSubmodule`.

One direction uses only integrality: for `ℓ = w + w'` with `w ∈ W`, `w' ∈ W^⊥`, the part `w` lies in
`N^∨`, and `ρ ℓ = ℓ - 2w`. The converse needs that **every `x ∈ W ∩ N^∨` is the `W`-part of a
vector of `L`** (`exists_mem_eq_proj`). This is where unimodularity and saturation enter: `L/N` is
finitely generated and torsion-free, hence free, so `N` is a direct summand of `L`; the functional
`B(x, ·)` on `N` extends to `L`, and by unimodularity it is `B(ℓ, ·)` for some `ℓ ∈ L`, whose
`W`-part is `x` by nondegeneracy on `W`.

## References

* V. V. Nikulin, *Integral symmetric bilinear forms and some of their applications*, Math. USSR
  Izv. 14 (1980), §1, for discriminant groups and gluing.
-/

open Module

namespace IntegralLattice

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
  (B : LinearMap.BilinForm K V)

/-- The involution that is `-1` on `W` and `+1` on a complement `W'`:
`ρ = 1 - 2 π_W`, with `π_W` the projection along `W'`. -/
noncomputable def gluingInvolution {W W' : Submodule K V} (h : IsCompl W W') : V →ₗ[K] V :=
  LinearMap.id - (2 : K) • W.subtype ∘ₗ W.projectionOnto W' h

theorem gluingInvolution_apply_left {W W' : Submodule K V} (h : IsCompl W W') {w : V}
    (hw : w ∈ W) : gluingInvolution h w = -w := by
  have := W.projectionOnto_apply_left h ⟨w, hw⟩
  simp only [gluingInvolution, LinearMap.sub_apply, LinearMap.id_apply, LinearMap.smul_apply,
    LinearMap.comp_apply, Submodule.subtype_apply, this]
  rw [two_smul]; abel

theorem gluingInvolution_apply_right {W W' : Submodule K V} (h : IsCompl W W') {w : V}
    (hw : w ∈ W') : gluingInvolution h w = w := by
  have := W.projectionOnto_apply_right h ⟨w, hw⟩
  simp only [gluingInvolution, LinearMap.sub_apply, LinearMap.id_apply, LinearMap.smul_apply,
    LinearMap.comp_apply, Submodule.subtype_apply, this]
  simp

variable {B}

/-- A vector orthogonal to `N` is orthogonal to `span_K N`. -/
lemma apply_eq_zero_of_mem_span (N : Submodule ℤ V) {z y : V}
    (hz : ∀ n ∈ N, B z n = 0) (hy : y ∈ Submodule.span K (N : Set V)) : B z y = 0 := by
  refine Submodule.span_induction (p := fun y _ => B z y = 0) (fun n hn => hz n hn) ?_ ?_ ?_ hy
  · simp
  · intro a b _ _ ha hb; rw [map_add, ha, hb, add_zero]
  · intro a b _ hb; rw [map_smul, hb, smul_zero]

/-- **The `W`-part of a lattice vector lies in `N^∨`.** If `ℓ = w + w'` with `w ∈ span_K N` and
`w' ⊥ span_K N`, and `B` is integral on `L ⊇ N`, then `B(w, n) = B(ℓ, n) ∈ ℤ` for `n ∈ N`. -/
lemma mem_dualSubmodule_of_add (hB : ∀ x y, B x y = B y x) {L N : Submodule ℤ V} (hNL : N ≤ L)
    (hint : ∀ x ∈ L, ∀ y ∈ L, ∃ m : ℤ, B x y = m) {ℓ w w' : V} (hℓ : ℓ ∈ L)
    (hw' : w' ∈ B.orthogonal (Submodule.span K (N : Set V))) (hsum : w + w' = ℓ) :
    w ∈ B.dualSubmodule N := by
  rw [LinearMap.BilinForm.mem_dualSubmodule]
  intro n hn
  obtain ⟨m, hm⟩ := hint ℓ hℓ n (hNL hn)
  have h0 : B w' n = 0 := by
    rw [hB]; exact hw' n (Submodule.subset_span hn)
  refine Submodule.mem_one.mpr ⟨m, ?_⟩
  rw [algebraMap_int_eq, eq_intCast, ← hm, ← hsum, map_add, LinearMap.add_apply, h0, add_zero]

/-- **Every `x ∈ W ∩ N^∨` is the `W`-part of a lattice vector**, for a unimodular `L` and a
saturated `N` with `B` nondegenerate on `W = span_K N`. -/
theorem exists_mem_eq_proj [CharZero K] [FiniteDimensional K V] (hB : ∀ x y, B x y = B y x)
    {L N : Submodule ℤ V} [Module.Finite ℤ L] (hNL : N ≤ L)
    (hunimod : ∀ f : L →ₗ[ℤ] ℤ, ∃ ℓ ∈ L, ∀ (y : V) (hy : y ∈ L), B ℓ y = f ⟨y, hy⟩)
    (hsat : ∀ x ∈ L, x ∈ Submodule.span K (N : Set V) → x ∈ N)
    (hnd : (B.restrict (Submodule.span K (N : Set V))).Nondegenerate)
    {x : V} (hxW : x ∈ Submodule.span K (N : Set V)) (hxN : x ∈ B.dualSubmodule N) :
    ∃ ℓ ∈ L, ∃ w' ∈ B.orthogonal (Submodule.span K (N : Set V)), x + w' = ℓ := by
  set W := Submodule.span K (N : Set V)
  have hrefl : B.IsRefl := fun x y h => by rw [hB]; exact h
  have hc : IsCompl W (B.orthogonal W) :=
    LinearMap.BilinForm.isCompl_orthogonal_of_restrict_nondegenerate hrefl hnd
  -- `N` as a submodule of `L`; `L/N` is torsion-free, hence free, hence projective
  set N' : Submodule ℤ L := N.comap L.subtype
  have : IsTorsionFree ℤ (L ⧸ N') := by
    refine .of_smul_eq_zero fun c q hcq => ?_
    obtain ⟨ℓ, rfl⟩ := N'.mkQ_surjective q
    by_cases hc0 : c = 0
    · exact .inl hc0
    refine .inr ?_
    rw [← map_zsmul, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at hcq
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    have hcK : (c : K) ≠ 0 := Int.cast_ne_zero.mpr hc0
    have hℓW : (ℓ : V) ∈ W := by
      have h1 : ((c : K)⁻¹ • (c • (ℓ : V))) = (ℓ : V) := by
        rw [← Int.cast_smul_eq_zsmul K, smul_smul, inv_mul_cancel₀ hcK, one_smul]
      rw [← h1]
      have hcq' : c • (ℓ : V) ∈ N := by simpa using Submodule.mem_comap.mp hcq
      exact W.smul_mem _ (Submodule.subset_span hcq')
    exact hsat ℓ ℓ.2 hℓW
  -- a retraction `π : L → N`
  obtain ⟨s, hs⟩ := Module.projective_lifting_property N'.mkQ LinearMap.id N'.mkQ_surjective
  have hπ : ∀ ℓ : L, ((ℓ - s (N'.mkQ ℓ) : L) : V) ∈ N := by
    intro ℓ
    have : ℓ - s (N'.mkQ ℓ) ∈ N' := by
      rw [← Submodule.Quotient.mk_eq_zero, ← Submodule.mkQ_apply, map_sub]
      have := LinearMap.congr_fun hs (N'.mkQ ℓ)
      simp only [LinearMap.comp_apply, LinearMap.id_apply] at this
      rw [this, sub_self]
    exact this
  let π : L →ₗ[ℤ] N :=
    { toFun := fun ℓ => ⟨_, hπ ℓ⟩
      map_add' := fun a b => by ext; simp only [map_add]; push_cast; abel
      map_smul' := fun c a => by ext; simp only [map_zsmul]; push_cast; simp [smul_sub] }
  have hπN : ∀ (n : V) (hnL : n ∈ L), n ∈ N → (π ⟨n, hnL⟩ : V) = n := by
    intro n hnL hn
    have h0 : N'.mkQ ⟨n, hnL⟩ = 0 := by
      rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]; exact hn
    change ((⟨n, hnL⟩ - s (N'.mkQ ⟨n, hnL⟩) : L) : V) = n
    rw [h0, map_zero, sub_zero]
  -- the functional `B(x, ·)` on `N`, extended to `L` by `π`
  obtain ⟨ℓ, hℓ, hℓf⟩ := hunimod ((B.dualSubmoduleToDual N ⟨x, hxN⟩) ∘ₗ π)
  have hℓN : ∀ n ∈ N, B ℓ n = B x n := by
    intro n hn
    rw [hℓf n (hNL hn), LinearMap.comp_apply]
    have := B.dualSubmodulePairing_spec ⟨x, hxN⟩ (π ⟨n, hNL hn⟩)
    rw [algebraMap_int_eq, eq_intCast] at this
    rw [LinearMap.BilinForm.dualSubmoduleToDual_apply_apply, this, hπN n (hNL hn) hn]
  obtain ⟨w, hw, w', hw', hsum⟩ := Submodule.mem_sup.mp (hc.sup_eq_top ▸ Submodule.mem_top :
    ℓ ∈ W ⊔ B.orthogonal W)
  -- `w - x ∈ W` is orthogonal to `W`, hence zero
  have hwx : w - x = 0 := by
    have horth : ∀ n ∈ N, B (w - x) n = 0 := by
      intro n hn
      have h0 : B w' n = 0 := by rw [hB]; exact hw' n (Submodule.subset_span hn)
      rw [map_sub, LinearMap.sub_apply, ← hℓN n hn, ← hsum, map_add, LinearMap.add_apply, h0,
        add_zero, sub_self]
    have := hnd.1 ⟨w - x, W.sub_mem hw hxW⟩ fun y => apply_eq_zero_of_mem_span N horth y.2
    simpa using this
  rw [sub_eq_zero] at hwx
  exact ⟨ℓ, hℓ, w', hw', hwx ▸ hsum⟩

/-- **The gluing criterion.** Let `L` be unimodular, `N ≤ L` saturated with `B` nondegenerate
on `W = span_K N`, and `ρ` the map that is `-1` on `W` and `+1` on `W^⊥`. Then `ρ` preserves `L`
iff `2x ∈ N` for every `x ∈ W ∩ N^∨`: the discriminant group of `N` is killed by two. -/
theorem mapsTo_iff_two_smul_mem [CharZero K] [FiniteDimensional K V] (hB : ∀ x y, B x y = B y x)
    {L N : Submodule ℤ V} [Module.Finite ℤ L] (hNL : N ≤ L)
    (hint : ∀ x ∈ L, ∀ y ∈ L, ∃ m : ℤ, B x y = m)
    (hunimod : ∀ f : L →ₗ[ℤ] ℤ, ∃ ℓ ∈ L, ∀ (y : V) (hy : y ∈ L), B ℓ y = f ⟨y, hy⟩)
    (hsat : ∀ x ∈ L, x ∈ Submodule.span K (N : Set V) → x ∈ N)
    (hnd : (B.restrict (Submodule.span K (N : Set V))).Nondegenerate) (ρ : V →ₗ[K] V)
    (hρ : ∀ w ∈ Submodule.span K (N : Set V), ρ w = -w)
    (hρ' : ∀ w ∈ B.orthogonal (Submodule.span K (N : Set V)), ρ w = w) :
    Set.MapsTo ρ L L ↔
      ∀ x ∈ Submodule.span K (N : Set V), x ∈ B.dualSubmodule N → (2 : ℤ) • x ∈ N := by
  set W := Submodule.span K (N : Set V)
  have hrefl : B.IsRefl := fun x y h => by rw [hB]; exact h
  have hc : IsCompl W (B.orthogonal W) :=
    LinearMap.BilinForm.isCompl_orthogonal_of_restrict_nondegenerate hrefl hnd
  -- `ρ(w + w') = (w + w') - 2w`
  have hρsum : ∀ w ∈ W, ∀ w' ∈ B.orthogonal W, ρ (w + w') = (w + w') - (2 : ℤ) • w := by
    intro w hw w' hw'
    rw [map_add, hρ w hw, hρ' w' hw', two_smul]; abel
  constructor
  · intro hmaps x hxW hxN
    obtain ⟨ℓ, hℓ, w', hw', hsum⟩ :=
      exists_mem_eq_proj hB hNL hunimod hsat hnd hxW hxN
    have h2 : (2 : ℤ) • x = ℓ - ρ ℓ := by
      rw [← hsum, hρsum x hxW w' hw']; abel
    refine hsat _ ?_ (W.smul_of_tower_mem 2 hxW)
    rw [h2]
    exact L.sub_mem hℓ (hmaps hℓ)
  · intro h ℓ hℓ
    obtain ⟨w, hw, w', hw', hsum⟩ := Submodule.mem_sup.mp (hc.sup_eq_top ▸ Submodule.mem_top :
      ℓ ∈ W ⊔ B.orthogonal W)
    have hwN := mem_dualSubmodule_of_add hB hNL hint hℓ hw' hsum
    rw [SetLike.mem_coe, ← hsum, hρsum w hw w' hw', hsum]
    exact L.sub_mem hℓ (hNL (h w hw hwN))

end IntegralLattice
