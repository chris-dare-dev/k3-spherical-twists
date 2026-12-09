/-
Copyright (c) 2026 Chris Dare. All rights reserved.
Released under the MIT license.
-/
import K3Twists.Analysis.Convex.RootGauge.Continuity
import K3Twists.Combinatorics.Quiver.WeylChambers

/-!
# The root gauge of an affine root system is continuous where the null root has nonzero charge

Let `e` be a symmetric quiver of affine type with null root `δ` (`Quiver.IsAffineType`). Its roots
in `ℝ^σ` (`Quiver.affineRoots`) are the real roots, the integral vectors of norm `-2`, together
with `±δ`. For a real linear map `W : ℝ^σ → E` the root gauge `N_W` is the largest seminorm bounded
by `‖W ·‖` on these roots (`RootGauge.isGreatest_rootSeminorm`).

* `Quiver.IsAffineType.affineRoots_subset_translates`: every root is `α + k δ'` with `α` in a
  finite set, `k ∈ ℤ` and `δ' = δ / δ(i₀)` for a vertex `i₀`. For a real root `v`, the vector
  `δ(i₀) v - v(i₀) δ` vanishes at `i₀` and has norm `-2 δ(i₀)²`, so it lies in a finite set by
  negative definiteness of the root form off `i₀`.
* `Quiver.IsAffineType.continuousAt_rootGauge`: hence `W ↦ N_W(v)` is continuous at every `W`
  with `W(δ) ≠ 0`, also where `W` vanishes on real roots
  (`RootGauge.continuousAt_rootGauge_of_subset_translates`).
* `Quiver.rootGauge_affineRoots_eq_norm`: `N_W(β) = ‖W β‖` for every root `β`.

Where `W(δ) = 0` continuity fails in general (`RootGauge.AffineA2`).
-/

open CoxeterMatrix

namespace Quiver

variable {σ : Type*} [Fintype σ] [DecidableEq σ] {e : σ → σ → ℕ}

/-- The roots of an affine root system with null root `δ`, as vectors of `ℝ^σ`: the integral
vectors of norm `-2` (the real roots) and `±δ`. -/
def affineRoots (e : σ → σ → ℕ) (δ : σ → ℤ) : Set (σ → ℝ) :=
  (fun v i => (v i : ℝ)) '' ({v | rootForm e v v = -2} ∪ {δ, -δ})

namespace IsAffineType

variable {δ : σ → ℤ} (h : IsAffineType e δ) (he : ∀ i j, e i j = e j i)
include h he

/-- **The roots are translates of a finite set by the multiples of `δ / δ(i₀)`.** -/
theorem affineRoots_subset_translates (i₀ : σ) :
    ∃ Φ₀ : Set (σ → ℝ), Φ₀.Finite ∧ affineRoots e δ ⊆
      {w | ∃ α ∈ Φ₀, ∃ k : ℤ, w = α + (k : ℝ) • ((δ i₀ : ℝ)⁻¹ • fun i => (δ i : ℝ))} := by
  set c := δ i₀ with hc
  have hc0 : 0 < c := h.pos i₀
  have hcR : (c : ℝ) ≠ 0 := by exact_mod_cast hc0.ne'
  let ext : ({j // j ≠ i₀} → ℤ) → σ → ℤ := fun β' j => if hj : j = i₀ then 0 else β' ⟨j, hj⟩
  have hS := (h.isFiniteType_restrict i₀).finite_setOf_le_rootForm
    (fun _ _ => he _ _) (2 * c ^ 2)
  set S' : Set (σ → ℤ) := {β | β i₀ = 0 ∧ -(2 * c ^ 2) ≤ rootForm e β β}
  have hS' : S'.Finite := (hS.image ext).subset fun β ⟨hβi, hβn⟩ => by
    refine ⟨fun a => β a, ?_, funext fun j => ?_⟩
    · change -(2 * c ^ 2) ≤ rootForm (fun a b : {j // j ≠ i₀} => e a b) (fun a => β a)
        (fun a => β a)
      rwa [← rootForm_restrict hβi]
    · by_cases hj : j = i₀
      · subst hj; simp [ext, hβi]
      · simp [ext, hj]
  let cast : (σ → ℤ) → σ → ℝ := fun v i => (v i : ℝ)
  refine ⟨(fun β => (c : ℝ)⁻¹ • cast β) '' S', hS'.image _, ?_⟩
  have h0 : (0 : σ → ℤ) ∈ S' := ⟨rfl, by simp; positivity⟩
  rintro _ ⟨v, hv, rfl⟩
  rcases hv with hv | hv
  · -- a real root
    set β := c • v - v i₀ • δ
    have hβi : β i₀ = 0 := by simp [β, hc, mul_comm]
    have hrad' : ∀ w, rootForm e w δ = 0 := fun w => by rw [rootForm_symm e he, h.radical]
    have hβn : rootForm e β β = -2 * c ^ 2 := by
      simp only [β, map_sub, map_zsmul, LinearMap.sub_apply, LinearMap.smul_apply, h.radical,
        hrad', smul_eq_mul, show rootForm e v v = -2 from hv]
      ring
    refine ⟨(c : ℝ)⁻¹ • cast β, ⟨β, ⟨hβi, by rw [hβn]; linarith⟩, rfl⟩, v i₀, ?_⟩
    funext i
    simp only [cast, β, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, Pi.add_apply, Int.cast_sub,
      Int.cast_mul]
    field_simp
    ring
  · rcases hv with rfl | rfl
    · exact ⟨0, ⟨0, h0, by funext i; simp [cast]⟩, c, by funext i; simp; field_simp⟩
    · exact ⟨0, ⟨0, h0, by funext i; simp [cast]⟩, -c, by funext i; simp; field_simp⟩

/-- **Continuity of the root gauge of an affine root system.** For a real linear map
`W : ℝ^σ → E` with `W(δ) ≠ 0`, the map `W' ↦ N_{W'}(v)`, the largest seminorm bounded by
`‖W' ·‖` on the real roots and `±δ` evaluated at `v`, is continuous at `W`. -/
theorem continuousAt_rootGauge {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {W : (σ → ℝ) →L[ℝ] E} (hW : W (fun i => (δ i : ℝ)) ≠ 0) (v : σ → ℝ) :
    ContinuousAt (fun W' : (σ → ℝ) →L[ℝ] E => RootGauge.rootGauge (affineRoots e δ)
      (fun w => ‖W' w‖) v) W := by
  rcases isEmpty_or_nonempty σ with hσ | ⟨⟨i₀⟩⟩
  · exact absurd (by rw [Subsingleton.elim (fun i => (δ i : ℝ)) 0, map_zero]) hW
  obtain ⟨Φ₀, hΦ₀, hsub⟩ := h.affineRoots_subset_translates he i₀
  refine RootGauge.continuousAt_rootGauge_of_subset_translates hΦ₀ hsub ?_ v
  rw [map_smul, norm_smul]
  exact mul_ne_zero (norm_ne_zero_iff.2 (inv_ne_zero (by exact_mod_cast (h.pos i₀).ne')))
    (norm_ne_zero_iff.2 hW)

omit h he in
/-- On the roots the root gauge is the norm of the charge: `N_W(β) = ‖W β‖`. -/
theorem _root_.Quiver.rootGauge_affineRoots_eq_norm {E : Type*} [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] (W : (σ → ℝ) →ₗ[ℝ] E) {β : σ → ℝ} (hβ : β ∈ affineRoots e δ) :
    RootGauge.rootGauge (affineRoots e δ) (fun w => ‖W w‖) β = ‖W β‖ :=
  RootGauge.rootGauge_eq_norm_of_mem W hβ

end IsAffineType

end Quiver
