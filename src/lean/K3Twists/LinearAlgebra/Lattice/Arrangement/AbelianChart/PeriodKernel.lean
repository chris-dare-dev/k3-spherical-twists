/-
Copyright (c) 2026 Chris Dare. All rights reserved.
Released under the MIT license.
-/
import K3Twists.LinearAlgebra.Lattice.Arrangement.AbelianChart.Boundary

/-!
# Kernels of limiting periods in signature (2, ρ)

A positive semidefinite pair outside the locus of positive planes has a nonzero null
vector in its common orthogonal complement when `ρ > 0`. This includes the zero period.
Thus leaving the positive-plane domain with root hyperplanes removed forces the
limiting period to vanish on a root or on a nonzero null vector. At an interior positive
frame, projecting any negative vector off the period plane gives a negative kernel direction.
-/

open Set

namespace Mukai.AbelianChart

variable {ρ : ℕ}

local notation "V" => ℂ × (Fin ρ → ℝ)

/-- A positive semidefinite pair which does not span a positive plane annihilates a
nonzero null vector. -/
theorem exists_isotropic_pairCharge_eq_zero (hρ : 0 < ρ) {a b : V}
    (hsemi : IsPosSemidefPair (form ρ) a b) (hplane : ¬ IsPosPlane (form ρ) a b) :
    ∃ v : V, v ≠ 0 ∧ form ρ v v = 0 ∧ pairCharge (form ρ) a b v = 0 := by
  by_cases h : a ≠ 0 ∨ b ≠ 0
  · rcases (isPosSemidefPair_cases form_comm hsemi h).resolve_left hplane with
      ⟨w, c, hw, -, rfl, rfl⟩ | ⟨n, c, hn, hnn, -, rfl, rfl⟩ |
      ⟨n, w, c, τ, hn, hnn, hnw, -, -, -, rfl, rfl⟩ | ⟨hab, haa, hab₀, -⟩
    · obtain ⟨n, hn, hnn, hnw⟩ := exists_null_orthogonal_of_pos hρ w hw
      refine ⟨n, hn, hnn, ?_⟩
      simp [pairCharge, form_comm w n, hnw, LinearMap.smul_apply]
    · refine ⟨n, hn, hnn, ?_⟩
      simp [pairCharge, LinearMap.smul_apply, hnn]
    · refine ⟨n, hn, hnn, ?_⟩
      rw [pairCharge_of_eq rfl rfl, hnn, form_comm w n, hnw]
      simp
    · exact ⟨a, hab.ne_zero 0, haa, by simp [pairCharge, haa, form_comm b a, hab₀]⟩
  · push Not at h
    rcases h with ⟨rfl, rfl⟩
    exact ⟨_, fun he => one_ne_zero (congrArg Prod.fst he), (form_hyperbolic hρ).1,
      by simp [pairCharge]⟩

/-- Outside the root-hyperplane complement, a limiting positive semidefinite pair
vanishes on a root or on a nonzero null vector. -/
theorem exists_root_or_isotropic_pairCharge_eq_zero (hρ : 0 < ρ) (roots : Set V)
    {a b : V} (hsemi : IsPosSemidefPair (form ρ) a b)
    (hout : ¬ (IsPosPlane (form ρ) a b ∧ ∀ δ ∈ roots, pairCharge (form ρ) a b δ ≠ 0)) :
    (∃ δ ∈ roots, pairCharge (form ρ) a b δ = 0) ∨
    ∃ v : V, v ≠ 0 ∧ form ρ v v = 0 ∧ pairCharge (form ρ) a b v = 0 := by
  by_cases h : IsPosPlane (form ρ) a b
  · left
    simpa using not_and.mp hout h
  · exact Or.inr (exists_isotropic_pairCharge_eq_zero hρ hsemi h)

/-- In the closure of one component of positive frames, a frame outside its
root-hyperplane complement has a root or a nonzero null vector in its kernel. -/
theorem exists_root_or_isotropic_of_mem_closure_component (hρ : 0 < ρ) (roots : Set V)
    (p₀ : {p : V × V // IsPosPlane (form ρ) p.1 p.2}) {p : V × V}
    (hcl : p ∈ closure (Subtype.val '' connectedComponent p₀))
    (hout : p ∉ (Subtype.val '' connectedComponent p₀) ∩
      {z | ∀ δ ∈ roots, pairCharge (form ρ) z.1 z.2 δ ≠ 0}) :
    (∃ δ ∈ roots, pairCharge (form ρ) p.1 p.2 δ = 0) ∨
    ∃ v : V, v ≠ 0 ∧ form ρ v v = 0 ∧ pairCharge (form ρ) p.1 p.2 v = 0 := by
  apply exists_root_or_isotropic_pairCharge_eq_zero hρ roots
  · intro s t
    have hc : Continuous (fun z : V × V =>
        form ρ (s • z.1 + t • z.2) (s • z.1 + t • z.2)) := by
      simp only [form_apply]
      fun_prop
    refine (closure_minimal (t := {z : V × V |
      0 ≤ form ρ (s • z.1 + t • z.2) (s • z.1 + t • z.2)})
      ?_ (isClosed_le continuous_const hc)) hcl
    rintro _ ⟨z, -, rfl⟩
    by_cases h : s ≠ 0 ∨ t ≠ 0
    · exact (z.property s t h).le
    · push Not at h
      simp [h.1, h.2]
  · rintro ⟨hpos, hroots⟩
    have hmem : (⟨p, hpos⟩ : {z : V × V // IsPosPlane (form ρ) z.1 z.2}) ∈
        closure (connectedComponent p₀) := closure_subtype.mpr hcl
    rw [isClosed_connectedComponent.closure_eq] at hmem
    exact hout ⟨⟨_, hmem, rfl⟩, hroots⟩

end Mukai.AbelianChart

namespace Mukai

/-- Projecting a negative vector off a positive plane gives a negative vector annihilated
by the period. This works for any symmetric form, even when the ambient form is degenerate. -/
theorem exists_neg_pairCharge_eq_zero_of_posPlane {E : Type*} [AddCommGroup E] [Module ℝ E]
    [FiniteDimensional ℝ E] (B : LinearMap.BilinForm ℝ E) (hB : ∀ x y, B x y = B y x)
    {a b x : E} (hpos : IsPosPlane B a b) (hx : B x x < 0) :
    ∃ v, B v v < 0 ∧ pairCharge B a b v = 0 := by
  let U := Submodule.span ℝ {a, b}
  have hU : ∀ u ∈ U, u ≠ 0 → 0 < B u u := by
    intro u hu hu₀
    obtain ⟨s, t, rfl⟩ := Submodule.mem_span_pair.1 hu
    apply hpos
    contrapose! hu₀
    simp [hu₀.1, hu₀.2]
  have hd : Disjoint U (B.orthogonal U) := by
    refine Submodule.disjoint_def.2 fun y hy hy' => ?_
    by_contra h
    exact (hU y hy h).ne' (hy' y hy)
  have hrefl : B.IsRefl := fun x y h => by rwa [hB]
  have hc := (B.isCompl_orthogonal_iff_disjoint hrefl).2 hd
  obtain ⟨u, hu, v, hv, rfl⟩ := Submodule.mem_sup.1
    (hc.sup_eq_top ▸ Submodule.mem_top : x ∈ U ⊔ B.orthogonal U)
  have huu : 0 ≤ B u u := by
    rcases eq_or_ne u 0 with rfl | h
    · simp
    · exact (hU u hu h).le
  have huv := hv u hu
  have hau := hv a (Submodule.subset_span (by simp))
  have hbu := hv b (Submodule.subset_span (by simp))
  refine ⟨v, ?_, by simp [pairCharge, hau, hbu]⟩
  simp only [map_add, LinearMap.add_apply, hB v u, huv, zero_add, add_zero] at hx
  linarith

/-- In signature `(2, ρ)` with positive Picard rank, every positive frame annihilates a
vector of strictly negative square. -/
theorem AbelianChart.exists_neg_pairCharge_eq_zero {ρ : ℕ} (hρ : 0 < ρ)
    {a b : ℂ × (Fin ρ → ℝ)} (hpos : IsPosPlane (AbelianChart.form ρ) a b) :
    ∃ v, AbelianChart.form ρ v v < 0 ∧ pairCharge (AbelianChart.form ρ) a b v = 0 :=
  exists_neg_pairCharge_eq_zero_of_posPlane _ AbelianChart.form_comm hpos (AbelianChart.form_neg hρ)

/-- Every positive real Mukai period has a negative direction in its kernel. The vector
`(1, 0, 1)` has square `-2` and gives a negative vector to project off the period plane. -/
theorem exists_neg_realCharge_eq_zero_of_posPlane {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] (b : LinearMap.BilinForm ℝ E)
    (hb : ∀ x y, b x y = b y x)
    {a c : MukaiLattice ℝ E} (hpos : IsPosPlane (mukaiForm b) a c) :
    ∃ v, selfPairing b v < 0 ∧ realCharge b a c v = 0 := by
  have hx : mukaiForm b (1, 0, 1) (1, 0, 1) < 0 := by norm_num [pairing]
  obtain ⟨v, hv, hz⟩ := exists_neg_pairCharge_eq_zero_of_posPlane _ (mukaiForm_comm b hb) hpos hx
  refine ⟨v, (mukaiForm_self b v) ▸ hv, ?_⟩
  apply (realCharge_eq_zero_iff b).2
  simpa [pairCharge, Complex.ext_iff] using hz

end Mukai
