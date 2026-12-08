/-
Copyright (c) 2026 Chris Dare. All rights reserved.
Released under the MIT license.
-/
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import K3Twists.LinearAlgebra.Lattice.Arrangement.AbelianChart.Boundary

/-!
# Lifting a limiting period modulo rotations

The circle rotates both rows of a period frame together and preserves each component of
positive frames. When the charge orbits converge, any frame representing the limiting
charge belongs to the closure of the component containing the approximating frames.
-/

open Filter Topology Set

namespace Mukai.AbelianChart

variable {ρ : ℕ}

local notation "V" => ℂ × (Fin ρ → ℝ)

private noncomputable def rotate (u : Circle) (p : V × V) : V × V :=
  (((u : ℂ).re • p.1 - (u : ℂ).im • p.2), ((u : ℂ).im • p.1 + (u : ℂ).re • p.2))

private theorem rotate_charge (u : Circle) (p : V × V) :
    pairCharge (form ρ) (rotate u p).1 (rotate u p).2 =
      u • pairCharge (form ρ) p.1 p.2 := by
  funext v
  change _ = (u : ℂ) * _
  apply Complex.ext <;> simp [rotate, pairCharge, map_sub, map_add, LinearMap.smul_apply,
    Complex.mul_re, Complex.mul_im]
  ring

private theorem rotate_pos (u : Circle) {p : V × V} (h : IsPosPlane (form ρ) p.1 p.2) :
    IsPosPlane (form ρ) (rotate u p).1 (rotate u p).2 := by
  intro a b hab
  let c := (u : ℂ).re
  let s := (u : ℂ).im
  have heq : a • (rotate u p).1 + b • (rotate u p).2 =
      (a * c + b * s) • p.1 + (b * c - a * s) • p.2 := by dsimp [rotate, c, s]; module
  rw [heq]
  apply h
  by_contra! hcs
  have hu : c * c + s * s = 1 := u.normSq_coe
  have ha : a = 0 := by
    calc a = a * (c * c + s * s) := by rw [hu, mul_one]
         _ = (a * c + b * s) * c - (b * c - a * s) * s := by ring
         _ = 0 := by rw [hcs.1, hcs.2]; ring
  have hb : b = 0 := by
    calc b = b * (c * c + s * s) := by rw [hu, mul_one]
         _ = (a * c + b * s) * s + (b * c - a * s) * c := by ring
         _ = 0 := by rw [hcs.1, hcs.2]; ring
  exact hab.elim (· ha) (· hb)

private theorem rotate_mem_component (u : Circle)
    {p₀ : {p : V × V // IsPosPlane (form ρ) p.1 p.2}} {p : V × V}
    (hp : p ∈ Subtype.val '' connectedComponent p₀) :
    rotate u p ∈ Subtype.val '' connectedComponent p₀ := by
  obtain ⟨p, hp, rfl⟩ := hp
  let f := fun u : Circle ↦ (⟨rotate u p.val, rotate_pos u p.property⟩ :
    {p : V × V // IsPosPlane (form ρ) p.1 p.2})
  have hf : Continuous f := by dsimp [f, rotate]; fun_prop
  have h1 : f 1 = p := by apply Subtype.ext; simp [f, rotate]
  have hu : u ∈ connectedComponent (1 : Circle) := by
    rw [PreconnectedSpace.connectedComponent_eq_univ]; exact mem_univ _
  refine ⟨f u, ?_, rfl⟩
  have hfu := hf.mapsTo_connectedComponent (1 : Circle) hu
  rwa [h1, ← connectedComponent_eq hp] at hfu

/-- Read the two rows of a period frame from evaluation on the coordinate vectors. -/
private noncomputable def frameOfCharge (Z : V → ℂ) : V × V :=
  ((⟨(Z (1, 0)).re, (Z (Complex.I, 0)).re⟩, fun i ↦ -(Z (0, Pi.single i 1)).re),
   (⟨(Z (1, 0)).im, (Z (Complex.I, 0)).im⟩, fun i ↦ -(Z (0, Pi.single i 1)).im))

private theorem continuous_frameOfCharge : Continuous (frameOfCharge (ρ := ρ)) := by
  unfold frameOfCharge
  simp_rw [Complex.mk_eq_add_mul_I]
  fun_prop

private theorem frameOfCharge_pair (p : V × V) :
    frameOfCharge (pairCharge (form ρ) p.1 p.2) = p := by
  ext <;> simp [frameOfCharge, pairCharge, form_apply, Pi.single_apply]

/-- Orbit convergence on any set of lattice classes spanning the real vector space
places every representative of the limiting frame in the closure of the oriented component. -/
theorem mem_closure_component_of_tendsto_lattice_orbits {L : Type*} (f : L → V)
    (hspan : Submodule.span ℝ (range f) = ⊤)
    (p₀ : {z : V × V // IsPosPlane (form ρ) z.1 z.2}) {p : V × V} {v : ℕ → V × V}
    (hv : ∀ n, v n ∈ Subtype.val '' connectedComponent p₀)
    (hlim : Tendsto (fun n ↦ Quotient.mk (MulAction.orbitRel Circle (L → ℂ))
      (pairCharge (form ρ) (v n).1 (v n).2 ∘ f)) atTop
      (𝓝 (Quotient.mk _ (pairCharge (form ρ) p.1 p.2 ∘ f)))) :
    p ∈ closure (Subtype.val '' connectedComponent p₀) := by
  classical
  have coeff (z : V) := Finsupp.mem_span_range_iff_exists_finsupp.mp
    ((Submodule.eq_top_iff'.mp hspan) z)
  choose c hc using coeff
  let extend (Z : L → ℂ) (z : V) : ℂ := (c z).sum fun i a ↦ a • Z i
  have hcont : Continuous extend := by
    unfold extend Finsupp.sum
    fun_prop
  let charge (z : V × V) := pairCharge (form ρ) z.1 z.2 ∘ f
  have hext (z : V × V) : extend (charge z) = pairCharge (form ρ) z.1 z.2 := by
    let Z : V →ₗ[ℝ] ℂ := Complex.ofRealCLM.toLinearMap.comp (form ρ z.1) +
      Complex.I • Complex.ofRealCLM.toLinearMap.comp (form ρ z.2)
    have hZ (t : V) : Z t = pairCharge (form ρ) z.1 z.2 t := by
      simp [Z, pairCharge, mul_comm]
    funext t
    simp only [charge, extend, Finsupp.sum, Function.comp_apply, ← hZ]
    simpa only [Finsupp.sum, map_sum, map_smul] using congrArg Z (hc t)
  let π := Quotient.mk (MulAction.orbitRel Circle (L → ℂ))
  let A := range (charge ∘ v)
  let K := Subtype.val '' connectedComponent p₀
  have hcl : π (charge p) ∈ closure (π '' A) :=
    mem_closure_of_tendsto hlim (Eventually.of_forall fun n ↦ ⟨_, mem_range_self n, rfl⟩)
  have hopen := MulAction.isOpenQuotientMap_quotientMk (Γ := Circle) (T := L → ℂ)
  change charge p ∈ π ⁻¹' closure (π '' A) at hcl
  rw [hopen.isOpenMap.preimage_closure_eq_closure_preimage hopen.continuous] at hcl
  have hsub : π ⁻¹' (π '' A) ⊆ (frameOfCharge ∘ extend) ⁻¹' closure K := by
    rintro Z ⟨_, ⟨n, rfl⟩, heq⟩
    obtain ⟨u, hu⟩ := Quotient.exact heq.symm
    have hZ : charge (rotate u (v n)) = Z := by
      rw [← hu]
      funext t
      simp only [charge, Function.comp_apply, rotate_charge]
      rfl
    rw [← hZ]
    simpa [mem_preimage, Function.comp_def, hext, frameOfCharge_pair, K] using
      subset_closure (rotate_mem_component u (hv n))
  have h := (closure_minimal hsub
    (isClosed_closure.preimage (continuous_frameOfCharge.comp hcont))) hcl
  simpa [mem_preimage, Function.comp_def, hext, frameOfCharge_pair, K] using h

end Mukai.AbelianChart
