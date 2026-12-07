/-
Copyright (c) 2026 Chris Dare. All rights reserved.
Released under the MIT license.
-/
import K3Twists.CategoryTheory.MassProfile.EscapingMass
import K3Twists.LinearAlgebra.Lattice.Arrangement.AbelianChart.PeriodKernel
import K3Twists.LinearAlgebra.Lattice.Arrangement.AbelianChart.PeriodRotation
import K3Twists.LinearAlgebra.Lattice.Mukai.RootComparison

/-!
# The period of an escaping sequence with returning masses

The limit lies outside the domain of periods of the component. In signature `(2, ρ)`, a
representative of that limit in the closure of the oriented positive frames annihilates
a root or a nonzero null class. On the real Mukai lattice the limiting period modulus is
bounded by the modulus at the return point on the whole cone of nonnegative square.
-/

open Filter Topology Set Mukai
open scoped NNReal

namespace OrdinaryMassMapData

variable {X Obj Λ P : Type*} [TopologicalSpace X] [TopologicalSpace P]
  {D : OrdinaryMassMapData X Obj Λ P} {x : ℕ → X} {q : X} {w : P}

/-- An escaping sequence whose masses return cannot have a limiting period in the domain. -/
theorem not_mem_periodDomain_of_escape (hg : Tendsto (D.graph ∘ x) atTop (𝓝 (D.p q, w)))
    (he : Tendsto x atTop (cocompact X)) : w ∉ D.P₀ := by
  intro hw
  have hcl := mem_closure_of_tendsto hg (Eventually.of_forall fun n => mem_range_self (x n))
  have hq := D.eq_graph_of_mem_closure hcl hw
  subst w
  have hx : Tendsto x atTop (𝓝 q) := D.isEmbedding_graph.tendsto_nhds_iff.mpr hg
  have hout : ∀ᶠ n in atTop, x n ∉ insert q (range x) :=
    he hx.isCompact_insert_range.compl_mem_cocompact
  obtain ⟨n, hn⟩ := hout.exists
  exact hn (Or.inr (mem_range_self n))

section Signature

open Mukai.AbelianChart

variable {ρ : ℕ}

local notation "V" => ℂ × (Fin ρ → ℝ)

/-- The orbit, under a common rotation, of the charge of a frame on the given lattice. -/
noncomputable def framePeriod (f : Λ → V) (p : V × V) :
    Quotient (MulAction.orbitRel Circle (Λ → ℂ)) :=
  Quotient.mk _ (pairCharge (form ρ) p.1 p.2 ∘ f)

/-- When the geometric periods are the oriented positive frames avoiding the root hyperplanes,
an escaping sequence whose masses return has a root or a nonzero null vector in the kernel
of its limiting charge. -/
theorem exists_vanishing_class_of_escape (hρ : 0 < ρ) (roots : Set V) (f : Λ → V)
    (hspan : Submodule.span ℝ (range f) = ⊤)
    {D : OrdinaryMassMapData X Obj Λ (Quotient (MulAction.orbitRel Circle (Λ → ℂ)))}
    (p₀ : {z : V × V // IsPosPlane (form ρ) z.1 z.2}) {p : V × V}
    (hdomain : D.P₀ = framePeriod f '' ((Subtype.val '' connectedComponent p₀) ∩
      {z | ∀ δ ∈ roots, pairCharge (form ρ) z.1 z.2 δ ≠ 0}))
    (hg : Tendsto (D.graph ∘ x) atTop (𝓝 (D.p q, framePeriod f p)))
    (he : Tendsto x atTop (cocompact X)) :
    (∃ δ ∈ roots, pairCharge (form ρ) p.1 p.2 δ = 0) ∨
    ∃ v : V, v ≠ 0 ∧ form ρ v v = 0 ∧ pairCharge (form ρ) p.1 p.2 v = 0 := by
  have hmem (n : ℕ) := D.W_mem (x n)
  simp only [hdomain, mem_image, mem_inter_iff, mem_ofPred_eq] at hmem
  choose v hv heq using hmem
  have hlim : Tendsto (fun n => framePeriod f (v n)) atTop (𝓝 (framePeriod f p)) := by
    simpa only [heq] using (show Tendsto (fun n => D.W (x n)) atTop _ from hg.snd_nhds)
  apply exists_root_or_isotropic_of_mem_closure_component hρ roots p₀
    (mem_closure_component_of_tendsto_lattice_orbits f hspan p₀ (fun n => (hv n).1) hlim)
  intro hp
  apply not_mem_periodDomain_of_escape hg he
  exact hdomain.symm ▸ mem_image_of_mem _ hp

end Signature

/-- The modulus at a lattice class is independent of the common rotation of a charge. -/
noncomputable def periodModulus (δ : Λ) : Quotient (MulAction.orbitRel Circle (Λ → ℂ)) → ℝ≥0 :=
  Quotient.lift (fun Z => ‖Z δ‖₊) fun Z Y ⟨u, hu⟩ => by
    subst Z
    exact u.nnNorm_smul (Y δ)

theorem continuous_periodModulus (δ : Λ) : Continuous (periodModulus δ) :=
  continuous_quot_lift _ (continuous_apply δ).nnNorm

/-- Read root moduli continuously from a period modulo rotations. When they equal the
least masses on the component, a return of the masses bounds the limiting period on all
real classes of nonnegative square. `W` represents the limiting period, and the positive
frame `(a, c)` represents the period at the return point. -/
theorem norm_le_on_nonneg_of_mass_return {N E : Type*} [AddCommGroup N] [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {b : N →ₗ[ℤ] N →ₗ[ℤ] ℤ}
    {bE : LinearMap.BilinForm ℝ E} {f : N →+ E} (hb : ∀ y z, b y z = b z y)
    (heven : ∀ y, Even (b y y)) (hf : ∀ y z, bE (f y) (f z) = b y z)
    (hspan : Submodule.span ℝ (range f) = ⊤) {u : N} (hu : b u u ≠ 0)
    {D : OrdinaryMassMapData X Obj (MukaiLattice ℤ N)
      (Quotient (MulAction.orbitRel Circle (MukaiLattice ℤ N → ℂ)))} (W : MukaiLattice ℝ E →L[ℝ] ℂ)
    (hbE : ∀ y z, bE y z = bE z y) {a c : MukaiLattice ℝ E}
    (hpos : IsPosPlane (mukaiForm bE) a c)
    (hmod : ∀ δ, IsSpherical b δ → ∀ y,
      periodModulus δ (D.W y) = Profile.classInf D.𝒮 D.cl (D.p y) δ)
    (hfibre : ∀ δ, IsSpherical b δ → (Profile.classFibre D.𝒮 D.cl δ).Nonempty)
    (hZ : D.W q = Quotient.mk _ (realCharge bE a c ∘ realModel f))
    (hg : Tendsto (D.graph ∘ x) atTop (𝓝 (D.p q, Quotient.mk _ (W ∘ realModel f))))
    (v : MukaiLattice ℝ E)
    (hv : 0 ≤ selfPairing bE v) : ‖W v‖ ≤ ‖realCharge bE a c v‖ := by
  have hker := exists_neg_realCharge_eq_zero_of_posPlane bE hbE hpos
  apply norm_le_of_norm_le_on_roots hb heven hf hspan hu W
    (realCharge bE a c).toContinuousLinearMap hker _ v hv
  intro δ hδ
  have hle := periodModulus_le_of_tendsto_graph hg (continuous_periodModulus δ).continuousAt
    (hmod δ hδ) (hfibre δ hδ)
  rw [hZ] at hle
  exact hle

end OrdinaryMassMapData
