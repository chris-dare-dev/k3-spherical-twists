/-
Copyright (c) 2026 Chris Dare. All rights reserved.
Released under the MIT license.
-/
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Topology.Connected.Basic

/-!
# Half-turns, full turns and meridians in a covering space

Let `p : E → X` be a covering map, `ν : X → X` a continuous map of the base and `T : E → E` a
continuous map **over `ν`**: `p ∘ T = ν ∘ p`. In the application `E` is a connected component of
the stability conditions over a punctured disc `0 < |z| ≤ ρ` in the normal disc of a root
hyperplane, `p` the co-ordinate `z`, `T` the action of the spherical twist `T_S` of a spherical
object `S` of the root class, and `ν(z) = -z`: the twist acts on central charges by the reflection
in the root, which acts on the normal disc by `z ↦ -z`.

* `IsCoveringMap.liftPath_map_eq_comp`: lifting is equivariant. The lift of `ν ∘ γ` from `T e` is
  `T` applied to the lift of `γ` from `e`.
* `IsCoveringMap.liftPath_trans_map_apply_one`: **two half-turns make the square.** Let `γ` be a
  path from `y₀` to `y₁` with `ν y₀ = y₁`, `ν y₁ = y₀` (the counterclockwise semicircle from `-r`
  to `r`; then `ν ∘ γ` is the semicircle from `r` back to `-r`, and `γ` followed by `ν ∘ γ` is the
  counterclockwise circle). If the lift of `γ` from `e` ends at `T e` (the half-turn acts by the
  twist), then the lift of the circle from `e` ends at `T (T e)`.
* `IsCoveringMap.liftPath_apply_one_of_symm`: **the reverse half-turn.** Let `T'` lie over `ν`,
  let the lift of `γ` from `e` end at `e₁` with `T' e₁ = e`, and let `γ'` be `ν ∘ γ` run
  backwards. Then the lift of `γ'` from `e` ends at `T' e`. With `T'` the inverse twist and `γ`
  the counterclockwise semicircle from `-r` to `r`, `γ'` is the clockwise one: the clockwise
  half-turn follows from the counterclockwise one.
* `mapsTo_connectedComponentIn_of_mem`: **the twist preserves the component.** If `T` is
  continuous, maps `Q` into itself on a connected component `V` of `Q`, and maps one point of `V`
  into `V`, then it maps `V` into `V`. With `Q` the inverse image of the punctured disc and the
  half-turn, the endpoint of the lift of `γ` from `e ∈ V` is `T e ∈ V`; with `Q` the whole space,
  the same lemma says that `T` preserves the connected component which contains `V`.
* `IsCoveringMap.liftPath_meridian_apply_one_eq`: **a circuit acts by the same map at every base
  point.** Let `ℓ : I × X → X` be a continuous family of loops (`ℓ(0, y) = ℓ(1, y) = y`, a
  meridian through every point of the base) and `g : E → E` continuous with `p ∘ g = p`. If `E` is
  connected and the lift of the meridian through `p e₁` from `e₁` ends at `g e₁`, then for every
  `e` the lift of the meridian through `p e` from `e` ends at `g e`. The family of lifts is
  continuous by the homotopy lifting property, and two lifts of `p` through a covering which agree
  at one point of a connected space agree everywhere.
* `IsCoveringMap.liftPath_meridian_apply_one_eq_sq`: the two together. If the meridian through
  `p e₁` is homotopic, relative to its endpoints, to `γ` followed by `ν ∘ γ`, the lift of `γ`
  from `e₁` ends at `T e₁`, and `ν ∘ ν = id`, then every meridian lifts to a path from `e` to
  `T (T e)`.
-/

open Set Function

namespace IsCoveringMap

variable {E X : Type*} [TopologicalSpace E] [TopologicalSpace X] {p : E → X}
  (cov : IsCoveringMap p)
include cov

open unitInterval

/-- **Lifting is equivariant.** If `T` lies over `ν` (`p ∘ T = ν ∘ p`), the lift of `ν ∘ γ` from
`T e` is `T` applied to the lift of `γ` from `e`. -/
theorem liftPath_map_eq_comp {T : E → E} (hT : Continuous T) {ν : X → X} (hν : Continuous ν)
    (hTν : p ∘ T = ν ∘ p) (γ : C(I, X)) (e : E) (γ_0 : γ 0 = p e)
    (γ_0' : (ContinuousMap.comp ⟨ν, hν⟩ γ) 0 = p (T e)) :
    cov.liftPath (ContinuousMap.comp ⟨ν, hν⟩ γ) (T e) γ_0' =
      ContinuousMap.comp ⟨T, hT⟩ (cov.liftPath γ e γ_0) := by
  refine ((cov.eq_liftPath_iff' _).mpr ⟨?_, ?_⟩).symm
  · ext t
    have h1 := congr_fun hTν (cov.liftPath γ e γ_0 t)
    have h2 := congr_fun (cov.liftPath_lifts γ e γ_0) t
    simp only [comp_apply] at h1 h2
    simp [h1, h2]
  · simp [cov.liftPath_zero]

/-- **Two half-turns make the square.** Let `T` lie over `ν`, let `γ` be a path from `y₀` to `y₁`
with `ν y₀ = y₁` and `ν y₁ = y₀`, and let `e` lie over `y₀`. If the lift of `γ` from `e` ends at
`T e`, then the lift of `γ` followed by `ν ∘ γ` (a path from `y₀` back to `y₀`) ends at
`T (T e)`. -/
theorem liftPath_trans_map_apply_one {T : E → E} (hT : Continuous T) {ν : X → X}
    (hν : Continuous ν) (hTν : p ∘ T = ν ∘ p) {y₀ y₁ : X} (h₀ : ν y₀ = y₁) (h₁ : ν y₁ = y₀)
    (γ : Path y₀ y₁) {e : E} (hpe : y₀ = p e)
    (hhalf : cov.liftPath γ e (γ.source.trans hpe) 1 = T e) :
    cov.liftPath (γ.trans ((γ.map hν).cast h₀.symm h₁.symm)) e (by simpa) 1 = T (T e) := by
  rw [cov.liftPath_trans hpe]
  simp only [ContinuousMap.coe_ofClass, Path.trans_apply]
  norm_num
  set Γ := cov.liftPath γ e (γ.source.trans hpe)
  -- the second lift is `T ∘ Γ`
  have hsecond : cov.liftPath ((γ.map hν).cast h₀.symm h₁.symm) (Γ 1)
      (by simpa using congr($(cov.liftPath_lifts γ e (γ.source.trans hpe)) 1).symm) =
      ContinuousMap.comp ⟨T, hT⟩ Γ := by
    refine ((cov.eq_liftPath_iff' _).mpr ⟨?_, ?_⟩).symm
    · ext t
      have h1 := congr_fun hTν (Γ t)
      have h2 := congr_fun (cov.liftPath_lifts γ e (γ.source.trans hpe)) t
      simp only [comp_apply] at h1 h2
      simp [Γ, h1, h2]
    · simp [Γ, cov.liftPath_zero, hhalf]
  rw [hsecond]
  simp [Γ, hhalf]

/-- **The reverse half-turn.** Let `T'` lie over `ν` (`p ∘ T' = ν ∘ p`), let the lift of `γ`
from `e` end at `e₁` with `T' e₁ = e`, and let `γ'` be `ν ∘ γ` run backwards:
`γ'(t) = ν (γ (1 - t))`. Then the lift of `γ'` from `e` ends at `T' e`: it is `T'` applied to the
lift of `γ` run backwards. -/
theorem liftPath_apply_one_of_symm {T' : E → E} (hT' : Continuous T') {ν : X → X}
    (hT'ν : p ∘ T' = ν ∘ p) (γ γ' : C(I, X)) (hγ' : ∀ t, γ' t = ν (γ (σ t))) {e e₁ : E}
    (γ_0 : γ 0 = p e) (hhalf : cov.liftPath γ e γ_0 1 = e₁) (he₁ : T' e₁ = e)
    (γ'_0 : γ' 0 = p e) : cov.liftPath γ' e γ'_0 1 = T' e := by
  set L := cov.liftPath γ e γ_0
  have hrev : (ContinuousMap.comp ⟨T', hT'⟩ L).comp ⟨σ, continuous_symm⟩ =
      cov.liftPath γ' e γ'_0 := by
    refine (cov.eq_liftPath_iff' _).mpr ⟨?_, ?_⟩
    · ext t
      have h1 := congr_fun hT'ν (L (σ t))
      have h2 := congr_fun (cov.liftPath_lifts γ e γ_0) (σ t)
      simp only [comp_apply] at h1 h2
      simp [h1, h2, hγ', L]
    · simp [L, hhalf, he₁]
  rw [← hrev]
  simp [L, cov.liftPath_zero]

omit cov in
/-- **A map which sends one point of a connected component back into it preserves the
component.** If `T` is continuous, maps the connected component `V` of `Q` containing `x₀` into
`Q`, and maps one point of `V` into `V`, then it maps `V` into `V`. -/
theorem _root_.mapsTo_connectedComponentIn_of_mem {α : Type*} [TopologicalSpace α] {T : α → α}
    (hT : Continuous T) {Q : Set α} {x₀ : α}
    (hQ : MapsTo T (connectedComponentIn Q x₀) Q) {x₁ : α} (hx₁ : x₁ ∈ connectedComponentIn Q x₀)
    (hTx₁ : T x₁ ∈ connectedComponentIn Q x₀) :
    MapsTo T (connectedComponentIn Q x₀) (connectedComponentIn Q x₀) := by
  have hpre : IsPreconnected (T '' connectedComponentIn Q x₀) :=
    isPreconnected_connectedComponentIn.image T hT.continuousOn
  have hsub := hpre.subset_connectedComponentIn ⟨x₁, hx₁, rfl⟩ (image_subset_iff.2 hQ)
  rw [← connectedComponentIn_eq hTx₁] at hsub
  exact image_subset_iff.1 hsub

omit cov in
/-- **A map which sends one point of a connected component into it preserves the component**, for
the connected components of the whole space. -/
theorem _root_.mapsTo_connectedComponent_of_mem {α : Type*} [TopologicalSpace α] {T : α → α}
    (hT : Continuous T) {x₀ x₁ : α} (hx₁ : x₁ ∈ connectedComponent x₀)
    (hTx₁ : T x₁ ∈ connectedComponent x₀) :
    MapsTo T (connectedComponent x₀) (connectedComponent x₀) := by
  rw [← connectedComponentIn_univ] at hx₁ hTx₁ ⊢
  exact mapsTo_connectedComponentIn_of_mem hT (fun _ _ ↦ mem_univ _) hx₁ hTx₁

/-- The **meridian** through `y` of a family of loops `ℓ : I × X → X`: the path `t ↦ ℓ(t, y)`. -/
def meridian (ℓ : C(I × X, X)) (y : X) : C(I, X) :=
  ℓ.comp ((ContinuousMap.id I).prodMk (.const I y))

omit cov in
@[simp]
theorem meridian_apply (ℓ : C(I × X, X)) (y : X) (t : I) : meridian ℓ y t = ℓ (t, y) := rfl

/-- **A circuit acts by the same map at every base point.** Let `ℓ` be a continuous family of
loops, `ℓ(0, y) = ℓ(1, y) = y`, and `g : E → E` continuous with `p ∘ g = p`. If `E` is connected
and the lift of the meridian through `p e₁` from `e₁` ends at `g e₁`, then for every `e` the lift
of the meridian through `p e` from `e` ends at `g e`. -/
theorem liftPath_meridian_apply_one_eq [PreconnectedSpace E] (ℓ : C(I × X, X))
    (hℓ₀ : ∀ y, ℓ (0, y) = y) (hℓ₁ : ∀ y, ℓ (1, y) = y) {g : E → E} (hg : Continuous g)
    (hpg : p ∘ g = p) {e₁ : E} (he₁ : cov.liftPath (meridian ℓ (p e₁)) e₁ (hℓ₀ _) 1 = g e₁)
    (e : E) : cov.liftPath (meridian ℓ (p e)) e (hℓ₀ _) 1 = g e := by
  -- the family of lifts of all meridians, continuous by homotopy lifting
  set H : C(I × E, X) := ℓ.comp ((ContinuousMap.id I).prodMap ⟨p, cov.continuous⟩)
  have H_0 : ∀ a, H (0, a) = p (ContinuousMap.id E a) := fun a ↦ by simp [H, hℓ₀]
  set F := cov.liftHomotopy H (ContinuousMap.id E) H_0
  have hF : ∀ a, F (1, a) = cov.liftPath (meridian ℓ (p a)) a (hℓ₀ _) 1 := fun a ↦ by
    have : F.comp ((ContinuousMap.id I).prodMk (.const I a)) =
        cov.liftPath (meridian ℓ (p a)) a (hℓ₀ _) := by
      refine (cov.eq_liftPath_iff' _).mpr ⟨?_, ?_⟩
      · ext t
        exact congr_fun (cov.liftHomotopy_lifts H (ContinuousMap.id E) H_0) (t, a)
      · exact cov.liftHomotopy_zero H (ContinuousMap.id E) H_0 a
    rw [← this]; rfl
  have hcont : Continuous fun a ↦ F (1, a) := F.continuous.comp (Continuous.prodMk_right 1)
  have hlift : p ∘ (fun a ↦ F (1, a)) = p ∘ g := by
    rw [hpg]
    ext a
    have : p (F (1, a)) = ℓ (1, p a) :=
      congr_fun (cov.liftHomotopy_lifts H (ContinuousMap.id E) H_0) (1, a)
    rw [comp_apply, this, hℓ₁]
  have heq := cov.eq_of_comp_eq hcont hg hlift e₁ (by rw [hF]; exact he₁)
  rw [← hF]
  exact congr_fun heq e

/-- **A circuit about the hole acts by the square of the half-turn.** Let `T` lie over an
involution `ν` of the base, `ℓ` a continuous family of loops, `E` connected, `γ` a path from
`y₀ = p e₁` to `y₁` with `ν y₀ = y₁`, `ν y₁ = y₀`, and suppose that the meridian through `y₀` is
homotopic relative to its endpoints to `γ` followed by `ν ∘ γ`. If the lift of `γ` from `e₁` ends
at `T e₁`, then for every `e` the lift of the meridian through `p e` from `e` ends at `T (T e)`. -/
theorem liftPath_meridian_apply_one_eq_sq [PreconnectedSpace E] {T : E → E} (hT : Continuous T)
    {ν : X → X} (hν : Continuous ν) (hTν : p ∘ T = ν ∘ p) (hνν : ∀ y, ν (ν y) = y)
    (ℓ : C(I × X, X)) (hℓ₀ : ∀ y, ℓ (0, y) = y) (hℓ₁ : ∀ y, ℓ (1, y) = y) {y₀ y₁ : X}
    (h₀ : ν y₀ = y₁) (h₁ : ν y₁ = y₀) (γ : Path y₀ y₁) {e₁ : E} (hpe : y₀ = p e₁)
    (hhom : (meridian ℓ (p e₁)).HomotopicRel
      (γ.trans ((γ.map hν).cast h₀.symm h₁.symm) : C(I, X)) {0, 1})
    (hhalf : cov.liftPath γ e₁ (γ.source.trans hpe) 1 = T e₁) (e : E) :
    cov.liftPath (meridian ℓ (p e)) e (hℓ₀ _) 1 = T (T e) := by
  have hpTT : p ∘ (T ∘ T) = p := by
    ext a
    have h1 := congr_fun hTν (T a)
    have h2 := congr_fun hTν a
    simp only [comp_apply] at h1 h2 ⊢
    rw [h1, h2, hνν]
  refine cov.liftPath_meridian_apply_one_eq ℓ hℓ₀ hℓ₁ (hT.comp hT) hpTT (e₁ := e₁) ?_ e
  rw [cov.liftPath_apply_one_eq_of_homotopicRel hhom e₁ (hℓ₀ _) (by simpa)]
  exact cov.liftPath_trans_map_apply_one hT hν hTν h₀ h₁ γ hpe hhalf

end IsCoveringMap
