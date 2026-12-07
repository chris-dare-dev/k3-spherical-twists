/-
Copyright (c) 2026 Chris Dare. All rights reserved.
Released under the MIT license.
-/
import K3Twists.AlgebraicGeometry.Surface.K3.PicardRankOne.CentralCharge
import Mathlib.Topology.Path
import Mathlib.Topology.Algebra.ConstMulAction

/-!
# The path of a letter

Let `X` be a K3 surface with `Pic X = ℤH`, `S` a spherical object with hole `h` and puncture
`P_S` in the cover of the period domain, and `ε = ±1`. To follow the filtration of an object
through the letter `T_S^{ε}` one needs a path in the cover from a point `τ` to `T_S^{-ε} τ`. Take
a path `γ` from `τ` to a point `τ₁` of the puncture, the half-turn `ρ` about `h` inside `P_S`,
which ends at `T_S^{-ε} τ₁` (the half-turn lemma for punctures, an input here), and the path
`T_S^{-ε} γ` run backwards. The concatenation runs from `τ` to `T_S^{-ε} τ`, and since the
autoequivalence covers the map `z ↦ m - k/(z - m)` of the chart (`m` the slope of `S`,
`k = 1/(dr²)`), its projection is the projection of `γ`, a half-turn about `h`, and the image of
the projection of `γ` under `z ↦ m - k/(z - m)` run backwards.

## Main definitions

* `AlgebraicGeometry.K3.PicardRankOne.letterPath`: the concatenation `γ · ρ · (g γ)⁻¹`, a path
  from `τ` to `g τ`.

## Main results

* `AlgebraicGeometry.K3.PicardRankOne.letterPath_map`: the projection of the letter path is the
  concatenation of the projections of its three legs.
* `AlgebraicGeometry.K3.PicardRankOne.proj_letterPath_third`: on the third leg the projection is
  the half-turn image `z ↦ m - k/(z - m)` of the projection of `γ`, run backwards.

## Tags

spherical twist, cover, path, half-turn, puncture
-/

noncomputable section

open Topology

namespace AlgebraicGeometry.K3.PicardRankOne

variable {Cov Γ : Type*} [TopologicalSpace Cov] [Group Γ] [MulAction Γ Cov]
  [ContinuousConstSMul Γ Cov]

/-- **The path of a letter.** For `g ∈ Γ` (the autoequivalence `T_S^{-ε}`), a path `γ` from `τ`
to `τ₁` and a path `ρ` from `τ₁` to `g τ₁` (the half-turn about the hole inside the puncture),
the path `γ`, then `ρ`, then `g γ` backwards, from `τ` to `g τ`. -/
def letterPath (g : Γ) {τ τ₁ : Cov} (γ : Path τ τ₁) (ρ : Path τ₁ (g • τ₁)) : Path τ (g • τ) :=
  γ.trans (ρ.trans (γ.map (continuous_const_smul g)).symm)

lemma letterPath_source (g : Γ) {τ τ₁ : Cov} (γ : Path τ τ₁) (ρ : Path τ₁ (g • τ₁)) :
    letterPath g γ ρ 0 = τ :=
  Path.source _

lemma letterPath_target (g : Γ) {τ τ₁ : Cov} (γ : Path τ τ₁) (ρ : Path τ₁ (g • τ₁)) :
    letterPath g γ ρ 1 = g • τ :=
  Path.target _

/-- **The projection of the letter path** is the concatenation of the projections of its three
legs. -/
theorem letterPath_map {Y : Type*} [TopologicalSpace Y] {p : Cov → Y} (hp : Continuous p)
    (g : Γ) {τ τ₁ : Cov} (γ : Path τ τ₁) (ρ : Path τ₁ (g • τ₁)) :
    (letterPath g γ ρ).map hp =
      (γ.map hp).trans ((ρ.map hp).trans (((γ.map (continuous_const_smul g)).map hp).symm)) := by
  simp only [letterPath, Path.map_trans, Path.map_symm]

/-- **The third leg projects to the half-turn image of `γ`, run backwards.** If the projection
`p` to the chart satisfies `p (g x) = m - k/(p x - m)` (the action of the twist on the chart,
`halfTurn`), then at time `t` the third leg of the letter path projects to the half-turn image of
the projection of `γ` at time `1 - t`. -/
theorem proj_letterPath_third {p : Cov → ℂ} {d : ℂ} {δ : MukaiVector ℂ} (g : Γ)
    (hg : ∀ x, p (g • x) = halfTurn d δ (p x)) {τ τ₁ : Cov} (γ : Path τ τ₁) (t : unitInterval) :
    p ((γ.map (continuous_const_smul g)).symm t) = halfTurn d δ (p (γ (unitInterval.symm t))) := by
  simp [Path.symm_apply, hg]

end AlgebraicGeometry.K3.PicardRankOne
