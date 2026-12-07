/-
Copyright (c) 2026 Chris Dare. All rights reserved.
Released under the MIT license.
-/
import K3Twists.AlgebraicGeometry.Surface.K3.PicardRankOne.TwoChambers
import K3Twists.AlgebraicGeometry.Surface.K3.PicardRankOne.VisibilityOnCover

/-!
# The two chambers of a line bundle: stability on the cover

Let `X` be a K3 surface with `Pic X = ℤH`, `H² = 2d`, `L = 𝒪_X(kH)`, `S = L[1]`, and let `σ` lie
over `z = u + ia` with `a > 1/√d`, that is `1 < d · height p` for the point `p` of `σ`. This file
combines the clear sight lines of `TwoChambers.lean` with the visibility criteria of
`VisibilityHypotheses`:

* `VisibilityHypotheses.twoChambers_stable`: if `σ` lies on the geometric sheet, `𝒪_x` is stable
  at `σ`; if `σ` sees the marking of `S`, `S` is stable at `σ`; and off the wall `u = k`, a point
  image `G 𝒪_x` whose class has cusp `k`, such as `T_S⁻¹(𝒪_x)` and `T_S(𝒪_x)`, is stable at `σ`
  as soon as `G⁻¹σ` lies on the geometric sheet.

The three sheet conditions are hypotheses: on the cover they are the statement that the lifts of
the relevant sight lines start on the right sheet, which the half-turn about the hole of `S`
gives and which is not formalized here. The order of the phases, the Harder–Narasimhan
filtration of `T_S(𝒪_x)` and the wall `u = k` are not part of this file.

## Tags

K3 surface, Picard rank one, visibility, spherical twist, line bundle
-/

noncomputable section

namespace AlgebraicGeometry.K3.PicardRankOne.VisibilityHypotheses

open MukaiVector

variable {Obj Stab Mark Γ : Type*} [AddAction ℤ Obj] [TopologicalSpace Stab] [Group Γ]
  [MulAction Γ Obj] [MulAction Γ Stab] (I : VisibilityHypotheses Obj Stab Mark Γ)

/-- **The stable objects of the two chambers.** Let `σ` lie over a point of height `h` with
`1 < d h`.

1. If `σ` lies on the geometric sheet, the skyscraper sheaf `𝒪_x` is stable at `σ`.
2. If `S` is spherical with a class of rank `±1` (a shifted line bundle) and `σ` sees its
   marking, `S` is stable at `σ`.
3. If the class of `G 𝒪_x` has nonzero rank and cusp at the integer `k`, the abscissa of the point
   of `σ` is not `k`, and `G⁻¹σ` lies on the geometric sheet, then `G 𝒪_x` is stable at `σ`. -/
theorem twoChambers_stable {σ : Stab} (h : 1 < I.d * height (I.base σ))
    (hsheet : I.OnGeometricSheet σ) {S : Obj} (hS : I.Spherical S) (hr : (I.posClass S).r = 1)
    (hsees : I.Sees σ (I.marking hS)) (G : Γ) {k : ℤ} (hGr : (I.cl (G • I.point)).r ≠ 0)
    (hGk : ((I.cl (G • I.point)).c : ℝ) / (I.cl (G • I.point)).r = k)
    (hGsheet : I.OnGeometricSheet (G⁻¹ • σ)) (hk : (I.base σ).1 ≠ k) :
    I.Stable σ I.point ∧ I.Stable σ S ∧ I.Stable σ (G • I.point) := by
  refine ⟨?_, ?_, ?_⟩
  · have := (I.stable_smul_point_iff_rayClear 1 σ).2
      ⟨by simpa using hsheet, by simpa using rayClear_of_one_lt I.d_pos h⟩
    simpa using this
  · exact (I.stable_iff_segmentClear_and_sees hS).2
      ⟨segmentClear_of_one_lt I.d_pos (I.isRoot_posClass hS) hr h, hsees⟩
  · refine (I.stable_smul_point_iff_cuspClear G σ hGr).2 ⟨hGsheet, ?_⟩
    rw [hGk]
    exact cuspClear_of_one_lt I.d_pos h hk

end AlgebraicGeometry.K3.PicardRankOne.VisibilityHypotheses
