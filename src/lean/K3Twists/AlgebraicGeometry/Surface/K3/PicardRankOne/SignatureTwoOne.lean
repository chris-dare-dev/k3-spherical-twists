/-
Copyright (c) 2026 Chris Dare. All rights reserved.
Released under the MIT license.
-/
import K3Twists.AlgebraicGeometry.Surface.K3.PicardRankOne.AnisotropicWall
import K3Twists.AlgebraicGeometry.Surface.K3.PicardRankOne.PhaseSemigroup
import K3Twists.CategoryTheory.Triangulated.StabilityCondition.WallStep.SignatureTwoOne

/-!
# Picard rank one as an instance of the signature-`(2, 1)` wall layer

For `d > 0` the real Mukai form `2dcc' - rs' - r's` on `ℝ ⊕ ℝH ⊕ ℝ` has signature `(2, 1)`
(`sigPos_mukaiForm_eq_two`), so the integral Mukai lattice of a K3 surface of Picard rank one,
with `MukaiVector.toReal`, is a real model of signature `(2, 1)`
(`signatureTwoOneModel_mukaiForm`). An additive charge on the integral lattice extends to a
real-linear charge on the real one (`extendCharge`).

So a wall with the Picard-rank-one inputs (`RankOneWall`) satisfies the inputs of the general
layer (`RankOneWall.signatureTwoOneWall`), and the general theorems apply to it: two sphere types
of one phase pair to at least `3` (`RankOneWall.three_le_pairing`), and two roots `t ≠ ±s` of the
Mukai lattice of Picard rank one pair to at least `3` in absolute value
(`MukaiVector.three_le_abs_pairing`), which with `MukaiVector.eq_neg_of_pairing_eq_two` (two roots
of pairing `2` are opposite) is now a consequence of the signature alone.

## Main results

* `sigPos_mukaiForm_eq_two`, `signatureTwoOneModel_mukaiForm`: the Mukai lattice of Picard rank
  one is a lattice of signature `(2, 1)`.
* `RankOneWall.signatureTwoOneWall`: a rank-one wall satisfies the general inputs.
* `RankOneWall.three_le_pairing`, `MukaiVector.three_le_abs_pairing`: pairings of at least `3`.

## Tags

K3 surface, Picard rank one, signature, wall
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Triangulated MukaiVector

universe w u

namespace AlgebraicGeometry.K3.PicardRankOne

/-- **The real Mukai form of Picard rank one has signature `(2, 1)`** for `d > 0`: `(0, 1, 0)`
and `(1, 0, -1)` span a positive-definite plane, and `(1, 0, 1)` has square `-2`. -/
lemma sigPos_mukaiForm_eq_two {d : ℝ} (hd : 0 < d) : sigPos (mukaiForm d).toQuadraticMap = 2 := by
  refine le_antisymm (sigPos_mukaiForm_le d) ?_
  refine Mukai.le_sigPos_of_forall_pos (mukaiForm d)
    ![(⟨0, 1, 0⟩ : MukaiVector ℝ), ⟨1, 0, -1⟩] fun g hg => ?_
  have hg' : g 0 ≠ 0 ∨ g 1 ≠ 0 := by
    by_contra h
    push Not at h
    exact hg (funext fun i => by fin_cases i <;> simp [h.1, h.2])
  have e : ∑ i, g i • (![(⟨0, 1, 0⟩ : MukaiVector ℝ), ⟨1, 0, -1⟩] i) =
      ⟨g 1, g 0, -g 1⟩ := by
    ext <;> simp [Fin.sum_univ_two]
  rw [e, mukaiForm_apply]
  simp only [pairing]
  rcases hg' with h | h
  · have := sq_pos_of_ne_zero h
    nlinarith [sq_nonneg (g 1)]
  · have := sq_pos_of_ne_zero h
    nlinarith [sq_nonneg (g 0)]

/-- **The Mukai lattice of Picard rank one is a lattice of signature `(2, 1)`**, with its real
model `MukaiVector ℝ`. -/
theorem signatureTwoOneModel_mukaiForm {d : ℤ} (hd : 0 < d) :
    Mukai.SignatureTwoOneModel (mukaiForm d) (mukaiForm (d : ℝ)) toRealHom where
  symm := mukaiForm_comm _
  finrank_eq := finrank_mukaiVector
  sigPos_eq := sigPos_mukaiForm_eq_two (by exact_mod_cast hd)
  form_eq x y := pairing_toReal d x y

/-- The real-linear extension `(r, c, s) ↦ rZ(1, 0, 0) + cZ(0, 1, 0) + sZ(0, 0, 1)` of an
additive charge on the integral Mukai lattice. -/
def extendCharge (Z : MukaiVector ℤ →+ ℂ) : MukaiVector ℝ →ₗ[ℝ] ℂ where
  toFun w := w.r * Z ⟨1, 0, 0⟩ + w.c * Z ⟨0, 1, 0⟩ + w.s * Z ⟨0, 0, 1⟩
  map_add' x y := by
    simp only [add_r, add_c, add_s, Complex.ofReal_add]
    ring
  map_smul' a x := by
    simp only [smul_r, smul_c, smul_s, Complex.ofReal_mul, RingHom.id_apply, Complex.real_smul]
    ring

theorem extendCharge_toReal (Z : MukaiVector ℤ →+ ℂ) (x : MukaiVector ℤ) :
    extendCharge Z x.toReal = Z x := by
  have e : x = x.r • (⟨1, 0, 0⟩ : MukaiVector ℤ) + x.c • ⟨0, 1, 0⟩ + x.s • ⟨0, 0, 1⟩ := by
    ext <;> simp
  conv_rhs => rw [e]
  simp only [map_add, map_zsmul, zsmul_eq_mul, extendCharge, LinearMap.coe_mk, AddHom.coe_mk,
    toReal_r, toReal_c, toReal_s, Complex.ofReal_intCast]

variable {C : Type u} [Category.{w} C] [HasZeroObject C] [HasShift C ℤ]
  [Preadditive C] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]
  {b : MukaiBudget C} {d : ℤ} {v : K₀ C →+ MukaiVector ℤ}
  {carrier : Slicing C → ObjectProperty C} {t₁ t₂ : Slicing C}

/-- **A wall in Picard rank one satisfies the inputs of the signature-`(2, 1)` layer**, for
`d > 0`: the real model is `MukaiVector ℝ` and the real charge is the linear extension of the
wall's charge. -/
theorem RankOneWall.signatureTwoOneWall {W : WallStep b (mukaiForm d) v carrier t₁ t₂}
    (hd : 0 < d) (hW : RankOneWall W) :
    W.SignatureTwoOneWall (mukaiForm (d : ℝ)) toRealHom where
  model := signatureTwoOneModel_mukaiForm hd
  isRoot := hW.isRoot
  pairing_nonneg := hW.pairing_nonneg
  charge := ⟨extendCharge W.wall.Z, fun x => (extendCharge_toReal _ x).symm, fun u => by
    obtain ⟨x, hx⟩ := hW.charge_not_collinear u
    exact ⟨x.toReal, fun r h => hx r (by rwa [extendCharge_toReal] at h)⟩⟩

/-- **Two stable spheres of one phase that are not isomorphic pair to at least `3`** in Picard
rank one. -/
theorem RankOneWall.three_le_pairing {W : WallStep b (mukaiForm d) v carrier t₁ t₂}
    (hd : 0 < d) (hW : RankOneWall W) {φ : ℝ} {S T : C} (hS : W.IsSphere φ S)
    (hT : W.IsSphere φ T) (hST : ¬Nonempty (S ≅ T)) :
    3 ≤ pairing d (classOf C v S) (classOf C v T) :=
  (hW.signatureTwoOneWall hd).three_le_pairing hS hT hST

end AlgebraicGeometry.K3.PicardRankOne

namespace MukaiVector

open AlgebraicGeometry.K3.PicardRankOne

/-- **Two roots `t ≠ ±s` of the Mukai lattice of Picard rank one pair to at least `3` in
absolute value**, for `d > 0`: the signature-`(2, 1)` bound
(`Mukai.SignatureTwoOneModel.three_le_abs`). -/
theorem three_le_abs_pairing {d : ℤ} (hd : 0 < d) {s t : MukaiVector ℤ} (hs : IsRoot d s)
    (ht : IsRoot d t) (hts : t ≠ s) (hts' : t ≠ -s) : 3 ≤ |pairing d s t| :=
  (signatureTwoOneModel_mukaiForm hd).three_le_abs hs ht (fun h => hts (toReal_injective h))
    fun h => hts' (toReal_injective (h.trans (map_neg toRealHom s).symm))

end MukaiVector
