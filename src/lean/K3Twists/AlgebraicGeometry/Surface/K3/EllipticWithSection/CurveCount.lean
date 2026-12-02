/-
Copyright (c) 2026 Chris Dare. All rights reserved.
Released under the MIT license.
-/
import K3Twists.AlgebraicGeometry.Surface.K3.EllipticWithSection.Lattice
import K3Twists.Combinatorics.DT.CurveCount

/-!
# The local curve counts of the section of an elliptic K3 surface

On the elliptic K3 surface `X` with a section `C` (`EllipticWithSection/Lattice.lean`), the
polarization `H = C + 2F` contracts `C` (`H · C = 0`), and `C` is the only `(-2)`-curve of the
contracted configuration: an `A₁` configuration. This file builds the local curve counts
`Quiver.LocalCurveCountHypotheses` of that configuration on `X × T`:

* the intersection data are computed from the Néron–Severi lattice (`sectionExt`), and the root
  form of the configuration is the intersection form on the multiples of `C`
  (`rootForm_sectionExt`), negative definite (`isFiniteType_sectionExt`);
* the counts (`sectionCurveCount`) are the root indicator, so the count of the cycle `mC` is `-1`
  exactly at `m = 1` (`sectionCurveCount_n`).

**Which field has no geometric instance.** The field
`Quiver.LocalCurveCountHypotheses.n_eq_indicator` is met by taking the counts to be the indicator,
as the field asserts: the moduli schemes of sheaves on `X × T`, the Behrend function and the
Maulik–Toda integral are not in the library. The field has no published proof and no human
review. The configuration and its intersection matrix are not assumed: they are computed from the
lattice.
-/

open CoxeterMatrix Quiver

namespace AlgebraicGeometry.K3.EllipticWithSection

/-- **The intersection data of the contracted configuration** `{C}`: one vertex, no edges, from
the intersection numbers of distinct curves (there are none). -/
def sectionExt (_ _ : Unit) : ℕ := 0

/-- **The root form of `{C}` is the intersection form** on the multiples of `C`:
`rootForm (mC) (mC) = (mC)² = -2m²`. -/
theorem rootForm_sectionExt (v : Unit → ℤ) :
    rootForm sectionExt v v = intersection (v () • curve) (v () • curve) := by
  rw [rootForm_apply_self]
  simp [Matrix.mulVec, dotProduct, rootMatrix]
  ring

theorem isFiniteType_sectionExt : IsFiniteType sectionExt := by
  intro v hv
  have h : v () ≠ 0 := fun h => hv (funext fun u => by cases u; exact h)
  rw [rootForm_sectionExt, intersection_self]
  simp only [Prod.smul_fst, Prod.smul_snd, curve_fst, curve_snd, smul_eq_mul, mul_one, mul_zero,
    zero_sub]
  nlinarith [mul_pos (abs_pos.2 h) (abs_pos.2 h), abs_mul_abs_self (v ())]

/-- **The local curve counts of the section**, the `A₁` configuration `{C}`. -/
noncomputable def sectionCurveCount : LocalCurveCountHypotheses sectionExt :=
  LocalCurveCountHypotheses.ofIndicator (fun _ _ => rfl) (fun _ _ => Nat.zero_le 1)
    isFiniteType_sectionExt

/-- **The count of `mC` is `-1` exactly at `m = 1`**, for `m ≥ 1`. -/
theorem sectionCurveCount_n {m : ℕ} (hm : 1 ≤ m) :
    sectionCurveCount.n (Finsupp.single () m) = if m = 1 then -1 else 0 := by
  have hne : Finsupp.single () m ≠ 0 := by simp; omega
  rw [sectionCurveCount.n_eq_indicator ⟨_, hne⟩, rootForm_sectionExt]
  simp only [dimVec_apply, Finsupp.single_eq_same, intersection_self, Prod.smul_fst,
    Prod.smul_snd, curve_fst, curve_snd, smul_eq_mul, mul_one, mul_zero, zero_sub]
  congr 1
  apply propext
  constructor
  · intro h
    have : (m : ℤ) * m = 1 := by linarith
    have : m * m = 1 := by exact_mod_cast this
    nlinarith
  · rintro rfl; norm_num

end AlgebraicGeometry.K3.EllipticWithSection
