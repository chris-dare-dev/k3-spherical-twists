/-
Copyright (c) 2026 Chris Dare. All rights reserved.
Released under the MIT license.
-/
import K3Twists.CategoryTheory.Triangulated.StabilityCondition.K3Type.Examples
import K3Twists.CategoryTheory.Triangulated.StabilityCondition.Compactification.FiniteFibre

/-!
# Models of the K3-type and finite-fibre hypotheses

* `RowData` holds for the form `x₁y₁ + x₂y₂ - x₃y₃` of signature `(2, 1)` on `ℝ³` with rows
  `e₁, e₂`; the formula for the gauge then gives `N_W(e₃) = 1`.
* `Inputs`, `AbelianInputs` and `FiniteFibre.Setting` hold together on trivial data, so the
  theorems proved from them are not vacuous for want of a model.

Built by `lake test`.
-/

noncomputable section

namespace K3TypeModel

open PositiveConeGauge K3Type

/-- The form `x₁y₁ + x₂y₂ - x₃y₃` on `ℝ × ℝ × ℝ`. -/
def form : LinearMap.BilinForm ℝ (ℝ × ℝ × ℝ) :=
  LinearMap.mk₂ ℝ (fun x y => x.1 * y.1 + x.2.1 * y.2.1 - x.2.2 * y.2.2)
    (fun _ _ _ => by simp; ring) (fun _ _ _ => by simp; ring)
    (fun _ _ _ => by simp; ring) (fun _ _ _ => by simp; ring)

@[simp] theorem form_apply (x y : ℝ × ℝ × ℝ) :
    form x y = x.1 * y.1 + x.2.1 * y.2.1 - x.2.2 * y.2.2 := rfl

/-- The charge `v ↦ v₁ + i v₂`. -/
def charge : (ℝ × ℝ × ℝ) →ₗ[ℝ] ℂ where
  toFun v := ⟨v.1, v.2.1⟩
  map_add' _ _ := by apply Complex.ext <;> simp
  map_smul' _ _ := by apply Complex.ext <;> simp

/-- The rows `e₁` and `e₂` are orthogonal of length one, and the form is negative on `e₃`. -/
def rowData : RowData form charge where
  a := (1, 0, 0)
  b := (0, 1, 0)
  c := 1
  c_pos := one_pos
  symm _ _ := by simp; ring
  a_sq := by simp
  b_sq := by simp
  a_b := by simp
  W_apply v := by simp [charge]
  nonpos_of_orthogonal w h₁ h₂ := by
    simp at h₁ h₂
    simp [h₁, h₂]
    nlinarith [sq_nonneg w.2.2]

/-- The gauge at `e₃`, a vector of square `-1` with zero charge, is `1`. -/
example (hΔ : ∀ δ ∈ (∅ : Set (ℝ × ℝ × ℝ)), -δ ∈ (∅ : Set (ℝ × ℝ × ℝ))) :
    gauge form ∅ hΔ rowData.exists_pos charge (0, 0, 1) ^ 2 = 1 := by
  rw [gauge_sq_eq rowData hΔ]
  simp [charge, rowData, Complex.ext_iff]

/-- Trivial class data: no stability conditions. -/
def emptyData : ClassData Empty Unit ℝ where
  ι := 0
  Z e := e.elim
  IsStableClass e _ := e.elim
  IsSemistableClass e _ := e.elim
  Z_ne_zero e := e.elim

/-- The inputs hold on trivial data. -/
theorem inputs : Inputs emptyData (LinearMap.mul ℝ ℝ) where
  even _ := ⟨0, by simp [emptyData]⟩
  isPositivePlane e := e.elim
  neg_two_le e := e.elim
  nsmul e := e.elim
  exists_primitive _ hw := (hw (Subsingleton.elim _ _)).elim
  dense_semistable _ _ _ := by simp [Set.eq_univ_of_forall (fun e : Empty => e.elim)]
  semistable_of_dense _ _ e := e.elim

example : IsOfK3Type emptyData (LinearMap.mul ℝ ℝ) (roots emptyData (LinearMap.mul ℝ ℝ)) :=
  inputs.isOfK3Type

/-- The abelian inputs hold on trivial data. -/
theorem abelianInputs : AbelianInputs emptyData (LinearMap.mul ℝ ℝ) where
  isPositivePlane e := e.elim
  ext_one e := e.elim
  nsmul e := e.elim
  neg e := e.elim
  exists_primitive _ hw := (hw (Subsingleton.elim _ _)).elim
  semistable_or_neg e := e.elim

example : IsOfK3Type emptyData (LinearMap.mul ℝ ℝ) ∅ := abelianInputs.isOfK3Type

/-- The finite-fibre setting on one object and one stability condition, with no nonzero
morphisms. -/
def trivialSetting : FiniteFibre.Setting Unit Unit Unit Unit where
  shift _ E := E
  shift_zero _ := rfl
  shift_add _ _ _ := rfl
  smul_shift _ _ _ := rfl
  homNZ _ _ _ := False
  homNZ_shift _ _ _ _ _ := Iff.rfl
  homNZ_smul _ _ _ _ := Iff.rfl
  finite_homNZ _ _ := by simp
  Z _ := ()
  Z_smul _ _ := rfl
  mass _ _ := 1
  mass_smul _ _ _ := rfl
  sh _ := ()
  sh_add _ _ := rfl
  sh_zero := rfl
  sh_smul_obj _ _ := rfl
  sh_comm _ _ := rfl

end K3TypeModel
