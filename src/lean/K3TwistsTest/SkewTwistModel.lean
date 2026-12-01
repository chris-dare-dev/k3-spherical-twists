/-
Copyright (c) 2026 Chris Dare. All rights reserved.
Released under the MIT license.
-/
import K3Twists.GroupTheory.GroupAction.TwistSystem.RunBound
import K3Twists.LinearAlgebra.Matrix.SpecialLinearGroup.DeckRepresentation

/-!
# The skew model: line bundles of degrees `0, 3, 6` on an elliptic curve

On an elliptic curve the Euler form is the skew form `χ(E, F) = det(v(E), v(F))` of the vectors
`v = (rank, degree)`, and a line bundle of degree `d` has vector `(1, d)`. Take the three line
bundles of degrees `0, 3, 6`, `v_c = (1, 3c)`, and let the free group on three letters act on
`ℤ²` through the twists `ρ(T_i) v = v - det(v_i, v) v_i` (`DoublePlaneDeck.rep`). With the count
`h(u, v) = |det(u, v)|` this is a twist system in which **every pair is pure**: the signed count
`det` moves exactly by the rule of a twist, `det(u, T_i^N v) = det(u, v) - N det(u, v_i) det(v_i, v)`
(`signed_zpow`), so the run bound holds with no hypothesis (`skewRunSystem`).

So the skew model is the consistency model of `RunTwistSystem`: its fields are not contradictory.
It is not spherical (`h(v_i, v_i) = 0` where a spherical object has `2`), and the cusp
`D = T₀T₁T₂` acts with linear growth, `h(v_c, D^N v_{c'}) = |3(c' - c) - 9N|` (`h_D_pow`), where on
a double plane it grows quadratically.

Built by `lake test`.
-/

open Matrix DoublePlaneDeck
open scoped MatrixGroups

namespace K3TwistsTest.SkewTwistModel

/-- Vectors `(rank, degree)`. -/
abbrev SkewObj : Type := Fin 2 → ℤ

instance : MulAction (FreeGroup (Fin 3)) SkewObj where
  smul g v := ((rep g : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) *ᵥ (v : Fin 2 → ℤ)
  one_smul v := by
    change ((rep 1 : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) *ᵥ (v : Fin 2 → ℤ) = v
    simp [Matrix.one_mulVec]
  mul_smul g g' v := by
    change ((rep (g * g') : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) *ᵥ (v : Fin 2 → ℤ) =
      ((rep g : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) *ᵥ
        (((rep g' : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) *ᵥ v)
    rw [map_mul, SpecialLinearGroup.coe_mul, mulVec_mulVec]

lemma smul_def (g : FreeGroup (Fin 3)) (v : SkewObj) :
    g • v = ((rep g : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) *ᵥ (v : Fin 2 → ℤ) := rfl

/-- The skew form `det(u, v) = u₀ v₁ - u₁ v₀`. -/
def det2 (u v : SkewObj) : ℤ := u 0 * v 1 - u 1 * v 0

/-- The centres `v_c = (1, 3c)`. -/
def centre (c : Fin 3) : SkewObj := vc c

lemma det2_self (u : SkewObj) : det2 u u = 0 := by unfold det2; ring

lemma det2_neg_left (u v : SkewObj) : det2 (-u) v = -det2 u v := by
  simp only [det2, Pi.neg_apply]; ring

lemma det2_neg_right (u v : SkewObj) : det2 u (-v) = -det2 u v := by
  simp only [det2, Pi.neg_apply]; ring

lemma det2_comm (u v : SkewObj) : det2 v u = -det2 u v := by unfold det2; ring

lemma det2_smul (g : FreeGroup (Fin 3)) (u v : SkewObj) : det2 (g • u) (g • v) = det2 u v := by
  have hdet := (rep g).2
  rw [det_fin_two] at hdet
  simp only [det2, smul_def, mulVec, dotProduct, Fin.sum_univ_two]
  linear_combination (u 0 * v 1 - u 1 * v 0) * hdet

/-- `T_i v = v - det(v_i, v) v_i`. -/
lemma of_smul (i : Fin 3) (v : SkewObj) :
    FreeGroup.of i • v = (v : Fin 2 → ℤ) - det2 (centre i) v • (centre i : Fin 2 → ℤ) := by
  rw [smul_def, rep_of, coe_gen, genMatrix_mulVec]
  simp [det2, centre, vc]

lemma det2_sub_smul (u v w : SkewObj) (t : ℤ) :
    det2 u ((v : Fin 2 → ℤ) - t • (w : Fin 2 → ℤ)) = det2 u v - t * det2 u w := by
  simp only [det2, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  ring

lemma det2_add_smul (u v w : SkewObj) (t : ℤ) :
    det2 u ((v : Fin 2 → ℤ) + t • (w : Fin 2 → ℤ)) = det2 u v + t * det2 u w := by
  simp only [det2, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

/-- `T_i⁻¹ v = v + det(v_i, v) v_i`. -/
lemma of_inv_smul (i : Fin 3) (v : SkewObj) :
    (FreeGroup.of i)⁻¹ • v = (v : Fin 2 → ℤ) + det2 (centre i) v • (centre i : Fin 2 → ℤ) := by
  rw [inv_smul_eq_iff, of_smul, det2_add_smul, det2_self]
  ext a
  simp

/-- **A run of a twist**: `T_i^N v = v - N det(v_i, v) v_i`. -/
theorem zpow_smul (i : Fin 3) (N : ℤ) (v : SkewObj) :
    (FreeGroup.of i) ^ N • v =
      (v : Fin 2 → ℤ) - (N * det2 (centre i) v) • (centre i : Fin 2 → ℤ) := by
  induction N using Int.induction_on generalizing v with
  | zero => ext a; simp
  | succ N ih =>
    rw [zpow_add_one, mul_smul, of_smul, ih, det2_sub_smul, det2_self]
    ext a
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, mul_zero, sub_zero]
    ring
  | pred N ih =>
    rw [zpow_sub_one, mul_smul, of_inv_smul, ih, det2_add_smul, det2_self]
    ext a
    simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_zero, add_zero]
    ring

/-- **The signed count moves exactly by the rule of a twist**:
`det(u, T_i^N v) = det(u, v) - N det(u, v_i) det(v_i, v)`. -/
theorem signed_zpow (i : Fin 3) (N : ℤ) (u v : SkewObj) :
    det2 u ((FreeGroup.of i) ^ N • v) =
      det2 u v - N * det2 u (centre i) * det2 (centre i) v := by
  rw [zpow_smul, det2_sub_smul]
  ring

/-- The skew model as a twist system: `h(u, v) = |det(u, v)|`. -/
def skewSystem : HomTwistSystem (FreeGroup (Fin 3)) SkewObj (Fin 3) (Fin 3) where
  S := centre
  T := FreeGroup.of
  c := id
  h u v := (det2 u v).natAbs
  h_smul g u v := by simp only [det2_smul]
  upper a U V := by
    have := signed_zpow a 1 U V
    rw [zpow_one] at this
    simp only [id, this, one_mul]
    rw [← Int.natAbs_mul, mul_comm (det2 U (centre a))]
    exact Int.natAbs_sub_le _ _
  h_twist_centre a U := by
    have := signed_zpow a 1 U (centre a)
    simp only [zpow_one, det2_self, mul_zero, sub_zero] at this
    simp only [id, this]

/-- Shifts of `v_i` are `±v_i`. -/
def IsShift (u : SkewObj) (i : Fin 3) : Prop := u = centre i ∨ u = -(centre i : Fin 2 → ℤ)

lemma zpow_smul_centre (i : Fin 3) (N : ℤ) (s : ℤ) :
    (FreeGroup.of i) ^ N • (s • (centre i : Fin 2 → ℤ) : SkewObj) = s • (centre i : Fin 2 → ℤ) := by
  rw [zpow_smul]
  have : det2 (centre i) (s • (centre i : Fin 2 → ℤ) : SkewObj) = 0 := by
    simp only [det2, Pi.smul_apply, smul_eq_mul]
    ring
  rw [this, mul_zero, zero_smul, sub_zero]

lemma isShift_iff (u : SkewObj) (i : Fin 3) :
    IsShift u i ↔ u = ((1 : ℤ) • (centre i : Fin 2 → ℤ) : SkewObj) ∨
      u = ((-1 : ℤ) • (centre i : Fin 2 → ℤ) : SkewObj) := by
  simp [IsShift]

/-- **The consistency model of the run bound.** -/
def skewRunSystem : RunTwistSystem (FreeGroup (Fin 3)) SkewObj (Fin 3) (Fin 3) where
  toHomTwistSystem := skewSystem
  IsShift := IsShift
  isShift_centre i := Or.inl rfl
  h_shift_left W hU := by
    rcases hU with rfl | rfl
    · rfl
    · show (det2 (-(centre _ : Fin 2 → ℤ)) W).natAbs = (det2 (centre _) W).natAbs
      rw [det2_neg_left, Int.natAbs_neg]
  h_shift_right W hU := by
    rcases hU with rfl | rfl
    · rfl
    · show (det2 W (-(centre _ : Fin 2 → ℤ))).natAbs = (det2 W (centre _)).natAbs
      rw [det2_neg_right, Int.natAbs_neg]
  isShift_zpow_smul_iff a N U := by
    change IsShift ((FreeGroup.of a) ^ N • U) a ↔ IsShift U a
    rw [isShift_iff, isShift_iff]
    constructor
    · rintro (h | h) <;> [left; right] <;>
      · rw [← inv_smul_smul ((FreeGroup.of a) ^ N) U, h, ← zpow_neg, zpow_smul_centre]
    · rintro (h | h) <;> [left; right] <;> rw [h, zpow_smul_centre]
  run_bound a N U V _ _ := by
    change |((det2 U ((FreeGroup.of a) ^ N • V)).natAbs : ℤ) -
      N.natAbs * ((det2 U (centre a)).natAbs * (det2 (centre a) V).natAbs)| ≤ (det2 U V).natAbs
    rw [signed_zpow]
    simp only [Int.natCast_natAbs]
    have e : |(N : ℤ)| * (|det2 U (centre a)| * |det2 (centre a) V|) =
        |N * det2 U (centre a) * det2 (centre a) V| := by
      rw [abs_mul, abs_mul]; ring
    rw [e]
    have := abs_abs_sub_abs_le_abs_sub (det2 U V - N * det2 U (centre a) * det2 (centre a) V)
      (-(N * det2 U (centre a) * det2 (centre a) V))
    rw [abs_neg, sub_neg_eq_add, sub_add_cancel] at this
    exact this

/-- The count is symmetric. -/
theorem skew_h_symm (u v : SkewObj) : skewSystem.h u v = skewSystem.h v u := by
  show (det2 u v).natAbs = (det2 v u).natAbs
  rw [det2_comm, Int.natAbs_neg]

/-- The lower bound (L) holds. -/
theorem skew_lowerBound : skewSystem.toHomTwistSystem₀.LowerBound := by
  intro a U Y
  show (det2 U (centre a)).natAbs * (det2 (centre a) Y).natAbs ≤
    (det2 U Y).natAbs + (det2 U (FreeGroup.of a • Y)).natAbs
  have := signed_zpow a 1 U Y
  rw [zpow_one] at this
  rw [this, one_mul, ← Int.natAbs_mul]
  have h := Int.natAbs_sub_le (det2 U Y) (det2 U Y - det2 U (centre a) * det2 (centre a) Y)
  rw [sub_sub_cancel] at h
  exact h

/-- The skew model is not spherical: `h(v_i, v_i) = 0`. -/
theorem skew_not_isSpherical : ¬ skewSystem.toHomTwistSystem₀.IsSpherical := fun h => by
  have := h 0
  simp [skewSystem, det2_self] at this

/-- `ρ(D)` adds `-9` times the first coordinate to the second. -/
lemma D_smul (v : SkewObj) :
    (FreeGroup.of 0 * FreeGroup.of 1 * FreeGroup.of 2 : FreeGroup (Fin 3)) • v =
      ![v 0, v 1 - 9 * v 0] := by
  rw [smul_def, coe_rep_D]
  ext a; fin_cases a <;> simp [mulVec, dotProduct, Fin.sum_univ_two]
  ring

lemma D_pow_smul (N : ℕ) (v : SkewObj) :
    (FreeGroup.of 0 * FreeGroup.of 1 * FreeGroup.of 2 : FreeGroup (Fin 3)) ^ N • v =
      ![v 0, v 1 - 9 * N * v 0] := by
  induction N generalizing v with
  | zero => ext a; fin_cases a <;> simp
  | succ N ih =>
    rw [pow_succ, mul_smul, D_smul, ih]
    ext a; fin_cases a <;> simp
    ring

/-- **`D` acts with linear growth**: `h(v_c, D^N v_{c'}) = |3(c' - c) - 9N|`. -/
theorem h_D_pow (c c' : Fin 3) (N : ℕ) :
    skewSystem.h (centre c)
        ((FreeGroup.of 0 * FreeGroup.of 1 * FreeGroup.of 2 : FreeGroup (Fin 3)) ^ N • centre c') =
      (3 * ((c' : ℤ) - c) - 9 * N).natAbs := by
  show (det2 _ _).natAbs = _
  rw [D_pow_smul]
  congr 1
  simp [det2, centre, vc]
  ring

end K3TwistsTest.SkewTwistModel
