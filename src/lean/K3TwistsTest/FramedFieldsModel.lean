/-
Copyright (c) 2026 Chris Dare. All rights reserved.
Released under the MIT license.
-/
import K3Twists.AlgebraicGeometry.Surface.K3.EllipticWithSection.CurveCount
import K3Twists.CategoryTheory.Triangulated.StabilityCondition.Mass.ContactLadder
import K3Twists.CategoryTheory.Triangulated.TStructure.TwistWordRows
import K3Twists.Combinatorics.DT.RowIntegral
import K3TwistsTest.FramedCountsModel
import K3TwistsTest.TwistLadderModel

/-!
# Models of the geometric fields of the framed counts at walls

* **The curve counts of the `A₂` chain** (`a2CurveCount`): the root indicator on a chain of two
  `(-2)`-curves; the pair `C₀ + C₁` has count `-1`, and the counts on pairs recover the chain. On
  the section of the elliptic K3 surface, the counts of `C` and `2C` are `-1` and `0`.
* **The frozen flags of the two length-two schemes** (`frozen_zero`, `frozen_s`): on `C = (v)`,
  the quotients by `(u², v)` and `(u, v²)` give the frozen coefficients `(1, 1)` and `(1, 0)`.
* **The empty contact ladder** (`emptyContactLadder`): a scheme off the curve, `q = 0`, has no
  ladders and no mass increment.
* **The zero twist-word tower** (`zeroTwistWordRows`): the zero objects meet the fields of
  `CategoryTheory.Triangulated.TwistWordRowHypotheses` for `H⁰` of the heart of any slicing; it
  shows the fields are consistent, not that they hold for `D^b(X)`.
* **The row integrals** (`rowIntegral_one_one`) and **the two families of mass limits**
  (`pair_n`, `pair_two_n`): `(k, ℓ) = (n, n²)` and `(2n, n²)` at `t = 1/n` give the normalized pairs
  `(4, 4)` and `(8, 4)`.

Built by `lake test`.
-/

namespace K3TwistsTest.FramedFieldsModel

open CoxeterMatrix Quiver Filter Topology CategoryTheory CategoryTheory.Limits
  CategoryTheory.Pretriangulated CategoryTheory.Triangulated

/-! ### Curve counts -/

theorem extA_two_le_one (i j : Fin 2) : extA 2 i j ≤ 1 := by
  unfold extA; split_ifs <;> omega

/-- The local curve counts of a chain of two `(-2)`-curves. -/
noncomputable def a2CurveCount : LocalCurveCountHypotheses (extA 2) :=
  LocalCurveCountHypotheses.ofIndicator (extA_symm 2) extA_two_le_one
    FramedCountsModel.isFiniteType_extA_two

example : a2CurveCount.n (Finsupp.single 0 1 + Finsupp.single 1 1) = -1 := by
  rw [a2CurveCount.n_pair (by decide)]
  decide

example : extA 2 0 1 =
    if a2CurveCount.n (Finsupp.single 0 1 + Finsupp.single 1 1) = -1 then 1 else 0 :=
  a2CurveCount.ext_eq_of_n_pair (by decide)

example :
    AlgebraicGeometry.K3.EllipticWithSection.sectionCurveCount.n (Finsupp.single () 1) = -1 ∧
      AlgebraicGeometry.K3.EllipticWithSection.sectionCurveCount.n (Finsupp.single () 2) = 0 := by
  rw [AlgebraicGeometry.K3.EllipticWithSection.sectionCurveCount_n le_rfl,
    AlgebraicGeometry.K3.EllipticWithSection.sectionCurveCount_n (by norm_num)]
  norm_num

/-! ### Frozen flags -/

open Polynomial.Truncated in
/-- On `(u², v)`, `v ↦ 0`: the frozen coefficients are `(1, 1)`, of sum `2`. -/
theorem frozen_zero :
    (FrozenFlagHypotheses.ofContact (0 : Polynomial.Truncated ℚ 2)).coeff 1 = 1 ∧
      (FrozenFlagHypotheses.ofContact (0 : Polynomial.Truncated ℚ 2)).coeff 2 = 1 := by
  rw [FrozenFlagHypotheses.coeff_eq _ le_rfl (by norm_num),
    FrozenFlagHypotheses.coeff_eq _ (by norm_num) le_rfl, FramedCountsModel.contactOrder_zero]
  norm_num

open Polynomial.Truncated in
/-- On `(u, v²)`, `v ↦ s`: the frozen coefficients are `(1, 0)`, of sum `1`. -/
theorem frozen_s :
    (FrozenFlagHypotheses.ofContact (s : Polynomial.Truncated ℚ 2)).coeff 1 = 1 ∧
      (FrozenFlagHypotheses.ofContact (s : Polynomial.Truncated ℚ 2)).coeff 2 = 0 := by
  rw [FrozenFlagHypotheses.coeff_eq _ le_rfl (by norm_num),
    FrozenFlagHypotheses.coeff_eq _ (by norm_num) le_rfl, FramedCountsModel.contactOrder_s]
  norm_num

/-! ### The empty contact ladder -/

section ContactLadder

variable {C : Type*} [Category C] [HasZeroObject C] [HasShift C ℤ]
  [Preadditive C] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] [IsTriangulated C]
  {Λ : Type*} [AddCommGroup Λ] {v : Triangulated.K₀ C →+ Λ}

theorem contactOrder_one :
    Polynomial.Truncated.contactOrder (1 : Polynomial.Truncated ℚ 1) = 0 :=
  Polynomial.Truncated.contactOrder_eq (Nat.zero_le 1) 1 (by simp)

/-- A scheme off the curve: `w = 1`, no ladders, two cells each. -/
noncomputable def emptyContactLadder (σ : Triangulated.PreStabilityCondition.WithClassMap C v)
    (E : C) : σ.ContactLadderHypotheses (𝟙 E) (1 : Polynomial.Truncated ℚ 1) where
  toTwistLadderHypotheses :=
    { Triangulated.TwistLadderModel.emptyLadder σ E with k := 2, length_eq := fun c => c.elim0 }
  N_eq := by
    rw [Polynomial.Truncated.finrank_ker_mulLeft, contactOrder_one]
    rfl
  k_eq := rfl

example (σ : Triangulated.PreStabilityCondition.WithClassMap C v) (E : C) :
    σ.mass (emptyContactLadder σ E).cone = 0 := by
  rw [(emptyContactLadder σ E).mass_cone_eq, contactOrder_one]
  simp

end ContactLadder

/-! ### The zero twist-word tower -/

section TwistWord

variable {C : Type*} [Category C] [HasZeroObject C] [HasShift C ℤ]
  [Preadditive C] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] [IsTriangulated C]

open scoped ZeroObject

theorem isZero_heartHomology_shift_zero (s : Slicing C) (a : ℝ) (j : ℤ) :
    IsZero (((s.heartHomology C a).shift j).obj (0 : C)) :=
  (s.heartHomology C a).map_isZero ((shiftFunctor C j).map_isZero (isZero_zero C))

omit [IsTriangulated C] in
theorem extOneVanishing_zero (s : Slicing C) (a : ℝ) :
    ExtOneVanishing (0 : s.HeartCat C a) (0 : s.HeartCat C a) := by
  intro S hS ⟨e₁⟩ ⟨e₃⟩
  have h₁ : IsZero S.X₁ := (isZero_zero _).of_iso e₁
  have h₃ : IsZero S.X₃ := (isZero_zero _).of_iso e₃
  have h₂ : IsZero S.X₂ := hS.exact.isZero_X₂ (h₁.eq_of_src _ _) (h₃.eq_of_tgt _ _)
  exact ⟨⟨0, 0, h₁.eq_of_src _ _, h₃.eq_of_src _ _, h₂.eq_of_src _ _⟩⟩

/-- **The zero twist-word tower** for `H⁰` of the heart of a slicing. -/
noncomputable def zeroTwistWordRows (s : Slicing C) (a : ℝ) (k m : ℕ) :
    Triangulated.TwistWordRowHypotheses (s.heartHomology C a) k m where
  Ux := 0
  U := 0
  U' := 0
  A₂ := 0
  X _ := 0
  N _ := 0
  f _ := 𝟙 0
  p _ := 0
  δ _ := 0
  dist _ := contractible_distinguished 0
  isZero_initial _ _ _ := isZero_heartHomology_shift_zero s a _
  initial_neg_one := ⟨(isZero_heartHomology_shift_zero s a _).iso (isZero_zero _)⟩
  initial_zero := ⟨(isZero_heartHomology_shift_zero s a _).iso (isZero_zero _)⟩
  isZero_cone _ _ _ _ := isZero_heartHomology_shift_zero s a _
  cone_low _ := ⟨(isZero_heartHomology_shift_zero s a _).iso
    (by unfold Triangulated.twistCell; split_ifs <;> exact isZero_zero _)⟩
  cone_high _ := ⟨(isZero_heartHomology_shift_zero s a _).iso
    (by unfold Triangulated.twistCell; split_ifs <;> exact isZero_zero _)⟩
  ext_U'_U := extOneVanishing_zero s a
  ext_U_U' := extOneVanishing_zero s a
  ext_A₂_U' := extOneVanishing_zero s a
  ext_A₂_A₂ := extOneVanishing_zero s a

end TwistWord

/-! ### Row integrals and mass limits -/

theorem rowIntegral_one_one :
    (RowSeries.RowIntegralHypotheses.ofLength 1 2).framedSeries (RowSeries.c + 2 • RowSeries.b) =
      2 := by
  rw [RowSeries.RowIntegralHypotheses.framedSeries_eq, RowSeries.rowSeries_apply_second le_rfl
    (by norm_num)]
  norm_num

theorem tendsto_t : Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0) :=
  tendsto_one_div_add_atTop_nhds_zero_nat

theorem kt_const (c : ℕ) :
    Tendsto (fun n : ℕ => ((c * (n + 1) : ℕ) : ℝ) * (1 / ((n : ℝ) + 1))) atTop (𝓝 (c : ℝ)) := by
  refine tendsto_const_nhds.congr fun n => ?_
  have : (n : ℝ) + 1 ≠ 0 := by positivity
  push_cast
  field_simp

theorem ℓt_const :
    Tendsto (fun n : ℕ => (((n + 1) ^ 2 : ℕ) : ℝ) * (1 / ((n : ℝ) + 1)) ^ 2) atTop (𝓝 1) := by
  refine tendsto_const_nhds.congr fun n => ?_
  have : (n : ℝ) + 1 ≠ 0 := by positivity
  push_cast
  field_simp

/-- The family `(k, ℓ) = (cn, n²)` at `t = 1/n` (indexed from `n + 1`). -/
noncomputable def family (c : ℕ) (hc : 1 ≤ c) : RowSeries.MassLimitHypotheses (atTop : Filter ℕ) :=
  RowSeries.MassLimitHypotheses.ofExactMasses (k := fun n => c * (n + 1))
    (ℓ := fun n => (n + 1) ^ 2) 0 (fun n => Nat.one_le_iff_ne_zero.2 (by positivity))
    (fun n => Nat.one_le_iff_ne_zero.2 (by positivity)) tendsto_t (kt_const c) ℓt_const

/-- **`(k, ℓ) = (n, n²)`** gives the normalized pair `(4, 4)`. -/
theorem pair_n :
    Tendsto (fun n => (family 1 le_rfl).t n *
        (RowSeries.rowSeries ((family 1 le_rfl).k n) (2 * (family 1 le_rfl).ℓ n)
          (RowSeries.c + 2 • RowSeries.d) : ℝ)) atTop (𝓝 4) ∧
      Tendsto (fun n => (family 1 le_rfl).t n ^ 2 *
        (RowSeries.rowSeries ((family 1 le_rfl).k n) (2 * (family 1 le_rfl).ℓ n)
          (RowSeries.c + 2 • RowSeries.b) : ℝ)) atTop (𝓝 4) := by
  have := (family 1 le_rfl).tendsto_pair
  norm_num [family, RowSeries.MassLimitHypotheses.ofExactMasses] at this ⊢
  exact this

/-- **`(k, ℓ) = (2n, n²)`** gives the normalized pair `(8, 4)`. -/
theorem pair_two_n :
    Tendsto (fun n => (family 2 (by norm_num)).t n *
        (RowSeries.rowSeries ((family 2 (by norm_num)).k n) (2 * (family 2 (by norm_num)).ℓ n)
          (RowSeries.c + 2 • RowSeries.d) : ℝ)) atTop (𝓝 8) := by
  have := (family 2 (by norm_num)).tendsto_pair.1
  norm_num [family, RowSeries.MassLimitHypotheses.ofExactMasses] at this ⊢
  exact this

end K3TwistsTest.FramedFieldsModel
