/-
Copyright (c) 2026 Chris Dare. All rights reserved.
Released under the MIT license.
-/
import Mathlib.Analysis.Subadditive
import K3Twists.CategoryTheory.Triangulated.StabilityCondition.Mass

/-!
# Calibrated realizations of a stability condition

A calibrated realization of a stability condition `σ = (Z, P)` with class map `v : K₀ → Λ` is,
geometrically, a compact Calabi–Yau manifold `Y` with a group homomorphism `ι : Λ → H_n(Y; ℤ)`
such that `Z` is the period of the holomorphic volume form on `ι`, and such that the class of every
`σ`-stable object is represented by a cycle whose volume is `|Z|`. Lean has no Calabi–Yau
manifolds, no integral cycles with a volume and no periods, so this file keeps what the
comparison with the stable norm uses: a group `H` of homology classes with the least volume
`vol : H → ℝ` of a cycle in a class, which is non-negative, even and subadditive, and the two
conditions

* (a) `|Z(w)| ≤ vol(ι w)` for every class `w` (the calibration inequality
  `|∫_γ Ω| ≤ vol(γ)`, Harvey–Lawson, *Calibrated geometries*, Acta Math. 148 (1982), §III.1);
* (b) `vol(ι [A]) ≤ |Z(A)|` for every `σ`-stable object `A` (a stable object is represented by a
  special Lagrangian cycle, calibrated by `Re(e^{-iπφ} Ω)`).

## Main results

* `CalibratedRealization σ H`: the abstract structure.
* `CalibratedRealization.stableNorm`: the stable norm `lim vol(k α) / k` of a class `α ∈ H`, which
  exists by Fekete's lemma (`Subadditive.lim`). For a Riemannian manifold this is the stable norm
  of Federer and Gromov of the image of `α` in real homology.
* `CalibratedRealization.vol_le_mass`: given Jordan–Hölder towers in the slices of `σ`,
  `vol(ι [E]) ≤ m_σ(E)` for every object `E`.
* `CalibratedRealization.norm_Z_le_stableNorm` and `CalibratedRealization.stableNorm_le_mass_div`:
  **the comparison with the stable norm**, `|Z_σ(w)| ≤ ‖ι w‖ ≤ m_σ(E) / k` for every object `E` of
  class `k w`, `k ≥ 1`; the infimum of the right-hand side over `k` and `E` is the stable norm of
  `σ` at `w`. `CalibratedRealization.stableNorm_eq_of_semistable`: equality throughout when `w` is
  the class of a semistable object.
* `CalibratedRealization.ofCharge`: the realization by the classes themselves, `H = Λ`,
  `vol = |Z|`, `ι = id`, which is a calibrated realization of every stability condition, with
  stable norm `|Z|` (`CalibratedRealization.stableNorm_ofCharge`). When `Λ` has rank two and `Z`
  is injective on `Λ ⊗ ℝ` it is the flat torus `ℂ / Z(Λ)` with `Ω = dz`, whose first homology is
  `Λ` and on which a closed curve in the class `λ` has length at least `|Z(λ)|`.

## Real objects

`ofCharge` is an instance for every stability condition, so the structure is consistent. It also
shows that conditions (a) and (b) in this abstract form do not tie `H` to the objects of the
category: the content of the geometric definition is in the identification of `Z` with periods and
of `vol` with volumes, which Lean cannot state yet.

## Tags

stability condition, calibration, special Lagrangian, stable norm, Fekete's lemma
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated Filter Set

universe u v u' w

namespace CategoryTheory.Triangulated.PreStabilityCondition.WithClassMap

variable {C : Type u} [Category.{v} C] [HasZeroObject C] [HasShift C ℤ]
  [Preadditive C] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]
  {Λ : Type u'} [AddCommGroup Λ] {v : K₀ C →+ Λ}

/-- A **calibrated realization** of `σ` in a group `H` of homology classes: a least-volume function
`vol` on `H` which is non-negative, even and subadditive, and a homomorphism `ι : Λ → H`, with
(a) `|Z(w)| ≤ vol(ι w)` for every class and (b) `vol(ι [A]) ≤ |Z(A)|` for every stable object. -/
structure CalibratedRealization (σ : WithClassMap C v) (H : Type w) [AddCommGroup H] where
  /-- The least volume of a cycle in a class. -/
  vol : H → ℝ
  vol_nonneg : ∀ α, 0 ≤ vol α
  vol_zero : vol 0 = 0
  vol_neg : ∀ α, vol (-α) = vol α
  /-- The sum of two cycles is a cycle in the sum of the classes. -/
  vol_add_le : ∀ α β, vol (α + β) ≤ vol α + vol β
  /-- The map from classes of the category to homology classes. -/
  ι : Λ →+ H
  /-- (a) The charge is the period of the holomorphic volume form, which is a calibration: the
  calibration inequality `|∫_γ Ω| ≤ vol(γ)` (Harvey–Lawson, Acta Math. 148 (1982), §III.1). -/
  norm_Z_le_vol : ∀ w, ‖σ.Z w‖ ≤ vol (ι w)
  /-- (b) A stable object of phase `φ` is represented by a cycle calibrated by `Re(e^{-iπφ} Ω)`,
  whose volume is `|Z(A)|`. -/
  vol_le_of_isStable : ∀ (φ : ℝ) (A : C), σ.slicing.IsStable φ A →
    vol (ι (classOf C v A)) ≤ ‖σ.charge A‖

/-- **Jordan–Hölder towers in the slices**: every nonzero semistable object of phase `φ` has a
Postnikov tower whose factors are stable of phase `φ`. This holds when the slicing is locally
finite (Bridgeland, arXiv:math/0212237, Lemma 4.5 and the remark after Definition 5.7). -/
def HasStableTowers (σ : WithClassMap C v) : Prop :=
  ∀ (φ : ℝ) (A : C), σ.slicing.P φ A → ¬IsZero A →
    ∃ T : PostnikovTower C A, ∀ j, σ.slicing.IsStable φ (T.factor j)

namespace CalibratedRealization

variable {σ : WithClassMap C v} {H : Type w} [AddCommGroup H] (R : CalibratedRealization σ H)

theorem vol_sum_le {ι' : Type*} (s : Finset ι') (f : ι' → H) :
    R.vol (∑ i ∈ s, f i) ≤ ∑ i ∈ s, R.vol (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [R.vol_zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (R.vol_add_le _ _).trans (by linarith)

/-- `k ↦ vol(k α)` is subadditive. -/
theorem subadditive (α : H) : Subadditive fun k : ℕ => R.vol (k • α) := fun m n => by
  simpa only [add_nsmul] using R.vol_add_le (m • α) (n • α)

theorem bddBelow (α : H) : BddBelow (range fun k : ℕ => R.vol (k • α) / k) :=
  ⟨0, by rintro _ ⟨k, rfl⟩; exact div_nonneg (R.vol_nonneg _) k.cast_nonneg⟩

/-- The **stable norm** of a class: `lim_{k → ∞} vol(k α) / k`, which exists by Fekete's lemma. -/
def stableNorm (α : H) : ℝ :=
  (R.subadditive α).lim

theorem tendsto_stableNorm (α : H) :
    Tendsto (fun k : ℕ => R.vol (k • α) / k) atTop (nhds (R.stableNorm α)) :=
  (R.subadditive α).tendsto_lim (R.bddBelow α)

theorem stableNorm_le_div (α : H) {k : ℕ} (hk : k ≠ 0) : R.stableNorm α ≤ R.vol (k • α) / k :=
  (R.subadditive α).lim_le_div (R.bddBelow α) hk

theorem stableNorm_le_vol (α : H) : R.stableNorm α ≤ R.vol α := by
  simpa using R.stableNorm_le_div α one_ne_zero

theorem le_stableNorm {α : H} {c : ℝ} (h : ∀ k : ℕ, k ≠ 0 → c ≤ R.vol (k • α) / k) :
    c ≤ R.stableNorm α := by
  unfold stableNorm Subadditive.lim
  refine le_csInf (Set.image_nonempty.mpr (Set.nonempty_Ici (a := (1 : ℕ)))) ?_
  rintro _ ⟨k, hk, rfl⟩
  exact h k (Nat.one_le_iff_ne_zero.mp hk)

/-- A semistable object `A` has `vol(ι [A]) ≤ |Z(A)|`: the charges of its stable factors lie on one
ray, so their moduli add up to `|Z(A)|`. -/
theorem vol_le_of_semistable (hJH : σ.HasStableTowers) {φ : ℝ} {A : C}
    (hA : σ.slicing.P φ A) : R.vol (R.ι (classOf C v A)) ≤ ‖σ.charge A‖ := by
  by_cases hA0 : IsZero A
  · rw [classOf_isZero C v hA0, map_zero, R.vol_zero]
    exact norm_nonneg _
  obtain ⟨T, hT⟩ := hJH φ A hA hA0
  set e : ℂ := Complex.exp ((Real.pi * φ : ℝ) * Complex.I)
  have hray : ∀ j, σ.charge (T.factor j) = ((‖σ.charge (T.factor j)‖ : ℝ) : ℂ) * e := fun j => by
    obtain ⟨m, hm, hZ⟩ := σ.compat φ _ (hT j).1 (hT j).2.1
    have hn : ‖σ.charge (T.factor j)‖ = m := by
      rw [hZ, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
        Real.norm_of_nonneg hm.le]
    rw [hn]; exact hZ
  have hnorm : ‖σ.charge A‖ = ∑ j, ‖σ.charge (T.factor j)‖ := by
    rw [σ.charge_postnikovTower_eq_sum T, Finset.sum_congr rfl fun j _ => hray j,
      ← Finset.sum_mul, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, ← Complex.ofReal_sum,
      Complex.norm_real, Real.norm_of_nonneg (Finset.sum_nonneg fun j _ => norm_nonneg _)]
  rw [classOf_postnikovTower_eq_sum C v T, map_sum, hnorm]
  exact (R.vol_sum_le _ _).trans
    (Finset.sum_le_sum fun j _ => R.vol_le_of_isStable φ _ (hT j))

/-- **The volume is at most the mass**: `vol(ι [E]) ≤ m_σ(E)` for every object `E`, from the
`σ`-HN filtration and the stable factors of its semistable factors. -/
theorem vol_le_mass (hJH : σ.HasStableTowers) (E : C) :
    R.vol (R.ι (classOf C v E)) ≤ σ.mass E := by
  obtain ⟨F⟩ := σ.slicing.hn_exists E
  rw [σ.mass_eq_sum F, classOf_postnikovTower_eq_sum C v F.toPostnikovTower, map_sum]
  exact (R.vol_sum_le _ _).trans
    (Finset.sum_le_sum fun i _ => R.vol_le_of_semistable hJH (F.semistable i))

/-- **The first inequality**: `|Z_σ(w)| ≤ ‖ι w‖`, the stable norm of `ι w`. -/
theorem norm_Z_le_stableNorm (w : Λ) : ‖σ.Z w‖ ≤ R.stableNorm (R.ι w) := by
  refine R.le_stableNorm fun k hk => ?_
  have hk' : (0 : ℝ) < k := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hk)
  rw [le_div_iff₀ hk', ← map_nsmul]
  calc ‖σ.Z w‖ * k = ‖σ.Z (k • w)‖ := by
        rw [map_nsmul, nsmul_eq_mul, norm_mul, Complex.norm_natCast, mul_comm]
    _ ≤ R.vol (R.ι (k • w)) := R.norm_Z_le_vol _

/-- **The second inequality**: `‖ι w‖ ≤ m_σ(E) / k` for every object `E` of class `k w`, `k ≥ 1`.
Taking the infimum over `k` and `E`, the stable norm of `ι w` is at most the stable norm of `σ`
at `w`. -/
theorem stableNorm_le_mass_div (hJH : σ.HasStableTowers) (w : Λ) {k : ℕ} (hk : k ≠ 0) {E : C}
    (hE : classOf C v E = k • w) : R.stableNorm (R.ι w) ≤ σ.mass E / k := by
  refine (R.stableNorm_le_div _ hk).trans ?_
  rw [← map_nsmul, ← hE]
  exact div_le_div_of_nonneg_right (R.vol_le_mass hJH E) k.cast_nonneg

/-- **Equality on the classes of semistable objects**: if `w` is the class of a semistable
object, `|Z_σ(w)| = ‖ι w‖`. -/
theorem stableNorm_eq_of_semistable (hJH : σ.HasStableTowers) {φ : ℝ} {A : C}
    (hA : σ.slicing.P φ A) : R.stableNorm (R.ι (classOf C v A)) = ‖σ.Z (classOf C v A)‖ := by
  refine le_antisymm ?_ (R.norm_Z_le_stableNorm _)
  have h := R.stableNorm_le_mass_div hJH (classOf C v A) one_ne_zero (E := A) (by simp)
  rwa [Nat.cast_one, div_one, σ.mass_eq_norm_charge_of_semistable hA, charge_def] at h

/-! ### The realization by the classes -/

/-- The **realization by the classes**: `H = Λ`, `vol = |Z|`, `ι = id`. Both conditions are
equalities. For `Λ` of rank two with `Z` injective on `Λ ⊗ ℝ` it is the flat torus
`ℂ / Z(Λ)` with `Ω = dz`. -/
def ofCharge (σ : WithClassMap C v) : CalibratedRealization σ Λ where
  vol w := ‖σ.Z w‖
  vol_nonneg _ := norm_nonneg _
  vol_zero := by simp
  vol_neg w := by simp
  vol_add_le a b := by rw [map_add]; exact norm_add_le _ _
  ι := AddMonoidHom.id Λ
  norm_Z_le_vol _ := le_rfl
  vol_le_of_isStable _ A _ := by simp [charge_def]

/-- The stable norm of the realization by the classes is `|Z|`. -/
theorem stableNorm_ofCharge (σ : WithClassMap C v) (w : Λ) :
    (ofCharge σ).stableNorm w = ‖σ.Z w‖ := by
  refine le_antisymm ?_ ((ofCharge σ).norm_Z_le_stableNorm w)
  exact (ofCharge σ).stableNorm_le_vol w

end CalibratedRealization

end CategoryTheory.Triangulated.PreStabilityCondition.WithClassMap
