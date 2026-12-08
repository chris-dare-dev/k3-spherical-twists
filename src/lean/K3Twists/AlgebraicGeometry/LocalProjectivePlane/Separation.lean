/-
Copyright (c) 2026 Chris Dare. All rights reserved.
Released under the MIT license.
-/
import K3Twists.AlgebraicGeometry.LocalProjectivePlane.Hypotheses

/-!
# Separation on the local projective plane: the lattice steps

The injectivity of `Ψ = (p, W, ν)` on `Stab†(D₀)/ℂ` tests a marked skyscraper sheaf at the points
of the translates of the geometric chamber and the three simple objects of a quivery heart at the
other points. In both cases a marked object `E` is shown to be stable by counting the classes of
its stable factors, and this file proves the two counts.

* `LocalPlaneHypotheses.exists_skyscraper_of_isStable_one`: at a geometric stability condition
  `σ_{a,b}`, stable objects of phase one whose classes add up to the class of a point are a
  single skyscraper sheaf. A stable object of phase one has rank at most zero, and rank zero only
  if it is a skyscraper sheaf (`LocalPlaneHypotheses.rank_of_isStable_one`); the ranks add up to
  zero, so all are skyscraper sheaves, and their classes add up to the class of one point.
* `card_eq_one_of_sum_eq_basis`: nonzero lattice points of the cone spanned by a basis `s₀, s₁, s₂`
  of the lattice whose sum is a basis vector `s_j` are a single point.

## Tags

local projective plane, skyscraper sheaf, quivery heart, separation
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open CategoryTheory.Triangulated
open LocalProjectivePlane.PlaneClass

namespace LocalProjectivePlane

/-- Classes of rank at most zero which add up to a class of rank zero all have rank zero. -/
theorem rk_eq_zero_of_sum {n : ℕ} {x : Fin n → PlaneClass} (hsum : rk (∑ i, x i) = 0)
    (hx : ∀ i, rk (x i) ≤ 0) (i : Fin n) : rk (x i) = 0 := by
  have h : ∑ i, rk (x i) = 0 := by
    rw [← hsum]
    simp only [rk, Prod.fst_sum]
  exact (Finset.sum_eq_zero_iff_of_nonpos fun i _ => hx i).mp h i (Finset.mem_univ i)

/-- **Copies of the class of a point which add up to the class of a point are one.** -/
theorem card_eq_one_of_sum_eq_point {n : ℕ} {x : Fin n → PlaneClass}
    (hsum : ∑ i, x i = point) (hx : ∀ i, x i = point) : n = 1 := by
  have h : ∑ i : Fin n, (x i).2.2 = 1 := by
    rw [← Prod.snd_sum, ← Prod.snd_sum, hsum]
    rfl
  simp only [hx, point, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    mul_one] at h
  exact_mod_cast h

/-- **Nonzero points of the cone of a basis which add up to a basis vector are one.** Let
`s₀, s₁, s₂` be a basis of the lattice, and let `x₁, …, x_n` be nonzero combinations of the
`s_j` with coefficients in `ℕ` which add up to `s_{j₀}`. Then `n = 1`. -/
theorem card_eq_one_of_sum_eq_basis {s : Fin 3 → PlaneClass}
    (hs : Function.Bijective fun c : Fin 3 → ℤ => ∑ j, c j • s j) {n : ℕ}
    {x : Fin n → PlaneClass} {a : Fin n → Fin 3 → ℕ} (hx : ∀ i, x i = ∑ j, (a i j : ℤ) • s j)
    (hne : ∀ i, x i ≠ 0) {j₀ : Fin 3} (hsum : ∑ i, x i = s j₀) : n = 1 := by
  classical
  -- The coefficients of the sum are those of `s_{j₀}`.
  have hcoef : (fun j => ∑ i, (a i j : ℤ)) = (Pi.single j₀ 1 : Fin 3 → ℤ) := by
    apply hs.1
    have rhs : ∑ j, ((Pi.single j₀ (1 : ℤ) : Fin 3 → ℤ) j) • s j = s j₀ := by
      rw [Fintype.sum_eq_single j₀ fun j hj => by simp [Pi.single_eq_of_ne hj]]
      simp
    have lhs : ∑ j, (∑ i, (a i j : ℤ)) • s j = ∑ i, x i := by
      simp only [hx, Finset.sum_smul]
      exact Finset.sum_comm
    change ∑ j, (∑ i, (a i j : ℤ)) • s j = ∑ j, ((Pi.single j₀ (1 : ℤ) : Fin 3 → ℤ) j) • s j
    rw [lhs, rhs, hsum]
  have htotal : ∑ i, ∑ j, (a i j : ℤ) = 1 := by
    rw [Finset.sum_comm]
    have := congrArg (fun f : Fin 3 → ℤ => ∑ j, f j) hcoef
    simpa using this
  -- Every point has total coefficient at least one.
  have hpos : ∀ i, 1 ≤ ∑ j, (a i j : ℤ) := fun i => by
    by_contra hlt
    have h0 : ∀ j, a i j = 0 := fun j => by
      have hle : (a i j : ℤ) ≤ ∑ j, (a i j : ℤ) :=
        Finset.single_le_sum (f := fun j => (a i j : ℤ)) (fun _ _ => by positivity)
          (Finset.mem_univ j)
      omega
    exact hne i (by simp [hx i, h0])
  have hn : (n : ℤ) ≤ 1 := by
    calc (n : ℤ) = ∑ _i : Fin n, (1 : ℤ) := by simp
      _ ≤ ∑ i, ∑ j, (a i j : ℤ) := Finset.sum_le_sum fun i _ => hpos i
      _ = 1 := htotal
  have hn0 : n ≠ 0 := by
    rintro rfl
    simp only [Finset.univ_eq_empty, Finset.sum_empty] at htotal
    exact zero_ne_one htotal
  omega

variable {C : Type*} [Category C] [HasZeroObject C] [HasShift C ℤ]
  [Preadditive C] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]
  {v : K₀ C →+ PlaneClass} {Stab : Type*} [TopologicalSpace Stab] {Γ : Type*} [Group Γ]
  [MulAction Γ Stab] {Aut : Type*}

namespace LocalPlaneHypotheses

variable (H : LocalPlaneHypotheses C v Stab Γ Aut)

/-- **Stable factors of phase one of the class of a point.** At a geometric stability condition
`σ_{a,b}`, stable objects of phase one whose classes add up to the class of a point are a single
object, and it is a skyscraper sheaf. -/
theorem exists_skyscraper_of_isStable_one {p : ℂ × ℂ} (hp : p ∈ H.dlp.geo) {n : ℕ}
    {E : Fin n → C} (hE : ∀ i, (H.cond (H.sigma p)).slicing.IsStable 1 (E i))
    (hsum : ∑ i, classOf C v (E i) = point) :
    n = 1 ∧ ∀ i, ∃ z, Nonempty (E i ≅ H.skyscraper z) := by
  have hrk := rk_eq_zero_of_sum (x := fun i => classOf C v (E i)) (by rw [hsum]; rfl)
    fun i => (H.rank_of_isStable_one p hp (E i) (hE i)).1
  have hsky : ∀ i, ∃ z, Nonempty (E i ≅ H.skyscraper z) := fun i =>
    (H.rank_of_isStable_one p hp (E i) (hE i)).2 (hrk i)
  refine ⟨card_eq_one_of_sum_eq_point hsum fun i => ?_, hsky⟩
  obtain ⟨z, ⟨e⟩⟩ := hsky i
  rw [classOf_iso C v e, H.classOf_skyscraper]

end LocalPlaneHypotheses

end LocalProjectivePlane
