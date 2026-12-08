/-
Copyright (c) 2026 Chris Dare. All rights reserved.
Released under the MIT license.
-/
import K3Twists.CategoryTheory.Triangulated.StabilityCondition.StabilitySpace
import Mathlib.Data.Sym.Card

/-!
# Finitely many classes of bounded mass on a bounded set of stability conditions

Bridgeland's finiteness (arXiv:math/0212237, Lemma 9.2, in the form of the support property):
at a stability condition with the support property for a function `N` on classes with finite
sublevel sets, the objects of mass at most `M` have only finitely many classes. With the bound
`m_σ(E) ≤ e^{d(σ, τ)} m_τ(E)` of Bridgeland's metric (arXiv:math/0212237, §8) the same holds for
the objects of mass at most `M` at some point of a bounded set, in particular of a compact set.

Applied to the skyscraper sheaves `𝒪_x` of a K3 surface, which all have the same mass at a
geometric stability condition, this gives one finite set of classes containing the classes of
the Harder–Narasimhan factors of every `𝒪_x` at every point of a compact set: a factor `A` of `E`
at `τ` has `m_τ(A) = |Z_τ(A)| ≤ m_τ(E)`.

## Main results

* `CategoryTheory.Triangulated.PreStabilityCondition.WithClassMap.finite_classOf_of_mass_le`:
  **finitely many classes of bounded mass** at one stability condition.
* `CategoryTheory.Triangulated.StabilitySpaceHypotheses.finite_classOf_of_mass_le`: the same over a
  closed ball of the space.
* `CategoryTheory.Triangulated.StabilitySpaceHypotheses.finite_classOf_hnFactor`: **one finite set
  for a family of objects of equal mass.** For objects `O x` of a common mass at `σ₀` and a
  compact set `K`, the classes of the HN factors of every `O x` at every point of `K` form a finite
  set.

## Tags

support property, mass, Harder–Narasimhan filtration, finiteness, wall
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated

universe u v u'

namespace CategoryTheory.Triangulated

variable {C : Type u} [Category.{v} C] [HasZeroObject C] [HasShift C ℤ]
  [Preadditive C] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]
variable {Λ : Type u'} [AddCommGroup Λ] {v : K₀ C →+ Λ}

/-- A function on classes with finite sublevel sets and positive at every nonzero class is
bounded below on the nonzero classes by a positive constant. -/
theorem exists_pos_le_of_finite_sublevel {N : Λ → ℝ} (hN : ∀ r : ℝ, {x | N x ≤ r}.Finite)
    (hpos : ∀ x : Λ, x ≠ 0 → 0 < N x) : ∃ c : ℝ, 0 < c ∧ ∀ x : Λ, x ≠ 0 → c ≤ N x := by
  classical
  let T := ((hN 1).toFinset.filter fun x ↦ x ≠ 0)
  by_cases hT : T.Nonempty
  · obtain ⟨x₀, hx₀, hmin⟩ := T.exists_min_image N hT
    have hx₀' := (Finset.mem_filter.1 hx₀).2
    refine ⟨min 1 (N x₀), lt_min one_pos (hpos x₀ hx₀'), fun x hx ↦ ?_⟩
    by_cases h1 : N x ≤ 1
    · exact (min_le_right _ _).trans
        (hmin x (Finset.mem_filter.2 ⟨(hN 1).mem_toFinset.2 h1, hx⟩))
    · exact (min_le_left _ _).trans (le_of_not_ge h1)
  · refine ⟨1, one_pos, fun x hx ↦ ?_⟩
    by_contra h
    exact hT ⟨x, Finset.mem_filter.2 ⟨(hN 1).mem_toFinset.2 (le_of_not_ge h), hx⟩⟩

/-- The sums of at most `B` elements of a finite set form a finite set. -/
theorem finite_setOf_multiset_sum {S : Set Λ} (hS : S.Finite) (B : ℕ) :
    {x | ∃ m : Multiset Λ, (∀ y ∈ m, y ∈ S) ∧ Multiset.card m ≤ B ∧ x = m.sum}.Finite := by
  have : Fintype S := hS.fintype
  refine (Set.finite_iUnion (ι := Fin (B + 1)) fun k ↦
    Set.finite_range fun s : Sym S k ↦ ((s : Multiset S).map Subtype.val).sum).subset ?_
  rintro x ⟨m, hm, hcard, rfl⟩
  simp only [Set.mem_iUnion, Set.mem_range]
  refine ⟨⟨Multiset.card m, by omega⟩, ⟨m.attach.map fun y ↦ ⟨y.1, hm y.1 y.2⟩, by simp⟩, ?_⟩
  simp [Multiset.map_map]

namespace PreStabilityCondition.WithClassMap

/-- **Finitely many classes of bounded mass.** If `σ` has the support property with constant
`K > 0` for a function `N` on classes, positive on nonzero classes and with finite sublevel
sets, the objects of mass at most `M` have finitely many classes (Bridgeland,
arXiv:math/0212237, Lemma 9.2). Each nonzero HN factor has class in `{N ≤ K M}`, and its charge
has norm at least a constant `δ > 0`, so there are at most `M / δ` of them. -/
theorem finite_classOf_of_mass_le (σ : WithClassMap C v) {N : Λ → ℝ} {K : ℝ} (hK₀ : 0 < K)
    (hK : σ.HasSupport N K) (hN : ∀ r : ℝ, {x | N x ≤ r}.Finite)
    (hpos : ∀ x : Λ, x ≠ 0 → 0 < N x) (M : ℝ) :
    {x | ∃ E : C, σ.mass E ≤ M ∧ x = classOf C v E}.Finite := by
  classical
  obtain ⟨c, hc, hcN⟩ := exists_pos_le_of_finite_sublevel hN hpos
  -- a nonzero semistable object has charge of norm at least `c / K`
  have hlow : ∀ (φ : ℝ) (A : C), σ.slicing.P φ A → ¬IsZero A → c / K ≤ ‖σ.charge A‖ := by
    intro φ A hA hA0
    obtain ⟨m, hm, heq⟩ := σ.compat φ A hA hA0
    have hZ : σ.charge A ≠ 0 := by
      rw [heq]
      exact mul_ne_zero (by exact_mod_cast hm.ne') (Complex.exp_ne_zero _)
    have hcl : classOf C v A ≠ 0 := by
      intro h0
      apply hZ
      rw [charge_def, h0, map_zero]
    rw [div_le_iff₀ hK₀, mul_comm]
    exact (hcN _ hcl).trans (hK φ A hA)
  refine (finite_setOf_multiset_sum (hN (K * M)) ⌊M / (c / K)⌋₊).subset ?_
  rintro x ⟨E, hE, rfl⟩
  obtain ⟨F⟩ := σ.slicing.hn_exists E
  let J := Finset.univ.filter fun i : Fin F.n ↦ ¬IsZero (F.factor i)
  refine ⟨J.val.map fun i ↦ classOf C v (F.factor i), ?_, ?_, ?_⟩
  · simp only [Multiset.mem_map, Finset.mem_val, Set.mem_ofPred_eq]
    rintro y ⟨i, -, rfl⟩
    calc N (classOf C v (F.factor i)) ≤ K * ‖σ.charge (F.factor i)‖ := hK _ _ (F.semistable i)
      _ ≤ K * σ.mass E := by
          rw [σ.mass_eq_sum F]
          exact mul_le_mul_of_nonneg_left
            (Finset.single_le_sum (f := fun j ↦ ‖σ.charge (F.factor j)‖)
              (fun _ _ ↦ norm_nonneg _) (Finset.mem_univ i)) hK₀.le
      _ ≤ K * M := mul_le_mul_of_nonneg_left hE hK₀.le
  · rw [Multiset.card_map, Finset.card_val]
    apply Nat.le_floor
    have hδ : 0 < c / K := div_pos hc hK₀
    rw [le_div_iff₀ hδ]
    calc (J.card : ℝ) * (c / K) = ∑ i ∈ J, c / K := by simp
      _ ≤ ∑ i ∈ J, ‖σ.charge (F.factor i)‖ :=
          Finset.sum_le_sum fun i hi ↦ hlow _ _ (F.semistable i) (Finset.mem_filter.1 hi).2
      _ ≤ ∑ i, ‖σ.charge (F.factor i)‖ :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
            fun _ _ _ ↦ norm_nonneg _
      _ = σ.mass E := (σ.mass_eq_sum F).symm
      _ ≤ M := hE
  · rw [classOf_postnikovTower_eq_sum C v F.toPostnikovTower, Finset.sum_map_val]
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ fun i : Fin F.n ↦ ¬IsZero (F.factor i)]
    have : ∑ i ∈ Finset.univ.filter (fun i : Fin F.n ↦ ¬¬IsZero (F.factor i)),
        classOf C v (F.factor i) = 0 :=
      Finset.sum_eq_zero fun i hi ↦ classOf_isZero C v (not_not.1 (Finset.mem_filter.1 hi).2)
    rw [this, add_zero]

/-- The mass of a semistable object is the norm of its charge. -/
theorem mass_eq_norm_charge (σ : WithClassMap C v) {φ : ℝ} {A : C} (hA : σ.slicing.P φ A) :
    σ.mass A = ‖σ.charge A‖ := by
  rw [σ.mass_eq_sum (HNFiltration.single C A φ hA)]
  refine (Fintype.sum_eq_single ⟨0, by show 0 < 1; omega⟩ fun i hi ↦ ?_).trans rfl
  exact (hi (Fin.ext (by have := i.2; change i.val < 1 at this; simp; omega))).elim

/-- The mass of an HN factor is at most the mass of the object. -/
theorem mass_factor_le (σ : WithClassMap C v) {E : C} (F : HNFiltration C σ.slicing.P E)
    (j : Fin F.n) : σ.mass (F.factor j) ≤ σ.mass E := by
  rw [σ.mass_eq_norm_charge (F.semistable j), σ.mass_eq_sum F]
  exact Finset.single_le_sum (f := fun i ↦ ‖σ.charge (F.factor i)‖)
    (fun _ _ ↦ norm_nonneg _) (Finset.mem_univ j)

end PreStabilityCondition.WithClassMap

namespace StabilitySpaceHypotheses

variable {Stab : Type*} [PseudoMetricSpace Stab] {Γ : Type*} [Group Γ] [MulAction Γ Stab]
  (I : StabilitySpaceHypotheses C v Stab Γ)

/-- **Finitely many classes of bounded mass on a ball.** The objects of mass at most `M` at some
point of the closed ball of radius `R` about `σ₀` have finitely many classes, when the class norm
of the space has finite sublevel sets. -/
theorem finite_classOf_of_mass_le (hN : ∀ r : ℝ, {x | I.classNorm x ≤ r}.Finite) (σ₀ : Stab)
    (R M : ℝ) :
    {x | ∃ τ : Stab, dist τ σ₀ ≤ R ∧ ∃ E : C, (I.cond τ).mass E ≤ M ∧ x = classOf C v E}.Finite :=
  by
  obtain ⟨K, hK₀, hK⟩ := I.support σ₀
  refine ((I.cond σ₀).finite_classOf_of_mass_le hK₀ hK hN I.classNorm_pos
    (Real.exp R * M)).subset ?_
  rintro x ⟨τ, hτ, E, hE, rfl⟩
  refine ⟨E, ?_, rfl⟩
  calc (I.cond σ₀).mass E ≤ Real.exp (dist σ₀ τ) * (I.cond τ).mass E := I.mass_le_exp_dist σ₀ τ E
    _ ≤ Real.exp R * M := by
        exact mul_le_mul (Real.exp_le_exp.2 (by rwa [dist_comm])) hE ((I.cond τ).mass_nonneg E)
          (Real.exp_pos R).le

/-- **One finite set of classes for a family of equal mass.** Let `O x` be objects with a common
mass `m₀` at `σ₀` (the skyscraper sheaves at a geometric stability condition) and `K` a compact
set. The classes of the HN factors of every `O x` at every point of `K` form a finite set. -/
theorem finite_classOf_hnFactor (hN : ∀ r : ℝ, {x | I.classNorm x ≤ r}.Finite) {X : Type*}
    (O : X → C) (σ₀ : Stab) (m₀ : ℝ) (hO : ∀ x, (I.cond σ₀).mass (O x) = m₀) {K : Set Stab}
    (hK : IsCompact K) :
    {y | ∃ τ ∈ K, ∃ x : X, ∃ F : HNFiltration C (I.cond τ).slicing.P (O x), ∃ j : Fin F.n,
      y = classOf C v (F.factor j)}.Finite := by
  obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall σ₀
  refine (I.finite_classOf_of_mass_le hN σ₀ R (Real.exp R * m₀)).subset ?_
  rintro y ⟨τ, hτ, x, F, j, rfl⟩
  have hτR : dist τ σ₀ ≤ R := hR hτ
  refine ⟨τ, hτR, F.factor j, ?_, rfl⟩
  calc (I.cond τ).mass (F.factor j) ≤ (I.cond τ).mass (O x) := (I.cond τ).mass_factor_le F j
    _ ≤ Real.exp (dist τ σ₀) * (I.cond σ₀).mass (O x) := I.mass_le_exp_dist τ σ₀ (O x)
    _ ≤ Real.exp R * m₀ := by
        rw [hO]
        exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 hτR)
          (hO x ▸ (I.cond σ₀).mass_nonneg (O x))

end StabilitySpaceHypotheses

end CategoryTheory.Triangulated
