/-
Copyright (c) 2026 Chris Dare. All rights reserved.
Released under the MIT license.
-/
import K3Twists.CategoryTheory.Triangulated.StabilityCondition.IntersectingWalls
import K3Twists.CategoryTheory.Triangulated.StabilityCondition.Mass.Directional

/-!
# Circle points are locally constant

Let `f : Λ → ℝ` be an additive functional on classes, for a K3 surface the pairing `(w, ·)` with a
real vector `w` of positive square. For a prestability condition `σ` and an object `E` with
`σ`-HN factors `E_j` put

  `ν^f_σ(E) = Σ_j |f(v(E_j))|`

(`PreStabilityCondition.WithClassMap.classMass`), a sum over the HN factors of a function of the
**class**, not of the charge; it does not depend on the HN filtration (`classMass_eq_sum`). When
some real-linear `ℓ : ℂ → ℝ` has `ℓ ∘ Z_σ = f` on classes, that is when `w` lies in the plane of
`σ`, `ν^f_σ` is the mass of `σ` for the seminorm `|ℓ|` (`classMass_eq_massBy`): the **circle point**
of `σ` and `ℓ`, the limit of the profiles `g_n σ` for `g_n ∈ GL₂⁺(ℝ)` whose normalized forms tend
to `ℓ^* ℓ`. For `ℓ = Re(e^{-iθ} ·)` it is the directional profile (`classMass_eq_directional`).

## Main results

* `PreStabilityCondition.WithClassMap.abs_le_classMass`, `classMass_of_semistable`,
  `classInf_classMassProfile`: `|f(v(E))| ≤ ν^f_σ(E)`, with equality on semistable objects, so the
  class infimum of `ν^f_σ` on a class `γ` with a `σ`-semistable representative is `|f(γ)|`,
  attained (`exists_classInf_classMassProfile_eq`). On roots of a K3 surface, `d_ν(δ)^2` is the
  rank-one form `(w, δ)^2`.
* `StabilitySpaceHypotheses.exists_forall_dist_lt_classMass_eq`: **circle points are locally
  constant.** In a space of stability conditions whose class norm has finitely many classes in
  every ball, if `ℓ ∘ Z_σ = f` for one real-linear `ℓ`, then `ν^f_τ(E) = ν^f_σ(E)` for every `τ` in
  a ball around `σ` (the radius depends on `E`). The `τ`-HN factors of each `σ`-HN factor `B_k`
  are `σ`-semistable of the phase `φ_k` of `B_k` (the lemma on intersecting ordinary walls,
  `StabilitySpaceHypotheses.exists_forall_dist_lt_hnFiltration`), so their values `ℓ(Z_σ)` lie on
  one closed ray and `Σ_j |f(v(B_{kj}))| = |f(v(B_k))|`. The values of `ν^f_τ` and `ν^f_σ` are
  then compared through the counts of factors (`PostnikovTower.sum_factor_eq_of_count_eq`). No
  hypothesis is made at `τ`.
* `StabilitySpaceHypotheses.classMass_eq_of_isPreconnected`: hence `ν^f_τ` is the same function
  for all `τ` in a preconnected set of points at which some `ℓ` has `ℓ ∘ Z_τ = f`, for instance a
  connected component of the locus `Σ_w` of stability conditions whose plane contains `w`.

## Real objects

As for the other mass profiles, there is no instance from geometry: Mathlib has no triangulated
category carrying a slicing. The statements hold over every `StabilitySpaceHypotheses`; no field
is added.

## References

* T. Bridgeland, *Stability conditions on triangulated categories*, arXiv:math/0212237, §§6–8.
* K. Kikuta, N. Koseki, G. Ouchi, arXiv:2504.12253, Theorem 1.2.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated Filter Topology Set
open scoped NNReal Real

universe u v u'

namespace CategoryTheory.Triangulated

variable {C : Type u} [Category.{v} C] [HasZeroObject C] [HasShift C ℤ]
  [Preadditive C] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]

/-! ### Sums over factors from counts -/

/-- **Sums over factors from counts.** If a tower `H` has, for every isomorphism-closed property,
as many factors with it as the towers `G k` together, then an isomorphism-invariant function has
the same sum over the factors of `H` as over the factors of all the `G k`. -/
theorem PostnikovTower.sum_factor_eq_of_count_eq {E : C} (H : PostnikovTower C E) {ι : Type*}
    [Fintype ι] {B : ι → C} (G : ∀ k, PostnikovTower C (B k)) (g : C → ℝ)
    (hg : ∀ {X Y : C}, (X ≅ Y) → g X = g Y)
    (hcount : ∀ (R : ObjectProperty C) [R.IsClosedUnderIsomorphisms],
      H.count R = ∑ k, (G k).count R) :
    ∑ i, g (H.factor i) = ∑ k, ∑ j, g ((G k).factor j) := by
  classical
  let S : Finset ℝ := (Finset.univ.image fun i => g (H.factor i)) ∪
    Finset.univ.biUnion fun k => Finset.univ.image fun j => g ((G k).factor j)
  let R : ℝ → ObjectProperty C := fun c X => g X = c
  have hR : ∀ c, (R c).IsClosedUnderIsomorphisms := fun c =>
    ⟨fun e h => (hg e).symm.trans h⟩
  -- a sum over factors with values in `S` is a weighted sum of counts
  have key : ∀ {E' : C} (T : PostnikovTower C E'), (∀ i, g (T.factor i) ∈ S) →
      ∑ i, g (T.factor i) = ∑ c ∈ S, c * (T.count (R c) : ℝ) := by
    intro E' T hT
    have h1 : ∀ i, g (T.factor i) = ∑ c ∈ S, if g (T.factor i) = c then c else 0 := fun i => by
      rw [Finset.sum_ite_eq]; simp [hT i]
    rw [Finset.sum_congr rfl fun i _ => h1 i, Finset.sum_comm]
    refine Finset.sum_congr rfl fun c _ => ?_
    unfold PostnikovTower.count
    rw [Nat.cast_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases h : g (T.factor i) = c <;> simp [R, h]
  have hH : ∀ i, g (H.factor i) ∈ S := fun i =>
    Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))
  have hG : ∀ k j, g ((G k).factor j) ∈ S := fun k j =>
    Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨k, Finset.mem_univ k,
      Finset.mem_image_of_mem _ (Finset.mem_univ j)⟩)
  rw [key H hH, Finset.sum_congr rfl fun k _ => key (G k) (hG k), Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [hcount (R c), Nat.cast_sum, Finset.mul_sum]

/-- The absolute value of a sum of numbers `m_j c` with `m_j ≥ 0` is the sum of their absolute
values. -/
theorem abs_sum_eq_sum_abs_of_mul {ι : Type*} (s : Finset ι) (x m : ι → ℝ) (c : ℝ)
    (hm : ∀ j, 0 ≤ m j) (hx : ∀ j, x j = m j * c) : |∑ j ∈ s, x j| = ∑ j ∈ s, |x j| := by
  rcases le_total 0 c with hc | hc
  · have hx0 : ∀ j, 0 ≤ x j := fun j => by rw [hx]; exact mul_nonneg (hm j) hc
    rw [abs_of_nonneg (Finset.sum_nonneg fun j _ => hx0 j)]
    exact Finset.sum_congr rfl fun j _ => (abs_of_nonneg (hx0 j)).symm
  · have hx0 : ∀ j, x j ≤ 0 := fun j => by rw [hx]; exact mul_nonpos_of_nonneg_of_nonpos (hm j) hc
    rw [abs_of_nonpos (Finset.sum_nonpos fun j _ => hx0 j), ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun j _ => (abs_of_nonpos (hx0 j)).symm

variable {Λ : Type u'} [AddCommGroup Λ] {v : K₀ C →+ Λ}

namespace PreStabilityCondition.WithClassMap

variable (σ : WithClassMap C v) (f : Λ →+ ℝ)

/-! ### The class mass of a functional -/

/-- The **class mass** `ν^f_σ(E) = Σ_j |f(v(E_j))|` of an additive functional `f` on classes, over
the HN factors `E_j` of `E`. Any HN filtration gives the same value (`classMass_eq_sum`). -/
def classMass (E : C) : ℝ :=
  ∑ i, |f (classOf C v ((σ.slicing.hn_exists E).some.factor i))|

/-- The class mass is the sum over **any** HN filtration. -/
theorem classMass_eq_sum {E : C} (F : HNFiltration C σ.slicing.P E) :
    σ.classMass f E = ∑ i, |f (classOf C v (F.factor i))| :=
  HNFiltration.sum_factor_eq σ.slicing (fun _ X => |f (classOf C v X)|)
    (fun _ _ _ e => by simp only [classOf_iso C v e])
    (fun _ _ hX => by simp [classOf_isZero C v hX]) _ F

theorem classMass_nonneg (E : C) : 0 ≤ σ.classMass f E :=
  Finset.sum_nonneg fun _ _ => abs_nonneg _

/-- Isomorphic objects have the same class mass. -/
theorem classMass_iso {E E' : C} (e : E ≅ E') : σ.classMass f E = σ.classMass f E' := by
  obtain ⟨F⟩ := σ.slicing.hn_exists E
  rw [σ.classMass_eq_sum f F, σ.classMass_eq_sum f (F.ofIso C e)]
  rfl

/-- A semistable object has class mass `|f(v(E))|`. -/
theorem classMass_of_semistable {φ : ℝ} {E : C} (hP : σ.slicing.P φ E) :
    σ.classMass f E = |f (classOf C v E)| := by
  rw [σ.classMass_eq_sum f (HNFiltration.single C E φ hP)]
  change ∑ _ : Fin 1, _ = _
  rw [Fin.sum_univ_one]
  rfl

/-- `|f(v(E))| ≤ ν^f_σ(E)`: the triangle inequality over the HN factors. -/
theorem abs_le_classMass (E : C) : |f (classOf C v E)| ≤ σ.classMass f E := by
  obtain ⟨F⟩ := σ.slicing.hn_exists E
  rw [σ.classMass_eq_sum f F, classOf_postnikovTower_eq_sum C v F.toPostnikovTower, map_sum]
  exact Finset.abs_sum_le_sum_abs _ _

/-- **The circle point as a mass.** If a real-linear `ℓ` has `ℓ ∘ Z_σ = f` on classes, the class
mass of `f` is the mass of `σ` for the seminorm `|ℓ|`. -/
theorem classMass_eq_massBy (ℓ : ℂ →ₗ[ℝ] ℝ) (hℓ : ∀ γ, ℓ (σ.Z γ) = f γ) (E : C) :
    σ.classMass f E = σ.massBy ((normSeminorm ℝ ℝ).comp ℓ) E := by
  obtain ⟨F⟩ := σ.slicing.hn_exists E
  rw [σ.classMass_eq_sum f F, σ.massBy_eq_sum _ F]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [charge_def, hℓ, Real.norm_eq_abs]

/-- If `f(γ) = Re(e^{-iθ} Z_σ(γ))` on classes, the class mass of `f` is the directional profile
`ν_{σ,θ}`. -/
theorem classMass_eq_directional (θ : ℝ)
    (hf : ∀ γ, f γ = (Complex.exp (-(θ * Complex.I)) * σ.Z γ).re) (E : C) :
    σ.classMass f E = σ.directional θ E := by
  obtain ⟨F⟩ := σ.slicing.hn_exists E
  rw [σ.classMass_eq_sum f F, σ.directional_eq_sum θ F]
  simp [charge_def, hf]

/-- The `ℓ`-values of semistable objects of one phase lie on one closed ray: if `ℓ ∘ Z_σ = f`, a
`σ`-semistable object of phase `φ` has `f(v(X)) = m ℓ(e^{iπφ})` with `m ≥ 0`. -/
theorem exists_nonneg_mul_of_semistable (ℓ : ℂ →ₗ[ℝ] ℝ) (hℓ : ∀ γ, ℓ (σ.Z γ) = f γ) {φ : ℝ}
    {X : C} (hP : σ.slicing.P φ X) :
    ∃ m : ℝ, 0 ≤ m ∧
      f (classOf C v X) = m * ℓ (Complex.exp ((Real.pi * φ : ℝ) * Complex.I)) := by
  by_cases hX : IsZero X
  · exact ⟨0, le_rfl, by simp [classOf_isZero C v hX]⟩
  obtain ⟨m, hm, hZ⟩ := σ.compat φ X hP hX
  refine ⟨m, hm.le, ?_⟩
  rw [← hℓ, ← charge_def, hZ, ← Complex.real_smul, map_smul, smul_eq_mul]

/-- **Refinement inside one phase.** If `ℓ ∘ Z_σ = f` and the factors of a Postnikov tower of `B`
are all `σ`-semistable of one phase `φ`, then `Σ_j |f(v(B_j))| = |f(v(B))|`. -/
theorem sum_abs_factor_eq_of_semistable (ℓ : ℂ →ₗ[ℝ] ℝ) (hℓ : ∀ γ, ℓ (σ.Z γ) = f γ) {φ : ℝ}
    {B : C} (T : PostnikovTower C B) (hT : ∀ j, σ.slicing.P φ (T.factor j)) :
    ∑ j, |f (classOf C v (T.factor j))| = |f (classOf C v B)| := by
  choose m hm hx using fun j => σ.exists_nonneg_mul_of_semistable f ℓ hℓ (hT j)
  rw [classOf_postnikovTower_eq_sum C v T, map_sum]
  exact (abs_sum_eq_sum_abs_of_mul _ _ m _ hm hx).symm

/-! ### Profiles and class infima -/

/-- The class mass of `f` as a profile. -/
def classMassProfile : Profile C := Profile.ofFun fun E ↦ ⟨σ.classMass f E, σ.classMass_nonneg f E⟩

@[simp]
lemma coe_classMassProfile_apply (E : C) : (σ.classMassProfile f E : ℝ) = σ.classMass f E := rfl

/-- **The class infimum of a circle point.** If the class `γ` has a representative in `𝒮` that is
semistable for `σ`, the infimum of `ν^f_σ` over the objects of `𝒮` of class `γ` is `|f(γ)|`. -/
theorem classInf_classMassProfile {𝒮 : Set C} {γ : Λ}
    (h : ∃ S ∈ 𝒮, classOf C v S = γ ∧ ∃ φ, σ.slicing.P φ S) :
    (Profile.classInf 𝒮 (classOf C v) (σ.classMassProfile f) γ : ℝ) = |f γ| := by
  obtain ⟨S, hS𝒮, hSγ, φ, hφ⟩ := h
  have hmem : S ∈ Profile.classFibre 𝒮 (classOf C v) γ := ⟨hS𝒮, hSγ⟩
  refine le_antisymm ?_ ?_
  · have := Profile.classInf_le_of_mem (μ := σ.classMassProfile f) hmem
    refine (NNReal.coe_le_coe.2 this).trans ?_
    rw [coe_classMassProfile_apply, σ.classMass_of_semistable f hφ, hSγ]
  · exact Profile.le_classInf_of_forall_le (f := fun γ ↦ |f γ|)
      (fun S _ ↦ σ.abs_le_classMass f S) ⟨S, hmem⟩

/-- The class infimum of `ν^f_σ` is attained on a semistable representative. -/
theorem exists_classInf_classMassProfile_eq {𝒮 : Set C} {γ : Λ}
    (h : ∃ S ∈ 𝒮, classOf C v S = γ ∧ ∃ φ, σ.slicing.P φ S) :
    ∃ S ∈ Profile.classFibre 𝒮 (classOf C v) γ,
      σ.classMassProfile f S = Profile.classInf 𝒮 (classOf C v) (σ.classMassProfile f) γ := by
  obtain ⟨S, hS𝒮, hSγ, φ, hφ⟩ := h
  refine ⟨S, ⟨hS𝒮, hSγ⟩, NNReal.coe_injective ?_⟩
  rw [σ.classInf_classMassProfile f ⟨S, hS𝒮, hSγ, φ, hφ⟩, coe_classMassProfile_apply,
    σ.classMass_of_semistable f hφ, hSγ]

end PreStabilityCondition.WithClassMap

/-! ### Local constancy on a space of stability conditions -/

namespace StabilitySpaceHypotheses

variable {Stab : Type*} [PseudoMetricSpace Stab] {Γ : Type*} [Group Γ] [MulAction Γ Stab]
  (I : StabilitySpaceHypotheses C v Stab Γ) (f : Λ →+ ℝ)

/-- **Circle points are locally constant.** If the class norm has finitely many classes in every
ball and a real-linear `ℓ` has `ℓ ∘ Z_σ = f` on classes, then for every object `E` there is a
ball around `σ` on which `ν^f_τ(E) = ν^f_σ(E)`. Nothing is assumed at `τ`. -/
theorem exists_forall_dist_lt_classMass_eq [IsTriangulated C]
    (hN : ∀ r : ℝ, {x | I.classNorm x ≤ r}.Finite) {σ : Stab} (ℓ : ℂ →ₗ[ℝ] ℝ)
    (hℓ : ∀ γ, ℓ ((I.cond σ).Z γ) = f γ) (E : C) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ τ : Stab, dist σ τ < ε →
      (I.cond τ).classMass f E = (I.cond σ).classMass f E := by
  obtain ⟨F⟩ := (I.cond σ).slicing.hn_exists E
  obtain ⟨ε, hε, -, hall⟩ := I.exists_forall_dist_lt_hnFiltration hN σ F
  refine ⟨ε, hε, fun τ hd => ?_⟩
  obtain ⟨G, H, hG, -, -, hcount⟩ := hall τ hd
  rw [(I.cond τ).classMass_eq_sum f H, (I.cond σ).classMass_eq_sum f F]
  have hsum := PostnikovTower.sum_factor_eq_of_count_eq H.toPostnikovTower
    (fun k => (G k).toPostnikovTower) (fun X => |f (classOf C v X)|)
    (fun e => by simp only [classOf_iso C v e]) hcount
  refine hsum.trans (Finset.sum_congr rfl fun k _ => ?_)
  exact (I.cond σ).sum_abs_factor_eq_of_semistable f ℓ hℓ (G k).toPostnikovTower
    fun j => (hG k j).1

/-- Circle points are locally constant, as a filter statement. -/
theorem eventually_classMass_eq [IsTriangulated C]
    (hN : ∀ r : ℝ, {x | I.classNorm x ≤ r}.Finite) {σ : Stab} (ℓ : ℂ →ₗ[ℝ] ℝ)
    (hℓ : ∀ γ, ℓ ((I.cond σ).Z γ) = f γ) (E : C) :
    ∀ᶠ τ in 𝓝 σ, (I.cond τ).classMass f E = (I.cond σ).classMass f E := by
  obtain ⟨ε, hε, h⟩ := I.exists_forall_dist_lt_classMass_eq f hN ℓ hℓ E
  filter_upwards [Metric.ball_mem_nhds σ hε] with τ hτ
  exact h τ (by rw [dist_comm]; exact hτ)

/-- **Circle points are constant on connected sets.** On a preconnected set `S` of points `τ` at
each of which some real-linear `ℓ` has `ℓ ∘ Z_τ = f`, for instance a connected component of the
locus `Σ_w` of stability conditions whose plane contains `w`, the class mass `ν^f_τ` does not
depend on `τ`. -/
theorem classMass_eq_of_isPreconnected [IsTriangulated C]
    (hN : ∀ r : ℝ, {x | I.classNorm x ≤ r}.Finite) {S : Set Stab} (hS : _root_.IsPreconnected S)
    (hSf : ∀ τ ∈ S, ∃ ℓ : ℂ →ₗ[ℝ] ℝ, ∀ γ, ℓ ((I.cond τ).Z γ) = f γ) {σ τ : Stab}
    (hσ : σ ∈ S) (hτ : τ ∈ S) (E : C) :
    (I.cond τ).classMass f E = (I.cond σ).classMass f E := by
  have : PreconnectedSpace S := Subtype.preconnectedSpace hS
  let g : S → ℝ := fun x => (I.cond x).classMass f E
  have hg : IsLocallyConstant g := by
    rw [IsLocallyConstant.iff_eventually_eq]
    intro x
    obtain ⟨ℓ, hℓ⟩ := hSf x x.2
    exact continuous_subtype_val.continuousAt.eventually
      (p := fun y => (I.cond y).classMass f E = (I.cond x).classMass f E)
      (I.eventually_classMass_eq f hN ℓ hℓ E)
  exact hg.apply_eq_of_preconnectedSpace ⟨τ, hτ⟩ ⟨σ, hσ⟩

end StabilitySpaceHypotheses

end CategoryTheory.Triangulated
