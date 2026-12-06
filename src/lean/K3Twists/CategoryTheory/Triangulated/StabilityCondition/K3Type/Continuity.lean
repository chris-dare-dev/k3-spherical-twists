/-
Copyright (c) 2026 Chris Dare. All rights reserved.
Released under the MIT license.
-/
import K3Twists.CategoryTheory.Triangulated.StabilityCondition.K3Type.Basic

/-!
# Continuity of the gauge and the period domain

Let `V` be a finite-dimensional real normed space with a symmetric nondegenerate form `B` of
signature `(2, ρ)`, and `Δ ⊆ V` a symmetric set of vectors of square `-2` with only finitely many
elements in each ball, as the image of the classes of square `-2` of a lattice (`IsK3Form`). For a
real-linear map `W : V → ℂ` let `N_W` be the gauge of `PositiveConeGauge`, the largest seminorm
bounded by `|W|` on `C⁺ ∪ Δ`.

The limits of central charges whose rows span positive definite planes have rows spanning a
subspace on which the form is positive semidefinite (`IsPositiveSemidefinite`). On such maps:

* `W ↦ N_W` is continuous for the topology of uniform convergence on compact sets, in particular
  on the unit sphere (`tendstoUniformlyOn_gauge`);
* `N_W` is a norm if and only if the rows of `W` span a positive definite plane and `W` vanishes
  on no element of `Δ` (`gauge_eq_zero_imp_iff`).

The key estimate (`exists_bound`) is that if the rows of `W` span a positive definite plane `P`,
then `|W(w)| ≥ κ ‖w‖` for some `κ > 0`, for all `w ∈ C⁺` and all `δ ∈ Δ` with `W(δ) ≠ 0`. On `C⁺`
it holds because `ker W = P^⊥` is negative definite (`exists_coercive`); on `Δ` because
`|δ_N|² = 2 + |δ_P|²`, so that only finitely many `δ` have small component in `P`. Then a map
`W'` with `‖W' - W‖ ≤ ηκ` has `|W'| ≥ (1 - η)|W|` on `C⁺ ∪ Δ`, whence `N_{W'} ≥ (1 - η) N_W`. The
opposite inequality in the limit comes from evaluating a fixed decomposition, and pointwise
convergence becomes uniform because the gauges have a common Lipschitz bound. When the rows of
`W` do not span a positive definite plane, `N_W = |W|` (`gauge_eq_norm_of_not_isPositivePlane`)
and `N_{W'} ≥ |W'|` gives the lower bound.

## Main definitions

* `K3Type.IsK3Form B Δ`: the form has signature `(2, ρ)` and `Δ` is a discrete symmetric set of
  vectors of square `-2`.
* `K3Type.IsPositiveSemidefinite B W`: the form is positive semidefinite on the span of the rows.

## Main statements

* `K3Type.exists_bound`: `|W| ≥ κ ‖·‖` on `C⁺` and on the roots where `W` does not vanish.
* `K3Type.tendsto_gauge`, `K3Type.tendstoUniformlyOn_gauge`: continuity of `W ↦ N_W`.
* `K3Type.gauge_eq_zero_imp_iff`: `N_W` is a norm if and only if `W` lies in the period domain.
-/

open Filter Topology Set PositiveConeGauge ConicGauge

noncomputable section

namespace K3Type

/-- A finite set on which `f` is positive has a positive lower bound for `f`. -/
theorem exists_pos_le_of_finite {α : Type*} {s : Set α} (hs : s.Finite) (f : α → ℝ)
    (hf : ∀ x ∈ s, 0 < f x) : ∃ c, 0 < c ∧ ∀ x ∈ s, c ≤ f x := by
  have hnn : ∀ y ∈ hs.toFinset, 0 ≤ (f y)⁻¹ :=
    fun y hy => (inv_pos.mpr (hf y (hs.mem_toFinset.mp hy))).le
  set S := ∑ y ∈ hs.toFinset, (f y)⁻¹
  have hS : 0 ≤ S := Finset.sum_nonneg hnn
  refine ⟨(1 + S)⁻¹, by positivity, fun x hx => ?_⟩
  have h1 : (f x)⁻¹ ≤ S :=
    Finset.single_le_sum (f := fun y => (f y)⁻¹) hnn (hs.mem_toFinset.mpr hx)
  calc (1 + S)⁻¹ ≤ ((f x)⁻¹)⁻¹ := inv_anti₀ (inv_pos.mpr (hf x hx)) (by linarith)
    _ = f x := inv_inv _

/-- The cost of a fixed decomposition depends continuously on the weight. -/
theorem _root_.ConicGauge.tendsto_cost {V : Type*} [AddCommGroup V] [Module ℝ V] {ι : Type*}
    {L : Filter ι} {F : ι → V → ℝ} {f : V → ℝ}
    (h : ∀ w, Tendsto (fun i => F i w) L (𝓝 (f w))) (l : List (ℝ × V)) :
    Tendsto (fun i => cost (F i) l) L (𝓝 (cost f l)) := by
  induction l with
  | nil => simpa [cost] using tendsto_const_nhds
  | cons p l ih =>
    simp only [cost, List.map_cons, List.sum_cons] at ih ⊢
    exact ((h p.2).const_mul p.1).add ih

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
variable {B : LinearMap.BilinForm ℝ V}

/-- **A form of signature `(2, ρ)` with a discrete set of roots.** `B` is symmetric and
nondegenerate, it is positive definite on some plane and negative semidefinite on the orthogonal
complement of every positive definite plane, and `Δ` is a symmetric set of vectors of square
`-2` with finitely many elements in every ball. -/
structure IsK3Form (B : LinearMap.BilinForm ℝ V) (Δ : Set V) : Prop where
  symm : ∀ x y, B x y = B y x
  nondeg : ∀ x, x ≠ 0 → ∃ y, B x y ≠ 0
  exists_plane : ∃ p q : V, ∀ s t : ℝ, (s, t) ≠ (0, 0) → 0 < B (s • p + t • q) (s • p + t • q)
  nonpos_of_orthogonal : ∀ p q : V,
    (∀ s t : ℝ, (s, t) ≠ (0, 0) → 0 < B (s • p + t • q) (s • p + t • q)) →
      ∀ w, B p w = 0 → B q w = 0 → B w w ≤ 0
  neg_mem : ∀ δ ∈ Δ, -δ ∈ Δ
  sq_eq : ∀ δ ∈ Δ, B δ δ = -2
  finite_le : ∀ r : ℝ, {δ ∈ Δ | ‖δ‖ ≤ r}.Finite

namespace IsK3Form

variable {Δ : Set V} (F : IsK3Form B Δ)
include F

omit [FiniteDimensional ℝ V] in
theorem exists_pos : ∃ e, 0 < B e e := by
  obtain ⟨p, q, h⟩ := F.exists_plane
  exact ⟨1 • p + 0 • q, h 1 0 (by simp)⟩

omit [FiniteDimensional ℝ V] in
theorem ne_zero {δ : V} (hδ : δ ∈ Δ) : δ ≠ 0 := by
  rintro rfl
  have := F.sq_eq 0 hδ
  simp at this

end IsK3Form

/-- The form is **positive semidefinite on the span of the rows** of `W`:
`W(v) = B(a, v) + i B(b, v)` with every combination of `a` and `b` of non-negative square. -/
def IsPositiveSemidefinite (B : LinearMap.BilinForm ℝ V) (W : V →ₗ[ℝ] ℂ) : Prop :=
  ∃ a b : V, (∀ v, W v = ⟨B a v, B b v⟩) ∧ ∀ s t : ℝ, 0 ≤ B (s • a + t • b) (s • a + t • b)

omit [FiniteDimensional ℝ V] in
theorem sq_norm_eq {W : V →ₗ[ℝ] ℂ} {a b : V} (hW : ∀ v, W v = ⟨B a v, B b v⟩) (v : V) :
    ‖W v‖ ^ 2 = B a v ^ 2 + B b v ^ 2 := by
  rw [hW, Complex.sq_norm, Complex.normSq_mk]; ring

omit [FiniteDimensional ℝ V] in
/-- A null vector `v` all of whose sums with multiples of `k` have non-positive square is
orthogonal to `k`. -/
theorem eq_zero_of_isotropic (hsymm : ∀ x y, B x y = B y x) {v k : V} (hv : B v v = 0)
    (h : ∀ t : ℝ, B (v + t • k) (v + t • k) ≤ 0) : B v k = 0 := by
  have := eq_zero_of_forall_nonneg (β := -B v k) (γ := -B k k) fun t => by
    have h := h t
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
      hv] at h
    rw [hsymm k v] at h
    nlinarith
  linarith

/-- **Coercivity.** If `B` is symmetric and nondegenerate, the rows `a, b` span a positive
definite plane and `B` is negative semidefinite on their orthogonal complement, then for some
`K, m > 0` one has `m ‖v‖² ≤ K (B(a, v)² + B(b, v)²) - v²` for all `v`. -/
theorem exists_coercive (hsymm : ∀ x y, B x y = B y x) (hnondeg : ∀ x, x ≠ 0 → ∃ y, B x y ≠ 0)
    {a b : V} (hsig : ∀ w, B a w = 0 → B b w = 0 → B w w ≤ 0)
    (hpos : ∀ s t : ℝ, (s, t) ≠ (0, 0) → 0 < B (s • a + t • b) (s • a + t • b)) :
    ∃ K m : ℝ, 0 < K ∧ 0 < m ∧ ∀ v, m * ‖v‖ ^ 2 ≤ K * (B a v ^ 2 + B b v ^ 2) - B v v := by
  have haa : 0 < B a a := by simpa using hpos 1 0 (by simp)
  -- Gram–Schmidt: `b₁ = b - α a` is orthogonal to `a`.
  obtain ⟨α, hα⟩ : ∃ α : ℝ, α = B a b / B a a := ⟨_, rfl⟩
  obtain ⟨b₁, hb₁⟩ : ∃ b₁ : V, b₁ = b - α • a := ⟨_, rfl⟩
  have hb : b = b₁ + α • a := by rw [hb₁]; abel
  have hab₁ : B a b₁ = 0 := by
    rw [hb₁, map_sub, map_smul, smul_eq_mul, hα, div_mul_cancel₀ _ haa.ne', sub_self]
  have hb₁a : B b₁ a = 0 := by rw [hsymm, hab₁]
  have hbb : 0 < B b₁ b₁ := by
    have h := hpos (-α) 1 (by simp)
    have e : (-α) • a + (1 : ℝ) • b = b₁ := by rw [hb₁]; module
    rwa [e] at h
  -- The projection to the orthogonal complement of the rows.
  obtain ⟨n, hn⟩ : ∃ n : V → V,
      ∀ v, n v = v - (B a v / B a a) • a - (B b₁ v / B b₁ b₁) • b₁ := ⟨_, fun _ => rfl⟩
  have hna : ∀ v, B a (n v) = 0 := by
    intro v; rw [hn]; simp only [map_sub, map_smul, smul_eq_mul, hab₁]; field_simp; ring
  have hnb₁ : ∀ v, B b₁ (n v) = 0 := by
    intro v; rw [hn]; simp only [map_sub, map_smul, smul_eq_mul, hb₁a]; field_simp; ring
  have hnb : ∀ v, B b (n v) = 0 := by
    intro v
    rw [hb, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, hna, hnb₁]
    simp
  have hnn : ∀ v, B (n v) (n v) = B v v - (B a v ^ 2 / B a a + B b₁ v ^ 2 / B b₁ b₁) := by
    intro v
    have h1 : B (n v) a = 0 := by rw [hsymm, hna]
    have h2 : B (n v) b₁ = 0 := by rw [hsymm, hnb₁]
    have h3 : B (n v) (n v) = B (n v) v := by
      nth_rewrite 2 [hn v]
      simp only [map_sub, map_smul, smul_eq_mul, h1, h2]; ring
    rw [h3, hsymm, hn v]
    simp only [map_sub, map_smul, smul_eq_mul, hsymm v a, hsymm v b₁]
    field_simp; ring
  -- The positive definite quadratic function `Q = |v_P|² + |v_N|²`.
  obtain ⟨Q, hQ⟩ : ∃ Q : V → ℝ,
      ∀ v, Q v = 2 * (B a v ^ 2 / B a a + B b₁ v ^ 2 / B b₁ b₁) - B v v := ⟨_, fun _ => rfl⟩
  have hQnn : ∀ v, B a v ^ 2 / B a a + B b₁ v ^ 2 / B b₁ b₁ - B (n v) (n v) = Q v := by
    intro v; rw [hnn, hQ]; ring
  have hQ0 : ∀ v, 0 ≤ Q v := by
    intro v
    rw [← hQnn]
    have := hsig (n v) (hna v) (hnb v)
    have : 0 ≤ B a v ^ 2 / B a a := by positivity
    have : 0 ≤ B b₁ v ^ 2 / B b₁ b₁ := by positivity
    linarith
  have hQpos : ∀ v, v ≠ 0 → 0 < Q v := by
    intro v hv
    refine (hQ0 v).lt_of_ne fun h => hv ?_
    have h' := hQnn v
    rw [← h] at h'
    have hn0 := hsig (n v) (hna v) (hnb v)
    have p1 : 0 ≤ B a v ^ 2 / B a a := by positivity
    have p2 : 0 ≤ B b₁ v ^ 2 / B b₁ b₁ := by positivity
    have e1 : B a v ^ 2 / B a a = 0 := by linarith
    have e2 : B b₁ v ^ 2 / B b₁ b₁ = 0 := by linarith
    have hav : B a v = 0 := by
      rcases div_eq_zero_iff.mp e1 with h | h
      · exact pow_eq_zero_iff two_ne_zero |>.mp h
      · exact absurd h haa.ne'
    have hb₁v : B b₁ v = 0 := by
      rcases div_eq_zero_iff.mp e2 with h | h
      · exact pow_eq_zero_iff two_ne_zero |>.mp h
      · exact absurd h hbb.ne'
    have hbv : B b v = 0 := by
      rw [hb]
      simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, hav,
        hb₁v]
      ring
    have hnv : n v = v := by rw [hn, hav, hb₁v]; simp
    have hvv : B v v = 0 := by
      have : B (n v) (n v) = 0 := by linarith
      rwa [hnv] at this
    obtain ⟨y, hy⟩ := hnondeg v hv
    refine absurd ?_ hy
    have hyn : y = n y + (B a y / B a a) • a + (B b₁ y / B b₁ b₁) • b₁ := by rw [hn]; abel
    rw [hyn]
    simp only [map_add, map_smul, smul_eq_mul, hsymm v a, hsymm v b₁, hav, hb₁v, mul_zero,
      add_zero]
    refine eq_zero_of_isotropic hsymm hvv fun t => hsig _ ?_ ?_
    · simp [hav, hna]
    · simp [hbv, hnb]
  have hQc : Continuous Q := by
    have h1 : Continuous fun v => B a v := (B a).continuous_of_finiteDimensional
    have h2 : Continuous fun v => B b₁ v := (B b₁).continuous_of_finiteDimensional
    have : Q = fun v => 2 * (B a v ^ 2 / B a a + B b₁ v ^ 2 / B b₁ b₁) - B v v := funext hQ
    rw [this]
    exact ((((h1.pow 2).div_const _).add ((h2.pow 2).div_const _)).const_mul 2).sub
      (continuous_sq B)
  have hhom : ∀ (t : ℝ) v, Q (t • v) = t ^ 2 * Q v := by
    intro t v
    rw [hQ, hQ]
    simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]
    ring
  -- The minimum of `Q` on the unit sphere.
  have key : ∃ m, 0 < m ∧ ∀ v, m * ‖v‖ ^ 2 ≤ Q v := by
    by_cases hne : (Metric.sphere (0 : V) 1).Nonempty
    · obtain ⟨u, hu, hmin⟩ :=
        (isCompact_sphere (0 : V) 1).exists_isMinOn hne hQc.continuousOn
      have hu1 : ‖u‖ = 1 := by simpa using hu
      have hu0 : u ≠ 0 := by rintro rfl; simp at hu1
      refine ⟨Q u, hQpos u hu0, fun v => ?_⟩
      by_cases hv : v = 0
      · subst hv; simp [hQ0]
      · have hvn : 0 < ‖v‖ := norm_pos_iff.mpr hv
        have hmem : ‖v‖⁻¹ • v ∈ Metric.sphere (0 : V) 1 := by
          simp [norm_smul, hvn.ne']
        have h := isMinOn_iff.mp hmin _ hmem
        rw [hhom] at h
        have h2 : 0 < ‖v‖ ^ 2 := by positivity
        calc Q u * ‖v‖ ^ 2 ≤ (‖v‖⁻¹) ^ 2 * Q v * ‖v‖ ^ 2 :=
              mul_le_mul_of_nonneg_right h h2.le
          _ = Q v := by field_simp
    · refine ⟨1, one_pos, fun v => ?_⟩
      have hv : v = 0 := by
        by_contra hv
        exact hne ⟨‖v‖⁻¹ • v, by simp [norm_smul, norm_ne_zero_iff.mpr hv]⟩
      subst hv; simp [hQ0]
  obtain ⟨m, hm, hmQ⟩ := key
  -- Comparing `|v_P|²` with `B(a, v)² + B(b, v)²`.
  set C := 1 / B a a + 2 / B b₁ b₁ + 2 * α ^ 2 / B b₁ b₁ with hC
  refine ⟨2 * C, m, by positivity, hm, fun v => ?_⟩
  have hy₁ : B b₁ v = B b v - α * B a v := by
    rw [hb₁]; simp [map_sub, map_smul]
  have hP : B a v ^ 2 / B a a + B b₁ v ^ 2 / B b₁ b₁ ≤ C * (B a v ^ 2 + B b v ^ 2) := by
    rw [hy₁]
    have e1 : (B b v - α * B a v) ^ 2 ≤ 2 * B b v ^ 2 + 2 * α ^ 2 * B a v ^ 2 := by
      nlinarith [sq_nonneg (B b v + α * B a v)]
    have e2 : (B b v - α * B a v) ^ 2 / B b₁ b₁ ≤
        (2 * B b v ^ 2 + 2 * α ^ 2 * B a v ^ 2) / B b₁ b₁ :=
      div_le_div_of_nonneg_right e1 hbb.le
    have e3 : C * (B a v ^ 2 + B b v ^ 2) = B a v ^ 2 / B a a +
        (2 * B b v ^ 2 + 2 * α ^ 2 * B a v ^ 2) / B b₁ b₁ +
        (B b v ^ 2 / B a a + 2 * B a v ^ 2 / B b₁ b₁ + 2 * α ^ 2 * B b v ^ 2 / B b₁ b₁) := by
      rw [hC]; ring
    have e4 : 0 ≤ B b v ^ 2 / B a a + 2 * B a v ^ 2 / B b₁ b₁ +
        2 * α ^ 2 * B b v ^ 2 / B b₁ b₁ := by positivity
    linarith
  have := hmQ v
  rw [hQ] at this
  linarith

/-- **The lower bound on `C⁺ ∪ Δ`.** If the rows of `W` span a positive definite plane, then for
some `κ > 0` one has `κ ‖w‖ ≤ |W(w)|` for every `w ∈ C⁺` and every `δ ∈ Δ` with `W(δ) ≠ 0`. -/
theorem exists_bound {Δ : Set V} (F : IsK3Form B Δ) {W : V →ₗ[ℝ] ℂ} {a b : V}
    (hW : ∀ v, W v = ⟨B a v, B b v⟩)
    (hpos : ∀ s t : ℝ, (s, t) ≠ (0, 0) → 0 < B (s • a + t • b) (s • a + t • b)) :
    ∃ κ, 0 < κ ∧ (∀ w ∈ posCone B, κ * ‖w‖ ≤ ‖W w‖) ∧
      ∀ δ ∈ Δ, W δ ≠ 0 → κ * ‖δ‖ ≤ ‖W δ‖ := by
  obtain ⟨K, m, hK, hm, hKm⟩ :=
    exists_coercive F.symm F.nondeg (F.nonpos_of_orthogonal a b hpos) hpos
  have hsq : ∀ v, m * ‖v‖ ^ 2 ≤ K * ‖W v‖ ^ 2 - B v v := fun v => by
    rw [sq_norm_eq hW]; exact hKm v
  obtain ⟨κ₁, hκ₁⟩ : ∃ κ₁, κ₁ = Real.sqrt (m / (2 * K)) := ⟨_, rfl⟩
  have hκ₁sq : κ₁ ^ 2 = m / (2 * K) := by rw [hκ₁]; exact Real.sq_sqrt (by positivity)
  have hκ₁pos : 0 < κ₁ := by rw [hκ₁]; exact Real.sqrt_pos.mpr (by positivity)
  have hroot : ∀ v, m * ‖v‖ ^ 2 ≤ 2 * K * ‖W v‖ ^ 2 → κ₁ * ‖v‖ ≤ ‖W v‖ := by
    intro v h
    have h' : (κ₁ * ‖v‖) ^ 2 ≤ ‖W v‖ ^ 2 := by
      rw [mul_pow, hκ₁sq, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
      linarith
    exact (pow_le_pow_iff_left₀ (by positivity) (norm_nonneg _) two_ne_zero).mp h'
  -- The roots with small norm.
  set T := {δ ∈ Δ | ‖δ‖ ≤ 4 / m + 1 ∧ W δ ≠ 0} with hT
  have hTf : T.Finite := (F.finite_le (4 / m + 1)).subset fun δ hδ => ⟨hδ.1, hδ.2.1⟩
  obtain ⟨κ₂, hκ₂, hκ₂T⟩ := exists_pos_le_of_finite hTf (fun δ => ‖W δ‖ / ‖δ‖) fun δ hδ =>
    div_pos (norm_pos_iff.mpr hδ.2.2) (norm_pos_iff.mpr (F.ne_zero hδ.1))
  refine ⟨min κ₁ κ₂, lt_min hκ₁pos hκ₂, fun w hw => ?_, fun δ hδ hWδ => ?_⟩
  · refine (mul_le_mul_of_nonneg_right (min_le_left _ _) (norm_nonneg _)).trans (hroot w ?_)
    have := hsq w
    have hw' : 0 ≤ B w w := hw
    nlinarith [sq_nonneg ‖W w‖]
  · by_cases hbig : 4 ≤ m * ‖δ‖ ^ 2
    · refine (mul_le_mul_of_nonneg_right (min_le_left _ _) (norm_nonneg _)).trans (hroot δ ?_)
      have := hsq δ
      rw [F.sq_eq δ hδ] at this
      linarith
    · push Not at hbig
      have hδ0 : 0 < ‖δ‖ := norm_pos_iff.mpr (F.ne_zero hδ)
      have hsmall : ‖δ‖ ≤ 4 / m + 1 := by
        have : ‖δ‖ ^ 2 < 4 / m := by rw [lt_div_iff₀ hm]; linarith
        nlinarith [sq_nonneg (‖δ‖ - 1)]
      have h := hκ₂T δ ⟨hδ, hsmall, hWδ⟩
      rw [le_div_iff₀ hδ0] at h
      exact (mul_le_mul_of_nonneg_right (min_le_right _ _) (norm_nonneg _)).trans h

section Comparison

variable {Δ : Set V} {hΔ : ∀ δ ∈ Δ, -δ ∈ Δ} {he : ∃ e, 0 < B e e}

omit [FiniteDimensional ℝ V] in
/-- If `c |W| ≤ |W'|` on `C⁺ ∪ Δ` then `c N_W ≤ N_{W'}`. -/
theorem mul_gauge_le {W W' : V →ₗ[ℝ] ℂ} {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ w ∈ posCone B ∪ Δ, c * ‖W w‖ ≤ ‖W' w‖) (v : V) :
    c * gauge B Δ hΔ he W v ≤ gauge B Δ hΔ he W' v := by
  refine (data B Δ hΔ he W').le_gauge_of_le_cost fun l hl => ?_
  calc c * gauge B Δ hΔ he W v ≤ c * cost (fun w => ‖W w‖) l :=
        mul_le_mul_of_nonneg_left ((data B Δ hΔ he W).gauge_le_cost hl) hc
    _ = cost (fun w => c * ‖W w‖) l := (cost_const_mul c l).symm
    _ ≤ cost (fun w => ‖W' w‖) l := cost_mono h hl

omit [FiniteDimensional ℝ V] in
/-- If `κ ‖·‖ ≤ |W|` on `C⁺ ∪ Δ` then `κ ‖·‖ ≤ N_W`. -/
theorem mul_norm_le_gauge {W : V →ₗ[ℝ] ℂ} {κ : ℝ} (hκ : 0 ≤ κ)
    (h : ∀ w ∈ posCone B ∪ Δ, κ * ‖w‖ ≤ ‖W w‖) (v : V) :
    κ * ‖v‖ ≤ gauge B Δ hΔ he W v := by
  refine (data B Δ hΔ he W).le_gauge_of_le_cost fun l hl => ?_
  calc κ * ‖v‖ ≤ κ * cost (fun w => ‖w‖) l :=
        mul_le_mul_of_nonneg_left (seminorm_le_cost (normSeminorm ℝ V) hl) hκ
    _ = cost (fun w => κ * ‖w‖) l := (cost_const_mul κ l).symm
    _ ≤ _ := cost_mono h hl

variable (B Δ hΔ he) in
/-- The gauge with the norm as the weight on `C⁺ ∪ Δ`. -/
def normData : Data V where
  S := posCone B ∪ Δ
  f w := ‖w‖
  neg_mem := (data B Δ hΔ he 0).neg_mem
  weight_neg w _ := norm_neg w
  weight_nonneg w _ := norm_nonneg w
  exists_decomp := (data B Δ hΔ he 0).exists_decomp

omit [FiniteDimensional ℝ V] in
/-- If `|W| ≤ c ‖·‖` then `N_W` is bounded by `c` times the gauge of the norm. -/
theorem gauge_le_mul_normGauge {W : V →ₗ[ℝ] ℂ} {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ w, ‖W w‖ ≤ c * ‖w‖) (v : V) :
    gauge B Δ hΔ he W v ≤ c * (normData B Δ hΔ he).gauge v := by
  refine le_of_forall_pos_lt_add fun ε hε => ?_
  obtain ⟨l, hl, hlt⟩ := (normData B Δ hΔ he).exists_cost_lt v
    (ε := ε / (c + 1)) (by positivity)
  have hcε : c * (ε / (c + 1)) < ε := by
    rw [mul_div_assoc', div_lt_iff₀ (by positivity)]; nlinarith
  calc gauge B Δ hΔ he W v ≤ cost (fun w => ‖W w‖) l := (data B Δ hΔ he W).gauge_le_cost hl
    _ ≤ cost (fun w => c * ‖w‖) l := cost_mono (fun w _ => h w) hl
    _ = c * cost (fun w => ‖w‖) l := cost_const_mul c l
    _ ≤ c * ((normData B Δ hΔ he).gauge v + ε / (c + 1)) :=
        mul_le_mul_of_nonneg_left hlt.le hc
    _ < c * (normData B Δ hΔ he).gauge v + ε := by rw [mul_add]; linarith

end Comparison

omit [FiniteDimensional ℝ V] in
/-- Seminorms bounded by a common multiple of the norm which converge pointwise converge
uniformly on compact sets. -/
theorem tendstoUniformlyOn_of_bound {ι : Type*} {L : Filter ι} {p : ι → Seminorm ℝ V}
    {q : Seminorm ℝ V} {K : Set V} (hK : IsCompact K) {C : ℝ}
    (hp : ∀ᶠ i in L, ∀ v, p i v ≤ C * ‖v‖) (hq : ∀ v, q v ≤ C * ‖v‖)
    (h : ∀ v, Tendsto (fun i => p i v) L (𝓝 (q v))) :
    TendstoUniformlyOn (fun i v => p i v) (fun v => q v) L K := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  obtain ⟨δ, hδ⟩ : ∃ δ, δ = ε / (4 * (|C| + 1)) := ⟨_, rfl⟩
  have hδpos : 0 < δ := by rw [hδ]; positivity
  have hCδ : (|C| + 1) * δ = ε / 4 := by rw [hδ]; field_simp
  obtain ⟨t, -, ht, hcover⟩ := finite_cover_balls_of_compact hK hδpos
  have hev : ∀ᶠ i in L, ∀ u ∈ t, dist (q u) (p i u) < ε / 2 := by
    rw [eventually_all_finite ht]
    intro u _
    refine ((h u).eventually (Metric.ball_mem_nhds (q u) (half_pos hε))).mono fun i hi => ?_
    rw [dist_comm]; exact hi
  filter_upwards [hev, hp] with i hi hpi
  intro x hx
  obtain ⟨u, hu, hxu⟩ := mem_iUnion₂.mp (hcover hx)
  have hxu' : ‖x - u‖ < δ := by rw [← dist_eq_norm]; exact Metric.mem_ball.mp hxu
  have hb : C * ‖x - u‖ ≤ ε / 4 := by
    rw [← hCδ]
    nlinarith [mul_le_mul_of_nonneg_right (le_abs_self C) (norm_nonneg (x - u)),
      mul_le_mul_of_nonneg_left hxu'.le (abs_nonneg C), norm_nonneg (x - u)]
  have h1 := abs_le.mp ((abs_sub_map_le_sub q x u).trans (hq _))
  have h2 := abs_le.mp ((abs_sub_map_le_sub (p i) x u).trans (hpi _))
  have h3 := hi u hu
  rw [Real.dist_eq, abs_lt] at h3
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2, h3.1, h3.2]

/-! ## Continuity -/

section Continuity

variable {Δ : Set V} (F : IsK3Form B Δ)
variable {ι : Type*} {L : Filter ι} {Wn : ι → V →L[ℝ] ℂ} {W : V →L[ℝ] ℂ}

/-- **Pointwise continuity of `W ↦ N_W`** at a map whose rows span a subspace on which the form
is positive semidefinite. -/
theorem tendsto_gauge (hlim : Tendsto Wn L (𝓝 W))
    (hW : IsPositiveSemidefinite B (W : V →ₗ[ℝ] ℂ)) (v : V) :
    Tendsto (fun i => gauge B Δ F.neg_mem F.exists_pos (Wn i : V →ₗ[ℝ] ℂ) v) L
      (𝓝 (gauge B Δ F.neg_mem F.exists_pos (W : V →ₗ[ℝ] ℂ) v)) := by
  have happ : ∀ w, Tendsto (fun i => ‖Wn i w‖) L (𝓝 ‖W w‖) := fun w =>
    (((continuous_id.clm_apply continuous_const).tendsto W).comp hlim).norm
  refine tendsto_order.2 ⟨fun c hc => ?_, fun c hc => ?_⟩
  · -- The lower bound.
    obtain ⟨a, b, hab, hpsd⟩ := hW
    by_cases hP : ∀ s t : ℝ, (s, t) ≠ (0, 0) → 0 < B (s • a + t • b) (s • a + t • b)
    · obtain ⟨κ, hκ, hC, hD⟩ := exists_bound F hab hP
      set N := gauge B Δ F.neg_mem F.exists_pos (W : V →ₗ[ℝ] ℂ)
      have hb : ∀ η, 0 ≤ η → η ≤ 1 → ∀ W' : V →L[ℝ] ℂ, ‖W' - W‖ ≤ η * κ →
          (1 - η) * N v ≤ gauge B Δ F.neg_mem F.exists_pos (W' : V →ₗ[ℝ] ℂ) v := by
        intro η h0 h1 W' hW'
        refine mul_gauge_le (by linarith) (fun w hw => ?_) v
        simp only [ContinuousLinearMap.coe_coe] at hC hD ⊢
        have hdiff : ‖W' w - W w‖ ≤ η * κ * ‖w‖ := by
          rw [show W' w - W w = (W' - W) w from rfl]
          exact ((W' - W).le_opNorm w).trans (mul_le_mul_of_nonneg_right hW' (norm_nonneg w))
        have htri := norm_sub_le (W' w) (W' w - W w)
        rw [sub_sub_cancel] at htri
        by_cases hw0 : W w = 0
        · rw [hw0, norm_zero, mul_zero]; exact norm_nonneg _
        · have hκw : κ * ‖w‖ ≤ ‖W w‖ := by
            rcases hw with hw | hw
            · exact hC w hw
            · exact hD w hw hw0
          have := mul_le_mul_of_nonneg_left hκw h0
          nlinarith
      rcases lt_or_ge c 0 with hc0 | hc0
      · exact Eventually.of_forall fun i => hc0.trans_le (apply_nonneg _ _)
      · have hNpos : 0 < N v := hc0.trans_lt hc
        obtain ⟨η, hη⟩ : ∃ η, η = (N v - c) / (N v + 1) := ⟨_, rfl⟩
        have hη0 : 0 < η := by rw [hη]; exact div_pos (by linarith) (by linarith)
        have hη1 : η ≤ 1 := by rw [hη, div_le_one (by linarith)]; linarith
        have hcη : c < (1 - η) * N v := by
          have : η * N v < N v - c := by
            rw [hη, div_mul_eq_mul_div, div_lt_iff₀ (by linarith)]
            nlinarith
          linarith
        refine (hlim.eventually (Metric.ball_mem_nhds W (mul_pos hη0 hκ))).mono fun i hi => ?_
        refine hcη.trans_le (hb η hη0.le hη1 (Wn i) ?_)
        rw [← dist_eq_norm]; exact (Metric.mem_ball.mp hi).le
    · push Not at hP
      obtain ⟨s, t, hst, hle⟩ := hP
      have hnot : ∃ s t : ℝ, (s, t) ≠ (0, 0) ∧ B (s • a + t • b) (s • a + t • b) = 0 :=
        ⟨s, t, hst, le_antisymm hle (hpsd s t)⟩
      have hN := gauge_eq_norm_of_not_isPositivePlane (hΔ := F.neg_mem) (he := F.exists_pos)
        F.symm F.nondeg F.exists_plane hab hpsd hnot v
      rw [hN] at hc
      exact ((happ v).eventually_const_lt hc).mono fun i hi => hi.trans_le (norm_le_gauge v)
  · -- The upper bound, from a fixed decomposition.
    obtain ⟨l, hl, hlt⟩ := (data B Δ F.neg_mem F.exists_pos (W : V →ₗ[ℝ] ℂ)).exists_cost_lt v
      (ε := c - gauge B Δ F.neg_mem F.exists_pos (W : V →ₗ[ℝ] ℂ) v) (by linarith)
    have hlt' : cost (fun w => ‖W w‖) l < c := by
      have h := hlt
      change cost (fun w => ‖W w‖) l <
        gauge B Δ F.neg_mem F.exists_pos (W : V →ₗ[ℝ] ℂ) v + _ at h
      linarith
    refine ((tendsto_cost happ l).eventually_lt_const hlt').mono fun i hi => ?_
    exact ((data B Δ F.neg_mem F.exists_pos (Wn i : V →ₗ[ℝ] ℂ)).gauge_le_cost hl).trans_lt hi

/-- **Continuity of `W ↦ N_W`.** At a map whose rows span a subspace on which
the form is positive semidefinite, `N_{W_i} → N_W` uniformly on every compact set as `W_i → W`. -/
theorem tendstoUniformlyOn_gauge (hlim : Tendsto Wn L (𝓝 W))
    (hW : IsPositiveSemidefinite B (W : V →ₗ[ℝ] ℂ)) {K : Set V} (hK : IsCompact K) :
    TendstoUniformlyOn (fun i v => gauge B Δ F.neg_mem F.exists_pos (Wn i : V →ₗ[ℝ] ℂ) v)
      (fun v => gauge B Δ F.neg_mem F.exists_pos (W : V →ₗ[ℝ] ℂ) v) L K := by
  set G := (normData B Δ F.neg_mem F.exists_pos).gauge
  obtain ⟨C₀, hC₀, hG⟩ := G.bound_of_continuous_normedSpace G.continuous_of_finiteDimensional
  have hbd : ∀ W' : V →L[ℝ] ℂ, ∀ v,
      gauge B Δ F.neg_mem F.exists_pos (W' : V →ₗ[ℝ] ℂ) v ≤ (‖W'‖ * C₀) * ‖v‖ := by
    intro W' v
    refine (gauge_le_mul_normGauge (norm_nonneg W') (fun w => W'.le_opNorm w) v).trans ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (hG v) (norm_nonneg _)
  have hev : ∀ᶠ i in L, ‖Wn i‖ ≤ ‖W‖ + 1 := hlim.norm (Iic_mem_nhds (lt_add_one _))
  exact tendstoUniformlyOn_of_bound (p := fun i => gauge B Δ F.neg_mem F.exists_pos
      (Wn i : V →ₗ[ℝ] ℂ)) hK (C := (‖W‖ + 1) * C₀)
    (hev.mono fun i hi v => (hbd _ v).trans (by gcongr))
    (fun v => (hbd W v).trans (by gcongr; linarith)) (tendsto_gauge F hlim hW)

/-- Uniform convergence on the unit sphere. -/
theorem tendstoUniformlyOn_sphere_gauge (hlim : Tendsto Wn L (𝓝 W))
    (hW : IsPositiveSemidefinite B (W : V →ₗ[ℝ] ℂ)) :
    TendstoUniformlyOn (fun i v => gauge B Δ F.neg_mem F.exists_pos (Wn i : V →ₗ[ℝ] ℂ) v)
      (fun v => gauge B Δ F.neg_mem F.exists_pos (W : V →ₗ[ℝ] ℂ) v) L
      (Metric.sphere 0 1) :=
  tendstoUniformlyOn_gauge F hlim hW (isCompact_sphere 0 1)

end Continuity

/-! ## The norm criterion -/

section Norm

variable {Δ : Set V} (F : IsK3Form B Δ)
include F

omit [FiniteDimensional ℝ V] in
/-- If the form is positive semidefinite on the span of the rows of `W` but this span is not a
positive definite plane, then `W` vanishes on a nonzero vector. -/
theorem exists_ne_zero_of_not_isPositivePlane {W : V →ₗ[ℝ] ℂ} {a b : V}
    (hW : ∀ v, W v = ⟨B a v, B b v⟩)
    (hpsd : ∀ s t : ℝ, 0 ≤ B (s • a + t • b) (s • a + t • b))
    (hnot : ∃ s t : ℝ, (s, t) ≠ (0, 0) ∧ B (s • a + t • b) (s • a + t • b) = 0) :
    ∃ k : V, k ≠ 0 ∧ W k = 0 := by
  have hsymm := F.symm
  obtain ⟨s, t, hst, hnull⟩ := hnot
  set e := s • a + t • b with he_def
  by_cases he0 : e = 0
  · -- The rows are proportional: a vector of positive square in their kernel.
    obtain ⟨r, hr⟩ : ∃ r : V, ∀ k, B r k = 0 → W k = 0 := by
      by_cases ht : t = 0
      · have hs : s ≠ 0 := by rintro rfl; exact hst (by simp [ht])
        have ha : a = 0 := by
          have : s • a = 0 := by simpa [he_def, ht] using he0
          exact (smul_eq_zero.mp this).resolve_left hs
        refine ⟨b, fun k hk => ?_⟩
        rw [hW, ha, hk]; simp; rfl
      · refine ⟨a, fun k hk => ?_⟩
        have h0 : B e k = 0 := by rw [he0]; simp
        simp only [he_def, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
          smul_eq_mul, hk, mul_zero, zero_add] at h0
        have hbk : B b k = 0 := (mul_eq_zero.mp h0).resolve_left ht
        rw [hW, hk, hbk]; rfl
    obtain ⟨p, q, hpq⟩ := F.exists_plane
    obtain ⟨k₀, hk₀r, hk₀⟩ : ∃ k₀ : V, B r k₀ = 0 ∧ 0 < B k₀ k₀ := by
      by_cases h : B r q = 0 ∧ B r p = 0
      · exact ⟨1 • p + 0 • q, by simp [h.2], hpq 1 0 (by simp)⟩
      · refine ⟨B r q • p + (-B r p) • q, ?_, hpq _ _ ?_⟩
        · simp only [map_add, map_smul, smul_eq_mul]; ring
        · intro h'
          simp only [Prod.mk.injEq, neg_eq_zero] at h'
          exact h ⟨h'.1, h'.2⟩
    exact ⟨k₀, fun h => by rw [h] at hk₀; simp at hk₀, hr k₀ hk₀r⟩
  · -- A nonzero null vector of the span, orthogonal to the span.
    have horth : ∀ x : V, (∃ s' t' : ℝ, x = s' • a + t' • b) → B e x = 0 := by
      rintro x ⟨s', t', hx⟩
      refine eq_zero_of_forall_nonneg (γ := B x x) fun l => ?_
      have hexp : B (e + l • x) (e + l • x) = 2 * l * B e x + l ^ 2 * B x x := by
        simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
          hnull]
        rw [hsymm x e]; ring
      have hmem : e + l • x = (s + l * s') • a + (t + l * t') • b := by
        rw [he_def, hx]; module
      have := hpsd (s + l * s') (t + l * t')
      rwa [← hmem, hexp] at this
    have hWe : W e = 0 := by
      rw [hW, hsymm a e, hsymm b e, horth a ⟨1, 0, by simp⟩, horth b ⟨0, 1, by simp⟩]; rfl
    exact ⟨e, he0, hWe⟩

/-- **The norm criterion.** If the form is positive semidefinite on the span
of the rows of `W`, then `N_W` is a norm if and only if `W` lies in the period domain: its rows
span a positive definite plane and it vanishes on no element of `Δ`. -/
theorem gauge_eq_zero_imp_iff {W : V →ₗ[ℝ] ℂ} (hW : IsPositiveSemidefinite B W) :
    (∀ v, gauge B Δ F.neg_mem F.exists_pos W v = 0 → v = 0) ↔
      IsPositivePlane B W ∧ ∀ δ ∈ Δ, W δ ≠ 0 := by
  constructor
  · intro h
    refine ⟨?_, fun δ hδ hWδ => F.ne_zero hδ (h δ ?_)⟩
    · obtain ⟨a, b, hab, hpsd⟩ := hW
      by_contra hP
      have hnot : ∃ s t : ℝ, (s, t) ≠ (0, 0) ∧ B (s • a + t • b) (s • a + t • b) = 0 := by
        by_contra hn
        push Not at hn
        exact hP ⟨a, b, hab, fun s t hst => (hpsd s t).lt_of_ne (hn s t hst).symm⟩
      obtain ⟨k, hk0, hWk⟩ := exists_ne_zero_of_not_isPositivePlane F hab hpsd hnot
      refine hk0 (h k ?_)
      rw [gauge_eq_norm_of_not_isPositivePlane (hΔ := F.neg_mem) (he := F.exists_pos)
        F.symm F.nondeg F.exists_plane hab hpsd hnot, hWk, norm_zero]
    · exact le_antisymm ((gauge_le_norm (Or.inr hδ)).trans (by rw [hWδ, norm_zero]))
        (apply_nonneg _ _)
  · rintro ⟨⟨a, b, hab, hpos⟩, hroots⟩ v hv
    obtain ⟨κ, hκ, hC, hD⟩ := exists_bound F hab hpos
    have hb : ∀ w ∈ posCone B ∪ Δ, κ * ‖w‖ ≤ ‖W w‖ := by
      rintro w (hw | hw)
      · exact hC w hw
      · exact hD w hw (hroots w hw)
    have h := mul_norm_le_gauge (hΔ := F.neg_mem) (he := F.exists_pos) hκ.le hb v
    rw [hv, ← mul_zero κ] at h
    exact norm_le_zero_iff.mp (le_of_mul_le_mul_left h hκ)

end Norm

end K3Type
