/-
Copyright (c) 2026 Chris Dare. All rights reserved.
Released under the MIT license.
-/
import K3Twists.LinearAlgebra.QuadraticForm.PositiveConeGauge
import Mathlib.Analysis.Convex.Continuous
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Components of K3 type and their stable norm

Let `Λ` be a lattice of classes with a map `ι : Λ → V` to a finite-dimensional real vector space
carrying a bilinear form `B`, and fix a symmetric set `Δ ⊆ Λ` of classes of square `-2`. A family
of stability conditions, given here only through the classes of their stable and semistable
objects and their central charges `Z_σ : V → ℂ`, is **of K3 type** (`IsOfK3Type`) if for every `σ`

* (a) the rows of `Z_σ` span a positive definite plane,
* (b) the class of every `σ`-stable object lies in `C⁺ ∪ Δ`, where `C⁺ = {v : v² ≥ 0}`,
* (c) every nonzero class of `Λ` in `C⁺` and every class of `Δ` is the class of a
  `σ`-semistable object.

**The stable norm.** The stable norm `μ̄_σ` of `σ` is the largest seminorm bounded by `|Z_σ|` on
any symmetric set `Σ` of nonzero classes which contains the classes of the stable objects and
consists of classes of semistable objects. Taking this as the hypothesis `StableNormHypothesis`,
`stableNorm_eq_gauge` shows that for a family of K3 type `μ̄_σ = N_{Z_σ}`, the gauge of
`PositiveConeGauge`: the norm is a function of the central charge alone.

The step from lattice classes to the real cone is `le_norm_of_mem_posCone`: a seminorm bounded
by `|W|` on the lattice points of `C⁺` is bounded by `|W|` on `C⁺`, because the rational points of
the lattice are dense and `C⁺` is the closure of the open cone `{v² > 0}`.

## Main definitions

* `K3Type.IsPositivePlane B W`: the rows of `W` span a positive definite plane.
* `K3Type.ClassData`: central charges and the classes of stable and semistable objects.
* `K3Type.IsOfK3Type`: the three conditions.
* `K3Type.StableNormHypothesis`: the characterization of the stable norm by stable classes.

## Main statements

* `K3Type.le_norm_of_mem_posCone`: from lattice points of `C⁺` to all of `C⁺`.
* `K3Type.eq_gauge_of_isGreatest`: the largest seminorm bounded by `|W|` on the nonzero lattice
  points of `C⁺` and on `Δ` is `N_W`.
* `K3Type.stableNorm_eq_gauge`: for a family of K3 type the stable norm is `N_{Z_σ}`.
-/

open Filter Topology Set PositiveConeGauge

noncomputable section

namespace K3Type

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

/-- A bilinear form on a finite-dimensional space has continuous square `v ↦ B v v`. -/
theorem continuous_sq (B : LinearMap.BilinForm ℝ V) : Continuous fun v => B v v := by
  let Φ : V →ₗ[ℝ] (V →L[ℝ] ℝ) := LinearMap.toContinuousLinearMap.toLinearMap ∘ₗ B
  have hΦ : Continuous Φ := Φ.continuous_of_finiteDimensional
  exact (hΦ.clm_apply continuous_id).congr fun v => rfl

/-- A seminorm on a finite-dimensional space is continuous. -/
theorem _root_.Seminorm.continuous_of_finiteDimensional (p : Seminorm ℝ V) : Continuous p := by
  have h := p.convexOn.continuousOn_interior
  rw [interior_univ] at h
  exact continuousOn_univ.mp h

/-- **From lattice points to the cone.** Let `L ⊆ V` be a set whose rational multiples
`{v : n • v ∈ L for some n ≥ 1}` are dense, and suppose that some vector has positive square. A
seminorm bounded by `|W|` on the points of `L` in `C⁺` is bounded by `|W|` on `C⁺`. -/
theorem le_norm_of_mem_posCone (B : LinearMap.BilinForm ℝ V) {e : V} (he : 0 < B e e)
    (L : Set V) (hL : Dense {v : V | ∃ n : ℕ, 0 < n ∧ (n : ℝ) • v ∈ L})
    (W : V →ₗ[ℝ] ℂ) (p : Seminorm ℝ V) (hp : ∀ w ∈ L, w ∈ posCone B → p w ≤ ‖W w‖) :
    ∀ v ∈ posCone B, p v ≤ ‖W v‖ := by
  have hW : Continuous W := W.continuous_of_finiteDimensional
  have hcl : IsClosed {v : V | p v ≤ ‖W v‖} :=
    isClosed_le p.continuous_of_finiteDimensional hW.norm
  set U := {v : V | 0 < B v v} with hU
  have hUo : IsOpen U := isOpen_lt continuous_const (continuous_sq B)
  -- On the open cone the bound holds at the dense rational points, hence everywhere.
  have hsub : U ∩ {v : V | ∃ n : ℕ, 0 < n ∧ (n : ℝ) • v ∈ L} ⊆ {v | p v ≤ ‖W v‖} := by
    rintro v ⟨hv, n, hn, hnv⟩
    have hnpos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have hmem : (n : ℝ) • v ∈ posCone B := by
      rw [mem_posCone]
      simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]
      have : 0 < B v v := hv
      positivity
    have h := hp _ hnv hmem
    rw [map_smul_eq_mul, map_smul, norm_smul, Real.norm_eq_abs, abs_of_pos hnpos] at h
    exact le_of_mul_le_mul_left h hnpos
  have hU' : U ⊆ {v | p v ≤ ‖W v‖} :=
    (hL.open_subset_closure_inter hUo).trans (hcl.closure_subset_iff.mpr hsub)
  -- Every vector of `C⁺` is a limit of vectors of positive square.
  intro v hv
  rw [mem_posCone] at hv
  obtain ⟨s, hs⟩ : ∃ s : ℝ, s ^ 2 = 1 ∧ 0 ≤ s * (B v e + B e v) := by
    rcases le_or_gt 0 (B v e + B e v) with h | h
    · exact ⟨1, by norm_num, by linarith⟩
    · exact ⟨-1, by norm_num, by nlinarith⟩
  have hlim : Tendsto (fun n : ℕ => v + ((s / (n + 1 : ℝ)) • e)) atTop (𝓝 v) := by
    have : Tendsto (fun n : ℕ => s / (n + 1 : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    simpa using tendsto_const_nhds.add (this.smul_const e)
  have hmemU : ∀ n : ℕ, v + ((s / (n + 1 : ℝ)) • e) ∈ U := by
    intro n
    have hpos : (0 : ℝ) < n + 1 := by positivity
    show 0 < B (v + (s / (n + 1 : ℝ)) • e) (v + (s / (n + 1 : ℝ)) • e)
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
    have ht : 0 < s / (n + 1 : ℝ) * (s / (n + 1 : ℝ)) * B e e := by
      have : s / (n + 1 : ℝ) ≠ 0 := div_ne_zero (by rintro rfl; norm_num at hs) hpos.ne'
      exact mul_pos (mul_self_pos.mpr this) he
    have h2 : 0 ≤ s / (n + 1 : ℝ) * (B v e + B e v) := by
      rw [div_mul_eq_mul_div]; exact div_nonneg hs.2 hpos.le
    nlinarith
  exact hcl.mem_of_tendsto hlim (Eventually.of_forall fun n => hU' (hmemU n))

/-- **The largest seminorm on the lattice classes is the gauge.** Let `L ⊆ V` be the set of
lattice points, with dense rational multiples, `Δ ⊆ L` symmetric, and suppose some vector has
positive square. If `μ` is the largest seminorm bounded by `|W|` on the nonzero points of `L` in
`C⁺` and on `Δ`, then `μ = N_W`. -/
theorem eq_gauge_of_isGreatest (B : LinearMap.BilinForm ℝ V) {e : V} (he : 0 < B e e)
    (L : Set V) (hL : Dense {v : V | ∃ n : ℕ, 0 < n ∧ (n : ℝ) • v ∈ L})
    (Δ : Set V) (hΔ : ∀ δ ∈ Δ, -δ ∈ Δ) (W : V →ₗ[ℝ] ℂ) (μ : Seminorm ℝ V)
    (hμ : IsGreatest {p : Seminorm ℝ V |
      ∀ w ∈ {w ∈ L | w ≠ 0 ∧ w ∈ posCone B} ∪ Δ, p w ≤ ‖W w‖} μ) :
    μ = gauge B Δ hΔ ⟨e, he⟩ W := by
  refine le_antisymm ?_ (hμ.2 fun w hw => ?_)
  · refine le_gauge μ fun w hw => ?_
    rcases hw with hw | hw
    · refine le_norm_of_mem_posCone B he L hL W μ (fun w hwL hwC => ?_) w hw
      by_cases h0 : w = 0
      · simp [h0]
      · exact hμ.1 w (Or.inl ⟨hwL, h0, hwC⟩)
    · exact hμ.1 w (Or.inr hw)
  · rcases hw with hw | hw
    · exact gauge_le_norm (Or.inl hw.2.2)
    · exact gauge_le_norm (Or.inr hw)

/-- The rows of `W` span a **positive definite plane**: `W(v) = B(a, v) + i B(b, v)` with every
nonzero combination of `a` and `b` of positive square. -/
def IsPositivePlane (B : LinearMap.BilinForm ℝ V) (W : V →ₗ[ℝ] ℂ) : Prop :=
  ∃ a b : V, (∀ v, W v = ⟨B a v, B b v⟩) ∧
    ∀ s t : ℝ, (s, t) ≠ (0, 0) → 0 < B (s • a + t • b) (s • a + t • b)

omit [FiniteDimensional ℝ V] in
/-- A vector of positive square exists when some central charge has a positive definite plane
of rows. -/
theorem IsPositivePlane.exists_pos {B : LinearMap.BilinForm ℝ V} {W : V →ₗ[ℝ] ℂ}
    (h : IsPositivePlane B W) : ∃ e, 0 < B e e := by
  obtain ⟨a, b, -, h⟩ := h
  exact ⟨1 • a + 0 • b, h 1 0 (by simp)⟩

/-- **Central charges and classes of (semi)stable objects** of a family of stability conditions
indexed by `Stab`, with classes in a lattice `Λ` mapped to `V` by `ι`. -/
structure ClassData (Stab : Type*) (Λ : Type*) [AddCommGroup Λ] (V : Type*)
    [AddCommGroup V] [Module ℝ V] where
  /-- The map from the lattice to the real vector space. -/
  ι : Λ →+ V
  /-- The central charge of `σ`, extended real-linearly. -/
  Z : Stab → V →ₗ[ℝ] ℂ
  /-- `w` is the class of an object which is stable in `σ`. -/
  IsStableClass : Stab → Λ → Prop
  /-- `w` is the class of a nonzero object which is semistable in `σ`. -/
  IsSemistableClass : Stab → Λ → Prop
  /-- A stable object has nonzero central charge. -/
  Z_ne_zero : ∀ σ w, IsStableClass σ w → Z σ (ι w) ≠ 0

variable {Stab Λ : Type*} [AddCommGroup Λ]

/-- **A family of K3 type**, for the form `B` and the symmetric set `Δ` of classes of square
`-2`. -/
structure IsOfK3Type (D : ClassData Stab Λ V) (B : LinearMap.BilinForm ℝ V) (Δ : Set Λ) :
    Prop where
  neg_mem : ∀ δ ∈ Δ, -δ ∈ Δ
  sq_eq : ∀ δ ∈ Δ, B (D.ι δ) (D.ι δ) = -2
  /-- (a) The rows of every central charge span a positive definite plane. -/
  isPositivePlane : ∀ σ, IsPositivePlane B (D.Z σ)
  /-- (b) Stable classes lie in `C⁺ ∪ Δ`. -/
  stable_mem : ∀ σ w, D.IsStableClass σ w → D.ι w ∈ posCone B ∨ w ∈ Δ
  /-- (c) Every nonzero class in `C⁺` and every class of `Δ` is semistable. -/
  semistable : ∀ σ w, (w ≠ 0 ∧ D.ι w ∈ posCone B) ∨ w ∈ Δ → D.IsSemistableClass σ w

/-- **The stable norm through stable classes.** `μ σ` is the largest seminorm bounded by `|Z_σ|`
on every symmetric set `Σ` of nonzero classes which contains the classes of the `σ`-stable
objects and consists of classes of `σ`-semistable objects. This is a theorem about the stable
norm of a stability condition; here it is the hypothesis through which a seminorm-valued map
`μ` is recognized as the stable norm. -/
def StableNormHypothesis (D : ClassData Stab Λ V) (μ : Stab → Seminorm ℝ V) : Prop :=
  ∀ σ (T : Set Λ), (∀ w ∈ T, w ≠ 0) → (∀ w ∈ T, -w ∈ T) → (∀ w, D.IsStableClass σ w → w ∈ T) →
    (∀ w ∈ T, D.IsSemistableClass σ w) →
      IsGreatest {p : Seminorm ℝ V | ∀ w ∈ T, p (D.ι w) ≤ ‖D.Z σ (D.ι w)‖} (μ σ)

omit [FiniteDimensional ℝ V] in
/-- The image of `Δ`, a symmetric set. -/
theorem image_neg_mem {D : ClassData Stab Λ V} {Δ : Set Λ} (hΔ : ∀ δ ∈ Δ, -δ ∈ Δ) :
    ∀ δ ∈ D.ι '' Δ, -δ ∈ D.ι '' Δ := by
  rintro _ ⟨δ, hδ, rfl⟩
  exact ⟨-δ, hΔ δ hδ, by simp⟩

/-- **The stable norm of a family of K3 type is the gauge of its central charge.** If the family
is of K3 type, `ι` is injective with densely spread rational multiples and `μ` satisfies
`StableNormHypothesis`, then `μ σ = N_{Z_σ}` for every `σ`. -/
theorem stableNorm_eq_gauge {D : ClassData Stab Λ V} {B : LinearMap.BilinForm ℝ V} {Δ : Set Λ}
    (hK3 : IsOfK3Type D B Δ) (hι : Function.Injective D.ι)
    (hL : Dense {v : V | ∃ n : ℕ, 0 < n ∧ (n : ℝ) • v ∈ range D.ι})
    (μ : Stab → Seminorm ℝ V) (hμ : StableNormHypothesis D μ) (σ : Stab) :
    μ σ = gauge B (D.ι '' Δ) (image_neg_mem hK3.neg_mem)
      (hK3.isPositivePlane σ).exists_pos (D.Z σ) := by
  obtain ⟨e, he⟩ := (hK3.isPositivePlane σ).exists_pos
  -- The set `T`: nonzero classes of `C⁺` and the classes of `Δ`.
  set T : Set Λ := {w | w ≠ 0 ∧ D.ι w ∈ posCone B} ∪ Δ with hT
  have hδ0 : ∀ δ ∈ Δ, δ ≠ 0 := by
    intro δ hδ h0
    have := hK3.sq_eq δ hδ
    rw [h0] at this
    simp at this
  have hgr := hμ σ T
    (by rintro w (hw | hw); exacts [hw.1, hδ0 w hw])
    (by
      rintro w (hw | hw)
      · exact Or.inl ⟨neg_ne_zero.mpr hw.1, by simpa [mem_posCone] using hw.2⟩
      · exact Or.inr (hK3.neg_mem w hw))
    (by
      intro w hw
      rcases hK3.stable_mem σ w hw with h | h
      · refine Or.inl ⟨?_, h⟩
        rintro rfl
        exact D.Z_ne_zero σ 0 hw (by simp)
      · exact Or.inr h)
    (fun w hw => hK3.semistable σ w hw)
  refine eq_gauge_of_isGreatest B he (range D.ι) hL (D.ι '' Δ) _ (D.Z σ) (μ σ) ?_
  convert hgr using 2
  ext p
  constructor
  · intro hp w hw
    rcases hw with hw | hw
    · exact hp _ (Or.inl ⟨mem_range_self w, fun h => hw.1 (hι (h.trans D.ι.map_zero.symm)),
        hw.2⟩)
    · exact hp _ (Or.inr ⟨w, hw, rfl⟩)
  · intro hp x hx
    rcases hx with ⟨⟨w, rfl⟩, hx0, hxC⟩ | ⟨w, hw, rfl⟩
    · exact hp w (Or.inl ⟨fun h => hx0 (by rw [h, map_zero]), hxC⟩)
    · exact hp w (Or.inr hw)

end K3Type
