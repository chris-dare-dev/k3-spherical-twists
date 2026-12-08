/-
Copyright (c) 2026 Chris Dare. All rights reserved.
Released under the MIT license.
-/
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.LinearAlgebra.BilinearForm.Properties
import Mathlib.Topology.Order.Compact

/-!
# The gap of three roots

Let `B` be a symmetric bilinear form on a real vector space `V` (the Mukai pairing), `K` a nonzero
subspace on which `B` is negative definite (the kernel of a central charge), and `a, b₁, b₃` three
roots (`B(x, x) = -2`) with `|B(a, b₁)| > 2`, whose span together with `K` is `V`. Put
`b₂ = b₁ + B(a, b₁) a`, the reflection of `b₁` in `a`.

**The gap.** If a symmetric bilinear form `A` is nonpositive on `K`, nonnegative on the null
vectors of `B` and on the four roots `a, b₁, b₂, b₃`, then
`θ(A) = A(b₁, b₁) + A(b₂, b₂) + A(b₃, b₃)` is positive unless `A = 0`
(`Mukai.eq_zero_of_threeRootSum_eq_zero`, `Mukai.threeRootSum_pos`).

The proof first makes `A - λB` positive semidefinite for some `λ ≥ 0`: for `B(u, u) = 1` and
`B(v, v) = -1` the line `u + tv` meets the null cone at `t₁ > 0 > t₂` with `t₁t₂ = -1`, and the
average of `A` at the two points with the weights `-t₂, t₁` is a positive multiple of
`A(u, u) + A(v, v)` (`Mukai.add_nonneg_of_null`). Then `θ(A) = 0` forces `λ = 0` by the
parallelogram law with `|B(a, b₁)| > 2`, and `a, b₁, b₃` and `K` lie in the radical of `A`.

**Finitely many roots.** On a closed cone of a finite-dimensional normed space, linear
functionals of which at every nonzero point of the cone one is positive control the norm:
finitely many of them and a constant `C` give `‖A‖ ≤ C max_i f_i(A)`
(`Mukai.exists_finset_norm_le_sup`). For the forms nonpositive on `K`, with `θ` and the
functionals `A ↦ -A(d, d)` at roots `d`, this is the estimate from which the energy gap follows.

The positive semidefinite step only uses that `A` is nonnegative on null vectors; on the real
Mukai lattice of a K3 surface this follows from nonnegativity on the roots, since every null
direction is a limit of root directions (`Mukai.exists_tendsto_inv_norm_smul_root`).

## Main results

* `Mukai.add_nonneg_of_null`: `A(u, u) + A(v, v) ≥ 0` for `B(u, u) = 1`, `B(v, v) = -1`.
* `Mukai.exists_nonneg_sub_smul`: some `λ ≥ 0` with `A - λB` positive semidefinite.
* `Mukai.eq_zero_of_threeRootSum_eq_zero`, `Mukai.threeRootSum_pos`: the gap.
* `Mukai.sup_eq_top_of_posDef_negDef`: a positive definite plane of a span and a negative
  definite subspace of codimension two together span `V`.
* `Mukai.exists_finset_norm_le_sup`: the compactness estimate.
-/

open Module Set Filter Topology

namespace Mukai

section Gap

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- The sum `A(b₁, b₁) + A(b₂, b₂) + A(b₃, b₃)` with `b₂ = b₁ + B(a, b₁) a`. -/
def threeRootSum (B A : LinearMap.BilinForm ℝ V) (a b₁ b₃ : V) : ℝ :=
  A b₁ b₁ + A (b₁ + B a b₁ • a) (b₁ + B a b₁ • a) + A b₃ b₃

/-- **The two null points of a line.** If `A` is nonnegative on the null vectors of a symmetric
form `B`, then `A(u, u) + A(v, v) ≥ 0` whenever `B(u, u) = 1` and `B(v, v) = -1`. -/
theorem add_nonneg_of_null {B A : LinearMap.BilinForm ℝ V} (hB : B.IsSymm) (hA : A.IsSymm)
    (hnull : ∀ n, B n n = 0 → 0 ≤ A n n) {u v : V} (hu : B u u = 1) (hv : B v v = -1) :
    0 ≤ A u u + A v v := by
  set s := B u v
  set r := Real.sqrt (s ^ 2 + 1)
  have hr : 0 < r := Real.sqrt_pos.2 (by positivity)
  have hr2 : r ^ 2 = s ^ 2 + 1 := Real.sq_sqrt (by positivity)
  have hvu : B v u = s := hB.eq v u
  have hAvu : A v u = A u v := hA.eq v u
  have hline : ∀ t : ℝ, B (u + t • v) (u + t • v) = 1 + 2 * t * s - t ^ 2 := by
    intro t
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, hu, hv,
      hvu]
    ring
  have hAline : ∀ t : ℝ, A (u + t • v) (u + t • v) = A u u + 2 * t * A u v + t ^ 2 * A v v := by
    intro t
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, hAvu]
    ring
  have h₁ := hnull (u + (s + r) • v) (by rw [hline]; nlinarith)
  have h₂ := hnull (u + (s - r) • v) (by rw [hline]; nlinarith)
  rw [hAline] at h₁ h₂
  have key : (2 * r) * (A u u + A v v) =
      (r - s) * (A u u + 2 * (s + r) * A u v + (s + r) ^ 2 * A v v) +
        (s + r) * (A u u + 2 * (s - r) * A u v + (s - r) ^ 2 * A v v) := by
    linear_combination (-(2 * A v v) * r) * hr2
  have hrs : 0 ≤ r - s := by
    have : s < r := by
      rcases le_or_gt s 0 with h | h
      · linarith
      · nlinarith
    linarith
  have hsr : 0 ≤ s + r := by
    have : -s < r := by
      rcases le_or_gt s 0 with h | h
      · nlinarith
      · linarith
    linarith
  have : 0 ≤ (2 * r) * (A u u + A v v) := by
    rw [key]; exact add_nonneg (mul_nonneg hrs h₁) (mul_nonneg hsr h₂)
  exact (mul_nonneg_iff_of_pos_left (by linarith : (0 : ℝ) < 2 * r)).1 this

/-- Rescaling a vector to `B`-square `±1`. -/
private theorem smul_self {F : LinearMap.BilinForm ℝ V} (c : ℝ) (x : V) :
    F (c • x) (c • x) = c ^ 2 * F x x := by
  simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]; ring

/-- **Positive semidefiniteness after a shift.** If `A` is nonnegative on the null vectors of
`B`, nonpositive on a nonzero subspace `K` where `B` is negative definite, and some vector has
positive `B`-square, then `A - λB` is positive semidefinite for some `λ ≥ 0`. -/
theorem exists_nonneg_sub_smul {B A : LinearMap.BilinForm ℝ V} (hB : B.IsSymm) (hA : A.IsSymm)
    (hnull : ∀ n, B n n = 0 → 0 ≤ A n n) {K : Submodule ℝ V} (hK : ∀ v ∈ K, v ≠ 0 → B v v < 0)
    (hK0 : K ≠ ⊥) (hAK : ∀ v ∈ K, A v v ≤ 0) (hpos : ∃ u, 0 < B u u) :
    ∃ l : ℝ, 0 ≤ l ∧ ∀ x, 0 ≤ A x x - l * B x x := by
  -- normalized vectors
  have norm_pos : ∀ x, 0 < B x x → ∃ y, B y y = 1 ∧ A x x = B x x * A y y := by
    intro x hx
    refine ⟨(Real.sqrt (B x x))⁻¹ • x, ?_, ?_⟩
    · rw [smul_self, inv_pow, Real.sq_sqrt hx.le, inv_mul_cancel₀ hx.ne']
    · rw [smul_self, inv_pow, Real.sq_sqrt hx.le, ← mul_assoc, mul_inv_cancel₀ hx.ne', one_mul]
  have norm_neg : ∀ x, B x x < 0 → ∃ y, B y y = -1 ∧ A x x = -B x x * A y y := by
    intro x hx
    have hx' : 0 < -B x x := by linarith
    refine ⟨(Real.sqrt (-B x x))⁻¹ • x, ?_, ?_⟩
    · rw [smul_self, inv_pow, Real.sq_sqrt hx'.le, inv_neg, neg_mul, inv_mul_cancel₀ hx.ne]
    · rw [smul_self, inv_pow, Real.sq_sqrt hx'.le, ← mul_assoc, mul_inv_cancel₀ hx'.ne', one_mul]
  set S := {y : ℝ | ∃ v, B v v = -1 ∧ y = -A v v}
  obtain ⟨u₀, hu₀⟩ := hpos
  obtain ⟨u₁, hu₁, -⟩ := norm_pos u₀ hu₀
  have hbdd : BddAbove S := ⟨A u₁ u₁, by
    rintro _ ⟨v, hv, rfl⟩; linarith [add_nonneg_of_null hB hA hnull hu₁ hv]⟩
  obtain ⟨k, hkK, hk0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hK0
  obtain ⟨k₁, hk₁, hAk⟩ := norm_neg k (hK k hkK hk0)
  have hk₁S : -A k₁ k₁ ∈ S := ⟨k₁, hk₁, rfl⟩
  have hAk₁ : A k₁ k₁ ≤ 0 := by
    have h1 := hAK k hkK
    have h2 := hK k hkK hk0
    rw [hAk] at h1
    nlinarith
  refine ⟨sSup S, (neg_nonneg.2 hAk₁).trans (le_csSup hbdd hk₁S), fun x => ?_⟩
  rcases lt_trichotomy (B x x) 0 with hx | hx | hx
  · obtain ⟨y, hy, hxy⟩ := norm_neg x hx
    have : -A y y ≤ sSup S := le_csSup hbdd ⟨y, hy, rfl⟩
    rw [hxy]; nlinarith
  · rw [hx, mul_zero, sub_zero]; exact hnull x hx
  · obtain ⟨y, hy, hxy⟩ := norm_pos x hx
    have : sSup S ≤ A y y := csSup_le ⟨_, hk₁S⟩ (by
      rintro _ ⟨v, hv, rfl⟩; linarith [add_nonneg_of_null hB hA hnull hy hv])
    rw [hxy]; nlinarith

/-- A vector of a positive semidefinite symmetric form with `F(v, v) = 0` lies in its radical. -/
theorem eq_zero_of_nonneg_of_self_eq_zero {F : LinearMap.BilinForm ℝ V} (hF : F.IsSymm)
    (hpsd : ∀ x, 0 ≤ F x x) {v : V} (hv : F v v = 0) (w : V) : F v w = 0 := by
  by_contra hc
  set c := F v w
  set d := F w w
  have hd : 0 ≤ d := hpsd w
  have hwv : F w v = c := hF.eq w v
  have := hpsd (v + (-c / (d + 1)) • w)
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, hv,
    hwv] at this
  have hd1 : 0 < d + 1 := by linarith
  set t := -c / (d + 1)
  have ht : t * (d + 1) = -c := div_mul_cancel₀ _ hd1.ne'
  have htc : t * c < 0 := by
    have hc2 : 0 < c ^ 2 := by positivity
    have e : t * c * (d + 1) = -c ^ 2 := by linear_combination c * ht
    by_contra h
    have := mul_nonneg (not_lt.1 h) hd1.le
    linarith
  have htd : t * (t * d) = -(t * c) - t ^ 2 := by linear_combination t * ht
  nlinarith [sq_nonneg t]

/-- **The gap of three roots.** Let `B` be symmetric, `K` a nonzero subspace on which `B` is
negative definite, and `a, b₁, b₃` roots with `|B(a, b₁)| > 2` whose span together with `K` is
`V`, some vector having positive `B`-square. If a symmetric form `A` is nonpositive on `K`,
nonnegative on the null vectors of `B` and on `a`, `b₁`, `b₂ = b₁ + B(a, b₁) a` and `b₃`, and
`A(b₁, b₁) + A(b₂, b₂) + A(b₃, b₃) = 0`, then `A = 0`. -/
theorem eq_zero_of_threeRootSum_eq_zero {B A : LinearMap.BilinForm ℝ V} (hB : B.IsSymm)
    (hA : A.IsSymm) (hnull : ∀ n, B n n = 0 → 0 ≤ A n n) {K : Submodule ℝ V}
    (hK : ∀ v ∈ K, v ≠ 0 → B v v < 0) (hK0 : K ≠ ⊥) (hAK : ∀ v ∈ K, A v v ≤ 0)
    (hpos : ∃ u, 0 < B u u) {a b₁ b₃ : V} (ha : B a a = -2) (hb₁ : B b₁ b₁ = -2)
    (hb₃ : B b₃ b₃ = -2) (hk : 2 < |B a b₁|)
    (hspan : Submodule.span ℝ {a, b₁, b₃} ⊔ K = ⊤) (hAa : 0 ≤ A a a) (hAb₁ : 0 ≤ A b₁ b₁)
    (hAb₂ : 0 ≤ A (b₁ + B a b₁ • a) (b₁ + B a b₁ • a)) (hAb₃ : 0 ≤ A b₃ b₃)
    (hθ : threeRootSum B A a b₁ b₃ = 0) : A = 0 := by
  unfold threeRootSum at hθ
  set k := B a b₁
  set b₂ := b₁ + k • a
  have e₁ : A b₁ b₁ = 0 := by linarith
  have e₂ : A b₂ b₂ = 0 := by linarith
  have e₃ : A b₃ b₃ = 0 := by linarith
  obtain ⟨l, hl, hH⟩ := exists_nonneg_sub_smul hB hA hnull hK hK0 hAK hpos
  set H := A - l • B
  have hHapp : ∀ x y, H x y = A x y - l * B x y := fun x y => by
    simp [H, LinearMap.sub_apply, LinearMap.smul_apply]
  have hHsymm : H.IsSymm := ⟨fun x y => by rw [hHapp, hHapp, hA.eq, hB.eq]⟩
  have hHpsd : ∀ x, 0 ≤ H x x := fun x => by rw [hHapp]; exact hH x
  -- `B(b₂, b₂) = -2`
  have hb₂ : B b₂ b₂ = -2 := by
    have hba : B b₁ a = k := hB.eq b₁ a
    simp only [b₂, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
      hb₁, ha, hba]
    ring
  -- parallelogram: `H(b₂ - b₁) ≤ 2 H(b₁) + 2 H(b₂)`
  have hpar : H (b₂ - b₁) (b₂ - b₁) ≤ 2 * H b₁ b₁ + 2 * H b₂ b₂ := by
    have h := hHpsd (b₂ + b₁)
    have hs := hHsymm.eq b₁ b₂
    simp only [map_add, map_sub, LinearMap.add_apply, LinearMap.sub_apply] at h ⊢
    linarith
  have hdiff : b₂ - b₁ = k • a := by simp [b₂]
  rw [hdiff, smul_self, hHapp, hHapp, hHapp, e₁, e₂, hb₁, hb₂, ha] at hpar
  have hk2 : 4 < k ^ 2 := by
    have : (2 : ℝ) ^ 2 < |k| ^ 2 := by gcongr
    rwa [sq_abs, show (2 : ℝ) ^ 2 = 4 by norm_num] at this
  have hl0 : l = 0 := by nlinarith
  have hApsd : ∀ x, 0 ≤ A x x := fun x => by simpa [hl0] using hH x
  -- the radical of `A` contains `K`, `b₁`, `b₂`, `b₃` and hence `a`
  let R : Submodule ℝ V :=
    { carrier := {v | ∀ w, A v w = 0}
      add_mem' := fun hv hw u => by simp [hv u, hw u]
      zero_mem' := fun u => by simp
      smul_mem' := fun c v hv u => by simp [hv u] }
  have rad : ∀ v, A v v = 0 → v ∈ R := fun v hv =>
    eq_zero_of_nonneg_of_self_eq_zero hA hApsd hv
  have hKR : K ≤ R := fun v hv => rad v (le_antisymm (hAK v hv) (hApsd v))
  have hb₁R := rad b₁ e₁
  have hb₂R := rad b₂ e₂
  have hb₃R := rad b₃ e₃
  have haR : a ∈ R := by
    have hk0 : k ≠ 0 := by
      intro h; rw [h, abs_zero] at hk; norm_num at hk
    have : k • a ∈ R := hdiff ▸ R.sub_mem hb₂R hb₁R
    simpa [hk0] using R.smul_mem k⁻¹ this
  have htop : R = ⊤ := by
    refine eq_top_iff.2 (hspan ▸ sup_le ?_ hKR)
    rw [Submodule.span_le]
    rintro x (rfl | rfl | rfl) <;> assumption
  ext x y
  have : x ∈ R := htop ▸ Submodule.mem_top
  simpa using this y

/-- **The gap of three roots**, as positivity: under the hypotheses of
`Mukai.eq_zero_of_threeRootSum_eq_zero`, a nonzero `A` has `θ(A) > 0`. -/
theorem threeRootSum_pos {B A : LinearMap.BilinForm ℝ V} (hB : B.IsSymm)
    (hA : A.IsSymm) (hnull : ∀ n, B n n = 0 → 0 ≤ A n n) {K : Submodule ℝ V}
    (hK : ∀ v ∈ K, v ≠ 0 → B v v < 0) (hK0 : K ≠ ⊥) (hAK : ∀ v ∈ K, A v v ≤ 0)
    (hpos : ∃ u, 0 < B u u) {a b₁ b₃ : V} (ha : B a a = -2) (hb₁ : B b₁ b₁ = -2)
    (hb₃ : B b₃ b₃ = -2) (hk : 2 < |B a b₁|)
    (hspan : Submodule.span ℝ {a, b₁, b₃} ⊔ K = ⊤) (hAa : 0 ≤ A a a) (hAb₁ : 0 ≤ A b₁ b₁)
    (hAb₂ : 0 ≤ A (b₁ + B a b₁ • a) (b₁ + B a b₁ • a)) (hAb₃ : 0 ≤ A b₃ b₃) (hA0 : A ≠ 0) :
    0 < threeRootSum B A a b₁ b₃ := by
  refine lt_of_le_of_ne (by unfold threeRootSum; positivity) fun h => hA0 ?_
  exact eq_zero_of_threeRootSum_eq_zero hB hA hnull hK hK0 hAK hpos ha hb₁ hb₃ hk hspan hAa hAb₁
    hAb₂ hAb₃ h.symm

/-- **Spanning.** If a subspace `S` contains a plane on which `B` is positive definite, and `K` is
a subspace of codimension two on which `B` is negative definite, then `S ⊔ K = V`. In the real
Mukai lattice of signature `(2, ρ)` this applies to the span of three roots of signature `(2, 1)`
and the kernel of a central charge. -/
theorem sup_eq_top_of_posDef_negDef [FiniteDimensional ℝ V] {B : LinearMap.BilinForm ℝ V}
    {S P K : Submodule ℝ V} (hPS : P ≤ S) (hP : ∀ v ∈ P, v ≠ 0 → 0 < B v v)
    (hP2 : finrank ℝ P = 2) (hK : ∀ v ∈ K, v ≠ 0 → B v v < 0)
    (hdim : finrank ℝ K + 2 = finrank ℝ V) : S ⊔ K = ⊤ := by
  have hdisj : P ⊓ K = ⊥ := by
    rw [eq_bot_iff]
    intro v ⟨hvP, hvK⟩
    by_contra hv
    exact lt_asymm (hP v hvP hv) (hK v hvK hv)
  have hPK : P ⊔ K = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    have := Submodule.finrank_sup_add_finrank_inf_eq P K
    rw [hdisj, finrank_bot] at this
    omega
  exact eq_top_iff.2 (hPK ▸ sup_le_sup_right hPS K)

end Gap

/-! ### Finitely many functionals control the norm on a cone -/

section Compactness

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

/-- **Finitely many functionals control the norm.** Let `𝒦` be a closed cone of a
finite-dimensional real normed space and `f i` continuous linear functionals such that at every
nonzero point of `𝒦` one of them is positive. Then finitely many of them and a constant `C > 0`
satisfy `‖A‖ ≤ C · max_{i ∈ s} f_i(A)` on `𝒦`. -/
theorem exists_finset_norm_le_sup {ι : Type*} (f : ι → F →L[ℝ] ℝ) {𝒦 : Set F}
    (hclosed : IsClosed 𝒦) (hcone : ∀ A ∈ 𝒦, ∀ c : ℝ, 0 < c → c • A ∈ 𝒦)
    (hpos : ∀ A ∈ 𝒦, A ≠ 0 → ∃ i, 0 < f i A) :
    ∃ s : Finset ι, ∃ C : ℝ, 0 < C ∧ ∀ A ∈ 𝒦, A ≠ 0 → ∃ i ∈ s, ‖A‖ ≤ C * f i A := by
  classical
  set T := 𝒦 ∩ Metric.sphere (0 : F) 1
  have hT : IsCompact T := (isCompact_sphere 0 1).inter_left hclosed
  have hunit : ∀ A ∈ 𝒦, A ≠ 0 → ‖A‖⁻¹ • A ∈ T := fun A hA hA0 =>
    ⟨hcone A hA _ (inv_pos.2 (norm_pos_iff.2 hA0)), by
      simp [norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.2 hA0)]⟩
  -- a finite subcover by the open sets `{f i > 0}`
  obtain ⟨s, hs⟩ := hT.elim_finite_subcover (fun i => {A | 0 < f i A})
    (fun i => isOpen_lt continuous_const (f i).continuous) (fun A hA => by
      obtain ⟨i, hi⟩ := hpos A hA.1 (by rintro rfl; exact absurd hA.2 (by simp))
      exact mem_iUnion.2 ⟨i, hi⟩)
  rcases T.eq_empty_or_nonempty with hTe | hTne
  · exact ⟨s, 1, one_pos, fun A hA hA0 => by simpa [hTe] using hunit A hA hA0⟩
  have hs0 : s.Nonempty := by
    obtain ⟨A, hA⟩ := hTne
    obtain ⟨i, hi, -⟩ := mem_iUnion₂.1 (hs hA)
    exact ⟨i, hi⟩
  -- the continuous function `A ↦ max_{i ∈ s} f i A` is positive on `T`
  set g : F → ℝ := fun A => s.sup' hs0 fun i => f i A
  have hg : Continuous g := by
    exact Continuous.finset_sup'_apply hs0 fun i _ => (f i).continuous
  have hgpos : ∀ A ∈ T, 0 < g A := fun A hA => by
    obtain ⟨i, hi, hAi⟩ := mem_iUnion₂.1 (hs hA)
    exact hAi.trans_le (Finset.le_sup' (fun i => f i A) hi)
  obtain ⟨A₀, hA₀, hmin⟩ := hT.exists_isMinOn hTne hg.continuousOn
  have hm := hgpos A₀ hA₀
  refine ⟨s, (g A₀)⁻¹, inv_pos.2 hm, fun A hA hA0 => ?_⟩
  set u := ‖A‖⁻¹ • A
  have hu := hunit A hA hA0
  obtain ⟨i, hi, hgi⟩ := Finset.exists_mem_eq_sup' hs0 fun i => f i u
  refine ⟨i, hi, ?_⟩
  have hle : g A₀ ≤ f i u := hgi ▸ hmin hu
  have hnA : 0 < ‖A‖ := norm_pos_iff.2 hA0
  have hfu : f i u = ‖A‖⁻¹ * f i A := by simp [u, map_smul]
  rw [hfu] at hle
  rw [inv_mul_eq_div, le_div_iff₀ hm]
  rw [inv_mul_eq_div, le_div_iff₀ hnA] at hle
  linarith

end Compactness

end Mukai
