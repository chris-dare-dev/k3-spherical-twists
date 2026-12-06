/-
Copyright (c) 2026 Chris Dare. All rights reserved.
Released under the MIT license.
-/
import K3Twists.LinearAlgebra.Lattice.Mukai.Support
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.Topology.Algebra.Order.Archimedean

/-!
# Roots accumulate on every null direction

Let `N` be an even lattice with form `b`, and `f : N →+ E` a real model of it in a
finite-dimensional real normed space `(E, b_E)` whose image spans `E`. The integral Mukai lattice
`MukaiLattice ℤ N` sits in the real Mukai lattice `V = MukaiLattice ℝ E` by `realModel f`. A
**root** is an integral class of square `-2`.

The theorem of this file: **every vector `n` of square zero in `V` is a limit of positive
multiples `c_j δ_j` of roots with `c_j → 0`.** Equivalently, if `n ≠ 0`, the roots have norms
tending to infinity and directions `δ_j / ‖δ_j‖ → n / ‖n‖`, for any norm on `V`
(`exists_tendsto_inv_norm_smul_root`, after a continuous linear map to a normed space). The
only assumption beyond evenness is a class `u ∈ N` with `b(u, u) ≠ 0`, such as an ample class of
a Néron–Severi lattice.

## The proof

1. **An integral null class is a limit of roots.** For `e = (m², m D, D²/2)` with `m ≥ 1`
   (an integral class of square zero), the class `w = (0, m u, b(u, D))` is orthogonal to `e`
   with `⟪w, w⟫ = m² b(u, u) = 2g ≠ 0`. For a root `a` and an integer `t`,
   `r_t = a + t (⟪a, e⟫ w - ⟪a, w⟫ e) - t² g ⟪a, e⟫ e`
   is again a root (`selfPairing_eichlerRoot`: it is the image of `a` under the Eichler
   transvection `E(e, t w)`), and `r_t / t² → -g ⟪a, e⟫ e`. One of the three roots
   `(1, 0, 1)`, `(1, ±u, u²/2 + 1)` pairs nonzero with `e`; replacing it by its negative if
   necessary, `e` is a limit of positive multiples of roots.
2. **These classes are dense in the null cone.** A null `n = (r, c, s)` with `r ≠ 0` is
   `r (1, x, x²/2)` for `x = c / r`, and `x` is a limit of points `D / m` with `D ∈ N`, because
   `f(N)` spans `E` (`dense_setOf_natCast_smul_mem_range`). Then `(1, D/m, (D/m)²/2)` is
   `e / m²`. The swap `(r, c, s) ↦ (s, c, r)` preserves roots, and `(ε, c, 0) → (0, c, 0)`
   handles `r = s = 0`.
3. The limits of positive multiples `c δ` with `c → 0` form a closed set (`rootLimits`) stable
   under positive scaling, negation and the swap, so steps 1 and 2 give the theorem.

## Main results

* `selfPairing_eichlerRoot` — the root family `r_t`, for any symmetric bilinear form.
* `dense_setOf_natCast_smul_mem_range` — the rational span of a spanning lattice is dense.
* `exists_tendsto_smul_root_of_isIsotropic` — the theorem, in the norm-free form.
* `tendsto_inv_norm_smul_of_tendsto_smul`, `exists_tendsto_inv_norm_smul_root` — the normalized
  form in any norm.
-/

open Filter Topology Set

namespace Mukai

/-! ### A family of roots attached to an isotropic class -/

section EichlerRoot

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

/-- `r_t = a + t (B(a, e) w - B(a, w) e) - t² g B(a, e) e`: the image of `a` under the Eichler
transvection `E(e, t w)` when `B(w, w) = 2g`. -/
def eichlerRoot (B : LinearMap.BilinForm R M) (g : R) (a e w : M) (t : R) : M :=
  a + t • (B a e • w - B a w • e) + (t ^ 2 * (-g * B a e)) • e

/-- The family `r_t` keeps the square of `a`, when `e` is isotropic, `w ⊥ e` and
`B(w, w) = 2g`. -/
theorem apply_eichlerRoot (B : LinearMap.BilinForm R M) (hB : ∀ x y, B x y = B y x) {g : R}
    {a e w : M} (he : B e e = 0) (hwe : B w e = 0) (hw : B w w = 2 * g) (t : R) :
    B (eichlerRoot B g a e w t) (eichlerRoot B g a e w t) = B a a := by
  have hew : B e w = 0 := by rw [hB]; exact hwe
  simp only [eichlerRoot, map_add, map_sub, map_smul, LinearMap.add_apply, LinearMap.sub_apply,
    LinearMap.smul_apply, smul_eq_mul, he, hwe, hew, hw]
  rw [hB e a, hB w a]
  ring

end EichlerRoot

/-! ### The rational span of a spanning lattice is dense -/

section Dense

variable {N E : Type*} [AddCommGroup N] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]

/-- If the image of `f : N →+ E` spans the finite-dimensional real space `E`, the points `y`
with `m y ∈ f(N)` for some positive integer `m` are dense in `E`. -/
theorem dense_setOf_natCast_smul_mem_range {f : N →+ E}
    (hspan : Submodule.span ℝ (Set.range f) = ⊤) :
    Dense {y : E | ∃ m : ℕ, 0 < m ∧ ∃ D : N, (m : ℝ) • y = f D} := by
  obtain ⟨t, ht_sub, ht_span, ht_li⟩ := exists_linearIndependent ℝ (Set.range f)
  have : Fintype t := ht_li.setFinite.fintype
  let B : Module.Basis t ℝ E :=
    Module.Basis.mk ht_li (by rw [Subtype.range_coe, ht_span, hspan])
  have hB : ∀ i, B i = (i : E) := fun i => Module.Basis.mk_apply ht_li _ i
  choose n hn using fun i : t => ht_sub i.2
  let φ : (t → ℚ) → E := fun q => B.equivFun.symm (Pi.map (fun _ => ((↑) : ℚ → ℝ)) q)
  have hφ : DenseRange φ := by
    have h1 : DenseRange (Pi.map (fun (_ : t) => ((↑) : ℚ → ℝ))) :=
      DenseRange.piMap fun _ => Rat.denseRange_cast
    have h2 : Continuous (B.equivFun.symm : (t → ℝ) → E) :=
      LinearMap.continuous_of_finiteDimensional B.equivFun.symm.toLinearMap
    exact (B.equivFun.symm.surjective.denseRange).comp h1 h2
  refine hφ.mono ?_
  rintro _ ⟨q, rfl⟩
  let m : ℕ := ∏ i, (q i).den
  have hm : 0 < m := Finset.prod_pos fun i _ => (q i).den_pos
  have hdvd : ∀ i, (q i).den ∣ m := fun i => Finset.dvd_prod_of_mem _ (Finset.mem_univ i)
  let k : t → ℤ := fun i => (q i).num * ((m / (q i).den : ℕ) : ℤ)
  have hk : ∀ i, ((k i : ℤ) : ℝ) = (m : ℝ) * (q i : ℝ) := by
    intro i
    have h1 : ((k i : ℤ) : ℚ) = (m : ℚ) * q i := by
      have hq : q i * (q i).den = (q i).num := Rat.mul_den_eq_num (q i)
      have hm' : (m : ℚ) = ((m / (q i).den : ℕ) : ℚ) * (q i).den := by
        rw [← Nat.cast_mul, Nat.div_mul_cancel (hdvd i)]
      simp only [k, Int.cast_mul, Int.cast_natCast]
      rw [hm', ← hq]
      ring
    have h2 := congrArg (fun x : ℚ => (x : ℝ)) h1
    simpa using h2
  refine ⟨m, hm, ∑ i, k i • n i, ?_⟩
  simp only [φ, Module.Basis.equivFun_symm_apply, Finset.smul_sum, map_sum, map_zsmul, hn, hB,
    Pi.map_apply, smul_smul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Int.cast_smul_eq_zsmul ℝ, hk]

end Dense

/-! ### Limits of positive multiples of roots -/

section RootLimits

variable {N E : Type*} [AddCommGroup N] [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The positive multiples `c δ`, `0 < c < ε`, of roots `δ = realModel f v`. -/
def smallRootMultiples (b : N →ₗ[ℤ] N →ₗ[ℤ] ℤ) (f : N →+ E) (ε : ℝ) :
    Set (MukaiLattice ℝ E) :=
  {w | ∃ c : ℝ, 0 < c ∧ c < ε ∧ ∃ v, IsSpherical b v ∧ w = c • realModel f v}

/-- The limits of positive multiples `c_j δ_j` of roots with `c_j → 0`. -/
def rootLimits (b : N →ₗ[ℤ] N →ₗ[ℤ] ℤ) (f : N →+ E) : Set (MukaiLattice ℝ E) :=
  ⋂ (ε : ℝ) (_ : 0 < ε), closure (smallRootMultiples b f ε)

variable {b : N →ₗ[ℤ] N →ₗ[ℤ] ℤ} {f : N →+ E}

theorem isClosed_rootLimits : IsClosed (rootLimits b f) :=
  isClosed_iInter fun _ => isClosed_iInter fun _ => isClosed_closure

theorem mem_rootLimits_of_tendsto {c : ℕ → ℝ} {v : ℕ → MukaiLattice ℤ N}
    (hv : ∀ j, IsSpherical b (v j)) (hc : ∀ j, 0 < c j) (hc0 : Tendsto c atTop (𝓝 0))
    {n : MukaiLattice ℝ E} (hn : Tendsto (fun j => c j • realModel f (v j)) atTop (𝓝 n)) :
    n ∈ rootLimits b f := by
  refine mem_iInter₂.2 fun ε hε => mem_closure_of_tendsto hn ?_
  filter_upwards [hc0.eventually (gt_mem_nhds hε)] with j hj
  exact ⟨c j, hc j, hj, v j, hv j, rfl⟩

theorem neg_mem_rootLimits {n : MukaiLattice ℝ E} (hn : n ∈ rootLimits b f) :
    -n ∈ rootLimits b f := by
  refine mem_iInter₂.2 fun ε hε => ?_
  refine map_mem_closure continuous_neg (mem_iInter₂.1 hn ε hε) ?_
  rintro _ ⟨c, hc, hcε, v, hv, rfl⟩
  exact ⟨c, hc, hcε, -v, hv.neg, by simp⟩

theorem smul_mem_rootLimits {n : MukaiLattice ℝ E} (hn : n ∈ rootLimits b f) {l : ℝ}
    (hl : 0 < l) : l • n ∈ rootLimits b f := by
  refine mem_iInter₂.2 fun ε hε => ?_
  refine map_mem_closure (continuous_const_smul l) (mem_iInter₂.1 hn (ε / l) (div_pos hε hl)) ?_
  rintro _ ⟨c, hc, hcε, v, hv, rfl⟩
  refine ⟨l * c, mul_pos hl hc, ?_, v, hv, by rw [smul_smul]⟩
  rwa [lt_div_iff₀ hl, mul_comm] at hcε

/-- The swap `(r, c, s) ↦ (s, c, r)`. -/
def swap {R M : Type*} (v : R × M × R) : R × M × R := (v.2.2, v.2.1, v.1)

theorem isSpherical_swap {v : MukaiLattice ℤ N} (hv : IsSpherical b v) :
    IsSpherical b (swap v) := by
  obtain ⟨r, c, s⟩ := v
  simp only [IsSpherical, selfPairing, swap, pairing_mk] at hv ⊢
  linarith

theorem swap_mem_rootLimits {n : MukaiLattice ℝ E} (hn : n ∈ rootLimits b f) :
    swap n ∈ rootLimits b f := by
  refine mem_iInter₂.2 fun ε hε => ?_
  have hcont : Continuous (swap : MukaiLattice ℝ E → MukaiLattice ℝ E) := by
    unfold swap; fun_prop
  refine map_mem_closure hcont (mem_iInter₂.1 hn ε hε) ?_
  rintro _ ⟨c, hc, hcε, v, hv, rfl⟩
  refine ⟨c, hc, hcε, swap v, isSpherical_swap hv, ?_⟩
  obtain ⟨r, d, s⟩ := v
  rfl

end RootLimits

/-! ### Integral null classes -/

section IntegralNull

variable {N E : Type*} [AddCommGroup N] [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {b : N →ₗ[ℤ] N →ₗ[ℤ] ℤ} {f : N →+ E}

/-- `(1/t²) (A + t X + t² Y) → Y` as `t → ∞` along `t = j + 1`. -/
theorem tendsto_inv_sq_smul_quadratic {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    (A X Y : W) :
    Tendsto (fun j : ℕ => (1 / ((j : ℝ) + 1) ^ 2) •
      (A + ((j : ℝ) + 1) • X + ((j : ℝ) + 1) ^ 2 • Y)) atTop (𝓝 Y) := by
  have hs : Tendsto (fun j : ℕ => ((j : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)
  have key : ∀ j : ℕ, (1 / ((j : ℝ) + 1) ^ 2) • (A + ((j : ℝ) + 1) • X + ((j : ℝ) + 1) ^ 2 • Y)
      = (((j : ℝ) + 1)⁻¹ ^ 2) • A + ((j : ℝ) + 1)⁻¹ • X + Y := by
    intro j
    have hj : (j : ℝ) + 1 ≠ 0 := by positivity
    rw [smul_add, smul_add, smul_smul, smul_smul]
    congr 2
    · rw [one_div, inv_pow]
    · field_simp
    · rw [div_mul_cancel₀ _ (pow_ne_zero 2 hj), one_smul]
  simp_rw [key]
  have h2 : Tendsto (fun j : ℕ => ((j : ℝ) + 1)⁻¹ ^ 2) atTop (𝓝 0) := by
    simpa using hs.pow 2
  simpa using ((h2.smul_const A).add (hs.smul_const X)).add_const Y

/-- An integral class `e` of square zero is a limit of positive multiples of roots, given an
integral class `w ⊥ e` with `⟪w, w⟫ = 2g ≠ 0` and a root `a` with `⟪a, e⟫ ≠ 0`. -/
theorem realModel_mem_rootLimits (hb : ∀ x y, b x y = b y x) {a e w : MukaiLattice ℤ N}
    {g : ℤ} (ha : IsSpherical b a) (he : selfPairing b e = 0) (hwe : pairing b w e = 0)
    (hw : pairing b w w = 2 * g) (hg : g ≠ 0) (hae : pairing b a e ≠ 0) :
    realModel f e ∈ rootLimits b f := by
  -- Choose the sign of `a` so that the coefficient of `e` is positive.
  obtain ⟨a', ha', hκ⟩ : ∃ a', IsSpherical b a' ∧ 0 < -g * pairing b a' e := by
    rcases lt_or_gt_of_ne (mul_ne_zero (neg_ne_zero.2 hg) hae) with h | h
    · refine ⟨-a, ha.neg, ?_⟩
      rw [pairing_neg_left]; linarith
    · exact ⟨a, ha, h⟩
  set κ : ℤ := -g * pairing b a' e with hκdef
  set B := mukaiForm b
  have hBsymm : ∀ x y, B x y = B y x := mukaiForm_comm b hb
  have hr : ∀ j : ℕ, IsSpherical b (eichlerRoot B g a' e w ((j : ℤ) + 1)) := by
    intro j
    have := apply_eichlerRoot B hBsymm (a := a') (g := g) he hwe hw ((j : ℤ) + 1)
    rw [IsSpherical, selfPairing]
    simpa [B, mukaiForm_apply] using this.trans ha'
  have hκpos : (0 : ℝ) < κ := by exact_mod_cast hκ
  refine mem_rootLimits_of_tendsto (c := fun j : ℕ => 1 / (κ : ℝ) * (1 / ((j : ℝ) + 1) ^ 2))
    hr (fun j => by positivity) ?_ ?_
  · have hs : Tendsto (fun j : ℕ => ((j : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)
    simpa using (hs.pow 2).const_mul (1 / (κ : ℝ))
  · have hexp : ∀ j : ℕ, realModel f (eichlerRoot B g a' e w ((j : ℤ) + 1)) =
        realModel f a' + ((j : ℝ) + 1) • realModel f (B a' e • w - B a' w • e) +
          ((j : ℝ) + 1) ^ 2 • ((κ : ℝ) • realModel f e) := by
      intro j
      rw [hκdef]
      refine Prod.ext ?_ (Prod.ext ?_ ?_)
      · simp [eichlerRoot, realModel, B, mukaiForm_apply]
        ring
      · simp [eichlerRoot, realModel, B, mukaiForm_apply, ← Int.cast_smul_eq_zsmul ℝ, smul_smul,
          smul_sub]
      · simp [eichlerRoot, realModel, B, mukaiForm_apply]
        ring
    have hlim := (tendsto_inv_sq_smul_quadratic (realModel f a')
      (realModel f (B a' e • w - B a' w • e)) ((κ : ℝ) • realModel f e)).const_smul
        (1 / (κ : ℝ))
    rw [smul_smul, one_div_mul_cancel hκpos.ne', one_smul] at hlim
    refine hlim.congr fun j => ?_
    rw [hexp, smul_smul]

/-- The integral class `(m², m D, D²/2)` of square zero lies in `rootLimits`. -/
theorem realModel_null_mem_rootLimits (hb : ∀ x y, b x y = b y x) {u : N} {ku : ℤ}
    (hu : b u u = 2 * ku) (hku : ku ≠ 0) {m : ℤ} (hm : m ≠ 0) (D : N) {k : ℤ}
    (hk : b D D = 2 * k) :
    realModel f ((m ^ 2, m • D, k) : MukaiLattice ℤ N) ∈ rootLimits b f := by
  set e : MukaiLattice ℤ N := (m ^ 2, m • D, k)
  have he : selfPairing b e = 0 := by
    simp only [e, selfPairing, pairing_mk, map_zsmul, LinearMap.smul_apply, smul_eq_mul, hk]
    ring
  have hwe : pairing b ((0, m • u, b u D) : MukaiLattice ℤ N) e = 0 := by
    simp only [e, pairing_mk, map_zsmul, LinearMap.smul_apply, smul_eq_mul]
    ring
  have hw : pairing b ((0, m • u, b u D) : MukaiLattice ℤ N) (0, m • u, b u D) =
      2 * (m ^ 2 * ku) := by
    simp only [pairing_mk, map_zsmul, LinearMap.smul_apply, smul_eq_mul, hu]
    ring
  have hg : m ^ 2 * ku ≠ 0 := mul_ne_zero (pow_ne_zero 2 hm) hku
  -- One of `(1, 0, 1)`, `(1, ±u, ku + 1)` pairs nonzero with `e`.
  have hsph : ∀ c : N, ∀ s : ℤ, b c c = 2 * (s - 1) →
      IsSpherical b ((1, c, s) : MukaiLattice ℤ N) := by
    intro c s hc
    simp only [IsSpherical, selfPairing, pairing_mk, hc]
    ring
  by_cases h0 : pairing b ((1, 0, 1) : MukaiLattice ℤ N) e = 0
  · by_cases h1 : pairing b ((1, u, ku + 1) : MukaiLattice ℤ N) e = 0
    · have h2 : pairing b ((1, -u, ku + 1) : MukaiLattice ℤ N) e ≠ 0 := by
        intro h2
        simp only [e, pairing_mk, map_zsmul, map_neg, LinearMap.neg_apply, smul_eq_mul, map_zero,
          LinearMap.zero_apply] at h0 h1 h2
        apply hg
        linarith
      exact realModel_mem_rootLimits hb
        (hsph (-u) (ku + 1) (by simp only [map_neg, LinearMap.neg_apply, neg_neg, hu]; ring))
        he hwe hw hg h2
    · exact realModel_mem_rootLimits hb (hsph u (ku + 1) (by rw [hu]; ring)) he hwe hw hg h1
  · exact realModel_mem_rootLimits hb (hsph 0 1 (by simp)) he hwe hw hg h0

end IntegralNull

/-! ### The theorem -/

section Main

variable {N E : Type*} [AddCommGroup N] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
variable {b : N →ₗ[ℤ] N →ₗ[ℤ] ℤ} {bE : LinearMap.BilinForm ℝ E} {f : N →+ E}

theorem continuous_bilinForm_self (bE : LinearMap.BilinForm ℝ E) :
    Continuous fun x : E => bE x x := by
  let L : E →L[ℝ] E →L[ℝ] ℝ :=
    LinearMap.toContinuousLinearMap
      ((LinearMap.toContinuousLinearMap : (E →ₗ[ℝ] ℝ) ≃ₗ[ℝ] (E →L[ℝ] ℝ)).toLinearMap ∘ₗ bE)
  have h : ∀ x, bE x x = L x x := fun x => rfl
  simp_rw [h]
  exact L.continuous.clm_apply continuous_id

/-- Every null vector with nonzero rank lies in `rootLimits`. -/
theorem mem_rootLimits_of_fst_ne_zero (hb : ∀ x y, b x y = b y x)
    (heven : ∀ x, Even (b x x)) (hf : ∀ x y, bE (f x) (f y) = b x y)
    (hspan : Submodule.span ℝ (Set.range f) = ⊤) {u : N} (hu : b u u ≠ 0)
    {n : MukaiLattice ℝ E} (hn : selfPairing bE n = 0) (hr : n.1 ≠ 0) :
    n ∈ rootLimits b f := by
  obtain ⟨r, c, s⟩ := n
  simp only at hr
  obtain ⟨ku, hku⟩ := heven u
  have hku' : b u u = 2 * ku := by rw [hku]; ring
  have hku0 : ku ≠ 0 := by rintro rfl; simp [hku'] at hu
  -- The rank-one null vectors `(1, y, b_E(y, y)/2)` with `m y ∈ f(N)` lie in `rootLimits`.
  have hrat : ∀ y : E, (∃ m : ℕ, 0 < m ∧ ∃ D : N, (m : ℝ) • y = f D) →
      ((1 : ℝ), y, bE y y / 2) ∈ rootLimits b f := by
    rintro y ⟨m, hm, D, hD⟩
    obtain ⟨k, hk⟩ := heven D
    have hk' : b D D = 2 * k := by rw [hk]; ring
    have hmem := realModel_null_mem_rootLimits (f := f) hb hku' hku0
      (Int.natCast_ne_zero.2 hm.ne') D hk'
    have hm' : (0 : ℝ) < m := by exact_mod_cast hm
    have := smul_mem_rootLimits hmem (l := 1 / (m : ℝ) ^ 2) (by positivity)
    convert this using 1
    have hy : y = (1 / (m : ℝ)) • f D := by
      rw [← hD, smul_smul, one_div_mul_cancel hm'.ne', one_smul]
    have hbD : bE (f D) (f D) = 2 * k := by rw [hf, hk']; push_cast; ring
    simp only [realModel_apply, Prod.smul_mk, smul_eq_mul, map_zsmul, Int.cast_pow,
      Int.cast_natCast]
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · field_simp
    · simp only [hy, smul_smul, ← Int.cast_smul_eq_zsmul ℝ, Int.cast_natCast]
      congr 1
      field_simp
    · simp only [hy, map_smul, LinearMap.smul_apply, smul_eq_mul, hbD]
      field_simp
  -- `n = r (1, x, x²/2)` with `x = c / r`, and `x` is a limit of such `y`.
  set x : E := r⁻¹ • c
  have hn' : selfPairing bE ((r, c, s) : MukaiLattice ℝ E) = bE c c - 2 * r * s := by
    simp only [selfPairing, pairing_mk]; ring
  have hcc : bE c c = 2 * r * s := by linarith
  have hnx : ((r, c, s) : MukaiLattice ℝ E) = r • ((1 : ℝ), x, bE x x / 2) := by
    simp only [x, Prod.smul_mk, smul_eq_mul, map_smul, LinearMap.smul_apply, hcc, smul_smul,
      mul_inv_cancel₀ hr, one_smul, mul_one]
    refine Prod.ext rfl (Prod.ext rfl ?_)
    simp only
    field_simp
  rw [hnx]
  have hdense := dense_setOf_natCast_smul_mem_range hspan
  have hcl : ((1 : ℝ), x, bE x x / 2) ∈ closure
      ((fun y : E => ((1 : ℝ), y, bE y y / 2)) '' {y : E | ∃ m : ℕ, 0 < m ∧ ∃ D : N,
        (m : ℝ) • y = f D}) := by
    have hcont : Continuous fun y : E => ((1 : ℝ), y, bE y y / 2) :=
      continuous_const.prodMk (continuous_id.prodMk
        ((continuous_bilinForm_self bE).div_const 2))
    have hx : x ∈ closure {y : E | ∃ m : ℕ, 0 < m ∧ ∃ D : N, (m : ℝ) • y = f D} := by
      rw [hdense.closure_eq]; exact mem_univ x
    exact map_mem_closure (f := fun y : E => ((1 : ℝ), y, bE y y / 2)) hcont hx
      (mapsTo_image _ _)
  have hcl' : ((1 : ℝ), x, bE x x / 2) ∈ rootLimits b f := by
    refine closure_minimal ?_ isClosed_rootLimits hcl
    rintro _ ⟨y, hy, rfl⟩
    exact hrat y hy
  rcases lt_or_gt_of_ne hr with h | h
  · have := smul_mem_rootLimits (neg_mem_rootLimits hcl') (neg_pos.2 h)
    rwa [smul_neg, neg_smul, neg_neg] at this
  · exact smul_mem_rootLimits hcl' h

/-- **Roots accumulate on every null vector**, in the norm-free form: a vector `n` of square zero
in the real Mukai lattice is the limit of `c_j δ_j` for roots `δ_j` and positive `c_j → 0`. -/
theorem exists_tendsto_smul_root_of_isIsotropic (hb : ∀ x y, b x y = b y x)
    (heven : ∀ x, Even (b x x)) (hf : ∀ x y, bE (f x) (f y) = b x y)
    (hspan : Submodule.span ℝ (Set.range f) = ⊤) {u : N} (hu : b u u ≠ 0)
    {n : MukaiLattice ℝ E} (hn : selfPairing bE n = 0) :
    ∃ (v : ℕ → MukaiLattice ℤ N) (c : ℕ → ℝ), (∀ j, IsSpherical b (v j)) ∧ (∀ j, 0 < c j) ∧
      Tendsto c atTop (𝓝 0) ∧ Tendsto (fun j => c j • realModel f (v j)) atTop (𝓝 n) := by
  have hmem : n ∈ rootLimits b f := by
    obtain ⟨r, c, s⟩ := n
    by_cases hr : r = 0
    · by_cases hs : s = 0
      · subst hr hs
        have hcc : bE c c = 0 := by simpa [selfPairing] using hn
        -- `(ε, c, 0)` is null with nonzero rank and tends to `(0, c, 0)`.
        have hε : ∀ j : ℕ, ((1 / ((j : ℝ) + 1)), c, (0 : ℝ)) ∈ rootLimits b f := by
          intro j
          refine mem_rootLimits_of_fst_ne_zero hb heven hf hspan hu ?_ (by simp; positivity)
          simp [selfPairing, hcc]
        have hs : Tendsto (fun j : ℕ => 1 / ((j : ℝ) + 1)) atTop (𝓝 0) :=
          tendsto_one_div_add_atTop_nhds_zero_nat
        exact isClosed_rootLimits.mem_of_tendsto
          (hs.prodMk_nhds tendsto_const_nhds) (Eventually.of_forall hε)
      · have := mem_rootLimits_of_fst_ne_zero hb heven hf hspan hu (n := swap (r, c, s))
          (by simpa [swap, selfPairing, mul_comm] using hn) (by simpa [swap] using hs)
        simpa [swap] using swap_mem_rootLimits this
    · exact mem_rootLimits_of_fst_ne_zero hb heven hf hspan hu hn hr
  -- Extract a sequence.
  have hj : ∀ j : ℕ, ∃ w ∈ smallRootMultiples b f (1 / ((j : ℝ) + 1)),
      dist n w < 1 / ((j : ℝ) + 1) := fun j =>
    Metric.mem_closure_iff.1 (mem_iInter₂.1 hmem _ (by positivity)) _ (by positivity)
  choose w hw hdist using hj
  choose c hc hcε v hv hwv using hw
  refine ⟨v, c, hv, hc, ?_, ?_⟩
  · exact squeeze_zero (fun j => (hc j).le) (fun j => (hcε j).le)
      tendsto_one_div_add_atTop_nhds_zero_nat
  · rw [tendsto_iff_dist_tendsto_zero]
    refine squeeze_zero (fun _ => dist_nonneg) (fun j => ?_)
      tendsto_one_div_add_atTop_nhds_zero_nat
    rw [← hwv, dist_comm]
    exact (hdist j).le

/-- In any real normed space, if `c_j > 0`, `c_j → 0` and `c_j x_j → n ≠ 0`, then `‖x_j‖ → ∞` and
`x_j / ‖x_j‖ → n / ‖n‖`. -/
theorem tendsto_inv_norm_smul_of_tendsto_smul {W : Type*} [NormedAddCommGroup W]
    [NormedSpace ℝ W] {c : ℕ → ℝ} {x : ℕ → W} {n : W} (hn : n ≠ 0) (hc : ∀ j, 0 < c j)
    (hc0 : Tendsto c atTop (𝓝 0)) (h : Tendsto (fun j => c j • x j) atTop (𝓝 n)) :
    Tendsto (fun j => ‖x j‖) atTop atTop ∧
      Tendsto (fun j => ‖x j‖⁻¹ • x j) atTop (𝓝 (‖n‖⁻¹ • n)) := by
  have hnorm : ∀ j, ‖c j • x j‖ = c j * ‖x j‖ := fun j => by
    rw [norm_smul, Real.norm_of_nonneg (hc j).le]
  have hcinv : Tendsto (fun j => (c j)⁻¹) atTop atTop :=
    tendsto_inv_nhdsGT_zero.comp (tendsto_nhdsWithin_iff.2 ⟨hc0, Eventually.of_forall hc⟩)
  have hN := h.norm
  constructor
  · have : Tendsto (fun j => ‖c j • x j‖ * (c j)⁻¹) atTop atTop :=
      hN.pos_mul_atTop (norm_pos_iff.2 hn) hcinv
    refine this.congr fun j => ?_
    rw [hnorm, mul_comm, ← mul_assoc, inv_mul_cancel₀ (hc j).ne', one_mul]
  · have : Tendsto (fun j => ‖c j • x j‖⁻¹ • (c j • x j)) atTop (𝓝 (‖n‖⁻¹ • n)) :=
      (hN.inv₀ (norm_ne_zero_iff.2 hn)).smul h
    refine this.congr fun j => ?_
    rw [hnorm, smul_smul, mul_inv_rev, mul_assoc, inv_mul_cancel₀ (hc j).ne', mul_one]

/-- **Roots accumulate on every null direction**, for any norm: for a continuous linear map `L`
of the real Mukai lattice to a normed space (for instance the identity, or an isometry onto a
Euclidean space) and a vector `n` of square zero with `L n ≠ 0`, there are roots `δ_j` with
`‖L δ_j‖ → ∞` and `L δ_j / ‖L δ_j‖ → L n / ‖L n‖`. -/
theorem exists_tendsto_inv_norm_smul_root {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    (L : MukaiLattice ℝ E →L[ℝ] W) (hb : ∀ x y, b x y = b y x)
    (heven : ∀ x, Even (b x x)) (hf : ∀ x y, bE (f x) (f y) = b x y)
    (hspan : Submodule.span ℝ (Set.range f) = ⊤) {u : N} (hu : b u u ≠ 0)
    {n : MukaiLattice ℝ E} (hn : selfPairing bE n = 0) (hLn : L n ≠ 0) :
    ∃ v : ℕ → MukaiLattice ℤ N, (∀ j, IsSpherical b (v j)) ∧
      Tendsto (fun j => ‖L (realModel f (v j))‖) atTop atTop ∧
      Tendsto (fun j => ‖L (realModel f (v j))‖⁻¹ • L (realModel f (v j))) atTop
        (𝓝 (‖L n‖⁻¹ • L n)) := by
  obtain ⟨v, c, hv, hc, hc0, h⟩ :=
    exists_tendsto_smul_root_of_isIsotropic hb heven hf hspan hu hn
  have hL : Tendsto (fun j => c j • L (realModel f (v j))) atTop (𝓝 (L n)) := by
    have := (L.continuous.tendsto n).comp h
    simpa [Function.comp_def, map_smul] using this
  exact ⟨v, hv, tendsto_inv_norm_smul_of_tendsto_smul hLn hc hc0 hL⟩

end Main

end Mukai
