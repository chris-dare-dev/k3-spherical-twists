/-
Copyright (c) 2026 Chris Dare. All rights reserved.
Released under the MIT license.
-/
import K3Twists.AlgebraicGeometry.Surface.K3.PicardRankOne.Visibility
import K3Twists.LinearAlgebra.Lattice.PhaseSemigroup

/-!
# The phase semigroup in Picard rank one: visibility

On a K3 surface with `Pic X = ℤH`, `H² = 2d`, at the point over `p = (b, t)` of the projective
model, the generators of the phase of a class `w` are the classes of square at least `-2` whose
central charge is a positive multiple of `Z_p(w)` (`phaseGen`). This file identifies the lattice
criteria of the phase semigroup with visibility in the projective model.

## Roots: indecomposable if and only if the puncture is visible

* `isDecomposable_iff_not_segmentClear`: **a root `δ` of positive rank is a sum of two elements
  of the phase semigroup iff the segment from `p` to its puncture is obstructed**, at a point `p`
  that is not a puncture. An obstacle `δ'` has `Z_p(δ') = m Z_p(δ)` with `0 < m < 1` and
  `⟨δ, δ'⟩ ≤ -3`, so `δ = δ' + (δ - δ')` with `(δ - δ')² ≥ 2`. Conversely, along a clear segment
  every generator is `tδ + sκ_p` with `t > 0` and `s ≤ 0`: a root with `s > 0` would be an
  obstacle, and a class of nonnegative square has `s < 0` because `κ_p`, `δ` and `⟨κ_p, δ⟩` are
  negative. The `s` add up to zero in a decomposition of `δ`, so every summand is a multiple of
  `δ`.

So a root carries a stable object (`CategoryTheory/Triangulated/StabilityCondition/
PhaseSemigroup.lean`) exactly when its puncture is visible: the lattice part of the lemma
"Visibility on the cover" (`eq_singleton_of_segmentClear` is the half about roots on the ray).

## Isotropic classes: the criterion is the visibility of the cusp

* `pairing_ne_zero_of_isRoot_of_isIsotropic`: in Picard rank one a root never pairs to zero with
  a nonzero isotropic class: `rr'⟨w, δ⟩ = -r² - d(rc' - r'c)²`. The middle case of the
  criterion is empty.
* `cuspRayClear_iff_forall_root_pos`: **the sight line from `p` to the cusp of `w` is clear iff
  `⟨w, δ⟩ > 0` for every root `δ` of the phase of `w`.**
* `phaseCone`: the cone facts of `LinearAlgebra/Lattice/PhaseSemigroup.lean` hold at every point
  that is not a puncture, from the signature `(2, 1)` of the Mukai form and the period
  `(1, b, d(b² - a²)) + i(0, a, 2dab)` of `Z_p`;
* `not_isDecomposable_iff_cuspRayClear`: **a primitive isotropic class `w` is indecomposable in
  its phase semigroup iff the cusp of `w` is visible from `p`.**
-/

noncomputable section

namespace AlgebraicGeometry.K3.PicardRankOne

open MukaiVector Complex PhaseSemigroup

variable {d : ℤ}

/-- **The generators of the phase of `w`** at the point over `p`: the classes of square at least
`-2` whose central charge is a positive multiple of `Z_p(w)`. -/
def phaseGen (d : ℤ) (p : ℝ × ℝ) (w : MukaiVector ℤ) : Set (MukaiVector ℤ) :=
  {v | -2 ≤ pairing d v v ∧
    ∃ t : ℝ, 0 < t ∧ modelCharge d p v.toReal = t * modelCharge d p w.toReal}

lemma toReal_add (v w : MukaiVector ℤ) : (v + w).toReal = v.toReal + w.toReal := by
  ext <;> simp

lemma toReal_sub (v w : MukaiVector ℤ) : (v - w).toReal = v.toReal - w.toReal := by
  ext <;> simp

/-- Rank one is even: `⟨v, v⟩ = 2(dc² - rs)`. -/
lemma even_pairing_self (v : MukaiVector ℤ) : Even (pairing d v v) :=
  ⟨d * v.c ^ 2 - v.r * v.s, by simp only [pairing]; ring⟩

/-- A class of negative square in the phase is a root. -/
lemma isRoot_of_mem_phaseGen {p : ℝ × ℝ} {w g : MukaiVector ℤ} (hg : g ∈ phaseGen d p w)
    (hneg : pairing d g g < 0) : IsRoot d g := by
  obtain ⟨k, hk⟩ := even_pairing_self (d := d) g
  have := hg.1
  unfold IsRoot
  omega

/-- The real pairing of the kernel vector with a root of positive rank is negative. -/
lemma pairing_kernelVector_root_neg (hd : 0 < d) {p : ℝ × ℝ} (hp : p.1 ^ 2 < p.2)
    {δ : MukaiVector ℤ} (hδ : IsRoot d δ) (hr : 0 < δ.r) :
    pairing (d : ℝ) (kernelVector (d : ℝ) p) δ.toReal < 0 := by
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have hκ : pairing (d : ℝ) (kernelVector (d : ℝ) p) (kernelVector (d : ℝ) p) < 0 := by
    rw [pairing_kernelVector_self]; nlinarith
  have hδ' : pairing (d : ℝ) δ.toReal δ.toReal = -2 := isRoot_toReal.mpr hδ
  exact pairing_neg_of_rank_pos hd' hκ (by rw [hδ']; norm_num) (by simp)
    (by simpa using hr)

/-! ### Roots -/

/-- **A root is decomposable iff its puncture is hidden.** At a point `p` above the parabola that
is not a puncture, a root `δ` of positive rank is a sum of two elements of its phase semigroup
exactly when the segment from `p` to its puncture meets another puncture. -/
theorem isDecomposable_iff_not_segmentClear (hd : 0 < d) {p : ℝ × ℝ} (hp : p.1 ^ 2 < p.2)
    (hhole : ∀ δ' : MukaiVector ℤ, IsRoot d δ' → modelCharge d p δ'.toReal ≠ 0)
    {δ : MukaiVector ℤ} (hδ : IsRoot d δ) (hr : 0 < δ.r) :
    IsDecomposable (phaseGen d p δ) δ ↔ ¬SegmentClear d p δ := by
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have hd0 : (d : ℝ) ≠ 0 := hd'.ne'
  set κ := kernelVector (d : ℝ) p
  have hZκ : modelCharge d p κ = 0 := modelCharge_kernelVector _ hp.le
  have hZδ : modelCharge d p δ.toReal ≠ 0 := hhole δ hδ
  have hκκ : pairing (d : ℝ) κ κ < 0 := by
    simp only [κ]; rw [pairing_kernelVector_self]; nlinarith
  have hκδ : pairing (d : ℝ) κ δ.toReal < 0 := pairing_kernelVector_root_neg hd hp hδ hr
  have hδδ : pairing (d : ℝ) δ.toReal δ.toReal = -2 := isRoot_toReal.mpr hδ
  -- the square of `tδ + sκ`
  have hsq : ∀ t s : ℝ, pairing (d : ℝ) (t • δ.toReal + s • κ) (t • δ.toReal + s • κ) =
      -2 * t ^ 2 + 2 * t * s * pairing (d : ℝ) κ δ.toReal + s ^ 2 * pairing (d : ℝ) κ κ := by
    intro t s
    rw [pairing_add_left, pairing_add_right, pairing_add_right, pairing_smul_left,
      pairing_smul_left, pairing_smul_left, pairing_smul_left, pairing_smul_right,
      pairing_smul_right, pairing_smul_right, pairing_smul_right, hδδ, pairing_comm _ δ.toReal κ]
    ring
  -- the charge of `tδ + sκ`
  have hZ : ∀ t s : ℝ, modelCharge d p (t • δ.toReal + s • κ) = t * modelCharge d p δ.toReal := by
    intro t s
    rw [modelCharge_add, modelCharge_smul, modelCharge_smul, hZκ, mul_zero, add_zero]
  -- every class with charge `t Z(δ)` is `tδ + sκ`
  have hdecomp : ∀ (g : MukaiVector ℤ) (t : ℝ),
      modelCharge d p g.toReal = t * modelCharge d p δ.toReal →
      g.toReal = t • δ.toReal + ((g.r : ℝ) - t * δ.r) • κ := by
    intro g t hg
    obtain ⟨s, hs⟩ := (modelCharge_eq_ofReal_mul_iff hd0 hp _ _ _).mp hg
    have hrk := congrArg MukaiVector.r hs
    simp only [toReal_r, add_r, smul_r, kernelVector_r, mul_one] at hrk
    rw [hs]
    congr 2
    linarith
  constructor
  · -- a decomposition forces an obstacle
    intro hdec hclear
    obtain ⟨a, ha, b, hb, hab⟩ := hdec
    have key : ∀ x ∈ AddSubsemigroup.closure (phaseGen d p δ), ∃ t s : ℝ, 0 < t ∧ s ≤ 0 ∧
        x.toReal = t • δ.toReal + s • κ ∧ (s = 0 → ∃ n : ℕ, 0 < n ∧ x = n • δ) := by
      intro x hx
      induction hx using AddSubsemigroup.closure_induction with
      | mem g hg =>
        obtain ⟨hgg, t, ht, hgZ⟩ := hg
        have hgd := hdecomp g t hgZ
        set s := (g.r : ℝ) - t * δ.r with hsdef
        have hgsq : ((pairing d g g : ℤ) : ℝ) =
            -2 * t ^ 2 + 2 * t * s * pairing (d : ℝ) κ δ.toReal +
            s ^ 2 * pairing (d : ℝ) κ κ := by
          rw [← pairing_toReal, hgd, hsq]
        refine ⟨t, s, ht, ?_, hgd, ?_⟩
        · by_contra hs
          push Not at hs
          by_cases hgn : 0 ≤ pairing d g g
          · have : (0 : ℝ) ≤ pairing d g g := by exact_mod_cast hgn
            nlinarith [mul_pos (mul_pos ht hs) (neg_pos.mpr hκδ), sq_nonneg s]
          · -- a root with `s > 0` is an obstacle on the segment
            have hgroot := isRoot_of_mem_phaseGen ⟨hgg, t, ht, hgZ⟩ (not_le.mp hgn)
            have hgr : 0 < g.r := by
              have : (0 : ℝ) < g.r := by
                have := congrArg MukaiVector.r hgd
                simp only [toReal_r, add_r, smul_r, κ, kernelVector_r,
                  mul_one] at this
                rw [this]; have : (0 : ℝ) < δ.r := by exact_mod_cast hr
                positivity
              exact_mod_cast this
            have hmem : puncture d g ∈ segment ℝ p (puncture d δ) :=
              (puncture_mem_segment_iff hd hr hgr p).mpr
                ⟨s, t, hs.le, ht.le, by rw [hgd]; abel⟩
            have hgδ := hclear g hgroot hgr hmem
            subst hgδ
            -- then `δ = tδ + sκ` with `s > 0`: impossible
            have h1 := congrArg (modelCharge d p) hgd
            rw [hZ] at h1
            have ht1 : t = 1 := by
              have h2 : ((1 - t : ℝ) : ℂ) * modelCharge d p g.toReal = 0 := by
                push_cast; linear_combination h1
              rcases mul_eq_zero.mp h2 with h | h
              · have := Complex.ofReal_eq_zero.mp h; linarith
              · exact absurd h hZδ
            have : s = 0 := by rw [hsdef, ht1]; ring
            linarith
        · intro hs0
          -- `g = tδ` is a root, so `t = 1`
          have hgd' : g.toReal = t • δ.toReal := by rw [hgd, hs0, zero_smul, add_zero]
          have hgsq' : ((pairing d g g : ℤ) : ℝ) = -2 * t ^ 2 := by rw [hgsq, hs0]; ring
          have hgg' : (-2 : ℝ) ≤ pairing d g g := by exact_mod_cast hgg
          have hgroot : pairing d g g < 0 := by
            have : ((pairing d g g : ℤ) : ℝ) < 0 := by rw [hgsq']; nlinarith
            exact_mod_cast this
          have hgr := isRoot_of_mem_phaseGen ⟨hgg, t, ht, hgZ⟩ hgroot
          have hgr' : ((pairing d g g : ℤ) : ℝ) = -2 := by unfold IsRoot at hgr; exact_mod_cast hgr
          have ht1 : t = 1 := by nlinarith
          refine ⟨1, one_pos, toReal_injective ?_⟩
          rw [hgd', ht1, one_smul, one_nsmul]
      | add x y _ _ ihx ihy =>
        obtain ⟨t₁, s₁, ht₁, hs₁, hx, hx0⟩ := ihx
        obtain ⟨t₂, s₂, ht₂, hs₂, hy, hy0⟩ := ihy
        refine ⟨t₁ + t₂, s₁ + s₂, by linarith, by linarith, ?_, fun h0 => ?_⟩
        · rw [toReal_add, hx, hy, add_smul, add_smul]; abel
        · obtain ⟨n, hn, rfl⟩ := hx0 (by linarith)
          obtain ⟨m, hm, rfl⟩ := hy0 (by linarith)
          exact ⟨n + m, by omega, by rw [add_nsmul]⟩
    obtain ⟨t₁, s₁, ht₁, hs₁, hx, hx0⟩ := key a ha
    obtain ⟨t₂, s₂, ht₂, hs₂, hy, hy0⟩ := key b hb
    have hsum : δ.toReal = (t₁ + t₂) • δ.toReal + (s₁ + s₂) • κ := by
      calc δ.toReal = a.toReal + b.toReal := by rw [hab, toReal_add]
        _ = (t₁ + t₂) • δ.toReal + (s₁ + s₂) • κ := by rw [hx, hy, add_smul, add_smul]; abel
    have ht : t₁ + t₂ = 1 := by
      have h1 := congrArg (modelCharge d p) hsum
      rw [hZ] at h1
      have := mul_right_cancel₀ hZδ (h1.symm.trans (one_mul _).symm)
      exact_mod_cast this
    have hs : s₁ + s₂ = 0 := by
      have := congrArg MukaiVector.r hsum
      simp only [toReal_r, add_r, smul_r, κ, kernelVector_r, mul_one, ht,
        one_mul] at this
      linarith
    obtain ⟨n, hn, rfl⟩ := hx0 (by linarith)
    obtain ⟨m, hm, rfl⟩ := hy0 (by linarith)
    have := congrArg MukaiVector.r hab
    simp only [add_r] at this
    have h1 : δ.r = (n + m : ℤ) * δ.r := by
      rw [add_mul]; convert this using 2
    have : ((n + m : ℤ) - 1) * δ.r = 0 := by linarith
    rcases mul_eq_zero.mp this with h | h
    · omega
    · omega
  · -- an obstacle gives a decomposition
    intro hnot
    unfold SegmentClear at hnot
    push Not at hnot
    obtain ⟨δ', hδ', hr', hmem, hne⟩ := hnot
    obtain ⟨l, m, hl, hm, hδ'eq⟩ := (puncture_mem_segment_iff hd hr hr' p).mp hmem
    have hZδ' : modelCharge d p δ'.toReal = m * modelCharge d p δ.toReal := by
      rw [hδ'eq, add_comm, hZ]
    have hmpos : 0 < m := by
      rcases hm.lt_or_eq with h | h
      · exact h
      · exfalso; apply hhole δ' hδ'; rw [hZδ', ← h]; simp
    have hδ'δ' : pairing (d : ℝ) δ'.toReal δ'.toReal = -2 := isRoot_toReal.mpr hδ'
    have hsq' : pairing (d : ℝ) δ'.toReal δ'.toReal =
        -2 * m ^ 2 + 2 * m * l * pairing (d : ℝ) κ δ.toReal + l ^ 2 * pairing (d : ℝ) κ κ := by
      rw [hδ'eq, add_comm, hsq]
    have hm1 : m < 1 := by
      by_contra hge
      push Not at hge
      have h1 : 0 ≤ m * l := by positivity
      have h2 := mul_nonpos_of_nonneg_of_nonpos h1 hκδ.le
      have h3 := mul_nonpos_of_nonneg_of_nonpos (sq_nonneg l) hκκ.le
      have hm1 : m = 1 := by nlinarith
      have hl0 : l = 0 := by
        subst hm1
        have : l ^ 2 * pairing (d : ℝ) κ κ = 0 := by nlinarith
        rcases mul_eq_zero.mp this with h | h
        · exact pow_eq_zero_iff two_ne_zero |>.mp h
        · exact absurd h hκκ.ne
      apply hne
      apply toReal_injective
      rw [hδ'eq, hl0, hm1, zero_smul, zero_add, one_smul]
    have h3 := pairing_le_neg_three hd hδ hδ' hr hr' (Ne.symm hne)
    refine ⟨δ', AddSubsemigroup.subset_closure
      ⟨(show pairing d δ' δ' = -2 from hδ').ge, m, hmpos, hZδ'⟩,
      δ - δ', AddSubsemigroup.subset_closure ⟨?_, 1 - m, by linarith, ?_⟩, by abel⟩
    · have : pairing d (δ - δ') (δ - δ') = pairing d δ δ - 2 * pairing d δ δ' +
          pairing d δ' δ' := by
        simp only [pairing, sub_r, sub_c, sub_s]; ring
      rw [this, hδ, hδ']
      omega
    · rw [toReal_sub, modelCharge_sub, hZδ']; push_cast; ring

/-- **Visibility of a root is indecomposability**: at a point that is not a puncture, a root of
positive rank is not a sum of two elements of its phase semigroup iff its puncture is visible. -/
theorem not_isDecomposable_iff_segmentClear (hd : 0 < d) {p : ℝ × ℝ} (hp : p.1 ^ 2 < p.2)
    (hhole : ∀ δ' : MukaiVector ℤ, IsRoot d δ' → modelCharge d p δ'.toReal ≠ 0)
    {δ : MukaiVector ℤ} (hδ : IsRoot d δ) (hr : 0 < δ.r) :
    ¬IsDecomposable (phaseGen d p δ) δ ↔ SegmentClear d p δ := by
  rw [isDecomposable_iff_not_segmentClear hd hp hhole hδ hr, not_not]

/-! ### Isotropic classes -/

/-- `rr'⟨w, δ⟩ = -r² - d(rc' - r'c)²` for an isotropic `w = (r, c, s)` and a root
`δ = (r', c', s')`. -/
lemma rank_mul_pairing_of_isIsotropic {w δ : MukaiVector ℤ} (hw : IsIsotropic d w)
    (hδ : IsRoot d δ) :
    w.r * δ.r * pairing d w δ = -w.r ^ 2 - d * (w.r * δ.c - δ.r * w.c) ^ 2 := by
  unfold IsIsotropic pairing at hw
  unfold IsRoot pairing at hδ
  unfold pairing
  have hw' : w.r * w.s = d * w.c ^ 2 := by linarith
  have hδ' : δ.r * δ.s = d * δ.c ^ 2 + 1 := by linarith
  linear_combination (-w.r ^ 2) * hδ' - δ.r ^ 2 * hw'

/-- **The middle case is empty in Picard rank one**: a root never pairs to zero with a nonzero
isotropic class. -/
theorem pairing_ne_zero_of_isRoot_of_isIsotropic (hd : 0 < d) {w δ : MukaiVector ℤ}
    (hδ : IsRoot d δ) (hw : IsIsotropic d w) (hw0 : w ≠ 0) : pairing d w δ ≠ 0 := by
  intro h0
  have key := rank_mul_pairing_of_isIsotropic hw hδ
  rw [h0, mul_zero] at key
  have hr : w.r = 0 := by nlinarith [sq_nonneg w.r, sq_nonneg (w.r * δ.c - δ.r * w.c)]
  have hc : w.c = 0 := by
    unfold IsIsotropic pairing at hw
    rw [hr] at hw
    have : d * w.c ^ 2 = 0 := by linarith
    exact pow_eq_zero_iff two_ne_zero |>.mp ((mul_eq_zero.mp this).resolve_left hd.ne')
  have hs : w.s ≠ 0 := fun hs => hw0 (MukaiVector.ext (by simp [hr]) (by simp [hc])
    (by simp [hs]))
  have hr' : δ.r = 0 := by
    unfold pairing at h0
    rw [hr, hc] at h0
    have : δ.r * w.s = 0 := by linarith
    exact (mul_eq_zero.mp this).resolve_right hs
  unfold IsRoot pairing at hδ
  rw [hr'] at hδ
  nlinarith [sq_nonneg δ.c]

/-- **Visibility of a cusp is the root criterion.** At a point that is not a puncture, the sight
line to the cusp of a nonzero isotropic class `w` is clear iff `⟨w, δ⟩ > 0` for every root `δ`
of the phase of `w`. -/
theorem cuspRayClear_iff_forall_root_pos (hd : 0 < d) {p : ℝ × ℝ}
    (hhole : ∀ δ' : MukaiVector ℤ, IsRoot d δ' → modelCharge d p δ'.toReal ≠ 0)
    {w : MukaiVector ℤ} (hw : IsIsotropic d w) (hw0 : w ≠ 0) :
    CuspRayClear d p w ↔ ∀ δ ∈ phaseGen d p w, IsRoot d δ → 0 < pairing d w δ := by
  constructor
  · intro hclear δ hδ hroot
    obtain ⟨-, t, ht, hZ⟩ := hδ
    by_contra hle
    push Not at hle
    rcases hle.lt_or_eq with hlt | heq
    · exact hclear δ ⟨hroot, by rw [pairing_comm]; exact hlt, t, ht.le, hZ⟩
    · exact pairing_ne_zero_of_isRoot_of_isIsotropic hd hroot hw hw0 heq
  · rintro h δ' ⟨hroot, hneg, m, hm, hZ⟩
    rcases hm.lt_or_eq with hpos | hzero
    · have := h δ' ⟨(show pairing d δ' δ' = -2 from hroot).ge, m, hpos, hZ⟩ hroot
      rw [pairing_comm] at this
      omega
    · apply hhole δ' hroot
      rw [hZ, ← hzero]
      simp

/-! ### The cone in Picard rank one -/

/-- The central charge at the point over `p` as an additive map on integral classes. -/
def chargeHom (d : ℤ) (p : ℝ × ℝ) : MukaiVector ℤ →+ ℂ where
  toFun v := modelCharge d p v.toReal
  map_zero' := by
    have : (0 : MukaiVector ℤ).toReal = 0 := by ext <;> simp
    rw [this]; simpa using modelCharge_smul (d : ℝ) p 0 0
  map_add' v w := by rw [toReal_add, modelCharge_add]

/-- Integral classes as real classes, additively. -/
def toRealHom : MukaiVector ℤ →+ MukaiVector ℝ where
  toFun := toReal
  map_zero' := by ext <;> simp
  map_add' := toReal_add

instance : FiniteDimensional ℝ (MukaiVector ℝ) :=
  LinearEquiv.finiteDimensional (toMukaiLatticeEquiv (R := ℝ)).symm

lemma finrank_mukaiVector : Module.finrank ℝ (MukaiVector ℝ) = 3 := by
  rw [LinearEquiv.finrank_eq (toMukaiLatticeEquiv (R := ℝ))]
  simp [MukaiLattice, Module.finrank_prod]

/-- The real Mukai form of Picard rank one has no positive-definite subspace of dimension three:
`(1, 0, 1)` has square `-2`. -/
lemma sigPos_mukaiForm_le (d : ℝ) : sigPos (mukaiForm d).toQuadraticMap ≤ 2 := by
  set n : MukaiVector ℝ := ⟨1, 0, 1⟩
  have hn : n ≠ 0 := fun h => by simpa [n] using congrArg MukaiVector.r h
  have hneg : ∀ x ∈ Submodule.span ℝ {n}, (mukaiForm d).toQuadraticMap x ≤ 0 := by
    intro x hx
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hx
    simp only [LinearMap.BilinMap.toQuadraticMap_apply, mukaiForm_apply, pairing_smul_left,
      pairing_smul_right]
    simp only [pairing, n]
    nlinarith [sq_nonneg a]
  have := QuadraticForm.sigPos_add_finrank_le_of_nonpos hneg
  rw [finrank_span_singleton hn, finrank_mukaiVector] at this
  omega

lemma mukaiForm_nondegenerate {d : ℝ} (hd : d ≠ 0) (w : MukaiVector ℝ)
    (hw : ∀ y, mukaiForm d w y = 0) : w = 0 := by
  have h1 := hw ⟨1, 0, 0⟩
  have h2 := hw ⟨0, 1, 0⟩
  have h3 := hw ⟨0, 0, 1⟩
  simp only [mukaiForm_apply, pairing] at h1 h2 h3
  ext <;> simp
  · linarith
  · have : 2 * d * w.c = 0 := by linarith
    simpa [hd] using this
  · linarith

/-- Real proportionality of integral classes is rational proportionality. -/
lemma exists_zsmul_eq_of_toReal_eq_smul {a b : MukaiVector ℤ} {t : ℝ} (ht : 0 < t)
    (h : a.toReal = t • b.toReal) : ∃ m n : ℤ, 0 < m ∧ 0 < n ∧ m • a = n • b := by
  -- a nonzero coordinate of `b` gives `t = a_j / b_j`
  have key : ∀ x y : ℤ, (x : ℝ) = t * y → y ≠ 0 →
      ∃ m n : ℤ, 0 < m ∧ 0 < n ∧ (m : ℝ) * t = n := by
    intro x y hxy hy
    refine ⟨|y|, |x|, abs_pos.mpr hy, abs_pos.mpr ?_, ?_⟩
    · rintro rfl; simp at hxy; rcases hxy with h | h
      · linarith
      · exact hy (by exact_mod_cast h)
    · push_cast; rw [hxy, abs_mul, abs_of_pos ht]; ring
  have hr := congrArg MukaiVector.r h
  have hc := congrArg MukaiVector.c h
  have hs := congrArg MukaiVector.s h
  simp only [toReal_r, toReal_c, toReal_s, smul_r, smul_c, smul_s] at hr hc hs
  have finish : ∀ m n : ℤ, (m : ℝ) * t = n → m • a = n • b := by
    intro m n hmn
    apply toReal_injective
    ext <;> simp only [toReal_r, toReal_c, toReal_s, smul_r, smul_c, smul_s] <;>
      push_cast
    · rw [hr, ← hmn]; ring
    · rw [hc, ← hmn]; ring
    · rw [hs, ← hmn]; ring
  by_cases hbr : b.r ≠ 0
  · obtain ⟨m, n, hm, hn, hmn⟩ := key _ _ hr hbr
    exact ⟨m, n, hm, hn, finish m n hmn⟩
  by_cases hbc : b.c ≠ 0
  · obtain ⟨m, n, hm, hn, hmn⟩ := key _ _ hc hbc
    exact ⟨m, n, hm, hn, finish m n hmn⟩
  by_cases hbs : b.s ≠ 0
  · obtain ⟨m, n, hm, hn, hmn⟩ := key _ _ hs hbs
    exact ⟨m, n, hm, hn, finish m n hmn⟩
  push Not at hbr hbc hbs
  refine ⟨1, 1, one_pos, one_pos, ?_⟩
  have hb : b = 0 := MukaiVector.ext hbr hbc hbs
  have ha : a = 0 := by
    apply toReal_injective
    rw [h, hb]; ext <;> simp
  rw [ha, hb]

/-- **The cone facts in Picard rank one**, at a point over `p` above the parabola that is not a
puncture: `Z_p = ⟨Ω₁, ·⟩ + i⟨Ω₂, ·⟩` for the conformal positive pair
`Ω₁ = (1, b, d(b² - a²))`, `Ω₂ = (0, a, 2dab)`, `a = √(t - b²)`, and the Mukai form has
signature `(2, 1)`. -/
theorem phaseCone (hd : 0 < d) {p : ℝ × ℝ} (hp : p.1 ^ 2 < p.2)
    (hhole : ∀ δ' : MukaiVector ℤ, IsRoot d δ' → modelCharge d p δ'.toReal ≠ 0) (φ : ℝ) :
    PhaseCone (mukaiForm d) (chargeHom d p) φ := by
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  set a := Real.sqrt (p.2 - p.1 ^ 2)
  have ha : 0 < a := Real.sqrt_pos.mpr (sub_pos.mpr hp)
  have ha2 : a ^ 2 = p.2 - p.1 ^ 2 := Real.sq_sqrt (sub_pos.mpr hp).le
  set Ω₁ : MukaiVector ℝ := ⟨1, p.1, d * (p.1 ^ 2 - a ^ 2)⟩
  set Ω₂ : MukaiVector ℝ := ⟨0, a, 2 * d * a * p.1⟩
  have hconf : Mukai.IsConformalPos (mukaiForm (d : ℝ)) Ω₁ Ω₂ := by
    refine ⟨?_, ?_, ?_⟩ <;> simp only [mukaiForm_apply, pairing, Ω₁, Ω₂]
    · ring
    · ring
    · nlinarith [mul_pos hd' (pow_pos ha 2)]
  refine PhaseCone.of_period (mukaiForm (d : ℝ)) (mukaiForm_comm _) (mukaiForm_nondegenerate
    hd'.ne') (sigPos_mukaiForm_le _) toRealHom (fun x y => pairing_toReal d x y)
    (hconf.isPosPlane (mukaiForm_comm _)) ?_ ?_ ?_
  · intro x
    apply Complex.ext
    · simp only [chargeHom, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Complex.add_re,
        Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
      rw [re_modelCharge _ hp.le]
      simp only [toRealHom, AddMonoidHom.coe_mk, ZeroHom.coe_mk, mukaiForm_apply, pairing,
        Ω₁, Ω₂, toReal_r, toReal_c, toReal_s]
      rw [ha2]; ring
    · simp only [chargeHom, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Complex.add_im,
        Complex.ofReal_re, Complex.mul_im, Complex.ofReal_im, Complex.I_re, Complex.I_im]
      rw [im_modelCharge]
      simp only [toRealHom, AddMonoidHom.coe_mk, ZeroHom.coe_mk, mukaiForm_apply, pairing,
        Ω₂, toReal_r, toReal_c, toReal_s]
      ring
  · intro u w t ht h
    exact exists_zsmul_eq_of_toReal_eq_smul ht h
  · intro δ hδ
    exact hhole δ hδ

instance : NoZeroSMulDivisors ℤ (MukaiVector ℤ) := by
  refine ⟨fun {n v} h => ?_⟩
  by_contra hne
  push Not at hne
  apply hne.2
  have hr := congrArg MukaiVector.r h
  have hc := congrArg MukaiVector.c h
  have hs := congrArg MukaiVector.s h
  simp only [smul_r, smul_c, smul_s, zero_r, zero_c, zero_s, mul_eq_zero, hne.1,
    false_or] at hr hc hs
  exact MukaiVector.ext hr hc hs

/-- A nonzero isotropic class has nonzero charge above the parabola. -/
lemma modelCharge_ne_zero_of_isIsotropic (hd : 0 < d) {p : ℝ × ℝ} (hp : p.1 ^ 2 < p.2)
    {w : MukaiVector ℤ} (hw : IsIsotropic d w) (hw0 : w ≠ 0) : modelCharge d p w.toReal ≠ 0 := by
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  intro h0
  rw [modelCharge_eq_zero_iff hd'.ne' hp] at h0
  have hww : pairing (d : ℝ) w.toReal w.toReal = 0 := by
    rw [pairing_toReal]; exact_mod_cast hw
  rw [h0, pairing_smul_left, pairing_smul_right, pairing_kernelVector_self] at hww
  have hr : (w.r : ℝ) = 0 := by
    have : (w.r : ℝ) ^ 2 * (2 * d * (p.2 - p.1 ^ 2)) = 0 := by
      simp only [toReal_r] at hww; nlinarith
    rcases mul_eq_zero.mp this with h | h
    · exact pow_eq_zero_iff two_ne_zero |>.mp h
    · nlinarith
  apply hw0
  apply toReal_injective
  rw [h0]
  simp only [toReal_r] at hr ⊢
  rw [hr, zero_smul]
  ext <;> simp

/-- The generators of the phase of `w` are the generators of the phase `arg Z_p(w) / π`. -/
theorem phaseGen_eq {p : ℝ × ℝ} {w : MukaiVector ℤ} (hZw : modelCharge d p w.toReal ≠ 0) :
    phaseGen d p w =
      PhaseSemigroup.phaseGen (mukaiForm d) (chargeHom d p)
        (Complex.arg (modelCharge d p w.toReal) / Real.pi) := by
  have hnorm : 0 < ‖modelCharge d p w.toReal‖ := norm_pos_iff.mpr hZw
  have hn : (‖modelCharge d p w.toReal‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hnorm.ne'
  have hR : PhaseSemigroup.phaseRay (Complex.arg (modelCharge d p w.toReal) / Real.pi) =
      modelCharge d p w.toReal / ‖modelCharge d p w.toReal‖ := by
    rw [eq_div_iff hn, PhaseSemigroup.phaseRay, mul_div_cancel₀ _ Real.pi_ne_zero, mul_comm]
    exact Complex.norm_mul_exp_arg_mul_I _
  ext v
  simp only [phaseGen, PhaseSemigroup.phaseGen, PhaseSemigroup.OnRay, Set.mem_ofPred_eq,
    mukaiForm_apply, chargeHom, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
  refine and_congr Iff.rfl ⟨?_, ?_⟩
  · rintro ⟨t, ht, hv⟩
    refine ⟨t * ‖modelCharge d p w.toReal‖, by positivity, ?_⟩
    rw [hv, hR]; push_cast; field_simp
  · rintro ⟨t, ht, hv⟩
    refine ⟨t / ‖modelCharge d p w.toReal‖, by positivity, ?_⟩
    rw [hv, hR]; push_cast; ring

/-- **A primitive isotropic class is indecomposable iff its cusp is visible.** In Picard rank
one, at a point above the parabola that is not a puncture, a primitive isotropic class `w` is not
a sum of two elements of its phase semigroup iff the sight line from `p` to the cusp of `w` is
clear. -/
theorem not_isDecomposable_iff_cuspRayClear (hd : 0 < d) {p : ℝ × ℝ} (hp : p.1 ^ 2 < p.2)
    (hhole : ∀ δ' : MukaiVector ℤ, IsRoot d δ' → modelCharge d p δ'.toReal ≠ 0)
    {w : MukaiVector ℤ} (hw : IsIsotropic d w)
    (hprim : ∀ (n : ℤ) (u : MukaiVector ℤ), w = n • u → n = 1 ∨ n = -1) :
    ¬IsDecomposable (phaseGen d p w) w ↔ CuspRayClear d p w := by
  have hw0 : w ≠ 0 := by
    rintro rfl
    rcases hprim 2 0 (by simp) with h | h <;> norm_num at h
  have hZw := modelCharge_ne_zero_of_isIsotropic hd hp hw hw0
  have hmem : w ∈ phaseGen d p w :=
    ⟨by rw [show pairing d w w = 0 from hw]; norm_num, 1, one_pos, by push_cast; ring⟩
  rw [cuspRayClear_iff_forall_root_pos hd hhole hw hw0, phaseGen_eq hZw]
  rw [phaseGen_eq hZw] at hmem
  rw [(phaseCone hd hp hhole _).not_isDecomposable_iff_forall_root_pos hmem hw hprim
    (fun x => even_pairing_self x)]
  rfl

end AlgebraicGeometry.K3.PicardRankOne
