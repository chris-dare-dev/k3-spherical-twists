/-
Copyright (c) 2026 Chris Dare. All rights reserved.
Released under the MIT license.
-/
import K3Twists.Analysis.SpecificLimits.GrowthRate
import Mathlib.Analysis.Subadditive
import Mathlib.Data.Nat.Log

/-!
# The four-point inequality and the growth dichotomy

A function `d : X → X → ℝ` satisfies **Gromov's four-point condition** with constant `δ` if

  `d a b + d c e ≤ max (d a c + d b e) (d a e + d b c) + 2δ`

for all `a, b, c, e`; with the Gromov product `(x | y)_w = (d x w + d y w - d x y)/2` this is
`(x | y)_w ≥ min ((x | z)_w, (z | y)_w) - δ` (`Gromov.fourPoint_iff`).

**Lemma 1** (`Gromov.add_le_dist_chain`). Let `x₀, x₁, …` be points with `d(x_i, x_{i+1}) = a`,
`d(x_i, x_{i+2}) = a'` and `a' ≥ a + 2δ + ε`, `ε > 0`. Then the distances `Δ_n = d(x₀, x_n)`
increase by at least `ε` at each step.

**Theorem A** (`Gromov.LeftInvFourPoint`). Let `d` be a left-invariant pseudometric on a group
`Γ` with the four-point condition, `g ∈ Γ`, `D n = d(1, gⁿ)` (`Gromov.orbitLen`) and
`τ = inf_{n ≥ 1} D n / n` (`Gromov.translationLength`), the limit of `D n / n` by Fekete's lemma
(`LeftInvPseudoMetric.tendsto_translationLength`). Then

* (a) `n τ ≤ D n` (`LeftInvPseudoMetric.mul_le_orbitLen`);
* (b) if `D(2k) > D k + 2δ` for some `k ≥ 1`, then `τ ≥ (D(2k) - D k - 2δ)/k > 0`
  (`LeftInvFourPoint.le_translationLength`);
* (c) if `τ = 0`, then `D(2k) ≤ D k + 2δ` for all `k ≥ 1` and
  `D n ≤ D 1 + (2δ + D 1) ⌊log₂ n⌋` (`LeftInvFourPoint.doubling_of_translationLength_eq_zero`,
  `LeftInvFourPoint.orbitLen_le_log`);
* (d) if `τ > 0`, there is `k₀ ≥ 1` with `D(2k₀) ≥ D k₀ + 4δ` and `D(2k₀) > D k₀ + 2δ`, and
  for every such `k₀`, `D n ≤ n τ + C` with `C = 2 D k₀ + 4δ - D(2k₀) + max_{r < k₀} D r`, at
  most `D k₀ + max_{r < k₀} D r`
  (`LeftInvFourPoint.exists_doubling_of_pos`, `LeftInvFourPoint.orbitLen_le_add`).

Conversely, on a cyclic group the bound `n τ ≤ D n ≤ n τ + E` gives the four-point condition with
`δ = E` (`Gromov.fourPoint_cyclic`), since the line satisfies it with `δ = 0`
(`Gromov.abs_sub_add_abs_sub_le_max`).

The proof follows the two pages of the source: Lemma 1 by induction, (b) and (c) from Lemma 1 along
the powers `g^{ik}`, and (d) by showing that `E_j - c` with `E_j = D(j k₀)` is superadditive, then
Fekete's lemma (`Real.le_of_superadd_gap`). The Gromov products are unfolded into the sum form
throughout.
-/

open Filter Topology

namespace Gromov

variable {X : Type*}

/-- Gromov's four-point condition with constant `δ`. -/
def FourPoint (d : X → X → ℝ) (δ : ℝ) : Prop :=
  ∀ a b c e, d a b + d c e ≤ max (d a c + d b e) (d a e + d b c) + 2 * δ

/-- A pseudometric, as a function. -/
structure IsPseudoMetric (d : X → X → ℝ) : Prop where
  self : ∀ x, d x x = 0
  comm : ∀ x y, d x y = d y x
  triangle : ∀ x y z, d x z ≤ d x y + d y z

theorem isPseudoMetric_dist [PseudoMetricSpace X] : IsPseudoMetric (dist : X → X → ℝ) :=
  ⟨dist_self, dist_comm, dist_triangle⟩

lemma IsPseudoMetric.nonneg {d : X → X → ℝ} (hd : IsPseudoMetric d) (x y : X) : 0 ≤ d x y := by
  have := hd.triangle x y x
  rw [hd.self, hd.comm y x] at this
  linarith

/-- The Gromov product `(x | y)_w = (d x w + d y w - d x y)/2`. -/
noncomputable def gromovProduct (d : X → X → ℝ) (w x y : X) : ℝ := (d x w + d y w - d x y) / 2

/-- The four-point condition in terms of Gromov products. -/
theorem fourPoint_iff {d : X → X → ℝ} (hcomm : ∀ x y, d x y = d y x) {δ : ℝ} :
    FourPoint d δ ↔ ∀ x y z w, min (gromovProduct d w x z) (gromovProduct d w z y) - δ ≤
      gromovProduct d w x y := by
  simp only [FourPoint, gromovProduct]
  constructor
  · intro h x y z w
    have := h x y z w
    rcases le_max_iff.1 (by linarith : d x y + d z w - 2 * δ ≤ max (d x z + d y w)
      (d x w + d y z)) with h1 | h1
    · have := min_le_left ((d x w + d z w - d x z) / 2) ((d z w + d y w - d z y) / 2)
      linarith
    · have := min_le_right ((d x w + d z w - d x z) / 2) ((d z w + d y w - d z y) / 2)
      have := hcomm z y
      linarith
  · intro h a b c e
    have := h a b c e
    rcases min_le_iff.1 (by linarith : min ((d a e + d c e - d a c) / 2)
      ((d c e + d b e - d c b) / 2) ≤ (d a e + d b e - d a b) / 2 + δ) with h1 | h1
    · have := le_max_left (d a c + d b e) (d a e + d b c)
      linarith
    · have := le_max_right (d a c + d b e) (d a e + d b c)
      have := hcomm c b
      linarith

/-- **Lemma 1.** Points `x₀, x₁, …` with `d(x_i, x_{i+1}) = a`, `d(x_i, x_{i+2}) = a'` and
`a' ≥ a + 2δ + ε`, `ε > 0`: then `d(x₀, x_n) + ε ≤ d(x₀, x_{n+1})` for all `n`. -/
theorem add_le_dist_chain {d : X → X → ℝ} (hd : IsPseudoMetric d) {δ : ℝ} (h4 : FourPoint d δ)
    (hδ : 0 ≤ δ) (x : ℕ → X) {a a' ε : ℝ} (ha : ∀ i, d (x i) (x (i + 1)) = a)
    (ha' : ∀ i, d (x i) (x (i + 2)) = a') (hε : 0 < ε) (hgap : a + 2 * δ + ε ≤ a') :
    ∀ n, d (x 0) (x n) + ε ≤ d (x 0) (x (n + 1)) := by
  have h2a : a' ≤ 2 * a := by
    have := hd.triangle (x 0) (x 1) (x 2)
    rw [ha' 0, ha 0, ha 1] at this
    linarith
  intro n
  induction n with
  | zero => rw [hd.self, ha 0]; linarith
  | succ n ih =>
    rcases n with _ | m
    · rw [ha 0, ha' 0]; linarith
    · have h := h4 (x (m + 1)) (x (m + 3)) (x 0) (x (m + 2))
      rw [ha' (m + 1), hd.comm (x (m + 1)) (x 0), ha (m + 1), hd.comm (x (m + 3)) (x (m + 2)),
        ha (m + 2), hd.comm (x (m + 3)) (x 0)] at h
      rcases le_max_iff.1 (by linarith : a' + d (x 0) (x (m + 2)) - 2 * δ ≤
        max (d (x 0) (x (m + 1)) + a) (a + d (x 0) (x (m + 3)))) with h1 | h1
      · exfalso; linarith
      · linarith

/-- **The line satisfies the four-point condition with `δ = 0`.** -/
theorem abs_sub_add_abs_sub_le_max (a b c e : ℝ) :
    |a - b| + |c - e| ≤ max (|a - c| + |b - e|) (|a - e| + |b - c|) := by
  by_contra h
  push Not at h
  obtain ⟨h1, h2⟩ := max_lt_iff.1 h
  rcases abs_cases (a - b) with ⟨hab, _⟩ | ⟨hab, _⟩ <;>
  rcases abs_cases (c - e) with ⟨hce, _⟩ | ⟨hce, _⟩ <;>
  rcases abs_cases (a - c) with ⟨hac, _⟩ | ⟨hac, _⟩ <;>
  rcases abs_cases (b - e) with ⟨hbe, _⟩ | ⟨hbe, _⟩ <;>
  rcases abs_cases (a - e) with ⟨hae, _⟩ | ⟨hae, _⟩ <;>
  rcases abs_cases (b - c) with ⟨hbc, _⟩ | ⟨hbc, _⟩ <;>
  linarith

/-- **The converse on a cyclic group.** If `D 0 = 0` and `n τ ≤ D n ≤ n τ + E` with `τ ≥ 0`, the
distance `(i, j) ↦ D |i - j|` on `ℤ` satisfies the four-point condition with `δ = E`. -/
theorem fourPoint_cyclic {D : ℕ → ℝ} {τ E : ℝ} (hτ : 0 ≤ τ) (hlow : ∀ n : ℕ, n * τ ≤ D n)
    (hup : ∀ n : ℕ, D n ≤ n * τ + E) :
    FourPoint (fun i j : ℤ => D (i - j).natAbs) E := by
  have key : ∀ i j : ℤ, ((i - j).natAbs : ℝ) * τ = |(i : ℝ) - j| * τ := by
    intro i j
    rw [Nat.cast_natAbs, Int.cast_abs, Int.cast_sub]
  intro a b c e
  have hl := abs_sub_add_abs_sub_le_max (a : ℝ) b c e
  have hab := hup (a - b).natAbs
  have hce := hup (c - e).natAbs
  have hac := hlow (a - c).natAbs
  have hbe := hlow (b - e).natAbs
  have hae := hlow (a - e).natAbs
  have hbc := hlow (b - c).natAbs
  rw [key] at hab hce hac hbe hae hbc
  have hmono : max (|(a : ℝ) - c| + |(b : ℝ) - e|) (|(a : ℝ) - e| + |(b : ℝ) - c|) * τ ≤
      max (D (a - c).natAbs + D (b - e).natAbs) (D (a - e).natAbs + D (b - c).natAbs) := by
    rw [max_mul_of_nonneg _ _ hτ]
    exact max_le_max (by linarith) (by linarith)
  have := mul_le_mul_of_nonneg_right hl hτ
  simp only
  linarith

/-! ### Theorem A -/

variable {Γ : Type*} [Group Γ]

/-- A left-invariant pseudometric on a group. -/
structure LeftInvPseudoMetric (d : Γ → Γ → ℝ) : Prop extends IsPseudoMetric d where
  left_inv : ∀ a x y, d (a * x) (a * y) = d x y

/-- A left-invariant pseudometric on a group with the four-point condition with constant
`δ ≥ 0`. -/
structure LeftInvFourPoint (d : Γ → Γ → ℝ) (δ : ℝ) : Prop extends LeftInvPseudoMetric d where
  fourPoint : FourPoint d δ
  delta_nonneg : 0 ≤ δ

/-- `D n = d(1, gⁿ)`. -/
def orbitLen (d : Γ → Γ → ℝ) (g : Γ) (n : ℕ) : ℝ := d 1 (g ^ n)

/-- The translation length `τ = inf_{n ≥ 1} D n / n`. -/
noncomputable def translationLength (d : Γ → Γ → ℝ) (g : Γ) : ℝ :=
  ⨅ n : ℕ, orbitLen d g (n + 1) / (n + 1)

namespace LeftInvPseudoMetric

variable {d : Γ → Γ → ℝ} (hd : LeftInvPseudoMetric d) (g : Γ)
include hd

lemma dist_pow_pow {i j : ℕ} (h : i ≤ j) : d (g ^ i) (g ^ j) = orbitLen d g (j - i) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le h
  have := hd.left_inv (g ^ i) 1 (g ^ m)
  rw [mul_one] at this
  rw [pow_add, this, orbitLen, Nat.add_sub_cancel_left]

lemma orbitLen_zero : orbitLen d g 0 = 0 := by simp [orbitLen, hd.self]

lemma orbitLen_nonneg (n : ℕ) : 0 ≤ orbitLen d g n := hd.nonneg _ _

lemma orbitLen_add_le (m n : ℕ) : orbitLen d g (m + n) ≤ orbitLen d g m + orbitLen d g n := by
  have h := hd.triangle 1 (g ^ m) (g ^ (m + n))
  rwa [hd.dist_pow_pow g (by omega), Nat.add_sub_cancel_left] at h

lemma subadditive : Subadditive (orbitLen d g) := hd.orbitLen_add_le g

lemma bddBelow : BddBelow (Set.range fun n => orbitLen d g n / n) :=
  ⟨0, by rintro _ ⟨n, rfl⟩; exact div_nonneg (hd.orbitLen_nonneg g n) n.cast_nonneg⟩

lemma lim_eq : (hd.subadditive g).lim = translationLength d g := by
  rw [Subadditive.lim, translationLength, iInf]
  congr 1
  ext x
  simp only [Set.mem_image, Set.mem_Ici, Set.mem_range]
  constructor
  · rintro ⟨n, hn, rfl⟩
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
    exact ⟨m, by push_cast; rfl⟩
  · rintro ⟨m, rfl⟩
    exact ⟨m + 1, by omega, by push_cast; rfl⟩

/-- `D n / n → τ` (Fekete). -/
theorem tendsto_translationLength :
    Tendsto (fun n : ℕ => orbitLen d g n / n) atTop (𝓝 (translationLength d g)) := by
  rw [← hd.lim_eq g]
  exact (hd.subadditive g).tendsto_lim (hd.bddBelow g)

/-- **(a)** `n τ ≤ D n`. -/
theorem mul_le_orbitLen (n : ℕ) : n * translationLength d g ≤ orbitLen d g n := by
  rcases n.eq_zero_or_pos with rfl | hn
  · simp [hd.orbitLen_zero g]
  · have h := (hd.subadditive g).lim_le_div (hd.bddBelow g) hn.ne'
    rw [hd.lim_eq g, le_div_iff₀ (by exact_mod_cast hn)] at h
    linarith

lemma translationLength_nonneg : 0 ≤ translationLength d g :=
  le_ciInf fun n => div_nonneg (hd.orbitLen_nonneg g _) (by positivity)

/-- `D(nk)/(nk) → τ` along the multiples of `k ≥ 1`. -/
lemma tendsto_mul {k : ℕ} (hk : 0 < k) :
    Tendsto (fun n : ℕ => orbitLen d g (n * k) / ((n * k : ℕ) : ℝ)) atTop
      (𝓝 (translationLength d g)) :=
  (hd.tendsto_translationLength g).comp (tendsto_id.atTop_mul_const' hk)

end LeftInvPseudoMetric

namespace LeftInvFourPoint

variable {d : Γ → Γ → ℝ} {δ : ℝ} (hd : LeftInvFourPoint d δ) (g : Γ)
include hd

/-- Lemma 1 along the powers `g^{ik}`. -/
lemma chain {k : ℕ} {ε : ℝ} (hε : 0 < ε)
    (hgap : orbitLen d g k + 2 * δ + ε ≤ orbitLen d g (2 * k)) (n : ℕ) :
    orbitLen d g (n * k) + ε ≤ orbitLen d g ((n + 1) * k) := by
  have h := add_le_dist_chain hd.toIsPseudoMetric hd.fourPoint hd.delta_nonneg
    (fun i => g ^ (i * k)) (a := orbitLen d g k) (a' := orbitLen d g (2 * k))
    (fun i => by
      rw [hd.dist_pow_pow g (by nlinarith)]
      congr 1
      rw [add_mul, one_mul, Nat.add_sub_cancel_left])
    (fun i => by
      rw [hd.dist_pow_pow g (by nlinarith)]
      congr 1
      rw [add_mul, Nat.add_sub_cancel_left])
    hε hgap n
  simpa [orbitLen] using h

/-- **(b)** If `D(2k) > D k + 2δ` for some `k ≥ 1`, then `τ ≥ (D(2k) - D k - 2δ)/k`. -/
theorem le_translationLength {k : ℕ} (hk : 0 < k)
    (hgap : orbitLen d g k + 2 * δ < orbitLen d g (2 * k)) :
    (orbitLen d g (2 * k) - orbitLen d g k - 2 * δ) / k ≤ translationLength d g := by
  set ε := orbitLen d g (2 * k) - orbitLen d g k - 2 * δ
  have hε : 0 < ε := by simp only [ε]; linarith
  have hmul : ∀ n : ℕ, n * ε ≤ orbitLen d g (n * k) := by
    intro n
    induction n with
    | zero => simp [hd.orbitLen_zero g]
    | succ n ih =>
      have := hd.chain g hε (by simp only [ε]; linarith) n
      push_cast
      linarith
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  refine ge_of_tendsto (hd.tendsto_mul g hk) ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  rw [div_le_div_iff₀ hk' (by positivity)]
  have := hmul n
  push_cast
  nlinarith

/-- **(c)** If `τ = 0`, the doubling test fails at every `k ≥ 1`. -/
theorem doubling_of_translationLength_eq_zero (h0 : translationLength d g = 0) {k : ℕ}
    (hk : 0 < k) : orbitLen d g (2 * k) ≤ orbitLen d g k + 2 * δ := by
  by_contra h
  push Not at h
  have := hd.le_translationLength g hk h
  rw [h0] at this
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have : 0 < (orbitLen d g (2 * k) - orbitLen d g k - 2 * δ) / k := div_pos (by linarith) hk'
  linarith

/-- **(c)** If `τ = 0`, then `D n ≤ D 1 + (2δ + D 1) ⌊log₂ n⌋` for `n ≥ 1`. -/
theorem orbitLen_le_log (h0 : translationLength d g = 0) :
    ∀ n : ℕ, 0 < n → orbitLen d g n ≤
      orbitLen d g 1 + (2 * δ + orbitLen d g 1) * Nat.log 2 n := by
  intro n hn
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases Nat.lt_or_ge n 2 with h2 | h2
    · obtain rfl : n = 1 := by omega
      simp
    · have hm : 0 < n / 2 := by omega
      have hlog : Nat.log 2 n = Nat.log 2 (n / 2) + 1 := Nat.log_of_one_lt_of_le (by norm_num) h2
      have hstep : orbitLen d g n ≤ orbitLen d g (n / 2) + 2 * δ + orbitLen d g 1 := by
        have hd2 := hd.doubling_of_translationLength_eq_zero g h0 hm
        have h1 := hd.orbitLen_nonneg g 1
        rcases Nat.even_or_odd n with ⟨m, hm'⟩ | ⟨m, hm'⟩
        · have : n = 2 * (n / 2) := by omega
          have e : orbitLen d g n = orbitLen d g (2 * (n / 2)) := by rw [← this]
          linarith
        · have : n = 2 * (n / 2) + 1 := by omega
          have := hd.orbitLen_add_le g (2 * (n / 2)) 1
          rw [← ‹n = 2 * (n / 2) + 1›] at this
          linarith
      have := ih (n / 2) (by omega) hm
      rw [hlog]
      push_cast
      nlinarith [hd.orbitLen_nonneg g 1, hd.delta_nonneg]

/-- **(d)** If `τ > 0`, some `k₀ ≥ 1` passes the doubling test with `D(2k₀) ≥ D k₀ + 4δ` and
`D(2k₀) > D k₀ + 2δ`. -/
theorem exists_doubling_of_pos (hτ : 0 < translationLength d g) :
    ∃ k₀ : ℕ, 0 < k₀ ∧ orbitLen d g k₀ + 4 * δ ≤ orbitLen d g (2 * k₀) ∧
      orbitLen d g k₀ + 2 * δ < orbitLen d g (2 * k₀) := by
  set τ := translationLength d g
  have hev : ∀ᶠ k : ℕ in atTop, orbitLen d g k / k < τ + τ / 2 :=
    (hd.tendsto_translationLength g).eventually (gt_mem_nhds (by linarith))
  obtain ⟨k, hk1, hk2, hk3⟩ := (hev.and ((eventually_gt_atTop 0).and
    (eventually_gt_atTop ⌈8 * δ / τ⌉₊))).exists
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk2
  have hlow := hd.mul_le_orbitLen g (2 * k)
  rw [div_lt_iff₀ hk'] at hk1
  have hkδ : 8 * δ / τ < k := (Nat.lt_of_ceil_lt hk3)
  rw [div_lt_iff₀ hτ] at hkδ
  have hδ := hd.delta_nonneg
  push_cast at hlow
  refine ⟨k, hk2, by nlinarith, by nlinarith⟩

/-- **(d)** For every `k₀ ≥ 1` with `D(2k₀) ≥ D k₀ + 4δ` and `D(2k₀) > D k₀ + 2δ`, and all `n`,
`D n ≤ n τ + C` with `C = 2 D k₀ + 4δ - D(2k₀) + max_{r < k₀} D r`. -/
theorem orbitLen_le_add {k₀ : ℕ} (hk₀ : 0 < k₀)
    (h4 : orbitLen d g k₀ + 4 * δ ≤ orbitLen d g (2 * k₀))
    (h2 : orbitLen d g k₀ + 2 * δ < orbitLen d g (2 * k₀)) (n : ℕ) :
    orbitLen d g n ≤ n * translationLength d g + (2 * orbitLen d g k₀ + 4 * δ -
      orbitLen d g (2 * k₀) + (Finset.range k₀).sup' (by simp; omega) (orbitLen d g)) := by
  set τ := translationLength d g
  set E : ℕ → ℝ := fun j => orbitLen d g (j * k₀) with hE
  set a := orbitLen d g k₀
  set c := 2 * a + 4 * δ - orbitLen d g (2 * k₀)
  set ε := orbitLen d g (2 * k₀) - a - 2 * δ
  have hδ := hd.delta_nonneg
  have hε : 0 < ε := by simp only [ε]; linarith
  have hE0 : E 0 = 0 := by simp [E, hd.orbitLen_zero g]
  have hE1 : E 1 = a := by simp [E, a]
  have hE2 : E 2 = orbitLen d g (2 * k₀) := by simp [E, mul_comm]
  have hstep : ∀ j, E j + ε ≤ E (j + 1) := fun j =>
    hd.chain g hε (by simp only [ε]; linarith) j
  have hc : 0 ≤ c := by
    have := hd.orbitLen_add_le g k₀ k₀
    rw [← two_mul] at this
    simp only [c, a]; linarith
  -- `E` at a pair of multiples
  have hdist : ∀ i j : ℕ, i ≤ j → d (g ^ (i * k₀)) (g ^ (j * k₀)) = E (j - i) := by
    intro i j hij
    rw [hd.dist_pow_pow g (Nat.mul_le_mul_right _ hij), ← Nat.sub_mul]
  -- superadditivity of `E - c`
  have hsup : ∀ m n, (E m - c) + (E n - c) ≤ E (m + n) - c := by
    intro m n
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · simp [hE0]; linarith
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [hE0]; linarith
    obtain ⟨p, rfl⟩ : ∃ p, m = p + 1 := ⟨m - 1, by omega⟩
    have h := hd.fourPoint (g ^ (p * k₀)) (g ^ ((p + 1 + n) * k₀)) (g ^ (0 * k₀))
      (g ^ ((p + 1) * k₀))
    rw [hdist p (p + 1 + n) (by omega), hdist 0 (p + 1) (by omega),
      hd.comm (g ^ (p * k₀)) (g ^ (0 * k₀)), hdist 0 p (by omega),
      hd.comm (g ^ ((p + 1 + n) * k₀)) (g ^ ((p + 1) * k₀)), hdist (p + 1) (p + 1 + n) (by omega),
      hdist p (p + 1) (by omega), hd.comm (g ^ ((p + 1 + n) * k₀)) (g ^ (0 * k₀)),
      hdist 0 (p + 1 + n) (by omega)] at h
    simp only [Nat.sub_zero, show p + 1 + n - p = n + 1 by omega,
      show p + 1 + n - (p + 1) = n by omega, show p + 1 - p = 1 by omega] at h
    have hn1 := hstep n
    have hp1 := hstep p
    rcases le_max_iff.1 (by linarith : E (n + 1) + E (p + 1) - 2 * δ ≤
      max (E p + E n) (E 1 + E (p + 1 + n))) with h1 | h1
    · exfalso
      simp only [ε] at hn1 hp1
      linarith
    · simp only [ε, c] at hn1 ⊢
      rw [hE1] at h1
      linarith
  -- Fekete
  have hk' : (0 : ℝ) < k₀ := by exact_mod_cast hk₀
  have hlim : Tendsto (fun N : ℕ => (E N - c) / N) atTop (𝓝 (k₀ * τ)) := by
    have h1 := ((hd.tendsto_mul g hk₀).const_mul (k₀ : ℝ)).sub
      (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop : Tendsto
        (fun N : ℕ => c / (N : ℝ)) atTop (𝓝 0))
    rw [sub_zero] at h1
    refine h1.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with N hN
    have hN' : (0 : ℝ) < N := by exact_mod_cast hN
    simp only [E]
    push_cast
    field_simp
  have hEq : ∀ q : ℕ, E q ≤ q * k₀ * τ + c := by
    intro q
    rcases Nat.eq_zero_or_pos q with rfl | hq
    · simp [hE0, hc]
    · have := Real.le_of_superadd_gap (D := 0) (ℓ := fun j => E j - c) (by simpa using hsup)
        hlim (q := q) (by omega)
      have hq' : (0 : ℝ) < q := by exact_mod_cast hq
      simp only [Nat.cast_zero, add_zero] at this
      rw [div_le_iff₀ hq'] at this
      linarith
  -- the remainder
  set M := (Finset.range k₀).sup' (by simp; omega) (orbitLen d g)
  have hr : orbitLen d g (n % k₀) ≤ M :=
    Finset.le_sup' (orbitLen d g) (Finset.mem_range.2 (Nat.mod_lt n hk₀))
  have hsplit := hd.orbitLen_add_le g (n / k₀ * k₀) (n % k₀)
  rw [Nat.div_add_mod'] at hsplit
  have hq := hEq (n / k₀)
  simp only [E] at hq
  have hτ0 := hd.translationLength_nonneg g
  have hn : ((n / k₀ : ℕ) : ℝ) * k₀ ≤ n := by exact_mod_cast Nat.div_mul_le_self n k₀
  have : ((n / k₀ : ℕ) : ℝ) * k₀ * τ ≤ n * τ := mul_le_mul_of_nonneg_right hn hτ0
  linarith

omit hd in
/-- The constant of (d) is at most `D k₀ + max_{r < k₀} D r`. -/
theorem const_le {k₀ : ℕ} (h4 : orbitLen d g k₀ + 4 * δ ≤ orbitLen d g (2 * k₀)) (M : ℝ) :
    2 * orbitLen d g k₀ + 4 * δ - orbitLen d g (2 * k₀) + M ≤ orbitLen d g k₀ + M := by
  linarith

end LeftInvFourPoint

end Gromov
