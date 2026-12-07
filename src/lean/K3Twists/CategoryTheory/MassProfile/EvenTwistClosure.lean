/-
Copyright (c) 2026 Chris Dare. All rights reserved.
Released under the MIT license.
-/
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Uniform convergence of mass ratios on iterated even twists of a finite family

Let `p_n → p` pointwise be normalized masses of spherical objects (for instance `p_n = p_{x_n}`
and `p = p_q` for points of a stability manifold), and `𝓕` a finite set of spherical objects. Let
`𝓕⁺` be the smallest set containing `𝓕` and containing `T_A^{2k} U` whenever `A ∈ 𝓕⁺`, `U ∈ 𝓕`
and `k ∈ ℤ` (`EvenTwistClosure`). Then `p_n / p → 1` uniformly on `𝓕⁺`
(`EvenTwistClosure.tendstoUniformlyOn_div`).

The inputs, as hypotheses:

* the signed twist estimate `|p(T_A^{2k} U) - t p(A)| ≤ p(U)` with `t = 2|k| h̄_A(U)`, for each
  `p_n` and for `p`, where `h̄_A(U) ∈ ℕ` is the reduced Hom count;
* `T_A^{2k} U` is `U` (up to shift) when `t = 0`;
* positivity of `p` and finiteness: finitely many objects of `𝓕⁺` have `p ≤ R`, for every `R`
  (on a K3 surface, finitely many spherical objects of bounded mass up to shift).

The proof: let `c` bound `p_n(U) + p(U)` on `𝓕`, `e = |p_n - p|` and `g = (e + c)/(p - c)`. A
step with `t ≥ 2` from `A` with `p(A) > c` does not increase `g`. Above a threshold `R`, every
object of `𝓕⁺` is reached from one obtained in one step from an object below `R`, of which there
are finitely many, so `e / p ≤ g ≤ 4η + 4c/R` where `η` bounds `e / p` below `R`.
-/

open Filter Topology Set

namespace EvenTwistClosure

variable {Obj : Type*}

/-- The smallest set containing `𝓕` and containing `twist A k U` for `A` in it and `U ∈ 𝓕`. -/
inductive Mem (𝓕 : Set Obj) (twist : Obj → ℤ → Obj → Obj) : Obj → Prop
  /-- The family itself. -/
  | base {U : Obj} : U ∈ 𝓕 → Mem 𝓕 twist U
  /-- An even twist of a member of the family by a member of the closure. -/
  | step {A U : Obj} (k : ℤ) : Mem 𝓕 twist A → U ∈ 𝓕 → Mem 𝓕 twist (twist A k U)

/-- One step does not increase `g = (e + c) / (p - c)`. -/
theorem step_le {t eA eB pA pB c : ℝ} (ht : 2 ≤ t) (hc : 0 < c) (hA : c < pA) (heA : 0 ≤ eA)
    (he : eB ≤ t * eA + c) (hp : t * pA - c ≤ pB) :
    (eB + c) / (pB - c) ≤ (eA + c) / (pA - c) := by
  have h1 : eB + c ≤ t * (eA + c) := by nlinarith
  have h2 : t * (pA - c) ≤ pB - c := by nlinarith
  have hpA : 0 < pA - c := by linarith
  rw [div_le_div_iff₀ (by nlinarith) hpA]
  calc (eB + c) * (pA - c) ≤ t * (eA + c) * (pA - c) := by gcongr
    _ = (eA + c) * (t * (pA - c)) := by ring
    _ ≤ (eA + c) * (pB - c) := by gcongr

/-- The bound at a gate: one step from an object `A` with `e(A) ≤ η p(A)` to an object above
`R ≥ 2c`. -/
theorem gate_le {t eA eB pA pB c η R : ℝ} (ht : 0 ≤ t) (hc : 0 < c) (hη : 0 ≤ η)
    (hpA : 0 < pA) (heA : eA ≤ η * pA) (he : eB ≤ t * eA + c) (hp : t * pA - c ≤ pB)
    (hR : 2 * c ≤ R) (hB : R < pB) :
    (eB + c) / (pB - c) ≤ 4 * η + 4 * c / R := by
  have hR0 : 0 < R := by linarith
  have hD : 0 < pB - c := by linarith
  rw [div_le_iff₀ hD]
  set X := t * pA
  have hX : 0 ≤ X := mul_nonneg ht hpA.le
  have heB : eB + c ≤ η * X + 2 * c := by
    have : t * eA ≤ η * X := by
      calc t * eA ≤ t * (η * pA) := mul_le_mul_of_nonneg_left heA ht
        _ = η * X := by ring
    linarith
  have hG : 0 ≤ 4 * η + 4 * c / R := by positivity
  rcases le_or_gt X (2 * R) with hXR | hXR
  · have : R / 2 ≤ pB - c := by linarith
    calc eB + c ≤ η * X + 2 * c := heB
      _ ≤ (4 * η + 4 * c / R) * (R / 2) := by
          rw [add_mul, div_mul_eq_mul_div, mul_div_assoc]
          field_simp
          nlinarith
      _ ≤ (4 * η + 4 * c / R) * (pB - c) := mul_le_mul_of_nonneg_left this hG
  · have : X / 2 ≤ pB - c := by linarith
    have hcX : 2 * c ≤ 2 * c * X / R / 2 := by
      rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 2), le_div_iff₀ hR0]
      nlinarith
    calc eB + c ≤ η * X + 2 * c := heB
      _ ≤ (4 * η + 4 * c / R) * (X / 2) := by
          have : (4 * η + 4 * c / R) * (X / 2) = 2 * η * X + 2 * c * X / R := by ring
          rw [this]
          have : 2 * c ≤ 2 * c * X / R := by
            rw [le_div_iff₀ hR0]; nlinarith
          nlinarith
      _ ≤ (4 * η + 4 * c / R) * (pB - c) := mul_le_mul_of_nonneg_left this hG

theorem div_le_g {e p c : ℝ} (hc : 0 < c) (he : 0 ≤ e) (hp : c < p) :
    e / p ≤ (e + c) / (p - c) := by
  have hp0 : 0 < p := by linarith
  rw [div_le_div_iff₀ hp0 (by linarith)]
  nlinarith

/-- **Iterated even twists of a finite family.** If `p_n → p` pointwise, the signed twist
estimate holds for every `p_n` and for `p`, `p > 0` on `𝓕⁺` and finitely many objects of `𝓕⁺`
have `p ≤ R` for each `R`, then `p_n / p → 1` uniformly on `𝓕⁺`. -/
theorem tendstoUniformlyOn_div {𝓕 : Set Obj} (h𝓕 : 𝓕.Finite) {twist : Obj → ℤ → Obj → Obj}
    {hbar : Obj → Obj → ℕ} {pn : ℕ → Obj → ℝ} {p : Obj → ℝ}
    (hpn : ∀ n A, 0 ≤ pn n A) (hp : ∀ A, Mem 𝓕 twist A → 0 < p A)
    (hconv : ∀ A, Tendsto (fun n => pn n A) atTop (𝓝 (p A)))
    (hest : ∀ A U k, |p (twist A k U) - (2 * k.natAbs * hbar A U : ℕ) * p A| ≤ p U)
    (hestn : ∀ n A U k,
      |pn n (twist A k U) - (2 * k.natAbs * hbar A U : ℕ) * pn n A| ≤ pn n U)
    (hzero : ∀ A U k, 2 * k.natAbs * hbar A U = 0 → twist A k U = U)
    (hfin : ∀ R, {A | Mem 𝓕 twist A ∧ p A ≤ R}.Finite) :
    TendstoUniformlyOn (fun n A => pn n A / p A) (fun _ => 1) atTop {A | Mem 𝓕 twist A} := by
  -- a bound `c` for `p_n(U) + p(U)` on `𝓕`
  obtain ⟨c, hc0, hc⟩ : ∃ c : ℝ, 0 < c ∧ ∀ n, ∀ U ∈ 𝓕, pn n U + p U ≤ c := by
    have hb : ∀ U ∈ 𝓕, ∃ b, ∀ n, pn n U + p U ≤ b := fun U _ => by
      obtain ⟨b, hb⟩ := ((hconv U).add tendsto_const_nhds).bddAbove_range
      exact ⟨b, fun n => hb (mem_range_self n)⟩
    choose! b hb using hb
    obtain ⟨B, hB⟩ := Set.Finite.bddAbove (Set.Finite.image b h𝓕)
    refine ⟨max B 0 + 1, by positivity, fun n U hU => ?_⟩
    have := hB (mem_image_of_mem b hU)
    linarith [hb U hU n, le_max_left B 0]
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  -- the threshold `R` and the tolerance `η` below it
  set R := max (2 * c) (8 * c / ε)
  have hR2 : 2 * c ≤ R := le_max_left _ _
  have hRε : 4 * c / R ≤ ε / 2 := by
    have hR0 : 0 < R := by linarith
    rw [div_le_iff₀ hR0]
    have : 8 * c / ε ≤ R := le_max_right _ _
    rw [div_le_iff₀ hε] at this
    nlinarith
  set η := ε / 16
  have hη : 0 < η := by positivity
  have hlow : ∀ᶠ n in atTop, ∀ A ∈ {A | Mem 𝓕 twist A ∧ p A ≤ R}, |pn n A - p A| ≤ η * p A := by
    refine (hfin R).eventually_all.2 fun A hA => ?_
    have hpos : 0 < η * p A := mul_pos hη (hp A hA.1)
    exact (Metric.tendsto_nhds.1 (hconv A) _ hpos).mono fun n hn => by
      rw [Real.dist_eq] at hn; exact hn.le
  filter_upwards [hlow] with n hn
  intro B hB
  have hpB := hp B hB
  rw [Real.dist_eq, show (1 : ℝ) - pn n B / p B = -((pn n B - p B) / p B) by
    field_simp; ring, abs_neg, abs_div, abs_of_pos hpB]
  set e : Obj → ℝ := fun A => |pn n A - p A|
  -- the step estimates
  have hstep : ∀ A U k, U ∈ 𝓕 →
      e (twist A k U) ≤ ((2 * k.natAbs * hbar A U : ℕ) : ℝ) * e A + c ∧
        ((2 * k.natAbs * hbar A U : ℕ) : ℝ) * p A - c ≤ p (twist A k U) := by
    intro A U k hU
    set t : ℝ := ((2 * k.natAbs * hbar A U : ℕ) : ℝ)
    have h1 := hest A U k
    have h2 := hestn n A U k
    have ht : 0 ≤ t := Nat.cast_nonneg _
    have hcU := hc n U hU
    have hpnU := hpn n U
    constructor
    · have h3 : |t * (pn n A - p A)| ≤ t * e A := by
        rw [abs_mul, abs_of_nonneg ht]
      rw [abs_le] at h1 h2 h3
      show |pn n (twist A k U) - p (twist A k U)| ≤ t * e A + c
      rw [abs_le]
      constructor <;> nlinarith
    · rw [abs_le] at h1; linarith
  have hbelow : ∀ U ∈ 𝓕, p U < R := fun U hU => by
    have := hc n U hU; have := hpn n U; linarith
  have key : ∀ B, Mem 𝓕 twist B → R < p B → (e B + c) / (p B - c) ≤ 4 * η + 4 * c / R := by
    intro B hB
    induction hB with
    | base hU => intro h; exact absurd h (not_lt.2 (hbelow _ hU).le)
    | @step A U k hA hU ih =>
      intro hBR
      by_cases ht0 : 2 * k.natAbs * hbar A U = 0
      · rw [hzero A U k ht0] at hBR; exact absurd hBR (not_lt.2 (hbelow U hU).le)
      have ht2 : (2 : ℝ) ≤ ((2 * k.natAbs * hbar A U : ℕ) : ℝ) := by
        have : 2 ≤ 2 * k.natAbs * hbar A U := by
          rw [mul_assoc]
          have : k.natAbs * hbar A U ≠ 0 := by rw [mul_assoc] at ht0; omega
          omega
        exact_mod_cast this
      obtain ⟨he, hpp⟩ := hstep A U k hU
      by_cases hAR : R < p A
      · exact (step_le ht2 hc0 (by linarith) (abs_nonneg _) he hpp).trans (ih hAR)
      · exact gate_le (Nat.cast_nonneg _) hc0 hη.le (hp A hA) (hn A ⟨hA, not_lt.1 hAR⟩) he hpp
          hR2 hBR
  change e B / p B < ε
  by_cases hBR : R < p B
  · calc e B / p B ≤ (e B + c) / (p B - c) := div_le_g hc0 (abs_nonneg _) (by linarith)
      _ ≤ 4 * η + 4 * c / R := key B hB hBR
      _ < ε := by simp only [η]; linarith
  · have := hn B ⟨hB, not_lt.1 hBR⟩
    calc e B / p B ≤ η := by rw [div_le_iff₀ hpB]; exact this
      _ < ε := by simp only [η]; linarith

end EvenTwistClosure
