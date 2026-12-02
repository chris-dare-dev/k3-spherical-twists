/-
Copyright (c) 2026 Chris Dare. All rights reserved.
Released under the MIT license.
-/
import K3Twists.Analysis.Complex.DiscRays
import K3Twists.AlgebraicGeometry.Surface.K3.GrowingShift
import K3Twists.GroupTheory.GroupAction.FillingProfile
import K3TwistsTest.CuspLatticeTests

/-!
# Off the disc of the polarization: the scope of (Fill), the growing shift, two rays

**The scope of (Fill).** The docstring of `FillingHypotheses.fill` says that beyond Picard rank one
(Fill) can fail even on K3 surfaces without `(−2)`-curves: on one with Néron–Severi lattice
`⟨2⟩ ⊕ ⟨-6⟩` the line bundles `𝒪(D)` with `D² = -4` are orthogonal to `𝒪_X`, so `T_{𝒪_X}` fixes
them, while `h(𝒪(D), G)` is unbounded. Here that sentence is checked.

* `bddAbove_hom_of_fixed`: (Fill) bounds `h(E, G)` on the test objects fixed by
  `Φ` on which the profile is bounded. So a family of fixed test objects with bounded profile and
  unbounded counts contradicts (Fill).
* On the Mukai lattice `ℤ ⊕ (⟨2⟩ ⊕ ⟨-6⟩) ⊕ ℤ`, the classes `v(𝒪(D_n)) = (1, D_n, -1)` of the Pell
  family `D_n` of `K3TwistsTest/CuspLatticeTests.lean` are orthogonal to `v(𝒪) = (1, 0, 1)`
  (`pairing_unit_line`), so the reflection in `v(𝒪)`, the action of `T_𝒪` on classes, fixes them
  (`reflect_line`); the rank, the value of the point profile on line bundles, is `1`; and
  `χ(𝒪(D_n), 𝒪(H)) = -(v(𝒪(D_n)), v(𝒪(H))) = 1 - 2a_n` is unbounded below, so
  `h(𝒪(D_n), 𝒪(H)) ≥ |χ|` is unbounded (`not_bddAbove_abs_pairing_line`).

**The growing shift.** The parameters of `AlgebraicGeometry/Surface/K3/GrowingShift.lean` at
`d = x = n₂ = 1` (so `ω'² = 1`), `τ' = i` and `k = 1`.

**Two rays.** On `Λ = ℤ²` with the two coordinate maps, the disc profiles at `z = 0` (the point
`τ = i` of each disc) are not proportional.

Built by `lake test`.
-/

namespace K3TwistsTest.OffDiscTests

open K3TwistsTest.CuspLatticeTests

/-! ### The scope of (Fill) -/

section Fill

variable {Obj Γ κ : Type*} [Group Γ] [MulAction Γ Obj] [Fintype κ]

/-- **(Fill) bounds the counts of fixed objects.** If test objects `E_n` are fixed by `Φ` and the
profile is at most `B` on them, then `h(E_n, G) ≤ 2|C|B`. -/
theorem bddAbove_hom_of_fixed (I : FillingHypotheses Obj Γ κ) {E : ℕ → Obj}
    (hT : ∀ n, I.T (E n)) (hfix : ∀ n, I.Φ⁻¹ • E n = E n) {B : ℝ} (hB : ∀ n, I.μ (E n) ≤ B) :
    BddAbove (Set.range fun n ↦ I.hom (E n) I.G) := by
  refine ⟨2 * |I.C| * B, ?_⟩
  rintro _ ⟨n, rfl⟩
  have h := I.fill (E n) (hT n)
  rw [hfix n] at h
  have hμ := I.μ_nonneg (E n)
  have hB0 : 0 ≤ B := hμ.trans (hB n)
  calc I.hom (E n) I.G ≤ I.C * (I.μ (E n) + I.μ (E n)) := h
    _ ≤ |I.C| * (I.μ (E n) + I.μ (E n)) := mul_le_mul_of_nonneg_right (le_abs_self _)
        (by positivity)
    _ ≤ |I.C| * (B + B) := by gcongr <;> exact hB n
    _ = 2 * |I.C| * B := by ring

/-- So unbounded counts on fixed test objects of bounded profile contradict (Fill). -/
theorem false_of_fixed_of_not_bddAbove (I : FillingHypotheses Obj Γ κ)
    {E : ℕ → Obj} (hT : ∀ n, I.T (E n)) (hfix : ∀ n, I.Φ⁻¹ • E n = E n) {B : ℝ}
    (hB : ∀ n, I.μ (E n) ≤ B) (hunb : ¬BddAbove (Set.range fun n ↦ I.hom (E n) I.G)) : False :=
  hunb (bddAbove_hom_of_fixed I hT hfix hB)

end Fill

/-! ### The lattice `⟨2⟩ ⊕ ⟨-6⟩` -/

/-- A Mukai vector `(r, aC + bD₀, s)` of a K3 surface with `NS = ⟨2⟩ ⊕ ⟨-6⟩`. -/
abbrev Vec := ℤ × ℤ × ℤ × ℤ

/-- The Mukai pairing `D·D' - rs' - r's`, with `D·D' = 2aa' - 6bb'`. -/
def pairing (v w : Vec) : ℤ :=
  2 * v.2.1 * w.2.1 - 6 * v.2.2.1 * w.2.2.1 - v.1 * w.2.2.2 - w.1 * v.2.2.2

/-- The reflection `x ↦ x + (v, x)v` in a root `v`, the action of the spherical twist `T` on
classes. -/
def reflect (v x : Vec) : Vec := x + pairing v x • v

/-- `v(𝒪) = (1, 0, 1)`. -/
def unit : Vec := (1, 0, 0, 1)

/-- `v(𝒪(D_n)) = (1, D_n, D_n²/2 + 1) = (1, D_n, -1)` for the Pell family. -/
def line (n : ℕ) : Vec := (1, (pell n).1, (pell n).2, -1)

/-- `v(𝒪(C)) = (1, C, 2)`, `C² = 2`. -/
def lineC : Vec := (1, 1, 0, 2)

/-- `v(𝒪(D_n))` has the square `D_n²/2 + 1` in its last coordinate: `-4/2 + 1 = -1`. -/
theorem line_last (n : ℕ) : (2 * ((pell n).1 ^ 2 - 3 * (pell n).2 ^ 2)) / 2 + 1 = -1 := by
  rw [pell_norm]
  decide

/-- **`𝒪(D_n)` is orthogonal to `𝒪`.** -/
theorem pairing_unit_line (n : ℕ) : pairing unit (line n) = 0 := by
  simp [pairing, unit, line]

/-- **So `T_𝒪` fixes its class.** -/
theorem reflect_line (n : ℕ) : reflect unit (line n) = line n := by
  rw [reflect, pairing_unit_line, zero_smul, add_zero]

/-- `(v(𝒪(D_n)), v(𝒪(C))) = 2a_n - 1`. -/
theorem pairing_line_lineC (n : ℕ) : pairing (line n) lineC = 2 * (pell n).1 - 1 := by
  simp only [pairing, line, lineC]
  ring

/-- **The counts are unbounded**: `|χ(𝒪(D_n), 𝒪(C))| = |2a_n - 1|` is not bounded. -/
theorem not_bddAbove_abs_pairing_line :
    ¬BddAbove (Set.range fun n ↦ |pairing (line n) lineC|) := by
  rintro ⟨B, hB⟩
  have hmono := pell_strictMono
  have hge : ∀ n : ℕ, (n : ℤ) ≤ (pell n).1 := fun n ↦ by
    induction n with
    | zero => exact (pell_pos 0).1.le
    | succ n ih =>
      have : (pell n).1 < (pell (n + 1)).1 := hmono (Nat.lt_succ_self n)
      push_cast
      omega
  obtain ⟨n, hn⟩ : ∃ n : ℕ, B < n := ⟨B.toNat + 1, by omega⟩
  have h1 := hB ⟨n, rfl⟩
  simp only [pairing_line_lineC] at h1
  have := hge n
  have hpos := (pell_pos n).1
  rw [abs_of_pos (by omega)] at h1
  omega

/-! ### The growing shift -/

open AlgebraicGeometry.K3 GrowingShift Complex in
/-- At `d = x = n₂ = 1`, `τ' = i`, `k = 1`: `P^γ = 1/(2i)`. -/
example : PicardRankOne.cuspP 1 (a 1 1 1 1 I) (1 * 1) (I * w 1 1 1 1 I) +
    ((1 ^ 2 * 1 / 2 : ℝ) : ℂ) = 1 * w₂ 1 1 1 / (2 * I) :=
  cuspP_add_q_eq 1 1 1 I one_ne_zero (by norm_num [a, w₂]) (by simp)

open AlgebraicGeometry.K3 GrowingShift Complex in
/-- `|1 + zi| = 1` for no real `z ≠ 0`, and `|1 + yτ'|`, `|1 + 2yτ'|` are never both `1`. -/
example {y : ℝ} (hy : y ≠ 0) :
    ¬(‖1 + (y : ℂ) * I‖ = 1 ∧ ‖1 + ((2 * y : ℝ) : ℂ) * I‖ = 1) :=
  not_norm_one_add_mul_eq_one_and I_ne_zero hy

/-! ### Two rays -/

open Complex in
/-- On `ℤ²` with the coordinate maps, the points `z = 0` of the two discs are not proportional. -/
example : ¬∃ lam : ℝ, 0 < lam ∧ ∀ D : ℤ × ℤ,
    lineDiscProfile 1 ((Int.castAddHom ℝ).comp (AddMonoidHom.fst ℤ ℤ)) 0 D =
      lam * lineDiscProfile 1 ((Int.castAddHom ℝ).comp (AddMonoidHom.snd ℤ ℤ)) 0 D := by
  rw [lineDiscProfile_eq_smul_iff one_ne_zero one_ne_zero]
  · norm_num
  · intro h
    have := DFunLike.congr_fun h (1, 0)
    simp at this
  · intro c h
    have := DFunLike.congr_fun h (0, 1)
    simp at this

end K3TwistsTest.OffDiscTests
