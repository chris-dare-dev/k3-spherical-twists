/-
Copyright (c) 2026 Chris Dare. All rights reserved.
Released under the MIT license.
-/
import K3Twists.CategoryTheory.Triangulated.StabilityCondition.Mass.TwistLadder
import Mathlib.CategoryTheory.Linear.Basic

/-!
# The Ext groups read from two twist ladders

Let `A` be spherical, semistable for `σ` of phase `α`, and `E` an object. For `e ≥ 1` the cone of
`E → T_A^e E` is a sum of ladders (`TwistLadderHypotheses`): for each Ext degree `p`,
`h_p = dim Hom(A, E⟦p⟧)` ladders of `e` cells `A[1 - p], A[-p], …, A[2 - p - e]`, of phases
`α + 1 - p - j`, `j < e`. This file reads the Ext groups of `A` and `E` off the HN towers of two
consecutive twist powers.

## The part below a cut

`TwistLadderHypotheses.mass_of_leProp`: if `E` has phases above `t`, then for every `s ≤ t` the
part of `F = T_A^e E` of phases at most `s` has the mass of the cells of the ladders at or below
`s`, `a ∑_c (e - min{e, ⌈ψ_c - s⌉₊})`. The proof is the octahedral axiom on `F → cone → Y_cone`:
the fibre of the composite is an extension of `E` by the part of the cone above `s`, so it lies
above `s`, and the third term `Y_cone` is the part of `F` at or below `s`.

So below `t` the HN tower of `F` is the ladder sum below `t`: in mass form, the HN factor of `F`
of phase `α + r'` (`r' ∈ ℤ`, `α + r' ≤ t`) has mass `a` times the number of cells of that phase.
That the factor is the power `A[r']^{⊕ m}` is not stated; the mass records `m` when `a > 0`.

## The count in each degree

`TwistLadderExtHypotheses` adds to a twist ladder the link between top phases and Ext degrees:
the ladder `c` has top phase `α + 1 - p_c` with `p_c ∈ ℤ`, and exactly `dim Hom(A, E⟦p⟧)` ladders
have `p_c = p`. Then the cells of phase in `(α - r, α + 1 - r]` number
`∑_{j < e} dim Hom(A, E⟦r - j⟧)` (`TwistLadderExtHypotheses.lowCells_sub`), and:

* **The two-ladder reading, mass form** (`TwistLadderExtHypotheses.finrank_eq_mass_sub`): for the
  powers `N` and `N + 1`, with cells of one mass `a`, and `α + 1 - i - N ≤ t` where `E` has phases
  above `t`, the HN factors of phase `α + 1 - i - N` of `T_A^{N+1} E` and `T_A^N E` differ in mass
  by `a · dim Hom(A, E⟦i⟧)`. In the count of copies of `A[1 - i - N]` this is
  `m_{N+1}(1 - i - N) - m_N(1 - i - N) = dim Ext^i(A, E)`.
* the ungraded form: the number of ladders is `∑_p dim Hom(A, E⟦p⟧)`, so each further twist adds
  that many cells (`TwistLadderExtHypotheses.card_eq_sum_finrank`).

## Sources and status

The shape of the cone is the field `TwistLadderHypotheses.iso`, with its sources there. The link
between top phases and Ext degrees, `TwistLadderExtHypotheses.card_eq`, is the content of that
shape: published under two hypotheses on `E` (Bapat–Deopurkar–Licata, arXiv:2011.07908,
Lemma 4.11); for every `E` with no nonzero direct summand in the thick subcategory of `A` it has no
published proof and no human review. The cut and the count are theorems. Mathlib has no twist
functors, so `TwistLadderExtHypotheses` has no instance from real objects; the missing input is
the 2-Calabi–Yau category of a K3 surface with its spherical twists. A consistency model is the
empty ladder of an object with no Ext from `A` (`K3TwistsTest/TwistLadderExtModel.lean`).

## Tags

stability condition, spherical twist, ladder, Ext groups, octahedral axiom
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated Module

universe w u v u'

namespace CategoryTheory.Triangulated

variable {C : Type u} [Category.{v} C] [HasZeroObject C] [HasShift C ℤ]
  [Preadditive C] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]

namespace PreStabilityCondition.WithClassMap

variable {Λ : Type u'} [AddCommGroup Λ] {v : K₀ C →+ Λ} {σ : WithClassMap C v}

namespace LadderFamily

variable (T : σ.LadderFamily)

/-- The number of cells of phase at most `s`: the cell `j` of the ladder `c` has phase
`ψ c - j`, which is at most `s` exactly when `j ≥ ψ c - s`. -/
def lowCells (s : ℝ) : ℕ :=
  ∑ c, (T.k - min T.k ⌈T.ψ c - s⌉₊)

end LadderFamily

variable [IsTriangulated C]

namespace TwistLadderHypotheses

variable {E F : C} {f : E ⟶ F} (T : σ.TwistLadderHypotheses f)

/-- **The part of a twist power below a cut.** If `E` has phases above `t` and `s ≤ t`, then for
every truncation `X → F → Y` at `s` (`X` of phases above `s`, `Y` of phases at most `s`) the part
`Y` has the mass of the cells at or below `s`: `m(Y) = a ∑_c (k - min{k, ⌈ψ_c - s⌉₊})`. -/
theorem mass_of_leProp {t s : ℝ} (hs : s ≤ t) (hE : σ.slicing.gtProp C t E) {X Y : C}
    {i : X ⟶ F} {p : F ⟶ Y} {q : Y ⟶ X⟦(1 : ℤ)⟧} (hT : Triangle.mk i p q ∈ distTriang C)
    (hX : σ.slicing.gtProp C s X) (hY : σ.slicing.leProp C s Y) :
    σ.mass Y = T.a * T.lowCells s := by
  obtain ⟨Xc, Yc, ic, pc, qc, hTc, hXc, hYc, hmXc⟩ := T.exists_split_cone s
  -- the part of the cone at or below `s`
  have hmYc : σ.mass Yc = T.a * T.lowCells s := by
    have hadd := σ.mass_eq_add_of_geProp_leProp hTc (σ.slicing.geProp_of_gtProp C _ hXc) hYc
    rw [T.mass_cone, hmXc] at hadd
    have hle : ∀ c, min T.k ⌈T.ψ c - s⌉₊ ≤ T.k := fun c ↦ min_le_left _ _
    have hsum : (T.lowCells s : ℝ) = T.N * T.k - (∑ c, min T.k ⌈T.ψ c - s⌉₊ : ℕ) := by
      simp only [LadderFamily.lowCells, Nat.cast_sum, Nat.cast_sub (hle _), Finset.sum_sub_distrib,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [hsum]
    linarith
  -- the octahedral axiom on `F → cone → Yc`
  have h₁₂ : Triangle.mk T.g T.h (-f⟦(1 : ℤ)⟧') ∈ distTriang C := rot_of_distTriang _ T.dist
  have h₂₃ : Triangle.mk pc qc (-ic⟦(1 : ℤ)⟧') ∈ distTriang C := rot_of_distTriang _ hTc
  obtain ⟨Z, w₁, w₂, h₁₃⟩ := distinguished_cocone_triangle (T.g ≫ pc)
  let O := Triangulated.someOctahedron rfl h₁₂ h₂₃ h₁₃
  have hZ : σ.slicing.gtProp C (s + 1) Z := by
    refine σ.slicing.gtProp_ext₂ O.mem ?_ ?_
    · exact σ.slicing.gtProp_anti C (by push_cast; linarith) _ (σ.slicing.gtProp_shift C t E 1 hE)
    · exact σ.slicing.gtProp_shift C s Xc 1 hXc
  have hZ' : σ.slicing.gtProp C s (Z⟦(-1 : ℤ)⟧) := by
    have := σ.slicing.gtProp_shift C (s + 1) Z (-1) hZ
    rwa [show s + 1 + ((-1 : ℤ) : ℝ) = s by push_cast; ring] at this
  have hinv := inv_rot_of_distTriang _ h₁₃
  -- both truncations of `F` at `s` have the same part above `s`, hence the same part below
  obtain ⟨FH⟩ := σ.slicing.hn_exists F
  have hm₁ := σ.mass_eq_sum_ite_of_gtProp_leProp hT hX hY FH
  have hm₂ : σ.mass (Z⟦(-1 : ℤ)⟧) = _ := σ.mass_eq_sum_ite_of_gtProp_leProp hinv hZ' hYc FH
  have ha₁ := σ.mass_eq_add_of_geProp_leProp hT (σ.slicing.geProp_of_gtProp C _ hX) hY
  have ha₂ : σ.mass F = σ.mass (Z⟦(-1 : ℤ)⟧) + σ.mass Yc :=
    σ.mass_eq_add_of_geProp_leProp hinv (σ.slicing.geProp_of_gtProp C _ hZ') hYc
  rw [← hmYc]
  linarith

end TwistLadderHypotheses

/-! ### The link between top phases and Ext degrees -/

variable (σ) (K : Type w) [Field K] [Linear K C]

/-- **A twist ladder with its Ext degrees.** A twist ladder `E → F` (for `F = T_A^e E`) whose
ladder `c` starts at the phase `α + 1 - p_c`, `p_c ∈ ℤ`, with exactly `dim Hom(A, E⟦p⟧)` ladders
starting in degree `p`. -/
structure TwistLadderExtHypotheses (A : C) (α : ℝ) {E F : C} (f : E ⟶ F)
    extends σ.TwistLadderHypotheses f where
  /-- The Ext degree of each ladder. -/
  deg : Fin N → ℤ
  /-- The ladder of degree `p` starts at the phase `α + 1 - p`, the phase of `A[1 - p]`. -/
  ψ_eq : ∀ c, ψ c = α + 1 - deg c
  /-- **The ladders count the Ext groups**: exactly `dim Hom(A, E⟦p⟧)` ladders have degree `p`.

  For a spherical object `A`, semistable of phase `α`, this is the shape of the cone of
  `E → T_A^e E` (see `TwistLadderHypotheses.iso`): one ladder for each basis vector of
  `Ext^p(A, E)`, of top cell `A[1 - p]`. It is published under two hypotheses on `E`, that no shift
  of `A` is a direct summand of `E` and that `E` has no endomorphisms of negative degree
  (Bapat–Deopurkar–Licata, arXiv:2011.07908, Lemma 4.11). **For every `E` with no nonzero direct
  summand in the thick subcategory of `A` (for instance a spherical object that is not a shift of
  `A`), this statement has no published proof and no human review.** -/
  card_eq : ∀ p : ℤ, (Finset.univ.filter fun c ↦ deg c = p).card = finrank K (A ⟶ E⟦p⟧)

namespace TwistLadderExtHypotheses

variable {σ} {K} {A : C} {α : ℝ} {E F : C} {f : E ⟶ F} (T : TwistLadderExtHypotheses σ K A α f)

omit [IsTriangulated C] in
/-- The number of ladders is the total dimension `∑_p dim Hom(A, E⟦p⟧)` over the degrees that
occur, so each further twist adds that many cells. -/
theorem card_eq_sum_finrank :
    T.N = ∑ p ∈ Finset.univ.image T.deg, finrank K (A ⟶ E⟦p⟧) := by
  have h := Finset.card_eq_sum_card_image T.deg (Finset.univ : Finset (Fin T.N))
  rw [Finset.card_univ, Fintype.card_fin] at h
  exact h.trans (Finset.sum_congr rfl fun p _ ↦ T.card_eq p)

omit [IsTriangulated C] in
/-- The cells of the ladder `c` of phase in `(α - r, α + 1 - r]`: one if `0 ≤ r - p_c < k`, none
otherwise. -/
private theorem cell_sub (r : ℤ) (c : Fin T.N) :
    ((T.k - min T.k ⌈T.ψ c - (α + 1 - r)⌉₊ : ℕ) : ℤ) - (T.k - min T.k ⌈T.ψ c - (α - r)⌉₊ : ℕ) =
      if 0 ≤ r - T.deg c ∧ r - T.deg c < T.k then 1 else 0 := by
  have h₁ : T.ψ c - (α + 1 - r) = ((r - T.deg c : ℤ) : ℝ) := by rw [T.ψ_eq]; push_cast; ring
  have h₂ : T.ψ c - (α - r) = ((r - T.deg c + 1 : ℤ) : ℝ) := by rw [T.ψ_eq]; push_cast; ring
  rw [h₁, h₂, Nat.ceil_intCast, Nat.ceil_intCast]
  push_cast [min_le_left]
  split_ifs with h
  · obtain ⟨h0, hk⟩ := h
    have e₁ : (r - T.deg c).toNat = r - T.deg c := Int.toNat_of_nonneg h0
    have e₂ : (r - T.deg c + 1).toNat = r - T.deg c + 1 := Int.toNat_of_nonneg (by lia)
    lia
  · rcases not_and_or.1 h with h0 | hk
    · have e₁ : (r - T.deg c).toNat = 0 := Int.toNat_of_nonpos (by lia)
      have e₂ : (r - T.deg c + 1).toNat = 0 := Int.toNat_of_nonpos (by lia)
      simp [e₁, e₂]
    · have e₁ : (r - T.deg c).toNat = r - T.deg c := Int.toNat_of_nonneg (by lia)
      have e₂ : (r - T.deg c + 1).toNat = r - T.deg c + 1 := Int.toNat_of_nonneg (by lia)
      lia

omit [IsTriangulated C] in
/-- **The cells of phase in `(α - r, α + 1 - r]`** number `∑_{j < k} dim Hom(A, E⟦r - j⟧)`: the
ladder of degree `p` has its cell `j` at phase `α + 1 - p - j`, which lies there exactly when
`p = r - j`. -/
theorem lowCells_sub (r : ℤ) :
    (T.lowCells (α + 1 - r) : ℤ) - T.lowCells (α - r) =
      ∑ j ∈ Finset.range T.k, (finrank K (A ⟶ E⟦r - j⟧) : ℤ) := by
  simp only [LadderFamily.lowCells, Nat.cast_sum, ← Finset.sum_sub_distrib, T.cell_sub]
  simp_rw [← T.card_eq, Finset.card_filter]
  push_cast
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  rw [Finset.sum_boole]
  split_ifs with h
  · symm
    rw [Nat.cast_eq_one, Finset.card_eq_one]
    refine ⟨(r - T.deg c).toNat, Finset.ext fun j ↦ ?_⟩
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_singleton]
    constructor
    · rintro ⟨-, hj⟩
      lia
    · rintro rfl
      lia
  · symm
    rw [Nat.cast_eq_zero, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro j hj
    simp only [Finset.mem_range] at hj
    lia

end TwistLadderExtHypotheses

/-- **The Ext groups read from two twist ladders, mass form.** Let `T` and `T'` be twist
ladders of `E` with `N` and `N + 1` cells, both with their Ext degrees for `A` of phase `α`, and
cells of one mass `a`. Let `E` have phases above `t`, and `α + 1 - i - N ≤ t`. For truncations of
`F = T_A^N E` and `F' = T_A^{N+1} E` at `s = α + 1 - i - N` (parts `Y`, `Y'` at or below `s`) and
at `s - 1` (parts `W`, `W'`),

  `(m(Y') - m(W')) - (m(Y) - m(W)) = a · dim Hom(A, E⟦i⟧)`.

`m(Y) - m(W)` is the mass of the HN factor of `F` of phase `s`, `a` times the number of copies of
`A[1 - i - N]` there; so this is `m_{N+1}(1 - i - N) - m_N(1 - i - N) = dim Ext^i(A, E)`. -/
theorem TwistLadderExtHypotheses.finrank_eq_mass_sub {A : C} {α : ℝ} {E F F' : C}
    {f : E ⟶ F} {f' : E ⟶ F'} (T : TwistLadderExtHypotheses σ K A α f)
    (T' : TwistLadderExtHypotheses σ K A α f') {N : ℕ} (hN : T.k = N) (hN' : T'.k = N + 1)
    (ha : T'.a = T.a) {t : ℝ} (hE : σ.slicing.gtProp C t E) {i : ℤ} (hi : α + 1 - i - N ≤ t)
    {X Y X' Y' U W U' W' : C}
    {x : X ⟶ F} {y : F ⟶ Y} {z : Y ⟶ X⟦(1 : ℤ)⟧} (hT : Triangle.mk x y z ∈ distTriang C)
    (hX : σ.slicing.gtProp C (α + 1 - i - N) X) (hY : σ.slicing.leProp C (α + 1 - i - N) Y)
    {u : U ⟶ F} {w : F ⟶ W} {w₀ : W ⟶ U⟦(1 : ℤ)⟧} (hU : Triangle.mk u w w₀ ∈ distTriang C)
    (hUs : σ.slicing.gtProp C (α - i - N) U) (hW : σ.slicing.leProp C (α - i - N) W)
    {x' : X' ⟶ F'} {y' : F' ⟶ Y'} {z' : Y' ⟶ X'⟦(1 : ℤ)⟧}
    (hT' : Triangle.mk x' y' z' ∈ distTriang C)
    (hX' : σ.slicing.gtProp C (α + 1 - i - N) X') (hY' : σ.slicing.leProp C (α + 1 - i - N) Y')
    {u' : U' ⟶ F'} {w' : F' ⟶ W'} {w₀' : W' ⟶ U'⟦(1 : ℤ)⟧}
    (hU' : Triangle.mk u' w' w₀' ∈ distTriang C)
    (hUs' : σ.slicing.gtProp C (α - i - N) U') (hW' : σ.slicing.leProp C (α - i - N) W') :
    (σ.mass Y' - σ.mass W') - (σ.mass Y - σ.mass W) = T.a * finrank K (A ⟶ E⟦i⟧) := by
  have e₁ : α + 1 - i - N = α + 1 - ((i + N : ℤ) : ℝ) := by push_cast; ring
  have e₂ : α - i - N = α - ((i + N : ℤ) : ℝ) := by push_cast; ring
  rw [T.mass_of_leProp hi hE hT hX hY, T.mass_of_leProp (by linarith) hE hU hUs hW,
    T'.mass_of_leProp hi hE hT' hX' hY', T'.mass_of_leProp (by linarith) hE hU' hUs' hW', ha,
    e₁, e₂]
  have h := T.lowCells_sub (i + N)
  have h' := T'.lowCells_sub (i + N)
  rw [hN] at h
  rw [hN', Finset.sum_range_succ, show i + (N : ℤ) - (N : ℕ) = i by ring] at h'
  have hZ : ((T'.lowCells (α + 1 - ((i + N : ℤ) : ℝ)) : ℤ) - T'.lowCells (α - ((i + N : ℤ) : ℝ)))
      - ((T.lowCells (α + 1 - ((i + N : ℤ) : ℝ)) : ℤ) - T.lowCells (α - ((i + N : ℤ) : ℝ))) =
      finrank K (A ⟶ E⟦i⟧) := by
    rw [h', h]
    ring
  have h₁ : ((T'.lowCells (α + 1 - ((i + N : ℤ) : ℝ)) : ℝ) - T'.lowCells (α - ((i + N : ℤ) : ℝ)))
      - ((T.lowCells (α + 1 - ((i + N : ℤ) : ℝ)) : ℝ) - T.lowCells (α - ((i + N : ℤ) : ℝ))) =
      finrank K (A ⟶ E⟦i⟧) := by
    exact_mod_cast hZ
  rw [← h₁]
  ring

end PreStabilityCondition.WithClassMap

end CategoryTheory.Triangulated
