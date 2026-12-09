/-
Copyright (c) 2026 Chris Dare. All rights reserved.
Released under the MIT license.
-/
import K3Twists.RepresentationTheory.Quiver.Preprojective.Kronecker
import K3Twists.RepresentationTheory.Quiver.Preprojective.TwoVertexWall

/-!
# The two sides of a wall with an isotropic factor, in the formal wall model

Let a spherical object `S` and a semirigid object `U` be stable of one phase at a wall, and let
`𝒜` be the abelian category of semistable objects of that phase. Under the formal wall model
(`Quiver.Preprojective.FormalWallHypotheses`, the assumption that stands for the article's
Theorem 14.2) for the half `Ext`-quiver `wallArrow ι L` (vertex `false` for `S`, vertex `true` for
`U`, `|ι| = g` arrows from `S` to `U` and loops `L` at `U`), every wall object `E` comes with a
model, a nilpotent preprojective representation `M`, and an order isomorphism from the subobjects
of `E` to the subrepresentations of `M` that carries multiplicities to dimension vectors.

This file reads the article's Propositions 14.13 and 14.14 for a wall object `E` in which `U`
occurs once, so that the model carries a line at the vertex `U`. In the model, put

* `DoubledRep.pointWallSpan`: the subrepresentation `(∑_a im B_a, V_U)`, the smallest one
  containing the line at `U`;
* `DoubledRep.pointWallKer`: the subrepresentation `(⋂_a ker A_a, 0)`, the largest one meeting the
  line at `U` in zero (`le_pointWallKer`, `pointWallSpan_le`).

Their images `FormalWallHypotheses.spanSub` and `FormalWallHypotheses.kerSub` in the subobject
lattice of `E` give the Harder–Narasimhan filtrations of `E` on the two sides of the wall:

* `FormalWallHypotheses.isStable_bot_spanSub`: on the side where `U` has the larger phase
  (`0 < cross Z(S) Z(U)`), `[0, spanSub]` is stable; `isSemistable_spanSub_top`: `[spanSub, E]` is
  semistable (a sum of copies of `S`), of smaller phase (`phase_spanSub_top_lt`);
  `hnUHigher` is the HN filtration `0 ⊂ spanSub ⊂ E` (just `0 ⊂ E` when `spanSub = E`);
* `FormalWallHypotheses.isStable_kerSub_top`, `isSemistable_bot_kerSub`, `phase_kerSub_top_lt`,
  `hnSHigher`: the same on the side where `S` has the larger phase, with `0 ⊂ kerSub ⊂ E`.

In the two cases of Proposition 14.13 this is the table of Proposition 14.14. For
`E = S^{⊕k} ⊕ T_S(U)` every `B_a` vanishes, so `spanSub` has multiplicities `(0, 1)`
(`dimVec_pointWallSpan_of_B_eq_zero`): the factors are `U, S^{⊕p}` where `U` is higher and
`S^{⊕k}, T_S(U)` where `S` is higher. For `E = S^{⊕k} ⊕ T_S^{-1}(U)` every `A_a` vanishes, so
`kerSub` has multiplicities `(p, 0)` (`dimVec_pointWallKer_of_A_eq_zero`): the factors are
`S^{⊕p}, U` where `S` is higher and `T_S^{-1}(U), S^{⊕k}` where `U` is higher.

`FormalWallHypotheses.twoExtensions` is Proposition 14.13 for the models: when the model of `E`
has dimension vector `(p, 1)` with `p > 0`, one loop at `U` and `e = 2`, either every `B_a` vanishes
and the `A_a` are linearly independent, or every `A_a` vanishes and the `B_a y` are linearly
independent for a spanning vector `y` of the line at `U`. It transports
`DoubledRep.twoExtensions_of_selfExtDim_eq_two` along an isomorphism of the model with one on
`kroneckerSpace (V S) k` (`DoubledRep.lineRep`).

## Inputs

The formal wall model is a hypothesis, the article's Theorem 14.2. The comparison of the
multiplicity `e = dim Ext¹(E, E)` of the article with `selfExtDim` of the model is not part of
`FormalWallHypotheses`; `twoExtensions` takes `e = 2` for the model.

## Tags

wall, spherical object, semirigid object, universal extension, Harder–Narasimhan filtration
-/

noncomputable section

universe u

open CategoryTheory Module

namespace Quiver.Preprojective

variable {k ι L : Type u} [Field k]

namespace DoubledRep

variable {V : Bool → Type u} [∀ i, AddCommGroup (V i)] [∀ i, Module k (V i)]
  (M : DoubledRep k (wallArrow ι L) V)

/-! ### Two subrepresentations of a model with a line at `U` -/

/-- The subrepresentation `(∑_a im B_a, V_U)`: the smallest one containing the vertex space at
`U` (`pointWallSpan_le`). -/
def pointWallSpan : M.subreps :=
  ⟨fun
    | false => ⨆ a : ι, LinearMap.range (M.B (i := false) (j := true) a)
    | true => ⊤, by
    intro i j a
    match i, j, a with
    | false, true, a => exact ⟨fun _ _ ↦ Submodule.mem_top,
        fun y _ ↦ (le_iSup (fun a ↦ LinearMap.range (M.B (i := false) (j := true) a)) a)
          (LinearMap.mem_range_self _ y)⟩
    | true, true, _ => exact ⟨fun _ _ ↦ Submodule.mem_top, fun _ _ ↦ Submodule.mem_top⟩
    | false, false, a => exact PEmpty.elim a
    | true, false, a => exact PEmpty.elim a⟩

/-- The subrepresentation `(⋂_a ker A_a, 0)`: the largest one which is zero at `U`
(`le_pointWallKer`). -/
def pointWallKer : M.subreps :=
  ⟨fun
    | false => ⨅ a : ι, LinearMap.ker (M.A (i := false) (j := true) a)
    | true => ⊥, by
    intro i j a
    match i, j, a with
    | false, true, a => exact ⟨fun x hx ↦ by
        simpa using (Submodule.mem_iInf _).mp hx a, fun _ _ ↦ by simp_all⟩
    | true, true, _ => exact ⟨fun _ hy ↦ by simp_all, fun _ hy ↦ by simp_all⟩
    | false, false, a => exact PEmpty.elim a
    | true, false, a => exact PEmpty.elim a⟩

@[simp]
lemma pointWallSpan_false : (M.pointWallSpan : ∀ i, Submodule k (V i)) false =
    ⨆ a : ι, LinearMap.range (M.B (i := false) (j := true) a) :=
  rfl

@[simp]
lemma pointWallSpan_true : (M.pointWallSpan : ∀ i, Submodule k (V i)) true = ⊤ :=
  rfl

@[simp]
lemma pointWallKer_false : (M.pointWallKer : ∀ i, Submodule k (V i)) false =
    ⨅ a : ι, LinearMap.ker (M.A (i := false) (j := true) a) :=
  rfl

@[simp]
lemma pointWallKer_true : (M.pointWallKer : ∀ i, Submodule k (V i)) true = ⊥ :=
  rfl

variable {M}

/-- A subrepresentation which is zero at `U` lies in `pointWallKer`. -/
lemma le_pointWallKer {N : M.subreps} (h : (N : ∀ i, Submodule k (V i)) true = ⊥) :
    N ≤ M.pointWallKer := by
  rw [le_iff_forall]
  rintro (_ | _)
  · intro x hx
    rw [pointWallKer_false, Submodule.mem_iInf]
    intro a
    have := A_mem N (i := false) (j := true) a hx
    rw [h, Submodule.mem_bot] at this
    exact this
  · rw [h]
    exact le_rfl

/-- A subrepresentation which is everything at `U` contains `pointWallSpan`. -/
lemma pointWallSpan_le {N : M.subreps} (h : (N : ∀ i, Submodule k (V i)) true = ⊤) :
    M.pointWallSpan ≤ N := by
  rw [le_iff_forall]
  rintro (_ | _)
  · refine iSup_le fun a ↦ ?_
    rintro _ ⟨y, rfl⟩
    exact B_mem N (i := false) (j := true) a (h ▸ Submodule.mem_top)
  · rw [h]
    exact le_top

/-- With a line at `U`, a subrepresentation is zero or everything there. -/
lemma eq_bot_or_eq_top_true [FiniteDimensional k (V true)] (hV : finrank k (V true) = 1)
    (N : M.subreps) :
    (N : ∀ i, Submodule k (V i)) true = ⊥ ∨ (N : ∀ i, Submodule k (V i)) true = ⊤ := by
  have hle := Submodule.finrank_le ((N : ∀ i, Submodule k (V i)) true)
  rw [hV] at hle
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hle with h | h
  · exact Or.inl (Submodule.finrank_eq_zero.mp h)
  · exact Or.inr (Submodule.eq_top_of_finrank_eq (h.trans hV.symm))

lemma dimVec_pointWallSpan_true (hV : finrank k (V true) = 1) :
    dimVec M.pointWallSpan true = 1 := by
  rw [dimVec, pointWallSpan_true, finrank_top, hV]

lemma dimVec_pointWallKer_true : dimVec M.pointWallKer true = 0 := by
  rw [dimVec, pointWallKer_true, finrank_bot]

/-- For `T_S(U)` (every `B_a` zero), `pointWallSpan` is the line at `U`: multiplicities `(0, 1)`. -/
lemma dimVec_pointWallSpan_of_B_eq_zero (hB : ∀ a : ι, M.B (i := false) (j := true) a = 0) :
    dimVec M.pointWallSpan false = 0 := by
  have : ∀ a : ι, LinearMap.range (M.B (i := false) (j := true) a) = ⊥ := fun a ↦ by
    rw [hB a, LinearMap.range_zero]
  rw [dimVec, pointWallSpan_false, iSup_congr this, iSup_bot, finrank_bot]

/-- For `T_S^{-1}(U)` (every `A_a` zero), `pointWallKer` is everything at `S`: multiplicities
`(p, 0)`. -/
lemma dimVec_pointWallKer_of_A_eq_zero (hA : ∀ a : ι, M.A (i := false) (j := true) a = 0) :
    dimVec M.pointWallKer false = finrank k (V false) := by
  have : ∀ a : ι, LinearMap.ker (M.A (i := false) (j := true) a) = ⊤ := fun a ↦ by
    rw [hA a, LinearMap.ker_zero]
  rw [dimVec, pointWallKer_false, iInf_congr this, iInf_top, finrank_top]

/-! ### Moving the line at `U` to `k` -/

/-- The vertex equivalences `V S ≃ V S` and `V U ≃ k`. -/
def lineEquiv (e : V true ≃ₗ[k] k) : ∀ i, V i ≃ₗ[k] kroneckerSpace (V false) k i
  | false => LinearEquiv.refl k (V false)
  | true => e

variable (M) in
/-- The model transported to the vertex spaces `kroneckerSpace (V S) k` along an equivalence
`e : V U ≃ k`. -/
def lineRep (e : V true ≃ₗ[k] k) : DoubledRep k (wallArrow ι L) (kroneckerSpace (V false) k) where
  A {i j} a := (lineEquiv e j : V j →ₗ[k] _) ∘ₗ M.A a ∘ₗ ((lineEquiv e i).symm : _ →ₗ[k] V i)
  B {i j} a := (lineEquiv e i : V i →ₗ[k] _) ∘ₗ M.B a ∘ₗ ((lineEquiv e j).symm : _ →ₗ[k] V j)

variable (M) in
/-- `M` is isomorphic to `lineRep M e`. -/
def lineRepIso (e : V true ≃ₗ[k] k) : Iso M (M.lineRep e) where
  e := lineEquiv e
  comm_A a x := by simp [lineRep]
  comm_B a y := by simp [lineRep]

lemma lineRep_toKronecker_A (e : V true ≃ₗ[k] k) (a : ι) :
    (M.lineRep e).toKronecker.A a = (e : V true →ₗ[k] k) ∘ₗ M.A (i := false) (j := true) a :=
  rfl

lemma lineRep_toKronecker_B_apply (e : V true ≃ₗ[k] k) (a : ι) (t : k) :
    (M.lineRep e).toKronecker.B a t = M.B (i := false) (j := true) a (e.symm t) :=
  rfl

end DoubledRep

/-! ### The formal wall model of a wall with an isotropic factor -/

namespace FormalWallHypotheses

variable [Fintype ι] [Fintype L] {𝒜 : Type*} [Category 𝒜] [Abelian 𝒜]
  (W : FormalWallHypotheses 𝒜 k (wallArrow ι L))

/-! ### The two subobjects -/

variable {W}

/-- The subobject of `E` of the subrepresentation `pointWallSpan` of its model. -/
def spanSub (W : FormalWallHypotheses 𝒜 k (wallArrow ι L)) (E : 𝒜) (hE : W.IsWall E) :
    Subobject E :=
  (W.subobjectIso E hE).symm (W.model E hE).rep.pointWallSpan

/-- The subobject of `E` of the subrepresentation `pointWallKer` of its model. -/
def kerSub (W : FormalWallHypotheses 𝒜 k (wallArrow ι L)) (E : 𝒜) (hE : W.IsWall E) :
    Subobject E :=
  (W.subobjectIso E hE).symm (W.model E hE).rep.pointWallKer

variable {E : 𝒜} {hE : W.IsWall E}

@[simp]
lemma subobjectIso_spanSub :
    W.subobjectIso E hE (W.spanSub E hE) = (W.model E hE).rep.pointWallSpan :=
  OrderIso.apply_symm_apply _ _

@[simp]
lemma subobjectIso_kerSub :
    W.subobjectIso E hE (W.kerSub E hE) = (W.model E hE).rep.pointWallKer :=
  OrderIso.apply_symm_apply _ _

private lemma dimVec_bot' :
    DoubledRep.dimVec (W.subobjectIso E hE ⊥) = 0 := by
  rw [OrderIso.map_bot, DoubledRep.dimVec_bot]

private lemma dimVec_top' (i : Bool) :
    DoubledRep.dimVec (W.subobjectIso E hE ⊤) i = finrank k ((W.model E hE).V i) := by
  rw [OrderIso.map_top, DoubledRep.dimVec_top]

private lemma dimVec_mono' {N N' : Subobject E} (h : N ≤ N') (i : Bool) :
    DoubledRep.dimVec (W.subobjectIso E hE N) i ≤ DoubledRep.dimVec (W.subobjectIso E hE N') i :=
  DoubledRep.dimVec_mono ((W.subobjectIso E hE).monotone h) i

/-- Two nested subobjects with the same multiplicities are equal. -/
private lemma eq_of_le_of_dimVec' {N N' : Subobject E} (h : N ≤ N')
    (h₀ : DoubledRep.dimVec (W.subobjectIso E hE N) false =
      DoubledRep.dimVec (W.subobjectIso E hE N') false)
    (h₁ : DoubledRep.dimVec (W.subobjectIso E hE N) true =
      DoubledRep.dimVec (W.subobjectIso E hE N') true) : N = N' :=
  (W.subobjectIso E hE).injective (DoubledRep.eq_of_le_of_dimVec_eq
    ((W.subobjectIso E hE).monotone h) (funext fun i ↦ by cases i <;> assumption))

variable (hU : finrank k ((W.model E hE).V true) = 1)
include hU

/-- With `U` once, a subobject has multiplicity `0` or `1` at `U`, and it is below `kerSub` or
above `spanSub`. -/
private lemma le_kerSub_or_spanSub_le (N : Subobject E) :
    (N ≤ W.kerSub E hE ∧ DoubledRep.dimVec (W.subobjectIso E hE N) true = 0) ∨
      (W.spanSub E hE ≤ N ∧ DoubledRep.dimVec (W.subobjectIso E hE N) true = 1) := by
  rcases DoubledRep.eq_bot_or_eq_top_true hU (W.subobjectIso E hE N) with h | h
  · refine Or.inl ⟨?_, by rw [DoubledRep.dimVec, h, finrank_bot]⟩
    rw [← (W.subobjectIso E hE).le_iff_le, subobjectIso_kerSub]
    exact DoubledRep.le_pointWallKer h
  · refine Or.inr ⟨?_, by rw [DoubledRep.dimVec, h, finrank_top, hU]⟩
    rw [← (W.subobjectIso E hE).le_iff_le, subobjectIso_spanSub]
    exact DoubledRep.pointWallSpan_le h

private lemma dimVec_spanSub_true :
    DoubledRep.dimVec (W.subobjectIso E hE (W.spanSub E hE)) true = 1 := by
  rw [subobjectIso_spanSub]
  exact DoubledRep.dimVec_pointWallSpan_true hU

omit hU in
private lemma dimVec_kerSub_true :
    DoubledRep.dimVec (W.subobjectIso E hE (W.kerSub E hE)) true = 0 := by
  rw [subobjectIso_kerSub]
  exact DoubledRep.dimVec_pointWallKer_true

private lemma dimVec_top_true : DoubledRep.dimVec (W.subobjectIso E hE ⊤) true = 1 := by
  rw [dimVec_top' (W := W) (hE := hE), hU]

/-! ### The side where `U` has the larger phase -/

/-- **The first factor where `U` is higher is stable**: if `0 < cross Z(S) Z(U)` then every
`0 < N < spanSub` has phase smaller than `spanSub`. For `E = T_S^{-1}(U)`, where `spanSub = E`,
this is the stability of `T_S^{-1}(U)` (Proposition 14.14 (b)). -/
theorem isStable_bot_spanSub {s : Bool} (hX : 0 < cross (W.charge s false) (W.charge s true))
    {N : Subobject E} (h₀ : ⊥ < N) (h₁ : N < W.spanSub E hE) :
    (W.chargeFunction s E hE).phase ⊥ N < (W.chargeFunction s E hE).phase ⊥ (W.spanSub E hE) := by
  rw [W.phase_lt_phase_iff_cross s E hE h₀ (h₀.trans h₁)]
  rcases le_kerSub_or_spanSub_le (W := W) (hE := hE) hU N with ⟨-, hN⟩ | ⟨hN, -⟩
  · have hpos : 0 < DoubledRep.dimVec (W.subobjectIso E hE N) false := by
      refine Nat.pos_of_ne_zero fun h0 ↦ h₀.ne ?_
      refine (eq_of_le_of_dimVec' (W := W) (hE := hE) bot_le ?_ ?_)
      · rw [dimVec_bot' (W := W) (hE := hE), h0]; rfl
      · rw [dimVec_bot' (W := W) (hE := hE), hN]; rfl
    rw [dimVec_bot' (W := W) (hE := hE), dimVec_spanSub_true hU, hN]
    simp only [Pi.zero_apply, CharP.cast_eq_zero, sub_zero, Nat.cast_one, mul_one, mul_zero]
    exact mul_pos hX (by exact_mod_cast hpos)
  · exact absurd hN h₁.not_ge

/-- **The second factor where `U` is higher is semistable**: every subobject between `spanSub`
and `E` has multiplicity `1` at `U`, so `[spanSub, E]` is a sum of copies of `S`. -/
theorem isSemistable_spanSub_top (s : Bool) (h : W.spanSub E hE < ⊤) :
    (W.chargeFunction s E hE).IsSemistable (W.spanSub E hE) ⊤ := by
  rw [Order.ChargeFunction.isSemistable_iff_phase _ h]
  intro z hz _
  rw [← not_lt, W.phase_lt_phase_iff_cross s E hE h hz]
  rcases le_kerSub_or_spanSub_le (W := W) (hE := hE) hU z with ⟨hz', -⟩ | ⟨-, hz'⟩
  · exfalso
    rcases le_kerSub_or_spanSub_le (W := W) (hE := hE) hU (W.spanSub E hE) with ⟨-, h1⟩ | -
    · rw [dimVec_spanSub_true hU] at h1; exact one_ne_zero h1
    · have := dimVec_mono' (W := W) (hE := hE) (hz.le.trans hz') true
      rw [dimVec_spanSub_true hU, dimVec_kerSub_true] at this
      exact absurd this (by norm_num)
  · rw [hz', dimVec_spanSub_true hU, dimVec_top_true hU]
    simp

/-- Where `U` is higher, the factor `[spanSub, E]` (copies of `S`) has smaller phase than
`[0, spanSub]`. -/
theorem phase_spanSub_top_lt {s : Bool} (hX : 0 < cross (W.charge s false) (W.charge s true))
    (h : W.spanSub E hE < ⊤) (h' : ⊥ < W.spanSub E hE) :
    (W.chargeFunction s E hE).phase (W.spanSub E hE) ⊤ <
      (W.chargeFunction s E hE).phase ⊥ (W.spanSub E hE) := by
  rw [W.phase_lt_phase_iff_cross s E hE h h', dimVec_bot' (W := W) (hE := hE),
    dimVec_spanSub_true hU,
    dimVec_top_true hU]
  have hlt : DoubledRep.dimVec (W.subobjectIso E hE (W.spanSub E hE)) false <
      DoubledRep.dimVec (W.subobjectIso E hE ⊤) false := by
    refine lt_of_le_of_ne (dimVec_mono' (W := W) (hE := hE) le_top false) fun he ↦ h.ne ?_
    exact eq_of_le_of_dimVec' (W := W) (hE := hE) le_top he
      (by rw [dimVec_spanSub_true hU, dimVec_top_true hU])
  simp only [Pi.zero_apply, CharP.cast_eq_zero, sub_zero, Nat.cast_one, sub_self, mul_zero,
    mul_one]
  exact mul_pos hX (sub_pos.mpr (by exact_mod_cast hlt))

/-- `spanSub` is nonzero: it has multiplicity `1` at `U`. -/
lemma bot_lt_spanSub : ⊥ < W.spanSub E hE := by
  refine bot_lt_iff_ne_bot.mpr fun h ↦ ?_
  have := dimVec_spanSub_true hU (W := W) (hE := hE)
  rw [h, dimVec_bot' (W := W) (hE := hE)] at this
  exact zero_ne_one this

/-- **The HN filtration where `U` is higher**: `0 ⊂ spanSub ⊂ E`, or `0 ⊂ E` when `spanSub = E`.
Its first factor is stable (`isStable_bot_spanSub`), with multiplicities `(dim ∑ im B_a, 1)`;
the second is a sum of copies of `S`. -/
def hnUHigher {s : Bool} (hX : 0 < cross (W.charge s false) (W.charge s true)) :
    (W.chargeFunction s E hE).HNFiltration := by
  classical
  have hss : (W.chargeFunction s E hE).IsSemistable ⊥ (W.spanSub E hE) := by
    rw [Order.ChargeFunction.isSemistable_iff_phase _ (bot_lt_spanSub hU)]
    intro z hz hz'
    rcases hz'.lt_or_eq with hz' | rfl
    · exact (isStable_bot_spanSub hU hX hz hz').le
    · exact le_rfl
  by_cases htop : W.spanSub E hE = ⊤
  · exact Order.ChargeFunction.HNChain.cons (htop ▸ hss) Order.ChargeFunction.HNChain.top
      fun h0 ↦ absurd h0 (lt_irrefl 0)
  · have hlt := lt_top_iff_ne_top.mpr htop
    refine Order.ChargeFunction.HNChain.cons hss
      (Order.ChargeFunction.HNChain.cons (isSemistable_spanSub_top hU s hlt)
        Order.ChargeFunction.HNChain.top fun h0 ↦ absurd h0 (lt_irrefl 0)) fun _ ↦ ?_
    exact phase_spanSub_top_lt hU hX hlt (bot_lt_spanSub hU)

/-! ### The side where `S` has the larger phase -/

/-- **The last factor where `S` is higher is stable**: if `cross Z(S) Z(U) < 0` then every
`kerSub < N < E` gives `[kerSub, N]` a smaller phase than `[kerSub, E]`. For `E = T_S(U)`, where
`kerSub = 0`, this is the stability of `T_S(U)` (Proposition 14.14 (a)). -/
theorem isStable_kerSub_top {s : Bool} (hX : cross (W.charge s false) (W.charge s true) < 0)
    {N : Subobject E} (h₀ : W.kerSub E hE < N) (h₁ : N < ⊤) :
    (W.chargeFunction s E hE).phase (W.kerSub E hE) N <
      (W.chargeFunction s E hE).phase (W.kerSub E hE) ⊤ := by
  rw [W.phase_lt_phase_iff_cross s E hE h₀ (h₀.trans h₁)]
  rcases le_kerSub_or_spanSub_le (W := W) (hE := hE) hU N with ⟨hN, -⟩ | ⟨-, hN⟩
  · exact absurd hN h₀.not_ge
  · have hlt : DoubledRep.dimVec (W.subobjectIso E hE N) false <
        DoubledRep.dimVec (W.subobjectIso E hE ⊤) false := by
      refine lt_of_le_of_ne (dimVec_mono' (W := W) (hE := hE) le_top false) fun he ↦ h₁.ne ?_
      exact eq_of_le_of_dimVec' (W := W) (hE := hE) le_top he (by rw [hN, dimVec_top_true hU])
    rw [hN, dimVec_kerSub_true, dimVec_top_true hU]
    simp only [CharP.cast_eq_zero, sub_zero, Nat.cast_one, mul_one]
    have : ((DoubledRep.dimVec (W.subobjectIso E hE N) false : ℝ) -
        DoubledRep.dimVec (W.subobjectIso E hE (W.kerSub E hE)) false) -
        ((DoubledRep.dimVec (W.subobjectIso E hE ⊤) false : ℝ) -
        DoubledRep.dimVec (W.subobjectIso E hE (W.kerSub E hE)) false) < 0 := by
      have : (DoubledRep.dimVec (W.subobjectIso E hE N) false : ℝ) <
          DoubledRep.dimVec (W.subobjectIso E hE ⊤) false := by exact_mod_cast hlt
      linarith
    exact mul_pos_of_neg_of_neg hX this

omit hU in
/-- **The first factor where `S` is higher is semistable**: every subobject below `kerSub` has
multiplicity `0` at `U`, so `[0, kerSub]` is a sum of copies of `S`. -/
theorem isSemistable_bot_kerSub (s : Bool) (h : ⊥ < W.kerSub E hE) :
    (W.chargeFunction s E hE).IsSemistable ⊥ (W.kerSub E hE) := by
  rw [Order.ChargeFunction.isSemistable_iff_phase _ h]
  intro z hz hz'
  rw [← not_lt, W.phase_lt_phase_iff_cross s E hE h hz]
  have h0 : DoubledRep.dimVec (W.subobjectIso E hE z) true = 0 := by
    have := dimVec_mono' (W := W) (hE := hE) hz' true
    rw [dimVec_kerSub_true] at this
    omega
  rw [h0, dimVec_kerSub_true, dimVec_bot' (W := W) (hE := hE)]
  simp

/-- `kerSub` is not all of `E`: it has multiplicity `0` at `U`. -/
lemma kerSub_lt_top : W.kerSub E hE < ⊤ := by
  refine lt_top_iff_ne_top.mpr fun h ↦ ?_
  have := dimVec_kerSub_true (W := W) (hE := hE)
  rw [h, dimVec_top_true hU] at this
  exact one_ne_zero this

/-- Where `S` is higher, the factor `[kerSub, E]` has smaller phase than `[0, kerSub]` (copies of
`S`). -/
theorem phase_kerSub_top_lt {s : Bool} (hX : cross (W.charge s false) (W.charge s true) < 0)
    (h : ⊥ < W.kerSub E hE) :
    (W.chargeFunction s E hE).phase (W.kerSub E hE) ⊤ <
      (W.chargeFunction s E hE).phase ⊥ (W.kerSub E hE) := by
  rw [W.phase_lt_phase_iff_cross s E hE (kerSub_lt_top hU) h, dimVec_bot' (W := W) (hE := hE),
    dimVec_kerSub_true, dimVec_top_true hU]
  have hpos : 0 < DoubledRep.dimVec (W.subobjectIso E hE (W.kerSub E hE)) false := by
    refine Nat.pos_of_ne_zero fun h0 ↦ h.ne ?_
    exact eq_of_le_of_dimVec' (W := W) (hE := hE) bot_le
      (by rw [dimVec_bot' (W := W) (hE := hE), h0]; rfl)
      (by rw [dimVec_bot' (W := W) (hE := hE), dimVec_kerSub_true]; rfl)
  simp only [Pi.zero_apply, CharP.cast_eq_zero, sub_zero, Nat.cast_one, zero_sub, mul_zero,
    mul_one]
  have : (0 : ℝ) < DoubledRep.dimVec (W.subobjectIso E hE (W.kerSub E hE)) false := by
    exact_mod_cast hpos
  nlinarith

/-- **The HN filtration where `S` is higher**: `0 ⊂ kerSub ⊂ E`, or `0 ⊂ E` when `kerSub = 0`. Its
first factor is a sum of copies of `S`, with multiplicities `(dim ⋂ ker A_a, 0)`; the second is
stable (`isStable_kerSub_top`). -/
def hnSHigher {s : Bool} (hX : cross (W.charge s false) (W.charge s true) < 0) :
    (W.chargeFunction s E hE).HNFiltration := by
  classical
  have hss : (W.chargeFunction s E hE).IsSemistable (W.kerSub E hE) ⊤ := by
    rw [Order.ChargeFunction.isSemistable_iff_phase _ (kerSub_lt_top hU)]
    intro z hz hz'
    rcases hz'.lt_or_eq with hz' | rfl
    · exact (isStable_kerSub_top hU hX hz hz').le
    · exact le_rfl
  have G : (W.chargeFunction s E hE).HNChain (W.kerSub E hE) :=
    Order.ChargeFunction.HNChain.cons hss Order.ChargeFunction.HNChain.top
      fun h0 ↦ absurd h0 (lt_irrefl 0)
  by_cases hbot : W.kerSub E hE = ⊥
  · rw [hbot] at G
    exact G
  · have hlt := bot_lt_iff_ne_bot.mpr hbot
    refine Order.ChargeFunction.HNChain.cons (isSemistable_bot_kerSub s hlt)
      (Order.ChargeFunction.HNChain.cons hss Order.ChargeFunction.HNChain.top
        fun h0 ↦ absurd h0 (lt_irrefl 0)) fun _ ↦ ?_
    exact phase_kerSub_top_lt hU hX hlt

omit hU in
/-- **Proposition 14.13 in the formal wall model.** Let `E` be a wall object at a wall with one
loop at `U`, whose model has the line at `U` and `p > 0` at `S`, with `e = 2` for the model.
Then either every `B_a` vanishes and the `A_a` are linearly independent (`E = S^{⊕(p-g)} ⊕ T_S(U)`,
by the comparison with the universal extension), or every `A_a` vanishes and the `B_a y` are
linearly independent for every nonzero `y` at `U` (`E = S^{⊕(p-g)} ⊕ T_S^{-1}(U)`). -/
theorem twoExtensions (W : FormalWallHypotheses 𝒜 k (wallArrow ι PUnit)) {E : 𝒜}
    (hE : W.IsWall E) (hU : finrank k ((W.model E hE).V true) = 1)
    (hp : 0 < finrank k ((W.model E hE).V false))
    (he : DoubledRep.selfExtDim (W.model E hE).rep = 2) :
    ((∀ a : ι, (W.model E hE).rep.B (i := false) (j := true) a = 0) ∧
        LinearIndependent k fun a : ι ↦ (W.model E hE).rep.A (i := false) (j := true) a) ∨
      ((∀ a : ι, (W.model E hE).rep.A (i := false) (j := true) a = 0) ∧
        ∀ y : (W.model E hE).V true, y ≠ 0 →
          LinearIndependent k fun a : ι ↦ (W.model E hE).rep.B (i := false) (j := true) a y) := by
  set M := (W.model E hE).rep
  obtain ⟨e⟩ : Nonempty ((W.model E hE).V true ≃ₗ[k] k) :=
    ⟨LinearEquiv.ofFinrankEq _ _ (hU.trans (Module.finrank_self k).symm)⟩
  have u := M.lineRepIso e
  have hpre := u.isPreprojective (W.model E hE).isPreprojective
  have he' : DoubledRep.selfExtDim (M.lineRep e) = 2 := by rw [← u.selfExtDim_eq, he]
  rcases DoubledRep.twoExtensions_of_selfExtDim_eq_two hpre he' hp with ⟨hB, hA⟩ | ⟨hA, hB⟩
  · refine Or.inl ⟨fun a ↦ ?_, ?_⟩
    · ext y
      have := LinearMap.congr_fun (hB a) (e y)
      rw [DoubledRep.lineRep_toKronecker_B_apply, LinearEquiv.symm_apply_apply] at this
      simpa using this
    · have hA' : LinearIndependent k fun a ↦
          (LinearEquiv.congrRight e).symm ((M.lineRep e).toKronecker.A a) :=
        hA.map' _ (LinearEquiv.ker _)
      convert hA' using 1
      funext a
      ext x
      simp [DoubledRep.lineRep_toKronecker_A]
  · refine Or.inr ⟨fun a ↦ ?_, fun y hy ↦ ?_⟩
    · ext x
      have := LinearMap.congr_fun (hA a) x
      rw [DoubledRep.lineRep_toKronecker_A] at this
      simpa using this
    · -- `y = c • e.symm 1` with `c ≠ 0`.
      have hy' : e y ≠ 0 := by simpa using hy
      have hc : y = e y • e.symm 1 := by
        apply e.injective
        simp
      have hf : LinearMap.ker
          ((e y) • LinearMap.id : (W.model E hE).V false →ₗ[k] (W.model E hE).V false) = ⊥ := by
        rw [LinearMap.ker_eq_bot]
        intro u v huv
        exact smul_right_injective _ hy' huv
      have hB' := hB.map' _ hf
      convert hB' using 1
      funext a
      simp only [Function.comp_apply, LinearMap.smul_apply, LinearMap.id_apply]
      conv_lhs => rw [hc]
      rw [map_smul]
      rfl

end FormalWallHypotheses

end Quiver.Preprojective
