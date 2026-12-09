/-
Copyright (c) 2026 Chris Dare. All rights reserved.
Released under the MIT license.
-/
import K3Twists.Order.HarderNarasimhan.Vertices
import K3Twists.RepresentationTheory.Quiver.Preprojective.WallModel

/-!
# Walls with two stable objects in the formal wall model: phases and the polygon

Let `W : FormalWallHypotheses 𝒜 k Q` be a formal wall model with two stable objects, the vertices
`false` and `true` of `Q` (`S₁ = S false`, `S₂ = S true`). For a wall object `E`, the subobjects of
`E` carry the charge function of each side `s` of the wall (`FormalWallHypotheses.chargeFunction`),
computed from the multiplicities `d = (d₁, d₂)` of the subobjects, the dimension vectors of the
subrepresentations of the model.

* `FormalWallHypotheses.phase_lt_phase_iff_cross`: on the side `s`, with
  `X = cross Z(S₁) Z(S₂)`, the phase of `[x, y]` is smaller than that of `[x', y']` exactly when
  `0 < X (α β' - α' β)`, where `(α, β)` and `(α', β')` are the multiplicity differences.
* `FormalWallHypotheses.dimSlope`: the slope function `rk = d₁ + d₂`, `deg = d₂` on the subobjects
  of `E`, the article's slope `μ(d) = d₂ / (d₁ + d₂)` of the wall category.
* `FormalWallHypotheses.hnFiltrationOfCrossPos`, `hnFiltrationOfCrossNeg`: on a side where
  `S₂` has the larger phase (`0 < X`) the HN filtration of the charge is an HN filtration of
  `dimSlope`, and on a side where `S₁` has the larger phase (`X < 0`) one of `dimSlope.neg`, with
  the same chain.
* `FormalWallHypotheses.polygon`: **Proposition 14.6 for wall objects.** Let `s₁`, `s₂` be the two
  sides of the wall, with `S₂` higher on `s₁` and `S₁` higher on `s₂`. Every exposed point of the
  convex hull of the points `(d₁ + d₂, d₂)` of the subobjects of `E` (the hull `Pol(E)` of the
  dimension vectors in the co-ordinates `(d₁ + d₂, d₂)`) is the point of a prefix of the HN
  filtration of `E` on one of the two sides, and of no other subobject.

This is `Order.SlopeFunction.exists_chain_of_exposed_convexHull` applied to `dimSlope`, with the HN
filtrations of the two sides read through `Order.ChargeFunction.HNChain.ofPhaseOrder`.

## Inputs

The formal wall model is a hypothesis, the article's Theorem 14.2.

## Tags

wall, Harder–Narasimhan polygon, slope function, phase
-/

noncomputable section

universe u

open CategoryTheory Module

namespace Quiver.Preprojective.FormalWallHypotheses

variable {k : Type u} [Field k] {Q : Bool → Bool → Type*} [∀ i j, Fintype (Q i j)]
  {𝒜 : Type*} [Category 𝒜] [Abelian 𝒜] (W : FormalWallHypotheses 𝒜 k Q)

/-- The rank of a subobject on the side `s`: `Im Z(S₁) · d₁ + Im Z(S₂) · d₂`, at the dimension
vector `d` of the corresponding subrepresentation of the model. -/
lemma chargeFunction_rk_bool (s : Bool) (E : 𝒜) (hE : W.IsWall E) (N : Subobject E) :
    (W.chargeFunction s E hE).rk N =
      (W.charge s false).im * DoubledRep.dimVec (W.subobjectIso E hE N) false +
        (W.charge s true).im * DoubledRep.dimVec (W.subobjectIso E hE N) true := by
  rw [W.chargeFunction_rk, Fintype.sum_bool, W.dimVec_subobjectIso]
  ring

/-- The degree of a subobject on the side `s`: `-Re Z(S₁) · d₁ - Re Z(S₂) · d₂`. -/
lemma chargeFunction_deg_bool (s : Bool) (E : 𝒜) (hE : W.IsWall E) (N : Subobject E) :
    (W.chargeFunction s E hE).deg N =
      -(W.charge s false).re * DoubledRep.dimVec (W.subobjectIso E hE N) false +
        -(W.charge s true).re * DoubledRep.dimVec (W.subobjectIso E hE N) true := by
  rw [W.chargeFunction_deg, Fintype.sum_bool, W.dimVec_subobjectIso]
  ring

/-- **Phases at the wall are a cross product of multiplicities.** On the side `s`, with
`X = cross Z(S₁) Z(S₂)` and multiplicity differences `(α, β)` of `[x, y]` and `(α', β')` of
`[x', y']`, the phase of `[x, y]` is smaller than that of `[x', y']` exactly when
`0 < X (α β' - α' β)`. -/
theorem phase_lt_phase_iff_cross (s : Bool) (E : 𝒜) (hE : W.IsWall E) {x y x' y' : Subobject E}
    (h : x < y) (h' : x' < y') :
    (W.chargeFunction s E hE).phase x y < (W.chargeFunction s E hE).phase x' y' ↔
      0 < cross (W.charge s false) (W.charge s true) *
        (((DoubledRep.dimVec (W.subobjectIso E hE y) false : ℝ) -
            DoubledRep.dimVec (W.subobjectIso E hE x) false) *
          ((DoubledRep.dimVec (W.subobjectIso E hE y') true : ℝ) -
            DoubledRep.dimVec (W.subobjectIso E hE x') true) -
        ((DoubledRep.dimVec (W.subobjectIso E hE y') false : ℝ) -
            DoubledRep.dimVec (W.subobjectIso E hE x') false) *
          ((DoubledRep.dimVec (W.subobjectIso E hE y) true : ℝ) -
            DoubledRep.dimVec (W.subobjectIso E hE x) true)) := by
  rw [Order.ChargeFunction.phase_lt_phase_iff _ h h', ← sub_pos]
  simp only [W.chargeFunction_rk_bool, W.chargeFunction_deg_bool, cross]
  constructor <;> intro hpos <;> linarith

/-! ### The slope function of the dimension vector -/

/-- The slope function `rk = d₁ + d₂`, `deg = d₂` on the subobjects of a wall object, at the
multiplicities `d` (the dimension vector of the model): the slope of the wall category. -/
def dimSlope (E : 𝒜) (hE : W.IsWall E) : Order.SlopeFunction (Subobject E) ℝ where
  rk N := (DoubledRep.dimVec (W.subobjectIso E hE N) false : ℝ) +
    DoubledRep.dimVec (W.subobjectIso E hE N) true
  deg N := DoubledRep.dimVec (W.subobjectIso E hE N) true
  rk_strictMono N N' h := by
    have := DoubledRep.totalDim_lt_of_lt ((W.subobjectIso E hE).strictMono h)
    rw [Fintype.sum_bool, Fintype.sum_bool] at this
    have : ((DoubledRep.dimVec (W.subobjectIso E hE N) true +
        DoubledRep.dimVec (W.subobjectIso E hE N) false : ℕ) : ℝ) <
        ((DoubledRep.dimVec (W.subobjectIso E hE N') true +
        DoubledRep.dimVec (W.subobjectIso E hE N') false : ℕ) : ℝ) := by exact_mod_cast this
    push_cast at this
    linarith
  rk_sup_add_inf N N' := by
    have h := DoubledRep.dimVec_sup_add_inf (W.subobjectIso E hE N) (W.subobjectIso E hE N')
    have h₀ := congrFun h false
    have h₁ := congrFun h true
    simp only [Pi.add_apply] at h₀ h₁
    rw [OrderIso.map_sup, OrderIso.map_inf]
    have h₀' : ((_ : ℕ) : ℝ) = ((_ : ℕ) : ℝ) := congrArg (Nat.cast (R := ℝ)) h₀
    have h₁' : ((_ : ℕ) : ℝ) = ((_ : ℕ) : ℝ) := congrArg (Nat.cast (R := ℝ)) h₁
    push_cast at h₀' h₁'
    linarith
  deg_sup_add_inf N N' := by
    have h := congrFun
      (DoubledRep.dimVec_sup_add_inf (W.subobjectIso E hE N) (W.subobjectIso E hE N')) true
    simp only [Pi.add_apply] at h
    rw [OrderIso.map_sup, OrderIso.map_inf]
    exact_mod_cast h

lemma dimSlope_rk (E : 𝒜) (hE : W.IsWall E) (N : Subobject E) :
    (W.dimSlope E hE).rk N = (DoubledRep.dimVec (W.subobjectIso E hE N) false : ℝ) +
      DoubledRep.dimVec (W.subobjectIso E hE N) true :=
  rfl

lemma dimSlope_deg (E : 𝒜) (hE : W.IsWall E) (N : Subobject E) :
    (W.dimSlope E hE).deg N = DoubledRep.dimVec (W.subobjectIso E hE N) true :=
  rfl

/-- The phase order on the side `s` agrees with the slope order of `dimSlope` when `S₂` is
higher there. -/
theorem phase_lt_phase_iff_dimSlope {s : Bool} (hX : 0 < cross (W.charge s false) (W.charge s true))
    (E : 𝒜) (hE : W.IsWall E) {x y x' y' : Subobject E} (h : x < y) (h' : x' < y') :
    (W.chargeFunction s E hE).phase x y < (W.chargeFunction s E hE).phase x' y' ↔
      (W.dimSlope E hE).toChargeFunction.phase x y <
        (W.dimSlope E hE).toChargeFunction.phase x' y' := by
  rw [W.phase_lt_phase_iff_cross s E hE h h', Order.ChargeFunction.phase_lt_phase_iff _ h h']
  simp only [Order.SlopeFunction.toChargeFunction_rk, Order.SlopeFunction.toChargeFunction_deg,
    dimSlope_rk, dimSlope_deg]
  constructor
  · intro hpos
    have := (pos_iff_pos_of_mul_pos hpos).mp hX
    linarith
  · intro hlt
    exact mul_pos hX (by linarith)

/-- The phase order on the side `s` agrees with the slope order of `dimSlope.neg` when `S₁` is
higher there. -/
theorem phase_lt_phase_iff_dimSlope_neg {s : Bool}
    (hX : cross (W.charge s false) (W.charge s true) < 0)
    (E : 𝒜) (hE : W.IsWall E) {x y x' y' : Subobject E} (h : x < y) (h' : x' < y') :
    (W.chargeFunction s E hE).phase x y < (W.chargeFunction s E hE).phase x' y' ↔
      (W.dimSlope E hE).neg.toChargeFunction.phase x y <
        (W.dimSlope E hE).neg.toChargeFunction.phase x' y' := by
  rw [W.phase_lt_phase_iff_cross s E hE h h', Order.ChargeFunction.phase_lt_phase_iff _ h h']
  simp only [Order.SlopeFunction.toChargeFunction_rk, Order.SlopeFunction.toChargeFunction_deg,
    Order.SlopeFunction.neg_rk, Order.SlopeFunction.neg_deg, dimSlope_rk, dimSlope_deg]
  constructor
  · intro hpos
    have := (neg_iff_neg_of_mul_pos hpos).mp hX
    linarith
  · intro hlt
    exact mul_pos_of_neg_of_neg hX (by linarith)

private lemma le_iff_of_lt_iff {L : Type*} [Lattice L] {c c' : Order.ChargeFunction L ℝ}
    (H : ∀ x y x' y' : L, x < y → x' < y' →
      (c.phase x y < c.phase x' y' ↔ c'.phase x y < c'.phase x' y'))
    (x y x' y' : L) (h : x < y) (h' : x' < y') :
    c.phase x y ≤ c.phase x' y' ↔ c'.phase x y ≤ c'.phase x' y' := by
  rw [← not_lt, ← not_lt, H x' y' x y h' h]

variable {W}

/-- **The HN filtration on a side where `S₂` is higher** is one of `dimSlope`, with the same
chain. -/
def hnFiltrationOfCrossPos {s : Bool} (hX : 0 < cross (W.charge s false) (W.charge s true))
    {E : 𝒜} {hE : W.IsWall E} (F : (W.chargeFunction s E hE).HNFiltration) :
    (W.dimSlope E hE).HNFiltration :=
  Order.SlopeFunction.HNFiltration.ofCharge
    (F.ofPhaseOrder (le_iff_of_lt_iff fun _ _ _ _ h h' ↦
      W.phase_lt_phase_iff_dimSlope hX E hE h h'))

/-- **The HN filtration on a side where `S₁` is higher** is one of `dimSlope.neg`, with the same
chain. -/
def hnFiltrationOfCrossNeg {s : Bool} (hX : cross (W.charge s false) (W.charge s true) < 0)
    {E : 𝒜} {hE : W.IsWall E} (F : (W.chargeFunction s E hE).HNFiltration) :
    (W.dimSlope E hE).neg.HNFiltration :=
  Order.SlopeFunction.HNFiltration.ofCharge
    (F.ofPhaseOrder (le_iff_of_lt_iff fun _ _ _ _ h h' ↦
      W.phase_lt_phase_iff_dimSlope_neg hX E hE h h'))

@[simp]
lemma hnFiltrationOfCrossPos_chain {s : Bool}
    (hX : 0 < cross (W.charge s false) (W.charge s true)) {E : 𝒜} {hE : W.IsWall E}
    (F : (W.chargeFunction s E hE).HNFiltration) :
    (hnFiltrationOfCrossPos hX F).chain = F.chain :=
  rfl

@[simp]
lemma hnFiltrationOfCrossNeg_chain {s : Bool}
    (hX : cross (W.charge s false) (W.charge s true) < 0) {E : 𝒜} {hE : W.IsWall E}
    (F : (W.chargeFunction s E hE).HNFiltration) :
    (hnFiltrationOfCrossNeg hX F).chain = F.chain :=
  rfl

/-- **Proposition 14.6 for wall objects.** Let `s₁`, `s₂` be sides of the wall with `S₂` higher on
`s₁` and `S₁` higher on `s₂`, and `F₁`, `F₂` the HN filtrations of a wall object `E` there. Every
exposed point `p` of the convex hull of the points `(d₁ + d₂, d₂)` of the subobjects of `E` is the
point of a prefix of `F₁` or of `F₂`, and that prefix is the only subobject with point `p`. -/
theorem polygon {s₁ s₂ : Bool} (h₁ : 0 < cross (W.charge s₁ false) (W.charge s₁ true))
    (h₂ : cross (W.charge s₂ false) (W.charge s₂ true) < 0) {E : 𝒜} {hE : W.IsWall E}
    (F₁ : (W.chargeFunction s₁ E hE).HNFiltration) (F₂ : (W.chargeFunction s₂ E hE).HNFiltration)
    (a b : ℝ) {p : ℝ × ℝ}
    (hp : p ∈ convexHull ℝ
      (Set.range fun N : Subobject E ↦ ((W.dimSlope E hE).rk N, (W.dimSlope E hE).deg N)))
    (hexp : ∀ q ∈ convexHull ℝ
        (Set.range fun N : Subobject E ↦ ((W.dimSlope E hE).rk N, (W.dimSlope E hE).deg N)),
      a * q.1 + b * q.2 ≤ a * p.1 + b * p.2 ∧ (a * q.1 + b * q.2 = a * p.1 + b * p.2 → q = p)) :
    (∃ i, ((W.dimSlope E hE).rk (F₁.chain i), (W.dimSlope E hE).deg (F₁.chain i)) = p ∧
        ∀ N : Subobject E, ((W.dimSlope E hE).rk N, (W.dimSlope E hE).deg N) = p →
          N = F₁.chain i) ∨
      ∃ i, ((W.dimSlope E hE).rk (F₂.chain i), (W.dimSlope E hE).deg (F₂.chain i)) = p ∧
        ∀ N : Subobject E, ((W.dimSlope E hE).rk N, (W.dimSlope E hE).deg N) = p →
          N = F₂.chain i :=
  Order.SlopeFunction.exists_chain_of_exposed_convexHull (hnFiltrationOfCrossPos h₁ F₁)
    (hnFiltrationOfCrossNeg h₂ F₂) a b hp hexp

end Quiver.Preprojective.FormalWallHypotheses
