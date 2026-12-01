/-
Copyright (c) 2026 Chris Dare. All rights reserved.
Released under the MIT license.
-/
import K3Twists.Order.HarderNarasimhan.PairLattice
import Mathlib.CategoryTheory.Abelian.Basic
import Mathlib.CategoryTheory.Subobject.Lattice

/-!
# The bundle–point wall

On a K3 surface with an ample class `H`, let `V` be a `μ_H`-stable locally free sheaf, `D` a
zero-dimensional sheaf, `A` a finite-dimensional vector space and `f : V ⊗ A → D` a map, with cone
`E_f`. At the wall where `V[1]` and the skyscrapers `k_x` are simple of phase one, `E_f` is an
extension `0 → D → E_f → V[1] ⊗ A → 0`. The subobjects of `E_f` in the slice of the wall are then
the pairs `(U, D')`, `U ⊆ A` and `D' ⊆ D` with `I(U) = im(V ⊗ U → D) ⊆ D'`: the lattice of pairs
`Order.PairLattice I`.

That identification is the field `BundlePointWallHypotheses.orderIso`. Pulled back along it, the
results of `Order/HarderNarasimhan/PairLattice.lean` describe the HN filtrations of `E_f` near the
wall, where the charge of the pair `(U, D')` is `dim U · Z(V[1]) - len D'`:

* `BundlePointWallHypotheses.eq_upperHN`: on the side `Im Z(V[1]) > 0` the HN filtration is
  `0 ⊂ D ⊂ E_f`, the extension itself;
* `BundlePointWallHypotheses.lowerHN_chain_one`: on the side `Im Z(V[1]) < 0` its first step is
  the cone of `V ⊗ U₀ → I(U₀)`, for the greatest `U₀` minimizing `len I(U) / dim U`.

## Real objects

`BundlePointWallHypotheses` has no instance from a K3 surface: the library has no derived
category of a K3 surface with its stability conditions. Its consistency model is in
`K3TwistsTest/BundlePointWallModel.lean`.

## Tags

wall, Harder–Narasimhan filtration, spherical twist, zero-dimensional sheaf, subobject lattice
-/

open Order Order.PairLattice

namespace CategoryTheory

universe v u

variable {C : Type u} [Category.{v} C] [Abelian C] {α β : Type*} [Lattice α] [BoundedOrder α]
  [Lattice β] [BoundedOrder β]

/-- **The bundle–point wall**: the subobjects of an object `E` of the slice of the wall, the cone
`E_f` of `f : V ⊗ A → D`, are the pairs of `Order.PairLattice I`. -/
structure BundlePointWallHypotheses (E : C) (I : SupBotHom α β) where
  /-- **The subobjects of the cone are the pairs** `(U, D')` with `I(U) ⊆ D'`: the image of a
  subobject in `V[1] ⊗ A` is `V[1] ⊗ U`, its intersection with `D` is `D'`, and the extension
  restricted to `V[1] ⊗ U` and pushed out to `D / D'` has class the map `V ⊗ U → D / D'`, which
  splits exactly when `I(U) ⊆ D'`, uniquely since `Hom(V[1], D / D') = 0`. This statement has no
  published proof and no human review: it is taken from a research note, as a named field. -/
  orderIso : Subobject E ≃o PairLattice I

namespace BundlePointWallHypotheses

variable {E : C} {I : SupBotHom α β} (H : BundlePointWallHypotheses E I) (w : DimLength α β)

/-- The HN filtration `0 ⊂ D ⊂ E_f` of the side `Im Z(V[1]) > 0`, pulled back to the subobjects
of `E_f`. -/
noncomputable def upperHN {z : ℂ} (hz : 0 < z.im) (hA : (⊥ : α) < ⊤) (hD : (⊥ : β) < ⊤) :
    ((upperCharge (I := I) w z hz).comap H.orderIso).HNFiltration :=
  ChargeFunction.HNChain.comap (PairLattice.upperHN w hz hA hD)

/-- Its chain is `0 ⊂ D ⊂ E_f`, the subobjects of the pairs `(0, 0) < (0, D) < (A, D)`. -/
theorem upperHN_chain {z : ℂ} (hz : 0 < z.im) (hA : (⊥ : α) < ⊤) (hD : (⊥ : β) < ⊤) :
    (H.upperHN w hz hA hD).chain = fun i => H.orderIso.symm (![⊥, vertical, ⊤] i) := by
  funext i
  simp only [upperHN, ChargeFunction.HNChain.comap, PairLattice.upperHN_chain]

/-- **The side `Im Z(V[1]) > 0`**: every HN filtration of `E_f` is `0 ⊂ D ⊂ E_f`. -/
theorem eq_upperHN {z : ℂ} (hz : 0 < z.im) (hA : (⊥ : α) < ⊤) (hD : (⊥ : β) < ⊤)
    (F : ((upperCharge (I := I) w z hz).comap H.orderIso).HNFiltration) :
    F = H.upperHN w hz hA hD :=
  Subsingleton.elim _ _

/-- **The side `Im Z(V[1]) < 0`**: the first step of every HN filtration of `E_f` is the
subobject `(U₀, I(U₀))`, the cone of `V ⊗ U₀ → I(U₀)`, for the greatest minimizer `U₀` of
`len I(U) / dim U`. The phases on this side are ordered like those of `lowerCharge`
(`Order.PairLattice.lowerCharge_phase_lt_phase_iff`). -/
theorem lowerHN_chain_one {U₀ : α} (hU₀ : IsMinRatio (I := I) w U₀)
    (hgr : ∀ U, IsMinRatio (I := I) w U → U ≤ U₀)
    (F : ((lowerCharge (I := I) w).comap H.orderIso).HNFiltration) :
    ∃ h : 0 < F.n, F.chain ⟨1, by omega⟩ = H.orderIso.symm (PairLattice.mk U₀ (I U₀) le_rfl) := by
  have h := (isMaxDestabilizer_lower hU₀ hgr).comap (e := H.orderIso)
  have hpos := ChargeFunction.HNChain.pos_n_of_isMaxDestabilizer F h
  exact ⟨hpos, F.chain_one_eq_of_isMaxDestabilizer hpos h⟩

end BundlePointWallHypotheses

end CategoryTheory
