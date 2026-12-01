/-
Copyright (c) 2026 Chris Dare. All rights reserved.
Released under the MIT license.
-/
import K3Twists.CategoryTheory.Abelian.Subobject.BundlePointWall
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Category.ModuleCat.Subobject

/-!
# A consistency model of the bundle–point wall

`CategoryTheory.BundlePointWallHypotheses` asks for an order isomorphism between the subobjects
of an object and a lattice of pairs. With no punctual part (`D = 0`, so `β = PUnit` and `I`
constant) the pairs are the subspaces of `A` (`pairEquiv`), and the subobjects of `A = ℚ` in
`ModuleCat ℚ` are its submodules (`ModuleCat.subobjectModule`): the field holds (`model`). An
instance from real objects needs the derived category of a K3 surface. The dimensions of
subspaces give a `DimLength`, so the lattice of pairs of `I = id` is modular.

Built by `lake test`.
-/

namespace CategoryTheory.BundlePointWallModel

open Order Order.PairLattice

variable (α : Type*) [Lattice α] [BoundedOrder α]

/-- No punctual part: `I` sends every subspace to the one point of `PUnit`. -/
def trivialI : SupBotHom α PUnit where
  toFun _ := PUnit.unit
  map_sup' _ _ := rfl
  map_bot' := rfl

/-- With `D = 0` the pairs are the subspaces. -/
def pairEquiv : PairLattice (trivialI α) ≃o α where
  toFun p := p.1.1
  invFun U := mk U PUnit.unit le_rfl
  left_inv p := Subtype.ext (Prod.ext rfl (Subsingleton.elim _ _))
  right_inv _ := rfl
  map_rel_iff' {p q} := by
    change p.1.1 ≤ q.1.1 ↔ p.1 ≤ q.1
    rw [Prod.le_def]
    exact ⟨fun h => ⟨h, le_rfl⟩, fun h => h.1⟩

/-- **A model of `BundlePointWallHypotheses`**: `E = A = ℚ` in `ModuleCat ℚ`, `D = 0`. -/
noncomputable def model :
    BundlePointWallHypotheses (ModuleCat.of ℚ ℚ) (trivialI (Submodule ℚ (ModuleCat.of ℚ ℚ))) where
  orderIso := (ModuleCat.subobjectModule _).trans (pairEquiv _).symm

/-- The lattice of pairs of `I = id` on the subspaces of `ℚ²` is modular. -/
example : IsModularLattice (PairLattice (SupBotHom.id (Submodule ℚ (Fin 2 → ℚ)))) :=
  isModularLattice (DimLength.finrank ℚ (Fin 2 → ℚ) (Fin 2 → ℚ))

end CategoryTheory.BundlePointWallModel
