/-
Copyright (c) 2026 Chris Dare. All rights reserved.
Released under the MIT license.
-/
import K3Twists.CategoryTheory.MassProfile.OrdinaryInverse

/-!
# A consistency model for the ordinary mass map

A one-point component with one spherical object of mass `1`, one root class and a one-point
period space satisfies every field of `OrdinaryMassMapData`, so the structure is consistent. It is
not an instance from real objects: the library has no derived category of a K3 surface and no
stability manifold of one (the same gap as for the other structures over K3 surfaces).

Built by `lake test`.
-/

namespace K3TwistsTest.OrdinaryInverseModel

open Filter Topology Set
open scoped NNReal

/-- The one-point model. -/
noncomputable def model : OrdinaryMassMapData Unit Unit ℤ Unit where
  p := fun _ => Profile.ofFun fun _ => 1
  W := fun _ => ()
  𝒮 := univ
  cl := fun _ => 0
  P₀ := univ
  b := fun _ => 0
  semistable := fun _ _ => True
  continuous_W := continuous_const
  injective_p := fun _ _ _ => rfl
  isEmbedding_graph := Topology.IsEmbedding.of_subsingleton _
  range_graph := by
    have : IsClosed (range fun _ : Unit => (Profile.ofFun fun _ : Unit => (1 : ℝ≥0), ())) := by
      rw [range_const]; exact isClosed_singleton
    rw [this.closure_eq]; simp
  isCompact_closure_graph := by
    rw [range_const, closure_singleton]; exact isCompact_singleton
  exists_semistable := fun _ _ => ⟨(), ⟨mem_univ _, rfl⟩, trivial⟩
  classInf_eq_of_semistable := fun _ S _ _ => by
    apply le_antisymm (Profile.classInf_le_of_mem ⟨mem_univ S, rfl⟩)
    exact Profile.le_classInf ⟨S, mem_univ S, rfl⟩ fun T _ => le_rfl
  exists_ratio_le_of_tendsto := fun _ _ _ => ⟨1, one_pos, fun _ _ _ => le_of_eq (one_mul _)⟩
  finite_setOf_le := fun _ _ => toFinite _
  tendsto_of_tendsto_classInf := fun x q _ _ => by
    have : x = fun _ => q := funext fun _ => Subsingleton.elim _ _
    rw [this]; exact tendsto_const_nhds

/-- The eight tests hold in the model. -/
example : Tendsto (fun _ : ℕ => ()) atTop (𝓝 ()) :=
  ((model.tfae_of_tendsto (x := fun _ => ()) (q := ()) tendsto_const_nhds).out 1 1).1
    tendsto_const_nhds

end K3TwistsTest.OrdinaryInverseModel
