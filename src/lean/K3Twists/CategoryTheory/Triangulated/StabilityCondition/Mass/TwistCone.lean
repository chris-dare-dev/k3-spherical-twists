/-
Copyright (c) 2026 Chris Dare. All rights reserved.
Released under the MIT license.
-/
import K3Twists.CategoryTheory.Triangulated.StabilityCondition.Mass.CutLoss

/-!
# The mass of a twist with an arbitrary centre

The twist ladders of `Mass/TwistLadder.lean` read the mass of `T_A^k E` off a cone whose layers
are semistable. Without any semistability of the centre, subadditivity alone still controls the
mass up to the mass of the source:

* `abs_mass_sub_le_of_triangle`: for a distinguished triangle `E → F → Q → E⟦1⟧`,
  `|m(F) - m(Q)| ≤ m(E)`, from Ikeda subadditivity on the triangle and on its rotation;
* `abs_mass_sub_le_of_iso_biproduct_shift`: **the cone of a twist power.** If
  `Q ≅ ⨁_{i < N} Λ⟦d_i⟧`, then `|m(F) - N m(Λ)| ≤ m(E)`.

For the twist `T_A^k E` of an object with `dim Ext^*(A, E) = h` the cone of `E → T_A^k E` is
such a sum with `N = k h` and `Λ = A` when `E` has no summand in the thick subcategory of `A`
(Bapat–Deopurkar–Licata, arXiv:2011.07908, Lemma 4.11, for a semistable `A`), so
`m(T_A^k E) = k h m(A) + O(m(E))` at every stability condition, with no condition on the phase
of `A`.
-/

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated

universe u v u'

namespace CategoryTheory.Triangulated

variable {C : Type u} [Category.{v} C] [HasZeroObject C] [HasShift C ℤ]
  [Preadditive C] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] [IsTriangulated C]

namespace PreStabilityCondition.WithClassMap

variable {Λ : Type u'} [AddCommGroup Λ] {v : K₀ C →+ Λ} (σ : WithClassMap C v)

omit [IsTriangulated C] in
/-- **The mass of the middle term against the third**: for a distinguished triangle
`E → F → Q → E⟦1⟧`, `|m(F) - m(Q)| ≤ m(E)` under Ikeda subadditivity. -/
theorem abs_mass_sub_le_of_triangle (hσ : σ.MassSubadditive) {E F Q : C} {f : E ⟶ F}
    {g : F ⟶ Q} {h : Q ⟶ E⟦(1 : ℤ)⟧} (hT : Triangle.mk f g h ∈ distTriang C) :
    |σ.mass F - σ.mass Q| ≤ σ.mass E := by
  have h₁ := hσ _ hT
  have h₂ := hσ _ (rot_of_distTriang _ hT)
  simp only [Triangle.mk_obj₁, Triangle.mk_obj₂, Triangle.mk_obj₃, Triangle.rotate_obj₁,
    Triangle.rotate_obj₂, Triangle.rotate_obj₃, σ.mass_shift] at h₁ h₂
  rw [abs_sub_le_iff]
  constructor <;> linarith

/-- **The cone of a twist power, with an arbitrary centre.** If the third term of a distinguished
triangle `E → F → Q → E⟦1⟧` is a sum `⨁_{i < N} Λ⟦d_i⟧` of shifts of one object, then
`|m(F) - N m(Λ)| ≤ m(E)` under Ikeda subadditivity. No semistability of `Λ` is used. -/
theorem abs_mass_sub_le_of_iso_biproduct_shift (hσ : σ.MassSubadditive) {N : ℕ} {L : C}
    (d : Fin N → ℤ) {E F Q : C} {f : E ⟶ F} {g : F ⟶ Q} {h : Q ⟶ E⟦(1 : ℤ)⟧}
    (hT : Triangle.mk f g h ∈ distTriang C) (e : Q ≅ ⨁ fun i => L⟦d i⟧) :
    |σ.mass F - N * σ.mass L| ≤ σ.mass E := by
  have hQ : σ.mass Q = N * σ.mass L := by
    rw [σ.mass_iso e, σ.mass_biproduct]
    simp only [σ.mass_shift, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [← hQ]
  exact σ.abs_mass_sub_le_of_triangle hσ hT

end PreStabilityCondition.WithClassMap

end CategoryTheory.Triangulated
