/-
Copyright (c) 2026 Chris Dare. All rights reserved.
Released under the MIT license.
-/
import K3Twists.CategoryTheory.Triangulated.SerreFunctor.TwoCalabiYau
import K3Twists.CategoryTheory.Triangulated.StabilityCondition.Weak.Foundation.Slicing.ShortStep

/-!
# The Mukai budget in an anisotropic lattice

Let `C` be a 2-Calabi–Yau category (`TwoCYHypotheses k C q v`) whose class map lands in a lattice
with no nonzero isotropic vector, as for the Kuznetsov component of a very general cubic fourfold
of discriminant `12`, with numerical lattice `A₂ ⊕ ⟨-4⟩`. Riemann–Roch for a simple object `E`,
`e(E) = 2 + q(v(E), v(E))`, then rules out `e(E) = 2`: such an object would have an isotropic,
hence zero, class. With `e` even:

* `TwoCYHypotheses.selfExtDim_ne_two_of_anisotropic`: a simple object of nonzero class has
  `e(E) ≠ 2`;
* `TwoCYHypotheses.selfExtDim_eq_zero_or_four_le_of_anisotropic`: **`e(E) ∈ {0} ∪ {4, 6, …}`**;
* `TwoCYHypotheses.selfExtDim_eq_zero_or_four_le_of_isStable`: the same for an object stable at a
  slicing with `End(E) = k`, whose negative self-extensions vanish by the phase gap.

So an anisotropic 2-Calabi–Yau category has no point-like stable objects, and its least non-rigid
stable objects have `e = 4`: on a cubic fourfold of discriminant `12`, the objects `P_ℓ` of the
lines `ℓ ⊂ Y`, of class of square `2` (Li–Pertusi–Zhao, *Elliptic quintics on cubic fourfolds,
O'Grady 10, and Lagrangian fibrations*, for the moduli space of `λ₁ + λ₂`).

## References

Bayer–Bridgeland, arXiv:1310.8266, §2; Huybrechts–Macrì–Stellari, arXiv:math/0608430, §2.

## Tags

Mukai budget, Calabi–Yau category, anisotropic lattice, Riemann–Roch
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated

universe w' w v u

namespace CategoryTheory.Triangulated.TwoCYHypotheses

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [HasZeroObject C] [HasShift C ℤ]
  [Preadditive C] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] [Linear k C]
  {Λ : Type w'} [AddCommGroup Λ] {q : LinearMap.BilinForm ℤ Λ} {v : K₀ C →+ Λ}
  (h : TwoCYHypotheses k C q v)

include h in
/-- **No point-like simple objects in an anisotropic lattice.** If `q` has no nonzero isotropic
vector, a simple object (`End(E) = k`, no negative self-extensions) of nonzero class has
`e(E) ≠ 2`: Riemann–Roch would give `q(v(E), v(E)) = 0`. -/
theorem selfExtDim_ne_two_of_anisotropic (hq : ∀ x, q x x = 0 → x = 0) {X : C}
    (hEnd : Module.finrank k (X ⟶ X) = 1) (hneg : ∀ n : ℤ, n < 0 → ∀ f : X ⟶ X⟦n⟧, f = 0)
    (hX : classOf C v X ≠ 0) : selfExtDim k X ≠ 2 := by
  intro h2
  have hrr := h.riemannRoch X hEnd hneg
  rw [h2] at hrr
  exact hX (hq _ (by push_cast at hrr; lia))

include h in
/-- **The budget of a simple object in an anisotropic lattice**: `e(E) = 0` or `e(E) ≥ 4`, since
`e` is even and not `2` (`selfExtDim_ne_two_of_anisotropic`). -/
theorem selfExtDim_eq_zero_or_four_le_of_anisotropic (hq : ∀ x, q x x = 0 → x = 0) {X : C}
    (hEnd : Module.finrank k (X ⟶ X) = 1) (hneg : ∀ n : ℤ, n < 0 → ∀ f : X ⟶ X⟦n⟧, f = 0)
    (hX : classOf C v X ≠ 0) : selfExtDim k X = 0 ∨ 4 ≤ selfExtDim k X := by
  have h2 := h.selfExtDim_ne_two_of_anisotropic hq hEnd hneg hX
  obtain ⟨r, hr⟩ := h.even X
  lia

/-- A semistable object of phase `φ` has no negative self-extensions: `X⟦n⟧` has phase `φ + n`. -/
theorem hom_shift_eq_zero_of_semistable (s : Slicing C) {φ : ℝ} {X : C} (hX : s.P φ X) (n : ℤ)
    (hn : n < 0) (f : X ⟶ X⟦n⟧) : f = 0 := by
  have hn' : (n : ℝ) < 0 := by exact_mod_cast hn
  exact s.hom_vanishing φ (φ + n) _ _ (by linarith) hX ((s.shift_int C φ X n).1 hX) f

include h in
/-- **The budget of a stable object in an anisotropic lattice.** An object stable at a slicing,
with `End(E) = k` and nonzero class, has `e(E) ∈ {0} ∪ {4, 6, …}`. -/
theorem selfExtDim_eq_zero_or_four_le_of_isStable (hq : ∀ x, q x x = 0 → x = 0) (s : Slicing C)
    {φ : ℝ} {X : C} (hst : s.IsStable φ X) (hEnd : Module.finrank k (X ⟶ X) = 1)
    (hX : classOf C v X ≠ 0) : selfExtDim k X = 0 ∨ 4 ≤ selfExtDim k X :=
  h.selfExtDim_eq_zero_or_four_le_of_anisotropic hq hEnd
    (hom_shift_eq_zero_of_semistable s hst.1) hX

end CategoryTheory.Triangulated.TwoCYHypotheses
