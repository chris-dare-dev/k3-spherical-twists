/-
Copyright (c) 2026 Chris Dare. All rights reserved.
Released under the MIT license.
-/
import K3Twists.CategoryTheory.Triangulated.PostnikovInterval
import K3Twists.CategoryTheory.Triangulated.SerreFunctor.MukaiLemma
import K3Twists.CategoryTheory.Triangulated.StabilityCondition.Budget

/-!
# Self-extensions of the interval objects of a filtration

Let `0 = M₀ → ⋯ → Mₙ ≅ E` be a Postnikov tower whose factors satisfy `Hom(A_i, A_j) = 0` for
`i < j`, for instance an HN filtration. Its interval objects `E_[a, b]`
(`PostnikovTower.interval`) have factors `A_a, …, A_{b-1}`, and the octahedral triangles
`E_[a, b] → E_[a, c] → E_[b, c]` satisfy the hypothesis of Mukai's lemma. Hence, for a Mukai
budget `e` (for instance `e = dim Ext¹` on a category with Serre functor `⟦2⟧`):

* `MukaiBudget.e_interval_add_le`: `e(E_[a, b]) + e(E_[b, c]) ≤ e(E_[a, c])`;
* `MukaiBudget.e_interval_mono`: `e` is monotone on nested intervals;
* `MukaiBudget.e_interval_le`, `MukaiBudget.e_interval_eq_zero`: `e(E_[a, b]) ≤ e(E)`, so every
  interval object of a rigid object is rigid.

`selfExtDim_interval_mono`, `selfExtDim_interval_le` and `selfExtDim_interval_eq_zero_of_rigid`
are the same for `dim Ext¹` and the HN filtration of a phase predicate with no maps from higher to
lower phase.

## Tags

Mukai's lemma, interval object, subquotient, rigid object, Harder–Narasimhan filtration
-/

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated

universe w v u

namespace CategoryTheory.Triangulated

variable {C : Type u} [Category.{v} C] [HasZeroObject C] [HasShift C ℤ]
  [Preadditive C] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] [IsTriangulated C]

namespace MukaiBudget

variable (B : MukaiBudget C) {E : C} (T : PostnikovTower C E)
  (hfac : ∀ i j : Fin T.n, i < j → ∀ f : T.factor i ⟶ T.factor j, f = 0)
include hfac

/-- **Mukai's lemma along an octahedral triangle**: `e(E_[a, b]) + e(E_[b, c]) ≤ e(E_[a, c])`. -/
theorem e_interval_add_le (a b c : ℕ) (hab : a ≤ b) (hbc : b ≤ c) (hc : c ≤ T.n) :
    B.e (T.interval a b hab (hbc.trans hc)) + B.e (T.interval b c hbc hc) ≤
      B.e (T.interval a c (hab.trans hbc) hc) :=
  B.mukai _ (T.intervalOctahedron_dist a b c hab hbc hc)
    (T.interval_hom_eq_zero hfac a b c hab hbc hc)

/-- **The budget is monotone on nested intervals**: `e(E_[j, k]) ≤ e(E_[j', k'])` for
`j' ≤ j ≤ k ≤ k'`. -/
theorem e_interval_mono {j k j' k' : ℕ} (hj : j' ≤ j) (hjk : j ≤ k) (hk : k ≤ k')
    (hk' : k' ≤ T.n) :
    B.e (T.interval j k hjk (hk.trans hk')) ≤
      B.e (T.interval j' k' (hj.trans (hjk.trans hk)) hk') :=
  calc B.e (T.interval j k hjk (hk.trans hk'))
      ≤ B.e (T.interval j' k (hj.trans hjk) (hk.trans hk')) :=
        (Nat.le_add_left _ _).trans (B.e_interval_add_le T hfac j' j k hj hjk (hk.trans hk'))
    _ ≤ B.e (T.interval j' k' (hj.trans (hjk.trans hk)) hk') :=
        (Nat.le_add_right _ _).trans (B.e_interval_add_le T hfac j' k k' (hj.trans hjk) hk hk')

/-- **An interval object has at most the budget of the object**: `e(E_[j, k]) ≤ e(E)`. -/
theorem e_interval_le {j k : ℕ} (hjk : j ≤ k) (hk : k ≤ T.n) :
    B.e (T.interval j k hjk hk) ≤ B.e E :=
  (B.e_interval_mono T hfac (Nat.zero_le j) hjk hk le_rfl).trans
    (B.e_iso (T.intervalTopIso)).le

/-- **The interval objects of a rigid object are rigid.** -/
theorem e_interval_eq_zero (hE : B.e E = 0) {j k : ℕ} (hjk : j ≤ k) (hk : k ≤ T.n) :
    B.e (T.interval j k hjk hk) = 0 :=
  Nat.eq_zero_of_le_zero (hE ▸ B.e_interval_le T hfac hjk hk)

end MukaiBudget

section SelfExt

variable {k : Type w} [Field k] [Linear k C] [SerreFunctor.HomFinite k C]
  (D : SerreFunctor.SerreFunctorData k C) (e : D.S ≅ shiftFunctor C (2 : ℤ))
  {P : ℝ → ObjectProperty C}
  (hvan : ∀ φ₁ φ₂ A B, φ₂ < φ₁ → P φ₁ A → P φ₂ B → ∀ f : A ⟶ B, f = 0)
  {E : C} (F : HNFiltration C P E)
include hvan

omit [IsTriangulated C] in
/-- The factors of an HN filtration have no maps from an earlier to a later factor. -/
theorem HNFiltration.factor_hom_eq_zero_of_lt (i j : Fin F.n) (hij : i < j)
    (f : F.factor i ⟶ F.factor j) : f = 0 :=
  hvan (F.φ i) (F.φ j) _ _ (F.hφ hij) (F.semistable i) (F.semistable j) f

include e

/-- **`dim Ext¹` is monotone on the intervals of an HN filtration.** -/
theorem selfExtDim_interval_mono {a b a' b' : ℕ} (ha : a' ≤ a) (hab : a ≤ b) (hb : b ≤ b')
    (hb' : b' ≤ F.n) :
    selfExtDim k (F.interval a b hab (hb.trans hb')) ≤
      selfExtDim k (F.interval a' b' (ha.trans (hab.trans hb)) hb') :=
  (mukaiBudgetOfSerre k D e).e_interval_mono F.toPostnikovTower
    (HNFiltration.factor_hom_eq_zero_of_lt hvan F) ha hab hb hb'

/-- **An interval object of an HN filtration has at most the self-extensions of the object.** -/
theorem selfExtDim_interval_le {a b : ℕ} (hab : a ≤ b) (hb : b ≤ F.n) :
    selfExtDim k (F.interval a b hab hb) ≤ selfExtDim k E :=
  (mukaiBudgetOfSerre k D e).e_interval_le F.toPostnikovTower
    (HNFiltration.factor_hom_eq_zero_of_lt hvan F) hab hb

/-- **Every interval object of the HN filtration of a rigid object is rigid.** -/
theorem selfExtDim_interval_eq_zero_of_rigid (hE : selfExtDim k E = 0) {a b : ℕ} (hab : a ≤ b)
    (hb : b ≤ F.n) : selfExtDim k (F.interval a b hab hb) = 0 :=
  Nat.eq_zero_of_le_zero (hE ▸ selfExtDim_interval_le D e hvan F hab hb)

end SelfExt

end CategoryTheory.Triangulated
