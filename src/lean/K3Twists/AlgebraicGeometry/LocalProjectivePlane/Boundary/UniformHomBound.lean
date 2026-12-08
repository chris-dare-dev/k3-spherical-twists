/-
Copyright (c) 2026 Chris Dare. All rights reserved.
Released under the MIT license.
-/
import K3Twists.AlgebraicGeometry.LocalProjectivePlane.Boundary.HomBounds

/-!
# Uniform Hom bounds over exceptional bundles

For an exceptional bundle `V` on the projective plane and an object `E` of the local projective
plane put `a_V(E) = dim Hom^•(π_* E, V) / rk V` and `c_V(E) = dim Hom^•(i_* V, E) / rk V`. Part (a)
of the lemma on Hom bounds says that for fixed `E` both are bounded over the exceptional bundles
of rank at least two whose slope lies in a bounded set. This file proves the categorical part of
that argument; the facts about the plane enter as hypotheses.

The argument counts how many generators it takes to build an object. `BuildsIn G n X` says that
`X` is built from the objects of `G` by `n` uses of a generator, with shifts, isomorphisms and
cones in between. The total dimension `c(X) = Σ_j dim Hom(X, Y⟦j⟧)` is unchanged by shifts and
isomorphisms and subadditive on cones, so `c(X) ≤ n · max_{g ∈ G} c(g)`
(`CategoryTheory.Pretriangulated.homTotal_le_of_buildsIn`).

On the plane, take for `G` the three line bundles `𝒪(l), 𝒪(l + 1), 𝒪(l + 2)`. They generate
`D^b(P²)`, so `π_* E` is built from them in some number `n_l` of steps. If `V` is exceptional of
rank at least two and slope `μ` with `μ < l < μ + 3`, Riemann–Roch gives
`dim Hom^•(𝒪(l + i), V) ≤ rk V` (Bayer–Macrì, arXiv:0912.0043, Section 2). A bounded set of slopes
needs only finitely many `l`, so `a_V(E) ≤ max_l n_l`
(`CategoryTheory.Pretriangulated.exists_homTotal_le_mul`). For `c_V`, the sequence
`0 → π^* V(3) → π^* V → i_* V → 0` on the local plane, adjunction and Serre duality on the plane
give `c_V(E) ≤ a_V(E) + a_{V(-3)}(E)`, and `V(-3)` is exceptional of slope `μ - 3`
(`CategoryTheory.Pretriangulated.exists_homTotal_le_mul_of_triangle`).

## Main definitions

* `CategoryTheory.Pretriangulated.homTotal`: the total dimension of `Hom^•(X, Y)`.
* `CategoryTheory.Pretriangulated.BuildsIn`: `X` is built from `G` with `n` generators.

## Main results

* `CategoryTheory.Pretriangulated.homTotal_le_of_buildsIn`: `c(X) ≤ n · M` when `X` is built
  from `G` with `n` generators and `c ≤ M` on `G`.
* `CategoryTheory.Pretriangulated.exists_homTotal_le_mul`: the uniform bound for `a_V`.
* `CategoryTheory.Pretriangulated.exists_homTotal_le_mul_of_triangle`: the uniform bound for
  `c_V`.

## Tags

exceptional bundle, projective plane, total Hom dimension, generators
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits Module

namespace CategoryTheory.Pretriangulated

/-- `BuildsIn G n X`: the object `X` is built from the objects of `G` with `n` uses of a
generator. Zero objects take none and a generator takes one; shifts and isomorphisms keep the
count, and the third object of a distinguished triangle takes the sum of the counts of the other
two. -/
inductive BuildsIn {C : Type*} [Category C] [HasZeroObject C] [HasShift C ℤ] [Preadditive C]
    [∀ n : ℤ, (CategoryTheory.shiftFunctor C n).Additive] [Pretriangulated C] (G : Set C) :
    ℕ → C → Prop
  | zero {X : C} : IsZero X → BuildsIn G 0 X
  | of_mem {X : C} : X ∈ G → BuildsIn G 1 X
  | shift {n : ℕ} {X : C} (a : ℤ) : BuildsIn G n X → BuildsIn G n (X⟦a⟧)
  | iso {n : ℕ} {X Y : C} : BuildsIn G n X → (X ≅ Y) → BuildsIn G n Y
  | cone {m n : ℕ} {T : Triangle C} : T ∈ distTriang C → BuildsIn G m T.obj₁ →
      BuildsIn G n T.obj₂ → BuildsIn G (m + n) T.obj₃

variable (k : Type*) [Field k] {C : Type*} [Category C] [Preadditive C] [HasShift C ℤ]
  [Linear k C] [HasZeroObject C] [∀ n : ℤ, (CategoryTheory.shiftFunctor C n).Additive]
  [Pretriangulated C] [∀ a : ℤ, (CategoryTheory.shiftFunctor C a).Linear k]
  [∀ (X Y : C) (j : ℤ), FiniteDimensional k (ShiftedHom X Y j)]
  (hfin : ∀ X Y : C, (Function.support fun j : ℤ ↦ finrank k (ShiftedHom X Y j)).Finite)

/-- The total dimension `Σ_j dim Hom(X, Y⟦j⟧)` of `Hom^•(X, Y)`. -/
def homTotal (X Y : C) : ℕ := (homDim k X Y (hfin X Y)).poincareOne

omit [HasZeroObject C] [∀ n : ℤ, (CategoryTheory.shiftFunctor C n).Additive]
  [Pretriangulated C] [∀ a : ℤ, (CategoryTheory.shiftFunctor C a).Linear k]
  [∀ (X Y : C) (j : ℤ), FiniteDimensional k (ShiftedHom X Y j)] in
lemma homTotal_of_isZero {X : C} (hX : IsZero X) (Y : C) : homTotal k hfin X Y = 0 := by
  have h0 : homDim k X Y (hfin X Y) = 0 := by
    ext j
    haveI : Subsingleton (X ⟶ Y⟦j⟧) := ⟨hX.eq_of_src⟩
    exact finrank_zero_of_subsingleton
  unfold homTotal Finsupp.poincareOne
  rw [h0, Finsupp.sum_zero_index]

omit [HasZeroObject C] [∀ n : ℤ, (CategoryTheory.shiftFunctor C n).Additive]
  [Pretriangulated C] [∀ a : ℤ, (CategoryTheory.shiftFunctor C a).Linear k]
  [∀ (X Y : C) (j : ℤ), FiniteDimensional k (ShiftedHom X Y j)] in
lemma homTotal_iso {X X' : C} (e : X ≅ X') (Y : C) :
    homTotal k hfin X Y = homTotal k hfin X' Y := by
  have h : homDim k X Y (hfin X Y) = homDim k X' Y (hfin X' Y) := by
    ext j
    exact (Linear.homCongr k e (Iso.refl (Y⟦j⟧))).finrank_eq
  unfold homTotal
  rw [h]

omit [HasZeroObject C] [Pretriangulated C]
  [∀ (X Y : C) (j : ℤ), FiniteDimensional k (ShiftedHom X Y j)] in
lemma homTotal_shift (X Y : C) (a : ℤ) : homTotal k hfin (X⟦a⟧) Y = homTotal k hfin X Y :=
  Triangle.poincareOne_homDim_shift k Y X a (hfin X Y) (hfin _ Y)

/-- The total dimension of `Hom^•(-, Y)` is subadditive on the third object of a triangle. -/
lemma homTotal_obj₃_le {T : Triangle C} (hT : T ∈ distTriang C) (Y : C) :
    homTotal k hfin T.obj₃ Y ≤ homTotal k hfin T.obj₁ Y + homTotal k hfin T.obj₂ Y := by
  have h := Triangle.abs_poincareOne_homDim_sub_le_contravariant k Y (hfin _ Y) (hfin _ Y)
    (hfin _ Y) hT
  rw [abs_le] at h
  unfold homTotal
  omega

/-- **The count bound.** If `X` is built from `G` with `n` generators and
`dim Hom^•(g, Y) ≤ M` for every `g ∈ G`, then `dim Hom^•(X, Y) ≤ n M`. -/
theorem homTotal_le_of_buildsIn {G : Set C} {n : ℕ} {X : C} (hX : BuildsIn G n X) (Y : C)
    {M : ℕ} (hG : ∀ g ∈ G, homTotal k hfin g Y ≤ M) : homTotal k hfin X Y ≤ n * M := by
  induction hX with
  | zero h => rw [homTotal_of_isZero k hfin h]; exact Nat.zero_le _
  | of_mem h => simpa using hG _ h
  | shift a _ ih => rwa [homTotal_shift k hfin]
  | iso _ e ih => rwa [← homTotal_iso k hfin e]
  | cone hT _ _ ih₁ ih₂ =>
    have := homTotal_obj₃_le k hfin hT Y
    rw [add_mul]
    omega

/-- **The uniform bound for `a_V`** (part (a) of the lemma on Hom bounds, first half). Let `G w`,
for `w` in a finite set `W` of windows, be sets of generators, and let `X` be built from each of
them. Let `V i` be objects with weights `r i` such that each `V i` has a window `win i` on whose
generators `dim Hom^•(g, V i) ≤ r i`. Then `dim Hom^•(X, V i) ≤ N r i` for one `N` and all `i`.
On the plane, `X = π_* E`, the windows are the integers `l` with `G l = {𝒪(l), 𝒪(l+1), 𝒪(l+2)}`
met by the slopes in a bounded set, and `r i` is the rank, so that `a_{V i}(E) ≤ N`. -/
theorem exists_homTotal_le_mul {ι W : Type*} [Fintype W] (G : W → Set C) (X : C)
    (hX : ∀ w, ∃ n, BuildsIn (G w) n X) (V : ι → C) (r : ι → ℕ) (win : ι → W)
    (hV : ∀ i, ∀ g ∈ G (win i), homTotal k hfin g (V i) ≤ r i) :
    ∃ N : ℕ, ∀ i, homTotal k hfin X (V i) ≤ N * r i := by
  choose n hn using hX
  refine ⟨∑ w, n w, fun i => ?_⟩
  calc homTotal k hfin X (V i) ≤ n (win i) * r i :=
        homTotal_le_of_buildsIn k hfin (hn (win i)) (V i) (hV i)
    _ ≤ (∑ w, n w) * r i := Nat.mul_le_mul_right _
        (Finset.single_le_sum (fun w _ => Nat.zero_le (n w)) (Finset.mem_univ (win i)))

/-- **The uniform bound for `c_V`** (part (a), second half). Let `T i` be distinguished
triangles whose first two terms have, against `E`, the total dimensions of `Hom^•(X, V i)` and
`Hom^•(X, V' i)`, where `V` and `V'` both satisfy the hypotheses of `exists_homTotal_le_mul`
with the same weights. Then `dim Hom^•((T i).obj₃, E) ≤ N r i` for one `N` and all `i`. On the
local plane `T i` is the sequence `0 → π^* V(3) → π^* V → i_* V → 0`, `V' = V(-3)`, and the two
equalities are adjunction and Serre duality on the plane, so that `c_V(E) ≤ N`. -/
theorem exists_homTotal_le_mul_of_triangle {ι W : Type*} [Fintype W] (G : W → Set C) (X : C)
    (hX : ∀ w, ∃ n, BuildsIn (G w) n X) (V V' : ι → C) (r : ι → ℕ) (win win' : ι → W)
    (hV : ∀ i, ∀ g ∈ G (win i), homTotal k hfin g (V i) ≤ r i)
    (hV' : ∀ i, ∀ g ∈ G (win' i), homTotal k hfin g (V' i) ≤ r i)
    (T : ι → Triangle C) (hT : ∀ i, T i ∈ distTriang C) (E : C)
    (h₁ : ∀ i, homTotal k hfin (T i).obj₁ E = homTotal k hfin X (V i))
    (h₂ : ∀ i, homTotal k hfin (T i).obj₂ E = homTotal k hfin X (V' i)) :
    ∃ N : ℕ, ∀ i, homTotal k hfin (T i).obj₃ E ≤ N * r i := by
  obtain ⟨N, hN⟩ := exists_homTotal_le_mul k hfin G X hX V r win hV
  obtain ⟨N', hN'⟩ := exists_homTotal_le_mul k hfin G X hX V' r win' hV'
  refine ⟨N + N', fun i => ?_⟩
  have h := homTotal_obj₃_le k hfin (hT i) E
  rw [h₁ i, h₂ i] at h
  have := hN i
  have := hN' i
  rw [add_mul]
  omega

end CategoryTheory.Pretriangulated
