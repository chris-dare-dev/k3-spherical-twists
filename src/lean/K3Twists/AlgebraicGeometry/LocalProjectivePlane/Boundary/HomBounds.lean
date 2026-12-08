/-
Copyright (c) 2026 Chris Dare. All rights reserved.
Released under the MIT license.
-/
import K3Twists.AlgebraicGeometry.ProjectivePlane.ExceptionalTower
import K3Twists.CategoryTheory.Triangulated.TwistTower

/-!
# Hom bounds along a tower of exceptional bundles

For an exceptional bundle `V` on the projective plane and a fixed object `S` of `D^b(P²)` (the
push-forward `π_* E` of an object `E` of the local projective plane), put
`a_V = dim Hom^•(S, V) / rk V`. Along a tower of exceptional bundles `(A, V_{j+1}, V_j)` the left
mutation of the collection at its first term gives a short exact sequence

  `0 → K_j → A^{⊕ 3 r_j} → V_{j+1} → 0`

with `K_j` exceptional of rank `r_{j-1}`
(`AlgebraicGeometry.ProjectivePlane.ExceptionalTower.rank_kernel`; Bayer–Macrì,
arXiv:0912.0043, Remark 6.2). This file proves the bound

  `|r_{j+1} a_{V_{j+1}} - 3 R r_j a_A| ≤ r_{j-1} a_{K_j}`

from the long exact sequence of `Hom^•(S, -)` on the triangle of that sequence: the total
dimension of each term is at most the sum of the other two
(`CategoryTheory.Pretriangulated.Triangle.abs_poincareOne_homDim_sub_le`). The same bound holds
for the second family `c_V = dim Hom^•(i_* V, E) / rk V`, from the contravariant functor
`Hom^•(-, E)` on the push-forward of that triangle
(`CategoryTheory.Pretriangulated.Triangle.abs_poincareOne_homDim_sub_le_contravariant`, which
needs the shift by one to be `k`-linear). The additivity
`dim Hom^•(S, A^{⊕ n}) = n dim Hom^•(S, A)`, and its contravariant form, is taken as a
hypothesis.

## Main results

* `CategoryTheory.Pretriangulated.Triangle.abs_poincareOne_homDim_sub_le`: in a distinguished
  triangle `K → A' → V → K⟦1⟧`, `|h(V) - h(A')| ≤ h(K)` for the total dimension `h` of
  `Hom^•(S, -)`.
* `CategoryTheory.Pretriangulated.Triangle.abs_poincareOne_homDim_sub_le_contravariant`: the
  same for the total dimension of `Hom^•(-, E)`.
* `AlgebraicGeometry.ProjectivePlane.ExceptionalTower.abs_homBound_sub_le`: the bound along a
  tower.
* `AlgebraicGeometry.ProjectivePlane.ExceptionalTower.abs_homBound_sub_le_of_triangle`: the
  bound for `a_V` from a triangle; the bound for `c_V` is
  `ExceptionalTower.abs_homBound_sub_le_of_triangle_contravariant`.

## Tags

exceptional bundle, projective plane, total Hom dimension, mutation
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits Module

namespace CategoryTheory.Pretriangulated.Triangle

variable (k : Type*) [Field k] {C : Type*} [Category C] [Preadditive C] [HasShift C ℤ]
  [Linear k C] [HasZeroObject C] [∀ n : ℤ, (CategoryTheory.shiftFunctor C n).Additive]
  [Pretriangulated C] {T : Triangle C} (S : C)
  [∀ j : ℤ, FiniteDimensional k (ShiftedHom S T.obj₁ j)]
  [∀ j : ℤ, FiniteDimensional k (ShiftedHom S T.obj₂ j)]
  [∀ j : ℤ, FiniteDimensional k (ShiftedHom S T.obj₃ j)]
  (h₁ : (Function.support fun j : ℤ ↦ finrank k (ShiftedHom S T.obj₁ j)).Finite)
  (h₂ : (Function.support fun j : ℤ ↦ finrank k (ShiftedHom S T.obj₂ j)).Finite)
  (h₃ : (Function.support fun j : ℤ ↦ finrank k (ShiftedHom S T.obj₃ j)).Finite)

/-- **The third term against the second.** In a distinguished triangle `T₁ → T₂ → T₃ → T₁⟦1⟧`,
the total dimensions `h` of `Hom^•(S, -)` satisfy `|h(T₃) - h(T₂)| ≤ h(T₁)`: by the long exact
sequence `h(T₂) + 2ρ = h(T₁) + h(T₃)` with `ρ` the total rank of the connecting maps, and
`ρ ≤ h(T₁)`. -/
theorem abs_poincareOne_homDim_sub_le (hT : T ∈ distTriang C) :
    |((homDim k S T.obj₃ h₃).poincareOne : ℤ) - (homDim k S T.obj₂ h₂).poincareOne| ≤
      (homDim k S T.obj₁ h₁).poincareOne := by
  have e := poincareOne_homDim_add_two_mul k S h₁ h₂ h₃ hT
  have c := connectingTotal_le_obj₁ k S h₁ h₃ hT
  rw [abs_le]
  constructor <;> omega

/-! ### The contravariant bound -/

section Contravariant

variable (k : Type*) [Field k] {C : Type*} [Category C] [Preadditive C] [HasShift C ℤ]
  [Linear k C] [HasZeroObject C] [∀ n : ℤ, (CategoryTheory.shiftFunctor C n).Additive]
  [Pretriangulated C] (E : C)

/-- In each degree, `dim Hom(T₂, E⟦j⟧) ≤ dim Hom(T₁, E⟦j⟧) + dim Hom(T₃, E⟦j⟧)` for a
distinguished triangle `T`, by exactness of `Hom(T₃, -) → Hom(T₂, -) → Hom(T₁, -)`
(`Pretriangulated.Triangle.yoneda_exact₂`). -/
lemma finrank_shiftedHom_obj₂_le_add {T : Triangle C} (hT : T ∈ distTriang C) (j : ℤ)
    (f₁ : FiniteDimensional k (ShiftedHom T.obj₁ E j))
    (f₂ : FiniteDimensional k (ShiftedHom T.obj₂ E j))
    (f₃ : FiniteDimensional k (ShiftedHom T.obj₃ E j)) :
    finrank k (ShiftedHom T.obj₂ E j) ≤
      finrank k (ShiftedHom T.obj₁ E j) + finrank k (ShiftedHom T.obj₃ E j) := by
  let f : (T.obj₃ ⟶ E⟦j⟧) →ₗ[k] (T.obj₂ ⟶ E⟦j⟧) := Linear.leftComp k _ T.mor₂
  let g : (T.obj₂ ⟶ E⟦j⟧) →ₗ[k] (T.obj₁ ⟶ E⟦j⟧) := Linear.leftComp k _ T.mor₁
  have hker : LinearMap.ker g ≤ LinearMap.range f := fun u hu => by
    obtain ⟨v, hv⟩ := T.yoneda_exact₂ hT u (LinearMap.mem_ker.mp hu)
    exact ⟨v, hv.symm⟩
  have e1 := LinearMap.finrank_range_add_finrank_ker g
  have e2 := Submodule.finrank_mono hker
  have e3 := LinearMap.finrank_range_le f
  have e4 := Submodule.finrank_le (LinearMap.range g)
  change finrank k (T.obj₂ ⟶ E⟦j⟧) ≤ finrank k (T.obj₁ ⟶ E⟦j⟧) + finrank k (T.obj₃ ⟶ E⟦j⟧)
  omega

/-- `Hom(X, E⟦i⟧) ≃ Hom(X⟦a⟧, E⟦i + a⟧)`, by the shift functor, which is `k`-linear by
hypothesis. -/
def shiftedHomShiftEquiv (X : C) (a : ℤ) [(CategoryTheory.shiftFunctor C a).Linear k]
    (i j : ℤ) (h : i + a = j) :
    ShiftedHom X E i ≃ₗ[k] ShiftedHom (X⟦a⟧) E j :=
  (LinearEquiv.ofBijective ((CategoryTheory.shiftFunctor C a).mapLinearMap k)
    ⟨Functor.map_injective _, Functor.map_surjective _⟩).trans
    (Linear.homCongr k (Iso.refl _)
      ((CategoryTheory.shiftFunctorAdd' C i a j h).app E).symm)

omit [HasZeroObject C] [Pretriangulated C] in
lemma support_finrank_shiftedHom_shift_finite (X : C) (a : ℤ)
    [(CategoryTheory.shiftFunctor C a).Linear k]
    (hX : (Function.support fun j : ℤ ↦ finrank k (ShiftedHom X E j)).Finite) :
    (Function.support fun j : ℤ ↦ finrank k (ShiftedHom (X⟦a⟧) E j)).Finite := by
  refine (hX.image (· + a)).subset fun j hj => ⟨j - a, ?_, by simp⟩
  simp only [Function.mem_support] at hj ⊢
  rwa [(shiftedHomShiftEquiv k E X a (j - a) j (by ring)).finrank_eq]

omit [HasZeroObject C] [Pretriangulated C] in
/-- The total dimension of `Hom^•(-, E)` does not change under a shift. -/
lemma poincareOne_homDim_shift (X : C) (a : ℤ) [(CategoryTheory.shiftFunctor C a).Linear k]
    (hX : (Function.support fun j : ℤ ↦ finrank k (ShiftedHom X E j)).Finite)
    (hX' : (Function.support fun j : ℤ ↦ finrank k (ShiftedHom (X⟦a⟧) E j)).Finite) :
    (homDim k (X⟦a⟧) E hX').poincareOne = (homDim k X E hX).poincareOne := by
  have hmap : homDim k (X⟦a⟧) E hX' = Finsupp.mapDomain (· + a) (homDim k X E hX) := by
    ext j
    obtain ⟨i, rfl⟩ : ∃ i, j = i + a := ⟨j - a, by ring⟩
    rw [Finsupp.mapDomain_apply_of_injective (add_left_injective a), homDim_apply, homDim_apply]
    exact (shiftedHomShiftEquiv k E X a i (i + a) rfl).finrank_eq.symm
  rw [hmap]
  unfold Finsupp.poincareOne
  rw [Finsupp.sum_mapDomain_index (fun _ => rfl) (fun _ _ _ => rfl)]

/-- **The contravariant bound.** In a distinguished triangle `T₁ → T₂ → T₃ → T₁⟦1⟧`, the total
dimensions `c` of `Hom^•(-, E)` satisfy `|c(T₃) - c(T₂)| ≤ c(T₁)`. The bound
`c(T₂) ≤ c(T₁) + c(T₃)` is exactness at the middle term; the bound `c(T₃) ≤ c(T₂) + c(T₁)` is the
same on the rotated triangle, with `c(T₁⟦1⟧) = c(T₁)`. -/
theorem abs_poincareOne_homDim_sub_le_contravariant
    [(CategoryTheory.shiftFunctor C (1 : ℤ)).Linear k] {T : Triangle C}
    [∀ j : ℤ, FiniteDimensional k (ShiftedHom T.obj₁ E j)]
    [∀ j : ℤ, FiniteDimensional k (ShiftedHom T.obj₂ E j)]
    [∀ j : ℤ, FiniteDimensional k (ShiftedHom T.obj₃ E j)]
    (h₁ : (Function.support fun j : ℤ ↦ finrank k (ShiftedHom T.obj₁ E j)).Finite)
    (h₂ : (Function.support fun j : ℤ ↦ finrank k (ShiftedHom T.obj₂ E j)).Finite)
    (h₃ : (Function.support fun j : ℤ ↦ finrank k (ShiftedHom T.obj₃ E j)).Finite)
    (hT : T ∈ distTriang C) :
    |((homDim k T.obj₃ E h₃).poincareOne : ℤ) - (homDim k T.obj₂ E h₂).poincareOne| ≤
      (homDim k T.obj₁ E h₁).poincareOne := by
  have hA : (homDim k T.obj₂ E h₂).poincareOne ≤
      (homDim k T.obj₁ E h₁).poincareOne + (homDim k T.obj₃ E h₃).poincareOne := by
    rw [← Finsupp.poincareOne_add]
    refine TwistTowerAux.poincareOne_le_of_le fun j => ?_
    simp only [Finsupp.add_apply, homDim_apply]
    exact finrank_shiftedHom_obj₂_le_add k E hT j inferInstance inferInstance inferInstance
  have h₁' := support_finrank_shiftedHom_shift_finite k E T.obj₁ 1 h₁
  have hB : (homDim k T.obj₃ E h₃).poincareOne ≤
      (homDim k T.obj₂ E h₂).poincareOne + (homDim k (T.obj₁⟦(1 : ℤ)⟧) E h₁').poincareOne := by
    rw [← Finsupp.poincareOne_add]
    refine TwistTowerAux.poincareOne_le_of_le fun j => ?_
    simp only [Finsupp.add_apply, homDim_apply]
    exact finrank_shiftedHom_obj₂_le_add k E (T := T.rotate) (rot_of_distTriang _ hT) j
      (inferInstanceAs (FiniteDimensional k (ShiftedHom T.obj₂ E j)))
      (inferInstanceAs (FiniteDimensional k (ShiftedHom T.obj₃ E j)))
      (shiftedHomShiftEquiv k E T.obj₁ 1 (j - 1) j (by ring)).finiteDimensional
  rw [poincareOne_homDim_shift k E T.obj₁ 1 h₁ h₁'] at hB
  rw [abs_le]
  constructor <;> omega

end Contravariant

end CategoryTheory.Pretriangulated.Triangle


open CategoryTheory.Pretriangulated

namespace AlgebraicGeometry.ProjectivePlane.ExceptionalTower

variable (V : ExceptionalTower)

/-- **The Hom bound along a tower.** Let `hV`, `hA` and `hK` be the total dimensions of
`Hom^•(S, -)` at `V_{j+1}`, `A` and the kernel `K_j`, with `|hV - 3 r_j hA| ≤ hK` (the triangle
of `0 → K_j → A^{⊕ 3 r_j} → V_{j+1} → 0`, `abs_poincareOne_homDim_sub_le`). Then the normalized
dimensions `a = h / rk` satisfy `|r_{j+1} a_{V_{j+1}} - 3 R r_j a_A| ≤ r_{j-1} a_{K_j}`. Here
`j = n + 1`, so that `r_{j-1}`, `r_j`, `r_{j+1}` are `V.r n`, `V.r (n + 1)`, `V.r (n + 2)`. -/
theorem abs_homBound_sub_le (n : ℕ) {hV hA hK : ℝ}
    (h : |hV - 3 * V.r (n + 1) * hA| ≤ hK) :
    |V.r (n + 2) * (hV / V.r (n + 2)) - 3 * V.R * V.r (n + 1) * (hA / V.R)| ≤
      V.r n * (hK / V.r n) := by
  have h0 : (V.r n : ℝ) ≠ 0 := by exact_mod_cast (V.r_pos n).ne'
  have h2 : (V.r (n + 2) : ℝ) ≠ 0 := by exact_mod_cast (V.r_pos (n + 2)).ne'
  have hR : (V.R : ℝ) ≠ 0 := by exact_mod_cast (Nat.one_le_iff_ne_zero.mp V.one_le_R)
  rw [mul_div_cancel₀ _ h2, mul_div_cancel₀ _ h0,
    show 3 * (V.R : ℝ) * V.r (n + 1) * (hA / V.R) = 3 * V.r (n + 1) * hA by field_simp]
  exact h

/-- The same bound from a distinguished triangle `K → A' → W → K⟦1⟧` in a `k`-linear
pretriangulated category (for `D^b(P²)`, the triangle of the mutation sequence), with
`dim Hom^•(S, A') = 3 r_j dim Hom^•(S, A)`. -/
theorem abs_homBound_sub_le_of_triangle (k : Type*) [Field k] {C : Type*} [Category C]
    [Preadditive C] [HasShift C ℤ] [Linear k C] [HasZeroObject C]
    [∀ n : ℤ, (CategoryTheory.shiftFunctor C n).Additive] [Pretriangulated C]
    {T : Pretriangulated.Triangle C} (S A : C)
    [∀ j : ℤ, FiniteDimensional k (ShiftedHom S T.obj₁ j)]
    [∀ j : ℤ, FiniteDimensional k (ShiftedHom S T.obj₂ j)]
    [∀ j : ℤ, FiniteDimensional k (ShiftedHom S T.obj₃ j)]
    (h₁ : (Function.support fun j : ℤ ↦ finrank k (ShiftedHom S T.obj₁ j)).Finite)
    (h₂ : (Function.support fun j : ℤ ↦ finrank k (ShiftedHom S T.obj₂ j)).Finite)
    (h₃ : (Function.support fun j : ℤ ↦ finrank k (ShiftedHom S T.obj₃ j)).Finite)
    (hA : (Function.support fun j : ℤ ↦ finrank k (ShiftedHom S A j)).Finite)
    (hT : T ∈ distTriang C) (n : ℕ)
    (hsum : (homDim k S T.obj₂ h₂).poincareOne =
      3 * V.r (n + 1) * (homDim k S A hA).poincareOne) :
    |V.r (n + 2) * ((homDim k S T.obj₃ h₃).poincareOne / V.r (n + 2) : ℝ) -
        3 * V.R * V.r (n + 1) * ((homDim k S A hA).poincareOne / V.R : ℝ)| ≤
      V.r n * ((homDim k S T.obj₁ h₁).poincareOne / V.r n : ℝ) := by
  refine V.abs_homBound_sub_le n ?_
  have := Pretriangulated.Triangle.abs_poincareOne_homDim_sub_le k S h₁ h₂ h₃ hT
  rw [hsum] at this
  exact_mod_cast this

/-- The bound for the second family of numbers, `c_V = dim Hom^•(i_* V, E) / rk V`, from a
distinguished triangle `K → A' → W → K⟦1⟧` (for the local plane, the push-forward `i_*` of the
mutation sequence), with `dim Hom^•(A', E) = 3 r_j dim Hom^•(A, E)`:
`|r_{j+1} c_{V_{j+1}} - 3 R r_j c_A| ≤ r_{j-1} c_{K_j}`. -/
theorem abs_homBound_sub_le_of_triangle_contravariant (k : Type*) [Field k] {C : Type*}
    [Category C] [Preadditive C] [HasShift C ℤ] [Linear k C] [HasZeroObject C]
    [∀ n : ℤ, (CategoryTheory.shiftFunctor C n).Additive] [Pretriangulated C]
    [(CategoryTheory.shiftFunctor C (1 : ℤ)).Linear k]
    {T : Pretriangulated.Triangle C} (A E : C)
    [∀ j : ℤ, FiniteDimensional k (ShiftedHom T.obj₁ E j)]
    [∀ j : ℤ, FiniteDimensional k (ShiftedHom T.obj₂ E j)]
    [∀ j : ℤ, FiniteDimensional k (ShiftedHom T.obj₃ E j)]
    (h₁ : (Function.support fun j : ℤ ↦ finrank k (ShiftedHom T.obj₁ E j)).Finite)
    (h₂ : (Function.support fun j : ℤ ↦ finrank k (ShiftedHom T.obj₂ E j)).Finite)
    (h₃ : (Function.support fun j : ℤ ↦ finrank k (ShiftedHom T.obj₃ E j)).Finite)
    (hA : (Function.support fun j : ℤ ↦ finrank k (ShiftedHom A E j)).Finite)
    (hT : T ∈ distTriang C) (n : ℕ)
    (hsum : (homDim k T.obj₂ E h₂).poincareOne =
      3 * V.r (n + 1) * (homDim k A E hA).poincareOne) :
    |V.r (n + 2) * ((homDim k T.obj₃ E h₃).poincareOne / V.r (n + 2) : ℝ) -
        3 * V.R * V.r (n + 1) * ((homDim k A E hA).poincareOne / V.R : ℝ)| ≤
      V.r n * ((homDim k T.obj₁ E h₁).poincareOne / V.r n : ℝ) := by
  refine V.abs_homBound_sub_le n ?_
  have := Pretriangulated.Triangle.abs_poincareOne_homDim_sub_le_contravariant k E h₁ h₂ h₃ hT
  rw [hsum] at this
  exact_mod_cast this

end AlgebraicGeometry.ProjectivePlane.ExceptionalTower
