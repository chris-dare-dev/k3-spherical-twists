/-
Copyright (c) 2026 Chris Dare. All rights reserved.
Released under the MIT license.
-/
import K3Twists.Algebra.BigOperators.UnitCorners
import K3Twists.CategoryTheory.Triangulated.SphericalTwistData

/-!
# The tower of a spherical twist

Let `k` be a field, `C` a `k`-linear pretriangulated category with finite-dimensional, bounded
graded `Hom` spaces, `S` a spherical object with twist `T = T_S`, and `E`, `F` objects. Put
`F_m = T^m F` for `m ∈ ℤ` and `V_m = Hom^*(E, F_m)`, with the maps `V_m → V_{m+1}` induced by the
maps `η_m : F_m → F_{m+1}` of the twist triangles

  `Hom^*(S, F_m) ⊗ S → F_m → F_{m+1} → (Hom^*(S, F_m) ⊗ S)⟦1⟧`.

The tower `⋯ → V_{m-1} → V_m → V_{m+1} → ⋯` has **no bar of finite length**: a class that dies
somewhere to the right comes from the left (`TwistTower.ker_comp_le_range`). Write `a_m` for the
total dimension of `V_m` (`TwistTower.a`), `e_m` for the dimension of the kernel of
`V_m → V_{m+1}` (the classes that end at `m`, `TwistTower.endCount`) and `s_m` for that of the
cokernel of `V_{m-1} → V_m` (the classes that start at `m`, `TwistTower.startCount`), and
`g = h(E, S) h(S, F)`. Then `e_m + s_{m+1} = g` and `a_{m+1} - a_m = g - 2 e_m`. If moreover
`e_m` does not increase, `a` is convex and is a sum of `g` unit corners,

  `h(E, T_S^m F) = c + ∑_{i = 1}^{g} |m - j_i|`,  `c ≥ 0`,

with integer *twisting numbers* `j_i` (`TwistTower.exists_eq_add_sum_abs`), the shape of the
intersection number of two curves after `m` Dehn twists.

## The fields

The library has no spherical twist functor; the missing input is a 2-Calabi–Yau triangulated
category such as `D^b(X)` of a K3 surface with its twist functors. So the tower is data
(`TwistTower`):

* the twist triangles (Seidel–Thomas, arXiv:math/0001043), with `h(E, Hom^*(S, F_m) ⊗ S) = g`;
* for `n ≥ 0` the fibre `P_n(F_m)` of the composite `F_m → F_{m+n}`, with its triangle, and the
  octahedral triangle `P_1(F_m) → P_{n+1}(F_m) → P_n(F_{m+1})` whose third map is the connecting
  map of the twist triangle after `P_n(F_{m+1}) → F_{m+1}` (the octahedral axiom);
* the **count** `h(E, P_n(F_m)) = n g` for `E`, `F` with no summand built from `S`. It comes from
  the module structure of `Ext^*(S, F)` over `k[u]/u²`; it has no published proof and no human
  review. It is the field `SphericalTwistData.cell_count` of
  `CategoryTheory/Triangulated/SphericalTwistData.lean` along the tower.

Convexity needs one more input at each `m`, `TwistTower.OmegaVanishes`: an isomorphism
`ψ : Hom^*(E, Hom^*(S, F_m) ⊗ S) ≅ Hom^*(E, Hom^*(S, F_{m+1}) ⊗ S)`, raising degrees by one, with
`ι_{m+1} ∘ ψ ∘ δ_m = 0`. In a 2-Calabi–Yau category it holds whenever `E` is not a shift of
`F_{m+1}`: `ψ` sends a basis `b_j` of `Hom^*(S, F_m)` to the classes `b̂_j` with
`δ_i b̂_j = u δ_{ij}`, and the composite is `f ↦ Ω ∘ f` for a class
`Ω ∈ Hom²(F_{m+1}, F_{m+1})`, which kills every map from an object that is not a shift of
`F_{m+1}` by Serre duality and sphericity of `F_{m+1}`. That argument comes from the notes, read
by two AI readers, with no published proof and no human review. When `E` is a shift of `F_{m+1}`
the hypothesis `a_{m+1} ≤ g` replaces it
(`TwistTower.endCount_add_startCount_le_of_le`).

## Main results

* `TwistTower.ker_comp_le_range`: **no class dies without a past**,
  `ker(V_{m+1} → V_{m+1+n}) ⊂ im(V_m → V_{m+1})`, in every degree;
* `TwistTower.endCount_add_startCount`, `TwistTower.a_succ_sub`: `e_m + s_{m+1} = g` and
  `a_{m+1} - a_m = g - 2 e_m`;
* `TwistTower.abs_a_add_sub_le`: the run bound `|a_{m+n} - n g| ≤ a_m`;
* `TwistTower.both_directions`: `a_n + a_{-j} ≥ (n + j) g`;
* `TwistTower.kerDim_succ_le`: **the graded form**, `dim ker(V_{m+1} → V_{m+2})` in degree
  `j + 1` is at most `dim ker(V_m → V_{m+1})` in degree `j`;
* `TwistTower.endCount_antitone`, `TwistTower.convex`: `e_m` does not increase and `a` is convex;
* `TwistTower.exists_eq_add_sum_abs`: **the formula** `a_m = c + ∑ |m - j_i|`, `c ≥ 0`,
  `e_m = #{i : j_i > m}`.
-/

noncomputable section

open CategoryTheory Limits Module

namespace CategoryTheory.Pretriangulated

/-! ### Two facts about total dimensions -/

namespace TwistTowerAux

/-- Moving a family by one degree does not change its total. -/
lemma poincareOne_mapDomain_add_one (f : ℤ →₀ ℕ) :
    (Finsupp.mapDomain (· + 1) f).poincareOne = f.poincareOne := by
  unfold Finsupp.poincareOne
  rw [Finsupp.sum_mapDomain_index (fun _ => rfl) (fun _ _ _ => rfl)]

lemma mapDomain_add_one_apply (f : ℤ →₀ ℕ) (j : ℤ) :
    Finsupp.mapDomain (· + 1) f (j + 1) = f j :=
  Finsupp.mapDomain_apply_of_injective (add_left_injective 1) f j

lemma poincareOne_le_of_le {f g : ℤ →₀ ℕ} (h : ∀ j, f j ≤ g j) :
    f.poincareOne ≤ g.poincareOne :=
  SphericalTwistData.poincareOne_le_of_le h

lemma eq_zero_of_poincareOne_eq_zero {f : ℤ →₀ ℕ} (h : f.poincareOne = 0) (j : ℤ) : f j = 0 := by
  by_contra hj
  have hmem : j ∈ f.support := Finsupp.mem_support_iff.2 hj
  have : f j ≤ f.poincareOne := by
    unfold Finsupp.poincareOne Finsupp.sum
    exact Finset.single_le_sum (f := fun j => f j) (fun _ _ => Nat.zero_le _) hmem
  omega

end TwistTowerAux

open TwistTowerAux

/-! ### Distinguished triangles: the connecting total against the first term -/

namespace Triangle

variable (k : Type*) [Field k] {C : Type*} [Category C] [Preadditive C] [HasShift C ℤ]
  [Linear k C] [HasZeroObject C] [∀ n : ℤ, (CategoryTheory.shiftFunctor C n).Additive]
  [Pretriangulated C] {T : Triangle C} (S : C)
  [∀ j : ℤ, FiniteDimensional k (ShiftedHom S T.obj₁ j)]
  [∀ j : ℤ, FiniteDimensional k (ShiftedHom S T.obj₂ j)]
  [∀ j : ℤ, FiniteDimensional k (ShiftedHom S T.obj₃ j)]
  (h₁ : (Function.support fun j : ℤ ↦ finrank k (ShiftedHom S T.obj₁ j)).Finite)
  (h₂ : (Function.support fun j : ℤ ↦ finrank k (ShiftedHom S T.obj₂ j)).Finite)
  (h₃ : (Function.support fun j : ℤ ↦ finrank k (ShiftedHom S T.obj₃ j)).Finite)

omit [∀ j : ℤ, FiniteDimensional k (ShiftedHom S T.obj₂ j)] in
/-- In degree `j + 1`, `dim Hom(S, T₁⟦j+1⟧) = rk δ_j + rk (T.mor₁)_*`. -/
lemma homDim_obj₁_succ (hT : T ∈ distTriang C) (j : ℤ) :
    homDim k S T.obj₁ h₁ (j + 1) =
      T.connectingRank k S h₃ j + finrank k (LinearMap.range (T.homMor₁ k S (j + 1))) := by
  simp only [homDim_apply, connectingRank_apply]
  rw [range_homConnecting k S hT j]
  have := LinearMap.finrank_range_add_finrank_ker (T.homMor₁ k S (j + 1))
  omega

omit [∀ j : ℤ, FiniteDimensional k (ShiftedHom S T.obj₂ j)] in
/-- The connecting total is at most the total of the first term. -/
theorem connectingTotal_le_obj₁ (hT : T ∈ distTriang C) :
    (T.connectingRank k S h₃).poincareOne ≤ (homDim k S T.obj₁ h₁).poincareOne := by
  rw [← poincareOne_mapDomain_add_one]
  refine poincareOne_le_of_le fun j => ?_
  obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by ring⟩
  rw [mapDomain_add_one_apply, homDim_obj₁_succ k S h₁ h₃ hT]
  omega

/-- The total of the first term is at most the connecting total plus the total of the second. -/
theorem obj₁_le_connectingTotal_add (hT : T ∈ distTriang C) :
    (homDim k S T.obj₁ h₁).poincareOne ≤
      (T.connectingRank k S h₃).poincareOne + (homDim k S T.obj₂ h₂).poincareOne := by
  rw [← poincareOne_mapDomain_add_one (T.connectingRank k S h₃), ← Finsupp.poincareOne_add]
  refine poincareOne_le_of_le fun j => ?_
  obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by ring⟩
  rw [Finsupp.add_apply, mapDomain_add_one_apply, homDim_obj₁_succ k S h₁ h₃ hT]
  have := Submodule.finrank_le (LinearMap.range (T.homMor₁ k S (i + 1)))
  simp only [homDim_apply]
  omega

end Triangle

/-! ### The tower -/

section Comp

variable {C : Type*} [Category C]

/-- The composite `F_m → F_{m+n}` of `n` consecutive maps `η` of a tower. -/
def towerComp (F : ℤ → C) (η : ∀ m, F m ⟶ F (m + 1)) (m : ℤ) : (n : ℕ) → (F m ⟶ F (m + n))
  | 0 => eqToHom (congrArg F (by simp))
  | n + 1 => towerComp F η m n ≫ η (m + n) ≫ eqToHom (congrArg F (by push_cast; ring))

lemma eqToHom_comp_tower {F : ℤ → C} (η : ∀ m, F m ⟶ F (m + 1)) {a b : ℤ} (h : a = b) :
    eqToHom (congrArg F h) ≫ η b = η a ≫ eqToHom (congrArg F (congrArg (· + 1) h)) := by
  subst h
  simp

lemma towerComp_one (F : ℤ → C) (η : ∀ m, F m ⟶ F (m + 1)) (m : ℤ) :
    towerComp F η m 1 = η m ≫ eqToHom (congrArg F (by push_cast; ring)) := by
  simp only [towerComp]
  rw [← Category.assoc, eqToHom_comp_tower η (show m = m + ((0 : ℕ) : ℤ) by simp)]
  simp

end Comp

variable (k : Type*) [Field k] (C : Type*) [Category C] [Preadditive C] [HasShift C ℤ]
  [Linear k C] [HasZeroObject C] [∀ n : ℤ, (CategoryTheory.shiftFunctor C n).Additive]
  [Pretriangulated C] [∀ (X Y : C) (j : ℤ), FiniteDimensional k (ShiftedHom X Y j)]

/-- **The tower of a twist.** A test object `E`, a spherical object `S`, the objects
`F_m = T_S^m F` with their twist triangles `W_m → F_m → F_{m+1} → W_m⟦1⟧`,
`W_m = Hom^*(S, F_m) ⊗ S`, the fibres `P_n(F_m)` of the composites `F_m → F_{m+n}`, the octahedral
triangles that relate them, and the counts `h(E, W_m) = g` and `h(E, P_n(F_m)) = n g`,
`g = h(E, S) h(S, F)`. -/
structure TwistTower where
  /-- Graded `Hom` spaces are bounded. -/
  support_finite : ∀ X Y : C, (Function.support fun j : ℤ ↦ finrank k (ShiftedHom X Y j)).Finite
  /-- The spherical object. -/
  S : C
  /-- The test object. -/
  E : C
  /-- `F_m = T_S^m F`. -/
  F : ℤ → C
  /-- `W_m = Hom^*(S, F_m) ⊗ S`. -/
  W : ℤ → C
  /-- The evaluation `W_m → F_m`. -/
  ι : ∀ m, W m ⟶ F m
  /-- `η_m : F_m → F_{m+1}`. -/
  η : ∀ m, F m ⟶ F (m + 1)
  /-- The connecting map `F_{m+1} → W_m⟦1⟧`. -/
  δ : ∀ m, F (m + 1) ⟶ (W m)⟦(1 : ℤ)⟧
  /-- The twist triangle (Seidel–Thomas, arXiv:math/0001043). -/
  twist_distinguished : ∀ m, Triangle.mk (ι m) (η m) (δ m) ∈ distTriang C
  /-- `h(E, Hom^*(S, F_m) ⊗ S) = h(E, S) h(S, F_m)`, and `h(S, F_m) = h(S, F)` because
  `T_S^{-m} S = S⟦m⟧`. -/
  count_W : ∀ m, (homDim k E (W m) (support_finite _ _)).poincareOne =
    (homDim k E S (support_finite _ _)).poincareOne *
      (homDim k S (F 0) (support_finite _ _)).poincareOne
  /-- The fibre `P_n(F_m)` of `F_m → F_{m+n}`. -/
  P : ℤ → ℕ → C
  /-- `P_n(F_m) → F_m`. -/
  π : ∀ (m : ℤ) (n : ℕ), P m n ⟶ F m
  /-- `F_{m+n} → P_n(F_m)⟦1⟧`. -/
  ε : ∀ (m : ℤ) (n : ℕ), F (m + n) ⟶ (P m n)⟦(1 : ℤ)⟧
  /-- The triangle of the fibre of the composite `F_m → F_{m+n}`. -/
  fibre_distinguished : ∀ (m : ℤ) (n : ℕ),
    Triangle.mk (π m n) (towerComp F η m n) (ε m n) ∈ distTriang C
  /-- **The count** `h(E, P_n(F_m)) = n h(E, S) h(S, F)` for `E`, `F` with no summand built from
  `S`: `P_n(F_m)` is a sum of `h(S, F)` strings of `n` shifts of `S` whose differential vanishes
  against `E`. From the notes: no published proof and no human review. -/
  count_P : ∀ (m : ℤ) (n : ℕ), (homDim k E (P m n) (support_finite _ _)).poincareOne =
    n * ((homDim k E S (support_finite _ _)).poincareOne *
      (homDim k S (F 0) (support_finite _ _)).poincareOne)
  /-- `P_1(F_m) = W_m → P_{n+1}(F_m)`. -/
  α : ∀ (m : ℤ) (n : ℕ), W m ⟶ P m (n + 1)
  /-- `P_{n+1}(F_m) → P_n(F_{m+1})`. -/
  β : ∀ (m : ℤ) (n : ℕ), P m (n + 1) ⟶ P (m + 1) n
  /-- The octahedral triangle of `η_m` and `F_{m+1} → F_{m+1+n}`: its third map is
  `P_n(F_{m+1}) → F_{m+1} → W_m⟦1⟧` (the octahedral axiom). -/
  octahedral_distinguished : ∀ (m : ℤ) (n : ℕ),
    Triangle.mk (α m n) (β m n) (π (m + 1) n ≫ δ m) ∈ distTriang C

namespace TwistTower

variable {k C} (Z : TwistTower k C)

/-- `h(X, Y) = Σ_j dim Hom(X, Y⟦j⟧)`. -/
def totalHom (X Y : C) : ℕ := (homDim k X Y (Z.support_finite X Y)).poincareOne

/-- `g = h(E, S) h(S, F)`. -/
def g : ℕ := Z.totalHom Z.E Z.S * Z.totalHom Z.S (Z.F 0)

/-- `a_m = h(E, T_S^m F)`. -/
def a (m : ℤ) : ℕ := Z.totalHom Z.E (Z.F m)

/-- The twist triangle at `m`. -/
abbrev twistTriangle (m : ℤ) : Triangle C := Triangle.mk (Z.ι m) (Z.η m) (Z.δ m)

/-- The fibre triangle of `F_m → F_{m+n}`. -/
abbrev fibreTriangle (m : ℤ) (n : ℕ) : Triangle C :=
  Triangle.mk (Z.π m n) (towerComp Z.F Z.η m n) (Z.ε m n)

/-- The octahedral triangle. -/
abbrev octTriangle (m : ℤ) (n : ℕ) : Triangle C :=
  Triangle.mk (Z.α m n) (Z.β m n) (Z.π (m + 1) n ≫ Z.δ m)

omit [∀ (X Y : C) (j : ℤ), FiniteDimensional k (ShiftedHom X Y j)] in
lemma count_W' (m : ℤ) : Z.totalHom Z.E (Z.W m) = Z.g := Z.count_W m

omit [∀ (X Y : C) (j : ℤ), FiniteDimensional k (ShiftedHom X Y j)] in
lemma count_P' (m : ℤ) (n : ℕ) : Z.totalHom Z.E (Z.P m n) = n * Z.g := Z.count_P m n

/-! #### No class dies without a past -/

/-- The connecting maps of the octahedral triangle vanish against `E`: the counts
`g + n g = (n + 1) g` leave no room for them. -/
theorem range_octConnecting_eq_bot (m : ℤ) (n : ℕ) (j : ℤ) :
    LinearMap.range ((Z.octTriangle m n).homConnecting k Z.E j) = ⊥ := by
  have h := Triangle.poincareOne_homDim_add_two_mul k Z.E (T := Z.octTriangle m n)
    (Z.support_finite _ _) (Z.support_finite _ _) (Z.support_finite _ _)
    (Z.octahedral_distinguished m n)
  have h1 := Z.count_W' m
  have h2 := Z.count_P' m (n + 1)
  have h3 := Z.count_P' (m + 1) n
  simp only [totalHom] at h1 h2 h3
  simp only [Triangle.mk_obj₁, Triangle.mk_obj₂, Triangle.mk_obj₃] at h
  rw [h1, h2, h3] at h
  have h0 : ((Z.octTriangle m n).connectingRank k Z.E (Z.support_finite _ _)).poincareOne = 0 := by
    nlinarith
  have := eq_zero_of_poincareOne_eq_zero h0 j
  rw [Triangle.connectingRank_apply, Submodule.finrank_eq_zero] at this
  exact this

/-- **No class dies without a past.** A class of `Hom(E, F_{m+1}⟦j⟧)` that dies in
`Hom(E, F_{m+1+n}⟦j⟧)` comes from `Hom(E, F_m⟦j⟧)`. -/
theorem ker_comp_le_range (m : ℤ) (n : ℕ) (j : ℤ) :
    LinearMap.ker ((Z.fibreTriangle (m + 1) n).homMor₂ k Z.E j) ≤
      LinearMap.range ((Z.twistTriangle m).homMor₂ k Z.E j) := by
  intro f hf
  rw [← Triangle.range_homMor₁ k Z.E (Z.fibre_distinguished (m + 1) n) j] at hf
  obtain ⟨f', rfl⟩ := hf
  rw [Triangle.range_homMor₂ k Z.E (Z.twist_distinguished m) j, LinearMap.mem_ker]
  have h0 : (Z.octTriangle m n).homConnecting k Z.E j f' = 0 := by
    have := Z.range_octConnecting_eq_bot m n j
    rw [LinearMap.range_eq_bot] at this
    rw [this, LinearMap.zero_apply]
  simp only [Triangle.homConnecting, Triangle.homMor₁, Linear.rightComp_apply,
    Triangle.mk_obj₁, Triangle.mk_obj₂, Triangle.mk_obj₃, Triangle.mk_mor₁,
    Triangle.mk_mor₃, Functor.map_comp, Category.assoc] at h0 ⊢
  exact h0

/-! #### Classes that end and classes that start -/

lemma support_kerDim_subset (m : ℤ) :
    (Function.support fun j : ℤ ↦
      finrank k (LinearMap.ker ((Z.twistTriangle m).homMor₂ k Z.E j))) ⊆
      Function.support fun j : ℤ ↦ finrank k (ShiftedHom Z.E (Z.F m) j) := fun j hj ↦ by
  simp only [Function.mem_support, ne_eq] at hj ⊢
  intro h0
  exact hj (Nat.eq_zero_of_le_zero ((Submodule.finrank_le _).trans h0.le))

/-- The family `j ↦ dim ker(Hom(E, F_m⟦j⟧) → Hom(E, F_{m+1}⟦j⟧))`. -/
def kerDim (m : ℤ) : ℤ →₀ ℕ :=
  Finsupp.ofSupportFinite _ ((Z.support_finite Z.E (Z.F m)).subset (Z.support_kerDim_subset m))

lemma kerDim_apply (m j : ℤ) :
    Z.kerDim m j = finrank k (LinearMap.ker ((Z.twistTriangle m).homMor₂ k Z.E j)) := rfl

/-- `e_m`: the classes that end at `m`, `dim ker(V_m → V_{m+1})`. -/
def endCount (m : ℤ) : ℕ := (Z.kerDim m).poincareOne

/-- The ranks `j ↦ rk(Hom(E, F_{m+1}⟦j⟧) → Hom(E, W_m⟦j+1⟧))` of the connecting maps; the rank in
degree `j` is the dimension of the cokernel of `V_m → V_{m+1}` in degree `j`. -/
abbrev connRank (m : ℤ) : ℤ →₀ ℕ :=
  (Z.twistTriangle m).connectingRank k Z.E (Z.support_finite _ _)

/-- `s_m`: the classes that start at `m`, `dim coker(V_{m-1} → V_m)`. -/
def startCount (m : ℤ) : ℕ := (Z.connRank (m - 1)).poincareOne

lemma startCount_add_one (m : ℤ) : Z.startCount (m + 1) = (Z.connRank m).poincareOne := by
  simp [startCount]

/-- In degree `j`, the cokernel of `V_m → V_{m+1}` has the dimension of the connecting rank. -/
lemma finrank_range_add_connRank (m j : ℤ) :
    finrank k (LinearMap.range ((Z.twistTriangle m).homMor₂ k Z.E j)) + Z.connRank m j =
      finrank k (ShiftedHom Z.E (Z.F (m + 1)) j) := by
  rw [Triangle.connectingRank_apply, Triangle.range_homMor₂ k Z.E (Z.twist_distinguished m) j,
    add_comm]
  exact LinearMap.finrank_range_add_finrank_ker ((Z.twistTriangle m).homConnecting k Z.E j)

/-- In degree `j`, `dim ker(V_m → V_{m+1}) + rk δ_{j-1} = dim Hom(E, W_m⟦j⟧)`. -/
lemma kerDim_add_connRank (m j : ℤ) :
    Z.kerDim m j + Z.connRank m (j - 1) = homDim k Z.E (Z.W m) (Z.support_finite _ _) j := by
  obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by ring⟩
  rw [kerDim_apply, Triangle.connectingRank_apply, homDim_apply, add_sub_cancel_right,
    ← Triangle.range_homMor₁ k Z.E (Z.twist_distinguished m),
    Triangle.range_homConnecting k Z.E (Z.twist_distinguished m)]
  exact LinearMap.finrank_range_add_finrank_ker _

/-- **`e_m + s_{m+1} = g`.** -/
theorem endCount_add_startCount (m : ℤ) : Z.endCount m + Z.startCount (m + 1) = Z.g := by
  rw [startCount_add_one, endCount, ← poincareOne_mapDomain_add_one (Z.connRank m),
    ← Finsupp.poincareOne_add, ← Z.count_W' m]
  congr 1
  ext j
  obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by ring⟩
  rw [Finsupp.add_apply, mapDomain_add_one_apply, ← Z.kerDim_add_connRank m (i + 1),
    add_sub_cancel_right]

lemma endCount_le_g (m : ℤ) : Z.endCount m ≤ Z.g := by
  have := Z.endCount_add_startCount m
  omega

/-- The defect identity of the twist triangle: `a_m + 2 s_{m+1} = g + a_{m+1}`. -/
lemma a_add_two_mul_startCount (m : ℤ) :
    Z.a m + 2 * Z.startCount (m + 1) = Z.g + Z.a (m + 1) := by
  have h := Triangle.poincareOne_homDim_add_two_mul k Z.E (T := Z.twistTriangle m)
    (Z.support_finite _ _) (Z.support_finite _ _) (Z.support_finite _ _)
    (Z.twist_distinguished m)
  rw [startCount_add_one, ← Z.count_W' m]
  exact h

/-- **`a_{m+1} - a_m = g - 2 e_m`.** -/
theorem a_succ_sub (m : ℤ) : (Z.a (m + 1) : ℤ) - Z.a m = Z.g - 2 * Z.endCount m := by
  have h1 := Z.a_add_two_mul_startCount m
  have h2 := Z.endCount_add_startCount m
  omega

/-! #### The run bound -/

/-- The fibre triangle: `a_m + 2 R = n g + a_{m+n}`, with `R` its connecting total. -/
lemma a_add_two_mul_fibre (m : ℤ) (n : ℕ) :
    Z.a m + 2 * ((Z.fibreTriangle m n).connectingRank k Z.E (Z.support_finite _ _)).poincareOne =
      n * Z.g + Z.a (m + n) := by
  have h := Triangle.poincareOne_homDim_add_two_mul k Z.E (T := Z.fibreTriangle m n)
    (Z.support_finite _ _) (Z.support_finite _ _) (Z.support_finite _ _)
    (Z.fibre_distinguished m n)
  rw [← Z.count_P' m n]
  exact h

/-- **The run bound** `|a_{m+n} - n g| ≤ a_m`: the cancellation between `n` twists and the object
they are applied to is bounded by `a_m`, whatever `n` is. -/
theorem abs_a_add_sub_le (m : ℤ) (n : ℕ) : |(Z.a (m + n) : ℤ) - n * Z.g| ≤ Z.a m := by
  have h := Z.a_add_two_mul_fibre m n
  have h1 := Triangle.connectingTotal_le_obj₁ k Z.E (T := Z.fibreTriangle m n)
    (Z.support_finite _ _) (Z.support_finite _ _) (Z.fibre_distinguished m n)
  have h2 := Triangle.obj₁_le_connectingTotal_add k Z.E (T := Z.fibreTriangle m n)
    (Z.support_finite _ _) (Z.support_finite _ _) (Z.support_finite _ _)
    (Z.fibre_distinguished m n)
  have hP := Z.count_P' m n
  simp only [totalHom] at hP
  simp only [Triangle.mk_obj₁, Triangle.mk_obj₂] at h1 h2
  rw [hP] at h1 h2
  have ha : Z.a m = (homDim k Z.E (Z.F m) (Z.support_finite _ _)).poincareOne := rfl
  rw [abs_le]
  constructor <;> nlinarith

/-- **Both directions together**: `a_n + a_{-j} ≥ (n + j) g` for all `n, j`. -/
theorem both_directions (n j : ℕ) : (n + j) * Z.g ≤ Z.a n + Z.a (-j) := by
  have h := Z.abs_a_add_sub_le (-j) (n + j)
  have e : (-(j : ℤ) + ((n + j : ℕ) : ℤ)) = n := by push_cast; ring
  rw [e, abs_le] at h
  have := h.1
  push_cast at this
  exact_mod_cast (by linarith : ((n + j : ℕ) : ℤ) * Z.g ≤ Z.a n + Z.a (-j))

/-! #### Convexity -/

/-- **The input of convexity at `m`**: an isomorphism
`ψ : Hom^*(E, W_m) ≅ Hom^*(E, W_{m+1})` raising degrees by one with `ι_{m+1} ∘ ψ ∘ δ_m = 0`.
In a 2-Calabi–Yau category it holds when `E` is not a shift of `F_{m+1}`: the composite is
composition with a class `Ω ∈ Hom²(F_{m+1}, F_{m+1})`, which kills every map from such an `E` by
Serre duality and sphericity. From the notes: no published proof and no human review. -/
def OmegaVanishes (m : ℤ) : Prop :=
  ∃ ψ : ∀ j : ℤ, ShiftedHom Z.E (Z.W m) (j + 1) ≃ₗ[k] ShiftedHom Z.E (Z.W (m + 1)) (j + 1 + 1),
    ∀ j f, (Z.twistTriangle (m + 1)).homMor₁ k Z.E (j + 1 + 1)
      (ψ j ((Z.twistTriangle m).homConnecting k Z.E j f)) = 0

/-- **The graded form.** If `OmegaVanishes m`, then for every `j` the classes of degree `j + 1`
that end at `m + 1` number at most the classes of degree `j` that end at `m`. -/
theorem kerDim_succ_le {m : ℤ} (hm : Z.OmegaVanishes m) (j : ℤ) :
    Z.kerDim (m + 1) (j + 1 + 1) ≤ Z.kerDim m (j + 1) := by
  obtain ⟨ψ, hψ⟩ := hm
  -- `ψ ∘ δ` lands in the kernel of `ι_{m+1}`
  have hle : LinearMap.range ((ψ j).toLinearMap ∘ₗ (Z.twistTriangle m).homConnecting k Z.E j) ≤
      LinearMap.ker ((Z.twistTriangle (m + 1)).homMor₁ k Z.E (j + 1 + 1)) := by
    rintro _ ⟨f, rfl⟩
    exact hψ j f
  have hr : finrank k (LinearMap.range ((ψ j).toLinearMap ∘ₗ
      (Z.twistTriangle m).homConnecting k Z.E j)) = Z.connRank m j := by
    rw [Triangle.connectingRank_apply, LinearMap.range_comp]
    exact LinearEquiv.finrank_map_eq (ψ j) _
  have h1 := Submodule.finrank_mono hle
  have h2 := LinearMap.finrank_range_add_finrank_ker
    ((Z.twistTriangle (m + 1)).homMor₁ k Z.E (j + 1 + 1))
  have h3 : finrank k (LinearMap.range ((Z.twistTriangle (m + 1)).homMor₁ k Z.E (j + 1 + 1))) =
      Z.kerDim (m + 1) (j + 1 + 1) := by
    rw [kerDim_apply, Triangle.range_homMor₁ k Z.E (Z.twist_distinguished (m + 1))]
  have h4 := LinearEquiv.finrank_eq (ψ j)
  have h5 := Z.kerDim_add_connRank m (j + 1)
  rw [add_sub_cancel_right, homDim_apply] at h5
  simp only [Triangle.mk_obj₁] at h2 h4 h5
  omega

/-- If `OmegaVanishes m`, then `e_{m+1} ≤ e_m`. -/
theorem endCount_succ_le_of_omega {m : ℤ} (hm : Z.OmegaVanishes m) :
    Z.endCount (m + 1) ≤ Z.endCount m := by
  unfold endCount
  rw [← poincareOne_mapDomain_add_one (Z.kerDim m)]
  refine poincareOne_le_of_le fun j => ?_
  obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 + 1 := ⟨j - 1 - 1, by ring⟩
  rw [mapDomain_add_one_apply]
  exact Z.kerDim_succ_le hm i

/-- The kernel of `V_{m+1} → V_{m+2}` lies in the image of `V_m → V_{m+1}`: the case `n = 1` of
`ker_comp_le_range`. -/
theorem ker_le_range (m j : ℤ) :
    LinearMap.ker ((Z.twistTriangle (m + 1)).homMor₂ k Z.E j) ≤
      LinearMap.range ((Z.twistTriangle m).homMor₂ k Z.E j) := by
  refine le_trans (fun f hf => ?_) (Z.ker_comp_le_range m 1 j)
  rw [LinearMap.mem_ker] at hf ⊢
  simp only [Triangle.homMor₂_apply, Triangle.mk_mor₂] at hf ⊢
  rw [towerComp_one, Functor.map_comp, ← Category.assoc, hf, zero_comp]

/-- **The case `E` a shift of `F_{m+1}`.** If `a_{m+1} ≤ g`, then `e_{m+1} + s_{m+1} ≤ g`, by the
case `n = 1` of `ker_comp_le_range`. -/
theorem endCount_add_startCount_le_of_le {m : ℤ} (h : Z.a (m + 1) ≤ Z.g) :
    Z.endCount (m + 1) + Z.startCount (m + 1) ≤ Z.g := by
  refine le_trans ?_ h
  rw [startCount_add_one, endCount, ← Finsupp.poincareOne_add]
  refine poincareOne_le_of_le fun j => ?_
  rw [Finsupp.add_apply, kerDim_apply]
  calc _ ≤ finrank k (LinearMap.range ((Z.twistTriangle m).homMor₂ k Z.E j)) + Z.connRank m j :=
        Nat.add_le_add_right (Submodule.finrank_mono (Z.ker_le_range m j)) _
    _ = _ := Z.finrank_range_add_connRank m j

/-- If `OmegaVanishes m`, then `e_{m+1} + s_{m+1} ≤ g`. -/
theorem endCount_add_startCount_le_of_omega {m : ℤ} (hm : Z.OmegaVanishes m) :
    Z.endCount (m + 1) + Z.startCount (m + 1) ≤ Z.g := by
  have h1 := Z.endCount_succ_le_of_omega hm
  have h2 := Z.endCount_add_startCount m
  omega

/-- The hypothesis of convexity at `m`: `OmegaVanishes m`, or `a_{m+1} ≤ g` (when `E` is a shift
of `F_{m+1}`, `a_{m+1} = 2` and `g = h(E, S)²` is `0` or at least `4`). -/
def ConvexAt (m : ℤ) : Prop := Z.OmegaVanishes m ∨ Z.a (m + 1) ≤ Z.g

/-- **Convexity at `m`**: `e_{m+1} ≤ e_m`. -/
theorem endCount_succ_le {m : ℤ} (hm : Z.ConvexAt m) : Z.endCount (m + 1) ≤ Z.endCount m := by
  have h : Z.endCount (m + 1) + Z.startCount (m + 1) ≤ Z.g :=
    hm.elim Z.endCount_add_startCount_le_of_omega Z.endCount_add_startCount_le_of_le
  have h2 := Z.endCount_add_startCount m
  omega

/-- `e_m` does not increase. -/
theorem endCount_antitone (hconv : ∀ m, Z.ConvexAt m) : Antitone Z.endCount := by
  intro m m' hmm'
  obtain ⟨d, rfl⟩ : ∃ d : ℕ, m' = m + d := ⟨(m' - m).toNat, by omega⟩
  clear hmm'
  induction d with
  | zero => simp
  | succ d ih =>
    have := Z.endCount_succ_le (hconv (m + d))
    push_cast
    rw [← add_assoc]
    omega

/-- **Convexity**: `a_{m-1} + a_{m+1} ≥ 2 a_m`. -/
theorem convex (hconv : ∀ m, Z.ConvexAt m) (m : ℤ) :
    2 * (Z.a m : ℤ) ≤ Z.a (m - 1) + Z.a (m + 1) :=
  UnitCorners.convex (fun m => (Z.a m : ℤ)) Z.g Z.endCount (Z.endCount_antitone hconv)
    Z.a_succ_sub m

/-! #### The formula -/

/-- To the right, `e_m` is eventually `0`. -/
theorem eventually_endCount_eq_zero (hconv : ∀ m, Z.ConvexAt m) :
    ∃ m₁, ∀ m, m₁ ≤ m → Z.endCount m = 0 := by
  have he := Z.endCount_antitone hconv
  -- the least value of `e` is attained
  have hex : ∃ v, ∃ m, Z.endCount m = v := ⟨_, 0, rfl⟩
  classical
  let v := Nat.find hex
  obtain ⟨m₀, hm₀⟩ := Nat.find_spec hex
  have hconst : ∀ m, m₀ ≤ m → Z.endCount m = v := by
    intro m hm
    have h1 : Z.endCount m ≤ v := (he hm).trans hm₀.le
    have h2 : v ≤ Z.endCount m := Nat.find_min' hex ⟨m, rfl⟩
    omega
  refine ⟨m₀, fun m hm => ?_⟩
  rw [hconst m hm]
  by_contra hv
  -- otherwise `a` grows with slope at most `g - 2` to the right, against the run bound
  have hgrow : ∀ d : ℕ, (Z.a (m₀ + d) : ℤ) ≤ Z.a m₀ + d * (Z.g - 2) := by
    intro d
    induction d with
    | zero => simp
    | succ d ih =>
      have := Z.a_succ_sub (m₀ + d)
      rw [hconst _ (by omega)] at this
      push_cast
      rw [← add_assoc]
      have hv' : (1 : ℤ) ≤ v := by exact_mod_cast Nat.one_le_iff_ne_zero.2 hv
      nlinarith
  set d : ℕ := Z.a 0 + Z.a m₀ + m₀.natAbs * Z.g + 1
  have hb := Z.abs_a_add_sub_le 0 (m₀.toNat + d)
  rw [zero_add, abs_le] at hb
  have hg := hgrow (m₀.toNat + d - m₀).toNat
  have e : m₀ + ((m₀.toNat + d - m₀).toNat : ℤ) = ((m₀.toNat + d : ℕ) : ℤ) := by
    push_cast; omega
  rw [e] at hg
  have h1 := hb.1
  have hnat : ((m₀.toNat + d - m₀).toNat : ℤ) = m₀.toNat + d - m₀ := by omega
  rw [hnat] at hg
  push_cast at h1 hg
  have hm0 : m₀ ≤ (m₀.toNat : ℤ) := by omega
  have hm1 : -(m₀ * (Z.g : ℤ)) ≤ m₀.natAbs * Z.g :=
    by nlinarith [show -m₀ ≤ (m₀.natAbs : ℤ) by omega, show (0 : ℤ) ≤ Z.g by positivity]
  have hdd : (d : ℤ) = Z.a 0 + Z.a m₀ + m₀.natAbs * Z.g + 1 := by simp [d]
  linarith

/-- To the left, `e_m` is eventually `g`. -/
theorem eventually_endCount_eq_g (hconv : ∀ m, Z.ConvexAt m) :
    ∃ m₀, ∀ m ≤ m₀, Z.endCount m = Z.g := by
  have he := Z.endCount_antitone hconv
  classical
  -- the largest value of `e` is attained
  let v := Nat.findGreatest (fun v => ∃ m, Z.endCount m = v) Z.g
  have hex : ∃ m, Z.endCount m = v := by
    have := Nat.findGreatest_spec (P := fun v => ∃ m, Z.endCount m = v) (m := Z.endCount 0)
      (Z.endCount_le_g 0) ⟨0, rfl⟩
    exact this
  obtain ⟨m₁, hm₁⟩ := hex
  have hconst : ∀ m ≤ m₁, Z.endCount m = v := by
    intro m hm
    have h1 : v ≤ Z.endCount m := hm₁.symm.le.trans (he hm)
    have h2 : Z.endCount m ≤ v := Nat.le_findGreatest (Z.endCount_le_g m) ⟨m, rfl⟩
    omega
  refine ⟨m₁, fun m hm => ?_⟩
  rw [hconst m hm]
  have hvg : v ≤ Z.g := Nat.findGreatest_le _
  by_contra hv
  have hv' : (v : ℤ) + 1 ≤ Z.g := by exact_mod_cast (show v + 1 ≤ Z.g by omega)
  -- otherwise `a` grows to the left with slope at most `g - 2`, against the run bound
  have hgrow : ∀ d : ℕ, (Z.a (m₁ - d) : ℤ) ≤ Z.a m₁ + d * (Z.g - 2) := by
    intro d
    induction d with
    | zero => simp
    | succ d ih =>
      have := Z.a_succ_sub (m₁ - (d + 1 : ℕ))
      rw [hconst _ (by omega)] at this
      have e : m₁ - ((d + 1 : ℕ) : ℤ) + 1 = m₁ - d := by push_cast; ring
      rw [e] at this
      push_cast at this ⊢
      nlinarith
  set d : ℕ := Z.a 0 + Z.a m₁ + m₁.natAbs * Z.g + 1
  have hb := Z.abs_a_add_sub_le (-((m₁.natAbs + d : ℕ) : ℤ)) (m₁.natAbs + d)
  rw [neg_add_cancel, abs_le] at hb
  have hg := hgrow (m₁ + (m₁.natAbs + d)).toNat
  have e : m₁ - ((m₁ + (m₁.natAbs + d)).toNat : ℤ) = -((m₁.natAbs + d : ℕ) : ℤ) := by
    omega
  rw [e] at hg
  have h1 := hb.1
  have hnat : ((m₁ + (m₁.natAbs + d)).toNat : ℤ) = m₁ + (m₁.natAbs + d) := by omega
  rw [hnat] at hg
  simp only [Nat.cast_add] at h1 hg
  have hm0 : -(m₁.natAbs : ℤ) ≤ m₁ := by omega
  have hm1 : m₁ * (Z.g : ℤ) ≤ m₁.natAbs * Z.g :=
    by nlinarith [show m₁ ≤ (m₁.natAbs : ℤ) by omega, show (0 : ℤ) ≤ Z.g by positivity]
  have hdd : (d : ℤ) = Z.a 0 + Z.a m₁ + m₁.natAbs * Z.g + 1 := by simp [d]
  linarith

/-- The classes that end between `m` and `m + n` number at most `a_m`: they are the kernel of
`V_m → V_{m+n}`, read through the fibre triangle. -/
theorem sum_endCount_le (m : ℤ) (n : ℕ) :
    ∑ q ∈ Finset.range n, (Z.endCount (m + q) : ℤ) ≤ Z.a m := by
  have htel : ∀ d : ℕ, (Z.a (m + d) : ℤ) - Z.a m =
      d * Z.g - 2 * ∑ q ∈ Finset.range d, (Z.endCount (m + q) : ℤ) := by
    intro d
    induction d with
    | zero => simp
    | succ d ih =>
      rw [Finset.sum_range_succ]
      have := Z.a_succ_sub (m + d)
      push_cast at this ⊢
      rw [show m + ((d : ℤ) + 1) = m + d + 1 by ring]
      linarith
  have h := Z.a_add_two_mul_fibre m n
  have h2 := Triangle.obj₁_le_connectingTotal_add k Z.E (T := Z.fibreTriangle m n)
    (Z.support_finite _ _) (Z.support_finite _ _) (Z.support_finite _ _)
    (Z.fibre_distinguished m n)
  have hP := Z.count_P' m n
  simp only [totalHom] at hP
  simp only [Triangle.mk_obj₁, Triangle.mk_obj₂] at h2
  rw [hP] at h2
  have ha : Z.a m = (homDim k Z.E (Z.F m) (Z.support_finite _ _)).poincareOne := rfl
  have := htel n
  nlinarith

/-- **The formula.** If convexity holds at every `m`, then
`h(E, T_S^m F) = c + ∑_{j ∈ J} |m - j|` with `#J = g`, `c ≥ 0`, and the classes that end at `m`
are counted by the twisting numbers above `m`: `e_m = #{j ∈ J : m < j}`. -/
theorem exists_eq_add_sum_abs (hconv : ∀ m, Z.ConvexAt m) :
    ∃ J : Multiset ℤ, J.card = Z.g ∧ (∀ m, (J.filter (m < ·)).card = Z.endCount m) ∧
      ∃ c : ℤ, 0 ≤ c ∧ ∀ m, (Z.a m : ℤ) = c + (J.map fun j => |m - j|).sum := by
  obtain ⟨m₀, hm₀⟩ := Z.eventually_endCount_eq_g hconv
  obtain ⟨m₁, hm₁⟩ := Z.eventually_endCount_eq_zero hconv
  obtain ⟨J, hcard, hfilt, c, hc⟩ := UnitCorners.exists_eq_add_sum_abs (fun m => (Z.a m : ℤ))
    Z.g Z.endCount (Z.endCount_antitone hconv) ⟨m₀, hm₀⟩ ⟨m₁, hm₁⟩ Z.a_succ_sub
  refine ⟨J, hcard, hfilt, c, ?_, hc⟩
  -- an interval that contains every corner
  obtain ⟨L, hL⟩ : ∃ L : ℕ, ∀ j ∈ J, -(L : ℤ) ≤ j ∧ j ≤ -(L : ℤ) + (2 * L : ℕ) := by
    refine ⟨(J.map Int.natAbs).sum, fun j hj => ?_⟩
    have : j.natAbs ≤ (J.map Int.natAbs).sum :=
      Multiset.le_sum_of_mem (Multiset.mem_map_of_mem _ hj)
    omega
  exact UnitCorners.const_nonneg (fun m => (Z.a m : ℤ)) Z.g Z.endCount J c hcard hfilt hc
    (-(L : ℤ)) (2 * L) hL (Z.sum_endCount_le _ _)

end TwistTower

end CategoryTheory.Pretriangulated
