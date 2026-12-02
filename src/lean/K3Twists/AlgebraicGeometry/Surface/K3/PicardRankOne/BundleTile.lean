/-
Copyright (c) 2026 Chris Dare. All rights reserved.
Released under the MIT license.
-/
import K3Twists.AlgebraicGeometry.Surface.K3.PicardRankOne.Tile
import K3Twists.GroupTheory.GroupAction.TileGallery
import Mathlib.Analysis.Complex.UpperHalfPlane.Topology
import Mathlib.Data.List.GetD

/-!
# The bundle tile in every degree with finitely many generators

Let `X` be a K3 surface with `Pic X = ℤH`, `H² = 2d`, and let `Γ` be the group of half-turns
`s_δ(z) = (dcz - s)/(drz - dc)` about the holes of the roots `δ = (r, c, s)`, `r > 0`
(`halfTurnGroup`, inside `PGL(2, ℝ)` acting on the upper half-plane). The group `G` of spherical
twists is finitely generated exactly for the fifteen degrees
`d = 1, 2, 3, 5, 7, 11, 17, 19, 23, 29, 31, 41, 47, 59, 71` (Nordskova–Van den Bergh,
arXiv:2412.06023, Corollary 5.11 and Theorem 6.7). In each of them a *bundle tile* is an ideal
polygon with vertices `∞, v₀ < v₁ < ⋯ < v_{n-2}` and `n` sides: the vertical line over `v₀`, the
half circles from `v_{k-1}` to `v_k`, and the vertical line over `v_{n-2}`. The side `k` carries the
hole of a root `δ_k` and is folded by its half-turn, and `s₀s₁⋯s_{n-1}` is the translation
`z ↦ z - ω`. The twists of the bundles of the `δ_k` are the free generators of `G` found by
Nordskova and Van den Bergh (ibid., Theorem 6.6). For `d = 1, 2` the tiles are those of
`AlgebraicGeometry/Surface/K3/PicardRankOne/Tile.lean`; for `d = 3` there are three tiles, one for
each choice of a diagonal of the hexagon about the hole of the bundle of class `(2, 1, 2)`.

A `BundleTileData` lists the roots and the finite vertices. Its certificate `BundleTileData.check`
is a boolean function of integers, evaluated by `decide` for the seventeen tiles
(`check_bundleTile`, `check_bundleTileThree`); the theorems below read the following off a
passing certificate.

* The side roots are roots of positive rank (`BundleTileData.isRoot_root`,
  `BundleTileData.root_r_pos`).
* **Folding.** The half-turn of `δ_k` exchanges the two ends `P_k`, `P_{k+1}` of side `k`
  (`BundleTileData.halfTurnGL_smul_vertex`, `BundleTileData.halfTurnGL_smul_vertex_succ`), so its
  hole lies on that side (`BundleTileData.hole_mem_side`, and `BundleTileData.root_c_div_r` for
  the two vertical sides).
* **The relation.** `s₀s₁⋯s_{n-1}` is `z ↦ z - ω`, as matrices up to a scalar
  (`BundleTileData.prod_halfTurnMatrix`), on the projective line
  (`BundleTileData.prod_halfTurnGL_smul`) and in `PGL(2, ℝ)` (`BundleTileData.prod_halfTurnPGL`).
  Extended periodically by `δ_{k+n} = δ_k ⊗ 𝒪(ωH)`, it holds for every window,
  `s_j s_{j+1} ⋯ s_{j+n-1} = (z ↦ z - ω)` for all `j ∈ ℤ` (`BundleTileData.window_prod`).
* **The shift.** `6(n - 2) = ω(d + 1)` (`BundleTileData.six_mul_n_sub_two`), so the cusp element
  `c = t₀⋯t_{n-1}` shifts point sheaves by `n - 2 = ω(d + 1)/6`.
* **Classes.** `ρ₀ρ₁⋯ρ_{n-1} = (-1)^n (⊗𝒪(-ωH))` on Mukai vectors
  (`BundleTileData.reflect_prod`).

| `d` | 1 | 2 | 3 | 5 | 7 | 11 | 17 | 19 | 23 | 29 | 31 | 41 | 47 | 59 | 71 |
|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|
| `ω` | 3 | 4 | 3 | 2 | 3 | 1 | 2 | 3 | 1 | 2 | 3 | 2 | 1 | 1 | 1 |
| `n` | 3 | 4 | 4 | 4 | 6 | 4 | 8 | 12 | 6 | 12 | 18 | 16 | 10 | 12 | 14 |

## The fundamental domain

`IsTile Γ D` says that `D ⊂ ℍ` is a fundamental domain for `Γ`: its translates cover `ℍ` and its
interior meets its own translate only under the identity. That the polygon `BundleTileData.polygon`
of each tile is a fundamental domain for `halfTurnGroup d` is **not proved here**: the proof cuts
and pastes the tile from the Ford region of the Fricke group `Γ₀(d) ∪ Γ₀(d)w_d`, which is not in
Mathlib, and Poincaré's polygon theorem is not in Mathlib either. For the thirteen degrees other
than `1, 2` the statement has no published proof and no human review. It enters the library only
as the hypothesis `IsTile (halfTurnGroup d) D.polygon` of the theorems that use it
(`IsTile.eq_one_of_smul_eq`, and Lemma 2.1 (a) in
`AlgebraicGeometry/Surface/K3/PicardRankOne/TilesOnCover.lean`).
-/

namespace AlgebraicGeometry.K3.PicardRankOne

open Matrix MukaiVector OnePoint
open scoped MatrixGroups Pointwise

/-! ### Half-turns and translations over a field -/

section Field

variable (K : Type*) [Field K]

open Classical in
/-- The half-turn about the hole of an integral vector `δ = (r, c, s)` in degree `d`, as the
element `!![dc, -s; dr, -dc]` of `GL(2, K)` when that matrix is invertible, and `1` otherwise. For
a root and `d ≠ 0` its determinant is `d` (`coe_halfTurnGL`). -/
noncomputable def halfTurnGL (d : ℤ) (δ : MukaiVector ℤ) : GL (Fin 2) K :=
  if h : ((halfTurnMatrix d δ).map (Int.castRingHom K)).det ≠ 0 then
    GeneralLinearGroup.mkOfDetNeZero _ h
  else 1

/-- The translation `z ↦ z + x` as an element of `GL(2, K)`. -/
def translationGL (x : K) : GL (Fin 2) K :=
  GeneralLinearGroup.mkOfDetNeZero !![1, x; 0, 1] (by simp [det_fin_two_of])

variable {K}

lemma coe_translationGL (x : K) :
    (translationGL K x : Matrix (Fin 2) (Fin 2) K) = !![1, x; 0, 1] := rfl

lemma translationGL_add (x y : K) :
    translationGL K (x + y) = translationGL K x * translationGL K y := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [coe_translationGL, add_comm]

/-- A root of degree `d ≠ 0` has an invertible half-turn matrix, of determinant `d`. -/
lemma det_map_halfTurnMatrix {d : ℤ} {δ : MukaiVector ℤ} (hδ : IsRoot d δ) :
    ((halfTurnMatrix d δ).map (Int.castRingHom K)).det = d := by
  rw [← RingHom.mapMatrix_apply, ← RingHom.map_det,
    det_halfTurnMatrix ((isRoot_iff d δ).1 hδ)]
  simp

lemma coe_halfTurnGL [CharZero K] {d : ℤ} (hd : d ≠ 0) {δ : MukaiVector ℤ} (hδ : IsRoot d δ) :
    (halfTurnGL K d δ : Matrix (Fin 2) (Fin 2) K) =
      (halfTurnMatrix d δ).map (Int.castRingHom K) := by
  have h : ((halfTurnMatrix d δ).map (Int.castRingHom K)).det ≠ 0 := by
    rw [det_map_halfTurnMatrix hδ]; exact_mod_cast hd
  unfold halfTurnGL
  split_ifs
  rfl

/-- The half-turn of a root as an explicit matrix over `K`. -/
lemma coe_halfTurnGL_eq [CharZero K] {d : ℤ} (hd : d ≠ 0) {δ : MukaiVector ℤ}
    (hδ : IsRoot d δ) :
    (halfTurnGL K d δ : Matrix (Fin 2) (Fin 2) K) =
      !![(d : K) * δ.c, -(δ.s : K); d * δ.r, -((d : K) * δ.c)] := by
  rw [coe_halfTurnGL hd hδ]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [halfTurnMatrix]

end Field

/-! ### Half-turns in `PGL(2, ℝ)` and the group `Γ` -/

/-- The half-turn about the hole of `δ` in `PGL(2, ℝ)`, which acts on the upper half-plane by
`z ↦ (dcz - s)/(drz - dc)`. -/
noncomputable def halfTurnPGL (d : ℤ) (δ : MukaiVector ℤ) : PGL(2, ℝ) :=
  ProjGenLinGroup.mk (halfTurnGL ℝ d δ)

/-- The translation `z ↦ z + x` in `PGL(2, ℝ)`. -/
noncomputable def translationPGL (x : ℝ) : PGL(2, ℝ) :=
  ProjGenLinGroup.mk (translationGL ℝ x)

lemma translationPGL_add (x y : ℝ) :
    translationPGL (x + y) = translationPGL x * translationPGL y := by
  rw [translationPGL, translationGL_add, map_mul]; rfl

lemma translationPGL_zero : translationPGL 0 = 1 := by
  have h := translationPGL_add 0 0
  rw [add_zero] at h
  exact (mul_eq_left.1 h.symm)

lemma translationPGL_neg (x : ℝ) : translationPGL (-x) = (translationPGL x)⁻¹ := by
  rw [eq_inv_iff_mul_eq_one, ← translationPGL_add, neg_add_cancel, translationPGL_zero]

lemma translationPGL_zpow (x : ℝ) (k : ℤ) : translationPGL x ^ k = translationPGL (k * x) := by
  induction k using Int.induction_on with
  | zero => simp [translationPGL_zero]
  | succ k ih =>
    rw [zpow_add_one, ih, ← translationPGL_add]; congr 1; push_cast; ring
  | pred k ih =>
    rw [zpow_sub_one, ih, ← translationPGL_neg, ← translationPGL_add]; congr 1; push_cast; ring

/-- A translation is the identity of `PGL(2, ℝ)` only for `x = 0`. -/
lemma translationPGL_eq_one_iff {x : ℝ} : translationPGL x = 1 ↔ x = 0 := by
  constructor
  · intro h
    rw [translationPGL, ProjGenLinGroup.mk_eq_one,
      GeneralLinearGroup.center_eq_range_scalar] at h
    obtain ⟨u, hu⟩ := h
    have h01 := congrArg (fun g : GL (Fin 2) ℝ => (g : Matrix (Fin 2) (Fin 2) ℝ) 0 1) hu
    simpa [coe_translationGL] using h01.symm
  · rintro rfl; exact translationPGL_zero

/-- The half-turn of a root is an involution of the upper half-plane. -/
lemma halfTurnPGL_mul_self {d : ℤ} (hd : d ≠ 0) {δ : MukaiVector ℤ} (hδ : IsRoot d δ) :
    halfTurnPGL d δ * halfTurnPGL d δ = 1 := by
  rw [halfTurnPGL, ← map_mul, ProjGenLinGroup.mk_eq_one,
    GeneralLinearGroup.center_eq_range_scalar]
  have hd' : (d : ℝ) ≠ 0 := by exact_mod_cast hd
  have hrs : (δ.r * δ.s : ℝ) = d * δ.c ^ 2 + 1 := by exact_mod_cast (isRoot_iff d δ).1 hδ
  refine ⟨Units.mk0 (-(d : ℝ)) (neg_ne_zero.2 hd'), Units.ext ?_⟩
  rw [GeneralLinearGroup.coe_scalar, Units.val_mul, coe_halfTurnGL_eq hd hδ, mul_fin_two]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.scalar_apply] <;>
    first | ring1 | linear_combination (d : ℝ) * hrs

/-- **Tensoring by a line bundle conjugates by a translation.** The half-turn of `δ ⊗ 𝒪(xH)` is
`T^x s_δ T^{-x}`, `T(z) = z + 1`. -/
lemma halfTurnPGL_tensorLineBundle {d : ℤ} (hd : d ≠ 0) {δ : MukaiVector ℤ} (hδ : IsRoot d δ)
    (x : ℤ) :
    halfTurnPGL d (tensorLineBundle d x δ) =
      translationPGL x * halfTurnPGL d δ * translationPGL (-x) := by
  have hδ' : IsRoot d (tensorLineBundle d x δ) := by
    rw [isRoot_iff] at hδ ⊢
    simp only [tensorLineBundle_apply]
    linear_combination hδ
  rw [halfTurnPGL, halfTurnPGL, translationPGL, translationPGL, ← map_mul, ← map_mul]
  congr 1
  ext i j
  rw [Units.val_mul, Units.val_mul, coe_halfTurnGL_eq hd hδ', coe_halfTurnGL_eq hd hδ,
    coe_translationGL, coe_translationGL, mul_fin_two, mul_fin_two]
  fin_cases i <;> fin_cases j <;> simp [tensorLineBundle_apply] <;> ring

/-- The group `Γ` generated by the half-turns about the holes of all roots of positive rank in
degree `d`, acting on the upper half-plane. -/
noncomputable def halfTurnGroup (d : ℤ) : Subgroup PGL(2, ℝ) :=
  Subgroup.closure {g | ∃ δ : MukaiVector ℤ, IsRoot d δ ∧ 0 < δ.r ∧ halfTurnPGL d δ = g}

lemma halfTurnPGL_mem_halfTurnGroup {d : ℤ} {δ : MukaiVector ℤ} (hδ : IsRoot d δ) (hr : 0 < δ.r) :
    halfTurnPGL d δ ∈ halfTurnGroup d :=
  Subgroup.subset_closure ⟨δ, hδ, hr, rfl⟩

/-! ### Tiles -/

/-- **A tile for `Γ`**: a region `D` of the upper half-plane whose translates under `Γ` cover it
and whose interior meets its translate `γ • (interior D)` only for `γ = 1`. -/
def IsTile (Γ : Subgroup PGL(2, ℝ)) (D : Set UpperHalfPlane) : Prop :=
  (∀ z : UpperHalfPlane, ∃ γ ∈ Γ, γ • z ∈ D) ∧
    ∀ γ ∈ Γ, ∀ z ∈ interior D, γ • z ∈ interior D → γ = 1

/-- An element of `PGL(2, ℝ)` moves sets of the upper half-plane as any of its matrices does. -/
lemma pglMk_smul_set (g : GL (Fin 2) ℝ) (D : Set UpperHalfPlane) :
    ProjGenLinGroup.mk g • D = g • D := by
  ext z
  simp only [Set.mem_smul_set, UpperHalfPlane.pglMk_smul]

/-- **A tile has no symmetry in `Γ`.** If `γ ∈ Γ` maps a tile with nonempty interior to itself,
then `γ = 1`. -/
theorem IsTile.eq_one_of_smul_eq {Γ : Subgroup PGL(2, ℝ)} {D : Set UpperHalfPlane}
    (hD : IsTile Γ D) (hint : (interior D).Nonempty) {γ : PGL(2, ℝ)} (hγ : γ ∈ Γ)
    (h : γ • D = D) : γ = 1 := by
  obtain ⟨z, hz⟩ := hint
  refine hD.2 γ hγ z hz ?_
  induction γ using ProjGenLinGroup.induction_on with
  | mk g =>
    rw [pglMk_smul_set] at h
    rw [UpperHalfPlane.pglMk_smul]
    have : g • z ∈ g • interior D := Set.smul_mem_smul_set hz
    rwa [← interior_smul, h] at this

/-! ### Integer matrices, checked by evaluation -/

namespace BundleTile

/-- A `2 × 2` integer matrix `!![a, b; c, e]`, kept as four integers so that long products reduce
quickly in the kernel. -/
structure Mat where
  /-- The upper left entry. -/
  a : ℤ
  /-- The upper right entry. -/
  b : ℤ
  /-- The lower left entry. -/
  c : ℤ
  /-- The lower right entry. -/
  e : ℤ
deriving DecidableEq

namespace Mat

/-- The product of two integer matrices. -/
def mul (x y : Mat) : Mat :=
  ⟨x.a * y.a + x.b * y.c, x.a * y.b + x.b * y.e, x.c * y.a + x.e * y.c, x.c * y.b + x.e * y.e⟩

/-- The identity matrix. -/
def one : Mat := ⟨1, 0, 0, 1⟩

/-- The matrix `!![a, b; c, e]`. -/
def toMatrix (x : Mat) : Matrix (Fin 2) (Fin 2) ℤ := !![x.a, x.b; x.c, x.e]

lemma toMatrix_mul (x y : Mat) : (x.mul y).toMatrix = x.toMatrix * y.toMatrix := by
  simp [toMatrix, mul]

lemma toMatrix_one : one.toMatrix = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

end Mat

/-- The Mukai vector `(r, c, s)` of a triple. -/
def toMukai (x : ℤ × ℤ × ℤ) : MukaiVector ℤ := ⟨x.1, x.2.1, x.2.2⟩

/-- The matrix `!![dc, -s; dr, -dc]` of the half-turn of `(r, c, s)`. -/
def halfTurnMat (d : ℤ) (x : ℤ × ℤ × ℤ) : Mat := ⟨d * x.2.1, -x.2.2, d * x.1, -(d * x.2.1)⟩

lemma toMatrix_halfTurnMat (d : ℤ) (x : ℤ × ℤ × ℤ) :
    (halfTurnMat d x).toMatrix = halfTurnMatrix d (toMukai x) := rfl

/-- The product of the half-turn matrices of a list of triples, the first on the left. -/
def prodMat (d : ℤ) : List (ℤ × ℤ × ℤ) → Mat
  | [] => Mat.one
  | x :: l => (halfTurnMat d x).mul (prodMat d l)

lemma toMatrix_prodMat (d : ℤ) (l : List (ℤ × ℤ × ℤ)) :
    (prodMat d l).toMatrix = (l.map fun x => halfTurnMatrix d (toMukai x)).prod := by
  induction l with
  | nil => simp [prodMat, Mat.toMatrix_one]
  | cons x l ih => simp [prodMat, Mat.toMatrix_mul, ih, toMatrix_halfTurnMat]

/-- `M` maps the point `p/q` of the projective line to `p'/q'`, as a cross product of integers:
`(ap + bq)q' = (cp + eq)p'`. -/
def cross (M : Mat) (x y : ℤ × ℤ) : Bool :=
  (M.a * x.1 + M.b * x.2) * y.2 == (M.c * x.1 + M.e * x.2) * y.1

/-- The point `p/q` of the projective line, `∞` for `q = 0`. -/
noncomputable def toPoint (x : ℤ × ℤ) : OnePoint ℚ :=
  if x.2 = 0 then ∞ else (((x.1 : ℚ) / x.2 : ℚ) : OnePoint ℚ)

/-- **The cross product test is sound.** If `M` is invertible, the pairs are nonzero and the cross
product vanishes, then `M` maps `p/q` to `p'/q'`. -/
lemma smul_toPoint_of_cross {M : Mat} (hdet : M.a * M.e - M.b * M.c ≠ 0) (g : GL (Fin 2) ℚ)
    (hg : (g : Matrix (Fin 2) (Fin 2) ℚ) = M.toMatrix.map (Int.castRingHom ℚ))
    {x y : ℤ × ℤ} (hx : x.2 = 0 → x.1 ≠ 0) (hy : y.2 = 0 → y.1 ≠ 0) (h : cross M x y = true) :
    g • toPoint x = toPoint y := by
  have e : ∀ i j, g i j = ((M.toMatrix i j : ℤ) : ℚ) := fun i j => by rw [hg]; rfl
  have h00 : g 0 0 = M.a := e 0 0
  have h01 : g 0 1 = M.b := e 0 1
  have h10 : g 1 0 = M.c := e 1 0
  have h11 : g 1 1 = M.e := e 1 1
  simp only [cross, beq_iff_eq] at h
  have hq : ((M.a * x.1 + M.b * x.2) * y.2 : ℚ) = (M.c * x.1 + M.e * x.2) * y.1 := by
    exact_mod_cast h
  have hdetQ : (M.a * M.e - M.b * M.c : ℚ) ≠ 0 := by exact_mod_cast hdet
  unfold toPoint
  by_cases hx2 : x.2 = 0
  · have hx1 : (x.1 : ℚ) ≠ 0 := by exact_mod_cast hx hx2
    simp only [hx2, Int.cast_zero, mul_zero, add_zero, ↓reduceIte] at hq ⊢
    rw [smul_infty_eq_ite, h10, h00]
    by_cases hy2 : y.2 = 0
    · have hy1 : (y.1 : ℚ) ≠ 0 := by exact_mod_cast hy hy2
      simp only [hy2, Int.cast_zero, mul_zero, ↓reduceIte] at hq ⊢
      have : (M.c : ℚ) = 0 := by
        have := hq.symm
        rcases mul_eq_zero.1 this with h1 | h1
        · rcases mul_eq_zero.1 h1 with h2 | h2
          · exact h2
          · exact absurd h2 hx1
        · exact absurd h1 hy1
      simp [this]
    · have hy2' : (y.2 : ℚ) ≠ 0 := by exact_mod_cast hy2
      simp only [hy2, ↓reduceIte]
      have hc : (M.c : ℚ) ≠ 0 := by
        intro hc
        rw [hc, zero_mul, zero_mul] at hq
        have ha : (M.a : ℚ) = 0 := by
          rcases mul_eq_zero.1 hq with h1 | h1
          · rcases mul_eq_zero.1 h1 with h2 | h2
            · exact h2
            · exact absurd h2 hx1
          · exact absurd h1 hy2'
        apply hdetQ; rw [ha, hc]; ring
      simp only [hc, ↓reduceIte]
      congr 1
      rw [div_eq_div_iff hc hy2']
      apply mul_left_cancel₀ hx1
      linear_combination hq
  · have hx2' : (x.2 : ℚ) ≠ 0 := by exact_mod_cast hx2
    simp only [hx2, ↓reduceIte]
    rw [smul_some_eq_ite, h00, h01, h10, h11]
    have hY : (M.c : ℚ) * (x.1 / x.2) + M.e = (M.c * x.1 + M.e * x.2) / x.2 := by
      field_simp
    have hX : (M.a : ℚ) * (x.1 / x.2) + M.b = (M.a * x.1 + M.b * x.2) / x.2 := by
      field_simp
    rw [hY, hX]
    have hXY : ((M.a * x.1 + M.b * x.2 : ℚ) ≠ 0) ∨ ((M.c * x.1 + M.e * x.2 : ℚ) ≠ 0) := by
      by_contra hc
      push Not at hc
      obtain ⟨h1, h2⟩ := hc
      have : (M.a * M.e - M.b * M.c : ℚ) * x.2 = 0 := by linear_combination M.a * h2 - M.c * h1
      rcases mul_eq_zero.1 this with h3 | h3
      · exact hdetQ h3
      · exact hx2' h3
    by_cases hY0 : (M.c * x.1 + M.e * x.2 : ℚ) = 0
    · have hX0 : (M.a * x.1 + M.b * x.2 : ℚ) ≠ 0 := hXY.resolve_right (not_not.2 hY0)
      rw [hY0, zero_div]
      simp only [↓reduceIte]
      rw [hY0, zero_mul] at hq
      have hy2 : (y.2 : ℚ) = 0 := by
        rcases mul_eq_zero.1 hq with h1 | h1
        · exact absurd h1 hX0
        · exact h1
      have : y.2 = 0 := by exact_mod_cast hy2
      simp [this]
    · have hYq : (M.c * x.1 + M.e * x.2 : ℚ) / x.2 ≠ 0 := div_ne_zero hY0 hx2'
      simp only [hYq, ↓reduceIte]
      by_cases hy2 : y.2 = 0
      · exfalso
        have hy1 : (y.1 : ℚ) ≠ 0 := by exact_mod_cast hy hy2
        have : (y.2 : ℚ) = 0 := by exact_mod_cast hy2
        rw [this, mul_zero] at hq
        rcases mul_eq_zero.1 hq.symm with h1 | h1
        · exact hY0 h1
        · exact hy1 h1
      · have hy2' : (y.2 : ℚ) ≠ 0 := by exact_mod_cast hy2
        simp only [hy2, ↓reduceIte]
        congr 1
        rw [div_div_div_cancel_right₀ hx2', div_eq_div_iff hY0 hy2']
        linear_combination hq

/-- The reflection `v ↦ v + ⟨δ, v⟩ δ` on triples. -/
def reflectTriple (d : ℤ) (δ v : ℤ × ℤ × ℤ) : ℤ × ℤ × ℤ :=
  (v.1 + (2 * d * δ.2.1 * v.2.1 - δ.1 * v.2.2 - v.1 * δ.2.2) * δ.1,
    v.2.1 + (2 * d * δ.2.1 * v.2.1 - δ.1 * v.2.2 - v.1 * δ.2.2) * δ.2.1,
    v.2.2 + (2 * d * δ.2.1 * v.2.1 - δ.1 * v.2.2 - v.1 * δ.2.2) * δ.2.2)

/-- `⊗𝒪(mH)` on triples. -/
def tensorTriple (d m : ℤ) (v : ℤ × ℤ × ℤ) : ℤ × ℤ × ℤ :=
  (v.1, v.2.1 + m * v.1, v.2.2 + 2 * d * m * v.2.1 + d * m ^ 2 * v.1)

lemma toMukai_reflectTriple (d : ℤ) (δ v : ℤ × ℤ × ℤ) :
    toMukai (reflectTriple d δ v) = BilinearForm.reflect (mukaiForm d) (toMukai δ) (toMukai v) := by
  rw [bilinearFormReflect_apply]
  ext <;> simp [toMukai, reflectTriple, pairing]

lemma toMukai_tensorTriple (d m : ℤ) (v : ℤ × ℤ × ℤ) :
    toMukai (tensorTriple d m v) = tensorLineBundle d m (toMukai v) := by
  ext <;> simp [toMukai, tensorTriple]

lemma toMukai_smul (a : ℤ) (v : ℤ × ℤ × ℤ) : toMukai (a • v) = a • toMukai v := by
  ext <;> simp [toMukai]

/-- The composite `ρ_{δ₀} ∘ ⋯ ∘ ρ_{δ_{n-1}}` of the reflections in a list of roots, as a linear
map. -/
noncomputable def reflectProd (d : ℤ) (l : List (ℤ × ℤ × ℤ)) :
    MukaiVector ℤ →ₗ[ℤ] MukaiVector ℤ :=
  l.foldr (fun x f => (BilinearForm.reflectHom (mukaiForm d) (toMukai x)).comp f) LinearMap.id

lemma reflectProd_apply (d : ℤ) (l : List (ℤ × ℤ × ℤ)) (v : MukaiVector ℤ) :
    reflectProd d l v =
      l.foldr (fun x w => BilinearForm.reflect (mukaiForm d) (toMukai x) w) v := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    simp only [reflectProd, List.foldr_cons, LinearMap.comp_apply,
      BilinearForm.reflectHom_apply] at ih ⊢
    rw [ih]

lemma toMukai_foldr_reflectTriple (d : ℤ) (l : List (ℤ × ℤ × ℤ)) (v : ℤ × ℤ × ℤ) :
    toMukai (l.foldr (reflectTriple d) v) = reflectProd d l (toMukai v) := by
  rw [reflectProd_apply]
  induction l with
  | nil => rfl
  | cons x l ih => simp only [List.foldr_cons, toMukai_reflectTriple, ih]

/-- Two `ℤ`-linear maps of Mukai vectors that agree on `(1, 0, 0)`, `(0, 1, 0)`, `(0, 0, 1)` are
equal. -/
lemma linearMap_ext {f g : MukaiVector ℤ →ₗ[ℤ] MukaiVector ℤ}
    (h₁ : f ⟨1, 0, 0⟩ = g ⟨1, 0, 0⟩) (h₂ : f ⟨0, 1, 0⟩ = g ⟨0, 1, 0⟩)
    (h₃ : f ⟨0, 0, 1⟩ = g ⟨0, 0, 1⟩) : f = g := by
  refine LinearMap.ext fun v => ?_
  have hv : v = v.r • (⟨1, 0, 0⟩ : MukaiVector ℤ) + v.c • ⟨0, 1, 0⟩ + v.s • ⟨0, 0, 1⟩ := by
    ext <;> simp
  rw [hv, map_add, map_add, map_add, map_add, map_zsmul, map_zsmul, map_zsmul, map_zsmul,
    map_zsmul, map_zsmul, h₁, h₂, h₃]

end BundleTile

open BundleTile

/-! ### The data of a bundle tile -/

/-- **A bundle tile**, as data to be checked: the degree `d`, the translation length `ω`, the roots
`(r, c, s)` of the bundles on the `n` sides from left to right, and the `n - 1` finite vertices
`p/q`, as pairs `(p, q)` with `q > 0`, from left to right. -/
structure BundleTileData where
  /-- `H² = 2d`. -/
  d : ℤ
  /-- The product of the half-turns of the sides is `z ↦ z - ω`. -/
  ω : ℤ
  /-- The roots `(r, c, s)` on the sides, from left to right. -/
  roots : List (ℤ × ℤ × ℤ)
  /-- The finite vertices `p/q`, as pairs `(p, q)`, from left to right. -/
  vertices : List (ℤ × ℤ)

namespace BundleTileData

variable (D : BundleTileData)

/-- The number `n` of sides. -/
def n : ℕ := D.roots.length

/-- The vertices `P₀ = ∞, P₁ = v₀, …, P_{n-1} = v_{n-2}` as pairs, with `∞ = (1, 0)`. -/
def ends : List (ℤ × ℤ) := (1, 0) :: D.vertices

/-- The root `δ_k` of side `k`. -/
def root (k : ℕ) : MukaiVector ℤ := toMukai (D.roots.getD k (0, 0, 0))

/-- The vertex `P_k` on the projective line; side `k` runs from `P_k` to `P_{k+1}`, indices
modulo `n`. -/
noncomputable def vertex (k : ℕ) : OnePoint ℚ := toPoint (D.ends.getD k (1, 0))

/-- The finite vertex `v_k = P_{k+1}` as a real number. -/
noncomputable def vertexReal (k : ℕ) : ℝ :=
  ((D.vertices.getD k (0, 1)).1 : ℝ) / (D.vertices.getD k (0, 1)).2

/-! #### The certificate -/

/-- The sizes: `n = (number of finite vertices) + 1 ≥ 3`, `d > 0`, `ω > 0`. -/
def checkSize : Bool :=
  decide (0 < D.d) && decide (0 < D.ω) && D.n == D.vertices.length + 1 && decide (3 ≤ D.n)

/-- Each side triple is a root of positive rank: `r > 0`, `rs = dc² + 1`. -/
def checkRoots : Bool :=
  D.roots.all fun x => decide (0 < x.1) && x.1 * x.2.2 == D.d * x.2.1 ^ 2 + 1

/-- The finite vertices have positive denominators and increase. -/
def checkVertices : Bool :=
  D.vertices.all (fun x => decide (0 < x.2)) &&
    (D.vertices.zip D.vertices.tail).all fun xy => decide (xy.1.1 * xy.2.2 < xy.2.1 * xy.1.2)

/-- The half-turn of side `k` maps `P_k` to `P_{k+1}`. -/
def checkFolding : Bool :=
  (List.range D.n).all fun k =>
    cross (halfTurnMat D.d (D.roots.getD k (0, 0, 0))) (D.ends.getD k (1, 0))
      (D.ends.getD ((k + 1) % D.n) (1, 0))

/-- The product of the half-turn matrices is a nonzero multiple of `!![1, -ω; 0, 1]`. -/
def checkRelation : Bool :=
  (prodMat D.d D.roots).c == 0 && (prodMat D.d D.roots).a == (prodMat D.d D.roots).e &&
    (prodMat D.d D.roots).b == -D.ω * (prodMat D.d D.roots).a && (prodMat D.d D.roots).a != 0

/-- `6(n - 2) = ω(d + 1)`. -/
def checkShift : Bool := 6 * ((D.n : ℤ) - 2) == D.ω * (D.d + 1)

/-- `ρ₀ ⋯ ρ_{n-1} = (-1)ⁿ ⊗𝒪(-ωH)` on the three coordinate vectors. -/
def checkClasses : Bool :=
  [((1 : ℤ), (0 : ℤ), (0 : ℤ)), (0, 1, 0), (0, 0, 1)].all fun v =>
    D.roots.foldr (reflectTriple D.d) v == ((-1 : ℤ) ^ D.n) • tensorTriple D.d (-D.ω) v

/-- **The certificate of a bundle tile**, a boolean function of integers. -/
def check : Bool :=
  D.checkSize && D.checkRoots && D.checkVertices && D.checkFolding && D.checkRelation &&
    D.checkShift && D.checkClasses

variable {D}

lemma check_parts (h : D.check = true) :
    D.checkSize = true ∧ D.checkRoots = true ∧ D.checkVertices = true ∧ D.checkFolding = true ∧
      D.checkRelation = true ∧ D.checkShift = true ∧ D.checkClasses = true := by
  simp only [check, Bool.and_eq_true] at h
  tauto

lemma d_pos (h : D.check = true) : 0 < D.d := by
  have := (check_parts h).1
  simp only [checkSize, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at this
  exact this.1.1.1

lemma ω_pos (h : D.check = true) : 0 < D.ω := by
  have := (check_parts h).1
  simp only [checkSize, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at this
  exact this.1.1.2

lemma n_eq (h : D.check = true) : D.n = D.vertices.length + 1 := by
  have := (check_parts h).1
  simp only [checkSize, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at this
  exact this.1.2

lemma three_le_n (h : D.check = true) : 3 ≤ D.n := by
  have := (check_parts h).1
  simp only [checkSize, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at this
  exact this.2

/-- **The side roots are roots of positive rank.** -/
theorem isRoot_root (h : D.check = true) {k : ℕ} (hk : k < D.n) :
    IsRoot D.d (D.root k) ∧ 0 < (D.root k).r := by
  have hr := (check_parts h).2.1
  simp only [checkRoots, List.all_eq_true, Bool.and_eq_true, decide_eq_true_eq,
    beq_iff_eq] at hr
  have hmem : D.roots.getD k (0, 0, 0) ∈ D.roots := by
    rw [List.getD_eq_getElem _ _ hk]; exact List.getElem_mem hk
  obtain ⟨h0, h1⟩ := hr _ hmem
  exact ⟨(isRoot_iff _ _).2 h1, h0⟩

lemma root_r_pos (h : D.check = true) {k : ℕ} (hk : k < D.n) : 0 < (D.root k).r :=
  (isRoot_root h hk).2

lemma end_ne (h : D.check = true) (k : ℕ) :
    (D.ends.getD k (1, 0)).2 = 0 → (D.ends.getD k (1, 0)).1 ≠ 0 := by
  have hv := (check_parts h).2.2.1
  simp only [checkVertices, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hv
  cases k with
  | zero => simp [ends]
  | succ k =>
    simp only [ends, List.getD_cons_succ]
    by_cases hk : k < D.vertices.length
    · rw [List.getD_eq_getElem _ _ hk]
      have := hv.1 _ (List.getElem_mem hk)
      intro h2; omega
    · rw [List.getD_eq_default _ _ (by omega)]
      simp

/-- **Folding.** The half-turn of side `k` maps its end `P_k` to its other end `P_{k+1}`. -/
theorem halfTurnGL_smul_vertex (h : D.check = true) {k : ℕ} (hk : k < D.n) :
    halfTurnGL ℚ D.d (D.root k) • D.vertex k = D.vertex ((k + 1) % D.n) := by
  have hf := (check_parts h).2.2.2.1
  simp only [checkFolding, List.all_eq_true, List.mem_range] at hf
  have hd : D.d ≠ 0 := (d_pos h).ne'
  have hroot := (isRoot_root h hk).1
  refine smul_toPoint_of_cross (M := halfTurnMat D.d (D.roots.getD k (0, 0, 0))) ?_ _ ?_
    (end_ne h _) (end_ne h _) (hf k hk)
  · have := (isRoot_iff _ _).1 hroot
    simp only [root, toMukai] at this
    simp only [halfTurnMat]
    intro h0
    apply hd
    linear_combination h0 - D.d * this
  · rw [coe_halfTurnGL hd hroot, toMatrix_halfTurnMat]; rfl

/-- The half-turn of a root is an involution of the projective line. -/
lemma halfTurnGL_smul_smul {d : ℤ} (hd : d ≠ 0) {δ : MukaiVector ℤ} (hδ : IsRoot d δ)
    (x : OnePoint ℚ) : halfTurnGL ℚ d δ • halfTurnGL ℚ d δ • x = x := by
  rw [← mul_smul]
  have hrs : (δ.r * δ.s : ℚ) = d * δ.c ^ 2 + 1 := by exact_mod_cast (isRoot_iff d δ).1 hδ
  have hm : ((halfTurnGL ℚ d δ * halfTurnGL ℚ d δ : GL (Fin 2) ℚ) : Matrix (Fin 2) (Fin 2) ℚ) =
      (-(d : ℚ)) • ((1 : GL (Fin 2) ℚ) : Matrix (Fin 2) (Fin 2) ℚ) := by
    rw [Units.val_mul, coe_halfTurnGL_eq hd hδ, mul_fin_two, Units.val_one]
    ext i j
    fin_cases i <;> fin_cases j <;> simp <;>
      first | ring1 | linear_combination (d : ℚ) * hrs | linear_combination (-(d : ℚ)) * hrs
  rw [smul_eq_of_coe_eq_smul (neg_ne_zero.2 (by exact_mod_cast hd)) hm x, one_smul]

/-- **Folding, the other way.** The half-turn of side `k` maps `P_{k+1}` back to `P_k`. -/
theorem halfTurnGL_smul_vertex_succ (h : D.check = true) {k : ℕ} (hk : k < D.n) :
    halfTurnGL ℚ D.d (D.root k) • D.vertex ((k + 1) % D.n) = D.vertex k := by
  rw [← halfTurnGL_smul_vertex h hk,
    halfTurnGL_smul_smul (d_pos h).ne' (isRoot_root h hk).1]

/-- **The relation as matrices.** The product of the half-turn matrices of the sides, from left to
right, is a nonzero multiple of the translation `!![1, -ω; 0, 1]`. -/
theorem prod_halfTurnMatrix (h : D.check = true) :
    ∃ a : ℤ, a ≠ 0 ∧ (D.roots.map fun x => halfTurnMatrix D.d (toMukai x)).prod =
      a • !![1, -D.ω; 0, 1] := by
  have hr := (check_parts h).2.2.2.2.1
  simp only [checkRelation, Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ne_eq] at hr
  obtain ⟨⟨⟨hc, hae⟩, hb⟩, ha⟩ := hr
  refine ⟨(prodMat D.d D.roots).a, ha, ?_⟩
  rw [← toMatrix_prodMat]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Mat.toMatrix, hc, hae, hb, mul_comm]

lemma coe_prod_halfTurnGL (K : Type*) [Field K] [CharZero K] (h : D.check = true) :
    (((D.roots.map fun x => halfTurnGL K D.d (toMukai x)).prod : GL (Fin 2) K) :
      Matrix (Fin 2) (Fin 2) K) =
      ((D.roots.map fun x => halfTurnMatrix D.d (toMukai x)).prod).map (Int.castRingHom K) := by
  have hd : D.d ≠ 0 := (d_pos h).ne'
  have hroots : ∀ x ∈ D.roots, IsRoot D.d (toMukai x) := by
    intro x hx
    have hr := (check_parts h).2.1
    simp only [checkRoots, List.all_eq_true, Bool.and_eq_true, decide_eq_true_eq,
      beq_iff_eq] at hr
    exact (isRoot_iff _ _).2 (hr x hx).2
  rw [← Units.coeHom_apply, map_list_prod, ← RingHom.mapMatrix_apply, map_list_prod,
    List.map_map, List.map_map]
  congr 1
  apply List.map_congr_left
  intro x hx
  simp only [Function.comp_apply, Units.coeHom_apply, RingHom.mapMatrix_apply]
  exact coe_halfTurnGL hd (hroots x hx)

/-- **The relation on the projective line.** `s₀s₁⋯s_{n-1}` acts as `z ↦ z - ω`. -/
theorem prod_halfTurnGL_smul (h : D.check = true) (x : OnePoint ℚ) :
    (D.roots.map fun x => halfTurnGL ℚ D.d (toMukai x)).prod • x = translation (-D.ω) • x := by
  obtain ⟨a, ha, hprod⟩ := prod_halfTurnMatrix h
  refine smul_eq_of_coe_eq_smul (a := a) (by exact_mod_cast ha) ?_ x
  rw [coe_prod_halfTurnGL ℚ h, hprod, coe_translation]
  ext i j
  fin_cases i <;> fin_cases j <;> simp

/-- **The relation in `PGL(2, ℝ)`.** `s₀s₁⋯s_{n-1} = (z ↦ z - ω)`. -/
theorem prod_halfTurnPGL (h : D.check = true) :
    (D.roots.map fun x => halfTurnPGL D.d (toMukai x)).prod = translationPGL (-D.ω) := by
  obtain ⟨a, ha, hprod⟩ := prod_halfTurnMatrix h
  have ha' : (a : ℝ) ≠ 0 := by exact_mod_cast ha
  have : (D.roots.map fun x => halfTurnPGL D.d (toMukai x)) =
      (D.roots.map fun x => halfTurnGL ℝ D.d (toMukai x)).map ProjGenLinGroup.mk := by
    rw [List.map_map]; rfl
  rw [this, ← map_list_prod, translationPGL, ProjGenLinGroup.mk_eq_mk_iff]
  refine ⟨(Units.mk0 (a : ℝ) ha')⁻¹, Units.ext ?_⟩
  rw [Units.val_mul, coe_prod_halfTurnGL ℝ h, hprod, coe_translationGL,
    GeneralLinearGroup.coe_scalar, Matrix.scalar_apply]
  ext i j
  rw [Matrix.mul_diagonal]
  fin_cases i <;> fin_cases j <;> simp [ha']
  field_simp

/-- **The shift of the cusp element.** `6(n - 2) = ω(d + 1)`, so `n - 2 = ω(d + 1)/6`. -/
theorem six_mul_n_sub_two (h : D.check = true) : 6 * ((D.n : ℤ) - 2) = D.ω * (D.d + 1) := by
  have := (check_parts h).2.2.2.2.2.1
  simpa [checkShift] using this

/-- **The cusp element on classes.** `ρ_{δ₀} ∘ ⋯ ∘ ρ_{δ_{n-1}} = (-1)ⁿ (⊗𝒪(-ωH))` on Mukai
vectors. -/
theorem reflect_prod (h : D.check = true) (v : MukaiVector ℤ) :
    D.roots.foldr (fun x w => BilinearForm.reflect (mukaiForm D.d) (toMukai x) w) v =
      ((-1 : ℤ) ^ D.n) • tensorLineBundle D.d (-D.ω) v := by
  have hc := (check_parts h).2.2.2.2.2.2
  simp only [checkClasses, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true,
    beq_iff_eq] at hc
  obtain ⟨h₁, h₂, h₃⟩ := hc
  rw [← reflectProd_apply]
  have key : reflectProd D.d D.roots =
      ((-1 : ℤ) ^ D.n) • tensorLineBundle D.d (-D.ω) := by
    apply linearMap_ext
    · have := congrArg toMukai h₁
      rw [toMukai_foldr_reflectTriple, toMukai_smul, toMukai_tensorTriple] at this
      exact this
    · have := congrArg toMukai h₂
      rw [toMukai_foldr_reflectTriple, toMukai_smul, toMukai_tensorTriple] at this
      exact this
    · have := congrArg toMukai h₃
      rw [toMukai_foldr_reflectTriple, toMukai_smul, toMukai_tensorTriple] at this
      exact this
  rw [key]; rfl

/-! #### Holes on the sides -/

/-- The finite vertex `v_k` as a rational number. -/
def vertexRat (k : ℕ) : ℚ := ((D.vertices.getD k (0, 1)).1 : ℚ) / (D.vertices.getD k (0, 1)).2

/-- **The holes lie on the half circles.** For `0 < k < n - 1` the side `k` is the half circle
from `a = v_{k-1}` to `b = v_k`, and the hole `h = c/r + i/(r√d)` of `δ_k = (r, c, s)` lies on it:
`(c/r - (a + b)/2)² + 1/(dr²) = ((b - a)/2)²`, that is `|h - (a + b)/2| = (b - a)/2`. -/
theorem hole_mem_side (h : D.check = true) {k : ℕ} (hk0 : 0 < k) (hk : k + 1 < D.n) :
    (((D.root k).c : ℚ) / (D.root k).r - (D.vertexRat (k - 1) + D.vertexRat k) / 2) ^ 2 +
        1 / (D.d * (D.root k).r ^ 2) = ((D.vertexRat k - D.vertexRat (k - 1)) / 2) ^ 2 := by
  have hn := n_eq h
  have hf := (check_parts h).2.2.2.1
  simp only [checkFolding, List.all_eq_true, List.mem_range] at hf
  have hfk := hf k (by omega)
  have hv := (check_parts h).2.2.1
  simp only [checkVertices, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hv
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  have hmod : (k' + 1 + 1) % D.n = k' + 2 := Nat.mod_eq_of_lt (by omega)
  rw [hmod] at hfk
  simp only [ends, List.getD_cons_succ] at hfk
  simp only [vertexRat, Nat.add_sub_cancel]
  have hk1 : k' < D.vertices.length := by omega
  have hk2 : k' + 1 < D.vertices.length := by omega
  rw [List.getD_eq_getElem _ _ hk1, List.getD_eq_getElem _ _ hk2] at hfk ⊢
  have hq : (0 : ℚ) < D.vertices[k'].2 := by exact_mod_cast hv.1 _ (List.getElem_mem hk1)
  have hq' : (0 : ℚ) < D.vertices[k' + 1].2 := by
    exact_mod_cast hv.1 _ (List.getElem_mem hk2)
  have hroot := isRoot_root h (show k' + 1 < D.n by omega)
  have hrs := (isRoot_iff _ _).1 hroot.1
  have hr : (0 : ℚ) < (D.root (k' + 1)).r := by exact_mod_cast hroot.2
  have hd : (0 : ℚ) < D.d := by exact_mod_cast d_pos h
  simp only [cross, halfTurnMat, beq_iff_eq] at hfk
  set r : ℚ := ((D.root (k' + 1)).r : ℚ) with hr_def
  set c : ℚ := ((D.root (k' + 1)).c : ℚ) with hc_def
  set p := D.vertices[k']
  set p' := D.vertices[k' + 1]
  have hfk' : ((D.d * c * p.1 + -(D.root (k' + 1)).s * p.2) * p'.2 : ℚ) =
      (D.d * r * p.1 + -(D.d * c) * p.2) * p'.1 := by
    simp only [hr_def, hc_def, root, toMukai] at hfk ⊢
    exact_mod_cast hfk
  have hrsQ : (r * (D.root (k' + 1)).s : ℚ) = D.d * c ^ 2 + 1 := by
    simp only [hr_def, hc_def]; exact_mod_cast hrs
  have hE : (D.d : ℚ) * (r * p.1 - c * p.2) * (r * p'.1 - c * p'.2) = -(p.2 * p'.2) := by
    linear_combination (-r) * hfk' - (p.2 * p'.2) * hrsQ
  have hK : (D.d : ℚ) * (r * (p.1 / p.2) - c) * (r * (p'.1 / p'.2) - c) = -1 := by
    field_simp
    linear_combination hE
  have hid : ∀ a b : ℚ, (c / r - (a + b) / 2) ^ 2 + 1 / (D.d * r ^ 2) - ((b - a) / 2) ^ 2 =
      (D.d * (r * a - c) * (r * b - c) + 1) / (D.d * r ^ 2) := by
    intro a b
    field_simp
    ring
  rw [← sub_eq_zero, hid, hK]
  simp

/-- **The holes lie on the vertical sides.** The hole of `δ₀` lies over `v₀` and that of
`δ_{n-1}` over `v_{n-2}`: `c/r = v`. -/
theorem root_c_div_r (h : D.check = true) :
    ((D.root 0).c : ℚ) / (D.root 0).r =
        ((D.vertices.getD 0 (0, 1)).1 : ℚ) / (D.vertices.getD 0 (0, 1)).2 ∧
      ((D.root (D.n - 1)).c : ℚ) / (D.root (D.n - 1)).r =
        ((D.vertices.getD (D.n - 2) (0, 1)).1 : ℚ) / (D.vertices.getD (D.n - 2) (0, 1)).2 := by
  have hn := n_eq h
  have h3 := three_le_n h
  have hf := (check_parts h).2.2.2.1
  simp only [checkFolding, List.all_eq_true, List.mem_range] at hf
  have hv := (check_parts h).2.2.1
  simp only [checkVertices, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hv
  constructor
  · have hf0 := hf 0 (by omega)
    rw [Nat.mod_eq_of_lt (show 0 + 1 < D.n by omega)] at hf0
    simp only [ends, List.getD_cons_zero, List.getD_cons_succ] at hf0
    have hk : 0 < D.vertices.length := by omega
    rw [List.getD_eq_getElem _ _ hk] at hf0 ⊢
    have hq : (0 : ℚ) < D.vertices[0].2 := by exact_mod_cast hv.1 _ (List.getElem_mem hk)
    have hr : (0 : ℚ) < (D.root 0).r := by exact_mod_cast root_r_pos h (show 0 < D.n by omega)
    have hd : (0 : ℚ) < D.d := by exact_mod_cast d_pos h
    simp only [cross, halfTurnMat, beq_iff_eq, mul_one, mul_zero, add_zero] at hf0
    have : ((D.d * (D.root 0).c) * D.vertices[0].2 : ℚ) =
        (D.d * (D.root 0).r) * D.vertices[0].1 := by
      simp only [root, toMukai] at hf0 ⊢; exact_mod_cast hf0
    rw [div_eq_div_iff hr.ne' hq.ne']
    apply mul_left_cancel₀ hd.ne'
    linear_combination this
  · have hf0 := hf (D.n - 1) (by omega)
    rw [show D.n - 1 + 1 = D.n by omega, Nat.mod_self] at hf0
    simp only [ends, List.getD_cons_zero] at hf0
    rw [show D.n - 1 = (D.n - 2) + 1 by omega, List.getD_cons_succ] at hf0
    have hk : D.n - 2 < D.vertices.length := by omega
    rw [List.getD_eq_getElem _ _ hk] at hf0 ⊢
    have hq : (0 : ℚ) < D.vertices[D.n - 2].2 := by exact_mod_cast hv.1 _ (List.getElem_mem hk)
    have hr : (0 : ℚ) < (D.root (D.n - 1)).r := by
      exact_mod_cast root_r_pos h (show D.n - 1 < D.n by omega)
    have hd : (0 : ℚ) < D.d := by exact_mod_cast d_pos h
    simp only [cross, halfTurnMat, beq_iff_eq, mul_zero, mul_one] at hf0
    rw [show D.n - 2 + 1 = D.n - 1 by omega] at hf0
    have : (D.d * (D.root (D.n - 1)).c * D.vertices[D.n - 2].2 : ℚ) =
        D.d * (D.root (D.n - 1)).r * D.vertices[D.n - 2].1 := by
      simp only [root, toMukai] at hf0 ⊢
      have hf0' := hf0.symm
      exact_mod_cast (by linarith : _ = _)
    rw [div_eq_div_iff hr.ne' hq.ne']
    apply mul_left_cancel₀ hd.ne'
    linear_combination this

/-! #### Every window -/

/-- The half-turns `s_j`, `j ∈ ℤ`, of the sides of the tile and its translates: the root of side
`j = qn + k`, `0 ≤ k < n`, is `δ_k ⊗ 𝒪(qωH)`, whose hole is that of `δ_k` moved by `qω`. -/
noncomputable def halfTurnSeq (j : ℤ) : PGL(2, ℝ) :=
  halfTurnPGL D.d (tensorLineBundle D.d (D.ω * (j / D.n)) (D.root (j % D.n).toNat))

variable (D) in
lemma map_range_root (f : MukaiVector ℤ → PGL(2, ℝ)) :
    (List.range D.n).map (fun k => f (D.root k)) = D.roots.map fun x => f (toMukai x) := by
  apply List.ext_getElem
  · simp [n]
  · intro i h1 h2
    simp only [List.getElem_map, List.getElem_range, root]
    rw [List.getD_eq_getElem]

/-- **The relation for every window.** For every `j ∈ ℤ`,
`s_j s_{j+1} ⋯ s_{j+n-1} = (z ↦ z - ω)`. -/
theorem window_prod (h : D.check = true) (j : ℤ) :
    ((List.range D.n).map fun i : ℕ => D.halfTurnSeq (j + i)).prod = translationPGL (-D.ω) := by
  have hd : D.d ≠ 0 := (d_pos h).ne'
  have hn : (0 : ℤ) < D.n := by have := three_le_n h; omega
  have hroot : ∀ j : ℤ, IsRoot D.d (D.root (j % D.n).toNat) := by
    intro j
    have h0 := Int.emod_nonneg j hn.ne'
    have h1 := Int.emod_lt_of_pos j hn
    exact (isRoot_root h (by omega)).1
  set τ := translationPGL (D.ω : ℝ) with hτ
  have hω : ∀ q : ℤ, translationPGL ((D.ω * q : ℤ) : ℝ) = τ ^ q := by
    intro q; rw [hτ, translationPGL_zpow]; push_cast; ring_nf
  have key : ∀ j : ℤ, D.halfTurnSeq j =
      τ ^ (j / D.n) * halfTurnPGL D.d (D.root (j % D.n).toNat) * τ ^ (-(j / D.n)) := by
    intro j
    rw [halfTurnSeq, halfTurnPGL_tensorLineBundle hd (hroot j), ← Int.cast_neg,
      show -(D.ω * (j / D.n)) = D.ω * (-(j / D.n)) by ring, hω, hω]
  have h0 : ((List.range D.n).map fun i : ℕ => D.halfTurnSeq (i : ℤ)).prod = τ⁻¹ := by
    have : (List.range D.n).map (fun i : ℕ => D.halfTurnSeq (i : ℤ)) =
        (List.range D.n).map (fun i => halfTurnPGL D.d (D.root i)) := by
      apply List.map_congr_left
      intro i hi
      rw [List.mem_range] at hi
      have hi' : (i : ℤ) < D.n := by exact_mod_cast hi
      rw [key, Int.ediv_eq_zero_of_lt (by omega) hi', Int.emod_eq_of_lt (by omega) hi']
      simp
    rw [this, map_range_root, prod_halfTurnPGL h, hτ, ← translationPGL_neg]
  have := TileGallery.prod_window (fun j => D.halfTurnSeq j) τ
    (fun j => by
      rw [key, key, Int.add_ediv_of_dvd_right (dvd_refl _), Int.ediv_self hn.ne',
        Int.add_emod_right]
      group)
    (fun j => by
      rw [key]
      calc τ ^ (j / D.n) * halfTurnPGL D.d (D.root (j % D.n).toNat) * τ ^ (-(j / D.n)) *
            (τ ^ (j / D.n) * halfTurnPGL D.d (D.root (j % D.n).toNat) * τ ^ (-(j / D.n))) =
            τ ^ (j / D.n) * (halfTurnPGL D.d (D.root (j % D.n).toNat) *
              halfTurnPGL D.d (D.root (j % D.n).toNat)) * τ ^ (-(j / D.n)) := by group
        _ = 1 := by rw [halfTurnPGL_mul_self hd (hroot j)]; group)
    h0 j
  rw [this, hτ, ← translationPGL_neg]

/-! ### The polygon -/

/-- **The bundle tile as a region of the upper half-plane**: the ideal polygon with vertices
`∞, v₀, …, v_{n-2}`, the points with `v₀ ≤ Re z ≤ v_{n-2}` outside the half circles on
`[v_{k-1}, v_k]`. -/
noncomputable def polygon : Set UpperHalfPlane :=
  {z | D.vertexReal 0 ≤ z.re ∧ z.re ≤ D.vertexReal (D.n - 2) ∧
    ∀ k, k + 1 < D.n - 1 →
      ((D.vertexReal k + D.vertexReal (k + 1)) / 2 - z.re) ^ 2 + z.im ^ 2 ≥
        ((D.vertexReal (k + 1) - D.vertexReal k) / 2) ^ 2}

end BundleTileData

/-! ### The seventeen tiles -/

/-- **The bundle tiles of the fifteen degrees with finitely many generators**, with the roots on
their sides and their finite vertices; `bundleTile 3` is the first of the three tiles for `d = 3`.
Any other `d` gives the empty tile. -/
def bundleTile : ℕ → BundleTileData
  | 1 => ⟨1, 3, [(1, 0, 1), (1, 1, 2), (1, 2, 5)], [(0, 1), (2, 1)]⟩
  | 2 => ⟨2, 4, [(1, 0, 1), (1, 1, 3), (1, 2, 9), (1, 3, 19)], [(0, 1), (3, 2), (3, 1)]⟩
  | 3 => ⟨3, 3, [(1, 0, 1), (2, 1, 2), (1, 1, 4), (1, 2, 13)], [(0, 1), (2, 3), (2, 1)]⟩
  | 5 => ⟨5, 2, [(1, 0, 1), (2, 1, 3), (1, 1, 6), (2, 3, 23)], [(0, 1), (3, 5), (3, 2)]⟩
  | 7 => ⟨7, 3, [(1, 0, 1), (2, 1, 4), (1, 1, 8), (2, 3, 32), (1, 2, 29), (2, 5, 88)],
      [(0, 1), (4, 7), (4, 3), (12, 7), (5, 2)]⟩
  | 11 => ⟨11, 1, [(1, 0, 1), (3, 1, 4), (2, 1, 6), (3, 2, 15)], [(0, 1), (4, 11), (2, 3)]⟩
  | 17 => ⟨17, 2, [(1, 0, 1), (3, 1, 6), (2, 1, 9), (3, 2, 23), (1, 1, 18), (3, 4, 91),
      (2, 3, 77), (3, 5, 142)], [(0, 1), (6, 17), (3, 5), (13, 17), (5, 4), (24, 17), (5, 3)]⟩
  | 19 => ⟨19, 3, [(1, 0, 1), (4, 1, 5), (2, 1, 10), (4, 3, 43), (1, 1, 20), (4, 5, 119),
      (2, 3, 86), (4, 7, 233), (1, 2, 77), (4, 9, 385), (2, 5, 238), (4, 11, 575)],
      [(0, 1), (5, 19), (5, 9), (102, 133), (38, 31), (79, 57), (21, 13), (236, 133), (67, 30),
        (93, 38), (11, 4)]⟩
  | 23 => ⟨23, 1, [(1, 0, 1), (4, 1, 6), (3, 1, 8), (2, 1, 12), (3, 2, 31), (4, 3, 52)],
      [(0, 1), (6, 23), (2, 5), (14, 23), (3, 4)]⟩
  | 29 => ⟨29, 2, [(1, 0, 1), (5, 1, 6), (3, 1, 10), (2, 1, 15), (3, 2, 39), (5, 4, 93),
      (1, 1, 30), (5, 6, 209), (3, 4, 155), (2, 3, 131), (3, 5, 242), (5, 9, 470)],
      [(0, 1), (6, 29), (4, 11), (49, 87), (19, 27), (307, 377), (83, 70), (188, 145), (23, 16),
        (95, 58), (9, 5)]⟩
  | 31 => ⟨31, 3, [(1, 0, 1), (4, 1, 8), (5, 2, 25), (2, 1, 16), (5, 3, 56), (4, 3, 70),
      (1, 1, 32), (4, 5, 194), (5, 7, 304), (2, 3, 140), (5, 8, 397), (4, 7, 380), (1, 2, 125),
      (4, 9, 628), (5, 12, 893), (2, 5, 388), (5, 13, 1048), (4, 11, 938)],
      [(0, 1), (8, 31), (9, 22), (73, 124), (5, 7), (25, 31), (7, 6), (79, 62), (55, 39),
        (345, 217), (19, 11), (57, 31), (11, 5), (71, 31), (41, 17), (241, 93), (11, 4)]⟩
  | 41 => ⟨41, 2, [(1, 0, 1), (6, 1, 7), (3, 1, 14), (5, 2, 33), (2, 1, 21), (5, 3, 74),
      (3, 2, 55), (6, 5, 171), (1, 1, 42), (6, 7, 335), (3, 4, 219), (5, 7, 402), (2, 3, 185),
      (5, 8, 525), (3, 5, 342), (6, 11, 827)],
      [(0, 1), (7, 41), (7, 20), (86, 205), (19, 33), (105, 164), (10, 13), (173, 205),
        (37, 32), (101, 82), (34, 25), (292, 205), (49, 31), (203, 123), (11, 6)]⟩
  | 47 => ⟨47, 1, [(1, 0, 1), (6, 1, 8), (4, 1, 12), (7, 2, 27), (3, 1, 16), (2, 1, 24),
      (3, 2, 63), (7, 5, 168), (4, 3, 106), (6, 5, 196)],
      [(0, 1), (8, 47), (4, 15), (29, 94), (3, 7), (27, 47), (9, 13), (69, 94), (5, 6)]⟩
  | 59 => ⟨59, 1, [(1, 0, 1), (6, 1, 10), (5, 1, 12), (4, 1, 15), (3, 1, 20), (7, 3, 76),
      (2, 1, 30), (7, 4, 135), (3, 2, 79), (4, 3, 133), (5, 4, 189), (6, 5, 246)],
      [(0, 1), (10, 59), (2, 9), (17, 59), (3, 8), (77, 177), (13, 23), (37, 59), (5, 7),
        (46, 59), (5, 6)]⟩
  | 71 => ⟨71, 1, [(1, 0, 1), (8, 1, 9), (6, 1, 12), (4, 1, 18), (3, 1, 24), (8, 3, 80),
      (5, 2, 57), (2, 1, 36), (5, 3, 128), (8, 5, 222), (3, 2, 95), (4, 3, 160), (6, 5, 296),
      (8, 7, 435)],
      [(0, 1), (9, 71), (3, 17), (93, 355), (27, 76), (329, 852), (26, 59), (278, 497),
        (62, 101), (412, 639), (31, 42), (117, 142), (7, 8)]⟩
  | _ => ⟨0, 0, [], []⟩

/-- The fifteen degrees `d` in which the group of spherical twists is finitely generated. -/
def finiteDegrees : List ℕ := [1, 2, 3, 5, 7, 11, 17, 19, 23, 29, 31, 41, 47, 59, 71]

/-- The three bundle tiles for `d = 3`, one for each choice of a diagonal of the hexagon about the
hole of the bundle `A` of class `(2, 1, 2)`: the bundles `(𝒪, A, 𝒪(H), 𝒪(2H))`,
`(𝒪, 𝒪(H), A(H), 𝒪(2H))` and `(𝒪, 𝒪(H), 𝒪(2H), A(2H))`. -/
def bundleTileThree : Fin 3 → BundleTileData
  | 0 => bundleTile 3
  | 1 => ⟨3, 3, [(1, 0, 1), (1, 1, 4), (2, 3, 14), (1, 2, 13)], [(0, 1), (4, 3), (2, 1)]⟩
  | 2 => ⟨3, 3, [(1, 0, 1), (1, 1, 4), (1, 2, 13), (2, 5, 38)], [(0, 1), (4, 3), (5, 2)]⟩

/-- **The certificates of the fifteen bundle tiles pass**, checked by evaluation. -/
theorem check_bundleTile : ∀ d ∈ finiteDegrees, (bundleTile d).check = true := by
  decide

/-- **The certificates of the three tiles for `d = 3` pass.** -/
theorem check_bundleTileThree : ∀ i, (bundleTileThree i).check = true := by
  decide

/-- The number of sides and the translation length of the fifteen bundle tiles. -/
theorem bundleTile_n_ω :
    (finiteDegrees.map fun d => ((bundleTile d).n, (bundleTile d).ω)) =
      [(3, 3), (4, 4), (4, 3), (4, 2), (6, 3), (4, 1), (8, 2), (12, 3), (6, 1), (12, 2), (18, 3),
        (16, 2), (10, 1), (12, 1), (14, 1)] := by
  decide

end AlgebraicGeometry.K3.PicardRankOne
