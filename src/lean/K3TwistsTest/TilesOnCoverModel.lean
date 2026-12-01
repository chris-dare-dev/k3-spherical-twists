/-
Copyright (c) 2026 Chris Dare. All rights reserved.
Released under the MIT license.
-/
import K3Twists.AlgebraicGeometry.Surface.K3.PicardRankOne.TilesOnCover

/-!
# The field lists of `TiledCoverHypotheses` and `CuspHypotheses` can be met

A model in degree `d = 2`, the quartic, with the bundle tile `0, 3/2, 3, ∞` and the twists
`t₀, …, t₃` of `𝒪, …, 𝒪(3H)`:

* `G` is the free group on `t₀, …, t₃`, which is the group of spherical twists of a quartic of
  Picard rank one (Nordskova–Van den Bergh, arXiv:2412.06023, Theorem 6.6), and it acts on the
  upper half-plane by the actual half-turns `s_k(z) = k - 1/(2(z - k))`;
* the lifted tiles are replaced by `G` itself, with `D̃ = 1`, and the marked cusps by the cosets
  `G/⟨c⟩` of the cusp element `c = t₀t₁t₂t₃`, with `∞̃ = ⟨c⟩` and `P̂_k = (t₀⋯t_{k-1})⁻¹⟨c⟩`;
* for `CuspHypotheses`, the objects are the shifts `𝒪_x[n]` of one point, on which `G` acts
  trivially, and there are no stability conditions, so the fields about them hold vacuously.

The relation `s₀s₁s₂s₃ = (z ↦ z - 4)` is the certified one, `BundleTileData.prod_halfTurnPGL`.
The model shows that the field lists are not contradictory; the field
`TiledCoverHypotheses.exists_toPGL_eq` holds in it because the ends are cosets of `⟨c⟩`, not because
the stabiliser of `∞` in `Γ` has been computed.

Built by `lake test`.
-/

namespace AlgebraicGeometry.K3.PicardRankOne.TilesOnCoverModel

open MukaiVector TileGallery
open scoped MatrixGroups

/-- The free group on the four twists of `𝒪, …, 𝒪(3H)`. -/
abbrev G := FreeGroup (Fin 4)

/-- The cusp element `c = t₀t₁t₂t₃`. -/
def c : G := FreeGroup.of 0 * FreeGroup.of 1 * FreeGroup.of 2 * FreeGroup.of 3

/-- The marked cusps, as the cosets of `⟨c⟩`. -/
abbrev End := G ⧸ Subgroup.zpowers c

/-- The roots `(1, k, 2k² + 1)` of `𝒪(kH)`, `k = 0, …, 3`. -/
def root : Fin 4 → MukaiVector ℤ := ![⟨1, 0, 1⟩, ⟨1, 1, 3⟩, ⟨1, 2, 9⟩, ⟨1, 3, 19⟩]

/-- `G` acting on the half-plane by the half-turns of the sides. -/
noncomputable def toPGL : G →* PGL(2, ℝ) := FreeGroup.lift fun i => halfTurnPGL 2 (root i)

lemma prod_halfTurnPGL :
    (List.ofFn fun i => halfTurnPGL 2 (root i)).prod = translationPGL (-4) := by
  have h := BundleTileData.prod_halfTurnPGL (check_bundleTile 2 (by simp [finiteDegrees]))
  simpa [bundleTile, BundleTile.toMukai, root, List.ofFn_succ] using h

lemma toPGL_c : toPGL c = translationPGL (-4) := by
  rw [← prod_halfTurnPGL]
  simp [c, toPGL, List.ofFn_succ, mul_assoc]

lemma mem_zpowers_of_smul {g : G} (hg : g • ((1 : G) : End) = ((1 : G) : End)) :
    ∃ k : ℤ, g = c ^ k := by
  rw [MulAction.Quotient.smul_mk, smul_eq_mul, mul_one, QuotientGroup.eq, mul_one,
    Subgroup.inv_mem_iff, Subgroup.mem_zpowers_iff] at hg
  obtain ⟨k, hk⟩ := hg
  exact ⟨k, hk.symm⟩

lemma toPGL_c_zpow (k : ℤ) : toPGL (c ^ k) = translationPGL ((-k) * 4) := by
  rw [map_zpow, toPGL_c, translationPGL_zpow]
  congr 1
  ring

/-- The ends `P̂_k = (t₀⋯t_{k-1})⁻¹⟨c⟩` of the base tile. -/
def vertexEnd : Fin 4 → End :=
  ![((1 : G) : End), (((FreeGroup.of 0)⁻¹ : G) : End),
    (((FreeGroup.of 0 * FreeGroup.of 1)⁻¹ : G) : End),
    (((FreeGroup.of 0 * FreeGroup.of 1 * FreeGroup.of 2)⁻¹ : G) : End)]

/-- **The model of `TiledCoverHypotheses`** in degree `2`. -/
noncomputable def model : TiledCoverHypotheses G G End 3 where
  d := 2
  ω := 4
  ω_ne_zero := by norm_num
  root := root
  t := FreeGroup.of
  basis := MulEquiv.refl _
  basis_of _ := rfl
  toPGL := toPGL
  toPGL_t i := by simp [toPGL]
  prod_halfTurnPGL := by rw [prod_halfTurnPGL]; norm_num
  baseTile := 1
  existsUnique_smul_baseTile T := ⟨T, by simp, fun g hg => by simpa using hg⟩
  across T c := T * letter FreeGroup.of c
  across_baseTile _ := by simp
  across_smul _ _ _ := by simp [mul_assoc]
  vertexEnd := vertexEnd
  t_smul_vertexEnd k := by
    fin_cases k <;> simp [vertexEnd, MulAction.Quotient.smul_mk]
    rw [QuotientGroup.eq, Subgroup.mem_zpowers_iff]
    refine ⟨-1, ?_⟩
    rw [zpow_neg, zpow_one, c]
    group
  exists_toPGL_eq g hg := by
    obtain ⟨k, rfl⟩ := mem_zpowers_of_smul (by simpa [vertexEnd] using hg)
    exact ⟨-k, by rw [toPGL_c_zpow]; push_cast; ring_nf⟩
  eq_one_of_toPGL_eq_one g h1 hg := by
    obtain ⟨k, rfl⟩ := mem_zpowers_of_smul (by simpa [vertexEnd] using hg)
    rw [toPGL_c_zpow, translationPGL_eq_one_iff] at h1
    have : (k : ℝ) = 0 := by linarith
    have hk : k = 0 := by exact_mod_cast this
    rw [hk, zpow_zero]

/-- In the model the cusp element is `c`, it fixes `∞̃`, and its powers fix `∞̃` and nothing else
does. -/
example : model.cusp • model.vertexEnd 0 = model.vertexEnd 0 := model.cusp_smul_vertexEnd

example : MulAction.stabilizer G (model.vertexEnd 0) = Subgroup.zpowers model.cusp :=
  model.stabilizer_vertexEnd

/-! ### Point sheaves -/

/-- The object `n` is `𝒪_x[n]`. -/
abbrev Obj := ℤ

/-- `v(𝒪_x[n]) = (-1)ⁿ (0, 0, 1)`. -/
def cl (n : Obj) : MukaiVector ℤ := if Even n then point else -point

/-- `G` acts trivially on the shifts of the point. -/
instance : MulAction G Obj where
  smul _ n := n
  one_smul _ := rfl
  mul_smul _ _ _ := rfl

/-- `G` acts trivially on the (empty) space of stability conditions. -/
instance : MulAction G Empty where
  smul _ σ := σ
  one_smul _ := rfl
  mul_smul _ _ _ := rfl

/-- The inputs of "Visibility on the cover" for the shifts of one point and no stability
conditions, with `G` acting trivially. -/
noncomputable def visibility : VisibilityHypotheses Obj Empty Empty G where
  d := 2
  d_pos := by norm_num
  cl := cl
  cl_vadd_one n := by
    simp only [cl, vadd_eq_add]
    by_cases h : Even n
    · have : ¬Even (1 + n) := by rw [add_comm, Int.even_add_one]; exact not_not.mpr h
      simp [h, this]
    · have : Even (1 + n) := by rw [add_comm, Int.even_add_one]; exact h
      simp only [h, this, ↓reduceIte]
      ext <;> simp
  Spherical _ := False
  spherical_vadd _ _ h := h
  isRoot_cl _ h := h.elim
  base σ := σ.elim
  base_mem σ := σ.elim
  charge σ := σ.elim
  normalization σ := σ.elim
  charge_eq σ := σ.elim
  charge_ne_zero σ := σ.elim
  Semistable σ := σ.elim
  Stable σ := σ.elim
  semistable_of_stable σ := σ.elim
  stable_vadd σ := σ.elim
  phase σ := σ.elim
  phase_vadd σ := σ.elim
  charge_cl σ := σ.elim
  factors σ := σ.elim
  factors_stable σ := σ.elim
  factors_sum σ := σ.elim
  stable_of_length_factors σ := σ.elim
  spherical_of_mem_factors σ := σ.elim
  pairing_nonneg σ := σ.elim
  isOpen_stable _ := by
    convert isOpen_empty
  isClosed_semistable _ := by
    convert isClosed_empty
  root ℓ := ℓ.elim
  isRoot_root ℓ := ℓ.elim
  root_r_pos ℓ := ℓ.elim
  Sees σ := σ.elim
  segmentClear_of_sees σ := σ.elim
  exists_sees σ := σ.elim
  isPreconnected_sees _ := by
    convert isPreconnected_empty
  sphere ℓ := ℓ.elim
  spherical_sphere ℓ := ℓ.elim
  cl_sphere ℓ := ℓ.elim
  exists_stable_sphere ℓ := ℓ.elim
  sphere_injective ℓ := ℓ.elim
  exists_stable _ h := h.elim
  stable_smul _ σ := σ.elim
  act _ v := v
  pairing_act _ _ _ := rfl
  act_one _ := rfl
  act_mul _ _ _ := rfl
  cl_smul _ _ := rfl
  charge_smul _ σ := σ.elim
  point := 0
  cl_point := by simp [cl]
  Geometric σ := σ.elim
  stable_point_iff σ := σ.elim
  OnGeometricSheet σ := σ.elim
  geometric_iff σ := σ.elim

/-- **The model of `CuspHypotheses`**: the point sheaf is `𝒪_x[0]`; the class of `c(𝒪_x)` is
`(0, 0, 1) = (-1)⁴ (0, 0, 1)` since `G` acts trivially. -/
noncomputable def cuspModel : CuspHypotheses visibility model where
  IsPoint n := n = 0
  isPoint_point := rfl
  smul_vadd _ _ _ := rfl
  stable_of_isPoint σ := σ.elim
  isPoint_of_stable σ := σ.elim
  smul_vertexEnd_of_geometric _ σ := σ.elim
  geometric_smul_of_smul_vertexEnd _ σ := σ.elim
  cl_cusp_smul E hE := by
    change cl E = _
    rw [hE]
    simp [cl]
  phase_cusp_smul σ := σ.elim

end AlgebraicGeometry.K3.PicardRankOne.TilesOnCoverModel
