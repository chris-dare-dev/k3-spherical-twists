/-
Copyright (c) 2026 Chris Dare. All rights reserved.
Released under the MIT license.
-/
import K3Twists.CategoryTheory.Triangulated.StabilityCondition.WallStep.SphereCount
import K3Twists.LinearAlgebra.Lattice.Arrangement.SignatureTwoOne

/-!
# Walls over a lattice of signature `(2, 1)`

Let `W : WallStep b q v carrier t₁ t₂` be a named wall whose class map `v : K₀ C → Λ` lands in a
lattice with an integral form `q`, and let `ι : Λ → V` be a real model of signature `(2, 1)` for
`q` (`Mukai.SignatureTwoOneModel`: `dim V = 3`, `B` symmetric of signature `(2, 1)`,
`B(ι x, ι y) = q(x, y)`). The structure `WallStep.SignatureTwoOneWall` asks for three inputs:

* `isRoot`: the class of a stable sphere has square `-2`;
* `pairing_nonneg`: non-isomorphic stable spheres of one phase pair nonnegatively;
* `charge`: the wall's charge factors through `ι` by a real-linear `Z : V → ℂ` that does not send
  `V` into a real line. The charge `B(Ω₁, ·) + iB(Ω₂, ·)` of a positive plane is one
  (`WallStep.SignatureTwoOneWall.ofPeriod`).

From these, at every phase:

* `SignatureTwoOneWall.finite`, `SignatureTwoOneWall.card_le_two`: **at most two sphere types**
  (`Mukai.linearIndependent_of_charge`: three would have linearly independent real classes, so the
  charge would send `V` into the ray of the phase);
* `SignatureTwoOneWall.three_le_gram`: **two sphere types pair to at least `3`**
  (`Mukai.two_lt_pairing_of_charge`);
* `SignatureTwoOneWall.anisotropic`: **the wall is anisotropic**: one sphere has no isotropic sum,
  and two spheres of pairing `g ≥ 3` have none (`Matrix.noIsotropic_two`);
* `WallTowerHypotheses.tower_of_signatureTwoOne`: **the tower theorem**, for every lattice of
  signature `(2, 1)`.

The K3 surface of Picard rank one is the instance
`AlgebraicGeometry.K3.PicardRankOne.RankOneWall.signatureTwoOneWall`. Over an anisotropic lattice
the tower theorem is vacuous, since no object of isotropic class is stable; its non-vacuous
instances are the lattices with an isotropic vector.

## The inputs

The three inputs are published facts for a `2`-Calabi–Yau category with a class map of Mukai's
sign, `χ = -q ∘ v`, and a stability condition in the distinguished component: Riemann–Roch gives
`v(S)² = -2` for a spherical object `S`; non-isomorphic stable objects of one phase have
`Hom(S, T) = 0 = Hom(T, S)`, so by Serre duality `q(v(S), v(T)) = dim Ext¹(S, T) ≥ 0`; and the
charge is the pairing with a positive period (Bridgeland, arXiv:math/0307164, Theorem 1.1;
Huybrechts–Macrì–Stellari, arXiv:0710.1645, Proposition 3.10; Bayer–Lahoz–Macrì–Nuer–Perry–
Stellari, arXiv:1902.03284, Theorem 29.1). The library has no `2`-Calabi–Yau triangulated category
whose numerical lattice has signature `(2, 1)` with a stability condition, so the inputs are
fields; the lattice-level instances are the K3 lattice of Picard rank one and the lattices of
`Mukai.A2Sum`.

## Tags

wall, spherical object, Gram matrix, signature, anisotropic, tower
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits Module

universe w u u' u''

namespace CategoryTheory.Triangulated

variable {C : Type u} [Category.{w} C] [HasZeroObject C] [HasShift C ℤ]
  [Preadditive C] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]
  {Λ : Type u'} [AddCommGroup Λ] {V : Type u''} [AddCommGroup V] [Module ℝ V]
  {b : MukaiBudget C} {q : LinearMap.BilinForm ℤ Λ} {v : K₀ C →+ Λ}
  {carrier : Slicing C → ObjectProperty C} {t₁ t₂ : Slicing C}

namespace WallStep

/-- **The rank-one wall inputs over a lattice of signature `(2, 1)`.** The classes of stable
spheres are roots, non-isomorphic stable spheres of one phase pair nonnegatively, and the charge
factors through the real model `ι` by a real-linear map that does not send `V` into a real line.
-/
structure SignatureTwoOneWall (W : WallStep b q v carrier t₁ t₂) (B : LinearMap.BilinForm ℝ V)
    (ι : Λ →+ V) : Prop where
  /-- The lattice: `ι` is a real model of signature `(2, 1)` for `q`. -/
  model : Mukai.SignatureTwoOneModel q B ι
  /-- **Riemann–Roch**: a stable rigid object `S` of a `2`-Calabi–Yau category has
  `χ(S, S) = 2`, so `q(v(S), v(S)) = -2` for a class map of Mukai's sign (Huybrechts,
  *Fourier–Mukai transforms in algebraic geometry*, Ch. 10, for a K3 surface;
  Huybrechts–Macrì–Stellari, arXiv:0710.1645, §2.1, for a K3 category). -/
  isRoot : ∀ φ S, W.IsSphere φ S → q (classOf C v S) (classOf C v S) = -2
  /-- **Serre duality**: non-isomorphic stable spheres `S`, `T` of one phase are simple objects of
  the abelian category `P(φ)` (Bridgeland, arXiv:math/0212237, Lemma 5.2), so
  `Hom(S, T) = 0 = Hom(T, S)`, `Ext²(S, T) = Hom(T, S)^∨ = 0`, and
  `q(v(S), v(T)) = -χ(S, T) = dim Ext¹(S, T) ≥ 0`. -/
  pairing_nonneg : ∀ φ S T, W.IsSphere φ S → W.IsSphere φ T → ¬Nonempty (S ≅ T) →
    0 ≤ q (classOf C v S) (classOf C v T)
  /-- **The period**: the charge is `Z ∘ ι` for a real-linear `Z : V → ℂ` that does not send `V`
  into a real line. For a stability condition in the distinguished component the charge is the
  pairing with a positive period (Bridgeland, arXiv:math/0307164, Theorem 1.1;
  Huybrechts–Macrì–Stellari, arXiv:0710.1645, Proposition 3.10), which is such a map
  (`Mukai.periodCharge_not_collinear`). -/
  charge : ∃ Z : V →ₗ[ℝ] ℂ, (∀ x, W.wall.Z x = Z (ι x)) ∧ ∀ u : ℂ, ∃ y, ∀ r : ℝ, Z y ≠ r * u

namespace SignatureTwoOneWall

variable {W : WallStep b q v carrier t₁ t₂} {B : LinearMap.BilinForm ℝ V} {ι : Λ →+ V}

/-- **The rank-one wall inputs from a positive period**: the charge is
`B(Ω₁, ι ·) + iB(Ω₂, ι ·)` for a positive plane `(Ω₁, Ω₂)`. -/
theorem ofPeriod (hmodel : Mukai.SignatureTwoOneModel q B ι)
    (hroot : ∀ φ S, W.IsSphere φ S → q (classOf C v S) (classOf C v S) = -2)
    (hnonneg : ∀ φ S T, W.IsSphere φ S → W.IsSphere φ T → ¬Nonempty (S ≅ T) →
      0 ≤ q (classOf C v S) (classOf C v T))
    {Ω₁ Ω₂ : V} (hΩ : Mukai.IsPosPlane B Ω₁ Ω₂)
    (hZ : ∀ x, W.wall.Z x = B Ω₁ (ι x) + B Ω₂ (ι x) * Complex.I) : W.SignatureTwoOneWall B ι where
  model := hmodel
  isRoot := hroot
  pairing_nonneg := hnonneg
  charge := ⟨Mukai.periodCharge B Ω₁ Ω₂, fun x => by rw [hZ, Mukai.periodCharge_apply],
    Mukai.periodCharge_not_collinear hΩ⟩

theorem gram_self (hW : W.SignatureTwoOneWall B ι) {φ : ℝ} (i : W.SphereType φ) :
    W.gram φ i i = -2 := by
  obtain ⟨S, hS, rfl⟩ := WallStep.SphereType.exists_eq_mk W i
  rw [WallStep.gram_apply, WallStep.sphereClass_mk]
  exact hW.isRoot φ S hS

/-- Distinct sphere types of one phase pair nonnegatively. -/
theorem gram_nonneg (hW : W.SignatureTwoOneWall B ι) {φ : ℝ} (i j : W.SphereType φ)
    (hij : i ≠ j) : 0 ≤ W.gram φ i j := by
  obtain ⟨S, hS, rfl⟩ := WallStep.SphereType.exists_eq_mk W i
  obtain ⟨T, hT, rfl⟩ := WallStep.SphereType.exists_eq_mk W j
  rw [WallStep.gram_apply, WallStep.sphereClass_mk, WallStep.sphereClass_mk]
  exact hW.pairing_nonneg φ S T hS hT fun h => hij ((WallStep.SphereType.mk_eq_mk_iff W hS hT).2 h)

theorem gram_symm (hW : W.SignatureTwoOneWall B ι) {φ : ℝ} (i j : W.SphereType φ) :
    W.gram φ i j = W.gram φ j i := by
  simp only [WallStep.gram_apply]
  exact hW.model.q_symm _ _

/-- The real classes of the sphere types of a phase: roots of `B`. -/
theorem form_sphereClass_self (hW : W.SignatureTwoOneWall B ι) {φ : ℝ} (i : W.SphereType φ) :
    B (ι (W.sphereClass φ i)) (ι (W.sphereClass φ i)) = -2 :=
  hW.model.form_self_eq (hW.gram_self i)

/-- The real charge of a sphere type of phase `φ` is a positive multiple of `exp(iπφ)`. -/
theorem exists_realCharge_sphereClass {Z : V →ₗ[ℝ] ℂ}
    (hZ : ∀ x, W.wall.Z x = Z (ι x)) {φ : ℝ} (i : W.SphereType φ) :
    ∃ m : ℝ, 0 < m ∧ Z (ι (W.sphereClass φ i)) =
      m * Complex.exp ((Real.pi * φ : ℝ) * Complex.I) := by
  obtain ⟨m, hm, h⟩ := W.exists_charge_sphereClass i
  exact ⟨m, hm, by rw [← hZ]; exact h⟩

/-- **No three distinct sphere types share a phase.** -/
theorem not_injective_fin_three (hW : W.SignatureTwoOneWall B ι) {φ : ℝ}
    (f : Fin 3 → W.SphereType φ) : ¬Function.Injective f := by
  intro hf
  obtain ⟨Z, hZ, hcol⟩ := hW.charge
  have hu : Complex.exp ((Real.pi * φ : ℝ) * Complex.I) ≠ 0 := Complex.exp_ne_zero _
  have hli := Mukai.linearIndependent_of_charge B (s := fun k => ι (W.sphereClass φ (f k)))
    (fun k => by rw [hW.form_sphereClass_self]; norm_num)
    (fun k l hkl => by
      rw [hW.model.form_eq]
      exact_mod_cast hW.gram_nonneg (f k) (f l) (hf.ne hkl))
    Z hu fun k => exists_realCharge_sphereClass hZ (f k)
  obtain ⟨y, hy⟩ := hcol (Complex.exp ((Real.pi * φ : ℝ) * Complex.I))
  obtain ⟨r, hr⟩ := Mukai.charge_mem_line_of_linearIndependent hW.model.finrank_eq hli Z
    (fun k => by
      obtain ⟨m, -, hm⟩ := exists_realCharge_sphereClass hZ (f k)
      exact ⟨m, hm⟩) y
  exact hy r hr

/-- **Finitely many sphere types in each phase.** -/
theorem finite (hW : W.SignatureTwoOneWall B ι) (φ : ℝ) : Finite (W.SphereType φ) :=
  (Mukai.finite_and_card_le_two_of_forall_not_injective hW.not_injective_fin_three).1

/-- **At most two sphere types in each phase** of a wall over a lattice of signature `(2, 1)`:
the lattice form of Bayer–Bridgeland, arXiv:1310.8266, Lemma 3.3 and Proposition 3.4. -/
theorem card_le_two (hW : W.SignatureTwoOneWall B ι) (φ : ℝ) : Nat.card (W.SphereType φ) ≤ 2 :=
  (Mukai.finite_and_card_le_two_of_forall_not_injective hW.not_injective_fin_three).2

/-- **Two sphere types of one phase pair to at least `3`**; their span has no nonzero rational
isotropic vector (`Quiver.Kronecker.no_null_vector`). -/
theorem three_le_gram (hW : W.SignatureTwoOneWall B ι) {φ : ℝ} {i j : W.SphereType φ}
    (hij : i ≠ j) : 3 ≤ W.gram φ i j := by
  obtain ⟨Z, hZ, -⟩ := hW.charge
  haveI : FiniteDimensional ℝ V := Module.finite_of_finrank_eq_succ hW.model.finrank_eq
  have hnonneg := hW.gram_nonneg i j hij
  refine hW.model.three_le_of_nonneg (hW.gram_self i) (hW.gram_self j) hnonneg fun h => ?_
  have h2 : B (ι (W.sphereClass φ i)) (ι (W.sphereClass φ j)) = 2 := by
    rw [h]
    simp [hW.form_sphereClass_self i]
  have hts : ι (W.sphereClass φ j) ≠ ι (W.sphereClass φ i) := by
    intro e
    rw [e, hW.form_sphereClass_self] at h2
    norm_num at h2
  have := Mukai.two_lt_pairing_of_charge B hW.model.symm hW.model.finrank_eq hW.model.sigPos_eq
    Z (Complex.exp_ne_zero ((Real.pi * φ : ℝ) * Complex.I)) (hW.form_sphereClass_self i)
    (hW.form_sphereClass_self j) hts (by rw [h2]; norm_num)
    (exists_realCharge_sphereClass hZ i) (exists_realCharge_sphereClass hZ j)
  rw [h2] at this
  norm_num at this

/-- **Two stable spheres of one phase that are not isomorphic pair to at least `3`.** -/
theorem three_le_pairing (hW : W.SignatureTwoOneWall B ι) {φ : ℝ} {S T : C}
    (hS : W.IsSphere φ S) (hT : W.IsSphere φ T) (hST : ¬Nonempty (S ≅ T)) :
    3 ≤ q (classOf C v S) (classOf C v T) := by
  have hne : WallStep.SphereType.mk W S hS ≠ WallStep.SphereType.mk W T hT := fun h =>
    hST ((WallStep.SphereType.mk_eq_mk_iff W hS hT).1 h)
  have := hW.three_le_gram hne
  rwa [WallStep.gram_apply, WallStep.sphereClass_mk, WallStep.sphereClass_mk] at this

/-- **A wall over a lattice of signature `(2, 1)` is anisotropic**: no phase has an isotropic sum
of the classes of its stable spheres. -/
theorem anisotropic (hW : W.SignatureTwoOneWall B ι) : W.Anisotropic := by
  intro φ hiso
  haveI := hW.finite φ
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin (W.SphereType φ)
  have hn : n ≤ 2 := by
    have := hW.card_le_two φ
    rwa [Nat.card_eq_of_equiv_fin e] at this
  rw [← Matrix.isotropicSphereSum_submatrix_equiv (W.gram φ) e.symm] at hiso
  have hdiag : ∀ i, (W.gram φ).submatrix e.symm e.symm i i = -2 := fun i =>
    hW.gram_self (e.symm i)
  interval_cases n
  · exact Matrix.not_isotropicSphereSum_of_isEmpty _ hiso
  · exact Matrix.noIsotropic_one _ (hdiag 0) hiso
  · set g := (W.gram φ).submatrix e.symm e.symm 0 1 with hg
    have hG : (W.gram φ).submatrix e.symm e.symm = !![-2, g; g, -2] := by
      ext i j
      fin_cases i <;> fin_cases j
      · exact hdiag 0
      · rfl
      · exact hW.gram_symm _ _
      · exact hdiag 1
    have h3 : 3 ≤ g := hW.three_le_gram (e.symm.injective.ne (by decide))
    rw [hG] at hiso
    exact Matrix.noIsotropic_two (by rw [abs_of_nonneg (by omega)]; exact h3) hiso

end SignatureTwoOneWall

end WallStep

/-- **The tower theorem over a lattice of signature `(2, 1)`.** If every wall along the paths
satisfies the rank-one wall inputs for one real model `ι` of signature `(2, 1)`, every wall is
anisotropic, and at the target exactly one HN factor of `W P` carries the point, once, and every
other factor is spherical. -/
theorem WallTowerHypotheses.tower_of_signatureTwoOne (T : WallTowerHypotheses C q v)
    (B : LinearMap.BilinForm ℝ V) (ι : Λ →+ V)
    (hleg : ∀ j k (hk : k < (T.leg j).n), ((T.leg j).step k hk).SignatureTwoOneWall B ι)
    (hfinal : ∀ k (hk : k < T.final.n), (T.final.step k hk).SignatureTwoOneWall B ι) :
    T.target.CarriesOnce (T.carrier T.target) (T.spherical T.target) (T.word T.length) :=
  T.tower (fun j k hk => (hleg j k hk).anisotropic) (fun k hk => (hfinal k hk).anisotropic)

end CategoryTheory.Triangulated
