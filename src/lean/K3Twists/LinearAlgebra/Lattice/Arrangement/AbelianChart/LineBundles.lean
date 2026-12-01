/-
Copyright (c) 2026 Chris Dare. All rights reserved.
Released under the MIT license.
-/
import K3Twists.LinearAlgebra.Lattice.Arrangement.AbelianChart
import K3Twists.LinearAlgebra.Lattice.Mukai.Basic
import Mathlib.Tactic.LinearCombination

/-!
# The classes of a point and of the line bundles determine the Mukai form

Let `NS` be a real space with a nondegenerate symmetric form `b` (for an abelian surface `A`,
`NS(A)_ℝ` with the intersection form) and `Λ ⊂ NS` an additive subgroup spanning `NS` (the lattice
`NS(A)`). On the Mukai space `ℝ × NS × ℝ` with `((r, D, s), (r', D', s')) = b(D, D') - rs' - r's`
(`Mukai.mukaiForm`) the class of a point is `(0, 0, 1)` (`Mukai.corankUnit`) and the class of the
line bundle with first Chern class `D` is `ch(𝒪(D)) = (1, D, D²/2)` (`Mukai.abelianLineBundle`).
These classes are isotropic, and they determine the form:

* `Mukai.determinesForm_abelianClasses`: **a symmetric bilinear form `β` whose quadratic form
  vanishes on the class of a point and on the classes of all line bundles is a multiple of the
  Mukai form.**

The proof is the polynomial argument for abelian surfaces: `D ↦ β(v(𝒪(D)), v(𝒪(D)))` is a
polynomial of degree at most three on `NS` (the quartic term is `β(pt, pt) = 0`) vanishing on
`Λ`. Evaluating at `0, D, -D, 2D` separates its homogeneous parts on `Λ`; the linear and the
quadratic parts vanish on the span, and the cubic part `b(D, D) L(D)` forces the linear form `L` to
vanish by a second evaluation along `D + kE` and the nondegeneracy of `b`. So `β` vanishes on the
null vectors of nonzero rank, which are the multiples `r · v(𝒪(D / r))`; a null vector of rank zero
is reached along the null line `v + t · v(𝒪(E))` with `b(D, E) = s`. Finally the null cone of a
form with a hyperbolic pair, here `(1, 0, 0)` and `(0, 0, 1)`, determines it
(`LinearMap.BilinForm.exists_eq_smul_of_isotropic`).

The property is transported along isometries (`Mukai.DeterminesForm.map`) and passes to larger
sets (`Mukai.DeterminesForm.mono`), so it holds in the model `ℂ × ℝ^ρ` of the chart for any set
containing the image of these classes under an isometry
(`Mukai.AbelianChart.determinesForm_of_isometry`). This discharges the hypothesis of the
closed-ball theorem for the mass closure of an abelian surface with semirigid coordinates
containing one skyscraper sheaf and all line bundles
(`CategoryTheory/MassProfile/AbelianClosure/LineBundles.lean`).
-/

open Set

namespace Mukai

section Transport

variable {V W : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]

/-- A set containing a set that determines the form determines it. -/
theorem DeterminesForm.mono {B : LinearMap.BilinForm ℝ V} {I J : Set V} (h : DeterminesForm B I)
    (hIJ : I ⊆ J) : DeterminesForm B J :=
  fun β hβ hv => h β hβ fun v hvI => hv v (hIJ hvI)

/-- `DeterminesForm` is transported along an isometry. -/
theorem DeterminesForm.map {B : LinearMap.BilinForm ℝ V} {B' : LinearMap.BilinForm ℝ W}
    (e : V ≃ₗ[ℝ] W) (he : ∀ x y, B' (e x) (e y) = B x y) {I : Set V} (h : DeterminesForm B I) :
    DeterminesForm B' (e '' I) := by
  intro β' hβ' hv
  obtain ⟨γ, hγ⟩ := h (β'.compl₁₂ (e : V →ₗ[ℝ] W) (e : V →ₗ[ℝ] W))
    (fun x y => by simp only [LinearMap.compl₁₂_apply, LinearEquiv.coe_coe, hβ'])
    (fun v hvI => by
      simpa only [LinearMap.compl₁₂_apply, LinearEquiv.coe_coe] using hv (e v) ⟨v, hvI, rfl⟩)
  refine ⟨γ, LinearMap.ext₂ fun x y => ?_⟩
  have := DFunLike.congr_fun (DFunLike.congr_fun hγ (e.symm x)) (e.symm y)
  simp only [LinearMap.compl₁₂_apply, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply,
    LinearMap.smul_apply, smul_eq_mul] at this
  rw [this, ← he, e.apply_symm_apply, e.apply_symm_apply]
  rfl

end Transport

section LineBundles

variable {NS : Type*} [AddCommGroup NS] [Module ℝ NS] (b : LinearMap.BilinForm ℝ NS)

/-- The inclusion `D ↦ (0, D, 0)` of the middle summand of the Mukai space. -/
noncomputable def middleIncl : NS →ₗ[ℝ] MukaiLattice ℝ NS :=
  LinearMap.inr ℝ ℝ (NS × ℝ) ∘ₗ LinearMap.inl ℝ NS ℝ

@[simp]
theorem middleIncl_apply (D : NS) : middleIncl D = ((0 : ℝ), D, (0 : ℝ)) := rfl

/-- The class `ch(𝒪(D)) = (1, D, D²/2)` of the line bundle with first Chern class `D` on an
abelian surface, with `D² = b(D, D)`. -/
noncomputable def abelianLineBundle (D : NS) : MukaiLattice ℝ NS := (1, D, b D D / 2)

/-- The classes of a point, `(0, 0, 1)`, and of the line bundles `(1, D, D²/2)` with `D ∈ Λ`. -/
noncomputable def abelianClasses (Λ : AddSubgroup NS) : Set (MukaiLattice ℝ NS) :=
  insert corankUnit (abelianLineBundle b '' Λ)

theorem abelianLineBundle_eq (D : NS) :
    abelianLineBundle b D = rankUnit + middleIncl D + (b D D / 2) • corankUnit := by
  simp [abelianLineBundle, rankUnit, corankUnit]

/-- The line bundle classes are isotropic. -/
theorem mukaiForm_abelianLineBundle_self (D : NS) :
    mukaiForm b (abelianLineBundle b D) (abelianLineBundle b D) = 0 := by
  simp [abelianLineBundle]
  ring

theorem mukaiForm_rankUnit_self : mukaiForm b (rankUnit : MukaiLattice ℝ NS) rankUnit = 0 := by
  simp [rankUnit]

theorem mukaiForm_corankUnit_self :
    mukaiForm b (corankUnit : MukaiLattice ℝ NS) corankUnit = 0 := by
  simp [corankUnit]

theorem mukaiForm_rankUnit_corankUnit :
    mukaiForm b (rankUnit : MukaiLattice ℝ NS) corankUnit = -1 := by
  simp [rankUnit, corankUnit]

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- The expansion of `β(x + y + t z, x + y + t z)` for a symmetric `β`. -/
theorem bilin_add_add_smul_self {β : LinearMap.BilinForm ℝ V} (hβ : ∀ x y, β x y = β y x)
    (x y z : V) (t : ℝ) :
    β (x + y + t • z) (x + y + t • z) = β x x + 2 * β x y + β y y + 2 * t * β x z +
      2 * t * β y z + t ^ 2 * β z z := by
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
  rw [hβ y x, hβ z x, hβ z y]
  ring

/-- The expansion of `β(x + t y, x + t y)` for a symmetric `β`. -/
theorem bilin_add_smul_self {β : LinearMap.BilinForm ℝ V} (hβ : ∀ x y, β x y = β y x)
    (x y : V) (t : ℝ) : β (x + t • y) (x + t • y) = β x x + 2 * t * β x y + t ^ 2 * β y y := by
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
  rw [hβ y x]
  ring

variable {b}

/-- A form vanishing on the line bundle classes for **all** real `D` vanishes on the null
vectors of nonzero rank: such a vector is `r · (1, D/r, (D/r)²/2)`. -/
theorem bilin_self_eq_zero_of_rank_ne_zero {β : LinearMap.BilinForm ℝ (MukaiLattice ℝ NS)}
    (hℓ : ∀ D, β (abelianLineBundle b D) (abelianLineBundle b D) = 0)
    {v : MukaiLattice ℝ NS} (hv : mukaiForm b v v = 0) (hr : v.1 ≠ 0) : β v v = 0 := by
  obtain ⟨r, D, s⟩ := v
  simp only [mukaiForm_apply, pairing_mk] at hv hr
  have e : ((r, D, s) : MukaiLattice ℝ NS) = r • abelianLineBundle b (r⁻¹ • D) := by
    simp only [abelianLineBundle, map_smul, LinearMap.smul_apply, smul_eq_mul, Prod.smul_mk,
      mul_one, smul_smul, mul_inv_cancel₀ hr, one_smul, Prod.mk.injEq, true_and]
    field_simp
    linarith
  rw [e]
  simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, hℓ, mul_zero]

/-- **The point class and the line bundle classes determine the Mukai form.** If `b` is
symmetric and nondegenerate and `Λ` spans `NS`, every symmetric bilinear form whose quadratic form
vanishes on `(0, 0, 1)` and on `(1, D, D²/2)` for `D ∈ Λ` is a multiple of the Mukai form. -/
theorem determinesForm_abelianClasses (hb : ∀ x y, b x y = b y x)
    (hnd : ∀ D, (∀ E, b D E = 0) → D = 0) {Λ : AddSubgroup NS}
    (hΛ : Submodule.span ℝ (Λ : Set NS) = ⊤) :
    DeterminesForm (mukaiForm b) (abelianClasses b Λ) := by
  intro β hβ hI
  have hp : β corankUnit corankUnit = 0 := hI _ (mem_insert _ _)
  have hℓΛ : ∀ D ∈ Λ, β (abelianLineBundle b D) (abelianLineBundle b D) = 0 :=
    fun D hD => hI _ (mem_insert_of_mem _ ⟨D, hD, rfl⟩)
  -- the homogeneous parts of `D ↦ β(v(𝒪(D)), v(𝒪(D)))`
  set c₀ := β rankUnit rankUnit with hc₀
  let L₁ : NS →ₗ[ℝ] ℝ := β rankUnit ∘ₗ middleIncl
  let L₃ : NS →ₗ[ℝ] ℝ := β.flip corankUnit ∘ₗ middleIncl
  let B₂ : LinearMap.BilinForm ℝ NS :=
    β.compl₁₂ middleIncl middleIncl + β rankUnit corankUnit • b
  have hL₁ : ∀ D, L₁ D = β rankUnit (middleIncl D) := fun _ => rfl
  have hL₃ : ∀ D, L₃ D = β (middleIncl D) corankUnit := fun _ => rfl
  have hB₂ : ∀ D E, B₂ D E =
      β (middleIncl D) (middleIncl E) + β rankUnit corankUnit * b D E := fun _ _ => rfl
  have hf : ∀ D, β (abelianLineBundle b D) (abelianLineBundle b D) =
      c₀ + 2 * L₁ D + B₂ D D + b D D * L₃ D := by
    intro D
    rw [abelianLineBundle_eq, bilin_add_add_smul_self hβ, hp, hL₁, hB₂, hL₃]
    ring
  -- the four evaluations at `0, D, -D, 2D`
  have hparts : ∀ D ∈ Λ, L₁ D = 0 ∧ B₂ D D = 0 ∧ b D D * L₃ D = 0 := by
    intro D hD
    have E0 := hℓΛ 0 Λ.zero_mem
    have E1 := hℓΛ D hD
    have Em := hℓΛ (-D) (Λ.neg_mem hD)
    have E2 := hℓΛ (D + D) (Λ.add_mem hD hD)
    rw [hf] at E0 E1 Em E2
    simp only [map_zero, map_neg, LinearMap.neg_apply, map_add, LinearMap.add_apply] at E0 Em E2
    refine ⟨?_, ?_, ?_⟩
    · linear_combination (E1 - Em) / 4 - (E2 - 3 * E1 - Em + 3 * E0) / 12
    · linear_combination (E1 + Em) / 2 - E0
    · linear_combination (E2 - 3 * E1 - Em + 3 * E0) / 6
  -- the linear part vanishes
  have hL₁0 : L₁ = 0 := LinearMap.ext_on hΛ fun D hD => (hparts D hD).1
  -- the quadratic part vanishes, by polarization
  have hB₂symm : ∀ D E, B₂ D E = B₂ E D := fun D E => by rw [hB₂, hB₂, hβ, hb]
  have hB₂0 : B₂ = 0 := by
    refine LinearMap.ext_on hΛ fun D hD => LinearMap.ext_on hΛ fun E hE => ?_
    have h1 := (hparts (D + E) (Λ.add_mem hD hE)).2.1
    have h2 := (hparts D hD).2.1
    have h3 := (hparts E hE).2.1
    simp only [map_add, LinearMap.add_apply, hB₂symm E D] at h1
    simp only [LinearMap.zero_apply]
    linear_combination h1 / 2 - h2 / 2 - h3 / 2
  -- the cubic part vanishes: `b(D, D) L₃(D) = 0` on `Λ` forces `L₃ = 0`
  have hcubic : ∀ D ∈ Λ, b D D * L₃ D = 0 := fun D hD => (hparts D hD).2.2
  have hL₃Λ : ∀ E ∈ Λ, L₃ E = 0 := by
    intro E hE
    by_contra hm
    have hS : b E E = 0 := (mul_eq_zero.1 (hcubic E hE)).resolve_right hm
    have hR : ∀ D ∈ Λ, b D E = 0 := by
      intro D hD
      have E0 := hcubic D hD
      have E1 := hcubic (D + E) (Λ.add_mem hD hE)
      have Em := hcubic (D - E) (Λ.sub_mem hD hE)
      simp only [map_add, map_sub, LinearMap.add_apply, LinearMap.sub_apply, hb E D, hS] at E1 Em
      have : 2 * b D E * L₃ E = 0 := by linear_combination (E1 + Em) / 2 - E0
      simpa [hm] using this
    have hflip : b.flip E = 0 := LinearMap.ext_on hΛ fun D hD => by
      simp only [LinearMap.zero_apply]; exact hR D hD
    have hE0 : E = 0 := hnd E fun D => by
      rw [hb]; exact DFunLike.congr_fun hflip D
    exact hm (by rw [hE0, map_zero])
  have hL₃0 : L₃ = 0 := LinearMap.ext_on hΛ fun E hE => hL₃Λ E hE
  -- so the form vanishes on every line bundle class, not only on those of `Λ`
  have hc₀0 : c₀ = 0 := by
    have := hf 0
    rw [hℓΛ 0 Λ.zero_mem] at this
    simp only [map_zero] at this
    linarith
  have hℓ : ∀ D, β (abelianLineBundle b D) (abelianLineBundle b D) = 0 := fun D => by
    rw [hf, hL₁0, hB₂0, hL₃0, hc₀0]; simp
  -- every null vector
  have hnull : ∀ v : MukaiLattice ℝ NS, mukaiForm b v v = 0 → β v v = 0 := by
    intro v hv
    by_cases hr : v.1 ≠ 0
    · exact bilin_self_eq_zero_of_rank_ne_zero hℓ hv hr
    push Not at hr
    obtain ⟨r, D, s⟩ := v
    simp only at hr
    subst hr
    by_cases hD : D = 0
    · subst hD
      have : ((0 : ℝ), (0 : NS), s) = s • (corankUnit : MukaiLattice ℝ NS) := by
        simp [corankUnit]
      rw [this]
      simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, hp, mul_zero]
    obtain ⟨E, hE⟩ : ∃ E, b D E ≠ 0 := by
      by_contra h
      push Not at h
      exact hD (hnd D h)
    set E' := (s / b D E) • E with hE'
    have hDE' : b D E' = s := by
      rw [hE', map_smul, smul_eq_mul, div_mul_cancel₀ _ hE]
    set u := abelianLineBundle b E' with hu
    set v : MukaiLattice ℝ NS := ((0 : ℝ), D, s) with hvdef
    have hvu : mukaiForm b v u = 0 := by
      simp only [hvdef, hu, abelianLineBundle, mukaiForm_apply, pairing_mk, hDE']
      ring
    have hline : ∀ t : ℝ, t ≠ 0 → β (v + t • u) (v + t • u) = 0 := by
      intro t ht
      refine bilin_self_eq_zero_of_rank_ne_zero hℓ ?_ ?_
      · rw [bilin_add_smul_self (mukaiForm_comm b hb), hv, hvu, hu,
          mukaiForm_abelianLineBundle_self]
        ring
      · simp [hvdef, hu, abelianLineBundle, ht]
    have E1 := hline 1 one_ne_zero
    have Em := hline (-1) (by norm_num)
    have E2 := hline 2 two_ne_zero
    rw [bilin_add_smul_self hβ] at E1 Em E2
    linear_combination E1 + Em / 3 - E2 / 3
  exact LinearMap.BilinForm.exists_eq_smul_of_isotropic (mukaiForm b) β (mukaiForm_comm b hb) hβ
    (mukaiForm_rankUnit_self b) (mukaiForm_corankUnit_self b)
    (by rw [mukaiForm_rankUnit_corankUnit]; norm_num) hnull

end LineBundles

namespace AbelianChart

variable {NS : Type*} [AddCommGroup NS] [Module ℝ NS] {b : LinearMap.BilinForm ℝ NS} {ρ : ℕ}

/-- **The classes of a point and of the line bundles determine the model form.** For an isometry
`e` of the Mukai space `ℝ × NS × ℝ` with the model `ℂ × ℝ^ρ`, any set of classes of the model
containing the images of `(0, 0, 1)` and of `(1, D, D²/2)`, `D ∈ Λ`, determines `form ρ`. The
nondegeneracy of `b` follows from that of the model. -/
theorem determinesForm_of_isometry (hb : ∀ x y, b x y = b y x)
    (e : MukaiLattice ℝ NS ≃ₗ[ℝ] ℂ × (Fin ρ → ℝ)) (he : ∀ x y, form ρ (e x) (e y) = mukaiForm b x y)
    {Λ : AddSubgroup NS} (hΛ : Submodule.span ℝ (Λ : Set NS) = ⊤) {I : Set (ℂ × (Fin ρ → ℝ))}
    (hI : e '' abelianClasses b Λ ⊆ I) : DeterminesForm (form ρ) I := by
  have hnd : ∀ D, (∀ E, b D E = 0) → D = 0 := by
    intro D hD
    have h0 : e (middleIncl D) = 0 := form_nondegenerate _ fun w => by
      rw [← e.apply_symm_apply w, he]
      simp [pairing, hD]
    have : middleIncl D = 0 := by simpa using h0
    simpa using congrArg (fun v : MukaiLattice ℝ NS => v.2.1) this
  exact ((determinesForm_abelianClasses hb hnd hΛ).map e he).mono hI

end AbelianChart

end Mukai
