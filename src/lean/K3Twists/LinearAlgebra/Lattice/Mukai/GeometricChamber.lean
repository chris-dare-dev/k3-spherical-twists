/-
Copyright (c) 2026 Chris Dare. All rights reserved.
Released under the MIT license.
-/
import K3Twists.LinearAlgebra.Lattice.Mukai.Reflection
import K3Twists.LinearAlgebra.Lattice.Mukai.Support
import K3Twists.LinearAlgebra.Lattice.PhaseSemigroup

/-!
# The point class in the geometric chamber

On the real Mukai lattice of a space `E` with a symmetric form `b`, the charge
`Z = ⟪exp(β + iω), ·⟫` of a B-field `β` and a Kähler class `ω` (`expCharge`) is the normalized
charge with `x = (ω² - β²)/2`, `H = ω` and `a = b(β, ω)`. For a class `v = (r, D, s)` with
`r ≠ 0` it is the completed square

`Z(v) = (2r)⁻¹ (v² + r²ω² - (D - rβ)²) + i ω·(D - rβ)`

(`re_expCharge_eq`, `im_expCharge_eq`). With `ω² > 0` and the Hodge index theorem (`b` negative
semidefinite on `ω^⊥`):

* `re_expCharge_pos`: a class of positive rank and nonnegative square with real charge has
  positive charge;
* `rank_neg_of_geometric`: **if no root of positive rank has charge in `ℝ_{≤0}` and no root
  `(0, D, s)` has `ω·D = 0`, every root with negative real charge has negative rank**, so it
  pairs positively with the point class `pt = (0, 0, 1)` (`pairing_corankUnit_pos_of_geometric`).
  This is the root criterion for the point class at the phase of `Z(pt) = -1`
  (`pairing_corankUnit_pos_of_mem_phaseGen`, on the integral Mukai lattice): the point class
  satisfies the criterion of `PhaseSemigroup.PhaseCone.not_isDecomposable_iff_forall_root_pos`
  in the geometric chamber.

## The walls of the chamber

* `corankUnit_eq_smul_add_reflect` (type `A`): `pt = r δ + s_δ(pt)` for a class `δ` of rank `r`,
  with `⟪pt, δ⟫ = -r`;
* `corankUnit_eq_add` (type `C`): `pt = (0, C, k + 2) + (0, -C, -k - 1)`, two roots when
  `C² = -2` (`isSpherical_curveClass`), both orthogonal to `pt`.

Ampleness of `ω` enters only as the hypothesis on roots of rank zero, and the geometric chamber
as the hypothesis on roots of positive rank; the statement on objects (Bridgeland's chamber) is
not here.
-/

namespace Mukai

open Complex

/-! ### The walls of the chamber -/

section Walls

variable {R N : Type*} [CommRing R] [AddCommGroup N] [Module R N] (b : N →ₗ[R] N →ₗ[R] R)

/-- `⟪pt, (r, D, s)⟫ = -r`. -/
theorem pairing_corankUnit (v : MukaiLattice R N) : pairing b corankUnit v = -v.1 := by
  obtain ⟨r, c, s⟩ := v
  simp [corankUnit, pairing]

/-- **The wall of type `A`**: `pt = r δ + s_δ(pt)` for a class `δ` of rank `r`. -/
theorem corankUnit_eq_smul_add_reflect (δ : MukaiLattice R N) :
    (corankUnit : MukaiLattice R N) = δ.1 • δ + reflect b δ corankUnit := by
  rw [reflect_apply, pairing_corankUnit]
  obtain ⟨r, c, s⟩ := δ
  simp only [neg_smul]
  abel

omit [Module R N] in
/-- **The wall of type `C`**: `pt = (0, C, k + 2) + (0, -C, -k - 1)`. -/
theorem corankUnit_eq_add (C : N) (k : R) :
    (corankUnit : MukaiLattice R N) = (0, C, k + 2) + (0, -C, -k - 1) := by
  simp only [corankUnit, Prod.mk_add_mk, add_zero, add_neg_cancel]
  congr 2
  ring

/-- The classes `(0, ±C, s)` of a curve with `C² = -2` are roots. -/
theorem isSpherical_curveClass {C : N} (hC : b C C = -2) (s : R) :
    IsSpherical b ((0, C, s) : MukaiLattice R N) := by
  rw [isSpherical_iff, selfPairing_mk, hC]; ring

/-- ... orthogonal to the point class. -/
theorem pairing_corankUnit_curveClass (C : N) (s : R) :
    pairing b corankUnit ((0, C, s) : MukaiLattice R N) = 0 := by
  rw [pairing_corankUnit, neg_zero]

end Walls

/-! ### The exponential charge -/

section Charge

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (b : LinearMap.BilinForm ℝ E)

/-- The charge `⟪exp(β + iω), ·⟫` of a B-field `β` and a Kähler class `ω`: the normalized charge
with `x = (ω² - β²)/2`, `H = ω`, `a = b(β, ω)`. -/
noncomputable def expCharge (β ω : E) : MukaiLattice ℝ E →ₗ[ℝ] ℂ :=
  normalizedCharge b ((b ω ω - b β β) / 2) β ω (b β ω)

variable {b}

theorem re_expCharge (β ω : E) (v : MukaiLattice ℝ E) :
    (expCharge b β ω v).re = (b ω ω - b β β) / 2 * v.1 - v.2.2 + b β v.2.1 :=
  re_normalizedCharge _ _ _ _ v

theorem im_expCharge (β ω : E) (v : MukaiLattice ℝ E) :
    (expCharge b β ω v).im = b ω v.2.1 - b β ω * v.1 :=
  im_normalizedCharge _ _ _ _ v

/-- **The completed square, real part**: `Re Z(v) = (v² + r²ω² - (D - rβ)²)/2r` for `r ≠ 0`. -/
theorem re_expCharge_eq (hb : ∀ x y, b x y = b y x) (β ω : E) {v : MukaiLattice ℝ E}
    (hr : v.1 ≠ 0) :
    (expCharge b β ω v).re = (selfPairing b v + v.1 ^ 2 * b ω ω -
      b (v.2.1 - v.1 • β) (v.2.1 - v.1 • β)) / (2 * v.1) := by
  obtain ⟨r, c, s⟩ := v
  simp only at hr ⊢
  rw [re_expCharge, selfPairing_mk]
  simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul,
    hb c β]
  field_simp
  ring

/-- **The completed square, imaginary part**: `Im Z(v) = ω·(D - rβ)`. -/
theorem im_expCharge_eq (hb : ∀ x y, b x y = b y x) (β ω : E) (v : MukaiLattice ℝ E) :
    (expCharge b β ω v).im = b ω (v.2.1 - v.1 • β) := by
  rw [im_expCharge, map_sub, map_smul, smul_eq_mul, hb ω β]
  ring

/-- **Classes of positive rank and nonnegative square have positive real charge**, by the Hodge
index theorem: `Im Z(v) = 0` puts `D - rβ` in `ω^⊥`, where `b ≤ 0`. -/
theorem re_expCharge_pos (hb : ∀ x y, b x y = b y x) {β ω : E} (hω : 0 < b ω ω)
    (hneg : ∀ w, b ω w = 0 → b w w ≤ 0) {v : MukaiLattice ℝ E} (hvv : 0 ≤ selfPairing b v)
    (hr : 0 < v.1) (him : (expCharge b β ω v).im = 0) : 0 < (expCharge b β ω v).re := by
  rw [im_expCharge_eq hb] at him
  have hq := hneg _ him
  rw [re_expCharge_eq hb β ω hr.ne']
  apply div_pos _ (by positivity)
  nlinarith [pow_pos hr 2]

/-- **In the geometric chamber, roots of the phase of the point class have negative rank.** If no
root of `Γ` of positive rank has charge in `ℝ_{≤0}` and no root `(0, D, s)` of `Γ` has
`ω·D = 0`, a root of `Γ` with negative real charge has negative rank. -/
theorem rank_neg_of_geometric {β ω : E}
    {Γ : Set (MukaiLattice ℝ E)}
    (hpos : ∀ v ∈ Γ, selfPairing b v = -2 → 0 < v.1 → ∀ x : ℝ, x ≤ 0 → expCharge b β ω v ≠ x)
    (hzero : ∀ v ∈ Γ, selfPairing b v = -2 → v.1 = 0 → b ω v.2.1 ≠ 0)
    {v : MukaiLattice ℝ E} (hv : v ∈ Γ) (hvv : selfPairing b v = -2) {t : ℝ} (ht : 0 < t)
    (hZ : expCharge b β ω v = (-t : ℝ)) : v.1 < 0 := by
  rcases lt_trichotomy v.1 0 with h | h | h
  · exact h
  · exfalso
    apply hzero v hv hvv h
    have := congrArg Complex.im hZ
    rw [im_expCharge, h, mul_zero, sub_zero, Complex.ofReal_im] at this
    exact this
  · exact absurd hZ (hpos v hv hvv h (-t) (by linarith))

/-- **The point class pairs positively with the roots of its phase** in the geometric chamber. -/
theorem pairing_corankUnit_pos_of_geometric {β ω : E}
    {Γ : Set (MukaiLattice ℝ E)}
    (hpos : ∀ v ∈ Γ, selfPairing b v = -2 → 0 < v.1 → ∀ x : ℝ, x ≤ 0 → expCharge b β ω v ≠ x)
    (hzero : ∀ v ∈ Γ, selfPairing b v = -2 → v.1 = 0 → b ω v.2.1 ≠ 0)
    {v : MukaiLattice ℝ E} (hv : v ∈ Γ) (hvv : selfPairing b v = -2) {t : ℝ} (ht : 0 < t)
    (hZ : expCharge b β ω v = (-t : ℝ)) : 0 < pairing b corankUnit v := by
  rw [pairing_corankUnit]
  linarith [rank_neg_of_geometric hpos hzero hv hvv ht hZ]

/-- **The same on the integral Mukai lattice, in the language of the phase semigroup.** Let
`f : N → E` carry the integral form to `b`, and let the charge of the integral lattice be
`Z ∘ realModel f`. In the geometric chamber every root of the phase `1` (the phase of
`Z(pt) = -1`) pairs positively with the point class: the point class satisfies the root criterion
of `PhaseSemigroup.PhaseCone.not_isDecomposable_iff_forall_root_pos`. -/
theorem pairing_corankUnit_pos_of_mem_phaseGen {N : Type*} [AddCommGroup N]
    {bZ : N →ₗ[ℤ] N →ₗ[ℤ] ℤ} {f : N →+ E} (hf : ∀ x y, b (f x) (f y) = bZ x y) {β ω : E}
    (hpos : ∀ v : MukaiLattice ℤ N, selfPairing bZ v = -2 → 0 < v.1 →
      ∀ x : ℝ, x ≤ 0 → expCharge b β ω (realModel f v) ≠ x)
    (hzero : ∀ v : MukaiLattice ℤ N, selfPairing bZ v = -2 → v.1 = 0 → b ω (f v.2.1) ≠ 0)
    {δ : MukaiLattice ℤ N}
    (hδ : δ ∈ PhaseSemigroup.phaseGen (mukaiForm bZ)
      ((expCharge b β ω).toAddMonoidHom.comp (realModel f)) 1)
    (hδδ : selfPairing bZ δ = -2) : 0 < pairing bZ corankUnit δ := by
  obtain ⟨-, t, ht, hZ⟩ := hδ
  have hray : PhaseSemigroup.phaseRay 1 = -1 := by
    rw [PhaseSemigroup.phaseRay, mul_one]; exact Complex.exp_pi_mul_I
  have hZ' : expCharge b β ω (realModel f δ) = (-t : ℝ) := by
    have : expCharge b β ω (realModel f δ) = t * PhaseSemigroup.phaseRay 1 := hZ
    rw [this, hray]; push_cast; ring
  have hsq : ∀ v : MukaiLattice ℤ N, selfPairing b (realModel f v) = selfPairing bZ v :=
    fun v => by exact_mod_cast selfPairing_realModel hf v
  have hr1 : ∀ v : MukaiLattice ℤ N, (realModel f v).1 = (v.1 : ℝ) := fun v => rfl
  have hroot : ∀ v : MukaiLattice ℤ N, selfPairing b (realModel f v) = -2 →
      selfPairing bZ v = -2 := fun v hv => by
    rw [hsq] at hv; exact_mod_cast hv
  have hpos' : ∀ v ∈ Set.range (realModel f), selfPairing b v = -2 → 0 < v.1 →
      ∀ x : ℝ, x ≤ 0 → expCharge b β ω v ≠ x := by
    rintro _ ⟨v, rfl⟩ hv hr
    rw [hr1] at hr
    exact hpos v (hroot v hv) (by exact_mod_cast hr)
  have hzero' : ∀ v ∈ Set.range (realModel f), selfPairing b v = -2 → v.1 = 0 →
      b ω v.2.1 ≠ 0 := by
    rintro _ ⟨v, rfl⟩ hv hr
    rw [hr1] at hr
    exact hzero v (hroot v hv) (by exact_mod_cast hr)
  have hneg := rank_neg_of_geometric hpos' hzero' ⟨δ, rfl⟩ (by rw [hsq, hδδ]; norm_num) ht hZ'
  rw [pairing_corankUnit]
  rw [hr1] at hneg
  have : δ.1 < 0 := by exact_mod_cast hneg
  omega

end Charge

end Mukai
