/-
Copyright (c) 2026 Chris Dare. All rights reserved.
Released under the MIT license.
-/
import K3Twists.Combinatorics.DT.FramedMultiplier
import K3Twists.GroupTheory.Coxeter.ArtinGroup

/-!
# Blindness of charge-labelled data along pure braid words

The framed multiplier `framedS p Ω` sees the invariants `Ω_α` only through the exponents
`(p·α) Ω_α`. So it is `1` at the zero framing (`framedS_zero`) and at every framing that pairs to
zero with the support of `Ω` (`framedS_eq_one_of_pair_eq_zero`).

Along a braid word, the framing of a transported object and the charge labels of the series are
read through the action of the braid group on classes. When the generators act by involutions,
as twists do on classes by reflections, that action factors through the Coxeter group and kills
the pure Artin group (`CoxeterMatrix.pureArtinGroup_le_ker_of_sq`). So the charge labels
(`smul_eq_of_mem_pureArtinGroup`) and the framed multiplier of the transported framing
(`framedS_smul_of_mem_pureArtinGroup`) are constant along the pure Artin group: no
charge-labelled framed count separates pure braid words. The instance on the Mukai lattice of
the elliptic K3 surface is
`AlgebraicGeometry.K3.EllipticWithSection.framedS_a2Hom_of_mem_pureArtinGroup`.
-/

namespace MvPowerSeries.FramedMultiplier

variable {σ R : Type*} [CommRing R]

@[simp]
theorem pair_zero_left (α : σ →₀ ℕ) : pair (0 : σ → ℤ) α = 0 := by
  simp [pair]

/-- **The zero framing sees nothing**: `framedS 0 Ω = 1`. -/
@[simp]
theorem framedS_zero (Ω : (σ →₀ ℕ) → ℤ) : framedS (R := R) (0 : σ → ℤ) Ω = 1 := by
  rw [framedS, ← S_zero (R := R) (σ := σ)]
  exact S_congr fun α => by simp

/-- **A framing that pairs to zero with the support of `Ω` sees nothing**: if `p·α = 0` whenever
`Ω_α ≠ 0`, then `framedS p Ω = 1`. -/
theorem framedS_eq_one_of_pair_eq_zero {p : σ → ℤ} {Ω : (σ →₀ ℕ) → ℤ}
    (h : ∀ α : Pos σ, Ω α.1 ≠ 0 → pair p α.1 = 0) : framedS (R := R) p Ω = 1 := by
  rw [framedS, ← S_zero (R := R) (σ := σ)]
  refine S_congr fun α => ?_
  by_cases hΩ : Ω α.1 = 0
  · simp [hΩ]
  · simp [h α hΩ]

section PureArtin

variable {B G Λ : Type*} {M : CoxeterMatrix B} [Group G] [MulAction G Λ]
  (φ : M.ArtinGroup →* G) (hsq : ∀ i, φ (M.artinGen i) ^ 2 = 1)
include hsq

/-- **Charge labels are blind to pure braids.** If the generators of `Art(M)` act on the classes
`Λ` by involutions, every element of the pure Artin group fixes every class. -/
theorem smul_eq_of_mem_pureArtinGroup {g : M.ArtinGroup} (hg : g ∈ M.pureArtinGroup) (v : Λ) :
    φ g • v = v := by
  rw [M.pure_mem_ker_of_sq φ hsq hg, one_smul]

/-- **The framed multiplier is blind to pure braids.** If the framing `χ D` of the framed series
is read from the class of the external object `D`, as `p_i = χ(D, A_i)` is, then transporting
`D` along an element of the pure Artin group does not change the framed multiplier. -/
theorem framedS_smul_of_mem_pureArtinGroup {g : M.ArtinGroup} (hg : g ∈ M.pureArtinGroup)
    (χ : Λ → σ → ℤ) (Ω : (σ →₀ ℕ) → ℤ) (D : Λ) :
    framedS (R := R) (χ (φ g • D)) Ω = framedS (χ D) Ω := by
  rw [smul_eq_of_mem_pureArtinGroup φ hsq hg]

end PureArtin

end MvPowerSeries.FramedMultiplier
