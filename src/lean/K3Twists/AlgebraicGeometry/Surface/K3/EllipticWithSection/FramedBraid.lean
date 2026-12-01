/-
Copyright (c) 2026 Chris Dare. All rights reserved.
Released under the MIT license.
-/
import K3Twists.AlgebraicGeometry.Surface.K3.EllipticWithSection.Braid
import K3Twists.Combinatorics.DT.PureBraid

/-!
# Framed counts along pure braids of the `A₂` configuration

The Artin group of the `A₂` configuration `𝒪_X[1]`, `𝒪_C` acts on the Mukai lattice by
reflections (`a2Hom`), so pure braids act trivially on classes
(`a2Hom_eq_one_of_mem_pureArtinGroup`). Hence the framed multiplier with the framing
`p_i = ⟨v(D), v(x_i)⟩` read from the class of an external object `D` is the same for `D` and for
its transport along any pure braid word (`framedS_a2Hom_of_mem_pureArtinGroup`).
-/

namespace AlgebraicGeometry.K3.EllipticWithSection

open Mukai MvPowerSeries.FramedMultiplier

/-- **Framed counts cannot separate pure braids of the `A₂` configuration.** The framed multiplier
with the framing given by the Mukai pairing of the class of `D` with the two simples is unchanged
when `D` is transported along an element of the pure Artin group. -/
theorem framedS_a2Hom_of_mem_pureArtinGroup {R : Type*} [CommRing R]
    {g : (CoxeterMatrix.A 2).ArtinGroup} (hg : g ∈ (CoxeterMatrix.A 2).pureArtinGroup)
    (Ω : (Fin 2 →₀ ℕ) → ℤ) (D : MukaiLattice ℤ NS) :
    framedS (R := R) (fun i => pairing intersection ((a2Hom g).1 D) (a2 i).1) Ω =
      framedS (fun i => pairing intersection D (a2 i).1) Ω := by
  rw [a2Hom_eq_one_of_mem_pureArtinGroup hg]
  rfl

end AlgebraicGeometry.K3.EllipticWithSection
