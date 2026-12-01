/-
Copyright (c) 2026 Chris Dare. All rights reserved.
Released under the MIT license.
-/
import K3Twists.RepresentationTheory.Quiver.Kronecker.TwoExtensions
import Mathlib.Analysis.Convex.StrictConvexSpace
import Mathlib.Analysis.InnerProductSpace.Convex

/-!
# Masses at the mixed wall

At the wall group that carries the point, a spherical `S` and an isotropic `U` have one phase,
and a wall object `M` in which `U` occurs once and `S` occurs `p` times is a representation
`M : DoubledRep k ι V k` with `dim V = p` (`TwoExtensions.lean`). Its HN filtrations on the two
sides of the wall are `hnUHigher` and `hnSHigher`. With charges `Z(s)`, `Z(u)` of `S` and `U`,
the **mass** of a filtration is the sum of `|Z|` over its factors (`DoubledRep.hnMass`).

* `DoubledRep.hnMass_hnSHigher`: on the side where `S` is higher the mass is
  `(p - a)|Z(s)| + |Z(u + a s)|`, `a = rk A` the rank of the classes `A_i ∈ Ext¹(S, U)`;
* `DoubledRep.hnMass_hnUHigher`: on the side where `U` is higher it is
  `|Z(u + b s)| + (p - b)|Z(s)|`, `b = rk B` the rank of the classes `B_i ∈ Ext¹(U, S)`;
* `DoubledRep.norm_add_succ_lt`: for `Z(s)`, `Z(u)` linearly independent over `ℝ`, the mass
  `(p - a)|Z(s)| + |Z(u + a s)|` strictly decreases in `a`, by the strict triangle inequality;
  in particular `|Z(u + 2s)| < |Z(s)| + |Z(u + s)| < |Z(u)| + 2|Z(s)|`
  (`DoubledRep.norm_add_two_lt`).

The HN filtrations are those of the slope order; the charges enter only through the masses, so
`Z(s)` and `Z(u)` are any complex numbers here.

## Tags

wall, mass, Harder–Narasimhan filtration, Kronecker quiver, preprojective algebra
-/

namespace Quiver.Kronecker.DoubledRep

open Module Order

variable {k ι V : Type*} [Field k] [AddCommGroup V] [Module k V] (M : DoubledRep k ι V k)

/-- The charge of the subquotient `y / x`, for the charge `z₀` of the simple at vertex `0` (`S`)
and `z₁` of the simple at vertex `1` (`U`). -/
noncomputable def subquotCharge (z₀ z₁ : ℂ) (x y : M.subreps) : ℂ :=
  z₀ * ((dimVec y).1 - (dimVec x).1 : ℂ) + z₁ * ((dimVec y).2 - (dimVec x).2 : ℂ)

/-- **The mass of a filtration**: the sum of the norms of the charges of its factors. -/
noncomputable def hnMass {K : Type*} [Field K] [LinearOrder K] {s : SlopeFunction M.subreps K}
    (z₀ z₁ : ℂ) (F : s.HNFiltration) : ℝ :=
  ∑ i : Fin F.n, ‖M.subquotCharge z₀ z₁ (F.chain i.castSucc) (F.chain i.succ)‖

variable [FiniteDimensional k V] (K : Type*) [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- **The mass where `U` is higher**: `|Z(u + b s)| + (p - b)|Z(s)|` with `b = rk B`. -/
theorem hnMass_hnUHigher [Fintype ι] (z₀ z₁ : ℂ) (h : M.subSpan < ⊤) :
    M.hnMass (K := K) z₀ z₁ (M.hnUHigher K h) =
      ‖z₁ + (finrank k (LinearMap.range M.sumB) : ℂ) * z₀‖ +
        ((finrank k V - finrank k (LinearMap.range M.sumB) : ℕ) : ℝ) * ‖z₀‖ := by
  have hb := Submodule.finrank_le (LinearMap.range M.sumB)
  show ∑ i : Fin 2, ‖M.subquotCharge z₀ z₁ (![⊥, M.subSpan, ⊤] i.castSucc)
    (![⊥, M.subSpan, ⊤] i.succ)‖ = _
  rw [Fin.sum_univ_two]
  change ‖M.subquotCharge z₀ z₁ ⊥ M.subSpan‖ + ‖M.subquotCharge z₀ z₁ M.subSpan ⊤‖ = _
  simp only [subquotCharge, dimVec_subSpan, DoubledRep.dimVec_bot, DoubledRep.dimVec_top,
    Module.finrank_self]
  push_cast
  rw [Nat.cast_sub hb]
  congr 1
  · congr 1
    ring
  · rw [show z₀ * ((finrank k V : ℂ) - (finrank k (LinearMap.range M.sumB) : ℂ)) +
      z₁ * (1 - 1) = (((finrank k V : ℝ) - finrank k (LinearMap.range M.sumB) : ℝ) : ℂ) * z₀ by
        push_cast; ring, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (sub_nonneg.2 (by exact_mod_cast hb))]

/-- **The mass where `S` is higher**: `(p - a)|Z(s)| + |Z(u + a s)|` with `a = rk A`. -/
theorem hnMass_hnSHigher (z₀ z₁ : ℂ) (h : ⊥ < M.subKer) :
    M.hnMass (K := K) z₀ z₁ (M.hnSHigher K h) =
      ((finrank k V - finrank k (LinearMap.range M.evalA) : ℕ) : ℝ) * ‖z₀‖ +
        ‖z₁ + (finrank k (LinearMap.range M.evalA) : ℂ) * z₀‖ := by
  have hk := LinearMap.finrank_range_add_finrank_ker M.evalA
  have hker :
      finrank k (LinearMap.ker M.evalA) = finrank k V - finrank k (LinearMap.range M.evalA) := by
    omega
  show ∑ i : Fin 2, ‖M.subquotCharge z₀ z₁ (![⊥, M.subKer, ⊤] i.castSucc)
    (![⊥, M.subKer, ⊤] i.succ)‖ = _
  rw [Fin.sum_univ_two]
  change ‖M.subquotCharge z₀ z₁ ⊥ M.subKer‖ + ‖M.subquotCharge z₀ z₁ M.subKer ⊤‖ = _
  simp only [subquotCharge, dimVec_subKer, DoubledRep.dimVec_bot, DoubledRep.dimVec_top,
    Module.finrank_self, hker]
  have ha : finrank k (LinearMap.range M.evalA) ≤ finrank k V := by omega
  push_cast
  rw [Nat.cast_sub ha]
  congr 1
  · rw [show z₀ * ((finrank k V : ℂ) - (finrank k (LinearMap.range M.evalA) : ℂ) - 0) +
      z₁ * (0 - 0) = (((finrank k V : ℝ) - finrank k (LinearMap.range M.evalA) : ℝ) : ℂ) * z₀ by
        push_cast; ring, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (sub_nonneg.2 (by exact_mod_cast ha)), Nat.cast_sub ha]
  · congr 1
    ring

omit [FiniteDimensional k V] in
/-- **The mass drops by one copy of `S`**: for `Z(s)`, `Z(u)` linearly independent over `ℝ`,
`|Z(u + (a + 1)s)| < |Z(s)| + |Z(u + a s)|`, the strict triangle inequality. -/
theorem norm_add_succ_lt {z₀ z₁ : ℂ} (hz : LinearIndependent ℝ ![z₀, z₁]) (a : ℝ) :
    ‖z₁ + (a + 1) * z₀‖ < ‖z₀‖ + ‖z₁ + a * z₀‖ := by
  have hray : ¬SameRay ℝ z₀ (z₁ + a * z₀) := by
    intro hr
    rcases hr with h0 | h0 | ⟨r₁, r₂, hr₁, hr₂, h⟩
    · exact one_ne_zero (LinearIndependent.pair_iff.1 hz 1 0 (by simp [h0])).1
    · have := (LinearIndependent.pair_iff.1 hz a 1 (by
        rw [← h0]; simp only [Complex.real_smul, one_smul]; ring)).2
      exact one_ne_zero this
    · have := (LinearIndependent.pair_iff.1 hz (r₁ - r₂ * a) (-r₂) (by
        simp only [Complex.real_smul] at h ⊢
        push_cast
        linear_combination h)).2
      exact hr₂.ne' (neg_eq_zero.1 this)
  calc ‖z₁ + (a + 1) * z₀‖ = ‖z₀ + (z₁ + a * z₀)‖ := by ring_nf
    _ < ‖z₀‖ + ‖z₁ + a * z₀‖ := norm_add_lt_of_not_sameRay hray

omit [FiniteDimensional k V] in
/-- **The masses at the mixed wall**: `|Z(u + 2s)| < |Z(s)| + |Z(u + s)| < |Z(u)| + 2|Z(s)|` for
`Z(s)`, `Z(u)` linearly independent over `ℝ`. -/
theorem norm_add_two_lt {z₀ z₁ : ℂ} (hz : LinearIndependent ℝ ![z₀, z₁]) :
    ‖z₁ + 2 * z₀‖ < ‖z₀‖ + ‖z₁ + z₀‖ ∧ ‖z₀‖ + ‖z₁ + z₀‖ < ‖z₁‖ + 2 * ‖z₀‖ := by
  have h1 := norm_add_succ_lt hz 1
  have h0 := norm_add_succ_lt hz 0
  norm_num at h1 h0
  constructor
  · linarith
  · linarith

end Quiver.Kronecker.DoubledRep
