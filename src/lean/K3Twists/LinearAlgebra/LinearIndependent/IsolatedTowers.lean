/-
Copyright (c) 2026 Chris Dare. All rights reserved.
Released under the MIT license.
-/
import K3Twists.LinearAlgebra.LinearIndependent.IsolatedCoordinate
import Mathlib.Data.Fintype.Pigeonhole

/-!
# No finite Harder–Narasimhan automaton for towers with an isolated factor

An HN automaton at a stability condition assigns to each of its states a set of objects whose
Harder–Narasimhan vectors (the multiplicities of the stable factors, with a variable `q` for the
shifts) span a submodule of the free `ℤ[q^{±1}]`-module on the stable objects. It is *finite* when
it has finitely many states and each of these submodules has finite rank.

Let `Φ = T_𝒪⁻¹ T_{𝒪(H)} T_{𝒪(2H)}` on a K3 surface of degree two, and `σ_z` a stability condition
in the region of the geometric chamber where the towers of the powers `Φ^N(𝒪_x)` are known. There
the tower of `Φ^N(𝒪_x)` contains, besides shifts of `𝒪` and of the spherical objects `P_1, …,
P_{N-1}`, one stable object `C_N` once, and `C_N` occurs in no other power. So each tower vector
`h_N` has a coordinate where it is a unit and every other `h_{N'}` vanishes. `IsolatedTowers`
holds the tower vectors with this property as a field; then the `h_N` are linearly independent
(`IsolatedTowers.linearIndependent`), a finitely generated submodule holds only finitely many of
them (`IsolatedTowers.finite_setOf_mem`), and **no finite HN automaton holds all the powers**
(`IsolatedTowers.not_finiteAutomaton`).

## Status of the field

The field `isolated` is the theorem on the towers of the powers of the point sheaf in that region.
It has no published proof and no human review. `K3TwistsTest/DegreeSeparationModel.lean` gives the
consistency model with the standard basis of `ℕ →₀ ℤ`.
-/

open Submodule

/-- **Tower vectors with an isolated factor.** Vectors `h_N`, `N ≥ 1`, in a module over a
commutative ring, with coordinate functionals `coord c`, such that each `h_N` has a coordinate
where it is a unit and every other `h_{N'}` vanishes. -/
structure IsolatedTowers (R M κ : Type*) [CommRing R] [AddCommGroup M] [Module R M] where
  /-- The coordinate of a stable object. -/
  coord : κ → M →ₗ[R] R
  /-- The tower vector `h_N` of the `N`-th power. -/
  h : ℕ → M
  /-- Each tower has a factor, occurring once, that no other tower has: its coordinate is a unit
  at `h_N` and zero at every other `h_{N'}`. The theorem on the towers of the powers of the point
  sheaf; no published proof and no human review. -/
  isolated : ∀ N, 1 ≤ N → ∃ c, IsUnit (coord c (h N)) ∧
    ∀ N', 1 ≤ N' → N' ≠ N → coord c (h N') = 0

namespace IsolatedTowers

variable {R M κ : Type*} [CommRing R] [AddCommGroup M] [Module R M] (T : IsolatedTowers R M κ)

/-- The tower vectors as a family indexed by `N ≥ 1`. -/
def vec (N : {N : ℕ // 1 ≤ N}) : M := T.h N

lemma isolated' (N : {N : ℕ // 1 ≤ N}) :
    ∃ c, IsUnit (T.coord c (T.vec N)) ∧ ∀ N', N' ≠ N → T.coord c (T.vec N') = 0 := by
  obtain ⟨c, hu, h0⟩ := T.isolated N N.2
  exact ⟨c, hu, fun N' hN' => h0 N' N'.2 fun h => hN' (Subtype.ext h)⟩

/-- **The tower vectors are linearly independent.** -/
theorem linearIndependent : LinearIndependent R T.vec :=
  linearIndependent_of_isolated_unit T.isolated'

/-- **A finitely generated submodule holds only finitely many tower vectors.** -/
theorem finite_setOf_mem [Nontrivial R] {N : Submodule R M} (hN : N.FG) :
    {n : {N : ℕ // 1 ≤ N} | T.vec n ∈ N}.Finite :=
  finite_setOf_mem_of_isolated_unit T.isolated' hN

/-- **No finite HN automaton holds all the towers.** There is no finite set of states, each
carrying a finitely generated submodule, such that every tower vector `h_N`, `N ≥ 1`, lies in the
submodule of some state. -/
theorem not_finiteAutomaton [Nontrivial R] :
    ¬ ∃ (S : Type) (_ : Finite S) (V : S → Submodule R M),
      (∀ s, (V s).FG) ∧ ∀ N, 1 ≤ N → ∃ s, T.h N ∈ V s := by
  rintro ⟨S, _, V, hV, hcov⟩
  choose σ hσ using fun N : {N : ℕ // 1 ≤ N} => hcov N N.2
  have : Infinite {N : ℕ // 1 ≤ N} :=
    Infinite.of_injective (fun n : ℕ => (⟨n + 1, by lia⟩ : {N : ℕ // 1 ≤ N}))
      fun a b h => by simpa using congrArg Subtype.val h
  obtain ⟨s, hs⟩ := Finite.exists_infinite_fiber σ
  refine (Set.infinite_coe_iff.mp hs).mono (fun n hn => ?_) |>.not_finite
    (T.finite_setOf_mem (hV s))
  simp only [Set.mem_preimage, Set.mem_singleton_iff] at hn
  change T.h n ∈ V s
  rw [← hn]
  exact hσ n

end IsolatedTowers
