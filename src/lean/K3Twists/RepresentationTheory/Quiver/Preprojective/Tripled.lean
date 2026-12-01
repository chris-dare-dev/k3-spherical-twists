/-
Copyright (c) 2026 Chris Dare. All rights reserved.
Released under the MIT license.
-/
import K3Twists.RepresentationTheory.Quiver.Preprojective.Basic
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Trace

/-!
# The tripled quiver and its potential

The **tripled quiver** of a quiver `Q` is its double with one loop `t_i` added at every vertex.
A representation of it is a representation `M` of the double (`DoubledRep`) together with
endomorphisms `t i` of the vertex spaces. Its **potential** is

  `W(M, t) = ∑_i tr(ρ_i t_i) = ∑_{a : i → j} (tr(A_a B_a t_j) - tr(B_a A_a t_i))`,

with `ρ_i` the preprojective relation at `i` (`DoubledRep.relation`). The Jacobi algebra of the
tripled quiver with this potential is the preprojective algebra with a central element
(Davison, *The integrality conjecture and the cohomology of preprojective stacks*,
arXiv:1602.02110, Proposition 2.1 and (15)). This file states the representation-theoretic content
on finite-dimensional vector spaces, with the critical locus of `W` described by its linear term:

* `W(M + c M', t + c t') = W + c δW + c² δW' + c³ W'`, where `δW = potentialDeriv M t M' t'`
  is the **first-order variation** in the direction `(M', t')` (`potential_addSMul`);
* **the critical locus** (`potentialDeriv_eq_zero_iff`): `δW` vanishes in every direction iff `M`
  satisfies the preprojective relations and every `t i` commutes with the arrows,
  `t_j A_a = A_a t_i` and `t_i B_a = B_a t_j`;
* **nilpotency** (`isTripledNilpotent_iff`): under the commuting relations, the tripled
  representation is nilpotent iff `M` is nilpotent and every `t i` is nilpotent.

The variation in the direction of the loops gives the preprojective relations and the variation
in the direction of the arrows gives the commuting relations; both use that the trace pairing
`(f, X) ↦ tr(f X)` is nondegenerate (`eq_zero_of_forall_trace_comp_eq_zero`).

This is the first formal object behind the nilpotent BPS invariants of the tripled quiver in
`Combinatorics/DT/BPS.lean`; their Behrend-weighted counts are not formalized.
-/

namespace Quiver.Preprojective

open Module LinearMap

/-- **The trace pairing is nondegenerate**: a map `X : N → M` of finite-dimensional spaces with
`tr(f X) = 0` for every `f : M → N` is zero. -/
theorem eq_zero_of_forall_trace_comp_eq_zero {k M N : Type*} [Field k] [AddCommGroup M]
    [Module k M] [FiniteDimensional k M] [AddCommGroup N] [Module k N] [FiniteDimensional k N]
    (X : N →ₗ[k] M) (h : ∀ f : M →ₗ[k] N, trace k N (f ∘ₗ X) = 0) : X = 0 := by
  refine LinearMap.ext fun w => ?_
  rw [LinearMap.zero_apply, ← Module.forall_dual_apply_eq_zero_iff k]
  intro φ
  have e : φ.smulRight w ∘ₗ X = (φ ∘ₗ X).smulRight w := by ext; simp
  have := h (φ.smulRight w)
  rwa [e, trace_smulRight, comp_apply] at this

theorem finsetSum_comp {k M N P ι : Type*} [Field k] [AddCommGroup M] [Module k M]
    [AddCommGroup N] [Module k N] [AddCommGroup P] [Module k P] (s : Finset ι)
    (f : ι → N →ₗ[k] P) (g : M →ₗ[k] N) : (∑ j ∈ s, f j) ∘ₗ g = ∑ j ∈ s, f j ∘ₗ g := by
  ext x
  simp [LinearMap.sum_apply]

variable {k : Type*} [Field k] {I : Type*} {Q : I → I → Type*} {V : I → Type*}
  [∀ i, AddCommGroup (V i)] [∀ i, Module k (V i)]

namespace DoubledRep

/-- The representation `M + c M'` of the double. -/
def addSMul (M : DoubledRep k Q V) (c : k) (M' : DoubledRep k Q V) : DoubledRep k Q V where
  A a := M.A a + c • M'.A a
  B a := M.B a + c • M'.B a

/-- The zero representation of the double. -/
def zero : DoubledRep k Q V where
  A _ := 0
  B _ := 0

/-- The loops `t` commute with the arrows: `t_j A_a = A_a t_i` and `t_i B_a = B_a t_j` for every
arrow `a : i → j`. -/
def Commutes (M : DoubledRep k Q V) (t : ∀ i, Module.End k (V i)) : Prop :=
  ∀ i j (a : Q i j), t j ∘ₗ M.A a = M.A a ∘ₗ t i ∧ t i ∘ₗ M.B a = M.B a ∘ₗ t j

/-! ### The potential and its first variation -/

section Potential

variable [Fintype I] [∀ i j, Fintype (Q i j)]

/-- **The potential** `W(M, t) = ∑_i tr(ρ_i t_i)` of the tripled quiver, with `ρ_i` the
preprojective relation at `i`. -/
noncomputable def potential (M : DoubledRep k Q V) (t : ∀ i, Module.End k (V i)) : k :=
  ∑ i, trace k (V i) (M.relation i ∘ₗ t i)

/-- The potential as a sum over the arrows, `∑_{a : i → j} (tr(A_a B_a t_j) - tr(B_a A_a t_i))`. -/
theorem potential_eq_sum (M : DoubledRep k Q V) (t : ∀ i, Module.End k (V i)) :
    M.potential t = ∑ i, ∑ j, ∑ a : Q i j,
      (trace k (V j) (M.A a ∘ₗ M.B a ∘ₗ t j) - trace k (V i) (M.B a ∘ₗ M.A a ∘ₗ t i)) := by
  simp only [potential, relation, sub_comp, finsetSum_comp, map_sub, map_sum,
    Finset.sum_sub_distrib, comp_assoc]
  congr 1
  exact Finset.sum_comm

/-- **The first-order variation** of the potential at `(M, t)` in the direction `(M', t')`: the
coefficient of `c` in `W(M + c M', t + c t')` (`potential_addSMul`). -/
noncomputable def potentialDeriv (M : DoubledRep k Q V) (t : ∀ i, Module.End k (V i))
    (M' : DoubledRep k Q V) (t' : ∀ i, Module.End k (V i)) : k :=
  ∑ i, ∑ j, ∑ a : Q i j,
    (trace k (V j) (M'.A a ∘ₗ M.B a ∘ₗ t j) + trace k (V j) (M.A a ∘ₗ M'.B a ∘ₗ t j) +
      trace k (V j) (M.A a ∘ₗ M.B a ∘ₗ t' j) - trace k (V i) (M'.B a ∘ₗ M.A a ∘ₗ t i) -
      trace k (V i) (M.B a ∘ₗ M'.A a ∘ₗ t i) - trace k (V i) (M.B a ∘ₗ M.A a ∘ₗ t' i))

/-- **The expansion of the potential along a line**: the potential is cubic, and its linear term
is `potentialDeriv`. -/
theorem potential_addSMul (M M' : DoubledRep k Q V) (t t' : ∀ i, Module.End k (V i)) (c : k) :
    (M.addSMul c M').potential (t + c • t') =
      M.potential t + c * M.potentialDeriv t M' t' + c ^ 2 * M'.potentialDeriv t' M t +
        c ^ 3 * M'.potential t' := by
  simp only [potential_eq_sum, potentialDeriv, addSMul, Pi.add_apply, Pi.smul_apply, add_comp,
    comp_add, smul_comp, comp_smul, map_add, map_smul, smul_eq_mul, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
    Finset.sum_congr rfl fun a _ => ?_
  ring

/-- The first variation, sorted by the direction: the loops `t'` pair with the preprojective
relations, the arrows `A'` with `B t_j - t_i B` and the reverse arrows `B'` with
`t_j A - A t_i`. -/
theorem potentialDeriv_eq [∀ i, FiniteDimensional k (V i)] (M : DoubledRep k Q V)
    (t : ∀ i, Module.End k (V i)) (M' : DoubledRep k Q V) (t' : ∀ i, Module.End k (V i)) :
    M.potentialDeriv t M' t' = M.potential t' + ∑ i, ∑ j, ∑ a : Q i j,
      (trace k (V j) (M'.A a ∘ₗ (M.B a ∘ₗ t j - t i ∘ₗ M.B a)) +
        trace k (V i) (M'.B a ∘ₗ (t j ∘ₗ M.A a - M.A a ∘ₗ t i))) := by
  rw [potential_eq_sum, ← Finset.sum_add_distrib, potentialDeriv]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  have h1 : trace k (V j) (M.A a ∘ₗ M'.B a ∘ₗ t j) =
      trace k (V i) (M'.B a ∘ₗ t j ∘ₗ M.A a) := by
    rw [trace_comp_comm' (M'.B a ∘ₗ t j) (M.A a), comp_assoc]
  have h2 : trace k (V i) (M.B a ∘ₗ M'.A a ∘ₗ t i) =
      trace k (V j) (M'.A a ∘ₗ t i ∘ₗ M.B a) := by
    rw [trace_comp_comm' (M'.A a ∘ₗ t i) (M.B a), comp_assoc]
  rw [h1, h2]
  simp only [comp_sub, map_sub]
  ring

/-- Sums over the arrows are sums over the type of arrows. -/
theorem sum_arrows (g : (Σ i j, Q i j) → k) :
    ∑ i, ∑ j, ∑ a : Q i j, g ⟨i, j, a⟩ = ∑ p, g p := by
  simp only [Fintype.sum_sigma]

/-- **The critical locus of the potential.** The first variation vanishes in every direction iff
the preprojective relations hold and the loops commute with the arrows. -/
theorem potentialDeriv_eq_zero_iff [∀ i, FiniteDimensional k (V i)] [DecidableEq I]
    [∀ i j, DecidableEq (Q i j)] (M : DoubledRep k Q V) (t : ∀ i, Module.End k (V i)) :
    (∀ M' t', M.potentialDeriv t M' t' = 0) ↔ M.IsPreprojective ∧ M.Commutes t := by
  constructor
  · intro h
    refine ⟨fun i => ?_, fun i j a => ⟨?_, ?_⟩⟩
    · -- the direction of the loop at `i`
      refine eq_zero_of_forall_trace_comp_eq_zero _ fun f => ?_
      have := h zero (Pi.single i f)
      rw [potentialDeriv_eq] at this
      simp only [zero, zero_comp, map_zero, add_zero, Finset.sum_const_zero, potential] at this
      rw [Finset.sum_eq_single i (fun l _ hl => by simp [Pi.single_eq_of_ne hl]) (by simp),
        Pi.single_eq_same] at this
      rw [trace_comp_comm']
      exact this
    · -- the direction of a reverse arrow
      rw [← sub_eq_zero]
      refine eq_zero_of_forall_trace_comp_eq_zero _ fun f => ?_
      have := h ⟨fun _ => 0, fun {i' j'} b =>
        Pi.single (M := fun p : Σ i j, Q i j => V p.2.1 →ₗ[k] V p.1) ⟨i, j, a⟩ f ⟨i', j', b⟩⟩ 0
      rw [potentialDeriv_eq] at this
      simp only [zero_comp, map_zero, zero_add, potential, Pi.zero_apply, comp_zero,
        Finset.sum_const_zero] at this
      have h1 : ∑ p : Σ i j, Q i j, trace k (V p.1)
          (Pi.single (M := fun p : Σ i j, Q i j => V p.2.1 →ₗ[k] V p.1) ⟨i, j, a⟩ f p ∘ₗ
            (t p.2.1 ∘ₗ M.A p.2.2 - M.A p.2.2 ∘ₗ t p.1)) =
          trace k (V i) (f ∘ₗ (t j ∘ₗ M.A a - M.A a ∘ₗ t i)) := by
        rw [Fintype.sum_eq_single ⟨i, j, a⟩ (fun p hp => by simp [Pi.single_eq_of_ne hp]),
          Pi.single_eq_same]
      exact h1.symm.trans ((sum_arrows _).symm.trans this)
    · -- the direction of an arrow
      symm
      rw [← sub_eq_zero]
      refine eq_zero_of_forall_trace_comp_eq_zero _ fun f => ?_
      have := h ⟨fun {i' j'} b =>
        Pi.single (M := fun p : Σ i j, Q i j => V p.1 →ₗ[k] V p.2.1) ⟨i, j, a⟩ f ⟨i', j', b⟩,
        fun _ => 0⟩ 0
      rw [potentialDeriv_eq] at this
      simp only [zero_comp, map_zero, add_zero, zero_add, potential, Pi.zero_apply, comp_zero,
        Finset.sum_const_zero] at this
      have h1 : ∑ p : Σ i j, Q i j, trace k (V p.2.1)
          (Pi.single (M := fun p : Σ i j, Q i j => V p.1 →ₗ[k] V p.2.1) ⟨i, j, a⟩ f p ∘ₗ
            (M.B p.2.2 ∘ₗ t p.2.1 - t p.1 ∘ₗ M.B p.2.2)) =
          trace k (V j) (f ∘ₗ (M.B a ∘ₗ t j - t i ∘ₗ M.B a)) := by
        rw [Fintype.sum_eq_single ⟨i, j, a⟩ (fun p hp => by simp [Pi.single_eq_of_ne hp]),
          Pi.single_eq_same]
      exact h1.symm.trans ((sum_arrows _).symm.trans this)
  · rintro ⟨hρ, hc⟩ M' t'
    rw [potentialDeriv_eq]
    simp only [potential, hρ _, zero_comp, map_zero, Finset.sum_const_zero, zero_add]
    refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ =>
      Finset.sum_eq_zero fun a _ => ?_
    simp [(hc i j a).1, (hc i j a).2]

end Potential

/-! ### Nilpotency -/

section Nilpotent

variable [DecidableEq I]

/-- The arrows of the tripled quiver as endomorphisms of `∏ i, V i`: the arrows of the double
(`arrow`) and the loops `t i`. -/
def tripledArrow (M : DoubledRep k Q V) (t : ∀ i, Module.End k (V i)) :
    ((Σ i j, Q i j) ⊕ (Σ i j, Q i j)) ⊕ I → Module.End k (∀ i, V i)
  | .inl x => M.arrow x
  | .inr i => LinearMap.single k V i ∘ₗ t i ∘ₗ LinearMap.proj i

/-- The tripled representation is nilpotent: every path of length at least some `n` in the
tripled quiver acts by zero. -/
def IsTripledNilpotent (M : DoubledRep k Q V) (t : ∀ i, Module.End k (V i)) : Prop :=
  ∃ n : ℕ, ∀ w : List (((Σ i j, Q i j) ⊕ (Σ i j, Q i j)) ⊕ I), n ≤ w.length →
    (w.map (M.tripledArrow t)).prod = 0

/-- The diagonal endomorphism `(x_i) ↦ (t_i x_i)` of `∏ i, V i`. -/
def diag (t : ∀ i, Module.End k (V i)) : Module.End k (∀ i, V i) :=
  LinearMap.pi fun i => t i ∘ₗ LinearMap.proj i

/-- The projection onto the vertex `i`, `single i ∘ proj i`. -/
def vertexProj (i : I) : Module.End k (∀ i, V i) :=
  LinearMap.single k V i ∘ₗ LinearMap.proj i

omit [DecidableEq I] in
theorem diag_pow_apply (t : ∀ i, Module.End k (V i)) (n : ℕ) (x : ∀ i, V i) (i : I) :
    ((diag t ^ n) x) i = (t i ^ n) (x i) := by
  induction n generalizing x with
  | zero => simp
  | succ n ih => rw [pow_succ, mul_apply_eq_comp, ih, pow_succ, mul_apply_eq_comp]; rfl

theorem tripledArrow_inr (M : DoubledRep k Q V) (t : ∀ i, Module.End k (V i)) (i : I) :
    M.tripledArrow t (.inr i) = diag t * vertexProj i := by
  ext x l
  by_cases h : l = i
  · subst h; simp [tripledArrow, diag, vertexProj]
  · simp [tripledArrow, diag, vertexProj, Pi.single_eq_of_ne h]

theorem commute_diag_vertexProj (t : ∀ i, Module.End k (V i)) (i : I) :
    Commute (diag t) (vertexProj (V := V) (k := k) i) := by
  ext x l
  by_cases h : l = i
  · subst h; simp [diag, vertexProj]
  · simp [diag, vertexProj, Pi.single_eq_of_ne h]

theorem commute_diag_arrow {M : DoubledRep k Q V} {t : ∀ i, Module.End k (V i)}
    (hc : M.Commutes t) (x : (Σ i j, Q i j) ⊕ (Σ i j, Q i j)) :
    Commute (diag t) (M.arrow x) := by
  rcases x with ⟨i, j, a⟩ | ⟨i, j, a⟩
  · ext v l
    by_cases h : l = j
    · subst h
      simpa [diag, arrow] using LinearMap.congr_fun (hc i l a).1 (v i)
    · simp [diag, arrow, Pi.single_eq_of_ne h]
  · ext v l
    by_cases h : l = i
    · subst h
      simpa [diag, arrow] using LinearMap.congr_fun (hc l j a).2 (v j)
    · simp [diag, arrow, Pi.single_eq_of_ne h]

/-- An arrow of the double followed by a vertex projection is the arrow or zero. -/
theorem arrow_mul_vertexProj (M : DoubledRep k Q V) (x : (Σ i j, Q i j) ⊕ (Σ i j, Q i j))
    (i : I) : M.arrow x * vertexProj i = 0 ∨ M.arrow x * vertexProj i = M.arrow x := by
  rcases x with ⟨a, b, q⟩ | ⟨a, b, q⟩
  · by_cases h : a = i
    · subst h; right; ext v l; simp [arrow, vertexProj]
    · left; ext v l; simp [arrow, vertexProj, Pi.single_eq_of_ne h]
  · by_cases h : b = i
    · subst h; right; ext v l; simp [arrow, vertexProj]
    · left; ext v l; simp [arrow, vertexProj, Pi.single_eq_of_ne h]

/-- A vertex projection followed by an arrow of the double is the arrow or zero. -/
theorem vertexProj_mul_arrow (M : DoubledRep k Q V) (x : (Σ i j, Q i j) ⊕ (Σ i j, Q i j))
    (i : I) : vertexProj i * M.arrow x = 0 ∨ vertexProj i * M.arrow x = M.arrow x := by
  rcases x with ⟨a, b, q⟩ | ⟨a, b, q⟩
  · by_cases h : i = b
    · subst h; right; ext v l; simp [arrow, vertexProj]
    · left; ext v l; simp [arrow, vertexProj, Pi.single_eq_of_ne h]
  · by_cases h : i = a
    · subst h; right; ext v l; simp [arrow, vertexProj]
    · left; ext v l; simp [arrow, vertexProj, Pi.single_eq_of_ne h]

/-- The letters of a tripled word with the loops replaced by vertex projections. -/
def flatLetter (M : DoubledRep k Q V) :
    ((Σ i j, Q i j) ⊕ (Σ i j, Q i j)) ⊕ I → Module.End k (∀ i, V i)
  | .inl x => M.arrow x
  | .inr i => vertexProj i

/-- The number of loops of a letter. -/
def loopCount : ((Σ i j, Q i j) ⊕ (Σ i j, Q i j)) ⊕ I → ℕ
  | .inl _ => 0
  | .inr _ => 1

omit [DecidableEq I] in
theorem length_eq (w : List (((Σ i j, Q i j) ⊕ (Σ i j, Q i j)) ⊕ I)) :
    w.length = (w.filterMap Sum.getLeft?).length + (w.map loopCount).sum := by
  induction w with
  | nil => simp
  | cons c w ih =>
    rcases c with c | c <;> simp [ih, loopCount, List.filterMap_cons] <;> omega

/-- **Moving the loops out.** Under the commuting relations, the product along a tripled word is
`diag t ^ q` times the product with the loops replaced by vertex projections, `q` the number of
loops. -/
theorem prod_tripledArrow {M : DoubledRep k Q V} {t : ∀ i, Module.End k (V i)}
    (hc : M.Commutes t) (w : List (((Σ i j, Q i j) ⊕ (Σ i j, Q i j)) ⊕ I)) :
    (w.map (M.tripledArrow t)).prod =
      diag t ^ (w.map loopCount).sum * (w.map M.flatLetter).prod := by
  induction w with
  | nil => simp
  | cons c w ih =>
    have hcomm : Commute (diag t) (M.flatLetter c) := by
      rcases c with c | c
      · exact commute_diag_arrow hc c
      · exact commute_diag_vertexProj t c
    have hlet : M.tripledArrow t c = diag t ^ loopCount c * M.flatLetter c := by
      rcases c with c | c
      · simp [tripledArrow, flatLetter, loopCount]
      · simp [tripledArrow_inr, flatLetter, loopCount]
    rw [List.map_cons, List.prod_cons, ih, hlet, List.map_cons, List.sum_cons, List.map_cons,
      List.prod_cons, pow_add, mul_assoc, mul_assoc, ← mul_assoc (M.flatLetter c),
      ← (hcomm.pow_left _).eq, mul_assoc]

theorem arrow_mul_prod_vertexProj (M : DoubledRep k Q V) (x : (Σ i j, Q i j) ⊕ (Σ i j, Q i j))
    (l : List I) :
    M.arrow x * (l.map vertexProj).prod = 0 ∨ M.arrow x * (l.map vertexProj).prod = M.arrow x := by
  induction l with
  | nil => simp
  | cons i l ih =>
    rw [List.map_cons, List.prod_cons, ← mul_assoc]
    rcases M.arrow_mul_vertexProj x i with h | h <;> rw [h]
    · simp
    · exact ih

/-- **The vertex projections are absorbed.** If a word contains an arrow of the double, the
product of its flat letters is zero or the product of its arrows. -/
theorem prod_flatLetter (M : DoubledRep k Q V) (w : List (((Σ i j, Q i j) ⊕ (Σ i j, Q i j)) ⊕ I))
    (hw : w.filterMap Sum.getLeft? ≠ []) :
    (w.map M.flatLetter).prod = 0 ∨
      (w.map M.flatLetter).prod = ((w.filterMap Sum.getLeft?).map M.arrow).prod := by
  induction w with
  | nil => simp at hw
  | cons c w ih =>
    rcases c with x | i
    · simp only [List.map_cons, List.prod_cons, List.filterMap_cons, Sum.getLeft?_inl,
        flatLetter]
      by_cases hw' : w.filterMap Sum.getLeft? = []
      · -- the rest of the word consists of loops
        have hloops : (w.map M.flatLetter).prod =
            ((w.filterMap Sum.getRight?).map vertexProj).prod := by
          clear ih hw
          induction w with
          | nil => simp
          | cons d w ihw =>
            rcases d with d | d
            · simp at hw'
            · simp only [List.filterMap_cons, Sum.getLeft?_inr] at hw'
              simp [flatLetter, ihw hw']
        rw [hloops, hw']
        simpa using M.arrow_mul_prod_vertexProj x (w.filterMap Sum.getRight?)
      · rcases ih hw' with h | h
        · left; rw [h, mul_zero]
        · right; rw [h]
    · simp only [List.map_cons, List.prod_cons, List.filterMap_cons, Sum.getLeft?_inr,
        flatLetter] at hw ⊢
      rcases ih hw with h | h
      · left; rw [h, mul_zero]
      · obtain ⟨x, l, hl⟩ := List.exists_cons_of_ne_nil hw
        rw [h, hl, List.map_cons, List.prod_cons, ← mul_assoc]
        rcases M.vertexProj_mul_arrow x i with h' | h' <;> rw [h']
        · left; simp
        · right; rfl

theorem tripledArrow_inl (M : DoubledRep k Q V) (t : ∀ i, Module.End k (V i)) :
    M.tripledArrow t ∘ Sum.inl = M.arrow := rfl

/-- `t_i^n = proj_i ∘ L^n ∘ single_i` for the loop letter `L` at `i`. -/
theorem pow_eq_proj_comp (M : DoubledRep k Q V) (t : ∀ i, Module.End k (V i)) (i : I) (n : ℕ) :
    t i ^ n = LinearMap.proj i ∘ₗ (M.tripledArrow t (.inr i) ^ n) ∘ₗ LinearMap.single k V i := by
  induction n with
  | zero => ext x; simp
  | succ n ih =>
    rw [pow_succ, ih, pow_succ]
    ext x
    simp [tripledArrow, mul_apply_eq_comp]

/-- **Nilpotency of the tripled representation.** Under the commuting relations, the tripled
representation is nilpotent iff the representation of the double is nilpotent and every loop is
nilpotent. -/
theorem isTripledNilpotent_iff [Fintype I] {M : DoubledRep k Q V} {t : ∀ i, Module.End k (V i)}
    (hc : M.Commutes t) :
    M.IsTripledNilpotent t ↔ M.IsNilpotent ∧ ∀ i, _root_.IsNilpotent (t i) := by
  constructor
  · rintro ⟨n, hn⟩
    refine ⟨⟨n, fun w hw => ?_⟩, fun i => ⟨n, ?_⟩⟩
    · have := hn (w.map Sum.inl) (by simpa using hw)
      rwa [List.map_map, tripledArrow_inl] at this
    · have := hn (List.replicate n (.inr i)) (by simp)
      rw [List.map_replicate, List.prod_replicate] at this
      rw [M.pow_eq_proj_comp t i n, this]
      simp
  · rintro ⟨⟨n, hn⟩, ht⟩
    choose m hm using ht
    let m₀ := Finset.univ.sup m
    have hT : diag t ^ m₀ = 0 := by
      refine LinearMap.ext fun x => funext fun i => ?_
      rw [diag_pow_apply, pow_eq_zero_of_le (Finset.le_sup (Finset.mem_univ i)) (hm i)]
      simp
    refine ⟨n + m₀, fun w hw => ?_⟩
    rw [prod_tripledArrow hc w]
    rw [length_eq w] at hw
    by_cases hp : n ≤ (w.filterMap Sum.getLeft?).length
    · by_cases hne : w.filterMap Sum.getLeft? = []
      · have h1 : (1 : Module.End k (∀ i, V i)) = 0 := by
          rw [hne] at hp
          simpa using hn [] (by simpa using hp)
        rw [← mul_one (_ * _), h1, mul_zero]
      rcases M.prod_flatLetter w hne with h | h
      · rw [h, mul_zero]
      · rw [h, hn _ (by simpa using hp), mul_zero]
    · rw [pow_eq_zero_of_le (by omega) hT, zero_mul]

end Nilpotent

end DoubledRep

end Quiver.Preprojective
