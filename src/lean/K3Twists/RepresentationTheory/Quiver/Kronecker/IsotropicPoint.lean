/-
Copyright (c) 2026 Chris Dare. All rights reserved.
Released under the MIT license.
-/
import K3Twists.RepresentationTheory.Quiver.Kronecker.HarderNarasimhan

/-!
# The points of a wall: stable representations of dimension `(1, 1)`

A representation of the doubled Kronecker quiver of dimension vector `(1, 1)` is a pair of
families of scalars, `A_i = α_i` (from vertex `0` to vertex `1`) and `B_i = β_i` (back),
`DoubledRep.lineRep α β`. At pairing two these are the isotropic factors of a wall: the stable
objects of class `s + t`. This file proves, for any number of arrows:

* `DoubledRep.lineRep_eq_zero_or_eq_zero_of_isNilpotent`: a **nilpotent** one has `α = 0` or
  `β = 0`: if `α_i β_j ≠ 0`, the path `(A_i B_j)ⁿ` acts on the line at vertex `1` by
  `(α_i β_j)ⁿ`;
* `DoubledRep.lineRep_isStable_iff`, `DoubledRep.lineRep_isStable_neg_iff`: on the side of the
  wall where vertex `1` has the larger phase (`wallSlope`), `lineRep α β` is **stable** exactly
  when `β ≠ 0`, and on the other side (`wallSlope.neg`) exactly when `α ≠ 0`; the only possible
  destabilizing subrepresentation is the simple at vertex `1`, respectively vertex `0`;
* `DoubledRep.nonempty_iso_lineRep_zero_iff`, `DoubledRep.nonempty_iso_lineRep_zero_left_iff`:
  `lineRep 0 β ≅ lineRep 0 β'` exactly when `β' = c β` for a scalar `c ≠ 0`, and the same for
  `lineRep α 0`.

So the stable nilpotent representations of dimension `(1, 1)` on one side are the `lineRep 0 β`,
`β ≠ 0`, with socle the simple at vertex `0` and top the simple at vertex `1`, and up to
isomorphism they are the points `[β]` of the projective space of `k^ι`: a projective line for
two arrows. On the other side they are the `lineRep α 0`. A linear change of the arrows acts
on them through its action on these points.

## Tags

preprojective algebra, Kronecker quiver, stable representation, isotropic factor, point
-/

namespace Quiver.Kronecker.DoubledRep

open Module

variable {k ι : Type*} [Field k]

/-- The representation of dimension vector `(1, 1)` with `A_i = α_i` and `B_i = β_i`. -/
def lineRep (α β : ι → k) : DoubledRep k ι k k where
  A i := α i • LinearMap.id
  B i := β i • LinearMap.id

@[simp] lemma lineRep_A_apply (α β : ι → k) (i : ι) (x : k) :
    (lineRep α β).A i x = α i * x := rfl

@[simp] lemma lineRep_B_apply (α β : ι → k) (i : ι) (y : k) :
    (lineRep α β).B i y = β i * y := rfl

/-- Every representation of dimension vector `(1, 1)` on `k`, `k` is a `lineRep`. -/
theorem eq_lineRep (M : DoubledRep k ι k k) : M = lineRep (fun i ↦ M.A i 1) (fun i ↦ M.B i 1) := by
  refine DoubledRep.ext (funext fun i ↦ LinearMap.ext fun x ↦ ?_)
    (funext fun i ↦ LinearMap.ext fun x ↦ ?_)
  · change M.A i x = M.A i 1 * x
    rw [mul_comm, ← smul_eq_mul, ← map_smul, smul_eq_mul, mul_one]
  · change M.B i x = M.B i 1 * x
    rw [mul_comm, ← smul_eq_mul, ← map_smul, smul_eq_mul, mul_one]

/-- The relations of `lineRep α β` are the single equation `∑ α_i β_i = 0`. -/
theorem lineRep_isPreprojective_iff [Fintype ι] {α β : ι → k} :
    (lineRep α β).IsPreprojective ↔ ∑ i, α i * β i = 0 := by
  have h₁ : ∑ i, (lineRep α β).B i ∘ₗ (lineRep α β).A i = (∑ i, α i * β i) • LinearMap.id := by
    ext; simp [mul_comm]
  have h₂ : ∑ i, (lineRep α β).A i ∘ₗ (lineRep α β).B i = (∑ i, α i * β i) • LinearMap.id := by
    ext; simp
  rw [IsPreprojective, h₁, h₂, and_self]
  refine ⟨fun h ↦ by simpa using LinearMap.congr_fun h 1, fun h ↦ by rw [h, zero_smul]⟩

/-- The path `(A_i B_j)ⁿ` acts on `(0, 1)` by `(0, (α_i β_j)ⁿ)`. -/
private lemma prod_replicate_apply (α β : ι → k) (i j : ι) (n : ℕ) :
    (((List.replicate n [Sum.inl i, Sum.inr j]).flatten.map (lineRep α β).arrow).prod)
      ((0 : k), (1 : k)) = (0, (α i * β j) ^ n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.replicate_succ, List.flatten_cons, List.map_append, List.prod_append,
      mul_apply_eq_comp, ih]
    simp [pow_succ', mul_assoc]

/-- **A nilpotent representation of dimension `(1, 1)`** has `α = 0` or `β = 0`. -/
theorem lineRep_eq_zero_or_eq_zero_of_isNilpotent {α β : ι → k}
    (h : (lineRep α β).IsNilpotent) : α = 0 ∨ β = 0 := by
  by_contra hne
  push Not at hne
  obtain ⟨⟨i, hi⟩, ⟨j, hj⟩⟩ : (∃ i, α i ≠ 0) ∧ ∃ j, β j ≠ 0 :=
    ⟨Function.ne_iff.1 hne.1, Function.ne_iff.1 hne.2⟩
  obtain ⟨n, hn⟩ := h
  have hlen : n ≤ ((List.replicate n [Sum.inl i, Sum.inr j]).flatten).length := by
    simp; omega
  have h0 := LinearMap.congr_fun (hn _ hlen) ((0 : k), (1 : k))
  rw [prod_replicate_apply] at h0
  have := congrArg Prod.snd h0
  simp only [LinearMap.zero_apply, Prod.snd_zero] at this
  exact pow_ne_zero n (mul_ne_zero hi hj) this

/-! ### Stability on the two sides -/

section Stability

variable {α β : ι → k}

/-- The dimension vector of `⊤` is `(1, 1)`. -/
private lemma dimVec_top_lineRep : dimVec (⊤ : (lineRep α β).subreps) = (1, 1) := by
  rw [dimVec_top, Module.finrank_self]

/-- A subrepresentation strictly between `⊥` and `⊤` has dimension vector `(1, 0)` or
`(0, 1)`. -/
private lemma dimVec_of_bot_lt_lt_top {N : (lineRep α β).subreps} (h₁ : ⊥ < N) (h₂ : N < ⊤) :
    dimVec N = (1, 0) ∨ dimVec N = (0, 1) := by
  have a := totalDim_lt_of_lt h₁
  have b := totalDim_lt_of_lt h₂
  have c := dimVec_mono h₂.le
  rw [dimVec_bot] at a
  rw [dimVec_top_lineRep] at b c
  obtain ⟨c₁, c₂⟩ := c
  simp only at a b c₁ c₂
  rcases Nat.le_one_iff_eq_zero_or_eq_one.1 c₁ with h | h <;>
    rcases Nat.le_one_iff_eq_zero_or_eq_one.1 c₂ with h' | h' <;>
    simp_all [Prod.ext_iff]

/-- A subrepresentation of dimension vector `(0, 1)` forces `β = 0`. -/
private lemma beta_eq_zero_of_dimVec {N : (lineRep α β).subreps} (h : dimVec N = (0, 1)) :
    β = 0 := by
  have h₁ : (N : Submodule k k × Submodule k k).1 = ⊥ :=
    Submodule.finrank_eq_zero.1 (congrArg Prod.fst h)
  have h₂ : (N : Submodule k k × Submodule k k).2 = ⊤ :=
    Submodule.eq_top_of_finrank_eq ((congrArg Prod.snd h).trans (Module.finrank_self k).symm)
  funext i
  have := B_mem N i (show (1 : k) ∈ (N : Submodule k k × Submodule k k).2 by simp [h₂])
  rw [h₁, Submodule.mem_bot, lineRep_B_apply, mul_one] at this
  exact this

/-- A subrepresentation of dimension vector `(1, 0)` forces `α = 0`. -/
private lemma alpha_eq_zero_of_dimVec {N : (lineRep α β).subreps} (h : dimVec N = (1, 0)) :
    α = 0 := by
  have h₁ : (N : Submodule k k × Submodule k k).1 = ⊤ :=
    Submodule.eq_top_of_finrank_eq ((congrArg Prod.fst h).trans (Module.finrank_self k).symm)
  have h₂ : (N : Submodule k k × Submodule k k).2 = ⊥ :=
    Submodule.finrank_eq_zero.1 (congrArg Prod.snd h)
  funext i
  have := A_mem N i (show (1 : k) ∈ (N : Submodule k k × Submodule k k).1 by simp [h₁])
  rw [h₂, Submodule.mem_bot, lineRep_A_apply, mul_one] at this
  exact this

variable (α β) in
/-- The simple at vertex `1`, a subrepresentation when `β = 0`. -/
private def vertexOne (hβ : β = 0) : (lineRep α β).subreps :=
  ⟨(⊥, ⊤), fun i ↦ ⟨fun _ hx ↦ by simp_all, fun y _ ↦ by simp [hβ]⟩⟩

variable (α β) in
/-- The simple at vertex `0`, a subrepresentation when `α = 0`. -/
private def vertexZero (hα : α = 0) : (lineRep α β).subreps :=
  ⟨(⊤, ⊥), fun i ↦ ⟨fun x _ ↦ by simp [hα], fun _ hy ↦ by simp_all⟩⟩

private lemma dimVec_vertexOne (hβ : β = 0) : dimVec (vertexOne α β hβ) = (0, 1) :=
  Prod.ext (finrank_bot k k) ((finrank_top k k).trans (Module.finrank_self k))

private lemma dimVec_vertexZero (hα : α = 0) : dimVec (vertexZero α β hα) = (1, 0) :=
  Prod.ext ((finrank_top k k).trans (Module.finrank_self k)) (finrank_bot k k)

private lemma bot_lt_of_dimVec {N : (lineRep α β).subreps} (h : dimVec N ≠ (0, 0)) : ⊥ < N :=
  bot_lt_iff_ne_bot.2 fun hN ↦ h (by rw [hN, dimVec_bot])

private lemma lt_top_of_dimVec {N : (lineRep α β).subreps} (h : dimVec N ≠ (1, 1)) : N < ⊤ :=
  lt_top_iff_ne_top.2 fun hN ↦ h (by rw [hN, dimVec_top_lineRep])

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

private lemma bot_lt_top : (⊥ : (lineRep α β).subreps) < ⊤ :=
  bot_lt_of_dimVec (by rw [dimVec_top_lineRep]; simp)

/-- **Stability where vertex `1` has the larger phase.** `lineRep α β` is stable for `wallSlope`
exactly when `β ≠ 0`: the simple at vertex `1` is the only subrepresentation that can
destabilize it. -/
theorem lineRep_isStable_iff : (wallSlope K (lineRep α β)).IsStable ⊥ ⊤ ↔ β ≠ 0 := by
  have hw : ∀ N : (lineRep α β).subreps,
      (wallSlope K (lineRep α β)).weight ((wallSlope K (lineRep α β)).slope ⊥ ⊤) N =
        (dimVec N).2 - ((dimVec N).1 + (dimVec N).2) / 2 := by
    intro N
    simp only [Order.SlopeFunction.weight, Order.SlopeFunction.slope, wallSlope_rk,
      wallSlope_deg, dimVec_bot, dimVec_top_lineRep]
    norm_num
    ring
  constructor
  · rintro ⟨-, h⟩ hβ
    have := h (vertexOne α β hβ) (bot_lt_of_dimVec (by rw [dimVec_vertexOne]; simp))
      (lt_top_of_dimVec (by rw [dimVec_vertexOne]; simp))
    rw [hw, hw, dimVec_vertexOne, dimVec_bot] at this
    norm_num at this
  · intro hβ
    refine ⟨bot_lt_top, fun z h₁ h₂ ↦ ?_⟩
    rw [hw, hw, dimVec_bot]
    rcases dimVec_of_bot_lt_lt_top h₁ h₂ with h | h
    · rw [h]; norm_num
    · exact absurd (beta_eq_zero_of_dimVec h) hβ

/-- **Stability where vertex `0` has the larger phase.** `lineRep α β` is stable for
`wallSlope.neg` exactly when `α ≠ 0`. -/
theorem lineRep_isStable_neg_iff : (wallSlope K (lineRep α β)).neg.IsStable ⊥ ⊤ ↔ α ≠ 0 := by
  have hw : ∀ N : (lineRep α β).subreps,
      (wallSlope K (lineRep α β)).neg.weight ((wallSlope K (lineRep α β)).neg.slope ⊥ ⊤) N =
        ((dimVec N).1 + (dimVec N).2) / 2 - (dimVec N).2 := by
    intro N
    simp only [Order.SlopeFunction.weight, Order.SlopeFunction.slope, Order.SlopeFunction.neg_rk,
      Order.SlopeFunction.neg_deg, wallSlope_rk, wallSlope_deg, dimVec_bot, dimVec_top_lineRep]
    norm_num
    ring
  constructor
  · rintro ⟨-, h⟩ hα
    have := h (vertexZero α β hα) (bot_lt_of_dimVec (by rw [dimVec_vertexZero]; simp))
      (lt_top_of_dimVec (by rw [dimVec_vertexZero]; simp))
    rw [hw, hw, dimVec_vertexZero, dimVec_bot] at this
    norm_num at this
  · intro hα
    refine ⟨bot_lt_top, fun z h₁ h₂ ↦ ?_⟩
    rw [hw, hw, dimVec_bot]
    rcases dimVec_of_bot_lt_lt_top h₁ h₂ with h | h
    · exact absurd (alpha_eq_zero_of_dimVec h) hα
    · rw [h]; norm_num

end Stability

/-! ### The point of a stable representation -/

/-- `e x = e 1 * x` for a linear automorphism of `k`. -/
private lemma apply_eq_mul (e : k ≃ₗ[k] k) (x : k) : e x = e 1 * x := by
  rw [mul_comm, ← smul_eq_mul, ← map_smul, smul_eq_mul, mul_one]

/-- **The point of `lineRep 0 β`**: `lineRep 0 β ≅ lineRep 0 β'` exactly when `β' = c β` for a
scalar `c ≠ 0`. So the isomorphism classes with `β ≠ 0` are the points of the projective space of
`k^ι`. -/
theorem nonempty_iso_lineRep_zero_iff {β β' : ι → k} :
    Nonempty (Iso (lineRep 0 β) (lineRep 0 β')) ↔ ∃ c : k, c ≠ 0 ∧ β' = c • β := by
  constructor
  · rintro ⟨u⟩
    have h₀ : u.e₀ 1 ≠ 0 := fun h ↦ one_ne_zero (u.e₀.injective (h.trans (map_zero _).symm))
    have h₁ : u.e₁ 1 ≠ 0 := fun h ↦ one_ne_zero (u.e₁.injective (h.trans (map_zero _).symm))
    refine ⟨u.e₀ 1 / u.e₁ 1, div_ne_zero h₀ h₁, funext fun i ↦ ?_⟩
    have := u.comm_B i 1
    rw [lineRep_B_apply, lineRep_B_apply, mul_one, apply_eq_mul u.e₀ (β i)] at this
    change u.e₀ 1 * β i = β' i * u.e₁ 1 at this
    simp only [Pi.smul_apply, smul_eq_mul]
    field_simp
    linear_combination this.symm
  · rintro ⟨c, hc, rfl⟩
    refine ⟨⟨LinearEquiv.smulOfNeZero k k c hc, LinearEquiv.refl k k, fun i x ↦ ?_, fun i y ↦ ?_⟩⟩
    · simp
    · simp [mul_assoc]

/-- The same for `lineRep α 0`: `lineRep α 0 ≅ lineRep α' 0` exactly when `α' = c α` for a
scalar `c ≠ 0`. -/
theorem nonempty_iso_lineRep_zero_left_iff {α α' : ι → k} :
    Nonempty (Iso (lineRep α 0) (lineRep α' 0)) ↔ ∃ c : k, c ≠ 0 ∧ α' = c • α := by
  constructor
  · rintro ⟨u⟩
    have h₀ : u.e₀ 1 ≠ 0 := fun h ↦ one_ne_zero (u.e₀.injective (h.trans (map_zero _).symm))
    have h₁ : u.e₁ 1 ≠ 0 := fun h ↦ one_ne_zero (u.e₁.injective (h.trans (map_zero _).symm))
    refine ⟨u.e₁ 1 / u.e₀ 1, div_ne_zero h₁ h₀, funext fun i ↦ ?_⟩
    have := u.comm_A i 1
    rw [lineRep_A_apply, lineRep_A_apply, mul_one, apply_eq_mul u.e₁ (α i)] at this
    change u.e₁ 1 * α i = α' i * u.e₀ 1 at this
    simp only [Pi.smul_apply, smul_eq_mul]
    field_simp
    linear_combination this.symm
  · rintro ⟨c, hc, rfl⟩
    refine ⟨⟨LinearEquiv.refl k k, LinearEquiv.smulOfNeZero k k c hc, fun i x ↦ ?_, fun i y ↦ ?_⟩⟩
    · simp [mul_assoc]
    · simp

end Quiver.Kronecker.DoubledRep
