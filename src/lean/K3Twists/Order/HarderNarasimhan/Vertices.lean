/-
Copyright (c) 2026 Chris Dare. All rights reserved.
Released under the MIT license.
-/
import K3Twists.Order.HarderNarasimhan.Polytope

/-!
# The vertices of the Harder–Narasimhan polygon

Let `s` be a slope function on a bounded lattice `L`, with values in an ordered field `K`, and
consider the points `(rk x, deg x)` of `K × K`, `x : L`. `Order/HarderNarasimhan/Polytope.lean`
shows that the prefixes of the HN filtration of `s` are exposed points of the convex hull of these
points, on its upper boundary, and that the HN filtration of the opposite slope function `s.neg`
reads its lower boundary. This file proves the converse.

* `SlopeFunction.exists_chain_of_exposed`: if the point of `x` is the only point where a linear
  function `a p.1 + b p.2` attains its maximum over the points, then that point is the point of a
  prefix of the HN filtration of `s` (when `b ≥ 0`) or of `s.neg` (when `b ≤ 0`).
* `SlopeFunction.exists_chain_of_exposed_convexHull`: the same for an exposed point of the convex
  hull; such a point is a point `(rk x, deg x)` (`SlopeFunction.mem_range_of_exposed_convexHull`).
* `SlopeFunction.HNFiltration.eq_chain_of_rk_eq_of_deg_eq`: a prefix is the only element of `L`
  with its point.

So every vertex of the polygon is the point of exactly one element of `L`, and that element is a
prefix of one of the two filtrations: the vertices on the upper boundary come from `s`, those on
the lower boundary from `s.neg`.

## Tags

Harder–Narasimhan filtration, polygon, convex hull, exposed point, slope function
-/

namespace Order.SlopeFunction

variable {L K : Type*} [Lattice L] [BoundedOrder L] [Field K] [LinearOrder K]
  [IsStrictOrderedRing K] {s : SlopeFunction L K}

/-- **A prefix is the only element with its point**: if `rk y = rk (chain k)` and
`deg y = deg (chain k)` then `y = chain k`. -/
theorem HNFiltration.eq_chain_of_rk_eq_of_deg_eq (F : s.HNFiltration) (k : Fin (F.n + 1))
    {y : L} (hrk : s.rk y = s.rk (F.chain k)) (hdeg : s.deg y = s.deg (F.chain k)) :
    y = F.chain k := by
  obtain ⟨θ, hθ⟩ := (F.mem_range_chain_iff (F.chain k)).1 ⟨k, rfl⟩
  exact (hθ y).2 (by simp only [weight, hrk, hdeg])

/-- A prefix of the HN filtration maximizes each weight `w_θ`. -/
theorem HNFiltration.exists_chain_weight_max (F : s.HNFiltration) (θ : K) :
    ∃ k : Fin (F.n + 1), ∀ y : L, s.weight θ y ≤ s.weight θ (F.chain k) := by
  obtain ⟨k, h₁, h₂⟩ := F.exists_index θ
  exact ⟨k, F.weight_le k (fun i hi ↦ h₁ i hi) (fun i hi ↦ h₂ i hi)⟩

/-- **Every exposed point comes from one of the two filtrations.** Let `F` and `F'` be HN
filtrations of `s` and of `s.neg`. If the point of `x` is the only point at which
`a p.1 + b p.2` attains its maximum over the points `(rk y, deg y)`, then it is the point of a
prefix of `F` or of `F'`. -/
theorem exists_chain_of_exposed (F : s.HNFiltration) (F' : s.neg.HNFiltration) (a b : K) (x : L)
    (hmax : ∀ y : L, a * s.rk y + b * s.deg y ≤ a * s.rk x + b * s.deg x)
    (huniq : ∀ y : L, a * s.rk y + b * s.deg y = a * s.rk x + b * s.deg x →
      s.rk y = s.rk x ∧ s.deg y = s.deg x) :
    (∃ k, s.rk (F.chain k) = s.rk x ∧ s.deg (F.chain k) = s.deg x) ∨
      ∃ k, s.rk (F'.chain k) = s.rk x ∧ s.deg (F'.chain k) = s.deg x := by
  set ℓ : L → K := fun y ↦ a * s.rk y + b * s.deg y with hℓ
  -- it suffices to find a prefix `z` which maximizes `ℓ`.
  have key : ∀ z : L, (∀ y, ℓ y ≤ ℓ z) → s.rk z = s.rk x ∧ s.deg z = s.deg x := fun z hz ↦
    huniq z (le_antisymm (hmax z) (hz x))
  rcases lt_trichotomy b 0 with hb | rfl | hb
  · -- `b < 0`: the function is a positive multiple of a weight of `s.neg`.
    obtain ⟨k, hk⟩ := F'.exists_chain_weight_max (a / b)
    have hw : ∀ y, ℓ y = -b * s.neg.weight (a / b) y := fun y ↦ by
      have hb0 : b ≠ 0 := hb.ne
      simp only [hℓ, weight, neg]
      field_simp
      ring
    refine Or.inr ⟨k, key _ fun y ↦ ?_⟩
    rw [hw, hw]
    exact mul_le_mul_of_nonneg_left (hk y) (by linarith)
  · rcases le_or_gt 0 a with ha | ha
    · refine Or.inl ⟨Fin.last F.n, key _ fun y ↦ ?_⟩
      simp only [hℓ, zero_mul, add_zero, F.chain_last]
      exact mul_le_mul_of_nonneg_left (s.rk_strictMono.monotone le_top) ha
    · refine Or.inl ⟨0, key _ fun y ↦ ?_⟩
      simp only [hℓ, zero_mul, add_zero, F.chain_zero]
      exact mul_le_mul_of_nonpos_left (s.rk_strictMono.monotone bot_le) ha.le
  · -- `b > 0`: the function is a positive multiple of a weight of `s`.
    obtain ⟨k, hk⟩ := F.exists_chain_weight_max (-a / b)
    have hw : ∀ y, ℓ y = b * s.weight (-a / b) y := fun y ↦ by
      have hb0 : b ≠ 0 := hb.ne'
      simp only [hℓ, weight]
      field_simp
      ring
    refine Or.inl ⟨k, key _ fun y ↦ ?_⟩
    rw [hw, hw]
    exact mul_le_mul_of_nonneg_left (hk y) hb.le

omit [BoundedOrder L] in
/-- **An exposed point of the hull is a point.** If `p` lies in the convex hull of the points
`(rk y, deg y)` and is the only point of the hull where `a p.1 + b p.2` is maximal, then `p` is
the point of some `x : L`. -/
theorem mem_range_of_exposed_convexHull (a b : K) {p : K × K}
    (hp : p ∈ convexHull K (Set.range fun y : L ↦ (s.rk y, s.deg y)))
    (hexp : ∀ q ∈ convexHull K (Set.range fun y : L ↦ (s.rk y, s.deg y)),
      a * q.1 + b * q.2 ≤ a * p.1 + b * p.2 ∧ (a * q.1 + b * q.2 = a * p.1 + b * p.2 → q = p)) :
    p ∈ Set.range fun y : L ↦ (s.rk y, s.deg y) := by
  by_contra hnot
  have hsub : (Set.range fun y : L ↦ (s.rk y, s.deg y)) ⊆
      {q : K × K | a * q.1 + b * q.2 < a * p.1 + b * p.2} := by
    rintro q hq
    have h := hexp q (subset_convexHull K _ hq)
    refine lt_of_le_of_ne h.1 fun he ↦ hnot ?_
    rw [← h.2 he]
    exact hq
  have hconv : Convex K {q : K × K | a * q.1 + b * q.2 < a * p.1 + b * p.2} :=
    convex_halfSpace_lt ⟨fun q r ↦ by simp only [Prod.fst_add, Prod.snd_add]; ring,
      fun c q ↦ by simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring⟩ _
  exact lt_irrefl _ (convexHull_min hsub hconv hp)

/-- **The vertices of the HN polygon.** Let `F` and `F'` be HN filtrations of `s` and of `s.neg`.
Every exposed point `p` of the convex hull of the points `(rk y, deg y)` is the point of a prefix
of `F` or of `F'`, and that prefix is the only element of `L` with point `p`. -/
theorem exists_chain_of_exposed_convexHull (F : s.HNFiltration) (F' : s.neg.HNFiltration)
    (a b : K) {p : K × K}
    (hp : p ∈ convexHull K (Set.range fun y : L ↦ (s.rk y, s.deg y)))
    (hexp : ∀ q ∈ convexHull K (Set.range fun y : L ↦ (s.rk y, s.deg y)),
      a * q.1 + b * q.2 ≤ a * p.1 + b * p.2 ∧ (a * q.1 + b * q.2 = a * p.1 + b * p.2 → q = p)) :
    (∃ k, (s.rk (F.chain k), s.deg (F.chain k)) = p ∧
        ∀ y : L, (s.rk y, s.deg y) = p → y = F.chain k) ∨
      ∃ k, (s.rk (F'.chain k), s.deg (F'.chain k)) = p ∧
        ∀ y : L, (s.rk y, s.deg y) = p → y = F'.chain k := by
  obtain ⟨x, rfl⟩ := mem_range_of_exposed_convexHull a b hp hexp
  have hpts : ∀ y : L, (s.rk y, s.deg y) ∈ convexHull K (Set.range fun y : L ↦ (s.rk y, s.deg y)) :=
    fun y ↦ subset_convexHull K _ ⟨y, rfl⟩
  rcases exists_chain_of_exposed F F' a b x (fun y ↦ (hexp _ (hpts y)).1)
      (fun y hy ↦ Prod.ext_iff.1 ((hexp _ (hpts y)).2 hy)) with ⟨k, h₁, h₂⟩ | ⟨k, h₁, h₂⟩
  · refine Or.inl ⟨k, Prod.ext h₁ h₂, fun y hy ↦ ?_⟩
    obtain ⟨hy₁, hy₂⟩ := Prod.ext_iff.1 hy
    exact F.eq_chain_of_rk_eq_of_deg_eq k (hy₁.trans h₁.symm) (hy₂.trans h₂.symm)
  · refine Or.inr ⟨k, Prod.ext h₁ h₂, fun y hy ↦ ?_⟩
    obtain ⟨hy₁, hy₂⟩ := Prod.ext_iff.1 hy
    simp only at hy₁ hy₂
    refine F'.eq_chain_of_rk_eq_of_deg_eq k (hy₁.trans h₁.symm) ?_
    change -s.deg y = -s.deg (F'.chain k)
    rw [hy₂, h₂]

end Order.SlopeFunction
