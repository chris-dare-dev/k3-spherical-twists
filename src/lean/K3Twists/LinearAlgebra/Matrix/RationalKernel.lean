/-
Copyright (c) 2026 Chris Dare. All rights reserved.
Released under the MIT license.
-/
import Mathlib.LinearAlgebra.LinearIndependent.BaseChange
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Topology.Algebra.Order.Archimedean

/-!
# Rational points of a kernel, and integral forms with given signs

The real kernel of a rational matrix is spanned by its rational kernel: the rank of a rational
matrix does not change when it is read over `ℝ`, so the rational kernel, whose vectors stay
linearly independent over `ℝ`, has the dimension of the real one. Its rational points are therefore
dense.

The consequence used for semistable modules: for finitely many integral vectors `s` and a real form
`λ`, there is an integral form `μ` with `sign ⟪s, μ⟫ = sign ⟪s, λ⟫` for each of them. The forms with
the same signs as `λ` make up a relatively open subset of a subspace cut out by integral equations,
and it contains `λ`.

## Main results

* `Matrix.rank_le_rank_map_ratCast`: reading a rational matrix over `ℝ` does not lower its rank.
* `Matrix.exists_rat_mulVec_eq_zero_mem`: every open set meeting the real kernel of a rational
  matrix meets it in a rational point.
* `exists_int_sign_eq`: an integral form with the signs of a real one on finitely many integral
  vectors.

## Tags

rational points, kernel, rank, integral form, King stability
-/

noncomputable section

open Matrix Module Submodule

namespace Matrix

variable {m ι : Type*} [Fintype m] [Fintype ι]

/-- **Reading a rational matrix over `ℝ` does not lower its rank**: rows independent over `ℚ` stay
independent over `ℝ`. -/
theorem rank_le_rank_map_ratCast (M : Matrix m ι ℚ) :
    M.rank ≤ (M.map ((↑) : ℚ → ℝ)).rank := by
  classical
  rw [rank_eq_finrank_span_row, rank_eq_finrank_span_row]
  obtain ⟨t, ht, hspan, hind⟩ := exists_linearIndependent ℚ (Set.range M.row)
  have : Fintype t := ((Set.finite_range M.row).subset ht).fintype
  have hQ : finrank ℚ (span ℚ (Set.range M.row)) = Fintype.card t := by
    rw [← hspan, ← finrank_span_eq_card hind, Subtype.range_coe]
  have hR : LinearIndependent ℝ (fun x : t => algebraMap ℚ ℝ ∘ (x : ι → ℚ)) :=
    linearIndependent_algebraMap_comp_iff.2 hind
  have hle : span ℝ (Set.range fun x : t => algebraMap ℚ ℝ ∘ (x : ι → ℚ)) ≤
      span ℝ (Set.range (M.map ((↑) : ℚ → ℝ)).row) := by
    refine span_le.2 ?_
    rintro _ ⟨⟨x, hx⟩, rfl⟩
    obtain ⟨i, rfl⟩ := ht hx
    exact subset_span ⟨i, by ext j; simp [Matrix.row]⟩
  rw [hQ, ← finrank_span_eq_card hR]
  exact Submodule.finrank_mono hle

/-- The real kernel of a rational matrix is spanned by the images of a basis of its rational
kernel. -/
theorem span_ratCast_basis_eq_ker (M : Matrix m ι ℚ) :
    span ℝ (Set.range fun j => algebraMap ℚ ℝ ∘
      ((finBasis ℚ (LinearMap.ker M.mulVecLin) j : LinearMap.ker M.mulVecLin) : ι → ℚ)) =
      LinearMap.ker (M.map ((↑) : ℚ → ℝ)).mulVecLin := by
  set K := LinearMap.ker M.mulVecLin
  set b := finBasis ℚ K
  have hind : LinearIndependent ℝ fun j => algebraMap ℚ ℝ ∘ ((b j : K) : ι → ℚ) :=
    linearIndependent_algebraMap_comp_iff.2 (b.linearIndependent.map' K.subtype K.ker_subtype)
  have hker : ∀ j, algebraMap ℚ ℝ ∘ ((b j : K) : ι → ℚ) ∈
      LinearMap.ker (M.map ((↑) : ℚ → ℝ)).mulVecLin := fun j => by
    have h0 : M *ᵥ ((b j : K) : ι → ℚ) = 0 := (b j).property
    rw [LinearMap.mem_ker, mulVecLin_apply]
    ext i
    have := RingHom.map_mulVec (Rat.castHom ℝ) M ((b j : K) : ι → ℚ) i
    rw [h0] at this
    have e : (⇑(algebraMap ℚ ℝ)) = ((↑) : ℚ → ℝ) := funext fun q => eq_ratCast _ q
    rw [e]
    simpa using this.symm
  refine Submodule.eq_of_le_of_finrank_le (span_le.2 ?_) ?_
  · rintro _ ⟨j, rfl⟩
    exact hker j
  · rw [finrank_span_eq_card hind, Fintype.card_fin]
    have h₁ := LinearMap.finrank_range_add_finrank_ker (M.map ((↑) : ℚ → ℝ)).mulVecLin
    have h₂ := LinearMap.finrank_range_add_finrank_ker M.mulVecLin
    have h₃ := M.rank_le_rank_map_ratCast
    simp only [Matrix.rank, Module.finrank_pi] at h₁ h₂ h₃
    have hK : finrank ℚ K = finrank ℚ (LinearMap.ker M.mulVecLin) := rfl
    omega

/-- **Rational points are dense in the real kernel of a rational matrix**: an open set which meets
the real kernel meets it in a rational point. -/
theorem exists_rat_mulVec_eq_zero_mem (M : Matrix m ι ℚ) {x : ι → ℝ}
    (hx : M.map ((↑) : ℚ → ℝ) *ᵥ x = 0) {U : Set (ι → ℝ)} (hU : IsOpen U) (hxU : x ∈ U) :
    ∃ q : ι → ℚ, M *ᵥ q = 0 ∧ (fun i => (q i : ℝ)) ∈ U := by
  set K := LinearMap.ker M.mulVecLin
  set b := finBasis ℚ K
  set w : Fin (finrank ℚ K) → ι → ℝ := fun j => algebraMap ℚ ℝ ∘ ((b j : K) : ι → ℚ)
  have hxK : x ∈ span ℝ (Set.range w) := by
    rw [span_ratCast_basis_eq_ker]
    simpa [LinearMap.mem_ker] using hx
  obtain ⟨c, hc⟩ := (mem_span_range_iff_exists_fun ℝ).1 hxK
  set L : (Fin (finrank ℚ K) → ℝ) → ι → ℝ := fun c => ∑ j, c j • w j
  have hL : Continuous L := by fun_prop
  have hdense : DenseRange (Pi.map fun _ : Fin (finrank ℚ K) => ((↑) : ℚ → ℝ)) :=
    DenseRange.piMap fun _ => Rat.denseRange_cast
  obtain ⟨r, hr⟩ := hdense.exists_mem_open (hU.preimage hL) ⟨c, by simpa [L, hc] using hxU⟩
  refine ⟨∑ j, r j • ((b j : K) : ι → ℚ), ?_, ?_⟩
  · have : ∑ j, r j • ((b j : K) : ι → ℚ) ∈ K := K.sum_mem fun j _ => K.smul_mem _ (b j).property
    exact LinearMap.mem_ker.1 this
  · have e : (fun i => ((∑ j, r j • ((b j : K) : ι → ℚ)) i : ℝ)) =
        L (Pi.map (fun _ => ((↑) : ℚ → ℝ)) r) := by
      ext i
      simp [L, w, Finset.sum_apply]
    rw [e]
    exact hr

end Matrix

/-- **An integral form with the signs of a real form.** For finitely many integral vectors `s ∈ S`
and a real form `λ`, there is an integral form `μ` with `sign ⟪s, μ⟫ = sign ⟪s, λ⟫` for every
`s ∈ S`. -/
theorem exists_int_sign_eq {ι : Type*} [Fintype ι] [DecidableEq ι] (S : Finset (ι → ℤ))
    (lam : ι → ℝ) :
    ∃ μ : ι → ℤ, ∀ s ∈ S,
      SignType.sign (∑ i, (s i : ℝ) * μ i) = SignType.sign (∑ i, (s i : ℝ) * lam i) := by
  classical
  set dot : (ι → ℤ) → (ι → ℝ) → ℝ := fun s y => ∑ i, (s i : ℝ) * y i with hdot
  have hcont : ∀ s, Continuous (dot s) := fun s => by fun_prop
  -- the vectors on which `λ` vanishes, as the rows of a rational matrix
  let M : Matrix {s : S // dot s lam = 0} ι ℚ := fun s i => (s.1.1 i : ℚ)
  have hMx : M.map ((↑) : ℚ → ℝ) *ᵥ lam = 0 := by
    ext s
    change ∑ i, (((s.1.1 i : ℚ)) : ℝ) * lam i = 0
    simpa [dot] using s.2
  -- the forms with the strict signs of `λ`
  set U : Set (ι → ℝ) := ⋂ s ∈ S, ({y | 0 < dot s lam → 0 < dot s y} ∩
    {y | dot s lam < 0 → dot s y < 0})
  have hU : IsOpen U := by
    refine isOpen_biInter_finset fun s _ => IsOpen.inter ?_ ?_
    · by_cases h : 0 < dot s lam
      · simpa [h] using isOpen_lt continuous_const (hcont s)
      · simp [h]
    · by_cases h : dot s lam < 0
      · simpa [h] using isOpen_lt (hcont s) continuous_const
      · simp [h]
  have hlamU : lam ∈ U := by
    simp only [U, Set.mem_iInter, Set.mem_inter_iff, Set.mem_ofPred_eq]
    exact fun s _ => ⟨id, id⟩
  obtain ⟨q, hq0, hqU⟩ := M.exists_rat_mulVec_eq_zero_mem hMx hU hlamU
  -- clear the denominators of `q`
  set D : ℤ := ∏ i, ((q i).den : ℤ)
  have hD : (0 : ℝ) < D := by
    simp only [D, Int.cast_prod, Int.cast_natCast]
    exact Finset.prod_pos fun i _ => by exact_mod_cast (q i).den_pos
  let μ : ι → ℤ := fun i => (q i).num * ∏ j ∈ Finset.univ.erase i, ((q j).den : ℤ)
  have hμ : ∀ i, (μ i : ℝ) = D * q i := fun i => by
    have h1 : ((q i).num : ℚ) = q i * (q i).den := (Rat.mul_den_eq_num (q i)).symm
    have h2 : (D : ℚ) = (q i).den * ∏ j ∈ Finset.univ.erase i, ((q j).den : ℚ) := by
      simp only [D, Int.cast_prod, Int.cast_natCast]
      exact (Finset.mul_prod_erase _ _ (Finset.mem_univ i)).symm
    have : (μ i : ℚ) = D * q i := by
      simp only [μ, Int.cast_mul, Int.cast_prod, Int.cast_natCast, h1, h2]
      ring
    exact_mod_cast congrArg ((↑) : ℚ → ℝ) this
  have hdotμ : ∀ s, dot s (fun i => (μ i : ℝ)) = D * dot s (fun i => (q i : ℝ)) := fun s => by
    simp only [dot, hμ, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  refine ⟨μ, fun s hs => ?_⟩
  change SignType.sign (dot s fun i => (μ i : ℝ)) = SignType.sign (dot s lam)
  rw [hdotμ, sign_mul, sign_pos hD, one_mul]
  rcases lt_trichotomy (dot s lam) 0 with h | h | h
  · have := ((Set.mem_iInter₂.1 hqU s hs).2 h)
    rw [sign_neg this, sign_neg h]
  · have hz : dot s (fun i => (q i : ℝ)) = 0 := by
      have := congrFun hq0 ⟨⟨s, hs⟩, h⟩
      simp only [M, Matrix.mulVec, dotProduct, Pi.zero_apply] at this
      simp only [dot]
      exact_mod_cast this
    rw [hz, h]
  · have := ((Set.mem_iInter₂.1 hqU s hs).1 h)
    rw [sign_pos this, sign_pos h]
