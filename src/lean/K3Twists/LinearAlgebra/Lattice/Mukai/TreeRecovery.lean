/-
Copyright (c) 2026 Chris Dare. All rights reserved.
Released under the MIT license.
-/
import Mathlib.Analysis.Complex.Basic
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.LinearAlgebra.Span.Basic

/-!
# The differentials of the moduli along a tree

Let `V` be a real vector space spanned by a family `a : ι → V`, and let `Z : V →ₗ[ℝ] ℂ` be a
charge. The differential at `Z` of `W ↦ |W(x)|`, in the direction `W`, is
`Re(conj Z(x) · W(x)) / |Z(x)|`. Join the indices by a connected graph `G`, and to each edge
`{i, j}` attach a real number `c_{ij} ≠ 0` such that `Z(a_i)` and `Z(a_j)` are independent over `ℝ`.

**Theorem** (`exists_eq_smul_I_of_re_conj_mul_eq_zero`). If `W` lies in the kernel of the
differentials of `W ↦ |W(a_i)|` for every vertex and of `W ↦ |W(a_j + c_{ij} a_i)|` for every
edge, then `W = t i Z` for a real `t`: the common kernel is the line `ℝ · iZ` of the rotations.

So along a tree on `n` vertices the `2n - 1` moduli `|Z(a_i)|`, `|Z(a_j + c_{ij} a_i)|` have
differentials with common kernel `ℝ · iZ`, and their ratios have independent differentials
modulo the action of `ℂ`.

## Proof

`Re(conj z · w) = 0` with `z ≠ 0` says `w = i t z` with `t` real, so `W(a_i) = i t_i Z(a_i)`.
On an edge, `Re(conj Z(a_j + c a_i) · W(a_j + c a_i)) = -c (t_j - t_i) Im(conj Z(a_i) Z(a_j))`,
which vanishes only if `t_i = t_j`. A connected graph makes all `t_i` equal, and the family spans.
-/

open ComplexConjugate

namespace Mukai

/-- `Re(conj z · w) = 0` with `z ≠ 0` says `w = i t z` with `t = Im(w / z)`. -/
theorem eq_I_mul_of_re_conj_mul_eq_zero {z w : ℂ} (hz : z ≠ 0) (h : (conj z * w).re = 0) :
    w = ((w / z).im : ℂ) * Complex.I * z := by
  have hn : Complex.normSq z ≠ 0 := (Complex.normSq_pos.2 hz).ne'
  apply Complex.ext
  · simp only [Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.div_im, Complex.conj_re, Complex.conj_im] at h ⊢
    field_simp
    rw [Complex.normSq_apply]
    linear_combination z.re * h
  · simp only [Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.div_im, Complex.conj_re, Complex.conj_im] at h ⊢
    field_simp
    rw [Complex.normSq_apply]
    linear_combination z.im * h

variable {ι V : Type*} [AddCommGroup V] [Module ℝ V]

/-- **The common kernel of the differentials of the moduli along a connected graph is `ℝ · iZ`.**
-/
theorem exists_eq_smul_I_of_re_conj_mul_eq_zero {a : ι → V}
    (ha : Submodule.span ℝ (Set.range a) = ⊤) (G : SimpleGraph ι) (hG : G.Connected)
    (c : ι → ι → ℝ) (Z W : V →ₗ[ℝ] ℂ) (hZ : ∀ i, Z (a i) ≠ 0)
    (hc : ∀ i j, G.Adj i j → c i j ≠ 0)
    (hind : ∀ i j, G.Adj i j → (conj (Z (a i)) * Z (a j)).im ≠ 0)
    (hv : ∀ i, (conj (Z (a i)) * W (a i)).re = 0)
    (he : ∀ i j, G.Adj i j →
      (conj (Z (a j + c i j • a i)) * W (a j + c i j • a i)).re = 0) :
    ∃ t : ℝ, ∀ v, W v = (t : ℂ) * Complex.I * Z v := by
  set t : ι → ℝ := fun i => (W (a i) / Z (a i)).im
  have hW : ∀ i, W (a i) = (t i : ℂ) * Complex.I * Z (a i) := fun i =>
    eq_I_mul_of_re_conj_mul_eq_zero (hZ i) (hv i)
  -- `t` is constant along edges.
  have hedge : ∀ i j, G.Adj i j → t i = t j := by
    intro i j hij
    have h := he i j hij
    rw [W.map_add, W.map_smul, Z.map_add, Z.map_smul, hW i, hW j] at h
    have hcz := hind i j hij
    set zi := Z (a i)
    set zj := Z (a j)
    have key : c i j * (t j - t i) * (conj zi * zj).im = 0 := by
      simp only [Complex.real_smul, map_add, map_mul, Complex.conj_ofReal, Complex.add_re,
        Complex.mul_re, Complex.mul_im, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im, Complex.conj_re, Complex.conj_im] at h ⊢
      linear_combination (-1 : ℝ) * h
    rcases mul_eq_zero.1 key with h' | h'
    · rcases mul_eq_zero.1 h' with h'' | h''
      · exact absurd h'' (hc i j hij)
      · linarith
    · exact absurd h' hcz
  -- `t` is constant on the connected graph.
  obtain ⟨i₀⟩ := hG.nonempty
  have hconst : ∀ j, t j = t i₀ := by
    intro j
    obtain ⟨p⟩ := hG.preconnected i₀ j
    induction p with
    | nil => rfl
    | cons hadj _ ih => exact (ih).trans (hedge _ _ hadj).symm
  refine ⟨t i₀, fun v => ?_⟩
  have hv' : v ∈ Submodule.span ℝ (Set.range a) := ha ▸ Submodule.mem_top
  induction hv' using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨i, rfl⟩ := hx
    rw [hW i, hconst i]
  | zero => simp
  | add x y _ _ hx hy => rw [map_add, map_add, hx, hy]; ring
  | smul r x _ hx => rw [map_smul, map_smul, hx, Complex.real_smul, Complex.real_smul]; ring

end Mukai
