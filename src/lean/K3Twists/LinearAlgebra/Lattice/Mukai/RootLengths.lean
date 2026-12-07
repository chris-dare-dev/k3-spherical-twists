/-
Copyright (c) 2026 Chris Dare. All rights reserved.
Released under the MIT license.
-/
import K3Twists.Analysis.Complex.QuadraticModulus
import K3Twists.LinearAlgebra.Lattice.Mukai.NullDirections

/-!
# The moduli of a charge on the roots are not commensurable at a root hyperplane

Let `N` be an even lattice with a class `u` of nonzero square, `f : N →+ E` a real model whose
image spans `E`, and suppose the real Mukai form of `E` is symmetric, nondegenerate and has no
positive-definite subspace of dimension three (signature `(2, ρ)`). Let `Z` be the charge
`v ↦ ⟪Ω₁, v⟫ + i ⟪Ω₂, v⟫` of a positive plane `⟨Ω₁, Ω₂⟩` (`realCharge`), and suppose
`Z(δ) = 0` for an integral root `δ`.

**Theorem** (`not_exists_forall_norm_realCharge_mem_zmultiples`). There is no `c > 0` such that
`|Z(b)|` is an integer multiple of `c` for every integral root `b`.

## Proof

1. There is an integral null class `e` with `k = ⟪δ, e⟫ ≠ 0` and an integral `w₀ ⊥ e` with
   `⟪w₀, w₀⟫ ≠ 0`: `e = (0, 0, 1)`, `w₀ = (0, u, 0)` if `δ` has nonzero rank, and
   `e = (1, B, B²/2)`, `w₀ = (0, u, b(u, B))` otherwise. Since the kernel of `Z` is negative
   definite (`negDef_ker_realCharge`), `Z(e) ≠ 0`.
2. For an integral `w ⊥ e` with `⟪w, w⟫ = 2g ≠ 0` the classes
   `r_t = δ + t (k w - ⟪δ, w⟫ e) - t² g k e` are roots (`apply_eichlerRoot`), and
   `Z(r_t) = t β - t² γ` with `β = k Z(w) - ⟪δ, w⟫ Z(e)`, `γ = g k Z(e) ≠ 0`. If all `|Z(r_t)|`
   lie in `cℤ`, the polynomial modulus lemma (`Polynomial.exists_mul_map_conj_eq_sq`) and its
   quadratic case force `β / γ` to be real (`im_div_eq_zero_of_forall_mem_zmultiples`): `Z(w)`
   lies on the real line through `Z(e)`.
3. This extends to every integral `w ⊥ e` (add a multiple of `w₀` to make the square nonzero),
   then to every integral `v` (apply it to `k v - ⟪v, e⟫ δ ⊥ e`, using `Z(δ) = 0`), then to all
   of the real Mukai lattice, which the integral classes span. So the real-linear functional
   `v ↦ Im(conj Z(e) · Z(v)) = ⟪Ω, v⟫`, `Ω = -Im Z(e) Ω₁ + Re Z(e) Ω₂`, vanishes; but
   `⟪Ω, Ω⟫ > 0`.

The argument replaces the second differences of `t ↦ |Z(r_t)|` by the polynomial modulus lemma.
-/

open Polynomial Filter ComplexConjugate

namespace Mukai

/-! ### The polynomial step -/

/-- If `|nβ - n²γ| ∈ cℤ` for every natural `n`, with `γ ≠ 0` and `c > 0`, then `β / γ` is real. -/
theorem im_div_eq_zero_of_forall_mem_zmultiples {β γ : ℂ} (hγ : γ ≠ 0) {c : ℝ} (hc : 0 < c)
    (h : ∀ n : ℕ, ‖(n : ℂ) * β - (n : ℂ) ^ 2 * γ‖ ∈ AddSubgroup.zmultiples c) :
    (β / γ).im = 0 := by
  set P : ℂ[X] := C β * X - C γ * X ^ 2
  have hP : ∀ n : ℕ, P.eval (n : ℂ) = (n : ℂ) * β - (n : ℂ) ^ 2 * γ := fun n => by
    simp [P]; ring
  obtain ⟨q, hq⟩ := Polynomial.exists_mul_map_conj_eq_sq hc
    (Eventually.of_forall fun n => by rw [hP]; exact h n)
  set u : ℂ := -(β / γ)
  set Q : ℂ[X] := X ^ 2 + C u * X + C 0
  have hPQ : P = C (-γ) * Q := by
    simp only [P, Q, u, C_0, add_zero, mul_add, ← mul_assoc, ← C_mul]
    rw [show -γ * -(β / γ) = β by field_simp]
    simp only [C_neg, neg_mul]
    ring
  have hnorm : (-γ) * conj (-γ) = ((‖γ‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_neg]
  have hQ : Q * Q.map (starRingEnd ℂ) =
      ((C (‖γ‖⁻¹) * q).map Complex.ofRealHom) ^ 2 := by
    have hγ' : (‖γ‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.2 hγ
    have h1 : C (((‖γ‖ ^ 2 : ℝ) : ℂ)) * (Q * Q.map (starRingEnd ℂ)) =
        (q.map Complex.ofRealHom) ^ 2 := by
      rw [← hq, hPQ, Polynomial.map_mul, map_C, ← hnorm, C_mul]; ring
    rw [Polynomial.map_mul, map_C, mul_pow, ← h1, ← mul_assoc, ← C_pow, ← C_mul]
    simp only [Complex.ofRealHom_eq_coe, Complex.ofReal_inv, Complex.ofReal_pow]
    rw [inv_pow, inv_mul_cancel₀ (pow_ne_zero 2 hγ'), C_1, one_mul]
  rcases im_eq_zero_or_eq_sq_of_mul_map_conj_eq_sq hQ with h | h
  · have : (-(β / γ)).im = 0 := h.1
    simpa using this
  · have h0 := congrArg (fun p : ℂ[X] => p.coeff 0) h
    simp only [coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C, add_pow_two] at h0
    simp only [← C_pow, coeff_C] at h0
    norm_num at h0
    have : u = 0 := by
      have : (u / 2) ^ 2 = 0 := by simpa [eq_comm] using h0
      have := pow_eq_zero_iff (n := 2) (by norm_num) |>.1 this
      simpa using this
    have : β / γ = 0 := by simpa [u] using this
    rw [this, Complex.zero_im]

/-! ### The theorem -/

variable {N E : Type*} [AddCommGroup N] [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {b : N →ₗ[ℤ] N →ₗ[ℤ] ℤ} {bE : LinearMap.BilinForm ℝ E} {f : N →+ E}

/-- `Im(conj z · w) = Re z Im w - Im z Re w`. -/
theorem im_conj_mul (z w : ℂ) : (conj z * w).im = z.re * w.im - z.im * w.re := by
  simp [Complex.mul_im]; ring

/-- The core of the theorem, given the classes `e` and `w₀` of the first step. -/
theorem not_forall_mem_zmultiples_of_null (hb : ∀ x y, b x y = b y x)
    (heven : ∀ x, Even (b x x))
    (hspan : Submodule.span ℝ (Set.range f) = ⊤) {Ω₁ Ω₂ : MukaiLattice ℝ E}
    (hΩ : ∀ a a' : ℝ, (a ≠ 0 ∨ a' ≠ 0) → 0 < selfPairing bE (a • Ω₁ + a' • Ω₂))
    {δ e w₀ : MukaiLattice ℤ N} {g₀ : ℤ} (hδ : IsSpherical b δ)
    (hZδ : realCharge bE Ω₁ Ω₂ (realModel f δ) = 0) (he : selfPairing b e = 0)
    (hk : pairing b δ e ≠ 0) (hw₀e : pairing b w₀ e = 0) (hw₀ : pairing b w₀ w₀ = 2 * g₀)
    (hg₀ : g₀ ≠ 0) (hZe : realCharge bE Ω₁ Ω₂ (realModel f e) ≠ 0) {c : ℝ} (hc : 0 < c)
    (hmem : ∀ v, IsSpherical b v →
      ‖realCharge bE Ω₁ Ω₂ (realModel f v)‖ ∈ AddSubgroup.zmultiples c) : False := by
  set Zc := realCharge bE Ω₁ Ω₂
  let Z : MukaiLattice ℤ N →+ ℂ := Zc.toAddMonoidHom.comp (realModel f)
  have hZ : ∀ v, Z v = Zc (realModel f v) := fun _ => rfl
  set k := pairing b δ e
  set ze := Z e
  have hB : ∀ x y, mukaiForm b x y = mukaiForm b y x := mukaiForm_comm b hb
  have hsymm : ∀ x y, pairing b x y = pairing b y x := pairing_comm b hb
  -- Step 2: integral `w ⊥ e` of nonzero square.
  have key : ∀ (w : MukaiLattice ℤ N) (g : ℤ), pairing b w e = 0 → pairing b w w = 2 * g →
      g ≠ 0 → (conj ze * Z w).im = 0 := by
    intro w g hwe hw hg
    set β : ℂ := (k : ℂ) * Z w - ((pairing b δ w : ℤ) : ℂ) * ze
    set γ : ℂ := ((g * k : ℤ) : ℂ) * ze
    have hγ : γ ≠ 0 := mul_ne_zero (by exact_mod_cast mul_ne_zero hg hk) hZe
    have hroot : ∀ n : ℕ, IsSpherical b (eichlerRoot (mukaiForm b) g δ e w (n : ℤ)) := by
      intro n
      have := apply_eichlerRoot (mukaiForm b) hB (a := δ) (g := g) he hwe hw (n : ℤ)
      rw [IsSpherical, selfPairing]
      simpa [mukaiForm_apply] using this.trans hδ
    have hval : ∀ n : ℕ, Z (eichlerRoot (mukaiForm b) g δ e w (n : ℤ)) =
        (n : ℂ) * β - (n : ℂ) ^ 2 * γ := by
      intro n
      have hZδ' : Z δ = 0 := hZδ
      simp only [eichlerRoot, map_add, map_zsmul, map_sub, hZδ', zero_add, mukaiForm_apply,
        zsmul_eq_mul, β, γ, ze]
      push_cast
      ring
    have hx := im_div_eq_zero_of_forall_mem_zmultiples hγ hc fun n => by
      rw [← hval n]; exact hmem _ (hroot n)
    rw [Complex.div_im] at hx
    have hns : Complex.normSq γ ≠ 0 := Complex.normSq_pos.2 hγ |>.ne'
    have hx' : β.im * γ.re - β.re * γ.im = 0 := by
      field_simp at hx; linarith
    have hgk : ((g * k : ℤ) : ℝ) ≠ 0 := by exact_mod_cast mul_ne_zero hg hk
    have hkR : (k : ℝ) ≠ 0 := by exact_mod_cast hk
    rw [im_conj_mul]
    have : ((g * k : ℤ) : ℝ) * (k : ℝ) * (ze.re * (Z w).im - ze.im * (Z w).re) = 0 := by
      simp only [β, γ, Complex.mul_im, Complex.mul_re, Complex.sub_im, Complex.sub_re,
        Complex.intCast_re, Complex.intCast_im, zero_mul, sub_zero, add_zero] at hx'
      linear_combination hx'
    rcases mul_eq_zero.1 this with h | h
    · exact absurd h (mul_ne_zero hgk hkR)
    · exact h
  -- Step 3: every integral `w ⊥ e`.
  have hall : ∀ w : MukaiLattice ℤ N, pairing b w e = 0 → (conj ze * Z w).im = 0 := by
    intro w hwe
    have hS : ∀ j : ℤ, pairing b (w + j • w₀) (w + j • w₀) =
        pairing b w w + 2 * j * pairing b w w₀ + j ^ 2 * (2 * g₀) := by
      intro j
      simp only [pairing_add_left, pairing_add_right, pairing_smul_left, pairing_smul_right, hw₀]
      rw [hsymm w₀ w]; ring
    -- one of `j = 1, 2, 3` makes the square nonzero: the second difference is `4 g₀ ≠ 0`
    obtain ⟨j, hj⟩ : ∃ j : ℤ, pairing b (w + j • w₀) (w + j • w₀) ≠ 0 := by
      by_contra hcon
      push Not at hcon
      have h1 := hcon 1; have h2 := hcon 2; have h3 := hcon 3
      rw [hS] at h1 h2 h3
      exact hg₀ (by linarith)
    obtain ⟨g, hg⟩ := even_selfPairing b heven (w + j • w₀)
    have hg' : pairing b (w + j • w₀) (w + j • w₀) = 2 * g := by
      rw [← selfPairing, hg]; ring
    have hg0 : g ≠ 0 := by rintro rfl; exact hj (by rw [hg']; ring)
    have h1 := key (w + j • w₀) g (by
      rw [pairing_add_left, pairing_smul_left, hwe, hw₀e]; ring) hg' hg0
    have h2 := key w₀ g₀ hw₀e hw₀ hg₀
    rw [map_add, map_zsmul, mul_add, Complex.add_im, zsmul_eq_mul, mul_left_comm] at h1
    rw [Complex.mul_im (j : ℂ), h2] at h1
    simpa using h1
  -- Step 4: every integral class.
  have hint : ∀ v : MukaiLattice ℤ N, (conj ze * Z v).im = 0 := by
    intro v
    have h := hall (k • v - pairing b v e • δ) (by
      rw [pairing_sub_left, pairing_smul_left, pairing_smul_left]; simp only [k]
      ring)
    have hZδ' : Z δ = 0 := hZδ
    rw [map_sub, map_zsmul, map_zsmul, hZδ', smul_zero, sub_zero, zsmul_eq_mul, mul_left_comm,
      Complex.mul_im] at h
    simp only [Complex.intCast_re, Complex.intCast_im, zero_mul, add_zero] at h
    rcases mul_eq_zero.1 h with h | h
    · exact absurd (by exact_mod_cast h) hk
    · exact h
  -- Step 5: the functional `⟪Ω, -⟫` vanishes on the integral classes, hence everywhere.
  set a : ℝ := -ze.im
  set a' : ℝ := ze.re
  set Ω : MukaiLattice ℝ E := a • Ω₁ + a' • Ω₂
  let φ : MukaiLattice ℝ E →ₗ[ℝ] ℝ := (mukaiForm bE) Ω
  have hφ : ∀ v, φ v = (conj ze * Zc v).im := by
    intro v
    simp only [φ, Ω, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
      mukaiForm_apply, im_conj_mul, Zc, re_realCharge, im_realCharge, a, a']
    ring
  have hφ0 : ∀ v : MukaiLattice ℤ N, φ (realModel f v) = 0 := fun v => by
    rw [hφ]; exact hint v
  have hmid : φ ∘ₗ (LinearMap.inr ℝ ℝ (E × ℝ) ∘ₗ LinearMap.inl ℝ E ℝ) = 0 := by
    refine LinearMap.ext_on_range hspan fun x => ?_
    have := hφ0 (0, x, 0)
    simpa [realModel] using this
  have hall' : ∀ v, φ v = 0 := by
    rintro ⟨r, y, s⟩
    have hd : ((r, y, s) : MukaiLattice ℝ E) = r • realModel f (1, 0, 0) +
        (LinearMap.inr ℝ ℝ (E × ℝ) ∘ₗ LinearMap.inl ℝ E ℝ) y + s • realModel f (0, 0, 1) := by
      simp [realModel]
    rw [hd, map_add, map_add, map_smul, map_smul, hφ0, hφ0, ← LinearMap.comp_apply, hmid]
    simp
  have hpos := hΩ a a' (by
    by_contra h
    push Not at h
    have h1 : ze.re = 0 := h.2
    have h2 : ze.im = 0 := by linarith [h.1]
    exact hZe (Complex.ext h1 h2))
  have := hall' Ω
  simp only [φ, mukaiForm_apply] at this
  rw [selfPairing, this] at hpos
  exact lt_irrefl 0 hpos

variable [FiniteDimensional ℝ E]

/-- **The moduli of a charge on the roots are not all multiples of one number** at a point of a
root hyperplane: if `Z(δ) = 0` for an integral root `δ`, where `Z` is the charge of a positive
plane in a real Mukai lattice of signature `(2, ρ)`, there is no `c > 0` with `|Z(b)| ∈ cℤ` for
every integral root `b`. -/
theorem not_exists_forall_norm_realCharge_mem_zmultiples (hb : ∀ x y, b x y = b y x)
    (heven : ∀ x, Even (b x x)) (hf : ∀ x y, bE (f x) (f y) = b x y)
    (hspan : Submodule.span ℝ (Set.range f) = ⊤) {u : N} (hu : b u u ≠ 0)
    (hbE : ∀ x y, bE x y = bE y x) (hnd : ∀ x, (∀ y, bE x y = 0) → x = 0)
    (hsig : sigPos (mukaiForm bE).toQuadraticMap ≤ 2) {Ω₁ Ω₂ : MukaiLattice ℝ E}
    (hΩ : ∀ a a' : ℝ, (a ≠ 0 ∨ a' ≠ 0) → 0 < selfPairing bE (a • Ω₁ + a' • Ω₂))
    {δ : MukaiLattice ℤ N} (hδ : IsSpherical b δ)
    (hZδ : realCharge bE Ω₁ Ω₂ (realModel f δ) = 0) :
    ¬ ∃ c : ℝ, 0 < c ∧ ∀ v, IsSpherical b v →
      ‖realCharge bE Ω₁ Ω₂ (realModel f v)‖ ∈ AddSubgroup.zmultiples c := by
  rintro ⟨c, hc, hmem⟩
  obtain ⟨ku, hku⟩ := heven u
  have hku' : b u u = 2 * ku := by rw [hku]; ring
  have hku0 : ku ≠ 0 := by rintro rfl; simp [hku'] at hu
  -- `Z(e) ≠ 0` for an integral null class `e ≠ 0`.
  have hZe : ∀ e : MukaiLattice ℤ N, selfPairing b e = 0 → realModel f e ≠ 0 →
      realCharge bE Ω₁ Ω₂ (realModel f e) ≠ 0 := by
    intro e he he0 hZ
    have := negDef_ker_realCharge bE hbE hnd hsig hΩ hZ he0
    rw [selfPairing_realModel hf, he] at this
    exact lt_irrefl _ (by exact_mod_cast this)
  obtain ⟨r, D, s⟩ := δ
  have hδ' : b D D - 2 * r * s = -2 := by
    have := hδ; simp only [IsSpherical, selfPairing, pairing_mk] at this; linarith
  by_cases hr : r = 0
  · -- `e = (1, B, B²/2)`, `w₀ = (0, u, b(u, B))`, with `b(D, B) ≠ s`.
    subst hr
    obtain ⟨B, hB⟩ : ∃ B : N, b D B - s ≠ 0 := by
      by_cases hs : s = 0
      · exact ⟨D, by rw [hs]; linarith⟩
      · exact ⟨0, by simpa using hs⟩
    obtain ⟨kB, hkB⟩ := heven B
    have hkB' : b B B = 2 * kB := by rw [hkB]; ring
    refine not_forall_mem_zmultiples_of_null hb heven hspan hΩ (e := (1, B, kB))
      (w₀ := (0, u, b u B)) (g₀ := ku) hδ hZδ ?_ ?_ ?_ ?_ hku0 ?_ hc hmem
    · simp [selfPairing, hkB']; ring
    · simpa using hB
    · simp
    · simp [hku']
    · refine hZe _ (by simp [selfPairing, hkB']; ring) fun h => ?_
      simpa [realModel] using congrArg Prod.fst h
  · -- `e = (0, 0, 1)`, `w₀ = (0, u, 0)`.
    refine not_forall_mem_zmultiples_of_null hb heven hspan hΩ (e := (0, 0, 1))
      (w₀ := (0, u, 0)) (g₀ := ku) hδ hZδ ?_ ?_ ?_ ?_ hku0 ?_ hc hmem
    · simp [selfPairing]
    · simpa using hr
    · simp
    · simp [hku']
    · refine hZe _ (by simp [selfPairing]) fun h => ?_
      simpa [realModel] using congrArg (fun x => x.2.2) h

end Mukai
