/-
Copyright (c) 2026 Chris Dare. All rights reserved.
Released under the MIT license.
-/
import K3Twists.LinearAlgebra.BilinearForm.Gram
import DerivedAlgGeo.LinearAlgebra.Lattice.Arithmetic.TorsionFree
import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.Nondegenerate
import Mathlib.Basic.Real.Basic

/-!
# Orthogonal complements in a lattice, and the splitting of `κ^⊥`

## Nondegenerate sublattices

Let `L` be a lattice with a form `B` and `N` the span of a finite family `n` whose Gram matrix
`G` has `det G ≠ 0`. The adjugate gives, without passing to `ℚ`:

* `det_smul_mem_sup_orthogonal`: `det G • x ∈ N + N^⊥` for every `x`: `L ⊗ ℚ = N_ℚ ⊕ N^⊥_ℚ`;
* `inf_orthogonal_eq_bot`: `N ∩ N^⊥ = 0`;
* `orthogonal_orthogonal_eq`: if moreover `N` is saturated and `B` is symmetric and
  nondegenerate on `L`, then `N^⊥⊥ = N`.

## The splitting of `κ^⊥`

Let `L` map to a real space `V` by `ι`, with a real form restricting to `B`, and let `κ ∈ V`. Put
`N_κ = {x ∈ L : (κ, x) = 0}` (`kahlerN`) and `M_κ = N_κ^⊥` (`kahlerM`). For the mirror of a K3
surface, `L = H²(Y, ℤ)`, `κ` is a Kähler class, `N_κ` the lattice of Lagrangian classes and `M_κ`
Dolgachev's mirror lattice. When `N_κ` is spanned by a family with `det G ≠ 0`, the case of
signature `(2, ρ)`:

* `orthogonal_kahlerM`: `N_κ = M_κ^⊥`;
* `kahlerM_le`: `M_κ ≤ M'` for every saturated `M'` with nondegenerate Gram matrix whose real span
  contains `κ`;
* `apply_eq_self_of_mem_kahlerM`: an isometry of `L` whose real extension fixes the pairing with
  `κ` is the identity on `M_κ`;
* `sup_kahlerK_eq`, `inf_kahlerK_eq_bot`, `bilin_kahlerN_kahlerK`: **the orthogonal splitting
  `κ^⊥ = span_ℝ N_κ ⊕ K`** with `K = κ^⊥ ∩ span_ℝ M_κ`, and `κ ∈ span_ℝ M_κ`
  (`mem_span_kahlerM`), when `L` spans `V`;
* `eq_zero_of_smul_eq`: a vector of `κ^⊥` with nonzero `K`-part has no nonzero real multiple in
  the image of `L`, hence none in the image of `L ⊗ ℚ`.

The additivity of the signatures over the splitting is in
`LinearAlgebra/Lattice/Arithmetic/KahlerSignature.lean`, and the statements for saturated
sublattices with a degenerate form, by ranks over `ℚ`, in
`LinearAlgebra/Lattice/Arithmetic/RationalModel.lean`.
-/

open Matrix

namespace IntegralLattice

variable {L : Type*} [AddCommGroup L] (B : LinearMap.BilinForm ℤ L)

section Nondegenerate

variable {k : ℕ} (n : Fin k → L)

/-- `B(n_j, Σ aᵢ nᵢ) = (G a)_j`. -/
lemma apply_sum_smul (a : Fin k → ℤ) (j : Fin k) :
    B (n j) (∑ i, a i • n i) = (BilinearForm.gram B n *ᵥ a) j := by
  simp [Matrix.mulVec, dotProduct, BilinearForm.gram_apply, map_sum, mul_comm]

/-- A vector orthogonal to the generators is orthogonal to their span. -/
lemma mem_orthogonal_span_iff (z : L) :
    z ∈ B.orthogonal (Submodule.span ℤ (Set.range n)) ↔ ∀ j, B (n j) z = 0 := by
  constructor
  · intro h j
    exact h _ (Submodule.subset_span ⟨j, rfl⟩)
  · intro h y hy
    obtain ⟨a, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℤ).mp hy
    simp [map_sum, h]

/-- **`L ⊗ ℚ = N_ℚ ⊕ N^⊥_ℚ`, integrally.** For `N` spanned by `n` with Gram determinant `d`,
`d • x ∈ N + N^⊥` for every `x`: the `N`-part is `Σ (adj G b)ᵢ nᵢ` with `b_j = B(n_j, x)`. -/
theorem det_smul_mem_sup_orthogonal (x : L) :
    (BilinearForm.gram B n).det • x ∈
      Submodule.span ℤ (Set.range n) ⊔ B.orthogonal (Submodule.span ℤ (Set.range n)) := by
  set G := BilinearForm.gram B n
  set c : Fin k → ℤ := G.adjugate *ᵥ fun j => B (n j) x
  set y := ∑ i, c i • n i
  have hy : y ∈ Submodule.span ℤ (Set.range n) :=
    Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  have hz : G.det • x - y ∈ B.orthogonal (Submodule.span ℤ (Set.range n)) := by
    rw [mem_orthogonal_span_iff]
    intro j
    rw [map_sub, apply_sum_smul, map_zsmul, smul_eq_mul]
    simp only [c, Matrix.mulVec_mulVec, Matrix.mul_adjugate, Matrix.smul_mulVec,
      Matrix.one_mulVec, Pi.smul_apply, smul_eq_mul, G, sub_self]
  rw [show G.det • x = y + (G.det • x - y) by abel]
  exact Submodule.add_mem_sup hy hz

/-- **`N ∩ N^⊥ = 0`** for `N` with nonzero Gram determinant. -/
theorem inf_orthogonal_eq_bot (hdet : (BilinearForm.gram B n).det ≠ 0) :
    Submodule.span ℤ (Set.range n) ⊓ B.orthogonal (Submodule.span ℤ (Set.range n)) = ⊥ := by
  rw [eq_bot_iff]
  rintro z ⟨hz, hz'⟩
  obtain ⟨a, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℤ).mp hz
  have hz'' := (mem_orthogonal_span_iff B n _).mp hz'
  have : BilinearForm.gram B n *ᵥ a = 0 := by
    funext j; rw [← apply_sum_smul]; exact hz'' j
  rw [eq_zero_of_mulVec_eq_zero hdet this]
  simp

/-- `N` is **saturated**: `m • x ∈ N` with `m ≠ 0` forces `x ∈ N`. -/
def IsSaturated (N : Submodule ℤ L) : Prop :=
  ∀ (m : ℤ) (x : L), m ≠ 0 → m • x ∈ N → x ∈ N

/-- **`N^⊥⊥ = N`** for a saturated `N` with nonzero Gram determinant in a lattice with a
symmetric nondegenerate form. -/
theorem orthogonal_orthogonal_eq (hB : ∀ x y, B x y = B y x)
    (hnd : ∀ x, (∀ y, B x y = 0) → x = 0) (hdet : (BilinearForm.gram B n).det ≠ 0)
    (hsat : IsSaturated (Submodule.span ℤ (Set.range n))) :
    B.orthogonal (B.orthogonal (Submodule.span ℤ (Set.range n))) =
      Submodule.span ℤ (Set.range n) := by
  set N := Submodule.span ℤ (Set.range n)
  set d := (BilinearForm.gram B n).det
  apply le_antisymm
  · intro x hx
    obtain ⟨u, hu, m, hm, hum⟩ := Submodule.mem_sup.mp (det_smul_mem_sup_orthogonal B n x)
    -- `m = d x - u` is in `N^⊥ ∩ N^⊥⊥`, hence in the radical
    have hm' : m ∈ B.orthogonal (B.orthogonal N) := by
      have : m = d • x - u := by rw [← hum]; abel
      rw [this]
      refine Submodule.sub_mem _ (Submodule.smul_mem _ _ hx) ?_
      intro w hw
      rw [hB]; exact hw u hu
    have hrad : m = 0 := by
      apply hnd
      intro y
      obtain ⟨u', hu', m', hm'', hum'⟩ := Submodule.mem_sup.mp (det_smul_mem_sup_orthogonal B n y)
      have h1 : B m (d • y) = 0 := by
        rw [← hum', map_add, hB m u', hm u' hu', hB m m', zero_add]
        exact hm' m' hm''
      rw [map_zsmul, smul_eq_mul] at h1
      exact (mul_eq_zero.mp h1).resolve_left hdet
    rw [hrad, add_zero] at hum
    exact hsat d x hdet (hum ▸ hu)
  · intro x hx w hw
    rw [hB]; exact hw x hx

end Nondegenerate

/-! ### The splitting of `κ^⊥` -/

section Kahler

variable {V : Type*} [AddCommGroup V] [Module ℝ V] (BV : LinearMap.BilinForm ℝ V)
  (ι : L →+ V) (κ : V)

/-- `N_κ = {x ∈ L : (κ, x) = 0}`, the lattice of classes orthogonal to `κ`. -/
def kahlerN : Submodule ℤ L where
  carrier := {x | BV κ (ι x) = 0}
  add_mem' {x y} hx hy := by simp_all [map_add]
  zero_mem' := by simp
  smul_mem' c x hx := by simp_all [map_zsmul]

/-- `M_κ = N_κ^⊥`. -/
def kahlerM : Submodule ℤ L := B.orthogonal (kahlerN BV ι κ)

variable {BV ι κ}

lemma mem_kahlerN {x : L} : x ∈ kahlerN BV ι κ ↔ BV κ (ι x) = 0 := Iff.rfl

/-- `N_κ` is saturated. -/
theorem isSaturated_kahlerN : IsSaturated (kahlerN BV ι κ) := by
  intro m x hm hx
  rw [mem_kahlerN, map_zsmul, map_zsmul, zsmul_eq_mul] at hx
  exact (mul_eq_zero.mp hx).resolve_left (by exact_mod_cast hm)

variable {k : ℕ} {n : Fin k → L}

/-- **`N_κ = M_κ^⊥`**, for `N_κ` spanned by a family with nonzero Gram determinant in a lattice
with a symmetric nondegenerate form. -/
theorem orthogonal_kahlerM (hB : ∀ x y, B x y = B y x)
    (hnd : ∀ x, (∀ y, B x y = 0) → x = 0) (hN : kahlerN BV ι κ = Submodule.span ℤ (Set.range n))
    (hdet : (BilinearForm.gram B n).det ≠ 0) :
    B.orthogonal (kahlerM B BV ι κ) = kahlerN BV ι κ := by
  unfold kahlerM
  rw [hN]
  exact orthogonal_orthogonal_eq B n hB hnd hdet (hN ▸ isSaturated_kahlerN)

/-- **`M_κ` is contained in every saturated `M'` whose real span contains `κ`**, for `M'` with
nonzero Gram determinant: `M'^⊥ ⊆ N_κ`, so `M_κ = N_κ^⊥ ⊆ M'^⊥⊥ = M'`. -/
theorem kahlerM_le (hBV : ∀ x y, BV x y = BV y x)
    (hι : ∀ x y, BV (ι x) (ι y) = B x y) (hB : ∀ x y, B x y = B y x)
    (hnd : ∀ x, (∀ y, B x y = 0) → x = 0) {k' : ℕ} {m : Fin k' → L}
    (hdet : (BilinearForm.gram B m).det ≠ 0)
    (hsat : IsSaturated (Submodule.span ℤ (Set.range m)))
    (hκ : κ ∈ Submodule.span ℝ (ι '' (Submodule.span ℤ (Set.range m) : Set L))) :
    kahlerM B BV ι κ ≤ Submodule.span ℤ (Set.range m) := by
  rw [← orthogonal_orthogonal_eq B m hB hnd hdet hsat]
  -- `M'^⊥ ⊆ N_κ`
  have hle : B.orthogonal (Submodule.span ℤ (Set.range m)) ≤ kahlerN BV ι κ := by
    intro y hy
    rw [mem_kahlerN, hBV]
    refine Submodule.span_induction (p := fun z _ => BV (ι y) z = 0) ?_ ?_ ?_ ?_ hκ
    · rintro _ ⟨x, hx, rfl⟩
      rw [hι, hB]; exact_mod_cast hy x hx
    · simp
    · intro a b _ _ ha hb; rw [map_add, ha, hb, add_zero]
    · intro a b _ hb; rw [map_smul, hb, smul_zero]
  intro x hx w hw
  exact hx w (hle hw)

/-- **An isometry fixing `κ` is the identity on `M_κ`.** If `g` preserves `B`, is bijective, and
its real extension fixes the pairing with `κ` (`(κ, ι(g x)) = (κ, ι x)`), then `g m - m` lies in
`N_κ ∩ M_κ = 0` for `m ∈ M_κ`. -/
theorem apply_eq_self_of_mem_kahlerM
    (hN : kahlerN BV ι κ = Submodule.span ℤ (Set.range n))
    (hdet : (BilinearForm.gram B n).det ≠ 0) (g : L ≃+ L) (hg : ∀ x y, B (g x) (g y) = B x y)
    (hgκ : ∀ x, BV κ (ι (g x)) = BV κ (ι x)) {x : L} (hx : x ∈ kahlerM B BV ι κ) :
    g x = x := by
  -- `g⁻¹` also fixes the pairing with `κ`, so `g` preserves `M_κ`
  have hgN : ∀ y ∈ kahlerN BV ι κ, g.symm y ∈ kahlerN BV ι κ := by
    intro y hy
    rw [mem_kahlerN] at hy ⊢
    rw [← hgκ, AddEquiv.apply_symm_apply, hy]
  have hgx : g x ∈ kahlerM B BV ι κ := by
    intro y hy
    rw [← g.apply_symm_apply y, hg]
    exact hx _ (hgN y hy)
  have hdiff : g x - x ∈ kahlerN BV ι κ := by
    rw [mem_kahlerN, map_sub, map_sub, hgκ, sub_self]
  have hdiff' : g x - x ∈ kahlerM B BV ι κ := Submodule.sub_mem _ hgx hx
  have h0 := inf_orthogonal_eq_bot B n hdet
  rw [← hN] at h0
  have : g x - x ∈ kahlerN BV ι κ ⊓ kahlerM B BV ι κ := ⟨hdiff, hdiff'⟩
  rw [kahlerM, h0, Submodule.mem_bot, sub_eq_zero] at this
  exact this

/-! ### The real splitting -/

variable (ι) in
/-- The real span of a sublattice. -/
def realSpan (N : Submodule ℤ L) : Submodule ℝ V := Submodule.span ℝ (ι '' (N : Set L))

variable (BV ι κ) in
/-- `K = κ^⊥ ∩ span_ℝ M_κ`. -/
def kahlerK : Submodule ℝ V := LinearMap.ker (BV κ) ⊓ realSpan ι (kahlerM B BV ι κ)

variable {B}

/-- The pairing of the real spans of `N` and of `N^⊥` vanishes. -/
lemma bilin_realSpan_orthogonal (hι : ∀ x y, BV (ι x) (ι y) = B x y) {N : Submodule ℤ L}
    {a b : V} (ha : a ∈ realSpan ι N) (hb : b ∈ realSpan ι (B.orthogonal N)) : BV a b = 0 := by
  refine Submodule.span_induction (p := fun z _ => BV z b = 0) ?_ ?_ ?_ ?_ ha
  · rintro _ ⟨x, hx, rfl⟩
    refine Submodule.span_induction (p := fun z _ => BV (ι x) z = 0) ?_ ?_ ?_ ?_ hb
    · rintro _ ⟨y, hy, rfl⟩
      rw [hι]; exact_mod_cast hy x hx
    · simp
    · intro a b _ _ ha hb; rw [map_add, ha, hb, add_zero]
    · intro a b _ hb; rw [map_smul, hb, smul_zero]
  · simp
  · intro a b' _ _ ha hb; rw [map_add, LinearMap.add_apply, ha, hb, add_zero]
  · intro a b' _ hb; rw [map_smul, LinearMap.smul_apply, hb, smul_zero]

/-- A vector of the real span of `N` orthogonal to its generators is zero, for nonzero Gram
determinant. -/
lemma eq_zero_of_mem_realSpan (hι : ∀ x y, BV (ι x) (ι y) = B x y)
    (hdet : (BilinearForm.gram B n).det ≠ 0) {z : V}
    (hz : z ∈ realSpan ι (Submodule.span ℤ (Set.range n))) (horth : ∀ j, BV (ι (n j)) z = 0) :
    z = 0 := by
  have hspan : realSpan ι (Submodule.span ℤ (Set.range n)) =
      Submodule.span ℝ (Set.range (ι ∘ n)) := by
    apply le_antisymm
    · apply Submodule.span_le.mpr
      rintro _ ⟨x, hx, rfl⟩
      refine Submodule.span_induction (p := fun y _ => ι y ∈ Submodule.span ℝ (Set.range (ι ∘ n)))
        ?_ ?_ ?_ ?_ hx
      · rintro _ ⟨i, rfl⟩; exact Submodule.subset_span ⟨i, rfl⟩
      · simp
      · intro a b _ _ ha hb; rw [map_add]; exact Submodule.add_mem _ ha hb
      · intro a b _ hb
        rw [map_zsmul]
        exact Submodule.smul_of_tower_mem _ a hb
    · apply Submodule.span_le.mpr
      rintro _ ⟨i, rfl⟩
      exact Submodule.subset_span ⟨n i, Submodule.subset_span ⟨i, rfl⟩, rfl⟩
  rw [hspan] at hz
  obtain ⟨a, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp hz
  set G : Matrix (Fin k) (Fin k) ℝ := (BilinearForm.gram B n).map (Int.cast : ℤ → ℝ)
  have hG : G.det ≠ 0 := by
    rw [show G = (Int.castRingHom ℝ).mapMatrix (BilinearForm.gram B n) from rfl,
      ← RingHom.map_det]
    have : ((BilinearForm.gram B n).det : ℝ) ≠ 0 := by exact_mod_cast hdet
    simpa using this
  have : G *ᵥ a = 0 := by
    funext j
    have := horth j
    simp only [map_sum, map_smul, smul_eq_mul, Function.comp_apply, hι] at this
    simp only [Matrix.mulVec, dotProduct, G, Matrix.map_apply, BilinearForm.gram_apply,
      Pi.zero_apply]
    rw [← this]
    exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  rw [eq_zero_of_mulVec_eq_zero hG this]
  simp

/-- `span_ℝ N_κ ⊔ span_ℝ M_κ = V` when `L` spans `V`. -/
theorem realSpan_sup_eq_top (hN : kahlerN BV ι κ = Submodule.span ℤ (Set.range n))
    (hdet : (BilinearForm.gram B n).det ≠ 0)
    (hspan : Submodule.span ℝ (Set.range ι) = ⊤) :
    realSpan ι (kahlerN BV ι κ) ⊔ realSpan ι (kahlerM B BV ι κ) = ⊤ := by
  rw [eq_top_iff, ← hspan, Submodule.span_le]
  rintro _ ⟨x, rfl⟩
  obtain ⟨u, hu, m, hm, hum⟩ := Submodule.mem_sup.mp (det_smul_mem_sup_orthogonal B n x)
  have hd : ((BilinearForm.gram B n).det : ℝ) ≠ 0 := by exact_mod_cast hdet
  have : ι x = ((BilinearForm.gram B n).det : ℝ)⁻¹ • (ι u + ι m) := by
    rw [← map_add, hum, map_zsmul, ← Int.cast_smul_eq_zsmul ℝ, smul_smul, inv_mul_cancel₀ hd,
      one_smul]
  rw [SetLike.mem_coe, this]
  refine Submodule.smul_mem _ _ (Submodule.add_mem_sup ?_ ?_)
  · exact Submodule.subset_span ⟨u, hN ▸ hu, rfl⟩
  · exact Submodule.subset_span ⟨m, by rw [kahlerM, hN]; exact hm, rfl⟩

/-- `span_ℝ N_κ ∩ span_ℝ M_κ = 0`. -/
theorem realSpan_inf_eq_bot (hι : ∀ x y, BV (ι x) (ι y) = B x y)
    (hN : kahlerN BV ι κ = Submodule.span ℤ (Set.range n))
    (hdet : (BilinearForm.gram B n).det ≠ 0) :
    realSpan ι (kahlerN BV ι κ) ⊓ realSpan ι (kahlerM B BV ι κ) = ⊥ := by
  rw [eq_bot_iff]
  rintro z ⟨hz, hz'⟩
  rw [Submodule.mem_bot]
  rw [hN] at hz
  refine eq_zero_of_mem_realSpan hι hdet hz fun j => ?_
  have hj : ι (n j) ∈ realSpan ι (kahlerN BV ι κ) :=
    Submodule.subset_span ⟨n j, hN ▸ Submodule.subset_span ⟨j, rfl⟩, rfl⟩
  exact bilin_realSpan_orthogonal hι hj hz'

/-- **`κ ∈ span_ℝ M_κ`.** -/
theorem mem_span_kahlerM (hBV : ∀ x y, BV x y = BV y x) (hι : ∀ x y, BV (ι x) (ι y) = B x y)
    (hN : kahlerN BV ι κ = Submodule.span ℤ (Set.range n))
    (hdet : (BilinearForm.gram B n).det ≠ 0) (hspan : Submodule.span ℝ (Set.range ι) = ⊤) :
    κ ∈ realSpan ι (kahlerM B BV ι κ) := by
  have htop := realSpan_sup_eq_top hN hdet hspan
  obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.mp (htop ▸ Submodule.mem_top : κ ∈ _)
  have ha0 : a = 0 := by
    have ha' := ha
    rw [hN] at ha'
    refine eq_zero_of_mem_realSpan hι hdet ha' fun j => ?_
    have hj : ι (n j) ∈ realSpan ι (kahlerN BV ι κ) :=
      Submodule.subset_span ⟨n j, hN ▸ Submodule.subset_span ⟨j, rfl⟩, rfl⟩
    have h1 : BV (ι (n j)) κ = 0 := by
      rw [hBV]; exact (mem_kahlerN.mp (hN ▸ Submodule.subset_span ⟨j, rfl⟩))
    have h2 : BV (ι (n j)) b = 0 := bilin_realSpan_orthogonal hι hj hb
    rw [← hab, map_add] at h1
    linarith
  convert hb using 1
  rw [← hab, ha0, zero_add]

/-- `span_ℝ N_κ ⊆ κ^⊥`. -/
lemma realSpan_kahlerN_le_ker :
    realSpan ι (kahlerN BV ι κ) ≤ LinearMap.ker (BV κ) := by
  rw [realSpan, Submodule.span_le]
  rintro _ ⟨x, hx, rfl⟩
  exact hx

/-- **The orthogonal splitting `κ^⊥ = span_ℝ N_κ ⊕ K`**: the two summands span `κ^⊥`
(`inf_kahlerK_eq_bot`: they meet in zero; `bilin_kahlerN_kahlerK`: they are orthogonal). -/
theorem sup_kahlerK_eq
    (hN : kahlerN BV ι κ = Submodule.span ℤ (Set.range n))
    (hdet : (BilinearForm.gram B n).det ≠ 0) (hspan : Submodule.span ℝ (Set.range ι) = ⊤) :
    realSpan ι (kahlerN BV ι κ) ⊔ kahlerK B BV ι κ = LinearMap.ker (BV κ) := by
  apply le_antisymm
  · exact sup_le (realSpan_kahlerN_le_ker) inf_le_left
  · intro x hx
    have htop := realSpan_sup_eq_top hN hdet hspan
    obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.mp (htop ▸ Submodule.mem_top : x ∈ _)
    have hbk : BV κ b = 0 := by
      have h1 : BV κ x = 0 := hx
      have h2 : BV κ a = 0 := realSpan_kahlerN_le_ker ha
      rw [← hab, map_add, h2, zero_add] at h1
      exact h1
    rw [← hab]
    exact Submodule.add_mem_sup ha ⟨hbk, hb⟩

/-- The summands `span_ℝ N_κ` and `K` of `κ^⊥` meet in zero. -/
theorem inf_kahlerK_eq_bot (hι : ∀ x y, BV (ι x) (ι y) = B x y)
    (hN : kahlerN BV ι κ = Submodule.span ℤ (Set.range n))
    (hdet : (BilinearForm.gram B n).det ≠ 0) :
    realSpan ι (kahlerN BV ι κ) ⊓ kahlerK B BV ι κ = ⊥ :=
  eq_bot_iff.mpr fun _ hz =>
    (realSpan_inf_eq_bot hι hN hdet).le ⟨hz.1, hz.2.2⟩

/-- The summands `span_ℝ N_κ` and `K` of `κ^⊥` are orthogonal. -/
theorem bilin_kahlerN_kahlerK (hι : ∀ x y, BV (ι x) (ι y) = B x y) {a b : V}
    (ha : a ∈ realSpan ι (kahlerN BV ι κ)) (hb : b ∈ kahlerK B BV ι κ) : BV a b = 0 :=
  bilin_realSpan_orthogonal hι ha hb.2

/-- **No rational multiple off `N_κ`.** If `ν = a + b ∈ κ^⊥` with `a ∈ span_ℝ N_κ` and
`0 ≠ b ∈ K`, then no nonzero real multiple of `ν` is the image of a lattice vector; so `ν` is not
a real multiple of a rational class. -/
theorem eq_zero_of_smul_eq (hι : ∀ x y, BV (ι x) (ι y) = B x y)
    (hN : kahlerN BV ι κ = Submodule.span ℤ (Set.range n))
    (hdet : (BilinearForm.gram B n).det ≠ 0) {a b : V} (ha : a ∈ realSpan ι (kahlerN BV ι κ))
    (hb : b ∈ kahlerK B BV ι κ) (hb0 : b ≠ 0) {t : ℝ} {x : L} (h : t • (a + b) = ι x) :
    t = 0 := by
  have hx : x ∈ kahlerN BV ι κ := by
    rw [mem_kahlerN, ← h, map_smul, map_add, realSpan_kahlerN_le_ker ha, hb.1, add_zero,
      smul_zero]
  have hxN : ι x ∈ realSpan ι (kahlerN BV ι κ) := Submodule.subset_span ⟨x, hx, rfl⟩
  have htb : t • b ∈ realSpan ι (kahlerN BV ι κ) ⊓ kahlerK B BV ι κ := by
    refine ⟨?_, Submodule.smul_mem _ _ hb⟩
    have : t • b = ι x - t • a := by rw [← h, smul_add]; abel
    rw [this]
    exact Submodule.sub_mem _ hxN (Submodule.smul_mem _ _ ha)
  rw [inf_kahlerK_eq_bot hι hN hdet, Submodule.mem_bot, smul_eq_zero] at htb
  exact htb.resolve_right hb0

end Kahler

end IntegralLattice
