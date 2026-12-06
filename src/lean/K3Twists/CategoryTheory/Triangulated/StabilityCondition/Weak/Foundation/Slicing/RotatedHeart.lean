/-
Copyright (c) 2026 Chris Dare. All rights reserved.
Released under the MIT license.
-/
import K3Twists.Analysis.SpecialFunctions.Integrals.RotatedHeart
import K3Twists.CategoryTheory.Triangulated.StabilityCondition.Mass
import K3Twists.CategoryTheory.Triangulated.StabilityCondition.Weak.Foundation.Slicing.TStructure
import K3Twists.CategoryTheory.Triangulated.TStructure.Homology
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-!
# The rotated-heart integral identity

Let `s` be a slicing of a triangulated category and `a` a real number. The heart of the
t-structure of `s` at `a` is `P((a, a + 1])` (`Slicing.toTStructure'`), and its cohomology
functors are `H^i_a = H⁰ ∘ [i] : C ⥤ P((a, a + 1])` (`Slicing.heartCohomology`, from the
homological functor `TStructure.homology₀`). For an additive `W : K₀(C) → ℂ` and an object `E`
with HN factors `B_j` of phases `φ_j`:

* `Slicing.K₀_of_heartCohomology`: **the class of `H^i_a E`** is
  `[H^i_a E] = (-1)^i ∑_{a < φ_j + i ≤ a + 1} [B_j]`: the factor `B_j` contributes `B_j[i]` to the
  `i`-th cohomology for the one index `i = ⌊a - φ_j⌋ + 1` with `φ_j + i ∈ (a, a + 1]`. The proof
  reads `H⁰ X = τ_{≤0} τ_{≥0} X` (`TStructure.homology₀CompιHeartIso`) off the HN filtration of `X`
  through the two truncation triangles, whose terms are cut at the phases `a + 1` and `a`
  (`HNFiltration.sum_eq_add_of_triangle`).
* `Slicing.finsum_heartCohomology`: summing over `i`,
  `∑_i W(H^i_a E) = ∑_j (-1)^{⌊a - φ_j⌋ + 1} W(B_j)`.
* `integral_sign_rotatedHeart`: for every real `φ`,
  `(π/2) ∫₀¹ (-1)^{⌊θ - φ⌋ + 1} e^{-iπθ} dθ = i e^{-iπφ}`: the integrand is `e^{-iπφ}` times a
  function of `θ - φ` of period one, whose integral over a period is `2i/π`.
* `Slicing.re_sum_eq_integral_heartCohomology`: **the rotated-heart identity**,

    `Re ∑_j e^{-iπφ_j} W(B_j) = (π/2) ∫₀¹ Im(e^{-iπθ} ∑_i W(H^i_θ E)) dθ`,

  for every slicing, every additive `W` (compatible with the slicing or not) and every object.

The analytic integrals on `[0, φ]` and `[φ, 1]` are `integral_rotatedHeart` and
`integral_sin_rotatedHeart`.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated Complex
open scoped ZeroObject

universe u v

namespace CategoryTheory.Triangulated

variable {C : Type u} [Category.{v} C] [HasZeroObject C] [HasShift C ℤ]
  [Preadditive C] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] [IsTriangulated C]

/-! ### Sums over the factors along a cut -/

section Sums

variable {M : Type*} [AddCommMonoid M]

omit [IsTriangulated C] in
lemma Slicing.exists_hn_of_gtProp (s : Slicing C) {t : ℝ} {X : C} (hX : s.gtProp C t X) :
    ∃ F : HNFiltration C s.P X, ∀ i, t < F.φ i := by
  rcases hX with hX | ⟨F, hn, hlt⟩
  · exact ⟨HNFiltration.zero C X hX, fun i ↦ i.elim0⟩
  · exact ⟨F, fun i ↦ hlt.trans_le (F.phase_mem_range C hn i).1⟩

omit [IsTriangulated C] in
lemma Slicing.exists_hn_of_leProp (s : Slicing C) {t : ℝ} {X : C} (hX : s.leProp C t X) :
    ∃ F : HNFiltration C s.P X, ∀ i, F.φ i ≤ t := by
  rcases hX with hX | ⟨F, hn, hle⟩
  · exact ⟨HNFiltration.zero C X hX, fun i ↦ i.elim0⟩
  · exact ⟨F, fun i ↦ (F.phase_mem_range C hn i).2.trans hle⟩

/-- **Sums over the factors along a cut.** For a distinguished triangle `X → Q → Y → X⟦1⟧` with
`X` of phases `> t` and `Y` of phases `≤ t`, a function of the factors that is invariant under
isomorphism and vanishes on zero objects has, over any HN filtrations, `∑_Q f = ∑_X f + ∑_Y f`. -/
theorem HNFiltration.sum_eq_add_of_triangle (s : Slicing C) (f : ℝ → C → M)
    (hiso : ∀ φ {X Y : C}, (X ≅ Y) → f φ X = f φ Y) (hzero : ∀ φ X, IsZero X → f φ X = 0)
    {t : ℝ} (T : Triangle C) (hT : T ∈ distTriang C) (hX : s.gtProp C t T.obj₁)
    (hY : s.leProp C t T.obj₃) (F : HNFiltration C s.P T.obj₂)
    (FX : HNFiltration C s.P T.obj₁) (FY : HNFiltration C s.P T.obj₃) :
    ∑ j, f (F.φ j) (F.factor j) =
      ∑ j, f (FX.φ j) (FX.factor j) + ∑ j, f (FY.φ j) (FY.factor j) := by
  obtain ⟨FX₀, hFX₀⟩ := s.exists_hn_of_gtProp hX
  obtain ⟨FY₀, hFY₀⟩ := s.exists_hn_of_leProp hY
  have hT' : Triangle.mk T.mor₁ T.mor₂ T.mor₃ ∈ distTriang C := hT
  obtain ⟨FQ, hn, hfirst, hsecond⟩ := HNFiltration.exists_concat FX₀ FY₀ hT'
    (fun i j ↦ (hFY₀ j).trans_lt (hFX₀ i))
  rw [HNFiltration.sum_factor_eq s f hiso hzero F FQ,
    HNFiltration.sum_factor_eq s f hiso hzero FX FX₀,
    HNFiltration.sum_factor_eq s f hiso hzero FY FY₀, Fin.sum_eq_add_of_eq hn]
  congr 1
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    obtain ⟨hφ, ⟨e⟩⟩ := hfirst j
    rw [hφ, hiso _ e]
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    obtain ⟨hφ, ⟨e⟩⟩ := hsecond j
    rw [hφ, hiso _ e]

end Sums

/-! ### The class of the cohomology of a rotated heart -/

section Classes

open Classical in
/-- The class `[B]` of a factor of phase `φ` if `p φ`, and `0` otherwise. -/
def iteClass (p : ℝ → Prop) (φ : ℝ) (B : C) : K₀ C := if p φ then K₀.of C B else 0

omit [IsTriangulated C] in
lemma iteClass_iso (p : ℝ → Prop) (φ : ℝ) {X Y : C} (e : X ≅ Y) :
    iteClass p φ X = iteClass p φ Y := by
  unfold iteClass; split_ifs <;> simp [K₀.of_iso C e]

omit [IsTriangulated C] in
lemma iteClass_isZero (p : ℝ → Prop) (φ : ℝ) {X : C} (hX : IsZero X) : iteClass p φ X = 0 := by
  unfold iteClass; split_ifs <;> simp [K₀.of_isZero C hX]

variable (s : Slicing C)

omit [IsTriangulated C] in
/-- On an HN filtration all of whose phases satisfy `p`, the `p`-part is everything. -/
lemma sum_iteClass_of_forall {E : C} (F : HNFiltration C s.P E) {p : ℝ → Prop}
    (h : ∀ i, p (F.φ i)) : ∑ i, iteClass p (F.φ i) (F.factor i) = ∑ i, K₀.of C (F.factor i) :=
  Finset.sum_congr rfl fun i _ ↦ by simp [iteClass, h i]

omit [IsTriangulated C] in
/-- On an HN filtration none of whose phases satisfies `p`, the `p`-part vanishes. -/
lemma sum_iteClass_of_forall_not {E : C} (F : HNFiltration C s.P E) {p : ℝ → Prop}
    (h : ∀ i, ¬p (F.φ i)) : ∑ i, iteClass p (F.φ i) (F.factor i) = 0 :=
  Finset.sum_eq_zero fun i _ ↦ by simp [iteClass, h i]

omit [IsTriangulated C] in
lemma sum_iteClass_and_of_forall {E : C} (F : HNFiltration C s.P E) {p q : ℝ → Prop}
    (h : ∀ i, q (F.φ i)) :
    ∑ i, iteClass (fun φ ↦ p φ ∧ q φ) (F.φ i) (F.factor i) =
      ∑ i, iteClass p (F.φ i) (F.factor i) :=
  Finset.sum_congr rfl fun i _ ↦ by
    unfold iteClass
    have := h i
    split_ifs with h₁ h₂ h₂
    · rfl
    · exact absurd h₁.1 h₂
    · exact absurd ⟨h₂, this⟩ h₁
    · rfl

/-- The `i`-th cohomology functor `H^i_a = H⁰ ∘ [i] : C ⥤ P((a, a + 1])` of the heart of the
t-structure of `s` at `a`. -/
def Slicing.heartCohomology (a : ℝ) (i : ℤ) : C ⥤ s.HeartCat C a :=
  shiftFunctor C i ⋙ (s.toTStructure' C a).homology₀ (s.HeartCat C a)

/-- **The class of `H⁰`.** For the heart `P((a, a + 1])` and any HN filtration of `X`, the class
of `H⁰_a X` is the sum of the classes of the HN factors of phase in `(a, a + 1]`. -/
theorem Slicing.K₀_of_homology₀ (a : ℝ) {X : C} (F : HNFiltration C s.P X) :
    K₀.of C (((s.toTStructure' C a).homology₀ (s.HeartCat C a)).obj X).obj =
      ∑ j, iteClass (fun φ ↦ a < φ ∧ φ ≤ a + 1) (F.φ j) (F.factor j) := by
  set t := s.toTStructure' C a
  have hiso : ∀ (p : ℝ → Prop) φ {X Y : C}, (X ≅ Y) → iteClass p φ X = iteClass p φ Y :=
    fun p φ _ _ e ↦ iteClass_iso p φ e
  have hzero : ∀ (p : ℝ → Prop) φ (X : C), IsZero X → iteClass p φ X = 0 :=
    fun p φ _ hX ↦ iteClass_isZero p φ hX
  refine (K₀.of_iso C ((t.homology₀CompιHeartIso (s.HeartCat C a)).app X)).trans ?_
  -- the two truncation triangles
  set Y := (t.truncGE 0).obj X with hYdef
  have hT₁ := t.triangleLTGE_distinguished 0 X
  have hT₂ := t.triangleLEGT_distinguished 0 Y
  have h₁X : s.gtProp C (a + 1) ((t.triangleLTGE 0).obj X).obj₁ := by
    have := (s.toTStructure_isLE_iff C a ((t.triangleLTGE 0).obj X).obj₁ (0 - 1)).1
      inferInstance
    convert this using 2; push_cast; ring
  have h₁Y : s.leProp C (a + 1) ((t.triangleLTGE 0).obj X).obj₃ := by
    have := (s.toTStructure_isGE_iff C a ((t.triangleLTGE 0).obj X).obj₃ 0).1
      inferInstance
    convert this using 2; push_cast; ring
  have h₂Z : s.gtProp C a ((t.triangleLEGT 0).obj Y).obj₁ := by
    have := (s.toTStructure_isLE_iff C a ((t.triangleLEGT 0).obj Y).obj₁ 0).1
      (show t.IsLE ((t.truncLE 0).obj Y) 0 from inferInstance)
    convert this using 2; push_cast; ring
  have h₂Z' : s.leProp C a ((t.triangleLEGT 0).obj Y).obj₃ := by
    have := (s.toTStructure_isGE_iff C a ((t.triangleLEGT 0).obj Y).obj₃ 1).1
      (show t.IsGE ((t.truncGT 0).obj Y) 1 from t.isGE_truncGT_obj _ _ _)
    convert this using 2; push_cast; ring
  obtain ⟨FZ, hFZ⟩ := s.exists_hn_of_gtProp h₂Z
  obtain ⟨FZ', hFZ'⟩ := s.exists_hn_of_leProp h₂Z'
  obtain ⟨FX', hFX'⟩ := s.exists_hn_of_gtProp h₁X
  obtain ⟨FY, hFY⟩ := s.exists_hn_of_leProp h₁Y
  -- `[τ_{≤0} Y] = ∑_{φ > a} [B]` over `Y`
  have e₂ := HNFiltration.sum_eq_add_of_triangle s (iteClass (a < ·)) (hiso _) (hzero _) _ hT₂
    h₂Z h₂Z' FY FZ FZ'
  rw [sum_iteClass_of_forall s FZ hFZ,
    sum_iteClass_of_forall_not s FZ' (fun i ↦ not_lt.2 (hFZ' i)), add_zero,
    ← K₀.of_postnikovTower_eq_sum C FZ.toPostnikovTower] at e₂
  -- `∑_{a < φ ≤ a + 1} [B]` over `X` is the same sum over `Y`
  have e₁ := HNFiltration.sum_eq_add_of_triangle s (iteClass fun φ ↦ a < φ ∧ φ ≤ a + 1)
    (hiso _) (hzero _) _ hT₁ h₁X h₁Y F FX' FY
  rw [sum_iteClass_of_forall_not s FX' (fun i h ↦ (not_le.2 (hFX' i)) h.2), zero_add,
    sum_iteClass_and_of_forall s FY hFY] at e₁
  exact e₂.symm.trans e₁.symm

/-- **The class of the cohomology of a rotated heart.** For any HN filtration of `E`, with
factors `B_j` of phases `φ_j`, `[H^i_a E] = (-1)^i ∑_{a < φ_j + i ≤ a + 1} [B_j]`. -/
theorem Slicing.K₀_of_heartCohomology (a : ℝ) (i : ℤ) {E : C} (F : HNFiltration C s.P E) :
    K₀.of C ((s.heartCohomology a i).obj E).obj =
      ∑ j, if a < F.φ j + i ∧ F.φ j + i ≤ a + 1 then
        ((-1 : ℤ) ^ i.natAbs) • K₀.of C (F.factor j) else 0 := by
  rw [Slicing.heartCohomology, Functor.comp_obj, s.K₀_of_homology₀ a (F.shift C s i)]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  change iteClass (fun φ ↦ a < φ ∧ φ ≤ a + 1) (F.φ j + i) ((F.factor j)⟦i⟧) = _
  unfold iteClass
  split_ifs
  · exact K₀.of_shift_int C (F.factor j) i
  · rfl

/-- `φ + i ∈ (a, a + 1]` exactly for `i = ⌊a - φ⌋ + 1`. -/
lemma mem_window_iff_eq_floor (a φ : ℝ) (i : ℤ) :
    (a < φ + i ∧ φ + i ≤ a + 1) ↔ i = ⌊a - φ⌋ + 1 := by
  rw [eq_comm, ← eq_sub_iff_add_eq, Int.floor_eq_iff]
  push_cast
  constructor <;> rintro ⟨h₁, h₂⟩ <;> constructor <;> linarith

/-- **The cohomology classes summed over the degrees**: `∑_i W(H^i_a E)` is
`∑_j (-1)^{⌊a - φ_j⌋ + 1} W(B_j)`, for any additive `W` and any HN filtration of `E`. -/
theorem Slicing.finsum_heartCohomology {A : Type*} [AddCommGroup A] (W : K₀ C →+ A) (a : ℝ)
    {E : C} (F : HNFiltration C s.P E) :
    ∑ᶠ i : ℤ, W (K₀.of C ((s.heartCohomology a i).obj E).obj) =
      ∑ j, ((-1 : ℤ) ^ (⌊a - F.φ j⌋ + 1).natAbs) • W (K₀.of C (F.factor j)) := by
  have h : ∀ i : ℤ, W (K₀.of C ((s.heartCohomology a i).obj E).obj) =
      ∑ j, if i = ⌊a - F.φ j⌋ + 1 then
        ((-1 : ℤ) ^ (⌊a - F.φ j⌋ + 1).natAbs) • W (K₀.of C (F.factor j)) else 0 := by
    intro i
    rw [s.K₀_of_heartCohomology a i F, map_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases hj : i = ⌊a - F.φ j⌋ + 1
    · rw [ite_eq_left_of_eq_true _ _ (eq_true ((mem_window_iff_eq_floor a (F.φ j) i).2 hj)),
        ite_eq_left_of_eq_true _ _ (eq_true hj), map_zsmul, hj]
    · rw [ite_eq_right_of_eq_false _ _ (eq_false (mt (mem_window_iff_eq_floor a (F.φ j) i).1 hj)),
        ite_eq_right_of_eq_false _ _ (eq_false hj), map_zero]
  simp_rw [h]
  rw [finsum_sum_comm]
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [finsum_eq_single _ (⌊a - F.φ j⌋ + 1) fun x hx ↦ by simp [hx]]
    simp
  · intro j _
    refine (Set.finite_singleton (⌊a - F.φ j⌋ + 1)).subset fun x hx ↦ ?_
    by_contra h'
    exact hx (by simp only [Set.mem_singleton_iff] at h'; simp [h'])

end Classes

/-! ### The analytic identity for every phase -/

section Analysis

open Real intervalIntegral MeasureTheory

/-- The sign `(-1)^n` of an integer, in `ℂ`. -/
def intSign (n : ℤ) : ℂ := (((-1 : ℤ) ^ n.natAbs : ℤ) : ℂ)

lemma intSign_add_one (n : ℤ) : intSign (n + 1) = -intSign n := by
  unfold intSign
  rcases Int.even_or_odd n with h | h
  · rw [(Int.natAbs_even.2 h).neg_one_pow, (Int.natAbs_odd.2 h.add_one).neg_one_pow]; simp
  · rw [(Int.natAbs_odd.2 h).neg_one_pow, (Int.natAbs_even.2 h.add_one).neg_one_pow]; simp

lemma norm_intSign (n : ℤ) : ‖intSign n‖ = 1 := by
  unfold intSign
  rcases Int.even_or_odd n with h | h
  · rw [(Int.natAbs_even.2 h).neg_one_pow]; simp
  · rw [(Int.natAbs_odd.2 h).neg_one_pow]; simp

/-- The one-periodic function `(-1)^{⌊x⌋ + 1} e^{-iπx}`. -/
def rotatedHeartKernel (x : ℝ) : ℂ := intSign (⌊x⌋ + 1) * Complex.exp (-(π * I) * x)

lemma periodic_rotatedHeartKernel : Function.Periodic rotatedHeartKernel 1 := by
  intro x
  have he : Complex.exp (-(π * I) * ((x + 1 : ℝ) : ℂ)) = -Complex.exp (-(π * I) * x) := by
    rw [ofReal_add, ofReal_one, mul_add, mul_one, Complex.exp_add, Complex.exp_neg,
      exp_pi_mul_I]
    ring
  simp only [rotatedHeartKernel, Int.floor_add_one, he, intSign_add_one]
  ring

lemma measurable_intSign_floor (φ : ℝ) : Measurable fun θ : ℝ ↦ intSign (⌊θ - φ⌋ + 1) :=
  (measurable_from_top (f := fun n : ℤ ↦ intSign (n + 1))).comp
    (Int.measurable_floor.comp (measurable_id.sub_const φ))

lemma intervalIntegrable_sign_exp (φ a b : ℝ) :
    IntervalIntegrable (fun θ : ℝ ↦ intSign (⌊θ - φ⌋ + 1) * Complex.exp (-(π * I) * θ))
      volume a b := by
  refine (intervalIntegrable_const (c := (1 : ℝ))).mono_fun' ?_ ?_
  · exact ((measurable_intSign_floor φ).mul (by fun_prop)).aestronglyMeasurable
  · refine Filter.Eventually.of_forall fun θ ↦ ?_
    show ‖intSign (⌊θ - φ⌋ + 1) * Complex.exp (-(π * I) * θ)‖ ≤ (1 : ℝ)
    rw [norm_mul, norm_intSign, one_mul, Complex.norm_exp]
    simp

/-- **The rotated-heart integral for every phase**:
`(π/2) ∫₀¹ (-1)^{⌊θ - φ⌋ + 1} e^{-iπθ} dθ = i e^{-iπφ}`. -/
theorem integral_sign_rotatedHeart (φ : ℝ) :
    (π / 2 : ℂ) * ∫ θ in (0 : ℝ)..1, intSign (⌊θ - φ⌋ + 1) * Complex.exp (-(π * I) * θ) =
      I * Complex.exp (-(π * I) * φ) := by
  have hshift : ∀ θ : ℝ, intSign (⌊θ - φ⌋ + 1) * Complex.exp (-(π * I) * θ) =
      Complex.exp (-(π * I) * φ) * rotatedHeartKernel (θ - φ) := by
    intro θ
    simp only [rotatedHeartKernel, ofReal_sub]
    rw [mul_left_comm, ← Complex.exp_add]
    ring_nf
  simp_rw [hshift]
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_comp_sub_right rotatedHeartKernel φ]
  have hper := periodic_rotatedHeartKernel.intervalIntegral_add_eq (0 - φ) 0
  rw [zero_add, show (0 : ℝ) - φ + 1 = 1 - φ by ring] at hper
  rw [hper]
  -- on `[0, 1)` the kernel is `-e^{-iπx}`
  have hae : ∫ x in (0 : ℝ)..1, rotatedHeartKernel x =
      ∫ x in (0 : ℝ)..1, -Complex.exp (-(π * I) * x) := by
    refine intervalIntegral.integral_congr_ae ?_
    have h1 : ∀ᵐ x ∂(volume : Measure ℝ), x ≠ 1 := by
      rw [ae_iff]; simp
    filter_upwards [h1] with x hx hxI
    rw [Set.uIoc_of_le zero_le_one] at hxI
    have hfl : ⌊x⌋ = 0 := Int.floor_eq_zero_iff.2 ⟨hxI.1.le, lt_of_le_of_ne hxI.2 hx⟩
    simp [rotatedHeartKernel, hfl, intSign]
  rw [hae, intervalIntegral.integral_neg]
  have hc : -((π : ℂ) * I) ≠ 0 := by simp [Real.pi_ne_zero, I_ne_zero]
  have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  rw [integral_exp_mul_complex hc]
  have h1 : Complex.exp (-(π * I) * ((1 : ℝ) : ℂ)) = -1 := by
    rw [ofReal_one, mul_one, Complex.exp_neg, exp_pi_mul_I]; norm_num
  rw [h1, ofReal_zero, mul_zero, Complex.exp_zero]
  field_simp
  ring_nf
  rw [I_sq]
  ring

end Analysis

/-! ### The rotated-heart identity -/

open Real intervalIntegral MeasureTheory in
/-- **The rotated-heart identity.** For a slicing `s`, an additive `W : K₀(C) → ℂ` and an object
`E` with HN factors `B_j` of phases `φ_j`,
`Re ∑_j e^{-iπφ_j} W(B_j) = (π/2) ∫₀¹ Im(e^{-iπθ} ∑_i W(H^i_θ E)) dθ`, where `H^i_θ` is the `i`-th
cohomology of the heart `P((θ, θ + 1])`. -/
theorem Slicing.re_sum_eq_integral_heartCohomology (s : Slicing C) (W : K₀ C →+ ℂ) {E : C}
    (F : HNFiltration C s.P E) :
    (∑ j, Complex.exp (-(π * I) * F.φ j) * W (K₀.of C (F.factor j))).re =
      π / 2 * ∫ θ in (0 : ℝ)..1,
        (Complex.exp (-(π * I) * θ) *
          ∑ᶠ i : ℤ, W (K₀.of C ((s.heartCohomology θ i).obj E).obj)).im := by
  have hint : ∀ θ : ℝ, Complex.exp (-(π * I) * θ) *
      ∑ᶠ i : ℤ, W (K₀.of C ((s.heartCohomology θ i).obj E).obj) =
      ∑ j, W (K₀.of C (F.factor j)) *
        (intSign (⌊θ - F.φ j⌋ + 1) * Complex.exp (-(π * I) * θ)) := by
    intro θ
    rw [s.finsum_heartCohomology W θ F, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [zsmul_eq_mul, intSign]
    ring
  simp_rw [hint]
  have hII : IntervalIntegrable (fun θ : ℝ ↦ ∑ j, W (K₀.of C (F.factor j)) *
      (intSign (⌊θ - F.φ j⌋ + 1) * Complex.exp (-(π * I) * θ))) volume 0 1 :=
    by
      have := IntervalIntegrable.sum Finset.univ fun j _ ↦
        (intervalIntegrable_sign_exp (F.φ j) 0 1).const_mul (W (K₀.of C (F.factor j)))
      convert this using 1
      funext θ
      simp [Finset.sum_apply]
  have himc := Complex.imCLM.intervalIntegral_comp_comm hII
  simp only [Complex.imCLM_apply] at himc
  rw [himc, intervalIntegral.integral_finsetSum fun j _ ↦
    (intervalIntegrable_sign_exp _ 0 1).const_mul _]
  simp_rw [intervalIntegral.integral_const_mul]
  have key : ((π / 2 : ℝ) : ℂ) * ∑ j, W (K₀.of C (F.factor j)) *
      ∫ θ in (0 : ℝ)..1, intSign (⌊θ - F.φ j⌋ + 1) * Complex.exp (-(π * I) * θ) =
      I * ∑ j, Complex.exp (-(π * I) * F.φ j) * W (K₀.of C (F.factor j)) := by
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have := integral_sign_rotatedHeart (F.φ j)
    push_cast
    linear_combination W (K₀.of C (F.factor j)) * this
  rw [← Complex.im_ofReal_mul, key]
  simp

end CategoryTheory.Triangulated
