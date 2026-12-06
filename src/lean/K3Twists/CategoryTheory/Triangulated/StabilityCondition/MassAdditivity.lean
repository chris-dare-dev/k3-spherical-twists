/-
Copyright (c) 2026 Chris Dare. All rights reserved.
Released under the MIT license.
-/
import K3Twists.CategoryTheory.Triangulated.StabilityCondition.Mass
import K3Twists.CategoryTheory.Triangulated.StabilityCondition.MassDefect
import K3Twists.CategoryTheory.Triangulated.StabilityCondition.Weak.Foundation.Slicing.ConeHN

/-!
# Flag reassembly and additivity of the mass

Let `U → E → Q →δ U⟦1⟧` be a distinguished triangle in a triangulated category with a
prestability condition `σ = (P, Z)`. For a phase `t`, the cut composite
`d_t : Q_{≥t} → Q → U⟦1⟧ → U_{<t}⟦1⟧` vanishes exactly when the triangle truncates compatibly at
`t` (`CategoryTheory.Triangulated.Slicing.cut_criterion`); when it vanishes at every `t`, the HN
filtrations of `U` and `Q` reassemble into one of `E`. This file proves that the mass is then
additive:

  `d_t = 0` for every `t` `⟹` `m(E) = m(U) + m(Q)`
  (`PreStabilityCondition.WithClassMap.mass_eq_add_of_forall_cutVanishes`).

The proof reads the mass from charges of truncations. For an HN filtration `F` of `X`, the charge
of the part of `X` of phases at least `t` is `∑_{φ_i ≥ t} Z(A_i)`, for any choice of the
truncation (`charge_coreflection_eq_chargeGe`): the HN filtrations of the two parts concatenate
to an HN filtration of `X`, and sums over HN factors do not depend on the filtration. A
compatible truncation triangle `U_{≥t} → E_{≥t} → Q_{≥t}` makes these partial charges additive at
every `t`. Their jump at a phase `ψ` is the total charge of the factors of phase `ψ`, a
nonnegative multiple of `exp(iπψ)`, and the mass is the sum of the norms of the jumps
(`mass_eq_sum_norm_jump`). The jumps of `E` are the sums of those of `U` and `Q`, which lie on one
ray, so their norms add.

## The converse

The converse also holds: `m(E) = m(U) + m(Q) ⟹ d_t = 0` for every `t`
(`PreStabilityCondition.WithClassMap.forall_cutVanishes_of_mass_eq_add`), so flag reassembly and
additivity of the mass are equivalent
(`PreStabilityCondition.WithClassMap.forall_cutVanishes_iff_mass_eq_add`). It is the vanishing case
of the mass defect identity on the family of hearts `P((a, a + 1])`
(`PreStabilityCondition.WithClassMap.mass_add_sub_eq_integral`): equality of masses puts the image
`I⁰_r` of each connecting morphism `H⁰_r Q → H¹_r U` in phase `r + 1`. Cut `Q` just below `t` at
`r`, and `U` slightly lower. Then `H⁰_r` of the cut composite factors through `I⁰_r` into an object
that receives no map from phase `r + 1`, and a morphism from degrees `≤ 0` to degrees `≥ 0` of the
t-structure at `r` vanishes with its `H⁰` (`TStructure.eq_zero_of_homology₀_map_eq_zero`). The
converse uses that `Z` vanishes on no nonzero semistable object; Bapat–Deopurkar–Licata prove it for
a semistable middle term (arXiv:2011.07908, Proposition 3.3).

## Main definitions

* `CategoryTheory.Triangulated.Slicing.CutVanishes`: the cut composite `d_t` vanishes.
* `PreStabilityCondition.WithClassMap.chargeGe`, `PreStabilityCondition.WithClassMap.jump`: the
  partial charge in phases at least `t` and its jump at a phase.

## Main results

* `PreStabilityCondition.WithClassMap.charge_coreflection_eq_chargeGe`: the charge of the part of
  phases at least `t`.
* `PreStabilityCondition.WithClassMap.mass_eq_sum_norm_jump`: the mass from the jumps.
* `PreStabilityCondition.WithClassMap.mass_eq_add_of_forall_cutVanishes`: flag reassembly gives
  additive mass.
* `PreStabilityCondition.WithClassMap.forall_cutVanishes_of_mass_eq_add`,
  `PreStabilityCondition.WithClassMap.forall_cutVanishes_iff_mass_eq_add`: the converse, and the
  equivalence.

## References

* T. Bridgeland, *Stability conditions on triangulated categories*, arXiv:math/0212237, §3, §8.
* A. Bapat, A. Deopurkar, A. Licata, *Spherical objects and stability conditions on 2-CY
  quiver categories*, arXiv:2011.07908, Appendix A (rectifiability of one triangle).
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open scoped ZeroObject

universe u v u'

namespace CategoryTheory.Triangulated

variable {C : Type u} [Category.{v} C] [HasZeroObject C] [HasShift C ℤ]
  [Preadditive C] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]

/-- The cut composite `d_t : Q_{≥t} → Q → U⟦1⟧ → U_{<t}⟦1⟧` of a map `δ : Q ⟶ U⟦1⟧` vanishes,
for some choice of the `(≥ t, < t)` truncation of `U` and of the coreflection of `Q` into
`P(≥ t)`; by `Slicing.cut_criterion` the condition does not depend on the choice. -/
def Slicing.CutVanishes (s : Slicing C) (t : ℝ) {U Q : C} (δ : Q ⟶ U⟦(1 : ℤ)⟧) : Prop :=
  ∃ (U₁ U₂ : C) (ιU : U₁ ⟶ U) (πU : U ⟶ U₂) (εU : U₂ ⟶ U₁⟦(1 : ℤ)⟧) (Q₁ : C) (ιQ : Q₁ ⟶ Q),
    Triangle.mk ιU πU εU ∈ distTriang C ∧ s.geProp C t U₁ ∧ s.ltProp C t U₂ ∧
      (s.geProp C t).IsCoreflection ιQ ∧ ιQ ≫ δ ≫ πU⟦(1 : ℤ)⟧' = 0

namespace PreStabilityCondition.WithClassMap

variable {Λ : Type u'} [AddCommGroup Λ] {v : K₀ C →+ Λ} (σ : WithClassMap C v)

/-! ### Partial charges -/

/-- The charge of the HN factors of phase at least `t`. -/
def chargeGe {E : C} (F : HNFiltration C σ.slicing.P E) (t : ℝ) : ℂ :=
  ∑ i, if t ≤ F.φ i then σ.charge (F.factor i) else 0

/-- The partial charge does not depend on the HN filtration. -/
lemma chargeGe_eq {E : C} (F G : HNFiltration C σ.slicing.P E) (t : ℝ) :
    σ.chargeGe F t = σ.chargeGe G t :=
  HNFiltration.sum_factor_eq σ.slicing (fun φ X ↦ if t ≤ φ then σ.charge X else 0)
    (fun _ _ _ e ↦ by simp only [charge_def, classOf_iso C v e])
    (fun _ _ hX ↦ by simp [charge_isZero σ hX]) F G

/-- An object of phases at least `t` has an HN filtration with all phases at least `t`. -/
private lemma exists_hn_ge {t : ℝ} {X : C} (hX : σ.slicing.geProp C t X) :
    ∃ F : HNFiltration C σ.slicing.P X, ∀ i, t ≤ F.φ i := by
  rcases hX with hX | ⟨F, hn, hle⟩
  · exact ⟨HNFiltration.zero C X hX, fun i ↦ i.elim0⟩
  · exact ⟨F, fun i ↦ hle.trans (F.phase_mem_range C hn i).1⟩

/-- An object of phases below `t` has an HN filtration with all phases below `t`. -/
private lemma exists_hn_lt {t : ℝ} {X : C} (hX : σ.slicing.ltProp C t X) :
    ∃ F : HNFiltration C σ.slicing.P X, ∀ i, F.φ i < t := by
  rcases hX with hX | ⟨F, hn, hlt⟩
  · exact ⟨HNFiltration.zero C X hX, fun i ↦ i.elim0⟩
  · exact ⟨F, fun i ↦ (F.phase_mem_range C hn i).2.trans_lt hlt⟩

variable [IsTriangulated C]

/-- **The charge of the part of phases at least `t`.** For a distinguished triangle
`X₁ → X → X₂ → X₁⟦1⟧` with `X₁` of phases at least `t` and `X₂` of phases below `t`, and any HN
filtration `F` of `X`, `Z(X₁) = ∑_{φ_i ≥ t} Z(A_i)`. -/
theorem charge_eq_chargeGe {t : ℝ} {X₁ X X₂ : C} {f : X₁ ⟶ X} {g : X ⟶ X₂}
    {h : X₂ ⟶ X₁⟦(1 : ℤ)⟧} (hT : Triangle.mk f g h ∈ distTriang C)
    (h₁ : σ.slicing.geProp C t X₁) (h₂ : σ.slicing.ltProp C t X₂)
    (F : HNFiltration C σ.slicing.P X) : σ.charge X₁ = σ.chargeGe F t := by
  obtain ⟨F₁, hF₁⟩ := σ.exists_hn_ge h₁
  obtain ⟨F₂, hF₂⟩ := σ.exists_hn_lt h₂
  obtain ⟨FX, hn, hfirst, hsecond⟩ :=
    HNFiltration.exists_concat F₁ F₂ hT fun i j ↦ (hF₂ j).trans_le (hF₁ i)
  rw [σ.chargeGe_eq F FX, chargeGe, Fin.sum_eq_add_of_eq hn,
    σ.charge_postnikovTower_eq_sum F₁.toPostnikovTower]
  have hz : ∑ j : Fin F₂.n, (if t ≤ FX.φ ⟨F₁.n + j, by omega⟩ then
      σ.charge (FX.factor ⟨F₁.n + j, by omega⟩) else 0) = 0 :=
    Finset.sum_eq_zero fun j _ ↦ by
      rw [(hsecond j).1, ite_eq_right (not_le.mpr (hF₂ j))]
  rw [hz, add_zero]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  obtain ⟨hφ, ⟨e⟩⟩ := hfirst i
  rw [hφ, ite_eq_left (hF₁ i)]
  simp only [charge_def, classOf_iso C v e]

/-- The charge of any coreflection into `P(≥ t)` is the partial charge. -/
theorem charge_coreflection_eq_chargeGe {t : ℝ} {X₁ X : C} {ι : X₁ ⟶ X}
    (hι : (σ.slicing.geProp C t).IsCoreflection ι) (F : HNFiltration C σ.slicing.P X) :
    σ.charge X₁ = σ.chargeGe F t := by
  obtain ⟨Y₁, Y₂, f, g, h, hT, h₁, h₂⟩ := σ.slicing.exists_split_geProp_ltProp t X
  have hf := σ.slicing.isCoreflection_geProp_of_top hT h₁ h₂
  rw [← σ.charge_eq_chargeGe hT h₁ h₂ F]
  simp only [charge_def, classOf_iso C v (hι.isoOfIsCoreflection hf)]

/-! ### Jumps -/

/-- The charge of the HN factors of phase exactly `ψ`. -/
def jump {E : C} (F : HNFiltration C σ.slicing.P E) (ψ : ℝ) : ℂ :=
  ∑ i, if F.φ i = ψ then σ.charge (F.factor i) else 0

/-- Above a phase `ψ`, the finitely many phases of a finite set leave a gap. -/
private lemma exists_gap_above (S : Finset ℝ) (ψ : ℝ) :
    ∃ ε > 0, ∀ φ ∈ S, ψ < φ → ψ + ε ≤ φ := by
  classical
  by_cases hS : (S.filter (ψ < ·)).Nonempty
  · refine ⟨(S.filter (ψ < ·)).min' hS - ψ, ?_, fun φ hφ hψ ↦ ?_⟩
    · have := (Finset.mem_filter.mp ((S.filter (ψ < ·)).min'_mem hS)).2
      linarith
    · have := (S.filter (ψ < ·)).min'_le φ (Finset.mem_filter.mpr ⟨hφ, hψ⟩)
      linarith
  · refine ⟨1, one_pos, fun φ hφ hψ ↦ absurd ⟨φ, Finset.mem_filter.mpr ⟨hφ, hψ⟩⟩ hS⟩

omit [IsTriangulated C] in
/-- The jump of the partial charge at `ψ`, for a gap `ε` above `ψ` containing no phase of `F`. -/
lemma chargeGe_sub_chargeGe {E : C} (F : HNFiltration C σ.slicing.P E) {ψ ε : ℝ} (hε : 0 < ε)
    (hgap : ∀ i, ψ < F.φ i → ψ + ε ≤ F.φ i) :
    σ.chargeGe F ψ - σ.chargeGe F (ψ + ε) = σ.jump F ψ := by
  simp only [chargeGe, jump, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rcases lt_trichotomy (F.φ i) ψ with h | h | h
  · rw [ite_eq_right (by linarith), ite_eq_right (by linarith), ite_eq_right h.ne, sub_zero]
  · rw [ite_eq_left h.ge, ite_eq_right (by linarith), ite_eq_left h, sub_zero]
  · rw [ite_eq_left h.le, ite_eq_left (hgap i h), ite_eq_right h.ne', sub_self]

omit [IsTriangulated C] in
/-- A jump lies on the ray of its phase: it is a nonnegative multiple of `exp(iπψ)`. -/
lemma exists_jump_eq {E : C} (F : HNFiltration C σ.slicing.P E) (ψ : ℝ) :
    ∃ r : ℝ, 0 ≤ r ∧ σ.jump F ψ = (r : ℂ) * Complex.exp ((Real.pi * ψ : ℝ) * Complex.I) := by
  have key : ∀ i, ∃ r : ℝ, 0 ≤ r ∧ (if F.φ i = ψ then σ.charge (F.factor i) else 0) =
      (r : ℂ) * Complex.exp ((Real.pi * ψ : ℝ) * Complex.I) := fun i ↦ by
    by_cases hi : F.φ i = ψ
    · rw [ite_eq_left hi]
      by_cases hz : IsZero (F.factor i)
      · exact ⟨0, le_rfl, by simp [charge_isZero σ hz]⟩
      · obtain ⟨m, hm, hZ⟩ := σ.compat _ _ (F.semistable i) hz
        exact ⟨m, hm.le, by rw [hZ, hi]⟩
    · exact ⟨0, le_rfl, by simp [hi]⟩
  choose r hr he using key
  refine ⟨∑ i, r i, Finset.sum_nonneg fun i _ ↦ hr i, ?_⟩
  rw [jump, Complex.ofReal_sum, Finset.sum_mul]
  exact Finset.sum_congr rfl fun i _ ↦ he i

omit [IsTriangulated C] in
/-- The norm of a jump is the sum of the norms of the factors of that phase: the phases of an HN
filtration are distinct. -/
lemma norm_jump {E : C} (F : HNFiltration C σ.slicing.P E) (ψ : ℝ) :
    ‖σ.jump F ψ‖ = ∑ i, if F.φ i = ψ then ‖σ.charge (F.factor i)‖ else 0 := by
  classical
  by_cases h : ∃ i, F.φ i = ψ
  · obtain ⟨i₀, hi₀⟩ := h
    have hother : ∀ j, j ≠ i₀ → F.φ j ≠ ψ := fun j hj hjψ ↦
      hj (F.hφ.injective (hjψ.trans hi₀.symm))
    rw [jump, Finset.sum_eq_single i₀ (fun j _ hj ↦ by rw [ite_eq_right (hother j hj)])
        (by simp), ite_eq_left hi₀,
      Finset.sum_eq_single i₀ (fun j _ hj ↦ by rw [ite_eq_right (hother j hj)]) (by simp),
      ite_eq_left hi₀]
  · push Not at h
    simp [jump, h]

omit [IsTriangulated C] in
/-- **The mass from the jumps.** For any finite set `S` containing the phases of an HN filtration
`F` of `E`, `m(E) = ∑_{ψ ∈ S} |jump(ψ)|`. -/
theorem mass_eq_sum_norm_jump {E : C} (F : HNFiltration C σ.slicing.P E) (S : Finset ℝ)
    (hS : ∀ i, F.φ i ∈ S) : σ.mass E = ∑ ψ ∈ S, ‖σ.jump F ψ‖ := by
  classical
  simp only [σ.norm_jump F]
  rw [Finset.sum_comm, σ.mass_eq_sum F]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_ite_eq S (F.φ i) (fun _ ↦ ‖σ.charge (F.factor i)‖), ite_eq_left (hS i)]

/-! ### Flag reassembly -/

/-- **The partial charges are additive** when the triangle truncates compatibly at `t`. -/
theorem chargeGe_add_of_cutVanishes {U E Q : C} {u : U ⟶ E} {e : E ⟶ Q}
    {δ : Q ⟶ U⟦(1 : ℤ)⟧} (hT : Triangle.mk u e δ ∈ distTriang C) {t : ℝ}
    (ht : σ.slicing.CutVanishes t δ) (FU : HNFiltration C σ.slicing.P U)
    (FE : HNFiltration C σ.slicing.P E) (FQ : HNFiltration C σ.slicing.P Q) :
    σ.chargeGe FE t = σ.chargeGe FU t + σ.chargeGe FQ t := by
  obtain ⟨U₁, U₂, ιU, πU, εU, Q₁, ιQ, hU, hU₁, hU₂, hιQ, hd⟩ := ht
  obtain ⟨E₁, E₂, ιE, πE, εE, hE, hE₁, hE₂⟩ := σ.slicing.exists_split_geProp_ltProp t E
  have hιE := σ.slicing.isCoreflection_geProp_of_top hE hE₁ hE₂
  obtain ⟨a, b, c, hA, -, -, -⟩ :=
    ((σ.slicing.cut_criterion hT hU hU₁ hU₂ hιQ hιE).out 1 3).1 hd
  have hK := classOf_triangle C v _ hA
  have hZ : σ.charge E₁ = σ.charge U₁ + σ.charge Q₁ := by
    simp only [Triangle.mk_obj₁, Triangle.mk_obj₂, Triangle.mk_obj₃] at hK
    rw [charge_def, charge_def, charge_def, hK, map_add]
  rw [← σ.charge_eq_chargeGe hE hE₁ hE₂ FE, ← σ.charge_eq_chargeGe hU hU₁ hU₂ FU,
    ← σ.charge_coreflection_eq_chargeGe hιQ FQ, hZ]

/-- **Flag reassembly gives additive mass.** Let `U → E → Q →δ U⟦1⟧` be distinguished. If the cut
composite `d_t : Q_{≥t} → U_{<t}⟦1⟧` vanishes for every `t`, that is, if the HN filtrations of `U`
and `Q` reassemble to one of `E`, then `m(E) = m(U) + m(Q)`. -/
theorem mass_eq_add_of_forall_cutVanishes {U E Q : C} {u : U ⟶ E} {e : E ⟶ Q}
    {δ : Q ⟶ U⟦(1 : ℤ)⟧} (hT : Triangle.mk u e δ ∈ distTriang C)
    (hcut : ∀ t, σ.slicing.CutVanishes t δ) : σ.mass E = σ.mass U + σ.mass Q := by
  classical
  obtain ⟨FU⟩ := σ.slicing.hn_exists U
  obtain ⟨FE⟩ := σ.slicing.hn_exists E
  obtain ⟨FQ⟩ := σ.slicing.hn_exists Q
  let S : Finset ℝ :=
    Finset.univ.image FU.φ ∪ Finset.univ.image FE.φ ∪ Finset.univ.image FQ.φ
  have hSU : ∀ i, FU.φ i ∈ S := fun i ↦ by simp [S]
  have hSE : ∀ i, FE.φ i ∈ S := fun i ↦ by simp [S]
  have hSQ : ∀ i, FQ.φ i ∈ S := fun i ↦ by simp [S]
  have hjump : ∀ ψ, σ.jump FE ψ = σ.jump FU ψ + σ.jump FQ ψ := fun ψ ↦ by
    obtain ⟨ε, hε, hgap⟩ := exists_gap_above S ψ
    rw [← σ.chargeGe_sub_chargeGe FE hε fun i h ↦ hgap _ (hSE i) h,
      ← σ.chargeGe_sub_chargeGe FU hε fun i h ↦ hgap _ (hSU i) h,
      ← σ.chargeGe_sub_chargeGe FQ hε fun i h ↦ hgap _ (hSQ i) h,
      σ.chargeGe_add_of_cutVanishes hT (hcut ψ) FU FE FQ,
      σ.chargeGe_add_of_cutVanishes hT (hcut (ψ + ε)) FU FE FQ]
    ring
  rw [σ.mass_eq_sum_norm_jump FE S hSE, σ.mass_eq_sum_norm_jump FU S hSU,
    σ.mass_eq_sum_norm_jump FQ S hSQ, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun ψ _ ↦ ?_
  obtain ⟨r, hr, hrU⟩ := σ.exists_jump_eq FU ψ
  obtain ⟨r', hr', hrQ⟩ := σ.exists_jump_eq FQ ψ
  rw [hjump, hrU, hrQ, ← add_mul, ← Complex.ofReal_add, norm_mul, norm_mul, norm_mul,
    Complex.norm_exp_ofReal_mul_I, Complex.norm_real, Complex.norm_real, Complex.norm_real,
    Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hr, abs_of_nonneg hr',
    abs_of_nonneg (add_nonneg hr hr')]
  ring

/-! ### The converse: additive mass gives flag reassembly -/

/-- Below a phase `ψ`, the finitely many phases of a finite set leave a gap. -/
private lemma exists_gap_below (S : Finset ℝ) (ψ : ℝ) :
    ∃ ε > 0, ∀ φ ∈ S, φ < ψ → φ ≤ ψ - ε := by
  obtain ⟨ε, hε, h⟩ := exists_gap_above (S.image Neg.neg) (-ψ)
  exact ⟨ε, hε, fun φ hφ hlt ↦ by
    have := h (-φ) (Finset.mem_image_of_mem _ hφ) (by linarith)
    linarith⟩

omit [IsTriangulated C] in
/-- The part of an HN filtration above a cut `r` has phases at least `t` when the filtration has
no phase in `[r, t)`. -/
private lemma geProp_of_split {t r : ℝ} {X U : C} (FU : HNFiltration C σ.slicing.P U)
    (GX : HNFiltration C σ.slicing.P X) (hgt : ∀ j, r < GX.φ j)
    (horig : ∀ j : Fin GX.n, ∃ i : Fin FU.n, GX.φ j = FU.φ i)
    (hgap : ∀ i, FU.φ i < t → FU.φ i < r) : σ.slicing.geProp C t X := by
  by_cases hn : 0 < GX.n
  · refine σ.slicing.geProp_of_hn C GX t (fun j ↦ ?_) hn
    obtain ⟨i, hi⟩ := horig j
    by_contra hlt
    have := hgap i (hi ▸ not_le.mp hlt)
    have := hgt j
    rw [hi] at this
    linarith
  · exact Or.inl (GX.isZero_of_length_zero (by omega))

omit [IsTriangulated C] in
private lemma leProp_of_hn_le {r : ℝ} {Y : C} (GY : HNFiltration C σ.slicing.P Y)
    (hle : ∀ j, GY.φ j ≤ r) : σ.slicing.leProp C r Y := by
  by_cases hn : 0 < GY.n
  · exact σ.slicing.leProp_of_hn C GY r hle hn
  · exact Or.inl (GY.isZero_of_length_zero (by omega))

omit [IsTriangulated C] in
private lemma ltProp_of_leProp_of_lt {r t : ℝ} (hrt : r < t) {Y : C}
    (hY : σ.slicing.leProp C r Y) : σ.slicing.ltProp C t Y := by
  rcases hY with hY | ⟨F, hn, hle⟩
  · exact Or.inl hY
  · exact Or.inr ⟨F, hn, hle.trans_lt hrt⟩

/-- **Additive mass gives flag reassembly** (the converse of
`PreStabilityCondition.WithClassMap.mass_eq_add_of_forall_cutVanishes`). Let `U → E → Q →δ U⟦1⟧`
be distinguished. If `m(E) = m(U) + m(Q)`, then the cut composite
`d_t : Q_{≥t} → U_{<t}⟦1⟧` vanishes for every `t`.

The mass defect identity (`PreStabilityCondition.WithClassMap.mass_add_sub_eq_integral`) makes the
image `I⁰_r` of the connecting morphism `H⁰_r Q → H¹_r U` of every heart `P((r, r + 1])` an object
of phase `r + 1`. Cut `Q` at `r` and `U` at `r' < r`, both just below `t` with no phase of `Q` in
`[r, t)` and none of `U` in `[r', t)`. Then `H⁰_r` of the lower part of `U⟦1⟧` admits no map from
phase `r + 1`, so `H⁰_r(d_t) = 0`; since `Q_{≥t}` lies in degrees `≤ 0` and `U_{<t}⟦1⟧` in degrees
`≥ 0` for the heart at `r`, `d_t = 0`. The hypothesis that `Z` vanishes on no nonzero semistable
object is used: it makes `Im(e^{-iπr} Z) = 0` cut out phase `r + 1` in the heart. -/
theorem forall_cutVanishes_of_mass_eq_add {U E Q : C} {u : U ⟶ E} {e : E ⟶ Q}
    {δ : Q ⟶ U⟦(1 : ℤ)⟧} (hT : Triangle.mk u e δ ∈ distTriang C)
    (hm : σ.mass E = σ.mass U + σ.mass Q) (t : ℝ) : σ.slicing.CutVanishes t δ := by
  classical
  obtain ⟨FU⟩ := σ.slicing.hn_exists U
  obtain ⟨FQ⟩ := σ.slicing.hn_exists Q
  obtain ⟨ε, hε, hgap⟩ :=
    exists_gap_below (Finset.univ.image FU.φ ∪ Finset.univ.image FQ.φ) t
  let r' := t - ε / 2
  let r := t - ε / 4
  have hU : ∀ i, FU.φ i < t → FU.φ i < r' := fun i hi ↦ by
    have := hgap _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))) hi
    simp only [r']
    linarith
  have hQ : ∀ i, FQ.φ i < t → FQ.φ i < r := fun i hi ↦ by
    have := hgap _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))) hi
    simp only [r]
    linarith
  have hr't : r' < t := by simp only [r']; linarith
  have hrt : r < t := by simp only [r]; linarith
  have hr'r : r' < r := by simp only [r, r']; linarith
  obtain ⟨U₁, U₂, GU₁, GU₂, f, g, h, hTU, hGU₁, hGU₂, -, hGU₁orig⟩ := FU.exists_split_at_cutoff C r'
  obtain ⟨Q₁, Q₂, GQ₁, GQ₂, fQ, gQ, hQ', hTQ, hGQ₁, hGQ₂, -, hGQ₁orig⟩ :=
    FQ.exists_split_at_cutoff C r
  have hU₂ := σ.leProp_of_hn_le GU₂ hGU₂
  have hQ₂ := σ.leProp_of_hn_le GQ₂ hGQ₂
  have hQ₁ := σ.geProp_of_split FQ GQ₁ hGQ₁ hGQ₁orig hQ
  refine ⟨U₁, U₂, f, g, h, Q₁, fQ, hTU, σ.geProp_of_split FU GU₁ hGU₁ hGU₁orig hU,
    σ.ltProp_of_leProp_of_lt hr't hU₂, σ.slicing.isCoreflection_geProp_of_top hTQ hQ₁
      (σ.ltProp_of_leProp_of_lt hrt hQ₂), ?_⟩
  -- the cut composite is a map from degrees `≤ 0` to degrees `≥ 0` for the heart at `r`
  let tr := σ.slicing.toTStructure' C r
  have hQ₁gt : σ.slicing.gtProp C r Q₁ := by
    by_cases hn : 0 < GQ₁.n
    · exact σ.slicing.gtProp_of_hn C GQ₁ r hGQ₁ hn
    · exact Or.inl (GQ₁.isZero_of_length_zero (by omega))
  have : tr.IsLE Q₁ 0 := (σ.slicing.toTStructure_isLE_iff C r Q₁ 0).2 (by simpa using hQ₁gt)
  have hU₂sh : σ.slicing.ltProp C (r + 1) (U₂⟦(1 : ℤ)⟧) := by
    simpa using σ.slicing.ltProp_shift C r U₂ 1 (σ.ltProp_of_leProp_of_lt hr'r hU₂)
  have : tr.IsGE (U₂⟦(1 : ℤ)⟧) 0 := (σ.slicing.toTStructure_isGE_iff C r _ 0).2 (by
    simpa using σ.slicing.leProp_of_ltProp C _ hU₂sh)
  apply tr.eq_zero_of_homology₀_map_eq_zero (σ.slicing.HeartCat C r)
  -- `H⁰_r(δ)` factors through `I⁰_r`, an object of phase `r + 1`
  let T := Triangle.mk u e δ
  let H := σ.slicing.heartHomology C r
  have hI : σ.slicing.P (r + 1) (σ.slicing.connectingImage C r T 0).obj :=
    (σ.slicing.weight_eq_zero_iff_of_heartProp (σ.heartWeight r)
      (fun _ _ h₁ h₂ hP hE ↦ σ.heartWeight_pos h₁ h₂ hP hE)
      (fun _ hP ↦ σ.heartWeight_eq_zero_of_top hP)
      (σ.slicing.connectingImage C r T 0).property).1
      (σ.heartWeight_connectingImage_eq_zero_of_mass_eq T hT
        (by simpa [T, add_comm] using hm) r 0)
  have h0 : image.ι (H.homologySequenceδ T 0 1 rfl) ≫ (H.shift 1).map g = 0 :=
    σ.slicing.heartHomology_hom_eq_zero C hI hU₂sh _
  have hz : H.homologySequenceδ T 0 1 rfl ≫ (H.shift 1).map g = 0 := by
    rw [← image.fac (H.homologySequenceδ T 0 1 rfl), Category.assoc, h0, comp_zero]
  have hz' : H.map ((shiftFunctorZero C ℤ).hom.app Q ≫ δ) ≫ H.map (g⟦(1 : ℤ)⟧') = 0 := by
    have := hz
    rwa [Slicing.homologySequenceδ_zero] at this
  change H.map (fQ ≫ δ ≫ g⟦(1 : ℤ)⟧') = 0
  calc H.map (fQ ≫ δ ≫ g⟦(1 : ℤ)⟧') = H.map fQ ≫ H.map ((shiftFunctorZero C ℤ).inv.app Q) ≫
        (H.map ((shiftFunctorZero C ℤ).hom.app Q ≫ δ) ≫ H.map (g⟦(1 : ℤ)⟧')) := by
        simp only [← Functor.map_comp]
        congr 1
        simp
    _ = 0 := by rw [hz', comp_zero, comp_zero]

/-- **Flag reassembly iff mass additivity**: for a distinguished
triangle `U → E → Q →δ U⟦1⟧`, the cut composites `d_t` vanish for every `t` exactly when
`m(E) = m(U) + m(Q)`. -/
theorem forall_cutVanishes_iff_mass_eq_add {U E Q : C} {u : U ⟶ E} {e : E ⟶ Q}
    {δ : Q ⟶ U⟦(1 : ℤ)⟧} (hT : Triangle.mk u e δ ∈ distTriang C) :
    (∀ t, σ.slicing.CutVanishes t δ) ↔ σ.mass E = σ.mass U + σ.mass Q :=
  ⟨σ.mass_eq_add_of_forall_cutVanishes hT, σ.forall_cutVanishes_of_mass_eq_add hT⟩

end PreStabilityCondition.WithClassMap

end CategoryTheory.Triangulated
