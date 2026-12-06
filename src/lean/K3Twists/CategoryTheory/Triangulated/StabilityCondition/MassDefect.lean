/-
Copyright (c) 2026 Chris Dare. All rights reserved.
Released under the MIT license.
-/
import K3Twists.CategoryTheory.Triangulated.StabilityCondition.Foundation.OneUnitOfWeight
import K3Twists.CategoryTheory.Triangulated.StabilityCondition.Mass
import K3Twists.CategoryTheory.Triangulated.StabilityCondition.Weak.Foundation.Slicing.Heart
import K3Twists.CategoryTheory.Triangulated.TStructure.Homology
import Mathlib.Algebra.Homology.ShortComplex.Abelian
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-!
# The mass defect on the family of hearts

Let `σ = (P, Z)` be a prestability condition on a triangulated category. For `a ∈ ℝ` the heart
`P((a, a + 1])` of the t-structure `Slicing.toTStructure'` has a homological cohomology functor
`H⁰_a` (`Slicing.heartHomology`, from `TStructure.homology₀`), with `Hᵏ_a X = H⁰_a(X⟦k⟧)`, and the
weight `ℓ_a = Im(e^{-iπa} Z)` (`PreStabilityCondition.WithClassMap.heartWeight`) is additive and
nonnegative on the heart. This file proves the **mass defect identity**: for a distinguished
triangle `T₁ → T₂ → T₃ → T₁⟦1⟧`,

  `m(T₁) + m(T₃) - m(T₂) = π ∫₀¹ Σ_k ℓ_a(I^k_a) da`
  (`PreStabilityCondition.WithClassMap.mass_add_sub_eq_integral`),

where `I^k_a ⊆ H^{k+1}_a(T₁)` is the image of the connecting morphism `Hᵏ_a(T₃) → H^{k+1}_a(T₁)`
(`Slicing.connectingImage`). Its inequality case is Ikeda subadditivity,
`m(T₂) ≤ m(T₁) + m(T₃)` (`PreStabilityCondition.WithClassMap.massSubadditive`; Ikeda,
arXiv:1612.00995, Proposition 3.3), and its vanishing case gives the converse of flag reassembly
(`PreStabilityCondition.WithClassMap.forall_cutVanishes_of_mass_eq_add`).

The proof has three steps.

* **The weight of `Hᵏ_a`.** The charge of `H⁰_a Y` is the charge of the HN factors of `Y` with
  phases in `(a, a + 1]` (`PreStabilityCondition.WithClassMap.charge_heartHomology_obj`): weighted
  charges `Σ_i w(φ_i) Z(A_i)` split along phase cuts
  (`PreStabilityCondition.WithClassMap.weightedCharge_add_of_triangle`). A factor of phase `φ`
  lands in exactly one `Hᵏ_a`, with `ℓ_a = |Z| |sin(π(φ - a))|`, so
  `Σ_k ℓ_a(Hᵏ_a E) = L_a(E) := Σ_i |Z(A_i)| |sin(π(φ_i - a))|`
  (`PreStabilityCondition.WithClassMap.finsum_heartWeight_heartHomology_shift`).
* **The long exact sequence.** In each degree, `ℓ_a(Hᵏ T₁) + ℓ_a(Hᵏ T₃) - ℓ_a(Hᵏ T₂) =
  ℓ_a(I^{k-1}_a) + ℓ_a(I^k_a)`, since `ℓ_a` is additive
  (`PreStabilityCondition.WithClassMap.heartWeight_add_sub_eq`). Summing,
  `L_a(T₁) + L_a(T₃) - L_a(T₂) = 2 Σ_k ℓ_a(I^k_a)`
  (`PreStabilityCondition.WithClassMap.sinMass_add_sub_eq`).
* **Integration.** `∫₀¹ |sin(π(φ - a))| da = 2/π` for every `φ`
  (`PreStabilityCondition.WithClassMap.integral_abs_sin_pi_mul_sub`), so
  `∫₀¹ L_a(E) da = (2/π) m(E)` (`PreStabilityCondition.WithClassMap.integral_sinMass`).

The integrand `a ↦ L_a(T₁) + L_a(T₃) - L_a(T₂)` is continuous, nonnegative and of period one, so
equality of masses makes it vanish at every `a`, and with it every `ℓ_a(I^k_a)`
(`PreStabilityCondition.WithClassMap.heartWeight_connectingImage_eq_zero_of_mass_eq`). The
identity uses neither the support property nor local finiteness.

## Main definitions

* `Slicing.heartHomology`: the functor `H⁰_a : C ⥤ P((a, a + 1])`, homological, with the
  tautological shift sequence.
* `Slicing.connectingImage`: the image `I^k_a` of a connecting morphism.
* `PreStabilityCondition.WithClassMap.weightedCharge`: `Σ_i w(φ_i) Z(A_i)` over an HN filtration.
* `PreStabilityCondition.WithClassMap.sinMass`: the sine-weighted mass `L_a`.

## Main results

* `PreStabilityCondition.WithClassMap.mass_add_sub_eq_integral`: the mass defect identity.
* `PreStabilityCondition.WithClassMap.sinMass_add_sub_eq`: its pointwise form on one heart.
* `PreStabilityCondition.WithClassMap.massSubadditive`,
  `PreStabilityCondition.WithClassMap.mass_le_add_of_distTriang`: Ikeda subadditivity.
* `PreStabilityCondition.WithClassMap.heartWeight_connectingImage_eq_zero_of_mass_eq`: equality of
  masses kills the connecting images.
* `Slicing.heartHomology_hom_eq_zero`, `Slicing.homologySequenceδ_zero`: the facts about `H⁰_a`
  that the converse of flag reassembly uses.

## References

* T. Bridgeland, *Stability conditions on triangulated categories*, arXiv:math/0212237, §3
  (the t-structures of a slicing).
* A. Beilinson, J. Bernstein, P. Deligne, *Faisceaux pervers*, Théorème 1.3.6 (`H⁰` is
  cohomological).
* A. Ikeda, *Mass growth of objects and categorical entropy*, arXiv:1612.00995, Proposition 3.3
  (the inequality).

The identity itself has no published proof that this library cites, and no human review.

## Tags

mass, stability condition, heart, t-structure, long exact sequence, Crofton formula
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open scoped ZeroObject

universe u v u'

namespace CategoryTheory.Triangulated

variable {C : Type u} [Category.{v} C] [HasZeroObject C] [HasShift C ℤ]
  [Preadditive C] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]

/-! ### `H⁰` of the hearts of a slicing -/

section Heart

variable [IsTriangulated C] (C)

/-- The cohomology functor `H⁰_a : C ⥤ P((a, a + 1])` of the t-structure of a slicing at `a`. -/
abbrev Slicing.heartHomology (s : Slicing C) (a : ℝ) : C ⥤ s.HeartCat C a :=
  (s.toTStructure' C a).homology₀ (s.HeartCat C a)

instance Slicing.heartHomology_isHomological (s : Slicing C) (a : ℝ) :
    (s.heartHomology C a).IsHomological :=
  (s.toTStructure' C a).isHomological_homology₀ (s.HeartCat C a)

/-- The tautological shift sequence: `Hᵏ_a X = H⁰_a (X⟦k⟧)`. -/
instance Slicing.heartHomologyShiftSequence (s : Slicing C) (a : ℝ) :
    (s.heartHomology C a).ShiftSequence ℤ :=
  Functor.ShiftSequence.tautological _ _

/-- The image `I^k_a ⊆ H^{k+1}_a(T₁)` of the connecting morphism `Hᵏ_a(T₃) → H^{k+1}_a(T₁)` of
the long exact sequence of the heart `P((a, a + 1])`. -/
abbrev Slicing.connectingImage (s : Slicing C) (a : ℝ) (T : Triangle C) (k : ℤ) :
    s.HeartCat C a :=
  image ((s.heartHomology C a).homologySequenceδ T k (k + 1) rfl)

/-- In degree zero the connecting morphism of the long exact sequence is `H⁰_a` of the third
morphism of the triangle. -/
lemma Slicing.homologySequenceδ_zero (s : Slicing C) (a : ℝ) (T : Triangle C) :
    (s.heartHomology C a).homologySequenceδ T 0 1 rfl =
      (s.heartHomology C a).map ((shiftFunctorZero C ℤ).hom.app T.obj₃ ≫ T.mor₃) := by
  change (s.heartHomology C a).map (T.mor₃⟦(0 : ℤ)⟧') ≫
      (𝟙 _ ≫ (s.heartHomology C a).map
        ((shiftFunctorAdd' C (1 : ℤ) 0 1 (add_zero 1)).inv.app T.obj₁)) = _
  rw [shiftFunctorAdd'_add_zero_inv_app, Category.id_comp, ← Functor.map_comp]
  congr 1
  exact (shiftFunctorZero C ℤ).hom.naturality T.mor₃

/-- **No maps from phase `a + 1` into `H⁰_a W` when `W` has phases below `a + 1`.** Let `X` be an
object of the heart of phase `a + 1` and `W` an object with phases `< a + 1`. Then every morphism
`X ⟶ H⁰_a W` vanishes. -/
theorem Slicing.heartHomology_hom_eq_zero (s : Slicing C) {a : ℝ} {X : s.HeartCat C a}
    (hX : s.P (a + 1) X.obj) {W : C} (hW : s.ltProp C (a + 1) W)
    (f : X ⟶ (s.heartHomology C a).obj W) : f = 0 := by
  let t := s.toTStructure' C a
  have hW' : t.IsGE W 0 := (s.toTStructure_isGE_iff C a W 0).2 (by
    simpa using s.leProp_of_ltProp C _ hW)
  have hX' : t.IsLE X.obj 0 := (s.toTStructure_isLE_iff C a X.obj 0).2 (by simpa using X.property.1)
  let e : ((s.heartHomology C a).obj W).obj ≅ (t.truncLE 0).obj ((t.truncGE 0).obj W) :=
    (t.homology₀CompιHeartIso (s.HeartCat C a)).app W
  have hg : f.hom ≫ e.hom ≫ (t.truncLEι 0).app ((t.truncGE 0).obj W) ≫
      inv ((t.truncGEπ 0).app W) = 0 := by
    rcases hW with hW | ⟨FW, hn, hlt⟩
    · exact hW.eq_of_tgt _ _
    · exact s.hom_eq_zero_of_phase_gap C (HNFiltration.single C X.obj (a + 1) hX) FW
        (fun _ j ↦ (FW.phase_mem_range C hn j).2.trans_lt hlt) _
  have h₁ : (f.hom ≫ e.hom) ≫ (t.truncLEι 0).app ((t.truncGE 0).obj W) =
      0 ≫ (t.truncLEι 0).app ((t.truncGE 0).obj W) := by
    rw [zero_comp, ← cancel_mono (inv ((t.truncGEπ 0).app W)), zero_comp]
    simpa only [Category.assoc] using hg
  have h₂ := t.to_truncLE_obj_ext h₁
  refine ObjectProperty.hom_ext _ ?_
  rw [← cancel_mono e.hom]
  simpa using h₂

end Heart


/-! ### Additive functions on an exact sequence -/

section Additive

variable {A : Type*} [Category A] [Abelian A] (w : A → ℝ)

/-- For a function `w` on an abelian category, invariant under isomorphism and additive on short
exact sequences, `w(X₂) = w(im f) + w(im g)` on an exact sequence `X₁ →f X₂ →g X₃`. -/
private theorem additive_X₂_eq_add_image (hiso : ∀ {X Y : A}, (X ≅ Y) → w X = w Y)
    (hadd : ∀ S : ShortComplex A, S.ShortExact → w S.X₂ = w S.X₁ + w S.X₃)
    {S : ShortComplex A} (hS : S.Exact) : w S.X₂ = w (image S.f) + w (image S.g) := by
  let T : ShortComplex A := ShortComplex.mk (kernel.ι S.g) (factorThruImage S.g) (by
    rw [← cancel_mono (image.ι S.g), Category.assoc, image.fac, kernel.condition, zero_comp])
  have hT' : (ShortComplex.mk (kernel.ι S.g) S.g (kernel.condition S.g)).Exact :=
    ShortComplex.exact_of_f_is_kernel _ (kernelIsKernel S.g)
  let φ : T ⟶ ShortComplex.mk (kernel.ι S.g) S.g (kernel.condition S.g) :=
    { τ₁ := 𝟙 _, τ₂ := 𝟙 _, τ₃ := image.ι S.g }
  have hTex : T.Exact := (ShortComplex.exact_iff_of_epi_of_isIso_of_mono φ).2 hT'
  have hTse : T.ShortExact := { exact := hTex }
  rw [hadd T hTse]
  congr 1
  have := hS.epi_kernelLift
  have : StrongEpi (kernel.lift S.g S.f S.zero) := strongEpi_of_epi _
  exact hiso (image.isoStrongEpiMono _ _ (kernel.lift_ι S.g S.f S.zero))

end Additive

namespace PreStabilityCondition.WithClassMap

variable {Λ : Type u'} [AddCommGroup Λ] {v : K₀ C →+ Λ} (σ : WithClassMap C v)

/-! ### Weighted charges -/

/-- The weighted charge `Σ_i w(φ_i) Z(A_i)` of an HN filtration with factors `A_i` of phases
`φ_i`. -/
def weightedCharge (w : ℝ → ℂ) {E : C} (F : HNFiltration C σ.slicing.P E) : ℂ :=
  ∑ i, w (F.φ i) * σ.charge (F.factor i)

/-- The weighted charge does not depend on the HN filtration. -/
lemma weightedCharge_eq (w : ℝ → ℂ) {E : C} (F G : HNFiltration C σ.slicing.P E) :
    σ.weightedCharge w F = σ.weightedCharge w G :=
  HNFiltration.sum_factor_eq σ.slicing (fun φ X ↦ w φ * σ.charge X)
    (fun _ _ _ e ↦ by simp only [charge_def, classOf_iso C v e])
    (fun _ _ hX ↦ by simp [charge_isZero σ hX]) F G

/-- With weight one, the weighted charge is the charge. -/
lemma charge_eq_weightedCharge_one {E : C} (F : HNFiltration C σ.slicing.P E) :
    σ.charge E = σ.weightedCharge (fun _ ↦ 1) F := by
  simp only [weightedCharge, one_mul]
  exact σ.charge_postnikovTower_eq_sum F.toPostnikovTower

private lemma exists_hn_gt {t : ℝ} {X : C} (hX : σ.slicing.gtProp C t X) :
    ∃ F : HNFiltration C σ.slicing.P X, ∀ i, t < F.φ i := by
  rcases hX with hX | ⟨F, hn, hlt⟩
  · exact ⟨HNFiltration.zero C X hX, fun i ↦ i.elim0⟩
  · exact ⟨F, fun i ↦ hlt.trans_le (F.phase_mem_range C hn i).1⟩

private lemma exists_hn_le {t : ℝ} {X : C} (hX : σ.slicing.leProp C t X) :
    ∃ F : HNFiltration C σ.slicing.P X, ∀ i, F.φ i ≤ t := by
  rcases hX with hX | ⟨F, hn, hle⟩
  · exact ⟨HNFiltration.zero C X hX, fun i ↦ i.elim0⟩
  · exact ⟨F, fun j ↦ (F.phase_mem_range C hn j).2.trans hle⟩

/-- On an object of phases `> t`, the weighted charge only sees the weight on `(t, ∞)`. -/
lemma weightedCharge_congr_of_gtProp {t : ℝ} {X : C} (hX : σ.slicing.gtProp C t X)
    {w w' : ℝ → ℂ} (hw : ∀ φ, t < φ → w φ = w' φ) (F : HNFiltration C σ.slicing.P X) :
    σ.weightedCharge w F = σ.weightedCharge w' F := by
  obtain ⟨G, hG⟩ := σ.exists_hn_gt hX
  rw [σ.weightedCharge_eq w F G, σ.weightedCharge_eq w' F G]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [hw _ (hG i)]

/-- On an object of phases `≤ t`, the weighted charge only sees the weight on `(-∞, t]`. -/
lemma weightedCharge_congr_of_leProp {t : ℝ} {X : C} (hX : σ.slicing.leProp C t X)
    {w w' : ℝ → ℂ} (hw : ∀ φ, φ ≤ t → w φ = w' φ) (F : HNFiltration C σ.slicing.P X) :
    σ.weightedCharge w F = σ.weightedCharge w' F := by
  obtain ⟨G, hG⟩ := σ.exists_hn_le hX
  rw [σ.weightedCharge_eq w F G, σ.weightedCharge_eq w' F G]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [hw _ (hG i)]

/-- **Weighted charges split along a phase cut.** For a distinguished triangle
`X₁ → X → X₂ → X₁⟦1⟧` with `X₁` of phases `> t` and `X₂` of phases `≤ t`, every weighted charge
of `X` is the sum of those of `X₁` and `X₂`. -/
theorem weightedCharge_add_of_triangle [IsTriangulated C] {t : ℝ} {X₁ X X₂ : C} {f : X₁ ⟶ X}
    {g : X ⟶ X₂} {h : X₂ ⟶ X₁⟦(1 : ℤ)⟧} (hT : Triangle.mk f g h ∈ distTriang C)
    (h₁ : σ.slicing.gtProp C t X₁) (h₂ : σ.slicing.leProp C t X₂) (w : ℝ → ℂ)
    (F₁ : HNFiltration C σ.slicing.P X₁) (F : HNFiltration C σ.slicing.P X)
    (F₂ : HNFiltration C σ.slicing.P X₂) :
    σ.weightedCharge w F = σ.weightedCharge w F₁ + σ.weightedCharge w F₂ := by
  obtain ⟨G₁, hG₁⟩ := σ.exists_hn_gt h₁
  obtain ⟨G₂, hG₂⟩ := σ.exists_hn_le h₂
  obtain ⟨G, hn, hfirst, hsecond⟩ :=
    HNFiltration.exists_concat G₁ G₂ hT fun i j ↦ (hG₂ j).trans_lt (hG₁ i)
  rw [σ.weightedCharge_eq w F G, σ.weightedCharge_eq w F₁ G₁, σ.weightedCharge_eq w F₂ G₂,
    weightedCharge, Fin.sum_eq_add_of_eq hn]
  congr 1
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    obtain ⟨hφ, ⟨e⟩⟩ := hfirst i
    rw [hφ]
    simp only [charge_def, classOf_iso C v e]
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    obtain ⟨hφ, ⟨e⟩⟩ := hsecond j
    rw [hφ]
    simp only [charge_def, classOf_iso C v e]

/-! ### The charge of `H⁰_a` -/

/-- The weight of the window `(a, a + 1]`. -/
def windowWeight (a φ : ℝ) : ℂ :=
  if a < φ ∧ φ ≤ a + 1 then 1 else 0

variable [IsTriangulated C]

/-- **The charge of `H⁰_a Y`** is the charge of the HN factors of `Y` with phases in
`(a, a + 1]`. -/
theorem charge_heartHomology_obj (a : ℝ) {Y : C} (F : HNFiltration C σ.slicing.P Y) :
    σ.charge ((σ.slicing.heartHomology C a).obj Y).obj = σ.weightedCharge (windowWeight a) F := by
  let t := σ.slicing.toTStructure' C a
  let e : ((σ.slicing.heartHomology C a).obj Y).obj ≅ (t.truncLE 0).obj ((t.truncGE 0).obj Y) :=
    (t.homology₀CompιHeartIso (σ.slicing.HeartCat C a)).app Y
  rw [charge_def, classOf_iso C v e, ← charge_def]
  let W := (t.truncGE 0).obj Y
  let V := (t.truncLE 0).obj W
  obtain ⟨FW⟩ := σ.slicing.hn_exists W
  obtain ⟨FV⟩ := σ.slicing.hn_exists V
  obtain ⟨Flt⟩ := σ.slicing.hn_exists ((t.truncLT 0).obj Y)
  obtain ⟨Fgt⟩ := σ.slicing.hn_exists ((t.truncGT 0).obj W)
  have hlt : σ.slicing.gtProp C (a + 1) ((t.truncLT 0).obj Y) := by
    have : t.IsLE ((t.truncLT 0).obj Y) (-1) := t.isLE_truncLT_obj ..
    have h := (σ.slicing.toTStructure_isLE_iff C a _ (-1)).mp this
    rwa [show a - ((-1 : ℤ) : ℝ) = a + 1 by push_cast; ring] at h
  have hW : σ.slicing.leProp C (a + 1) W := by
    have h := (σ.slicing.toTStructure_isGE_iff C a W 0).mp (inferInstanceAs (t.IsGE W 0))
    rwa [show a + 1 - ((0 : ℤ) : ℝ) = a + 1 by simp] at h
  have hV : σ.slicing.gtProp C a V := by
    have h := (σ.slicing.toTStructure_isLE_iff C a V 0).mp (inferInstanceAs (t.IsLE V 0))
    rwa [show a - ((0 : ℤ) : ℝ) = a by simp] at h
  have hV' : σ.slicing.leProp C (a + 1) V := by
    have : t.IsGE W 0 := inferInstance
    have h := (σ.slicing.toTStructure_isGE_iff C a V 0).mp (inferInstanceAs (t.IsGE V 0))
    rwa [show a + 1 - ((0 : ℤ) : ℝ) = a + 1 by simp] at h
  have hgt : σ.slicing.leProp C a ((t.truncGT 0).obj W) := by
    have h := (σ.slicing.toTStructure_isGE_iff C a ((t.truncGT 0).obj W) 1).mp
      (t.isGE_truncGT_obj W 0 1)
    rwa [show a + 1 - ((1 : ℤ) : ℝ) = a by push_cast; ring] at h
  have h₁ := σ.weightedCharge_add_of_triangle (t.triangleLTGE_distinguished 0 Y) hlt hW
    (windowWeight a) Flt F FW
  have h₂ := σ.weightedCharge_add_of_triangle (t.triangleLEGT_distinguished 0 W) hV hgt
    (windowWeight a) FV FW Fgt
  have h₃ : σ.weightedCharge (windowWeight a) Flt = 0 := by
    rw [σ.weightedCharge_congr_of_gtProp hlt (w' := fun _ ↦ 0)
      (fun φ hφ ↦ by simp [windowWeight, hφ.not_ge]) Flt]
    simp [weightedCharge]
  have h₄ : σ.weightedCharge (windowWeight a) Fgt = 0 := by
    rw [σ.weightedCharge_congr_of_leProp hgt (w' := fun _ ↦ 0)
      (fun φ hφ ↦ by simp [windowWeight, hφ.not_gt]) Fgt]
    simp [weightedCharge]
  have h₅ : σ.charge V = σ.weightedCharge (windowWeight a) FV := by
    rw [σ.charge_eq_weightedCharge_one FV,
      σ.weightedCharge_congr_of_gtProp hV (w' := fun φ ↦ if a < φ then 1 else 0)
        (fun φ hφ ↦ by simp [hφ]) FV,
      σ.weightedCharge_congr_of_leProp hV' (w' := windowWeight a)
        (fun φ hφ ↦ by simp [windowWeight, hφ]) FV]
  rw [h₁, h₃, zero_add, h₂, h₄, add_zero]
  exact h₅

/-! ### The weight of `Hᵏ_a` -/

omit [IsTriangulated C] in
/-- The weight `ℓ_a = Im(e^{-iπa} Z)` is the imaginary part of the rotated charge. -/
lemma heartWeight_apply (a : ℝ) (E : C) :
    σ.heartWeight a (K₀.of C E) =
      (Complex.exp (↑(-(Real.pi * a)) * Complex.I) * σ.charge E).im :=
  rfl

omit [IsTriangulated C] in
/-- On a semistable object of phase `ψ`, `ℓ_a = |Z| sin(π(ψ - a))`. -/
lemma heartWeight_eq_norm_mul_sin {ψ : ℝ} {X : C} (hP : σ.slicing.P ψ X) (a : ℝ) :
    σ.heartWeight a (K₀.of C X) = ‖σ.charge X‖ * Real.sin (Real.pi * (ψ - a)) := by
  by_cases hX : IsZero X
  · simp [heartWeight_apply, σ.charge_isZero hX]
  obtain ⟨m, hm, hZ⟩ := σ.compat ψ X hP hX
  have hnorm : ‖σ.charge X‖ = m := by
    rw [hZ, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos hm]
  have hrot : Complex.exp (↑(-(Real.pi * a)) * Complex.I) *
      ((m : ℂ) * Complex.exp ((Real.pi * ψ : ℝ) * Complex.I)) =
      (m : ℂ) * Complex.exp ((Real.pi * (ψ - a) : ℝ) * Complex.I) := by
    rw [mul_left_comm, ← Complex.exp_add]
    congr 2
    push_cast
    ring
  rw [hnorm, heartWeight_apply, hZ, hrot, Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_im]

omit [IsTriangulated C] in
lemma norm_charge_shift (X : C) (k : ℤ) : ‖σ.charge (X⟦k⟧)‖ = ‖σ.charge X‖ := by
  rw [charge_def, charge_def, classOf, classOf, K₀.of_shift_int, map_zsmul, map_zsmul,
    zsmul_eq_mul, norm_mul]
  simp

omit [IsTriangulated C] in
/-- The weight of a window-weighted charge: the sum of `|Z(A_i)| sin(π(φ_i - a))` over the
factors with phases in `(a, a + 1]`. -/
lemma im_exp_mul_weightedCharge_windowWeight (a : ℝ) {E : C}
    (F : HNFiltration C σ.slicing.P E) :
    (Complex.exp (↑(-(Real.pi * a)) * Complex.I) * σ.weightedCharge (windowWeight a) F).im =
      ∑ i, if a < F.φ i ∧ F.φ i ≤ a + 1 then
        ‖σ.charge (F.factor i)‖ * Real.sin (Real.pi * (F.φ i - a)) else 0 := by
  rw [weightedCharge, Finset.mul_sum, Complex.im_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  unfold windowWeight
  split_ifs with h
  · rw [one_mul, ← heartWeight_apply, σ.heartWeight_eq_norm_mul_sin (F.semistable i)]
  · simp

/-- **The weight of `Hᵏ_a Y`**: the sum of `|Z(A_i)| sin(π(φ_i + k - a))` over the HN factors
`A_i` of `Y` with `φ_i + k ∈ (a, a + 1]`. -/
theorem heartWeight_heartHomology_shift (a : ℝ) {Y : C} (F : HNFiltration C σ.slicing.P Y)
    (k : ℤ) :
    σ.heartWeight a (K₀.of C (((σ.slicing.heartHomology C a).shift k).obj Y).obj) =
      ∑ i, if a < F.φ i + k ∧ F.φ i + k ≤ a + 1 then
        ‖σ.charge (F.factor i)‖ * Real.sin (Real.pi * (F.φ i + k - a)) else 0 := by
  change σ.heartWeight a (K₀.of C ((σ.slicing.heartHomology C a).obj (Y⟦k⟧)).obj) = _
  rw [heartWeight_apply, σ.charge_heartHomology_obj a (F.shift C σ.slicing k),
    σ.im_exp_mul_weightedCharge_windowWeight a]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  change (if a < F.φ i + k ∧ F.φ i + k ≤ a + 1 then
      ‖σ.charge ((F.factor i)⟦k⟧)‖ * Real.sin (Real.pi * (F.φ i + k - a)) else 0) = _
  rw [σ.norm_charge_shift]

/-! ### The sine-weighted mass -/

omit [IsTriangulated C] in
/-- `|sin(π(φ + k - a))| = |sin(π(φ - a))|`, and the sine is nonnegative on the window. -/
lemma sin_window_eq_abs {a φ : ℝ} {k : ℤ} (h : a < φ + k ∧ φ + k ≤ a + 1) :
    Real.sin (Real.pi * (φ + k - a)) = |Real.sin (Real.pi * (φ - a))| := by
  have hnn : 0 ≤ Real.sin (Real.pi * (φ + k - a)) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by nlinarith [Real.pi_pos]) (by nlinarith [Real.pi_pos])
  have hk : Real.sin (Real.pi * (φ + k - a)) = (-1) ^ k * Real.sin (Real.pi * (φ - a)) := by
    rw [← Real.sin_add_int_mul_pi]
    ring_nf
  rw [← abs_of_nonneg hnn, hk, abs_mul, abs_zpow, abs_neg, abs_one, one_zpow, one_mul]

omit [IsTriangulated C] in
/-- The unique `k` with `φ + k ∈ (a, a + 1]` is `⌊a + 1 - φ⌋`. -/
lemma window_iff_eq_floor {a φ : ℝ} {k : ℤ} :
    (a < φ + k ∧ φ + k ≤ a + 1) ↔ k = ⌊a + 1 - φ⌋ := by
  rw [eq_comm, Int.floor_eq_iff]
  constructor
  · rintro ⟨h₁, h₂⟩
    constructor <;> linarith
  · rintro ⟨h₁, h₂⟩
    constructor <;> linarith

/-- The **sine-weighted mass** `L_a(E) = Σ_i |Z(A_i)| |sin(π(φ_i - a))|` over the HN factors
`A_i` of `E`, of phases `φ_i`. -/
def sinMass (a : ℝ) (E : C) : ℝ :=
  ∑ i, ‖σ.charge ((σ.slicing.hn_exists E).some.factor i)‖ *
    |Real.sin (Real.pi * ((σ.slicing.hn_exists E).some.φ i - a))|

omit [IsTriangulated C] in
/-- The sine-weighted mass is the sum over any HN filtration. -/
theorem sinMass_eq_sum (a : ℝ) {E : C} (F : HNFiltration C σ.slicing.P E) :
    σ.sinMass a E = ∑ i, ‖σ.charge (F.factor i)‖ * |Real.sin (Real.pi * (F.φ i - a))| :=
  HNFiltration.sum_factor_eq σ.slicing
    (fun φ X ↦ ‖σ.charge X‖ * |Real.sin (Real.pi * (φ - a))|)
    (fun _ _ _ e ↦ by simp only [charge_def, classOf_iso C v e])
    (fun _ _ hX ↦ by simp [charge_isZero σ hX]) _ F

/-- **The weights of the cohomology objects add up to the sine-weighted mass**:
`Σ_k ℓ_a(Hᵏ_a E) = L_a(E)`. The sum is finite. -/
theorem finsum_heartWeight_heartHomology_shift (a : ℝ) (E : C) :
    ∑ᶠ k : ℤ, σ.heartWeight a (K₀.of C (((σ.slicing.heartHomology C a).shift k).obj E).obj) =
      σ.sinMass a E := by
  classical
  obtain ⟨F⟩ := σ.slicing.hn_exists E
  let S : Finset ℤ := Finset.univ.image fun i ↦ ⌊a + 1 - F.φ i⌋
  have hsupp : (Function.support fun k : ℤ ↦ σ.heartWeight a
      (K₀.of C (((σ.slicing.heartHomology C a).shift k).obj E).obj)) ⊆ S := by
    intro k hk
    rw [Function.mem_support, σ.heartWeight_heartHomology_shift a F k] at hk
    obtain ⟨i, -, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero hk
    rw [ne_eq, ite_eq_right_iff, not_forall] at hi
    obtain ⟨hw, -⟩ := hi
    exact Finset.mem_coe.2
      (Finset.mem_image.2 ⟨i, Finset.mem_univ _, (window_iff_eq_floor.1 hw).symm⟩)
  rw [finsum_eq_sum_of_support_subset _ hsupp, σ.sinMass_eq_sum a F]
  simp only [σ.heartWeight_heartHomology_shift a F]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hmem : ⌊a + 1 - F.φ i⌋ ∈ S := Finset.mem_image.2 ⟨i, Finset.mem_univ _, rfl⟩
  rw [Finset.sum_eq_single_of_mem _ hmem]
  · rw [ite_eq_left (window_iff_eq_floor.2 rfl), sin_window_eq_abs (window_iff_eq_floor.2 rfl)]
  · intro k _ hk
    rw [ite_eq_right (fun h ↦ hk (window_iff_eq_floor.1 h))]

/-- Only finitely many cohomology objects `Hᵏ_a E` have nonzero weight. -/
theorem finite_support_heartWeight_heartHomology_shift (a : ℝ) (E : C) :
    (Function.support fun k : ℤ ↦ σ.heartWeight a
      (K₀.of C (((σ.slicing.heartHomology C a).shift k).obj E).obj)).Finite := by
  classical
  obtain ⟨F⟩ := σ.slicing.hn_exists E
  refine (Finset.univ.image fun i ↦ ⌊a + 1 - F.φ i⌋).finite_toSet.subset fun k hk ↦ ?_
  rw [Function.mem_support, σ.heartWeight_heartHomology_shift a F k] at hk
  obtain ⟨i, -, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero hk
  rw [ne_eq, ite_eq_right_iff, not_forall] at hi
  obtain ⟨hw, -⟩ := hi
  exact Finset.mem_coe.2
    (Finset.mem_image.2 ⟨i, Finset.mem_univ _, (window_iff_eq_floor.1 hw).symm⟩)

omit [IsTriangulated C] in
/-- The weight `ℓ_a` is nonnegative on the heart `P((a, a + 1])`. -/
theorem heartWeight_nonneg (a : ℝ) (X : σ.slicing.HeartCat C a) :
    0 ≤ σ.heartWeight a (K₀.of C X.obj) :=
  σ.slicing.weight_nonneg_of_heartProp (σ.heartWeight a)
    (fun _ _ h₁ h₂ hP hE ↦ σ.heartWeight_pos h₁ h₂ hP hE)
    (fun _ hP ↦ σ.heartWeight_eq_zero_of_top hP) X.property

/-! ### The pointwise defect identity -/

section Defect

variable (a : ℝ) (T : Triangle C)


omit [IsTriangulated C] in
private lemma heartWeight_iso {X Y : σ.slicing.HeartCat C a} (e : X ≅ Y) :
    σ.heartWeight a (K₀.of C X.obj) = σ.heartWeight a (K₀.of C Y.obj) := by
  exact congrArg _ (K₀.of_iso C ((σ.slicing.heartProp C a).ι.mapIso e))

private lemma heartWeight_shortExact {S : ShortComplex (σ.slicing.HeartCat C a)}
    (hS : S.ShortExact) :
    σ.heartWeight a (K₀.of C S.X₂.obj) =
      σ.heartWeight a (K₀.of C S.X₁.obj) + σ.heartWeight a (K₀.of C S.X₃.obj) := by
  rw [Slicing.HeartCat.K₀_of_shortExact C hS, map_add]

private lemma heartWeight_X₂ {S : ShortComplex (σ.slicing.HeartCat C a)} (hS : S.Exact) :
    σ.heartWeight a (K₀.of C S.X₂.obj) = σ.heartWeight a (K₀.of C (image S.f).obj) +
      σ.heartWeight a (K₀.of C (image S.g).obj) :=
  additive_X₂_eq_add_image (A := σ.slicing.HeartCat C a) (fun X ↦ σ.heartWeight a (K₀.of C X.obj))
    (fun e ↦ σ.heartWeight_iso a e) (fun _ hS ↦ σ.heartWeight_shortExact a hS) hS

private lemma heartWeight_image_homologySequenceδ (n₀ n₁ : ℤ) (h : n₀ + 1 = n₁) :
    σ.heartWeight a (K₀.of C
        (image ((σ.slicing.heartHomology C a).homologySequenceδ T n₀ n₁ h)).obj) =
      σ.heartWeight a (K₀.of C (σ.slicing.connectingImage C a T n₀).obj) := by
  subst h
  rfl

/-- **The pointwise defect identity in one degree.** For a distinguished triangle
`T₁ → T₂ → T₃ → T₁⟦1⟧`, `ℓ_a(Hᵏ T₁) + ℓ_a(Hᵏ T₃) - ℓ_a(Hᵏ T₂) = ℓ_a(I^{k-1}_a) + ℓ_a(I^k_a)`. -/
theorem heartWeight_add_sub_eq (hT : T ∈ distTriang C) (k : ℤ) :
    σ.heartWeight a (K₀.of C (((σ.slicing.heartHomology C a).shift k).obj T.obj₁).obj) +
        σ.heartWeight a (K₀.of C (((σ.slicing.heartHomology C a).shift k).obj T.obj₃).obj) -
          σ.heartWeight a (K₀.of C (((σ.slicing.heartHomology C a).shift k).obj T.obj₂).obj) =
      σ.heartWeight a (K₀.of C (σ.slicing.connectingImage C a T (k - 1)).obj) +
        σ.heartWeight a (K₀.of C (σ.slicing.connectingImage C a T k).obj) := by
  let H := σ.slicing.heartHomology C a
  have h₁ := σ.heartWeight_X₂ a (H.homologySequence_exact₁ T hT (k - 1) k (by omega))
  have h₂ := σ.heartWeight_X₂ a (H.homologySequence_exact₂ T hT k)
  have h₃ := σ.heartWeight_X₂ a (H.homologySequence_exact₃ T hT k (k + 1) rfl)
  dsimp only at h₁ h₂ h₃
  rw [σ.heartWeight_image_homologySequenceδ a T (k - 1) k (by omega)] at h₁
  rw [σ.heartWeight_image_homologySequenceδ a T k (k + 1) rfl] at h₃
  rw [h₁, h₂, h₃]
  ring

/-- `ℓ_a(I^k_a) ≤ ℓ_a(Hᵏ_a T₃)`: the image is a quotient of `Hᵏ_a T₃`. -/
lemma heartWeight_connectingImage_le (hT : T ∈ distTriang C) (k : ℤ) :
    σ.heartWeight a (K₀.of C (σ.slicing.connectingImage C a T k).obj) ≤
      σ.heartWeight a (K₀.of C (((σ.slicing.heartHomology C a).shift k).obj T.obj₃).obj) := by
  have h₃ := σ.heartWeight_X₂ a
    ((σ.slicing.heartHomology C a).homologySequence_exact₃ T hT k (k + 1) rfl)
  dsimp only at h₃
  rw [h₃]
  linarith [σ.heartWeight_nonneg a (image ((σ.slicing.heartHomology C a).shift k |>.map T.mor₂))]

/-- Only finitely many connecting images `I^k_a` have nonzero weight. -/
lemma finite_support_heartWeight_connectingImage (hT : T ∈ distTriang C) :
    (Function.support fun k : ℤ ↦
      σ.heartWeight a (K₀.of C (σ.slicing.connectingImage C a T k).obj)).Finite := by
  refine (σ.finite_support_heartWeight_heartHomology_shift a T.obj₃).subset fun k hk ↦ ?_
  rw [Function.mem_support] at hk ⊢
  have h₀ := σ.heartWeight_nonneg a (σ.slicing.connectingImage C a T k)
  have h₁ := σ.heartWeight_connectingImage_le a T hT k
  intro h
  exact hk (le_antisymm (h ▸ h₁) h₀)

/-- **The pointwise defect identity** (one heart): for a distinguished triangle
`T₁ → T₂ → T₃ → T₁⟦1⟧`, `L_a(T₁) + L_a(T₃) - L_a(T₂) = 2 Σ_k ℓ_a(I^k_a)`. -/
theorem sinMass_add_sub_eq (hT : T ∈ distTriang C) :
    σ.sinMass a T.obj₁ + σ.sinMass a T.obj₃ - σ.sinMass a T.obj₂ =
      2 * ∑ᶠ k : ℤ, σ.heartWeight a (K₀.of C (σ.slicing.connectingImage C a T k).obj) := by
  let ℓ : C → ℤ → ℝ := fun X k ↦
    σ.heartWeight a (K₀.of C (((σ.slicing.heartHomology C a).shift k).obj X).obj)
  let ι : ℤ → ℝ := fun k ↦
    σ.heartWeight a (K₀.of C (σ.slicing.connectingImage C a T k).obj)
  have hℓ : ∀ X, (Function.support (ℓ X)).Finite := fun X ↦
    σ.finite_support_heartWeight_heartHomology_shift a X
  have hι : (Function.support ι).Finite := σ.finite_support_heartWeight_connectingImage a T hT
  have hι' : (Function.support fun k ↦ ι (k - 1)).Finite := by
    refine (hι.image (· + 1)).subset fun k hk ↦ ⟨k - 1, hk, by ring⟩
  rw [← σ.finsum_heartWeight_heartHomology_shift, ← σ.finsum_heartWeight_heartHomology_shift,
    ← σ.finsum_heartWeight_heartHomology_shift]
  change ∑ᶠ k, ℓ T.obj₁ k + ∑ᶠ k, ℓ T.obj₃ k - ∑ᶠ k, ℓ T.obj₂ k = 2 * ∑ᶠ k, ι k
  rw [← finsum_add_distrib (hℓ _) (hℓ _), ← finsum_sub_distrib ((hℓ _).union (hℓ _) |>.subset
    (Function.support_add _ _)) (hℓ _)]
  rw [finsum_congr fun k ↦ σ.heartWeight_add_sub_eq a T hT k]
  change ∑ᶠ k, (ι (k - 1) + ι k) = _
  rw [finsum_add_distrib hι' hι, two_mul]
  congr 1
  exact finsum_comp_equiv (Equiv.subRight (1 : ℤ))

/-! ### Integration over the family of hearts -/

omit [IsTriangulated C] in
/-- **The Crofton integral**: `∫₀¹ |sin(π(φ - a))| da = 2/π` for every `φ`. -/
theorem integral_abs_sin_pi_mul_sub (φ : ℝ) :
    ∫ a in (0 : ℝ)..1, |Real.sin (Real.pi * (φ - a))| = 2 / Real.pi := by
  have hπ : Real.pi ≠ 0 := Real.pi_ne_zero
  have hper : Function.Periodic (fun x ↦ |Real.sin x|) Real.pi := fun x ↦ by
    simp [Real.sin_add_pi, abs_neg]
  have h₁ : ∫ a in (0 : ℝ)..1, |Real.sin (Real.pi * (φ - a))| =
      ∫ x in φ - 1..φ, |Real.sin (Real.pi * x)| := by
    simpa using intervalIntegral.integral_comp_sub_left
      (fun x ↦ |Real.sin (Real.pi * x)|) (a := 0) (b := 1) φ
  have h₂ : ∫ x in φ - 1..φ, |Real.sin (Real.pi * x)| =
      Real.pi⁻¹ * ∫ x in Real.pi * (φ - 1)..Real.pi * φ, |Real.sin x| := by
    simpa using intervalIntegral.integral_comp_mul_left (fun x ↦ |Real.sin x|) hπ
      (a := φ - 1) (b := φ)
  have h₃ : ∫ x in Real.pi * (φ - 1)..Real.pi * φ, |Real.sin x| =
      ∫ x in (0 : ℝ)..Real.pi, |Real.sin x| := by
    have := hper.intervalIntegral_add_eq (Real.pi * (φ - 1)) 0
    rwa [show Real.pi * (φ - 1) + Real.pi = Real.pi * φ by ring, zero_add] at this
  have h₄ : ∫ x in (0 : ℝ)..Real.pi, |Real.sin x| = 2 := by
    rw [intervalIntegral.integral_congr (g := Real.sin) fun x hx ↦ by
      rw [Set.uIcc_of_le Real.pi_pos.le] at hx
      exact abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi hx.1 hx.2)]
    rw [integral_sin, Real.cos_zero, Real.cos_pi]
    norm_num
  rw [h₁, h₂, h₃, h₄]
  field_simp

omit [IsTriangulated C] in
lemma continuous_sinMass (E : C) : Continuous fun a ↦ σ.sinMass a E := by
  obtain ⟨F⟩ := σ.slicing.hn_exists E
  simp only [σ.sinMass_eq_sum _ F]
  fun_prop

omit [IsTriangulated C] in
/-- **The mass is the average of the sine-weighted masses** over the family of hearts:
`∫₀¹ L_a(E) da = (2/π) m(E)`. -/
theorem integral_sinMass (E : C) :
    ∫ a in (0 : ℝ)..1, σ.sinMass a E = 2 / Real.pi * σ.mass E := by
  obtain ⟨F⟩ := σ.slicing.hn_exists E
  simp only [σ.sinMass_eq_sum _ F]
  rw [intervalIntegral.integral_finsetSum fun i _ ↦ by
    apply Continuous.intervalIntegrable
    fun_prop]
  simp only [intervalIntegral.integral_const_mul, integral_abs_sin_pi_mul_sub,
    σ.mass_eq_sum F, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by ring

/-- **The mass defect on the family of hearts.** For a distinguished triangle
`T₁ → T₂ → T₃ → T₁⟦1⟧`,

  `m(T₁) + m(T₃) - m(T₂) = π ∫₀¹ Σ_k ℓ_a(I^k_a) da`,

where `I^k_a` is the image of the connecting morphism `Hᵏ_a(T₃) → H^{k+1}_a(T₁)` of the heart
`P((a, a + 1])` and `ℓ_a = Im(e^{-iπa} Z)`. -/
theorem mass_add_sub_eq_integral (hT : T ∈ distTriang C) :
    σ.mass T.obj₁ + σ.mass T.obj₃ - σ.mass T.obj₂ =
      Real.pi * ∫ a in (0 : ℝ)..1,
        ∑ᶠ k : ℤ, σ.heartWeight a (K₀.of C (σ.slicing.connectingImage C a T k).obj) := by
  have hπ : Real.pi ≠ 0 := Real.pi_ne_zero
  have hint : ∀ X : C, IntervalIntegrable (fun a ↦ σ.sinMass a X) MeasureTheory.volume 0 1 :=
    fun X ↦ (σ.continuous_sinMass X).intervalIntegrable _ _
  rw [intervalIntegral.integral_congr (g := fun a ↦
      (σ.sinMass a T.obj₁ + σ.sinMass a T.obj₃ - σ.sinMass a T.obj₂) / 2) fun a _ ↦ by
    simp only [σ.sinMass_add_sub_eq a T hT]
    ring]
  rw [intervalIntegral.integral_div, intervalIntegral.integral_sub ((hint _).add (hint _))
    (hint _), intervalIntegral.integral_add (hint _) (hint _), σ.integral_sinMass,
    σ.integral_sinMass, σ.integral_sinMass]
  field_simp

/-- **Ikeda subadditivity** (Ikeda, arXiv:1612.00995, Proposition 3.3): the mass is subadditive
on distinguished triangles. It follows from the mass defect identity. -/
theorem mass_le_add_of_distTriang (hT : T ∈ distTriang C) :
    σ.mass T.obj₂ ≤ σ.mass T.obj₁ + σ.mass T.obj₃ := by
  have h := σ.mass_add_sub_eq_integral T hT
  have hnn : 0 ≤ ∫ a in (0 : ℝ)..1,
      ∑ᶠ k : ℤ, σ.heartWeight a (K₀.of C (σ.slicing.connectingImage C a T k).obj) :=
    intervalIntegral.integral_nonneg zero_le_one fun a _ ↦
      finsum_nonneg fun k ↦ σ.heartWeight_nonneg a _
  nlinarith [Real.pi_pos]

/-- **Ikeda subadditivity holds for every prestability condition.** -/
theorem massSubadditive : σ.MassSubadditive := fun T hT ↦ σ.mass_le_add_of_distTriang T hT

omit [IsTriangulated C] in
/-- `L_{a+1} = L_a`: the sine-weighted mass has period one in `a`. -/
lemma sinMass_add_one (a : ℝ) (E : C) : σ.sinMass (a + 1) E = σ.sinMass a E := by
  obtain ⟨F⟩ := σ.slicing.hn_exists E
  rw [σ.sinMass_eq_sum _ F, σ.sinMass_eq_sum _ F]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [show Real.pi * (F.φ i - (a + 1)) = Real.pi * (F.φ i - a) - Real.pi by ring,
    Real.sin_sub_pi, abs_neg]

omit [IsTriangulated C] in
/-- A continuous, nonnegative function of period one with zero integral over `[0, 1]` vanishes. -/
private lemma eq_zero_of_integral_eq_zero {g : ℝ → ℝ} (hg : Continuous g) (hnn : ∀ x, 0 ≤ g x)
    (hper : Function.Periodic g 1) (h0 : ∫ x in (0 : ℝ)..1, g x = 0) (x₀ : ℝ) : g x₀ = 0 := by
  by_contra hne
  have hint : ∫ x in x₀ - 1 / 2..x₀ - 1 / 2 + 1, g x = 0 := by
    rw [hper.intervalIntegral_add_eq (x₀ - 1 / 2) 0, zero_add, h0]
  have hpos : 0 < ∫ x in x₀ - 1 / 2..x₀ - 1 / 2 + 1, g x := by
    rw [intervalIntegral.integral_pos_iff_support_of_nonneg_ae
      (Filter.Eventually.of_forall hnn) (hg.intervalIntegrable _ _)]
    refine ⟨by linarith, ?_⟩
    have hopen : IsOpen (Function.support g ∩ Set.Ioo (x₀ - 1 / 2) (x₀ - 1 / 2 + 1)) :=
      hg.isOpen_support.inter isOpen_Ioo
    have hmem : x₀ ∈ Function.support g ∩ Set.Ioo (x₀ - 1 / 2) (x₀ - 1 / 2 + 1) :=
      ⟨hne, by constructor <;> linarith⟩
    exact (hopen.measure_pos MeasureTheory.volume ⟨x₀, hmem⟩).trans_le
      (MeasureTheory.measure_mono (Set.inter_subset_inter_right _ Set.Ioo_subset_Ioc_self))
  linarith

/-- **Equality of masses kills the connecting images in every heart.** If
`m(T₂) = m(T₁) + m(T₃)`, then `ℓ_a(I^k_a) = 0` for every real `a` and every `k`. -/
theorem heartWeight_connectingImage_eq_zero_of_mass_eq (hT : T ∈ distTriang C)
    (hm : σ.mass T.obj₂ = σ.mass T.obj₁ + σ.mass T.obj₃) (b : ℝ) (k : ℤ) :
    σ.heartWeight b (K₀.of C (σ.slicing.connectingImage C b T k).obj) = 0 := by
  let g : ℝ → ℝ := fun a ↦ σ.sinMass a T.obj₁ + σ.sinMass a T.obj₃ - σ.sinMass a T.obj₂
  have hg : Continuous g := by
    have := σ.continuous_sinMass T.obj₁
    have := σ.continuous_sinMass T.obj₂
    have := σ.continuous_sinMass T.obj₃
    fun_prop
  have hnn : ∀ a, 0 ≤ g a := fun a ↦ by
    simp only [g, σ.sinMass_add_sub_eq a T hT]
    exact mul_nonneg zero_le_two (finsum_nonneg fun k ↦ σ.heartWeight_nonneg a _)
  have hper : Function.Periodic g 1 := fun a ↦ by simp only [g, σ.sinMass_add_one]
  have hint : ∀ X : C, IntervalIntegrable (fun a ↦ σ.sinMass a X) MeasureTheory.volume 0 1 :=
    fun X ↦ (σ.continuous_sinMass X).intervalIntegrable _ _
  have h0 : ∫ a in (0 : ℝ)..1, g a = 0 := by
    simp only [g]
    rw [intervalIntegral.integral_sub ((hint _).add (hint _)) (hint _),
      intervalIntegral.integral_add (hint _) (hint _), σ.integral_sinMass, σ.integral_sinMass,
      σ.integral_sinMass, hm]
    ring
  have hb := eq_zero_of_integral_eq_zero hg hnn hper h0 b
  simp only [g, σ.sinMass_add_sub_eq b T hT, mul_eq_zero, two_ne_zero, false_or] at hb
  refine le_antisymm ?_ (σ.heartWeight_nonneg b _)
  rw [← hb]
  exact single_le_finsum k (σ.finite_support_heartWeight_connectingImage b T hT)
    fun j ↦ σ.heartWeight_nonneg b _

end Defect

end PreStabilityCondition.WithClassMap

end CategoryTheory.Triangulated
