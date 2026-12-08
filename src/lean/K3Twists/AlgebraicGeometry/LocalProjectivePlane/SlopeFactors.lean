/-
Copyright (c) 2026 Chris Dare. All rights reserved.
Released under the MIT license.
-/
import K3Twists.AlgebraicGeometry.LocalProjectivePlane.Hypotheses
import K3Twists.CategoryTheory.Triangulated.StabilityCondition.MassDefect

/-!
# Slope factors and the mass at a geometric stability condition

For an object `E` of `D₀` let `𝓕(E)` be the list of the classes of its slope factors: for each
cohomology sheaf `𝓗ᵏ(E)`, its largest subsheaf of dimension at most one and the slope
Harder–Narasimhan factors of the quotient. At a geometric stability condition `σ_{a,b}` the
heart is the tilt `Coh₀^{♯(B)}` of `Coh₀` at the torsion pair `(Coh₀^{>B}, Coh₀^{≤B})`,
`B = -Im b / Im a`, so that the cohomology object `Hᵏ_𝒜(E)` has the part of `𝓗ᵏ(E)` in
`Coh₀^{>B}` in degree zero and the part of `𝓗^{k-1}(E)` in `Coh₀^{≤B}` in degree `-1`.
`SlopeFactorHypotheses` records this description of the classes of the cohomology objects, with
each factor tagged by the degree of its cohomology sheaf. From it we prove

  `Σ_{F ∈ 𝓕(E)} |Im Z_{a,b}(F)| ≤ m_{σ_{a,b}}(E)`

(`SlopeFactorHypotheses.sum_abs_im_le_mass`): the left side is `Σ_k Im Z(Hᵏ_𝒜 E)`, because
`Im Z_{a,b} = Im a · (d - B r)` is non-negative on sheaves of dimension at most one, positive on
semistable sheaves of slope greater than `B` and non-positive on those of slope at most `B`; and
`Σ_k Im Z(Hᵏ_𝒜 E)` is the sine-weighted mass at `a = 0`, at most the mass.

## Real objects

No instance from geometry, for the reason given in `Hypotheses.lean`: the derived category of
the local projective plane and its sheaves are not in Mathlib.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open CategoryTheory.Triangulated
open LocalProjectivePlane.PlaneClass

namespace LocalProjectivePlane

/-- A slope factor lies in `Coh₀^{>B}`: it has rank zero (dimension at most one) or slope
greater than `B`. -/
def IsTorsionFactor (B : ℝ) (F : PlaneClass) : Prop := rk F = 0 ∨ B * rk F < deg F

open Classical in
/-- The contribution of a slope factor `F` of `𝓗ʲ(E)` (tagged `(j, F)`) to the class of the
cohomology object `Hᵏ` of the tilt at `B`: `F` in degree `k = j` if `F ∈ Coh₀^{>B}`, and `-F` in
degree `k = j + 1` otherwise. -/
def tiltTerm (B : ℝ) (k : ℤ) (x : ℤ × PlaneClass) : PlaneClass :=
  if IsTorsionFactor B x.2 then (if x.1 = k then x.2 else 0) else (if x.1 + 1 = k then -x.2 else 0)

/-- Exchanging a finite sum over a list with a sum over `ℤ` of finitely supported functions. -/
lemma finsum_list_sum {α : Type*} (l : List α) (f : α → ℤ → ℝ)
    (hf : ∀ x, (Function.support (f x)).Finite) :
    (Function.support fun k => (l.map fun x => f x k).sum).Finite ∧
      ∑ᶠ k, (l.map fun x => f x k).sum = (l.map fun x => ∑ᶠ k, f x k).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons]
    refine ⟨((hf a).union ih.1).subset (Function.support_add _ _), ?_⟩
    rw [finsum_add_distrib (hf a) ih.1, ih.2]

variable {C : Type*} [Category C] [HasZeroObject C] [HasShift C ℤ]
  [Preadditive C] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] [IsTriangulated C]
  {v : K₀ C →+ PlaneClass} {Stab : Type*} [TopologicalSpace Stab] {Γ : Type*} [Group Γ]
  [MulAction Γ Stab] {Aut : Type*}

/-- **Slope factors and the tilted heart.** The list `𝓕(E)` of `LocalPlaneHypotheses`, each
class tagged with the degree of the cohomology sheaf it comes from, and the description of the
classes of the cohomology objects of the heart of `σ_{a,b}` as the tilt of `Coh₀` at slope `B`
(Bayer–Macrì, arXiv:0912.0043, Definition 2.2 and Theorem 2.5; slope Harder–Narasimhan
filtrations and the largest subsheaf of dimension at most one on `Coh₀`). -/
structure SlopeFactorHypotheses (H : LocalPlaneHypotheses C v Stab Γ Aut) where
  /-- The slope factors, each tagged with the degree of its cohomology sheaf. -/
  tagged : C → List (ℤ × PlaneClass)
  /-- Forgetting the tags gives `𝓕(E)`. -/
  map_snd_tagged : ∀ E, (tagged E).map Prod.snd = H.slopeFactors E
  /-- A slope factor is a sheaf of dimension at most one (rank zero, degree at least zero) or
  a sheaf of positive rank. -/
  factor_kind : ∀ E, ∀ x ∈ tagged E, (rk x.2 = 0 ∧ 0 ≤ deg x.2) ∨ 0 < rk x.2
  /-- **The cohomology of the tilt.** At `σ_{a,b}` the class of `Hᵏ_𝒜(E)`, `𝒜 = P((0, 1])`, is
  the class of the part of `𝓗ᵏ(E)` in `Coh₀^{>B}` minus that of the part of `𝓗^{k-1}(E)` in
  `Coh₀^{≤B}` (Bayer–Macrì, Definition 2.2 and Theorem 2.5). -/
  classOf_heartHomology : ∀ p ∈ H.dlp.geo, ∀ (E : C) (k : ℤ),
    classOf C v ((((H.cond (H.sigma p)).slicing.heartHomology C 0).shift k).obj E).obj =
      ((tagged E).map (tiltTerm (slopeParam p.1 p.2) k)).sum

namespace SlopeFactorHypotheses

variable {H : LocalPlaneHypotheses C v Stab Γ Aut} (S : SlopeFactorHypotheses H)

/-- The contribution of one slope factor, summed over all degrees, is `|Im Z_{a,b}(F)|`. -/
lemma finsum_im_tiltTerm {p : ℂ × ℂ} (hp : 0 < p.1.im) (x : ℤ × PlaneClass)
    (hx : (rk x.2 = 0 ∧ 0 ≤ deg x.2) ∨ 0 < rk x.2) :
    (Function.support fun k => (chargeHom p.1 p.2 (tiltTerm (slopeParam p.1 p.2) k x)).im).Finite ∧
    ∑ᶠ k, (chargeHom p.1 p.2 (tiltTerm (slopeParam p.1 p.2) k x)).im =
      |(chargeHom p.1 p.2 x.2).im| := by
  set B := slopeParam p.1 p.2
  have him : (chargeHom p.1 p.2 x.2).im = p.1.im * (deg x.2 - B * rk x.2) :=
    im_charge _ _ hp.ne' _
  by_cases hT : IsTorsionFactor B x.2
  · have hval : ∀ k, (chargeHom p.1 p.2 (tiltTerm B k x)).im =
        if x.1 = k then (chargeHom p.1 p.2 x.2).im else 0 := by
      intro k; simp only [tiltTerm, hT, ite_true]; split_ifs <;> simp
    have hnn : 0 ≤ (chargeHom p.1 p.2 x.2).im := by
      rw [him]
      refine mul_nonneg hp.le ?_
      rcases hT with h0 | hlt
      · rcases hx with ⟨-, hd⟩ | hr
        · rw [h0]; simp; exact_mod_cast hd
        · omega
      · linarith
    simp only [hval]
    refine ⟨(Set.finite_singleton x.1).subset fun k hk => ?_, ?_⟩
    · simp only [Function.mem_support, ne_eq, ite_eq_right_iff, not_forall] at hk
      exact hk.1.symm
    · rw [finsum_eq_single _ x.1 fun k hk => by simp [Ne.symm hk]]
      simp [abs_of_nonneg hnn]
  · have hval : ∀ k, (chargeHom p.1 p.2 (tiltTerm B k x)).im =
        if x.1 + 1 = k then -(chargeHom p.1 p.2 x.2).im else 0 := by
      intro k; simp only [tiltTerm, hT, ite_false]; split_ifs <;> simp
    have hnp : (chargeHom p.1 p.2 x.2).im ≤ 0 := by
      rw [him]
      refine mul_nonpos_of_nonneg_of_nonpos hp.le ?_
      simp only [IsTorsionFactor, not_or, not_lt] at hT
      linarith [hT.2]
    simp only [hval]
    refine ⟨(Set.finite_singleton (x.1 + 1)).subset fun k hk => ?_, ?_⟩
    · simp only [Function.mem_support, ne_eq, ite_eq_right_iff, not_forall] at hk
      exact hk.1.symm
    · rw [finsum_eq_single _ (x.1 + 1) fun k hk => by simp [Ne.symm hk]]
      simp [abs_of_nonpos hnp]

omit [IsTriangulated C] in
/-- The sine-weighted mass at `a = 0` is at most the mass. -/
lemma sinMass_zero_le_mass (σ : PreStabilityCondition.WithClassMap C v) (E : C) :
    σ.sinMass 0 E ≤ σ.mass E := by
  obtain ⟨F⟩ := σ.slicing.hn_exists E
  rw [σ.sinMass_eq_sum 0 F, σ.mass_eq_sum F]
  refine Finset.sum_le_sum fun i _ => ?_
  exact mul_le_of_le_one_right (norm_nonneg _) (Real.abs_sin_le_one _)

include S in
/-- **The slope factors are bounded by the mass.** At a geometric stability condition
`σ_{a,b}`, `Σ_{F ∈ 𝓕(E)} |Im Z_{a,b}(F)| ≤ m_{σ_{a,b}}(E)`. -/
theorem sum_abs_im_le_mass {p : ℂ × ℂ} (hp : p ∈ H.dlp.geo) (E : C) :
    ((H.slopeFactors E).map fun F => |(chargeHom p.1 p.2 F).im|).sum ≤
      (H.cond (H.sigma p)).mass E := by
  set σ := H.cond (H.sigma p)
  have hpos : 0 < p.1.im := hp.1
  have hfin : ∀ x : ℤ × PlaneClass, x ∈ S.tagged E →
      (Function.support fun k =>
        (chargeHom p.1 p.2 (tiltTerm (slopeParam p.1 p.2) k x)).im).Finite ∧
      ∑ᶠ k, (chargeHom p.1 p.2 (tiltTerm (slopeParam p.1 p.2) k x)).im =
        |(chargeHom p.1 p.2 x.2).im| :=
    fun x hx => finsum_im_tiltTerm hpos x (S.factor_kind E x hx)
  have hweight : ∀ k : ℤ, σ.heartWeight 0
      (K₀.of C (((σ.slicing.heartHomology C 0).shift k).obj E).obj) =
      ((S.tagged E).map fun x =>
        (chargeHom p.1 p.2 (tiltTerm (slopeParam p.1 p.2) k x)).im).sum := by
    intro k
    have h1 := S.classOf_heartHomology p hp E k
    have him : ∀ l : List ℂ, l.sum.im = (l.map Complex.im).sum :=
      fun l => map_list_sum Complex.imAddGroupHom l
    simp [PreStabilityCondition.WithClassMap.heartWeight]
    rw [H.charge_sigma p hp]
    change (chargeHom p.1 p.2 (classOf C v _)).im = _
    rw [h1, map_list_sum, List.map_map, him, List.map_map]
    rfl
  -- restrict the functions of the list to the members of the list
  obtain ⟨-, hswap⟩ := finsum_list_sum (S.tagged E).attach
    (fun x k => (chargeHom p.1 p.2 (tiltTerm (slopeParam p.1 p.2) k x.1)).im)
    (fun x => (hfin x.1 x.2).1)
  have hL : ((H.slopeFactors E).map fun F => |(chargeHom p.1 p.2 F).im|).sum =
      ∑ᶠ k : ℤ, σ.heartWeight 0
        (K₀.of C (((σ.slicing.heartHomology C 0).shift k).obj E).obj) := by
    simp only [hweight]
    have e1 : ∀ k, ((S.tagged E).map fun x =>
        (chargeHom p.1 p.2 (tiltTerm (slopeParam p.1 p.2) k x)).im).sum =
        ((S.tagged E).attach.map fun x =>
          (chargeHom p.1 p.2 (tiltTerm (slopeParam p.1 p.2) k x.1)).im).sum := by
      intro k
      conv_lhs => rw [← List.attach_map_subtype_val (S.tagged E), List.map_map]
      rfl
    simp only [e1, hswap]
    rw [← S.map_snd_tagged E, List.map_map]
    conv_lhs => rw [← List.attach_map_subtype_val (S.tagged E), List.map_map]
    congr 1
    refine List.map_congr_left fun x _ => ?_
    exact ((hfin x.1 x.2).2).symm
  rw [hL, σ.finsum_heartWeight_heartHomology_shift 0 E]
  exact sinMass_zero_le_mass σ E

end SlopeFactorHypotheses

end LocalProjectivePlane
