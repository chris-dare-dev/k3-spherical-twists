/-
Copyright (c) 2026 Chris Dare. All rights reserved.
Released under the MIT license.
-/
import K3Twists.CategoryTheory.Triangulated.StabilityCondition.Budget.Serre
import K3Twists.CategoryTheory.Triangulated.StabilityCondition.MassDefect
import K3Twists.CategoryTheory.Triangulated.StabilityCondition.StabilitySpace
import K3Twists.CategoryTheory.Triangulated.StabilityCondition.WallAlgorithm
import K3Twists.CategoryTheory.Triangulated.StabilityCondition.Weak.Foundation.Slicing.ConsecutivePhases
import Mathlib.Data.Set.Finite.List

/-!
# Finitely many rigid objects of bounded mass

Let `σ` be a prestability condition with the support property on a Hom-finite `k`-linear
triangulated category whose Serre functor is `⟦2⟧`. Assume two determination statements:

* `RigidDeterminedByFactors σ`: a rigid object is determined up to isomorphism by its semistable
  factors, taken in order;
* `RigidSemistableDeterminedByClass σ`: a nonzero rigid semistable object is determined up to
  isomorphism by its phase and its class.

Then, for every `T`, the indecomposable rigid objects of mass at most `T` are, up to isomorphism
and shift, finitely many (`exists_finite_rigid_of_mass_le`).

The proof: the semistable factors of a rigid object are rigid (Mukai's lemma). The classes of
nonzero semistable objects with `|Z| ≤ T` are finitely many by the support property, and their
charges are bounded below, which bounds the number of factors of an object of mass `≤ T`.
Consecutive phases of an indecomposable object differ by at most one, so after a shift all the
phases lie in a bounded interval; a semistable object's phase is fixed by its charge up to an even
integer, so the class of a factor and the integer part of its phase fix the phase. Each object
thus has one of finitely many keys, the list of the classes and of the ceilings of the phases of
its factors, and two objects with the same key have isomorphic factors in the same order.

The second assumption holds when the central charge is generic, by the description of rigid
semistable objects as sums of copies of one stable spherical object; the first is the statement
that a rigid object is determined by its factors, through the open orbit of the extension classes.
`exists_finite_rigid_of_mass_le_of_comparison` transports the conclusion from a stability
condition `σ'` to `σ` along a comparison of masses `m_{σ'} ≤ c · m_σ`, which holds at finite
distance in the space of stability conditions (`StabilitySpaceHypotheses.mass_le_exp_dist`).

## Main results

* `selfExtDim_shift`: `dim Ext¹(X⟦a⟧, X⟦a⟧) = dim Ext¹(X, X)`.
* `PreStabilityCondition.WithClassMap.phase_eq_of_charge_eq`: two nonzero semistable objects with
  the same charge and phases of the same ceiling have the same phase.
* `PreStabilityCondition.WithClassMap.exists_finite_rigid_of_mass_le`: the finiteness.
* `PreStabilityCondition.WithClassMap.exists_finite_rigid_of_mass_le_of_comparison`: its
  transport along a comparison of masses.

## Tags

rigid object, mass, support property, Harder–Narasimhan filtration, finiteness
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated ZeroObject

universe w w' v u

namespace CategoryTheory.Triangulated

section Shift

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [HasShift C ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Linear k C] [∀ n : ℤ, (shiftFunctor C n).Linear k]

/-- **The dimension of the self-extensions is invariant under shift.** -/
theorem selfExtDim_shift (X : C) (a : ℤ) : selfExtDim k (X⟦a⟧) = selfExtDim k X := by
  have e₁ : (X⟦a⟧ ⟶ X⟦a⟧⟦(1 : ℤ)⟧) ≃ₗ[k] (X⟦a⟧ ⟶ X⟦(1 : ℤ)⟧⟦a⟧) :=
    Linear.homCongr k (Iso.refl _) ((shiftFunctorComm C a 1).app X)
  have e₂ : (X ⟶ X⟦(1 : ℤ)⟧) ≃ₗ[k] (X⟦a⟧ ⟶ X⟦(1 : ℤ)⟧⟦a⟧) :=
    LinearEquiv.ofBijective ((shiftFunctor C a).mapLinearMap k)
      ⟨fun _ _ h => (shiftFunctor C a).map_injective h, (shiftFunctor C a).map_surjective⟩
  exact (e₁.trans e₂.symm).finrank_eq

end Shift

namespace PreStabilityCondition.WithClassMap

section Phase

variable {C : Type u} [Category.{v} C] [HasZeroObject C] [HasShift C ℤ] [Preadditive C]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]
  {Λ : Type w'} [AddCommGroup Λ] {v : K₀ C →+ Λ} (σ : WithClassMap C v)

/-- **The phase of a semistable object is fixed by its charge up to an even integer**: two nonzero
semistable objects with the same charge whose phases have the same ceiling have the same phase. -/
theorem phase_eq_of_charge_eq {φ ψ : ℝ} {X Y : C} (hX : σ.slicing.P φ X) (hX0 : ¬IsZero X)
    (hY : σ.slicing.P ψ Y) (hY0 : ¬IsZero Y) (hZ : σ.charge X = σ.charge Y)
    (hc : ⌈φ⌉ = ⌈ψ⌉) : φ = ψ := by
  obtain ⟨m, hm, hmX⟩ := σ.compat φ X hX hX0
  obtain ⟨m', hm', hmY⟩ := σ.compat ψ Y hY hY0
  rw [hmX, hmY] at hZ
  have hnorm := congrArg norm hZ
  simp only [norm_mul, Complex.norm_exp_ofReal_mul_I, Complex.norm_real, Real.norm_eq_abs,
    mul_one, abs_of_pos hm, abs_of_pos hm'] at hnorm
  subst hnorm
  have hexp := mul_left_cancel₀ (by exact_mod_cast hm.ne') hZ
  obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.mp hexp
  have hφ : φ = ψ + 2 * n := by
    have := congrArg Complex.im hn
    simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
      Complex.I_im, Complex.add_im, Complex.intCast_re, Complex.intCast_im, Complex.mul_re,
      Complex.re_ofNat, Complex.im_ofNat] at this
    have hπ := Real.pi_pos
    have : Real.pi * φ = Real.pi * (ψ + 2 * n) := by linarith
    exact mul_left_cancel₀ hπ.ne' this
  have hn0 : n = 0 := by
    have h2 : ⌈φ⌉ = ⌈ψ⌉ + 2 * n := by
      rw [hφ, show ψ + 2 * (n : ℝ) = ψ + ((2 * n : ℤ) : ℝ) by push_cast; ring, Int.ceil_add_intCast]
    omega
  simp [hφ, hn0]

end Phase

section Finiteness

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [HasZeroObject C] [HasShift C ℤ]
  [Preadditive C] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] [IsTriangulated C]
  [Linear k C] [∀ n : ℤ, (shiftFunctor C n).Linear k] [SerreFunctor.HomFinite k C]
  {Λ : Type w'} [AddCommGroup Λ] {v : K₀ C →+ Λ}

variable (k) in
/-- **A rigid object is determined by its semistable factors, taken in order**: two rigid
objects with HN filtrations of the same length, with nonzero factors, and with isomorphic factors
in each place, are isomorphic. -/
def RigidDeterminedByFactors (σ : WithClassMap C v) : Prop :=
  ∀ ⦃M M' : C⦄, selfExtDim k M = 0 → selfExtDim k M' = 0 →
    ∀ (F : HNFiltration C σ.slicing.P M) (G : HNFiltration C σ.slicing.P M') (h : F.n = G.n),
      (∀ j, ¬IsZero (F.factor j)) → (∀ j, ¬IsZero (G.factor j)) →
      (∀ j, Nonempty (F.factor j ≅ G.factor (Fin.cast h j))) → Nonempty (M ≅ M')

variable (k) in
/-- **A rigid semistable object is determined by its phase and its class**: two nonzero rigid
semistable objects of one phase and one class are isomorphic. This holds when the central charge
is generic, every rigid semistable object being then a sum of copies of one stable spherical
object. -/
def RigidSemistableDeterminedByClass (σ : WithClassMap C v) : Prop :=
  ∀ ⦃φ : ℝ⦄ ⦃X Y : C⦄, σ.slicing.P φ X → σ.slicing.P φ Y → ¬IsZero X → ¬IsZero Y →
    selfExtDim k X = 0 → selfExtDim k Y = 0 → classOf C v X = classOf C v Y → Nonempty (X ≅ Y)

variable (σ : WithClassMap C v)

/-- The key of an HN filtration: the classes of its factors and the ceilings of their phases. -/
def hnKey {E : C} (F : HNFiltration C σ.slicing.P E) : List (Λ × ℤ) :=
  List.ofFn fun j : Fin F.n => (classOf C v (F.factor j), ⌈F.φ j⌉)

omit [IsTriangulated C] [∀ n : ℤ, (shiftFunctor C n).Linear k] in
/-- Two rigid objects whose HN filtrations with nonzero factors have the same key are
isomorphic, under the two determination statements. -/
theorem nonempty_iso_of_hnKey_eq (D : SerreFunctor.SerreFunctorData k C)
    (e : D.S ≅ shiftFunctor C (2 : ℤ)) (hdet : RigidDeterminedByFactors k σ)
    (hss : RigidSemistableDeterminedByClass k σ) {M M' : C} (hM : selfExtDim k M = 0)
    (hM' : selfExtDim k M' = 0) (F : HNFiltration C σ.slicing.P M)
    (G : HNFiltration C σ.slicing.P M') (hF : ∀ j, ¬IsZero (F.factor j))
    (hG : ∀ j, ¬IsZero (G.factor j)) (hkey : σ.hnKey F = σ.hnKey G) : Nonempty (M ≅ M') := by
  have hvan : ∀ φ₁ φ₂ (A B : C), φ₂ < φ₁ → σ.slicing.P φ₁ A → σ.slicing.P φ₂ B →
      ∀ f : A ⟶ B, f = 0 := σ.slicing.hom_vanishing
  have hlen : F.n = G.n := by simpa [hnKey] using congrArg List.length hkey
  refine hdet hM hM' F G hlen hF hG fun j => ?_
  have hjj : (classOf C v (F.factor j), ⌈F.φ j⌉) =
      (classOf C v (G.factor (Fin.cast hlen j)), ⌈G.φ (Fin.cast hlen j)⌉) := by
    have h1 := congrArg (fun l : List (Λ × ℤ) => l[j.1]?) hkey
    simp [hnKey, j.2] at h1
    obtain ⟨_, h⟩ := h1
    exact Prod.ext h.1 h.2
  simp only [Prod.mk.injEq] at hjj
  have hφ := σ.phase_eq_of_charge_eq (F.semistable j) (hF j) (G.semistable _) (hG _)
    (by simp only [charge_def, hjj.1]) hjj.2
  refine hss (F.semistable j) (hφ ▸ G.semistable _) (hF j) (hG _) ?_ ?_ hjj.1
  · exact selfExtDim_factor_eq_zero_of_rigid D e hvan hM F j
  · exact selfExtDim_factor_eq_zero_of_rigid D e hvan hM' G _

/-- **Finitely many rigid objects of bounded mass, up to shift.** Let `σ` have the support
property for a function `N` on classes with finite sublevel sets, and assume that rigid objects
are determined by their ordered semistable factors and rigid semistable objects by their phase and
class. Then for every `T` there is a finite set `S` of objects such that every indecomposable rigid
object of mass at most `T` is isomorphic to a shift of a member of `S`. -/
theorem exists_finite_rigid_of_mass_le (D : SerreFunctor.SerreFunctorData k C)
    (e : D.S ≅ shiftFunctor C (2 : ℤ)) (hdet : RigidDeterminedByFactors k σ)
    (hss : RigidSemistableDeterminedByClass k σ) {N : Λ → ℝ} {K : ℝ} (hK : σ.HasSupport N K)
    (hN : ∀ r : ℝ, {x | N x ≤ r}.Finite)
    (hs₀ : ∃ s₀ : ℝ, 0 < s₀ ∧ ∀ φ X, σ.slicing.P φ X → ¬IsZero X → s₀ ≤ ‖σ.charge X‖)
    (T : ℝ) :
    ∃ S : Set C, S.Finite ∧ ∀ E : C, Indecomposable E → selfExtDim k E = 0 → σ.mass E ≤ T →
      ∃ F ∈ S, ∃ a : ℤ, Nonempty (E ≅ F⟦a⟧) := by
  obtain ⟨s₀, hs₀, hZ⟩ := hs₀
  -- the bound on the number of factors, the finite set of classes, the finite set of keys
  set B : ℕ := ⌈T / s₀⌉₊
  set U : Set Λ := {x | N x ≤ max K 0 * T}
  set W : Set (Λ × ℤ) := U ×ˢ Set.Icc (-(B : ℤ)) 1
  have hW : W.Finite := (hN _).prod (Set.finite_Icc _ _)
  set Keys : Set (List (Λ × ℤ)) := {l | l.length ≤ B ∧ ∀ x ∈ l, x ∈ W}
  have hKeys : Keys.Finite := by
    haveI := hW.to_subtype
    have hfin := List.finite_length_le W B
    refine (hfin.image (List.map Subtype.val)).subset fun l hl => ?_
    refine ⟨l.attach.map fun x => ⟨x.1, hl.2 x.1 x.2⟩, by simpa using hl.1, ?_⟩
    rw [List.map_map]
    exact List.attach_map_subtype_val l
  -- a good object for a key, and a chosen representative of each key
  let Good : C → List (Λ × ℤ) → Prop := fun E l => selfExtDim k E = 0 ∧
    ∃ F : HNFiltration C σ.slicing.P E, (∀ j, ¬IsZero (F.factor j)) ∧ σ.hnKey F = l
  classical
  let rep : List (Λ × ℤ) → C := fun l => if h : ∃ E, Good E l then h.choose else 0
  refine ⟨rep '' Keys, hKeys.image _, fun E hE hrig hmass => ?_⟩
  have hvan : ∀ φ₁ φ₂ (A B : C), φ₂ < φ₁ → σ.slicing.P φ₁ A → σ.slicing.P φ₂ B →
      ∀ f : A ⟶ B, f = 0 := σ.slicing.hom_vanishing
  obtain ⟨F, hF, -⟩ := (σ.slicing.hn_exists E).some.exists_nonzero_factors
  have hn : 0 < F.n := Nat.pos_of_ne_zero fun h => hE.1 (F.isZero_of_n_eq_zero h)
  -- the shift which puts the first phase in `(0, 1]`
  set a : ℤ := 1 - ⌈F.φ ⟨0, hn⟩⌉
  let G := F.shift C σ.slicing a
  have hG : ∀ j, ¬IsZero (G.factor j) := fun j h =>
    hF j (((shiftFunctor C (-a)).map_isZero h).of_iso (shiftShiftNeg (F.factor j) a).symm)
  have hGrig : selfExtDim k (E⟦a⟧) = 0 := by rw [selfExtDim_shift]; exact hrig
  -- the number of factors
  have hnB : F.n ≤ B := by
    have hsum : (F.n : ℝ) * s₀ ≤ T := by
      calc (F.n : ℝ) * s₀ = ∑ _i : Fin F.n, s₀ := by simp
        _ ≤ ∑ i, ‖σ.charge (F.factor i)‖ :=
          Finset.sum_le_sum fun i _ => hZ _ _ (F.semistable i) (hF i)
        _ = σ.mass E := (σ.mass_eq_sum F).symm
        _ ≤ T := hmass
    have : (F.n : ℝ) ≤ T / s₀ := by rw [le_div_iff₀ hs₀]; exact hsum
    exact_mod_cast this.trans (Nat.le_ceil _)
  have hkeyG : σ.hnKey G ∈ Keys := by
    refine ⟨by simp only [hnKey, List.length_ofFn]; exact hnB, fun x hx => ?_⟩
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hx
    refine ⟨?_, ?_, ?_⟩
    · -- the class lies in the sublevel set
      change N (classOf C v ((F.factor j)⟦a⟧)) ≤ max K 0 * T
      have hP := G.semistable j
      have hcl := hK _ _ hP
      have hnorm : ‖σ.charge (G.factor j)‖ ≤ T := by
        change ‖σ.charge ((F.factor j)⟦a⟧)‖ ≤ T
        rw [σ.norm_charge_shift]
        refine le_trans ?_ hmass
        rw [σ.mass_eq_sum F]
        exact Finset.single_le_sum (f := fun i => ‖σ.charge (F.factor i)‖)
          (fun i _ => norm_nonneg _) (Finset.mem_univ j)
      calc N (classOf C v ((F.factor j)⟦a⟧)) ≤ K * ‖σ.charge (G.factor j)‖ := hcl
        _ ≤ max K 0 * ‖σ.charge (G.factor j)‖ :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)
        _ ≤ max K 0 * T := mul_le_mul_of_nonneg_left hnorm (le_max_right _ _)
    · -- the lower bound on the phase
      change -(B : ℤ) ≤ ⌈F.φ ⟨j.1, j.2⟩ + a⌉
      have hw := F.phase_zero_le_phase_add σ.slicing D e hE hF j.1 j.2
      have h1 : (⌈F.φ ⟨0, hn⟩⌉ : ℝ) - 1 < F.φ ⟨0, hn⟩ := by
        have := Int.ceil_lt_add_one (F.φ ⟨0, hn⟩); linarith
      have hjB : (j.1 : ℝ) ≤ B := by exact_mod_cast (j.2.le.trans hnB)
      have : (-(B : ℤ) : ℝ) < F.φ ⟨j.1, j.2⟩ + a := by
        simp only [a, Int.cast_sub, Int.cast_one, Int.cast_natCast]
        linarith
      exact (Int.lt_ceil.mpr this).le
    · -- the upper bound on the phase
      change ⌈F.φ ⟨j.1, j.2⟩ + a⌉ ≤ 1
      have h0 : F.φ ⟨j.1, j.2⟩ ≤ F.φ ⟨0, hn⟩ :=
        F.hφ.antitone (Fin.mk_le_mk.mpr (Nat.zero_le _))
      have : F.φ ⟨j.1, j.2⟩ + a ≤ (1 : ℤ) := by
        have := Int.le_ceil (F.φ ⟨0, hn⟩)
        simp only [a, Int.cast_sub, Int.cast_one]
        linarith
      exact Int.ceil_le.mpr this
  have hgood : ∃ E', Good E' (σ.hnKey G) := ⟨E⟦a⟧, hGrig, G, hG, rfl⟩
  refine ⟨rep (σ.hnKey G), ⟨_, hkeyG, rfl⟩, -a, ?_⟩
  obtain ⟨hrig₀, F₀, hF₀, hkey₀⟩ : Good (rep (σ.hnKey G)) (σ.hnKey G) := by
    simp only [rep, hgood, ↓reduceDIte]
    exact hgood.choose_spec
  obtain ⟨i⟩ := σ.nonempty_iso_of_hnKey_eq D e hdet hss hGrig hrig₀ G F₀ hG hF₀ hkey₀.symm
  exact ⟨(shiftShiftNeg E a).symm ≪≫ (shiftFunctor C (-a)).mapIso i⟩

omit [IsTriangulated C] [∀ n : ℤ, (shiftFunctor C n).Linear k] [SerreFunctor.HomFinite k C] in
/-- **The transport along a comparison of masses.** If the conclusion of
`exists_finite_rigid_of_mass_le` holds at `σ'` for every bound, and `m_{σ'}(E) ≤ c · m_σ(E)` for
every object, it holds at `σ`. At finite distance in a space of stability conditions,
`c = e^{d(σ, σ')}` (`StabilitySpaceHypotheses.mass_le_exp_dist`). -/
theorem exists_finite_rigid_of_mass_le_of_comparison (σ' : WithClassMap C v) {c : ℝ}
    (hc : ∀ E, σ'.mass E ≤ c * σ.mass E) (hc0 : 0 ≤ c)
    (h' : ∀ T : ℝ, ∃ S : Set C, S.Finite ∧ ∀ E : C, Indecomposable E → selfExtDim k E = 0 →
      σ'.mass E ≤ T → ∃ F ∈ S, ∃ a : ℤ, Nonempty (E ≅ F⟦a⟧)) (T : ℝ) :
    ∃ S : Set C, S.Finite ∧ ∀ E : C, Indecomposable E → selfExtDim k E = 0 → σ.mass E ≤ T →
      ∃ F ∈ S, ∃ a : ℤ, Nonempty (E ≅ F⟦a⟧) := by
  obtain ⟨S, hS, hS'⟩ := h' (c * T)
  exact ⟨S, hS, fun E hE hrig hm =>
    hS' E hE hrig ((hc E).trans (mul_le_mul_of_nonneg_left hm hc0))⟩

end Finiteness

end PreStabilityCondition.WithClassMap

end CategoryTheory.Triangulated
