/-
Copyright (c) 2026 Chris Dare. All rights reserved.
Released under the MIT license.
-/
import K3Twists.CategoryTheory.Triangulated.DegreeSeparation
import K3Twists.CategoryTheory.Triangulated.StabilityCondition.Rigid.Determined
import K3Twists.CategoryTheory.Triangulated.StabilityCondition.Rigid.StableSpherical
import K3Twists.CategoryTheory.Triangulated.StabilityCondition.Wall.PointWall

/-!
# Rigid semistable objects at a generic central charge

A central charge `Z : Λ → ℂ` is **generic** (`AddMonoidHom.IsGenericCharge`) if two classes whose
charges are linearly dependent over `ℝ` are linearly dependent over `ℤ`. Let `σ` be a
prestability condition with generic charge on a Hom-finite triangulated category over an
algebraically closed field, with Serre functor `⟦2⟧`, whose Euler form descends along the class
map to a bilinear form `χ` on a torsion-free lattice `Λ`.

* `PreStabilityCondition.WithClassMap.classOf_eq_of_isGenericCharge`: two rigid stable objects of
  one phase have the same class: both classes have square `2`, and a relation `a u + b u' = 0`
  forces `a = ± b`, the sign `+` being excluded because the charges point the same way.
* `PreStabilityCondition.WithClassMap.nonempty_iso_of_isGenericCharge`: so **a phase has at most
  one rigid stable object up to isomorphism**; it is spherical.
* `nonempty_iso_of_tower_of_rigid`: an object with a tower all of whose factors are isomorphic to
  a rigid object `U` is a sum of copies of `U`: two such towers of the same length give
  isomorphic objects.
* `PreStabilityCondition.WithClassMap.rigidSemistableDeterminedByClass_of_isGenericCharge`: a
  nonzero rigid semistable object is a sum of copies of the rigid stable object of its phase,
  provided its stable factors are rigid (`RigidStableTowers`); hence it is determined by its phase
  and class.
* `PreStabilityCondition.WithClassMap.exists_finite_rigid_of_mass_le_of_isGenericCharge`:
  finitely many indecomposable rigid objects of bounded mass up to shift, at a generic charge,
  from the input `OpenOrbitInput` and `RigidStableTowers`.

## Tags

generic central charge, rigid object, spherical object, stable object
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated Module

universe w w' v u

/-- **A generic central charge**: if `Z(u)` and `Z(u')` are linearly dependent over `ℝ`, that is
`Im(Z(u) · conj Z(u')) = 0`, then `u` and `u'` satisfy a nontrivial integral relation. -/
def AddMonoidHom.IsGenericCharge {Λ : Type*} [AddCommGroup Λ] (Z : Λ →+ ℂ) : Prop :=
  ∀ u u' : Λ, (Z u * (starRingEnd ℂ) (Z u')).im = 0 →
    ∃ a b : ℤ, (a ≠ 0 ∨ b ≠ 0) ∧ a • u + b • u' = 0

namespace CategoryTheory.Triangulated

section Split

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [HasZeroObject C] [HasShift C ℤ]
  [Preadditive C] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] [Linear k C]
  [SerreFunctor.HomFinite k C]

/-- **Iterated self-extensions of a rigid object split**: two objects with towers of the same
length all of whose factors are isomorphic to a rigid object `U` are isomorphic. -/
theorem nonempty_iso_of_tower_of_rigid {U A A' : C} (hU : selfExtDim k U = 0)
    (T : PostnikovTower C A) (T' : PostnikovTower C A') (hT : ∀ i, Nonempty (T.factor i ≅ U))
    (hT' : ∀ i, Nonempty (T'.factor i ≅ U)) (hn : T.n = T'.n) : Nonempty (A ≅ A') := by
  have hUU : ∀ f : U ⟶ U⟦(1 : ℤ)⟧, f = 0 := fun f =>
    (Module.finrank_zero_iff.mp hU).elim f 0
  -- `Hom(F, X⟦1⟧) = 0` for `F ≅ U` and `X` a chain object
  have hvan : ∀ {E : C} (P : PostnikovTower C E), (∀ i, Nonempty (P.factor i ≅ U)) →
      ∀ j (hj : j ≤ P.n) (F : C), Nonempty (F ≅ U) →
        ∀ f : F ⟶ (P.chain.obj' j hj)⟦(1 : ℤ)⟧, f = 0 := by
    intro E P hP j hj F ⟨eF⟩ f
    have h := P.hom_chain_shift_eq_zero U 1 j hj (fun i _ g =>
      hom_shift_eq_zero_of_iso (hP i).some.symm hUU g)
    rw [← Iso.hom_inv_id_assoc eF f, h (eF.inv ≫ f), comp_zero]
  have key : ∀ j (hj : j ≤ T.n), Nonempty (T.chain.obj' j hj ≅ T'.chain.obj' j (hn ▸ hj)) := by
    intro j
    induction j with
    | zero => exact fun hj => ⟨(T.base_isZero : IsZero (T.chain.obj' 0 hj)).iso T'.base_isZero⟩
    | succ j ih =>
      intro hj
      obtain ⟨ι⟩ := ih (by lia)
      let i : Fin T.n := ⟨j, by lia⟩
      let i' : Fin T'.n := ⟨j, by lia⟩
      have hz : (T.triangle i).mor₃ = 0 :=
        hom_shift_eq_zero_of_iso (T.triangle_obj₁ i).some.symm
          (hvan T hT j (by lia) _ (hT i)) _
      have hz' : (T'.triangle i').mor₃ = 0 :=
        hom_shift_eq_zero_of_iso (T'.triangle_obj₁ i').some.symm
          (hvan T' hT' j (by lia) _ (hT' i')) _
      obtain ⟨ε, -, -⟩ := exists_iso_binaryBiproduct_of_distTriang _ (T.triangle_dist i) hz
      obtain ⟨ε', -, -⟩ := exists_iso_binaryBiproduct_of_distTriang _ (T'.triangle_dist i') hz'
      let α : (T.triangle i).obj₁ ≅ (T'.triangle i').obj₁ :=
        (T.triangle_obj₁ i).some ≪≫ ι ≪≫ (T'.triangle_obj₁ i').some.symm
      let β : (T.triangle i).obj₃ ≅ (T'.triangle i').obj₃ := (hT i).some ≪≫ (hT' i').some.symm
      exact ⟨(T.triangle_obj₂ i).some.symm ≪≫ ε ≪≫ biprod.mapIso α β ≪≫ ε'.symm ≪≫
        (T'.triangle_obj₂ i').some⟩
  obtain ⟨ι⟩ := key T.n le_rfl
  have hG : T'.chain.obj' T.n (hn ▸ le_rfl) = T'.chain.right :=
    congrArg T'.chain.obj (Fin.ext (by simp [hn]))
  exact ⟨T.top_iso.some.symm ≪≫ ι ≪≫ eqToIso hG ≪≫ T'.top_iso.some⟩

end Split

namespace PreStabilityCondition.WithClassMap

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [HasZeroObject C] [HasShift C ℤ]
  [Preadditive C] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] [IsTriangulated C]
  [Linear k C] [∀ n : ℤ, (shiftFunctor C n).Linear k] [SerreFunctor.HomFinite k C]
  {Λ : Type w'} [AddCommGroup Λ] {v : K₀ C →+ Λ} (σ : WithClassMap C v)

omit [IsTriangulated C] [Linear k C] [∀ n : ℤ, (shiftFunctor C n).Linear k]
  [SerreFunctor.HomFinite k C] in
/-- At a generic charge, the classes of two nonzero semistable objects of one phase satisfy a
nontrivial integral relation. -/
theorem exists_rel_of_isGenericCharge (hgen : σ.Z.IsGenericCharge) {φ : ℝ} {X Y : C}
    (hX : σ.slicing.P φ X) (hX0 : ¬IsZero X) (hY : σ.slicing.P φ Y) (hY0 : ¬IsZero Y) :
    ∃ a b : ℤ, (a ≠ 0 ∨ b ≠ 0) ∧ a • classOf C v X + b • classOf C v Y = 0 := by
  refine hgen _ _ ?_
  obtain ⟨m, -, hm⟩ := σ.compat φ X hX hX0
  obtain ⟨m', -, hm'⟩ := σ.compat φ Y hY hY0
  rw [← charge_def, ← charge_def, hm, hm']
  have hexp : Complex.exp ((Real.pi * φ : ℝ) * Complex.I) *
      (starRingEnd ℂ) (Complex.exp ((Real.pi * φ : ℝ) * Complex.I)) = 1 := by
    rw [← Complex.exp_conj, ← Complex.exp_add]
    simp [Complex.conj_ofReal]
  rw [map_mul, Complex.conj_ofReal,
    show (m : ℂ) * Complex.exp ((Real.pi * φ : ℝ) * Complex.I) *
        ((m' : ℂ) * (starRingEnd ℂ) (Complex.exp ((Real.pi * φ : ℝ) * Complex.I))) =
      ((m * m' : ℝ) : ℂ) * (Complex.exp ((Real.pi * φ : ℝ) * Complex.I) *
        (starRingEnd ℂ) (Complex.exp ((Real.pi * φ : ℝ) * Complex.I))) by push_cast; ring,
    hexp, mul_one, Complex.ofReal_im]

variable [IsAlgClosed k] {D : SerreFunctor.SerreFunctorData k C}
  (e : D.S ≅ shiftFunctor C (2 : ℤ))

include e in
/-- A rigid stable object has Euler self-pairing two. -/
theorem euler_self_eq_two_of_rigid {φ : ℝ} {S : C} (hS : σ.slicing.IsStable φ S)
    (hrig : selfExtDim k S = 0) : euler k S S = 2 := by
  rw [D.euler_self_eq_two_mul_finrank_sub (e.app S)
    (fun i hi f => σ.hom_shift_eq_zero_of_neg hS.1 hS.1 i hi f), σ.finrank_end_of_isStable k hS,
    hrig]
  norm_num

include e in
/-- **At a generic charge, two rigid stable objects of one phase have the same class**, when the
Euler form descends to a bilinear form on a torsion-free lattice. -/
theorem classOf_eq_of_isGenericCharge [NoZeroSMulDivisors ℤ Λ] (χ : Λ →+ Λ →+ ℤ)
    (hdesc : ∀ X Y : C, euler k X Y = χ (classOf C v X) (classOf C v Y))
    (hgen : σ.Z.IsGenericCharge) {φ : ℝ} {S S' : C} (hS : σ.slicing.IsStable φ S)
    (hS' : σ.slicing.IsStable φ S') (hrig : selfExtDim k S = 0) (hrig' : selfExtDim k S' = 0) :
    classOf C v S = classOf C v S' := by
  set u := classOf C v S
  set u' := classOf C v S'
  have hu : χ u u = 2 := by rw [← hdesc]; exact σ.euler_self_eq_two_of_rigid e hS hrig
  have hu' : χ u' u' = 2 := by rw [← hdesc]; exact σ.euler_self_eq_two_of_rigid e hS' hrig'
  obtain ⟨a, b, hab, hrel⟩ := σ.exists_rel_of_isGenericCharge hgen hS.1 hS.2.1 hS'.1 hS'.2.1
  -- the relation gives `a² χ(u, u) = b² χ(u', u')`
  have hau : a • u = -(b • u') := eq_neg_of_add_eq_zero_left hrel
  have hsq : a * a * 2 = b * b * 2 := by
    have := congrArg (fun x => χ x x) hau
    simp only [map_zsmul, AddMonoidHom.zsmul_apply, map_neg, AddMonoidHom.neg_apply,
      smul_eq_mul, hu, hu'] at this
    linarith
  have hab2 : a = b ∨ a = -b := by
    have : (a - b) * (a + b) = 0 := by linarith
    rcases mul_eq_zero.mp this with h | h
    · exact Or.inl (by linarith)
    · exact Or.inr (by linarith)
  have ha : a ≠ 0 := by
    rintro rfl
    rcases hab2 with h | h <;> simp_all
  rcases hab2 with h | h
  · -- `a • (u + u') = 0`, so `u' = -u`, which reverses the charge
    exfalso
    have hsum : u + u' = 0 := by
      rw [h, ← smul_add] at hrel
      exact (smul_eq_zero.mp hrel).resolve_left (h ▸ ha)
    obtain ⟨m, hm, hmZ⟩ := σ.compat φ S hS.1 hS.2.1
    obtain ⟨m', hm', hmZ'⟩ := σ.compat φ S' hS'.1 hS'.2.1
    have hZ : σ.charge S + σ.charge S' = 0 := by
      rw [charge_def, charge_def, ← map_add, hsum, map_zero]
    rw [hmZ, hmZ', ← add_mul] at hZ
    rcases mul_eq_zero.mp hZ with h | h
    · have : (m + m' : ℝ) = 0 := by exact_mod_cast h
      linarith
    · exact Complex.exp_ne_zero _ h
  · have hb : b ≠ 0 := fun hb => ha (by rw [h, hb, neg_zero])
    have hdiff : b • (u' - u) = 0 := by
      rw [h, neg_smul] at hrel
      rw [smul_sub, ← hrel]
      abel
    exact (sub_eq_zero.mp ((smul_eq_zero.mp hdiff).resolve_left hb)).symm

include e in
/-- **At a generic charge, a phase has at most one rigid stable object**, and it is spherical. -/
theorem nonempty_iso_of_isGenericCharge [NoZeroSMulDivisors ℤ Λ] (χ : Λ →+ Λ →+ ℤ)
    (hdesc : ∀ X Y : C, euler k X Y = χ (classOf C v X) (classOf C v Y))
    (hgen : σ.Z.IsGenericCharge) {φ : ℝ} {S S' : C} (hS : σ.slicing.IsStable φ S)
    (hS' : σ.slicing.IsStable φ S') (hrig : selfExtDim k S = 0) (hrig' : selfExtDim k S' = 0) :
    Nonempty (S ≅ S') :=
  σ.nonempty_iso_of_classOf_eq (fun x y => χ x y) hdesc hS hS'
    (σ.isSphericalObject_of_isStable_of_euler_self_eq_two hS (e.app S)
      (σ.euler_self_eq_two_of_rigid e hS hrig))
    (σ.classOf_eq_of_isGenericCharge e χ hdesc hgen hS hS' hrig hrig').symm

variable (k) in
/-- **Rigid semistable objects have towers of rigid stable factors**: every nonzero rigid object
of phase `φ` has a Postnikov tower whose factors are stable of phase `φ` and rigid. This combines
the existence of Jordan–Hölder towers with the statement that the stable factors of a rigid
semistable object are rigid. -/
def RigidStableTowers : Prop :=
  ∀ ⦃φ : ℝ⦄ ⦃A : C⦄, σ.slicing.P φ A → ¬IsZero A → selfExtDim k A = 0 →
    ∃ T : PostnikovTower C A, ∀ j, σ.slicing.IsStable φ (T.factor j) ∧
      selfExtDim k (T.factor j) = 0

include e in
/-- **At a generic charge a nonzero rigid semistable object is a sum of copies of one stable
spherical object**: given `RigidStableTowers`, it has a tower all of whose factors are isomorphic
to a rigid stable object `S` of its phase. -/
theorem exists_tower_of_isGenericCharge [NoZeroSMulDivisors ℤ Λ] (χ : Λ →+ Λ →+ ℤ)
    (hdesc : ∀ X Y : C, euler k X Y = χ (classOf C v X) (classOf C v Y))
    (hgen : σ.Z.IsGenericCharge) (htow : σ.RigidStableTowers k) {φ : ℝ} {A : C}
    (hA : σ.slicing.P φ A) (hA0 : ¬IsZero A) (hrig : selfExtDim k A = 0) :
    ∃ S : C, σ.slicing.IsStable φ S ∧ selfExtDim k S = 0 ∧
      SerreFunctor.IsSphericalObject D 2 S ∧
        ∃ T : PostnikovTower C A, ∀ j, Nonempty (T.factor j ≅ S) := by
  obtain ⟨T, hT⟩ := htow hA hA0 hrig
  have hn : 0 < T.n := Nat.pos_of_ne_zero fun h => hA0 (T.isZero_of_length_zero h)
  let S := T.factor ⟨0, hn⟩
  refine ⟨S, (hT _).1, (hT _).2,
    σ.isSphericalObject_of_isStable_of_euler_self_eq_two (hT _).1 (e.app S)
      (σ.euler_self_eq_two_of_rigid e (hT _).1 (hT _).2), T, fun j => ?_⟩
  obtain ⟨ι⟩ := σ.nonempty_iso_of_isGenericCharge e χ hdesc hgen (hT j).1 (hT ⟨0, hn⟩).1
    (hT j).2 (hT ⟨0, hn⟩).2
  exact ⟨ι⟩

include e in
/-- **At a generic charge a rigid semistable object is determined by its phase and class**, given
`RigidStableTowers`. -/
theorem rigidSemistableDeterminedByClass_of_isGenericCharge [NoZeroSMulDivisors ℤ Λ]
    (χ : Λ →+ Λ →+ ℤ) (hdesc : ∀ X Y : C, euler k X Y = χ (classOf C v X) (classOf C v Y))
    (hgen : σ.Z.IsGenericCharge) (htow : σ.RigidStableTowers k) :
    RigidSemistableDeterminedByClass k σ := by
  intro φ X Y hX hY hX0 hY0 hXr hYr hcl
  obtain ⟨S, hS, hSr, -, T, hT⟩ :=
    σ.exists_tower_of_isGenericCharge e χ hdesc hgen htow hX hX0 hXr
  obtain ⟨S', hS', hS'r, -, T', hT'⟩ :=
    σ.exists_tower_of_isGenericCharge e χ hdesc hgen htow hY hY0 hYr
  obtain ⟨ι⟩ := σ.nonempty_iso_of_isGenericCharge e χ hdesc hgen hS hS' hSr hS'r
  have hT'' : ∀ j, Nonempty (T'.factor j ≅ S) := fun j => ⟨(hT' j).some ≪≫ ι.symm⟩
  -- the classes: `[X] = n [S]` and `[Y] = n' [S]`
  have hcls : ∀ {E : C} (P : PostnikovTower C E), (∀ j, Nonempty (P.factor j ≅ S)) →
      classOf C v E = P.n • classOf C v S := by
    intro E P hP
    rw [classOf_postnikovTower_eq_sum,
      Finset.sum_congr rfl fun j _ => classOf_iso C v (hP j).some]
    simp
  have hS0 : classOf C v S ≠ 0 := by
    intro h0
    obtain ⟨m, hm, hmZ⟩ := σ.compat φ S hS.1 hS.2.1
    rw [charge_def, h0, map_zero] at hmZ
    rcases mul_eq_zero.mp hmZ.symm with h | h
    · have : m = 0 := by exact_mod_cast h
      linarith
    · exact Complex.exp_ne_zero _ h
  have hn : T.n = T'.n := by
    rw [hcls T hT, hcls T' hT''] at hcl
    have h2 : ((T.n : ℤ) - T'.n) • classOf C v S = 0 := by
      rw [sub_smul, natCast_zsmul, natCast_zsmul, hcl, sub_self]
    have := (smul_eq_zero.mp h2).resolve_right hS0
    lia
  exact nonempty_iso_of_tower_of_rigid hSr T T' hT hT'' hn

include e in
/-- **Finitely many rigid objects of bounded mass, up to shift, at a generic charge**, from the
input `OpenOrbitInput` and `RigidStableTowers`: for every `T` there is a finite set `S` of objects
such that every indecomposable rigid object of mass at most `T` is isomorphic to a shift of a
member of `S`. -/
theorem exists_finite_rigid_of_mass_le_of_isGenericCharge [NoZeroSMulDivisors ℤ Λ]
    (hOO : OpenOrbitInput.{w, v} k) (χ : Λ →+ Λ →+ ℤ)
    (hdesc : ∀ X Y : C, euler k X Y = χ (classOf C v X) (classOf C v Y))
    (hgen : σ.Z.IsGenericCharge) (htow : σ.RigidStableTowers k) {N : Λ → ℝ} {K : ℝ}
    (hK : σ.HasSupport N K) (hN : ∀ r : ℝ, {x | N x ≤ r}.Finite)
    (hs₀ : ∃ s₀ : ℝ, 0 < s₀ ∧ ∀ φ X, σ.slicing.P φ X → ¬IsZero X → s₀ ≤ ‖σ.charge X‖)
    (T : ℝ) :
    ∃ S : Set C, S.Finite ∧ ∀ E : C, Indecomposable E → selfExtDim k E = 0 → σ.mass E ≤ T →
      ∃ F ∈ S, ∃ a : ℤ, Nonempty (E ≅ F⟦a⟧) :=
  σ.exists_finite_rigid_of_mass_le_of_openOrbit hOO D e
    (σ.rigidSemistableDeterminedByClass_of_isGenericCharge e χ hdesc hgen htow) hK hN hs₀ T

end PreStabilityCondition.WithClassMap

end CategoryTheory.Triangulated
