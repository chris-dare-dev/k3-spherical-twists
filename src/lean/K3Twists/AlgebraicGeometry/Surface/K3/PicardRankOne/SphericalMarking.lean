/-
Copyright (c) 2026 Chris Dare. All rights reserved.
Released under the MIT license.
-/
import K3Twists.AlgebraicGeometry.Surface.K3.PicardRankOne.VisibilityCorollaries
import K3Twists.GroupTheory.FreeGroup.CyclicConjugacy

/-!
# Spherical objects up to shift and marked punctures

For a rank-one K3 visibility datum, the spherical objects modulo all integral shifts are
in bijection with the marked punctures. The marking respects any action of autoequivalences
on the cover which carries a sight segment to a sight segment and acts on the underlying
root up to sign. Transitivity of deck transformations above a hole then expresses every
spherical object as a shift of a deck translate of the sphere at the chosen puncture.
-/

noncomputable section

namespace AlgebraicGeometry.K3.PicardRankOne

open MukaiVector

namespace VisibilityHypotheses

variable {Obj Stab Mark Γ : Type*} [AddAction ℤ Obj] [TopologicalSpace Stab] [Group Γ]
  [MulAction Γ Obj] [MulAction Γ Stab] (I : VisibilityHypotheses Obj Stab Mark Γ)

/-- The spherical isomorphism classes, modulo integral shifts. -/
abbrev SphericalShiftOrbits :=
  Quotient (Setoid.comap (Subtype.val : {E : Obj // I.Spherical E} → Obj)
    (AddAction.orbitRel ℤ Obj))

/-- A shift preserves the marked puncture. -/
theorem marking_vadd {E : Obj} (hE : I.Spherical E) (k : ℤ) :
    I.marking (I.spherical_vadd k E hE) = I.marking hE := by
  obtain ⟨n, hn⟩ := I.exists_eq_vadd_sphere_marking hE
  exact I.marking_eq _ (n := k + n) (by rw [add_vadd, ← hn])

/-- A puncture is the marking of its own sphere. -/
theorem marking_sphere (ℓ : Mark) : I.marking (I.spherical_sphere ℓ) = ℓ :=
  I.marking_eq _ (n := 0) (zero_vadd _ _).symm

/-- The bijection between spherical objects up to shift and marked punctures. Its inverse
takes the shift orbit of the sphere attached to the puncture. -/
def markingEquiv : I.SphericalShiftOrbits ≃ Mark where
  toFun := Quotient.lift (fun E : {E : Obj // I.Spherical E} ↦ I.marking E.property) (by
    rintro ⟨E, hE⟩ ⟨F, hF⟩ ⟨k, hk⟩
    change k +ᵥ F = E at hk
    subst E
    exact I.marking_vadd hF k)
  invFun ℓ := Quotient.mk _ ⟨I.sphere ℓ, I.spherical_sphere ℓ⟩
  left_inv := by
    rintro ⟨⟨E, hE⟩⟩
    obtain ⟨k, hk⟩ := I.exists_eq_vadd_sphere_marking hE
    apply Quotient.sound
    refine ⟨-k, ?_⟩
    change -k +ᵥ E = I.sphere (I.marking hE)
    conv_lhs => rw [hk, ← add_vadd, neg_add_cancel, zero_vadd]
  right_inv := I.marking_sphere

/-- Two visible punctures above the same hole coincide. At a point seeing them both
their spheres are stable of the same class and hence differ by an even shift. -/
theorem eq_of_sees_of_root_eq {σ : Stab} {ℓ ℓ' : Mark}
    (h : I.Sees σ ℓ) (h' : I.Sees σ ℓ') (hr : I.root ℓ = I.root ℓ') : ℓ = ℓ' := by
  obtain ⟨k, hk⟩ := I.exists_vadd_two_mul_eq_of_stable (I.spherical_sphere ℓ')
    (I.stable_sphere_of_sees h) (I.stable_sphere_of_sees h') (by simpa only [I.cl_sphere])
  exact I.sphere_injective _ _ _ hk.symm

section Action

variable [MulAction Γ Mark]

/-- An action on punctures that transports visibility and the underlying root line agrees
with the action on the spherical markings. -/
theorem marking_smul (g : Γ)
    (hsph : ∀ E, I.Spherical E → I.Spherical (g • E))
    (hshift : ∀ (k : ℤ) (E : Obj), g • (k +ᵥ E) = k +ᵥ g • E)
    (hsee : ∀ σ ℓ, I.Sees σ ℓ → I.Sees (g • σ) (g • ℓ))
    (hroot : ∀ ℓ, I.act g (I.root ℓ) = I.root (g • ℓ) ∨
      I.act g (I.root ℓ) = -I.root (g • ℓ))
    {E : Obj} (hE : I.Spherical E) : I.marking (hsph E hE) = g • I.marking hE := by
  have hmark (ℓ : Mark) : I.marking (hsph _ (I.spherical_sphere ℓ)) = g • ℓ := by
    obtain ⟨σ, hσ, hst⟩ := I.exists_stable_sphere ℓ
    apply I.eq_of_sees_of_root_eq ((I.stable_iff_sees_marking _).mp ((I.stable_smul g σ _).mpr hst))
      (hsee σ ℓ hσ)
    rw [I.root_marking, posClass, I.cl_smul, I.cl_sphere]
    obtain h | h := hroot ℓ
    · simp only [h, I.root_r_pos, ite_true]
    · have hr := I.root_r_pos (g • ℓ)
      simp only [h, neg_r, neg_pos, not_lt_of_ge hr.le, ite_false]
      ext <;> simp
  obtain ⟨k, hk⟩ := I.exists_eq_vadd_sphere_marking hE
  have he : g • E = k +ᵥ g • I.sphere (I.marking hE) := by rw [← hshift, ← hk]
  obtain ⟨m, hm⟩ := I.exists_eq_vadd_sphere_marking (hsph _ (I.spherical_sphere (I.marking hE)))
  exact I.marking_eq _ (n := k + m) (by rw [he, hm, add_vadd, hmark])

end Action

/-- Every spherical object is a shifted deck translate of the chosen sphere over its
positive-rank root. Here the deck group is transitive in each puncture fibre. -/
theorem exists_eq_vadd_deck_sphere [MulAction Γ Mark] (deck : Subgroup Γ)
    (base : (δ : MukaiVector ℤ) → IsRoot I.d δ → 0 < δ.r → Mark)
    (htrans : ∀ ℓ, ∃ g ∈ deck, g • base (I.root ℓ) (I.isRoot_root ℓ) (I.root_r_pos ℓ) = ℓ)
    (hsph : ∀ (g : Γ), g ∈ deck → ∀ E, I.Spherical E → I.Spherical (g • E))
    (hshift : ∀ (g : Γ), g ∈ deck → ∀ (k : ℤ) (E : Obj), g • (k +ᵥ E) = k +ᵥ g • E)
    (hsee : ∀ (g : Γ), g ∈ deck → ∀ σ ℓ, I.Sees σ ℓ → I.Sees (g • σ) (g • ℓ))
    (hroot : ∀ (g : Γ), g ∈ deck → ∀ ℓ, I.act g (I.root ℓ) = I.root (g • ℓ))
    {E : Obj} (hE : I.Spherical E) :
    ∃ (g : Γ) (_ : g ∈ deck) (k : ℤ), E =
      k +ᵥ g • I.sphere (base (I.posClass E) (I.isRoot_posClass hE) (I.posClass_r_pos hE)) := by
  let ℓ := I.marking hE
  let ℓ₀ := base (I.root ℓ) (I.isRoot_root ℓ) (I.root_r_pos ℓ)
  obtain ⟨g, hg, hℓ⟩ := htrans ℓ
  have hm : I.marking (hsph g hg _ (I.spherical_sphere ℓ₀)) = ℓ := by
    rw [I.marking_smul g (hsph g hg) (hshift g hg) (hsee g hg)
      (fun ℓ ↦ Or.inl (hroot g hg ℓ)) (I.spherical_sphere ℓ₀), I.marking_sphere]
    exact hℓ
  obtain ⟨n, hn⟩ := I.exists_eq_vadd_sphere_marking hE
  obtain ⟨m, hm'⟩ := I.exists_eq_vadd_sphere_marking (hsph g hg _ (I.spherical_sphere ℓ₀))
  rw [hm] at hm'
  refine ⟨g, hg, n - m, ?_⟩
  have hbase : ℓ₀ = base (I.posClass E) (I.isRoot_posClass hE) (I.posClass_r_pos hE) := by
    dsimp [ℓ₀, ℓ]
    congr 1
    exact I.root_marking hE
  rw [← hbase, hm', ← add_vadd, sub_add_cancel, ← hn]

end VisibilityHypotheses

/-- In the free deck group, different presentations over one hole determine the same
puncture. A squared twist is invariant under shifts of its object and is conjugated by
autoequivalences (Seidel–Thomas, Lemma 2.11). The basis loop of a hole fixes its marked
puncture, and the centralizer of that loop consists of its powers. -/
theorem deck_smul_puncture_eq_of_shift_eq {Obj Mark G ι : Type*} [AddAction ℤ Obj]
    [Group G] [MulAction G Obj] [MulAction G Mark] (e : FreeGroup ι ≃* G)
    (twistSq : Obj → G) (i : ι) (S : Obj) (P : Mark)
    (hshift : ∀ (k : ℤ) E, twistSq (k +ᵥ E) = twistSq E)
    (hconj : ∀ (g : G) E, twistSq (g • E) = g * twistSq E * g⁻¹)
    (hgen : twistSq S = e (FreeGroup.of i)) (hloop : e (FreeGroup.of i) • P = P)
    {g h : G} {k : ℤ} (hk : k +ᵥ g • S = h • S) : g • P = h • P := by
  have heq := congrArg twistSq hk
  rw [hshift, hconj, hconj, hgen] at heq
  have hh := congrArg (fun t ↦ h⁻¹ * t * g) heq
  have hcomm : Commute (e (FreeGroup.of i)) (h⁻¹ * g) := by
    simpa [Commute, SemiconjBy, mul_assoc] using hh.symm
  obtain ⟨n, hn⟩ := (FreeGroup.commute_conj_basis_iff e 1 i).mp (by simpa using hcomm)
  simp only [one_mul, inv_one, mul_one] at hn
  have hfix : h⁻¹ * g ∈ MulAction.stabilizer G P := by
    rw [hn]
    exact (MulAction.stabilizer G P).zpow_mem hloop n
  change (h⁻¹ * g) • P = P at hfix
  have : h⁻¹ • (g • P) = P := by simpa only [mul_smul] using hfix
  simpa only [smul_inv_smul] using congrArg (h • ·) this

end AlgebraicGeometry.K3.PicardRankOne
