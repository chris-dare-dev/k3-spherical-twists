/-
Copyright (c) 2026 Chris Dare. All rights reserved.
Released under the MIT license.
-/
import K3Twists.RepresentationTheory.Quiver.Kronecker.RigidRep

/-!
# The rigid representation as a nonsplit extension

The bookkeeping of the example "a module with arrows in both directions" for
`M = Quiver.Kronecker.rigidRep k ι`. Let `S₁` be the simple representation at vertex zero
(`DoubledRep.simpleZero`) and `E = (H', W)` the subrepresentation `RigidRep.upperCorner`, of
dimension vector `(g² - 1, g)`. Then `M/E ≅ S₁` and:

* `RigidRep.finrank_Hom_simpleZero_upper`: `dim Hom(S₁, E) = g² - 1`;
* `RigidRep.Hom_upper_simpleZero_eq_bot`: `Hom(E, S₁) = 0`;
* `RigidRep.finrank_Ext1_simpleZero_upper`: `dim Ext¹(S₁, E) = 1`, by `DoubledRep.finrank_Ext1`;
* `RigidRep.toSimpleZero_mem_Hom`, `RigidRep.ker_toSimpleZero`: the projection `M → S₁` is a
  morphism with kernel `E`;
* `RigidRep.not_exists_section_toSimpleZero`: it has no section, so `M` is a nonsplit extension of
  `S₁` by `E`;
* `RigidRep.finrank_Hom_simpleZero_rigidRep`: `dim Hom(S₁, M) = g² - 1`, so the map
  `Hom(S₁, M) → Hom(S₁, S₁)` vanishes.

`DoubledRep.homSimpleZeroEquiv` identifies `Hom(S₁, N)` with the common kernel of the arrows
`A i` of `N`.

Not formalized here: that a nonzero class of `Ext¹(S₁, E)` determines `M` up to isomorphism,
which needs the correspondence between `Ext¹` and extensions.
-/

namespace Quiver.Kronecker

open Module

namespace DoubledRep

variable (k : Type*) [Field k] (ι : Type*)

/-- The simple representation `S₁` at vertex zero: `k` at vertex zero, `0` at vertex one. -/
def simpleZero : DoubledRep k ι k Unit where
  A _ := 0
  B _ := 0

variable {k ι}

@[simp] lemma simpleZero_A (i : ι) : (simpleZero k ι).A i = 0 := rfl

@[simp] lemma simpleZero_B (i : ι) : (simpleZero k ι).B i = 0 := rfl

theorem simpleZero_isPreprojective [Fintype ι] : (simpleZero k ι).IsPreprojective := by
  simp [IsPreprojective]

variable {W₀ W₁ : Type*} [AddCommGroup W₀] [Module k W₀] [AddCommGroup W₁] [Module k W₁]

/-- `Hom(S₁, N)` is the common kernel of the arrows `A i` of `N`, by `f ↦ f₀ 1`. -/
noncomputable def homSimpleZeroEquiv (N : DoubledRep k ι W₀ W₁) :
    Hom (simpleZero k ι) N ≃ₗ[k] (⨅ i, LinearMap.ker (N.A i) : Submodule k W₀) where
  toFun f := ⟨f.1.1 1, (Submodule.mem_iInf _).mpr fun i ↦ by
    simpa using (LinearMap.congr_fun (f.2 i).1 1).symm⟩
  invFun v := ⟨(LinearMap.toSpanSingleton k W₀ v, 0), fun i ↦ ⟨LinearMap.ext_ring <| by
    simpa using ((Submodule.mem_iInf _).mp v.2 i).symm, by simp⟩⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv f := Subtype.ext <| Prod.ext (LinearMap.ext_ring <| by simp)
    (LinearMap.ext fun x ↦ by rw [Subsingleton.elim x 0, map_zero, map_zero])
  right_inv v := Subtype.ext <| by simp

theorem finrank_Hom_simpleZero (N : DoubledRep k ι W₀ W₁) :
    finrank k (Hom (simpleZero k ι) N) = finrank k (⨅ i, LinearMap.ker (N.A i) : Submodule k W₀) :=
  (homSimpleZeroEquiv N).finrank_eq

end DoubledRep

open DoubledRep RigidRep

variable {k : Type*} [Field k] {ι : Type*} [DecidableEq ι] [Fintype ι]

namespace RigidRep

/-- The projection `M → S₁`: the coordinate `s` of `(h, s) ∈ H' × k` at vertex zero. -/
noncomputable def toSimpleZero :
    ((H k ι × k) →ₗ[k] k) × ((ι → k) →ₗ[k] Unit) :=
  (LinearMap.snd k (H k ι) k, 0)

theorem toSimpleZero_mem_Hom : toSimpleZero ∈ Hom (rigidRep k ι) (simpleZero k ι) :=
  fun i ↦ ⟨by ext, by ext; simp [toSimpleZero]⟩

omit [Fintype ι] in
/-- The kernel of `M → S₁` is the subrepresentation `E = (H', W)`. -/
theorem ker_toSimpleZero :
    (LinearMap.ker (toSimpleZero (k := k) (ι := ι)).1,
      LinearMap.ker (toSimpleZero (k := k) (ι := ι)).2) =
      ((upperCorner : (rigidRep k ι).subreps) : Submodule k (H k ι × k) × Submodule k (ι → k)) :=
  Prod.ext (LinearMap.ker_snd ..) (LinearMap.ker_eq_top.mpr (Subsingleton.elim _ _))

lemma finrank_upper₁ : finrank k ((upperCorner : (rigidRep k ι).subreps) :
    Submodule k (H k ι × k) × Submodule k (ι → k)).2 = Fintype.card ι := by
  show finrank k (⊤ : Submodule k (ι → k)) = _
  rw [finrank_top, Module.finrank_pi]

/-- **`Hom(E, S₁) = 0`**: the images of the arrows `B i` span `H'`. -/
theorem Hom_upper_simpleZero_eq_bot :
    Hom ((rigidRep k ι).restrict upperCorner) (simpleZero k ι) = ⊥ := by
  refine (Submodule.eq_bot_iff _).mpr fun f hf ↦ Prod.ext ?_
    (LinearMap.ext fun _ ↦ Subsingleton.elim _ _)
  let φ : H k ι →ₗ[k] ((upperCorner : (rigidRep k ι).subreps) :
      Submodule k (H k ι × k) × Submodule k (ι → k)).1 :=
    (LinearMap.inl k (H k ι) k).rangeRestrict
  have hφ : f.1 ∘ₗ φ = 0 := by
    refine LinearMap.ext fun h ↦ mem_of_forall_mk_single_mem
      (U := LinearMap.ker (f.1 ∘ₗ φ)) (fun i w ↦ ?_) h
    have := LinearMap.congr_fun (hf i).2 ⟨w, Submodule.mem_top⟩
    have e : φ (Submodule.Quotient.mk (Pi.single i w)) =
        ((rigidRep k ι).restrict upperCorner).B i ⟨w, Submodule.mem_top⟩ := Subtype.ext rfl
    rw [LinearMap.mem_ker, LinearMap.comp_apply, e]
    simpa using this
  refine LinearMap.ext fun x ↦ ?_
  obtain ⟨h, rfl⟩ := (LinearMap.inl k (H k ι) k).surjective_rangeRestrict x
  exact LinearMap.congr_fun hφ h

variable [Nonempty ι]

omit [Fintype ι] in
/-- A vector of `V₀ = H' × k` is killed by every `A i` iff it lies in `H'`. -/
lemma iInf_ker_A : (⨅ i, LinearMap.ker ((rigidRep k ι).A i) : Submodule k (H k ι × k)) =
    LinearMap.range (LinearMap.inl k (H k ι) k) := by
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  ext v
  simp only [Submodule.mem_iInf, LinearMap.mem_ker, rigidRep_A_apply, ← LinearMap.ker_snd,
    LinearMap.coe_snd]
  refine ⟨fun h ↦ ?_, fun h i ↦ by simp [h]⟩
  have := h i₀
  rw [smul_eq_zero] at this
  exact this.resolve_right fun h' ↦ by simpa using congr_fun h' i₀

/-- **`dim Hom(S₁, M) = g² - 1`**: a morphism `S₁ → M` lands in `H'`. -/
theorem finrank_Hom_simpleZero_rigidRep :
    finrank k (Hom (simpleZero k ι) (rigidRep k ι)) = Fintype.card ι ^ 2 - 1 := by
  rw [finrank_Hom_simpleZero, iInf_ker_A, finrank_range_inl]

omit [Fintype ι] in
/-- **`M` does not split**: every morphism `S₁ → M` composes to zero with `M → S₁`, so the map
`Hom(S₁, M) → Hom(S₁, S₁)` vanishes and the projection has no section. -/
theorem toSimpleZero_comp_eq_zero {f} (hf : f ∈ Hom (simpleZero k ι) (rigidRep k ι)) :
    (toSimpleZero (k := k) (ι := ι)).1 ∘ₗ f.1 = 0 := by
  refine LinearMap.ext_ring ?_
  have := (SetLike.ext_iff.mp iInf_ker_A _).mp (homSimpleZeroEquiv (rigidRep k ι) ⟨f, hf⟩).2
  rw [← LinearMap.ker_snd] at this
  simpa [toSimpleZero, homSimpleZeroEquiv] using this

omit [Fintype ι] in
theorem not_exists_section_toSimpleZero :
    ¬ ∃ f ∈ Hom (simpleZero k ι) (rigidRep k ι),
      (toSimpleZero (k := k) (ι := ι)).1 ∘ₗ f.1 = LinearMap.id := by
  rintro ⟨f, hf, h⟩
  have := LinearMap.congr_fun ((toSimpleZero_comp_eq_zero hf).symm.trans h) 1
  simp at this

/-- The vertex-zero space of `E` is `H'`, of dimension `g² - 1`. -/
lemma finrank_upper₀ : finrank k ((upperCorner : (rigidRep k ι).subreps) :
    Submodule k (H k ι × k) × Submodule k (ι → k)).1 = Fintype.card ι ^ 2 - 1 :=
  finrank_range_inl

/-- **`dim Hom(S₁, E) = g² - 1`**: the arrows `A i` vanish on `H'`. -/
theorem finrank_Hom_simpleZero_upper :
    finrank k (Hom (simpleZero k ι) ((rigidRep k ι).restrict upperCorner)) =
      Fintype.card ι ^ 2 - 1 := by
  have htop : (⨅ i, LinearMap.ker (((rigidRep k ι).restrict upperCorner).A i) :
      Submodule k ((upperCorner : (rigidRep k ι).subreps) :
        Submodule k (H k ι × k) × Submodule k (ι → k)).1) = ⊤ := by
    refine Submodule.eq_top_iff'.mpr fun x ↦ (Submodule.mem_iInf _).mpr fun i ↦ ?_
    obtain ⟨h, hh⟩ := x.2
    exact Subtype.ext (by simp [← hh])
  rw [finrank_Hom_simpleZero, htop, finrank_top, finrank_upper₀]

/-- **`dim Ext¹(S₁, E) = 1`**, by `DoubledRep.finrank_Ext1`:
`dim Ext¹ + 2 (g² - 1) = g · g + (g² - 1) + 0`. -/
theorem finrank_Ext1_simpleZero_upper :
    finrank k (Ext1 (simpleZero k ι) ((rigidRep k ι).restrict upperCorner)) = 1 := by
  have h := finrank_Ext1 (simpleZero_isPreprojective (k := k) (ι := ι))
    (rigidRep_isPreprojective.restrict upperCorner)
  have h₂ : finrank k (Hom ((rigidRep k ι).restrict upperCorner) (simpleZero k ι)) = 0 := by
    rw [Hom_upper_simpleZero_eq_bot]
    exact finrank_bot k _
  have h₃ : finrank k Unit = 0 := Module.finrank_zero_of_subsingleton
  simp only [finrank_Hom_simpleZero_upper, h₂, finrank_upper₀, finrank_upper₁,
    Module.finrank_self, h₃] at h
  obtain ⟨m, hm⟩ : ∃ m, Fintype.card ι * Fintype.card ι = m + 1 :=
    ⟨_, (Nat.succ_pred_eq_of_pos (Nat.mul_pos Fintype.card_pos Fintype.card_pos)).symm⟩
  simp only [sq, one_mul, zero_mul, add_zero, hm] at h
  omega

end RigidRep

end Quiver.Kronecker
