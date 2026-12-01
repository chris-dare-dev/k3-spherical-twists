/-
Copyright (c) 2026 Chris Dare. All rights reserved.
Released under the MIT license.
-/
import K3Twists.Analysis.Complex.OrbitMass
import K3Twists.CategoryTheory.Triangulated.StabilityCondition.Mass.Directional

/-!
# Masses along a conformal orbit

For `τ ∈ ℂ` let `p_τ(x + iy) = ‖x + τy‖`, the norm after the real linear map that fixes `1` and
sends `i` to `τ` (`conformalSeminorm`). For `τ` in the upper half-plane this is the mass of the
stability condition moved by that matrix, whose HN filtrations are those of `σ`; `p_i` is the
norm. On an object `E` with HN factors of charges `α_j + i c_j`,

  `M_{σ,p_τ}(E) = Σ_j ‖α_j + c_j τ‖`

(`PreStabilityCondition.WithClassMap.massBy_conformalSeminorm_eq`), an orbit mass of
`Analysis/Complex/OrbitMass.lean`. So, as a function of `τ`, it is convex
(`PreStabilityCondition.WithClassMap.convexOn_massBy_conformalSeminorm`), Lipschitz with constant
`Σ_j |c_j|` (`PreStabilityCondition.WithClassMap.lipschitzWith_massBy_conformalSeminorm`), and
within `Σ_j |α_j|` of `‖τ‖ Σ_j |c_j|`
(`PreStabilityCondition.WithClassMap.abs_massBy_conformalSeminorm_sub_le`).
-/

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open scoped NNReal

universe u v u'

/-- The real linear map `x + iy ↦ x + τy` of `ℂ`. -/
noncomputable def Complex.conformalMap (τ : ℂ) : ℂ →ₗ[ℝ] ℂ where
  toFun z := (z.re : ℂ) + z.im * τ
  map_add' z w := by
    simp only [Complex.add_re, Complex.add_im, Complex.ofReal_add]
    ring
  map_smul' a z := by
    simp only [RingHom.id_apply, Complex.real_smul, Complex.re_ofReal_mul, Complex.im_ofReal_mul,
      Complex.ofReal_mul]
    ring

@[simp]
lemma Complex.conformalMap_apply (τ z : ℂ) : Complex.conformalMap τ z = (z.re : ℂ) + z.im * τ :=
  rfl

/-- The seminorm `p_τ(x + iy) = ‖x + τy‖` on `ℂ`. -/
noncomputable def Complex.conformalSeminorm (τ : ℂ) : Seminorm ℝ ℂ :=
  (normSeminorm ℝ ℂ).comp (Complex.conformalMap τ)

@[simp]
lemma Complex.conformalSeminorm_apply (τ z : ℂ) :
    Complex.conformalSeminorm τ z = ‖(z.re : ℂ) + z.im * τ‖ := rfl

/-- At `τ = i` the conformal seminorm is the norm. -/
lemma Complex.conformalSeminorm_I : Complex.conformalSeminorm Complex.I = normSeminorm ℝ ℂ := by
  ext z
  simp [Complex.re_add_im]

namespace CategoryTheory.Triangulated

variable {C : Type u} [Category.{v} C] [HasZeroObject C] [HasShift C ℤ]
  [Preadditive C] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]
variable {Λ : Type u'} [AddCommGroup Λ] {v : K₀ C →+ Λ}

namespace PreStabilityCondition.WithClassMap

variable (σ : WithClassMap C v)

/-- **The mass along a conformal orbit is an orbit mass.** For any HN filtration of `E` with
factors of charges `α_j + i c_j`, `M_{σ,p_τ}(E) = Σ_j ‖α_j + c_j τ‖`. -/
theorem massBy_conformalSeminorm_eq {E : C} (F : HNFiltration C σ.slicing.P E) (τ : ℂ) :
    σ.massBy (Complex.conformalSeminorm τ) E =
      Complex.orbitMass (fun i ↦ (σ.charge (F.factor i)).re)
        (fun i ↦ (σ.charge (F.factor i)).im) τ := by
  rw [σ.massBy_eq_sum _ F, Complex.orbitMass]
  rfl

/-- `τ ↦ M_{σ,p_τ}(E)` is convex. -/
theorem convexOn_massBy_conformalSeminorm (E : C) :
    ConvexOn ℝ Set.univ fun τ ↦ σ.massBy (Complex.conformalSeminorm τ) E := by
  obtain ⟨F⟩ := σ.slicing.hn_exists E
  have h : (fun τ ↦ σ.massBy (Complex.conformalSeminorm τ) E) =
      Complex.orbitMass (fun i ↦ (σ.charge (F.factor i)).re)
        (fun i ↦ (σ.charge (F.factor i)).im) :=
    funext fun τ ↦ σ.massBy_conformalSeminorm_eq F τ
  rw [h]
  exact Complex.convexOn_orbitMass _ _

/-- `τ ↦ M_{σ,p_τ}(E)` is Lipschitz with constant `Σ_j |c_j|`, the sum over the HN factors of the
absolute imaginary parts of their charges. -/
theorem lipschitzWith_massBy_conformalSeminorm {E : C} (F : HNFiltration C σ.slicing.P E) :
    LipschitzWith (∑ i, ‖(σ.charge (F.factor i)).im‖₊)
      fun τ ↦ σ.massBy (Complex.conformalSeminorm τ) E := by
  have h : (fun τ ↦ σ.massBy (Complex.conformalSeminorm τ) E) =
      Complex.orbitMass (fun i ↦ (σ.charge (F.factor i)).re)
        (fun i ↦ (σ.charge (F.factor i)).im) :=
    funext fun τ ↦ σ.massBy_conformalSeminorm_eq F τ
  rw [h]
  exact Complex.lipschitzWith_orbitMass _ _

/-- `|M_{σ,p_τ}(E) - ‖τ‖ Σ_j |c_j|| ≤ Σ_j |α_j|` over the HN factors, of charges `α_j + i c_j`. -/
theorem abs_massBy_conformalSeminorm_sub_le {E : C} (F : HNFiltration C σ.slicing.P E) (τ : ℂ) :
    |σ.massBy (Complex.conformalSeminorm τ) E - ‖τ‖ * (∑ i, |(σ.charge (F.factor i)).im|)| ≤
      ∑ i, |(σ.charge (F.factor i)).re| := by
  rw [σ.massBy_conformalSeminorm_eq F τ]
  exact Complex.abs_orbitMass_sub_le _ _ τ

end PreStabilityCondition.WithClassMap

end CategoryTheory.Triangulated
