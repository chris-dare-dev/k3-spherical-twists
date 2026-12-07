/-
Copyright (c) 2026 Chris Dare. All rights reserved.
Released under the MIT license.
-/
import K3Twists.CategoryTheory.Triangulated.StabilityCondition.Mass.CutLoss
import K3Twists.Analysis.Convex.RootGauge

/-!
# Masses, periods and the stable norm on the hereditary quiver of type `A₂`

Let `D` be the bounded derived category of the quiver `1 → 2` of type `A₂`, with simple objects
`S₁, S₂`, `Ext¹(S₁, S₂) ≠ 0`, and `E` the nonsplit extension `S₂ → E → S₁ → S₂[1]`. Every
indecomposable object is a shift of `S₁`, `S₂` or `E` (Gabriel). For `m₁, m₂ > 0` and phases
`φ₁ ≤ φ₂ = φ₁ + θ` there is a stability condition `σ_θ` at which `S₁, S₂` are stable of masses
`m₁, m₂` and phases `φ₁, φ₂` (Bridgeland–Qiu–Sutherland, arXiv:1406.2566, Proposition 4.3 and its
proof, the case `n = ∞`).

Neither this library nor Mathlib constructs `D` or the family `σ_θ`, so the results below take
the triangle and the semistability of `S₁, S₂` as hypotheses on an arbitrary triangulated category
and prestability conditions. What follows from them:

* `mass_eq_add_of_phase_le`: if the subobject `S₂` of `E` has phase at least that of the quotient
  `S₁`, then `m(E) = m(S₁) + m(S₂)`: the mass is additive on the triangle although `E` may be
  semistable or not;
* `mass_eq_of_decomposition`: two prestability conditions whose masses agree on a set of objects
  agree on every finite biproduct of shifts of them; for `D` with Gabriel's theorem, the masses of
  all objects at `σ_θ` are therefore independent of `θ ≥ 0`;
* `charge_eq_of_semistable`, `charge_eq_of_phase_add_two`: a semistable object has charge
  `|Z| e^{iπφ}`, so the charges of `S₁, S₂` at `σ_θ` and `σ_{θ+2}` agree, and so do the periods;
* `RootGauge.rootGauge_pair`: the largest seminorm on `ℝ²` bounded by weights `f₁, f₂` on
  `±e₁, ±e₂` is `|a| f₁ + |b| f₂`. With the classes of the stable objects `±[S₁], ±[S₂]` and
  the weights `m_i / (m₁ + m₂)`, this is the stable norm of `σ_θ`
  `ν(a[S₁] + b[S₂]) = (|a| m₁ + |b| m₂) / (m₁ + m₂)`, independent of `θ`.

So the masses, the period and the stable norm of `σ_θ` and `σ_{θ+2}` agree, while the phase
difference of `S₂` and `S₁` grows by `2`.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated

universe u v u'

namespace CategoryTheory.Triangulated

variable {C : Type u} [Category.{v} C] [HasZeroObject C] [HasShift C ℤ]
  [Preadditive C] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] [IsTriangulated C]

namespace PreStabilityCondition.WithClassMap

variable {Λ : Type u'} [AddCommGroup Λ] {v : K₀ C →+ Λ}

/-- **The mass of an extension with ordered phases.** In a distinguished triangle
`S₂ → E → S₁ → S₂⟦1⟧` with `S₁` semistable of phase `φ₁` and `S₂` semistable of phase
`φ₂ ≥ φ₁`, `m(E) = |Z(S₁)| + |Z(S₂)|`. -/
theorem mass_eq_add_of_phase_le (σ : WithClassMap C v) {S₁ S₂ E : C} {u : S₂ ⟶ E}
    {e : E ⟶ S₁} {δ : S₁ ⟶ S₂⟦(1 : ℤ)⟧} (hT : Triangle.mk u e δ ∈ distTriang C) {φ₁ φ₂ : ℝ}
    (h₁ : σ.slicing.P φ₁ S₁) (h₂ : σ.slicing.P φ₂ S₂) (hφ : φ₁ ≤ φ₂) :
    σ.mass E = ‖σ.charge S₁‖ + ‖σ.charge S₂‖ := by
  rw [σ.mass_eq_add_of_geProp_leProp hT
      (σ.slicing.geProp_anti C hφ _ (σ.slicing.geProp_of_semistable C h₂))
      (σ.slicing.leProp_of_semistable C h₁ le_rfl),
    σ.mass_eq_norm_charge_of_semistable h₁, σ.mass_eq_norm_charge_of_semistable h₂, add_comm]

/-- **Masses agreeing on generators agree on their sums of shifts.** If two prestability
conditions give the same mass to every object of `𝒜`, they give the same mass to every object
isomorphic to a finite biproduct of shifts of objects of `𝒜`. -/
theorem mass_eq_of_decomposition (σ σ' : WithClassMap C v) {𝒜 : Set C}
    (h𝒜 : ∀ A ∈ 𝒜, σ.mass A = σ'.mass A) {X : C} {k : ℕ} (g : Fin k → C) (eX : X ≅ ⨁ g)
    (hg : ∀ i, ∃ A ∈ 𝒜, ∃ n : ℤ, Nonempty (g i ≅ A⟦n⟧)) : σ.mass X = σ'.mass X := by
  rw [σ.mass_iso eX, σ'.mass_iso eX, σ.mass_biproduct, σ'.mass_biproduct]
  refine Finset.sum_congr rfl fun i _ => ?_
  obtain ⟨A, hA, n, ⟨e⟩⟩ := hg i
  rw [σ.mass_iso e, σ'.mass_iso e, σ.mass_shift, σ'.mass_shift, h𝒜 A hA]

/-- **Independence of the masses for the `A₂` family.** Let `σ_θ`, `θ ≥ 0`, be prestability
conditions at which, for a distinguished triangle `S₂ → E → S₁ → S₂⟦1⟧`, `S₁` is semistable of
phase `φ₁` and mass `m₁` and `S₂` semistable of phase `φ₁ + θ` and mass `m₂`. If every object is a
finite biproduct of shifts of `S₁`, `S₂` and `E` (for the derived category of the `A₂` quiver,
Gabriel's theorem), then the mass of every object at `σ_θ` is independent of `θ ≥ 0`, and
`m_{σ_θ}(E) = m₁ + m₂`. -/
theorem mass_eq_of_hereditaryA2 (σ : ℝ → WithClassMap C v) {S₁ S₂ E : C} {u : S₂ ⟶ E}
    {e : E ⟶ S₁} {δ : S₁ ⟶ S₂⟦(1 : ℤ)⟧} (hT : Triangle.mk u e δ ∈ distTriang C)
    {φ₁ m₁ m₂ : ℝ} (h₁ : ∀ θ, 0 ≤ θ → (σ θ).slicing.P φ₁ S₁)
    (h₂ : ∀ θ, 0 ≤ θ → (σ θ).slicing.P (φ₁ + θ) S₂)
    (hm₁ : ∀ θ, 0 ≤ θ → ‖(σ θ).charge S₁‖ = m₁) (hm₂ : ∀ θ, 0 ≤ θ → ‖(σ θ).charge S₂‖ = m₂)
    (hgen : ∀ X : C, ∃ (k : ℕ) (g : Fin k → C) (_ : X ≅ ⨁ g),
      ∀ i, ∃ A ∈ ({S₁, S₂, E} : Set C), ∃ n : ℤ, Nonempty (g i ≅ A⟦n⟧)) :
    (∀ θ, 0 ≤ θ → (σ θ).mass E = m₁ + m₂) ∧
      ∀ θ θ', 0 ≤ θ → 0 ≤ θ' → ∀ X : C, (σ θ).mass X = (σ θ').mass X := by
  have hE : ∀ θ, 0 ≤ θ → (σ θ).mass E = m₁ + m₂ := fun θ hθ => by
    rw [(σ θ).mass_eq_add_of_phase_le hT (h₁ θ hθ) (h₂ θ hθ) (by linarith), hm₁ θ hθ,
      hm₂ θ hθ]
  have hS₁ : ∀ θ, 0 ≤ θ → (σ θ).mass S₁ = m₁ := fun θ hθ => by
    rw [(σ θ).mass_eq_norm_charge_of_semistable (h₁ θ hθ), hm₁ θ hθ]
  have hS₂ : ∀ θ, 0 ≤ θ → (σ θ).mass S₂ = m₂ := fun θ hθ => by
    rw [(σ θ).mass_eq_norm_charge_of_semistable (h₂ θ hθ), hm₂ θ hθ]
  refine ⟨hE, fun θ θ' hθ hθ' X => ?_⟩
  obtain ⟨k, g, eX, hg⟩ := hgen X
  refine mass_eq_of_decomposition (σ θ) (σ θ') (fun A hA => ?_) g eX hg
  rcases hA with rfl | rfl | rfl
  · rw [hS₁ θ hθ, hS₁ θ' hθ']
  · rw [hS₂ θ hθ, hS₂ θ' hθ']
  · rw [hE θ hθ, hE θ' hθ']

omit [IsTriangulated C] in
/-- A semistable object of phase `φ` has charge `|Z| e^{iπφ}`. -/
theorem charge_eq_of_semistable (σ : WithClassMap C v) {φ : ℝ} {S : C}
    (hS : σ.slicing.P φ S) :
    σ.charge S = (‖σ.charge S‖ : ℂ) * Complex.exp ((Real.pi * φ : ℝ) * Complex.I) := by
  by_cases hz : IsZero S
  · have : σ.charge S = 0 := by
      rw [← norm_eq_zero, ← σ.mass_eq_norm_charge_of_semistable hS, σ.mass_of_isZero hz]
    simp [this]
  obtain ⟨m, hm, hZ⟩ := σ.compat φ S hS hz
  rw [hZ, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos hm]

omit [IsTriangulated C] in
/-- **Charges at phases two apart.** If `S` is semistable of phase `φ` at `σ` and of phase
`φ + 2` at `σ'`, with the same `|Z|`, its charges at `σ` and `σ'` agree. For the `A₂` family
`σ_θ` this gives `Z_{σ_{θ+2}}(S_i) = Z_{σ_θ}(S_i)`, so the periods of `σ_θ` and `σ_{θ+2}`
agree. -/
theorem charge_eq_of_phase_add_two (σ σ' : WithClassMap C v) {φ : ℝ} {S : C}
    (hS : σ.slicing.P φ S) (hS' : σ'.slicing.P (φ + 2) S)
    (hm : ‖σ'.charge S‖ = ‖σ.charge S‖) : σ'.charge S = σ.charge S := by
  rw [σ'.charge_eq_of_semistable hS', σ.charge_eq_of_semistable hS, hm]
  congr 1
  rw [show (Real.pi * (φ + 2) : ℝ) = Real.pi * φ + 2 * Real.pi by ring]
  push_cast
  rw [add_mul, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]

end PreStabilityCondition.WithClassMap

end CategoryTheory.Triangulated

namespace RootGauge

/-- **The stable norm of two independent stable classes.** On `ℝ²` with the four vectors
`±e₁, ±e₂` weighted by `f₁, f₂ ≥ 0`, the root gauge is `|a| f₁ + |b| f₂`. -/
theorem rootGauge_pair {f : (Fin 2 → ℝ) → ℝ} {f₁ f₂ : ℝ} (h₁ : 0 ≤ f₁) (h₂ : 0 ≤ f₂)
    (hf : ∀ w, f w = if w = ![1, 0] ∨ w = ![-1, 0] then f₁ else f₂) (a b : ℝ) :
    rootGauge {![1, 0], ![-1, 0], ![0, 1], ![0, -1]} f ![a, b] = |a| * f₁ + |b| * f₂ := by
  set Φ : Set (Fin 2 → ℝ) := {![1, 0], ![-1, 0], ![0, 1], ![0, -1]}
  have e₁ : (![1, 0] : Fin 2 → ℝ) ∈ Φ := by simp [Φ]
  have e₂ : (![0, 1] : Fin 2 → ℝ) ∈ Φ := by simp [Φ]
  have f₁e : f ![1, 0] = f₁ := by rw [hf]; simp
  have f₂e : f ![0, 1] = f₂ := by
    rw [hf, ite_eq_right_iff.2 (fun h => absurd h ?_)]
    rintro (h | h) <;> simpa using congrFun h 0
  have hfΦ : ∀ w ∈ Φ, 0 ≤ f w := fun w _ => by rw [hf]; split_ifs <;> assumption
  have hv : (![a, b] : Fin 2 → ℝ) = a • (![1, 0] : Fin 2 → ℝ) + b • (![0, 1] : Fin 2 → ℝ) := by
    ext i; fin_cases i <;> simp
  apply le_antisymm
  · rw [hv]
    refine (rootGauge_le_two hfΦ e₁ e₂ a b).trans ?_
    rw [f₁e, f₂e]
  · set s : ℝ := if 0 ≤ a then 1 else -1
    set t : ℝ := if 0 ≤ b then 1 else -1
    have hs : s * a = |a| ∧ |s| = 1 := by
      simp only [s]; split_ifs with h
      · simp [abs_of_nonneg h]
      · simp [abs_of_neg (not_le.1 h)]
    have ht : t * b = |b| ∧ |t| = 1 := by
      simp only [t]; split_ifs with h
      · simp [abs_of_nonneg h]
      · simp [abs_of_neg (not_le.1 h)]
    let ξ : (Fin 2 → ℝ) →ₗ[ℝ] ℝ := Fintype.linearCombination ℝ ![s * f₁, t * f₂]
    have hξ : ∀ w : Fin 2 → ℝ, ξ w = w 0 * (s * f₁) + w 1 * (t * f₂) := fun w => by
      simp [ξ, Fintype.linearCombination_apply, Fin.sum_univ_two]
    have key : ∀ w ∈ Φ, |ξ w| ≤ f w := by
      intro w hw
      simp only [Φ, Set.mem_insert_iff, Set.mem_singleton_iff] at hw
      rcases hw with rfl | rfl | rfl | rfl <;> rw [hξ, hf] <;>
        simp [abs_mul, hs.2, ht.2, abs_of_nonneg h₁, abs_of_nonneg h₂]
    have hspan : ![a, b] ∈ Submodule.span ℝ Φ := by
      rw [hv]
      exact Submodule.add_mem _ (Submodule.smul_mem _ a (Submodule.subset_span e₁))
        (Submodule.smul_mem _ b (Submodule.subset_span e₂))
    have h := le_rootGauge_of_linear hspan ξ key
    rw [hξ] at h
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h
    have : a * (s * f₁) + b * (t * f₂) = |a| * f₁ + |b| * f₂ := by
      rw [← hs.1, ← ht.1]; ring
    linarith

end RootGauge
