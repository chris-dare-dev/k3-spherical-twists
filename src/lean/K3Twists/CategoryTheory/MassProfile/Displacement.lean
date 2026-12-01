/-
Copyright (c) 2026 Chris Dare. All rights reserved.
Released under the MIT license.
-/
import K3Twists.CategoryTheory.MassProfile.Basic

/-!
# Displacement in the half-Hilbert pseudometric

Let a group `Γ` act on objects, `S` a `Γ`-invariant set of objects (the spherical objects) and
`μ` a profile positive on `S` (the mass `m_σ` of a stability condition). The **stretch factor**
of `g ∈ Γ` is

  `P(g) = sup_{E ∈ S} μ(g • E) / μ(E)` (`Profile.stretch`),

with values in `[0, ∞]`. This file proves:

* `Profile.halfHilbertEDist_smul_self`: the displacement of `μ` by `g` in the half-Hilbert
  pseudometric over `S` is `½ log (P(g) P(g⁻¹))`, when both stretch factors are finite;
* `Profile.stretch_mul_le`: `P(gh) ≤ P(g) P(h)`, so `P(gᵏ) ≤ P(g)ᵏ`
  (`Profile.stretch_pow_le`) and `log P(g) ≥ lim (1/k) log P(gᵏ)` whenever the limit exists
  (`Profile.limit_le_log_stretch`);
* `Profile.ofReal_le_halfHilbertEDist_smul_self`: the displacement is at least the mean of the
  two growth rates `lim (1/k) log P(g^{±k})`.

## Entropy as a lower bound

`DisplacementHypotheses` packages a type of stability conditions acting equivariantly on
profiles, `m_{g σ} = g • m_σ`, with one field from the notes: the growth rate of the stretch
factor of a stability condition is the categorical entropy. From it,
`DisplacementHypotheses.hcat_le_halfHilbertEDist` gives `d(σ, g σ) ≥ h_cat(g)` at every
stability condition. This is a statement about a limit over powers and a single step; it is not
the statement that the least displacement equals the entropy, which is false for the composite of
the twists by `𝒪` and `𝒪(H)` on a K3 surface of Picard rank one.

## Real objects

`DisplacementHypotheses` has no instance from geometry: its objects, masses and entropy are those
of the derived category of a K3 surface, and Mathlib has neither that 2-Calabi–Yau triangulated
category nor autoequivalences of it. The consistency model is in
`K3TwistsTest/DisplacementModel.lean`: the integers acting on themselves by translation, with the
profile `2^|E|`, in which the displacement of `g` is `|g| log 2`, its entropy.
-/

open Real Filter Topology Set
open scoped NNReal ENNReal Pointwise

namespace Profile

variable {Obj Γ : Type*} [Group Γ] [MulAction Γ Obj]

/-- The **stretch factor** `P(g) = sup_{E ∈ S} μ(g • E) / μ(E)` of `g` for the profile `μ` over
the set `S`, in `[0, ∞]`. -/
noncomputable def stretch (S : Set Obj) (μ : Profile Obj) (g : Γ) : ℝ≥0∞ :=
  ⨆ E ∈ S, (μ (g • E) : ℝ≥0∞) / μ E

variable {S : Set Obj} {μ : Profile Obj}

lemma le_stretch {g : Γ} {E : Obj} (hE : E ∈ S) :
    (μ (g • E) : ℝ≥0∞) / μ E ≤ stretch S μ g :=
  le_iSup₂ (f := fun E (_ : E ∈ S) ↦ (μ (g • E) : ℝ≥0∞) / μ E) E hE

lemma stretch_le_iff {g : Γ} {c : ℝ≥0∞} :
    stretch S μ g ≤ c ↔ ∀ E ∈ S, (μ (g • E) : ℝ≥0∞) / μ E ≤ c := by
  simp only [stretch, iSup₂_le_iff]

/-- The ratio `μ(g • E)/μ(E)` of a profile positive at `E` and `g • E`, in `ℝ≥0∞`, is the real
ratio. -/
lemma ratio_eq_ofReal {g : Γ} {E : Obj} (hE : 0 < μ E) :
    (μ (g • E) : ℝ≥0∞) / μ E = ENNReal.ofReal ((μ (g • E) : ℝ) / μ E) := by
  rw [ENNReal.ofReal_div_of_pos (by exact_mod_cast hE), ENNReal.ofReal_coe_nnreal,
    ENNReal.ofReal_coe_nnreal]

lemma stretch_one (hμ : ∀ E ∈ S, 0 < μ E) : stretch S μ (1 : Γ) ≤ 1 :=
  stretch_le_iff.2 fun E hE ↦ by
    rw [one_smul, ENNReal.div_self (by exact_mod_cast (hμ E hE).ne') (by simp)]

/-- **The stretch factor is submultiplicative**: `P(gh) ≤ P(g) P(h)` over a `Γ`-invariant set on
which the profile is positive. -/
theorem stretch_mul_le (hS : ∀ (g : Γ), ∀ E ∈ S, g • E ∈ S) (hμ : ∀ E ∈ S, 0 < μ E) (g h : Γ) :
    stretch S μ (g * h) ≤ stretch S μ g * stretch S μ h := by
  refine stretch_le_iff.2 fun E hE ↦ ?_
  have hhE := hS h E hE
  have h0 : (μ (h • E) : ℝ≥0∞) ≠ 0 := by exact_mod_cast (hμ _ hhE).ne'
  calc (μ ((g * h) • E) : ℝ≥0∞) / μ E
      = (μ (g • h • E) : ℝ≥0∞) / μ (h • E) * ((μ (h • E) : ℝ≥0∞) / μ E) := by
        rw [mul_smul, ENNReal.div_mul_div_cancel h0 ENNReal.coe_ne_top]
    _ ≤ stretch S μ g * stretch S μ h := mul_le_mul' (le_stretch hhE) (le_stretch hE)

/-- `P(gᵏ) ≤ P(g)ᵏ`. -/
theorem stretch_pow_le (hS : ∀ (g : Γ), ∀ E ∈ S, g • E ∈ S) (hμ : ∀ E ∈ S, 0 < μ E) (g : Γ)
    (k : ℕ) : stretch S μ (g ^ k) ≤ stretch S μ g ^ k := by
  induction k with
  | zero => simpa using stretch_one hμ
  | succ k ih =>
    rw [pow_succ, pow_succ]
    exact (stretch_mul_le hS hμ _ _).trans (by gcongr)

/-- On a nonempty set where the profile is positive, the stretch factor is positive. -/
lemma stretch_pos (hne : S.Nonempty) (hμ : ∀ E ∈ S, 0 < μ E) (hS : ∀ (g : Γ), ∀ E ∈ S, g • E ∈ S)
    (g : Γ) : 0 < stretch S μ g := by
  obtain ⟨E, hE⟩ := hne
  refine lt_of_lt_of_le ?_ (le_stretch (g := g) hE)
  exact ENNReal.div_pos (by exact_mod_cast (hμ _ (hS g E hE)).ne') ENNReal.coe_ne_top

/-- The real stretch factor is positive when it is finite. -/
lemma toReal_stretch_pos (hne : S.Nonempty) (hμ : ∀ E ∈ S, 0 < μ E)
    (hS : ∀ (g : Γ), ∀ E ∈ S, g • E ∈ S) {g : Γ} (hg : stretch S μ g ≠ ⊤) :
    0 < (stretch S μ g).toReal :=
  ENNReal.toReal_pos (stretch_pos hne hμ hS g).ne' hg

/-- A ratio at a point of `S` is at most the real stretch factor. -/
lemma ratio_le_toReal_stretch (hμ : ∀ E ∈ S, 0 < μ E) {g : Γ} (hg : stretch S μ g ≠ ⊤)
    {E : Obj} (hE : E ∈ S) : (μ (g • E) : ℝ) / μ E ≤ (stretch S μ g).toReal := by
  have h := le_stretch (μ := μ) (g := g) hE
  rw [ratio_eq_ofReal (hμ E hE)] at h
  exact (ENNReal.ofReal_le_iff_le_toReal hg).1 h

/-- The real stretch factor is at most any real bound of the ratios. -/
lemma toReal_stretch_le {g : Γ} {c : ℝ} (hc : 0 ≤ c) (hμ : ∀ E ∈ S, 0 < μ E)
    (h : ∀ E ∈ S, (μ (g • E) : ℝ) / μ E ≤ c) : (stretch S μ g).toReal ≤ c := by
  refine ENNReal.toReal_le_of_le_ofReal hc (stretch_le_iff.2 fun E hE ↦ ?_)
  rw [ratio_eq_ofReal (hμ E hE)]
  exact ENNReal.ofReal_le_ofReal (h E hE)

/-- **The displacement formula.** Over a nonempty `Γ`-invariant set `S` on which `μ` is
positive, if the stretch factors of `g` and `g⁻¹` are finite, the half-Hilbert displacement of `μ`
by `g` is `½ log (P(g) P(g⁻¹))`. -/
theorem halfHilbertEDist_smul_self (hne : S.Nonempty) (hS : ∀ (g : Γ), ∀ E ∈ S, g • E ∈ S)
    (hμ : ∀ E ∈ S, 0 < μ E) {g : Γ} (hg : stretch S μ g ≠ ⊤) (hg' : stretch S μ g⁻¹ ≠ ⊤) :
    halfHilbertEDist S μ (g • μ) =
      ENNReal.ofReal (1 / 2 * log ((stretch S μ g).toReal * (stretch S μ g⁻¹).toReal)) := by
  set a := (stretch S μ g).toReal
  set b := (stretch S μ g⁻¹).toReal
  have ha := toReal_stretch_pos hne hμ hS hg
  have hb := toReal_stretch_pos hne hμ hS hg'
  have hpos : ∀ E ∈ S, (0 : ℝ) < μ E := fun E hE ↦ by exact_mod_cast hμ E hE
  -- the term of the oscillation at `(E, F)` is `log (μ(g (g⁻¹ E))/μ(g⁻¹ E)) + log (μ(g⁻¹ F)/μ F)`
  have hterm : ∀ E ∈ S, ∀ F ∈ S,
      (log (μ E : ℝ) - log ((g • μ) E : ℝ)) - (log (μ F : ℝ) - log ((g • μ) F : ℝ)) =
        log ((μ (g • g⁻¹ • E) : ℝ) / μ (g⁻¹ • E)) + log ((μ (g⁻¹ • F) : ℝ) / μ F) := by
    intro E hE F hF
    rw [smul_apply, smul_apply, smul_inv_smul,
      log_div (hpos E hE).ne' (hpos _ (hS g⁻¹ E hE)).ne',
      log_div (hpos _ (hS g⁻¹ F hF)).ne' (hpos F hF).ne']
    ring
  have hH : hilbertEDist S (fun E ↦ (μ E : ℝ)) (fun E ↦ ((g • μ) E : ℝ)) =
      ENNReal.ofReal (log a + log b) := by
    refine le_antisymm (hilbertEDist_le_iff.2 fun E hE F hF ↦ ?_) ?_
    · rw [hterm E hE F hF]
      refine ENNReal.ofReal_le_ofReal (add_le_add ?_ ?_)
      · exact log_le_log (div_pos (hpos _ (hS g _ (hS g⁻¹ E hE))) (hpos _ (hS g⁻¹ E hE)))
          (ratio_le_toReal_stretch hμ hg (hS g⁻¹ E hE))
      · exact log_le_log (div_pos (hpos _ (hS g⁻¹ F hF)) (hpos F hF))
          (ratio_le_toReal_stretch hμ hg' hF)
    · set H := hilbertEDist S (fun E ↦ (μ E : ℝ)) (fun E ↦ ((g • μ) E : ℝ))
      rcases eq_or_ne H ⊤ with htop | htop
      · rw [htop]; exact le_top
      have hle : ∀ E ∈ S, ∀ F ∈ S, log ((μ (g • E) : ℝ) / μ E) +
          log ((μ (g⁻¹ • F) : ℝ) / μ F) ≤ H.toReal := by
        intro E hE F hF
        have h := le_hilbertEDist (x := fun E ↦ (μ E : ℝ)) (y := fun E ↦ ((g • μ) E : ℝ))
          (hS g E hE) hF
        rw [hterm _ (hS g E hE) F hF, inv_smul_smul] at h
        exact (ENNReal.ofReal_le_iff_le_toReal htop).1 h
      -- first bound `log a`, then `log b`
      obtain ⟨E₀, hE₀⟩ := hne
      have hloga : ∀ F ∈ S, log a ≤ H.toReal - log ((μ (g⁻¹ • F) : ℝ) / μ F) := by
        intro F hF
        rw [← log_exp (H.toReal - _)]
        refine log_le_log ha (toReal_stretch_le (exp_pos _).le hμ fun E hE ↦ ?_)
        have hr := div_pos (hpos _ (hS g E hE)) (hpos E hE)
        rw [← exp_log hr]
        exact exp_le_exp.2 (by linarith [hle E hE F hF])
      have hlogb : log b ≤ H.toReal - log a := by
        rw [← log_exp (H.toReal - _)]
        refine log_le_log hb (toReal_stretch_le (exp_pos _).le hμ fun F hF ↦ ?_)
        have hr := div_pos (hpos _ (hS g⁻¹ F hF)) (hpos F hF)
        rw [← exp_log hr]
        exact exp_le_exp.2 (by linarith [hloga F hF])
      rw [← ENNReal.ofReal_toReal htop]
      exact ENNReal.ofReal_le_ofReal (by linarith)
  rw [halfHilbertEDist, hH, log_mul ha.ne' hb.ne', ← ENNReal.ofReal_ofNat 2,
    ← ENNReal.ofReal_div_of_pos (by norm_num)]
  congr 1
  ring

/-- `P(g) P(g⁻¹) ≥ 1` on a nonempty invariant set where the profile is positive. -/
lemma one_le_stretch_mul_stretch_inv (hne : S.Nonempty) (hS : ∀ (g : Γ), ∀ E ∈ S, g • E ∈ S)
    (hμ : ∀ E ∈ S, 0 < μ E) (g : Γ) : 1 ≤ stretch S μ g * stretch S μ g⁻¹ := by
  calc (1 : ℝ≥0∞) = stretch S μ (1 : Γ) := by
        refine le_antisymm ?_ (stretch_one hμ)
        obtain ⟨E, hE⟩ := hne
        refine le_trans ?_ (le_stretch (μ := μ) (g := (1 : Γ)) hE)
        rw [one_smul, ENNReal.div_self (by exact_mod_cast (hμ E hE).ne') (by simp)]
    _ ≤ _ := by simpa using stretch_mul_le hS hμ g g⁻¹

/-- **The growth rate of the stretch factor is at most its logarithm.** If the stretch factor of
`g` is finite and `log P(gᵏ)/k → L`, then `L ≤ log P(g)`. -/
theorem limit_le_log_stretch (hne : S.Nonempty) (hS : ∀ (g : Γ), ∀ E ∈ S, g • E ∈ S)
    (hμ : ∀ E ∈ S, 0 < μ E) {g : Γ} (hg : stretch S μ g ≠ ⊤) {L : ℝ}
    (hL : Tendsto (fun k : ℕ ↦ log (stretch S μ (g ^ k)).toReal / k) atTop (𝓝 L)) :
    L ≤ log (stretch S μ g).toReal := by
  refine le_of_tendsto hL (eventually_atTop.2 ⟨1, fun k hk ↦ ?_⟩)
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have hpow := stretch_pow_le hS hμ g k
  have htop : stretch S μ (g ^ k) ≠ ⊤ := ne_top_of_le_ne_top (ENNReal.pow_ne_top hg) hpow
  have hpos := toReal_stretch_pos hne hμ hS htop
  have hle : (stretch S μ (g ^ k)).toReal ≤ (stretch S μ g).toReal ^ k := by
    rw [← ENNReal.toReal_pow]
    exact ENNReal.toReal_mono (ENNReal.pow_ne_top hg) hpow
  rw [div_le_iff₀ hk', mul_comm, ← log_pow]
  exact log_le_log hpos hle

/-- **The displacement is at least the mean growth rate.** If `log P(g^{±k})/k → L_±`, then the
half-Hilbert displacement of `μ` by `g` is at least `(L₊ + L₋)/2`. -/
theorem ofReal_le_halfHilbertEDist_smul_self (hne : S.Nonempty)
    (hS : ∀ (g : Γ), ∀ E ∈ S, g • E ∈ S) (hμ : ∀ E ∈ S, 0 < μ E) {g : Γ}
    (hg : stretch S μ g ≠ ⊤) (hg' : stretch S μ g⁻¹ ≠ ⊤) {L L' : ℝ}
    (hL : Tendsto (fun k : ℕ ↦ log (stretch S μ (g ^ k)).toReal / k) atTop (𝓝 L))
    (hL' : Tendsto (fun k : ℕ ↦ log (stretch S μ (g⁻¹ ^ k)).toReal / k) atTop (𝓝 L')) :
    ENNReal.ofReal ((L + L') / 2) ≤ halfHilbertEDist S μ (g • μ) := by
  rw [halfHilbertEDist_smul_self hne hS hμ hg hg', log_mul (toReal_stretch_pos hne hμ hS hg).ne'
    (toReal_stretch_pos hne hμ hS hg').ne']
  refine ENNReal.ofReal_le_ofReal ?_
  have h1 := limit_le_log_stretch hne hS hμ hg hL
  have h2 := limit_le_log_stretch hne hS hμ hg' hL'
  linarith

end Profile

/-! ### Entropy as a lower bound -/

/-- **Stability conditions with masses whose stretch factors grow like the entropy.** `State`
stands for the stability conditions of a 2-Calabi–Yau triangulated category (on a K3 surface,
`Stab†(X)`), `Obj` for the isomorphism classes of its objects, `Γ` for a group of
autoequivalences preserving `State`, `S` for the spherical objects and `mass σ` for the mass
`m_σ`. -/
structure DisplacementHypotheses (State Obj Γ : Type*) [Group Γ] [MulAction Γ Obj]
    [MulAction Γ State] where
  /-- The test objects: the spherical objects. -/
  S : Set Obj
  /-- Autoequivalences send spherical objects to spherical objects. -/
  S_smul : ∀ (g : Γ), ∀ E ∈ S, g • E ∈ S
  /-- There is a spherical object. -/
  S_nonempty : S.Nonempty
  /-- The mass `m_σ` of a stability condition. -/
  mass : State → Profile Obj
  /-- A nonzero object has positive mass. -/
  mass_pos : ∀ σ, ∀ E ∈ S, 0 < mass σ E
  /-- `m_{g σ}(E) = m_σ(g⁻¹ E)`: the action of an autoequivalence on stability conditions. -/
  mass_smul : ∀ (g : Γ) σ, mass (g • σ) = g • mass σ
  /-- The stretch factor `sup_S m_σ(g S)/m_σ(S)` is finite. On a K3 surface this follows from the
  bound of Bridgeland's metric on the masses of the objects `g S` and `S` (Bridgeland,
  *Stability conditions on triangulated categories*, §8), with the mass of `g S` at most a
  constant times that of `S`; the field records it since the category is not formalized. -/
  stretch_ne_top : ∀ σ (g : Γ), Profile.stretch S (mass σ) g ≠ ⊤
  /-- The categorical entropy `h_cat(g)`. -/
  hcat : Γ → ℝ
  /-- **The stretch factor grows like the entropy**: `log P_σ(gᵏ)/k → h_cat(g)` at every
  stability condition. This rests on comparing the stretch factor with the total `Ext` count of a
  split generator; the result has no published proof and no human review. -/
  tendsto_log_stretch : ∀ σ (g : Γ),
    Tendsto (fun k : ℕ ↦ Real.log (Profile.stretch S (mass σ) (g ^ k)).toReal / k) atTop
      (𝓝 (hcat g))

namespace DisplacementHypotheses

variable {State Obj Γ : Type*} [Group Γ] [MulAction Γ Obj] [MulAction Γ State]
  (I : DisplacementHypotheses State Obj Γ)

/-- **The displacement of a stability condition.** `d(σ, g σ) = ½ log (P_σ(g) P_σ(g⁻¹))`. -/
theorem halfHilbertEDist_eq (σ : State) (g : Γ) :
    Profile.halfHilbertEDist I.S (I.mass σ) (I.mass (g • σ)) =
      ENNReal.ofReal (1 / 2 * Real.log ((Profile.stretch I.S (I.mass σ) g).toReal *
        (Profile.stretch I.S (I.mass σ) g⁻¹).toReal)) := by
  rw [I.mass_smul]
  exact Profile.halfHilbertEDist_smul_self I.S_nonempty I.S_smul (I.mass_pos σ)
    (I.stretch_ne_top σ g) (I.stretch_ne_top σ g⁻¹)

/-- **The displacement is at least the mean entropy of `g` and `g⁻¹`** at every stability
condition. -/
theorem mean_hcat_le_halfHilbertEDist (σ : State) (g : Γ) :
    ENNReal.ofReal ((I.hcat g + I.hcat g⁻¹) / 2) ≤
      Profile.halfHilbertEDist I.S (I.mass σ) (I.mass (g • σ)) := by
  rw [I.mass_smul]
  exact Profile.ofReal_le_halfHilbertEDist_smul_self I.S_nonempty I.S_smul (I.mass_pos σ)
    (I.stretch_ne_top σ g) (I.stretch_ne_top σ g⁻¹) (I.tendsto_log_stretch σ g)
    (I.tendsto_log_stretch σ g⁻¹)

/-- **The entropy is a lower bound for the displacement**: if `g` and `g⁻¹` have the same entropy
(as on a 2-Calabi–Yau category, by Serre duality), then `d(σ, g σ) ≥ h_cat(g)` at every stability
condition. -/
theorem hcat_le_halfHilbertEDist (σ : State) {g : Γ} (hinv : I.hcat g⁻¹ = I.hcat g) :
    ENNReal.ofReal (I.hcat g) ≤ Profile.halfHilbertEDist I.S (I.mass σ) (I.mass (g • σ)) := by
  have h := I.mean_hcat_le_halfHilbertEDist σ g
  rwa [hinv, add_self_div_two] at h

end DisplacementHypotheses
