/-
Copyright (c) 2026 Chris Dare. All rights reserved.
Released under the MIT license.
-/
import K3Twists.LinearAlgebra.Lattice.Arrangement.Projection
import K3Twists.LinearAlgebra.Lattice.Mukai.CuspRay

/-!
# Every positive charge with nonzero value on the point class is exponential

Let `E` be a real space with a symmetric form `b` and an orthogonal splitting `E = NS ⊕ T` with
`T` negative definite and nonzero: for a K3 surface `X` of Picard rank `ρ ≤ 19`,
`E = H^{1,1}(X, ℝ)`, `NS = NS(X)_ℝ` and `T = T^{1,1}` the transcendental part of type `(1, 1)`.
The Mukai lattice of `NS` is `N = {(r, c, s) : c ∈ NS}` (`Mukai.withMiddle`), and the vectors
`(0, t, 0)` with `t ∈ T` (`Mukai.middleClasses`) are its orthogonal complement in the Mukai lattice
of `E` (`Mukai.negSplitting_withMiddle`).

For `τ = τ_N + τ_T` with `τ_N = β_N + iω_N ∈ NS_ℂ` and `τ_T = β_T + iω_T ∈ T_ℂ`, the charge of
`exp(τ)` on `N` is the pairing with `exp τ_N + (τ_T²/2) pt` (`Mukai.pairing_exp_eq`). Its real and
imaginary parts are

  `Re exp(β_N + iω_N) + ((β_T² - ω_T²)/2) pt` and `Im exp(β_N + iω_N) + (β_T ω_T) pt`,

with `Mukai.expRe` and `Mukai.expIm` the real and imaginary parts of `exp(β + iω)`. The converse:

* `Mukai.exists_eq_expRe_of_isPosPlane`: **every positive charge on `N` with nonzero value on `pt`
  is a complex multiple of such a vector with `ω = ω_N + ω_T` of positive square**: if
  `Ω = Ω₁ + iΩ₂` with `Ω₁, Ω₂ ∈ N` spanning a positive plane and rank `ζ = r(Ω₁) + i r(Ω₂) ≠ 0`,
  then `Ω = ζ (exp τ_N + (τ_T²/2) pt)` with `b(ω, ω) > 0`.

The proof normalizes the rank to one, lifts the charge to a conformal positive pair
`Ω + η` with `η ∈ T_ℂ` (`NegSplitting.exists_lift_iff`, which needs `T ≠ 0`), and reads off
`τ` from a conformal positive pair of rank `(1, 0)`. That `ω` lies in the positive cone and not
in its negative, which needs the connectedness of the component `𝒫⁺`, is not here.
-/

namespace Mukai

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- The Mukai vectors `(r, c, s)` with `c ∈ S`: the Mukai lattice of `S`. -/
def withMiddle (S : Submodule ℝ E) : Submodule ℝ (MukaiLattice ℝ E) where
  carrier := {v | v.2.1 ∈ S}
  add_mem' hv hw := S.add_mem hv hw
  zero_mem' := S.zero_mem
  smul_mem' a _ hv := S.smul_mem a hv

/-- The Mukai vectors `(0, t, 0)` with `t ∈ T`. -/
def middleClasses (T : Submodule ℝ E) : Submodule ℝ (MukaiLattice ℝ E) where
  carrier := {v | v.1 = 0 ∧ v.2.1 ∈ T ∧ v.2.2 = 0}
  add_mem' hv hw := ⟨by simp [hv.1, hw.1], T.add_mem hv.2.1 hw.2.1, by simp [hv.2.2, hw.2.2]⟩
  zero_mem' := ⟨rfl, T.zero_mem, rfl⟩
  smul_mem' a _ hv := ⟨by simp [hv.1], T.smul_mem a hv.2.1, by simp [hv.2.2]⟩

lemma mem_withMiddle {S : Submodule ℝ E} {v : MukaiLattice ℝ E} :
    v ∈ withMiddle S ↔ v.2.1 ∈ S := Iff.rfl

lemma mem_middleClasses {T : Submodule ℝ E} {v : MukaiLattice ℝ E} :
    v ∈ middleClasses T ↔ v.1 = 0 ∧ v.2.1 ∈ T ∧ v.2.2 = 0 := Iff.rfl

variable {b : E →ₗ[ℝ] E →ₗ[ℝ] ℝ} {NS T : Submodule ℝ E}

/-- **The splitting of the Mukai lattice of `E`.** For `E = NS ⊕ T` orthogonally with `T`
negative definite, the Mukai lattice of `E` is the Mukai lattice of `NS` plus `(0, T, 0)`, and the
second summand is negative definite. -/
theorem negSplitting_withMiddle (hb : ∀ x y, b x y = b y x) (hc : IsCompl NS T)
    (horth : ∀ x ∈ NS, ∀ y ∈ T, b x y = 0) (hneg : ∀ y ∈ T, y ≠ 0 → b y y < 0) :
    NegSplitting (mukaiForm b) (withMiddle NS) (middleClasses T) where
  isCompl := by
    constructor
    · rw [Submodule.disjoint_def]
      rintro ⟨r, c, s⟩ hN ⟨h1, hT, h3⟩
      have hc0 : c = 0 := (Submodule.disjoint_def.mp hc.disjoint) c hN hT
      simp_all
    · rw [codisjoint_iff, eq_top_iff]
      rintro ⟨r, c, s⟩ -
      obtain ⟨n, hn, t, ht, rfl⟩ := Submodule.mem_sup.mp
        (hc.codisjoint.eq_top ▸ Submodule.mem_top : c ∈ NS ⊔ T)
      refine Submodule.mem_sup.mpr ⟨(r, n, s), hn, (0, t, 0), ⟨rfl, ht, rfl⟩, ?_⟩
      simp
  symm := mukaiForm_comm b hb
  orthogonal := by
    rintro ⟨r, c, s⟩ hx ⟨r', c', s'⟩ ⟨h1, hT, h3⟩
    simp only at h1 h3
    subst h1 h3
    simp [horth c hx c' hT]
  negDef := by
    rintro ⟨r, c, s⟩ ⟨h1, hT, h3⟩ hne
    simp only at h1 h3
    subst h1 h3
    have hc0 : c ≠ 0 := by rintro rfl; exact hne rfl
    simpa using hneg c hT hc0

/-- **A positive pair of rank `(1, 0)` is exponential.** -/
theorem exists_eq_expRe_of_rank_eq_one (hb : ∀ x y, b x y = b y x) (hc : IsCompl NS T)
    (horth : ∀ x ∈ NS, ∀ y ∈ T, b x y = 0) (hneg : ∀ y ∈ T, y ≠ 0 → b y y < 0) (hT : T ≠ ⊥)
    {Ψ₁ Ψ₂ : MukaiLattice ℝ E} (h₁ : Ψ₁.2.1 ∈ NS) (h₂ : Ψ₂.2.1 ∈ NS)
    (hΨ : IsPosPlane (mukaiForm b) Ψ₁ Ψ₂) (hr₁ : Ψ₁.1 = 1) (hr₂ : Ψ₂.1 = 0) :
    ∃ βT ∈ T, ∃ ωT ∈ T, 0 < b (Ψ₂.2.1 + ωT) (Ψ₂.2.1 + ωT) ∧
      Ψ₁ = expRe b Ψ₁.2.1 Ψ₂.2.1 + ((b βT βT - b ωT ωT) / 2) • corankUnit ∧
      Ψ₂ = expIm b Ψ₁.2.1 Ψ₂.2.1 + b βT ωT • corankUnit := by
  have hS := negSplitting_withMiddle hb hc horth hneg
  have hK : middleClasses T ≠ ⊥ := by
    obtain ⟨t, ht, ht0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hT
    intro h
    have : ((0, t, 0) : MukaiLattice ℝ E) ∈ middleClasses T := ⟨rfl, ht, rfl⟩
    rw [h, Submodule.mem_bot] at this
    exact ht0 (congrArg (fun v : MukaiLattice ℝ E => v.2.1) this)
  obtain ⟨u, hu, v, hv, hl⟩ := (hS.exists_lift_iff h₁ h₂ hΨ).mpr (Or.inl hK)
  obtain ⟨r₁, βN, s₁⟩ := Ψ₁
  obtain ⟨r₂, ωN, s₂⟩ := Ψ₂
  obtain ⟨u1, βT, u3⟩ := u
  obtain ⟨v1, ωT, v3⟩ := v
  obtain ⟨hu1, hβT, hu3⟩ := hu
  obtain ⟨hv1, hωT, hv3⟩ := hv
  simp only at hr₁ hr₂ hu1 hu3 hv1 hv3 h₁ h₂ hβT hωT ⊢
  subst hr₁ hr₂ hu1 hu3 hv1 hv3
  obtain ⟨e1, e2, e3⟩ := hl
  have o1 : b βN βT = 0 := horth _ h₁ _ hβT
  have o2 : b βN ωT = 0 := horth _ h₁ _ hωT
  have o3 : b ωN βT = 0 := horth _ h₂ _ hβT
  have o4 : b ωN ωT = 0 := horth _ h₂ _ hωT
  have o1' : b βT βN = 0 := by rw [hb]; exact o1
  have o2' : b ωT βN = 0 := by rw [hb]; exact o2
  have o3' : b βT ωN = 0 := by rw [hb]; exact o3
  have o4' : b ωT ωN = 0 := by rw [hb]; exact o4
  simp only [Prod.mk_add_mk, mukaiForm_apply, pairing_mk, map_add, LinearMap.add_apply] at e1 e2 e3
  refine ⟨βT, hβT, ωT, hωT, ?_, ?_, ?_⟩
  · simp only [map_add, LinearMap.add_apply]
    linarith
  · refine Prod.ext (by simp [expRe, corankUnit]) (Prod.ext (by simp [expRe, corankUnit]) ?_)
    simp only [expRe, corankUnit, Prod.snd_add, Prod.smul_snd, smul_eq_mul, mul_one]
    linarith
  · refine Prod.ext (by simp [expIm, corankUnit]) (Prod.ext (by simp [expIm, corankUnit]) ?_)
    simp only [expIm, corankUnit, Prod.snd_add, Prod.smul_snd, smul_eq_mul, mul_one]
    linarith

/-- The rotation-scaling `(x, y) ↦ (x r₁ - y r₂, x r₂ + y r₁)` with `(r₁, r₂) ≠ 0` keeps a positive
plane positive. -/
lemma isPosPlane_rotate {B : LinearMap.BilinForm ℝ (MukaiLattice ℝ E)} {Ω₁ Ω₂ : MukaiLattice ℝ E}
    (hΩ : IsPosPlane B Ω₁ Ω₂) {p q : ℝ} (hpq : p ≠ 0 ∨ q ≠ 0) :
    IsPosPlane B (p • Ω₁ + q • Ω₂) (p • Ω₂ - q • Ω₁) := by
  intro x y hxy
  have heq : x • (p • Ω₁ + q • Ω₂) + y • (p • Ω₂ - q • Ω₁) =
      (x * p - y * q) • Ω₁ + (x * q + y * p) • Ω₂ := by module
  rw [heq]
  refine hΩ _ _ ?_
  by_contra h
  push Not at h
  obtain ⟨h1, h2⟩ := h
  have hd : 0 < p ^ 2 + q ^ 2 := by
    rcases hpq with h | h <;> positivity
  have hx : x * (p ^ 2 + q ^ 2) = 0 := by linear_combination p * h1 + q * h2
  have hy : y * (p ^ 2 + q ^ 2) = 0 := by linear_combination p * h2 - q * h1
  rcases hxy with hx0 | hy0
  · exact hx0 ((mul_eq_zero.mp hx).resolve_right hd.ne')
  · exact hy0 ((mul_eq_zero.mp hy).resolve_right hd.ne')

/-- **The converse for exponential charges.** Let `E = NS ⊕ T` orthogonally with `T` negative
definite and nonzero. If `Ω₁, Ω₂` lie in the Mukai lattice of `NS`, span a positive plane, and the
charge `Ω = Ω₁ + iΩ₂` has nonzero rank `ζ = r(Ω₁) + i r(Ω₂)` (that is, `⟪Ω, pt⟫ ≠ 0`), then
`Ω = ζ (exp τ_N + (τ_T²/2) pt)` for some `τ_N = β_N + iω_N` with `β_N, ω_N ∈ NS` and
`τ_T = β_T + iω_T` with `β_T, ω_T ∈ T`, where `b(ω_N + ω_T, ω_N + ω_T) > 0`. In real and imaginary
parts, with `P₁ = Re exp τ_N + ((β_T² - ω_T²)/2) pt` and `P₂ = Im exp τ_N + (β_T ω_T) pt`:
`Ω₁ = r(Ω₁) P₁ - r(Ω₂) P₂` and `Ω₂ = r(Ω₂) P₁ + r(Ω₁) P₂`. -/
theorem exists_eq_expRe_of_isPosPlane (hb : ∀ x y, b x y = b y x) (hc : IsCompl NS T)
    (horth : ∀ x ∈ NS, ∀ y ∈ T, b x y = 0) (hneg : ∀ y ∈ T, y ≠ 0 → b y y < 0) (hT : T ≠ ⊥)
    {Ω₁ Ω₂ : MukaiLattice ℝ E} (h₁ : Ω₁.2.1 ∈ NS) (h₂ : Ω₂.2.1 ∈ NS)
    (hΩ : IsPosPlane (mukaiForm b) Ω₁ Ω₂) (hpt : Ω₁.1 ≠ 0 ∨ Ω₂.1 ≠ 0) :
    ∃ βN ∈ NS, ∃ ωN ∈ NS, ∃ βT ∈ T, ∃ ωT ∈ T, 0 < b (ωN + ωT) (ωN + ωT) ∧
      Ω₁ = Ω₁.1 • (expRe b βN ωN + ((b βT βT - b ωT ωT) / 2) • corankUnit) -
          Ω₂.1 • (expIm b βN ωN + b βT ωT • corankUnit) ∧
      Ω₂ = Ω₂.1 • (expRe b βN ωN + ((b βT βT - b ωT ωT) / 2) • corankUnit) +
          Ω₁.1 • (expIm b βN ωN + b βT ωT • corankUnit) := by
  set r₁ := Ω₁.1
  set r₂ := Ω₂.1
  have hd : 0 < r₁ ^ 2 + r₂ ^ 2 := by rcases hpt with h | h <;> positivity
  set p := r₁ / (r₁ ^ 2 + r₂ ^ 2)
  set q := r₂ / (r₁ ^ 2 + r₂ ^ 2)
  have hpq : p ≠ 0 ∨ q ≠ 0 := by
    rcases hpt with h | h
    · exact Or.inl (div_ne_zero h hd.ne')
    · exact Or.inr (div_ne_zero h hd.ne')
  set Ψ₁ := p • Ω₁ + q • Ω₂
  set Ψ₂ := p • Ω₂ - q • Ω₁
  have hΨ₁ : Ψ₁.2.1 ∈ NS := NS.add_mem (NS.smul_mem _ h₁) (NS.smul_mem _ h₂)
  have hΨ₂ : Ψ₂.2.1 ∈ NS := NS.sub_mem (NS.smul_mem _ h₂) (NS.smul_mem _ h₁)
  have hr₁ : Ψ₁.1 = 1 := by
    simp only [Ψ₁, Prod.fst_add, Prod.smul_fst, smul_eq_mul, p, q]
    field_simp
    ring
  have hr₂ : Ψ₂.1 = 0 := by
    simp only [Ψ₂, Prod.fst_sub, Prod.smul_fst, smul_eq_mul, p, q]
    ring
  obtain ⟨βT, hβT, ωT, hωT, hpos, e₁, e₂⟩ := exists_eq_expRe_of_rank_eq_one hb hc horth hneg hT
    hΨ₁ hΨ₂ (isPosPlane_rotate hΩ hpq) hr₁ hr₂
  refine ⟨Ψ₁.2.1, hΨ₁, Ψ₂.2.1, hΨ₂, βT, hβT, ωT, hωT, hpos, ?_, ?_⟩
  · rw [← e₁, ← e₂]
    have : r₁ • Ψ₁ - r₂ • Ψ₂ = (r₁ * p + r₂ * q) • Ω₁ := by simp only [Ψ₁, Ψ₂]; module
    rw [this, show r₁ * p + r₂ * q = 1 by simp only [p, q]; field_simp, one_smul]
  · rw [← e₁, ← e₂]
    have : r₂ • Ψ₁ + r₁ • Ψ₂ = (r₁ * p + r₂ * q) • Ω₂ := by simp only [Ψ₁, Ψ₂]; module
    rw [this, show r₁ * p + r₂ * q = 1 by simp only [p, q]; field_simp, one_smul]

end Mukai
