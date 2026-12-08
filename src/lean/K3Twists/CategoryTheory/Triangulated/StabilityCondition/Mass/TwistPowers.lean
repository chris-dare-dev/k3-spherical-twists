/-
Copyright (c) 2026 Chris Dare. All rights reserved.
Released under the MIT license.
-/
import K3Twists.CategoryTheory.Triangulated.SphericalTwist.OneLetter
import K3Twists.CategoryTheory.Triangulated.StabilityCondition.Mass.CutLoss
import K3Twists.CategoryTheory.Triangulated.StabilityCondition.MassDefect
import K3Twists.CategoryTheory.Triangulated.StabilityCondition.Weak.Foundation.Slicing.ExtensionClosure

/-!
# Powers of a spherical twist at a semistable object

Let `B` be a `2`-spherical object with twist functor `T = T_B`, let `S = B⟦1⟧`, and let `P` be an
object with `Hom^•(B, P) ⊗ B ≅ B`, that is `Hom^•(B, P)` one-dimensional in degree `0`. The
evaluation triangle of `P` is `B → P → T P → B⟦1⟧`, and applying `T^j` to it, with
`T^j B ≅ B⟦-j⟧`, gives the triangles

  `T^j P → T^{j+1} P → S⟦-j⟧ → (T^j P)⟦1⟧`,  `S⟦j⟧ → T^{-(j+1)} P → T^{-j} P → S⟦j⟧⟦1⟧`.

Suppose `P` and `S` are `σ`-semistable of phases `φ` and `ψ` with `|φ - ψ| < 1`. Then the phases of
`T P` exceed `ψ - 1` and those of `T⁻¹ P` are below `ψ + 1`, so the triangles concatenate HN
filtrations: for `n ≥ 1`

* the HN factors of `T^n P` are those of `T P` followed by `S⟦-1⟧, …, S⟦1 - n⟧`;
* the HN factors of `T^{-n} P` are `S⟦n - 1⟧, …, S⟦1⟧` followed by those of `T⁻¹ P`;
* `m(T^{±n} P) = m(T^{±1} P) + (n - 1)|Z(S)|`;
* `m(T^n P) - m(T^{-n} P)` is `≥ 0` if `φ ≥ ψ` and `≤ 0` if `φ ≤ ψ`.

The concatenation and the masses are proved first for any tower of triangles with semistable third
(respectively first) terms (`PreStabilityCondition.WithClassMap.exists_hnFiltration_tower_succ`,
`PreStabilityCondition.WithClassMap.exists_hnFiltration_tower_pred`), and then for the twist.

## Main results

* `PreStabilityCondition.WithClassMap.exists_hnFiltration_tower_succ`,
  `PreStabilityCondition.WithClassMap.mass_tower_succ`: a tower `E₀ → E₁ → ⋯` whose `m`-th cone is
  semistable of phase `ψ - (m + 1)`, with `E₀` of phases above `ψ - 1`.
* `PreStabilityCondition.WithClassMap.exists_hnFiltration_tower_pred`,
  `PreStabilityCondition.WithClassMap.mass_tower_pred`: the dual tower `⋯ → G₁ → G₀`.
* `SphericalTwist.TwistFunctor.exists_hnFiltration_pow`,
  `SphericalTwist.TwistFunctor.exists_hnFiltration_powInv`: the HN factors of `T^n P` and
  `T^{-n} P`.
* `SphericalTwist.TwistFunctor.mass_pow`, `SphericalTwist.TwistFunctor.mass_powInv`: their masses.
* `SphericalTwist.TwistFunctor.mass_powInv_le_mass_pow`,
  `SphericalTwist.TwistFunctor.mass_pow_le_mass_powInv`: the sign of the difference.

## Implementation notes

The twist is `SphericalTwist.TwistFunctor`, whose copower `Hom^•(B, -) ⊗ B` is supplied with the
structure; the hypothesis that `Hom^•(B, P)` is one-dimensional in degree `0` is therefore stated
as an isomorphism from the copower at `P` to `B`. Negative powers are powers of the inverse of the
autoequivalence. That the sign is strict when `φ ≠ ψ` is the equality case of the cut-loss lemma,
which needs the nonvanishing of `T P → S` and is not proved here.

## Tags

spherical twist, Harder–Narasimhan filtration, mass, stability condition
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated

universe w u v u'

namespace CategoryTheory.Triangulated

variable {C : Type u} [Category.{v} C] [HasZeroObject C] [HasShift C ℤ]
  [Preadditive C] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]

/-! ### Phase bounds from an HN filtration -/

/-- An object with an HN filtration all of whose phases are at least `t` has phases at least `t`. -/
theorem Slicing.geProp_of_forall_le {s : Slicing C} {t : ℝ} {E : C} (F : HNFiltration C s.P E)
    (h : ∀ i, t ≤ F.φ i) : s.geProp C t E := by
  rcases Nat.eq_zero_or_pos F.n with hn | hn
  · exact Or.inl (F.isZero_of_length_zero hn)
  · exact Or.inr ⟨F, hn, h _⟩

/-- An object with an HN filtration all of whose phases are at most `t` has phases at most `t`. -/
theorem Slicing.leProp_of_forall_le {s : Slicing C} {t : ℝ} {E : C} (F : HNFiltration C s.P E)
    (h : ∀ i, F.φ i ≤ t) : s.leProp C t E := by
  rcases Nat.eq_zero_or_pos F.n with hn | hn
  · exact Or.inl (F.isZero_of_length_zero hn)
  · exact Or.inr ⟨F, hn, h _⟩

/-- An object of phases above `t` has an HN filtration all of whose phases are above `t`. -/
theorem Slicing.exists_hnFiltration_of_gtProp {s : Slicing C} {t : ℝ} {E : C}
    (hE : s.gtProp C t E) : ∃ F : HNFiltration C s.P E, ∀ i, t < F.φ i := by
  rcases hE with hE | ⟨F, hn, hlt⟩
  · exact ⟨HNFiltration.zero C E hE, fun i ↦ Fin.elim0 i⟩
  · exact ⟨F, fun i ↦ hlt.trans_le (F.phase_mem_range C hn i).1⟩

/-- An object of phases below `t` has an HN filtration all of whose phases are below `t`. -/
theorem Slicing.exists_hnFiltration_of_ltProp {s : Slicing C} {t : ℝ} {E : C}
    (hE : s.ltProp C t E) : ∃ F : HNFiltration C s.P E, ∀ i, F.φ i < t := by
  rcases hE with hE | ⟨F, hn, hlt⟩
  · exact ⟨HNFiltration.zero C E hE, fun i ↦ Fin.elim0 i⟩
  · exact ⟨F, fun i ↦ (F.phase_mem_range C hn i).2.trans_lt hlt⟩

variable [IsTriangulated C]

namespace PreStabilityCondition.WithClassMap

variable {Λ : Type u'} [AddCommGroup Λ] {v : K₀ C →+ Λ} (σ : WithClassMap C v)

/-! ### Towers with semistable cones -/

/-- **Concatenation along a descending tower.** Let `S` be semistable of phase `ψ`, and let
`E₀ → E₁ → E₂ → ⋯` be maps whose `m`-th cone is isomorphic to `S⟦-(m + 1)⟧`. If `E₀` has an HN
filtration `F₀` of phases above `ψ - 1`, then `E_m` has the HN filtration whose factors are those
of `F₀` followed by `S⟦-1⟧, …, S⟦-m⟧`, at the phases `ψ - 1, …, ψ - m`; all its phases are above
`ψ - (m + 1)`. -/
theorem exists_hnFiltration_tower_succ {ψ : ℝ} {S : C} (hS : σ.slicing.P ψ S) (E : ℕ → C)
    (hT : ∀ m : ℕ, ∃ (Q : C) (_ : Q ≅ S⟦(-((m + 1 : ℕ) : ℤ))⟧) (f : E m ⟶ E (m + 1))
      (g : E (m + 1) ⟶ Q) (h : Q ⟶ (E m)⟦(1 : ℤ)⟧), Triangle.mk f g h ∈ distTriang C)
    (F₀ : HNFiltration C σ.slicing.P (E 0)) (hF₀ : ∀ i, ψ - 1 < F₀.φ i) (m : ℕ) :
    ∃ (F : HNFiltration C σ.slicing.P (E m)) (hn : F.n = F₀.n + m),
      (∀ i : Fin F₀.n, F.φ ⟨i, by omega⟩ = F₀.φ i ∧
        Nonempty (F.factor ⟨i, by omega⟩ ≅ F₀.factor i)) ∧
      (∀ j : Fin m, F.φ ⟨F₀.n + j, by omega⟩ = ψ - ((j : ℕ) + 1) ∧
        Nonempty (F.factor ⟨F₀.n + j, by omega⟩ ≅ S⟦(-((j + 1 : ℕ) : ℤ))⟧)) ∧
      ∀ i, ψ - ((m : ℝ) + 1) < F.φ i := by
  induction m with
  | zero =>
    refine ⟨F₀, by simp, fun i ↦ ⟨rfl, ⟨Iso.refl _⟩⟩, fun j ↦ Fin.elim0 j, fun i ↦ ?_⟩
    simpa using hF₀ i
  | succ m ih =>
    obtain ⟨F, hn, hF₀', hS', hφ⟩ := ih
    obtain ⟨Q, eQ, f, g, h, hT⟩ := hT m
    have hQ : σ.slicing.P (ψ - ((m : ℝ) + 1)) Q := by
      have := (σ.slicing.shift_int C ψ S (-((m + 1 : ℕ) : ℤ))).1 hS
      refine (σ.slicing.P _).prop_of_iso eQ.symm ?_
      convert this using 2
      push_cast
      ring
    obtain ⟨G, hGn, hG₁, hG₂⟩ := HNFiltration.exists_concat F (HNFiltration.single C Q _ hQ) hT
      (fun i _ ↦ hφ i)
    have hGn' : G.n = F₀.n + (m + 1) := by
      rw [hGn, hn]
      rfl
    refine ⟨G, hGn', fun i ↦ ?_, fun j ↦ ?_, fun i ↦ ?_⟩
    · obtain ⟨h₁, ⟨e₁⟩⟩ := hG₁ ⟨i, by omega⟩
      obtain ⟨h₂, ⟨e₂⟩⟩ := hF₀' i
      exact ⟨h₁.trans h₂, ⟨e₁ ≪≫ e₂⟩⟩
    · rcases lt_or_eq_of_le (Nat.lt_succ_iff.1 j.isLt) with hj | hj
      · obtain ⟨h₁, ⟨e₁⟩⟩ := hG₁ ⟨F₀.n + j, by omega⟩
        obtain ⟨h₂, ⟨e₂⟩⟩ := hS' ⟨j, hj⟩
        exact ⟨h₁.trans h₂, ⟨e₁ ≪≫ e₂⟩⟩
      · obtain ⟨h₁, ⟨e₁⟩⟩ := hG₂ ⟨0, Nat.one_pos⟩
        have hidx : (⟨F₀.n + j, by omega⟩ : Fin G.n) = ⟨F.n + 0, by omega⟩ :=
          Fin.ext (by simp [hn, hj])
        rw [hidx]
        refine ⟨h₁.trans ?_, ⟨e₁ ≪≫ eQ ≪≫ eqToIso (by rw [hj])⟩⟩
        change ψ - ((m : ℝ) + 1) = _
        rw [hj]
    · rcases lt_or_ge (i : ℕ) F.n with hi | hi
      · obtain ⟨h₁, -⟩ := hG₁ ⟨i, hi⟩
        have := hφ ⟨i, hi⟩
        rw [show i = ⟨(⟨i, hi⟩ : Fin F.n), by omega⟩ from rfl, h₁]
        push_cast
        linarith
      · obtain ⟨h₁, -⟩ := hG₂ ⟨0, Nat.one_pos⟩
        have hidx : i = ⟨F.n + (⟨0, Nat.one_pos⟩ : Fin 1), by omega⟩ :=
          Fin.ext (by have := i.isLt; change (i : ℕ) = F.n + 0; omega)
        rw [hidx, h₁]
        change _ < ψ - ((m : ℝ) + 1)
        push_cast
        linarith

/-- **The mass along a descending tower.** In the situation of `exists_hnFiltration_tower_succ`,
`m(E_m) = m(E₀) + m |Z(S)|`. -/
theorem mass_tower_succ {ψ : ℝ} {S : C} (hS : σ.slicing.P ψ S) (E : ℕ → C)
    (hT : ∀ m : ℕ, ∃ (Q : C) (_ : Q ≅ S⟦(-((m + 1 : ℕ) : ℤ))⟧) (f : E m ⟶ E (m + 1))
      (g : E (m + 1) ⟶ Q) (h : Q ⟶ (E m)⟦(1 : ℤ)⟧), Triangle.mk f g h ∈ distTriang C)
    (F₀ : HNFiltration C σ.slicing.P (E 0)) (hF₀ : ∀ i, ψ - 1 < F₀.φ i) (m : ℕ) :
    σ.mass (E m) = σ.mass (E 0) + m * ‖σ.charge S‖ := by
  induction m with
  | zero => simp
  | succ m ih =>
    obtain ⟨F, -, -, -, hφ⟩ := σ.exists_hnFiltration_tower_succ hS E hT F₀ hF₀ m
    obtain ⟨Q, eQ, f, g, h, hT'⟩ := hT m
    have hQ : σ.slicing.P (ψ - ((m : ℝ) + 1)) Q := by
      have := (σ.slicing.shift_int C ψ S (-((m + 1 : ℕ) : ℤ))).1 hS
      refine (σ.slicing.P _).prop_of_iso eQ.symm ?_
      convert this using 2
      push_cast
      ring
    rw [σ.mass_eq_add_of_geProp_leProp hT'
        (Slicing.geProp_of_forall_le F fun i ↦ (hφ i).le)
        (Slicing.leProp_of_forall_le (HNFiltration.single C Q _ hQ) fun _ ↦ le_rfl),
      ih, σ.mass_iso eQ, σ.mass_shift, σ.mass_eq_norm_charge_of_semistable hS]
    push_cast
    ring

/-- **Concatenation along an ascending tower.** Let `S` be semistable of phase `ψ`, and let
`⋯ → G₂ → G₁ → G₀` be maps whose `m`-th fibre is isomorphic to `S⟦m + 1⟧`. If `G₀` has an HN
filtration `F₀` of phases below `ψ + 1`, then `G_m` has the HN filtration whose factors are
`S⟦m⟧, …, S⟦1⟧`, at the phases `ψ + m, …, ψ + 1`, followed by those of `F₀`; all its phases are
below `ψ + (m + 1)`. -/
theorem exists_hnFiltration_tower_pred {ψ : ℝ} {S : C} (hS : σ.slicing.P ψ S) (G : ℕ → C)
    (hT : ∀ m : ℕ, ∃ (Q : C) (_ : Q ≅ S⟦((m + 1 : ℕ) : ℤ)⟧) (f : Q ⟶ G (m + 1))
      (g : G (m + 1) ⟶ G m) (h : G m ⟶ Q⟦(1 : ℤ)⟧), Triangle.mk f g h ∈ distTriang C)
    (F₀ : HNFiltration C σ.slicing.P (G 0)) (hF₀ : ∀ i, F₀.φ i < ψ + 1) (m : ℕ) :
    ∃ (F : HNFiltration C σ.slicing.P (G m)) (hn : F.n = m + F₀.n),
      (∀ j : Fin m, F.φ ⟨j, by omega⟩ = ψ + ((m - j : ℕ) : ℝ) ∧
        Nonempty (F.factor ⟨j, by omega⟩ ≅ S⟦((m - j : ℕ) : ℤ)⟧)) ∧
      (∀ i : Fin F₀.n, F.φ ⟨m + i, by omega⟩ = F₀.φ i ∧
        Nonempty (F.factor ⟨m + i, by omega⟩ ≅ F₀.factor i)) ∧
      ∀ i, F.φ i < ψ + ((m : ℝ) + 1) := by
  induction m with
  | zero =>
    refine ⟨F₀, by simp, fun j ↦ Fin.elim0 j, fun i ↦ ⟨by simp, ⟨eqToIso (by simp)⟩⟩,
      fun i ↦ ?_⟩
    simpa using hF₀ i
  | succ m ih =>
    obtain ⟨F, hn, hS', hF₀', hφ⟩ := ih
    obtain ⟨Q, eQ, f, g, h, hT⟩ := hT m
    have hQ : σ.slicing.P (ψ + ((m : ℝ) + 1)) Q := by
      have := (σ.slicing.shift_int C ψ S ((m + 1 : ℕ) : ℤ)).1 hS
      refine (σ.slicing.P _).prop_of_iso eQ.symm ?_
      convert this using 2
      push_cast
      ring
    obtain ⟨G', hGn, hG₁, hG₂⟩ := HNFiltration.exists_concat (HNFiltration.single C Q _ hQ) F hT
      (fun _ j ↦ hφ j)
    have hGn' : G'.n = (m + 1) + F₀.n := by
      rw [hGn, hn]
      change 1 + (m + F₀.n) = _
      omega
    refine ⟨G', hGn', fun j ↦ ?_, fun i ↦ ?_, fun i ↦ ?_⟩
    · rcases Nat.eq_zero_or_pos (j : ℕ) with hj | hj
      · obtain ⟨h₁, ⟨e₁⟩⟩ := hG₁ ⟨0, Nat.one_pos⟩
        have hidx : (⟨j, by omega⟩ : Fin G'.n) = ⟨0, by omega⟩ := Fin.ext (by simp [hj])
        rw [hidx]
        refine ⟨h₁.trans ?_, ⟨e₁ ≪≫ eQ ≪≫ eqToIso (by rw [hj]; rfl)⟩⟩
        change ψ + ((m : ℝ) + 1) = _
        rw [hj]
        push_cast
        ring
      · obtain ⟨h₁, ⟨e₁⟩⟩ := hG₂ ⟨j - 1, by omega⟩
        obtain ⟨h₂, ⟨e₂⟩⟩ := hS' ⟨j - 1, by omega⟩
        have hidx : (⟨j, by omega⟩ : Fin G'.n) =
            ⟨(HNFiltration.single C Q _ hQ).n + (⟨j - 1, by omega⟩ : Fin F.n), by omega⟩ :=
          Fin.ext (by change (j : ℕ) = 1 + (j - 1); omega)
        have hk : m - (j - 1 : ℕ) = m + 1 - j := by omega
        rw [hidx]
        refine ⟨h₁.trans (h₂.trans ?_), ⟨e₁ ≪≫ e₂ ≪≫ eqToIso (by simp only [hk])⟩⟩
        simp only [hk]
    · obtain ⟨h₁, ⟨e₁⟩⟩ := hG₂ ⟨m + i, by omega⟩
      obtain ⟨h₂, ⟨e₂⟩⟩ := hF₀' i
      have hidx : (⟨m + 1 + i, by omega⟩ : Fin G'.n) =
          ⟨(HNFiltration.single C Q _ hQ).n + (⟨m + i, by omega⟩ : Fin F.n), by omega⟩ :=
        Fin.ext (by change m + 1 + (i : ℕ) = 1 + (m + i); omega)
      rw [hidx]
      exact ⟨h₁.trans h₂, ⟨e₁ ≪≫ e₂⟩⟩
    · rcases Nat.eq_zero_or_pos (i : ℕ) with hi | hi
      · obtain ⟨h₁, -⟩ := hG₁ ⟨0, Nat.one_pos⟩
        have hidx : i = ⟨0, by omega⟩ := Fin.ext (by simp [hi])
        rw [hidx, h₁]
        change ψ + ((m : ℝ) + 1) < _
        push_cast
        linarith
      · obtain ⟨h₁, -⟩ := hG₂ ⟨i - 1, by omega⟩
        have := hφ ⟨i - 1, by omega⟩
        have hidx : i =
            ⟨(HNFiltration.single C Q _ hQ).n + (⟨i - 1, by omega⟩ : Fin F.n), by omega⟩ :=
          Fin.ext (by change (i : ℕ) = 1 + (i - 1); omega)
        rw [hidx, h₁]
        push_cast
        linarith

/-- **The mass along an ascending tower.** In the situation of `exists_hnFiltration_tower_pred`,
`m(G_m) = m(G₀) + m |Z(S)|`. -/
theorem mass_tower_pred {ψ : ℝ} {S : C} (hS : σ.slicing.P ψ S) (G : ℕ → C)
    (hT : ∀ m : ℕ, ∃ (Q : C) (_ : Q ≅ S⟦((m + 1 : ℕ) : ℤ)⟧) (f : Q ⟶ G (m + 1))
      (g : G (m + 1) ⟶ G m) (h : G m ⟶ Q⟦(1 : ℤ)⟧), Triangle.mk f g h ∈ distTriang C)
    (F₀ : HNFiltration C σ.slicing.P (G 0)) (hF₀ : ∀ i, F₀.φ i < ψ + 1) (m : ℕ) :
    σ.mass (G m) = σ.mass (G 0) + m * ‖σ.charge S‖ := by
  induction m with
  | zero => simp
  | succ m ih =>
    obtain ⟨F, -, -, -, hφ⟩ := σ.exists_hnFiltration_tower_pred hS G hT F₀ hF₀ m
    obtain ⟨Q, eQ, f, g, h, hT'⟩ := hT m
    have hQ : σ.slicing.P (ψ + ((m : ℝ) + 1)) Q := by
      have := (σ.slicing.shift_int C ψ S ((m + 1 : ℕ) : ℤ)).1 hS
      refine (σ.slicing.P _).prop_of_iso eQ.symm ?_
      convert this using 2
      push_cast
      ring
    rw [σ.mass_eq_add_of_geProp_leProp hT'
        (Slicing.geProp_of_forall_le (HNFiltration.single C Q _ hQ) fun _ ↦ le_rfl)
        (Slicing.leProp_of_forall_le F fun i ↦ (hφ i).le),
      ih, σ.mass_iso eQ, σ.mass_shift, σ.mass_eq_norm_charge_of_semistable hS]
    push_cast
    ring

end PreStabilityCondition.WithClassMap

end CategoryTheory.Triangulated

/-! ### Powers of a twist -/

namespace CategoryTheory.Pretriangulated

variable {C : Type u} [Category.{v} C] [HasZeroObject C] [HasShift C ℤ]
  [Preadditive C] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]

/-- Replacing the third object of a distinguished triangle by an isomorphic one. -/
private theorem distTriang_of_iso₃ {A B D D' : C} {f : A ⟶ B} {g : B ⟶ D} {h : D ⟶ A⟦(1 : ℤ)⟧}
    (hT : Triangle.mk f g h ∈ distTriang C) (e : D ≅ D') :
    Triangle.mk f (g ≫ e.hom) (e.inv ≫ h) ∈ distTriang C :=
  isomorphic_distinguished _ hT _
    (Triangle.isoMk _ _ (Iso.refl _) (Iso.refl _) e.symm (by simp) (by simp) (by simp))

end CategoryTheory.Pretriangulated

namespace CategoryTheory.Triangulated.SphericalTwist.TwistFunctor

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [HasZeroObject C] [HasShift C ℤ] [∀ m : ℤ, (shiftFunctor C m).Additive] [Pretriangulated C]
  [HomFiniteBounded k C]
variable {n : ℤ} {B : C} (X : TwistFunctor k C n B)

/-- The power `T_B^{-m}`, the `m`-th power of the inverse of the autoequivalence. -/
def powInv : ℕ → C ⥤ C
  | 0 => 𝟭 C
  | m + 1 => X.equiv.e.inverse ⋙ powInv m

@[simp] theorem powInv_zero : X.powInv 0 = 𝟭 C := rfl

theorem powInv_succ (m : ℕ) : X.powInv (m + 1) = X.equiv.e.inverse ⋙ X.powInv m := rfl

/-- The powers of a triangulated endofunctor send distinguished triangles to distinguished
triangles. -/
private theorem exists_distTriang_powInv_map (m : ℕ) :
    ∀ {A A' A'' : C} {f : A ⟶ A'} {g : A' ⟶ A''} {h : A'' ⟶ A⟦(1 : ℤ)⟧},
      Triangle.mk f g h ∈ distTriang C →
      ∃ (f' : (X.powInv m).obj A ⟶ (X.powInv m).obj A')
        (g' : (X.powInv m).obj A' ⟶ (X.powInv m).obj A'')
        (h' : (X.powInv m).obj A'' ⟶ ((X.powInv m).obj A)⟦(1 : ℤ)⟧),
        Triangle.mk f' g' h' ∈ distTriang C := by
  induction m with
  | zero => exact fun hT ↦ ⟨_, _, _, hT⟩
  | succ m ih => exact fun hT ↦ ih (X.equiv.e.inverse.map_distinguished _ hT)

variable (X : TwistFunctor k C 2 B)

/-- `T_B (B⟦a⟧) ≅ B⟦a - 1⟧`, from `T_B B ≅ B⟦-1⟧`. -/
def twistShiftIso (a : ℤ) : X.T.obj (B⟦a⟧) ≅ B⟦a - 1⟧ :=
  (X.T.commShiftIso a).app B ≪≫ (shiftFunctor C a).mapIso X.twistSelf ≪≫
    (shiftFunctorAdd' C (1 - 2) a (a - 1) (by ring)).symm.app B

/-- `T_B⁻¹ (B⟦a⟧) ≅ B⟦a + 1⟧`. -/
def inverseShiftIso (a : ℤ) : X.equiv.e.inverse.obj (B⟦a⟧) ≅ B⟦a + 1⟧ :=
  X.equiv.e.inverse.mapIso
      (eqToIso (congrArg (fun x : ℤ ↦ B⟦x⟧) (by ring)) ≪≫ (X.twistShiftIso (a + 1)).symm) ≪≫
    X.inverseObjTwistIso _

/-- `T_B^m (B⟦a⟧) ≅ B⟦a - m⟧`. -/
def powShiftIso (a : ℤ) : (m : ℕ) → (X.pow m).obj (B⟦a⟧) ≅ B⟦a - m⟧
  | 0 => eqToIso (congrArg (fun x : ℤ ↦ B⟦x⟧) (by simp))
  | m + 1 => X.T.mapIso (powShiftIso a m) ≪≫ X.twistShiftIso _ ≪≫
      eqToIso (congrArg (fun x : ℤ ↦ B⟦x⟧) (by push_cast; ring))

/-- `T_B^{-m} (B⟦a⟧) ≅ B⟦a + m⟧`. -/
def powInvShiftIso : (m : ℕ) → (a : ℤ) → (X.powInv m).obj (B⟦a⟧) ≅ B⟦a + m⟧
  | 0, a => eqToIso (congrArg (fun x : ℤ ↦ B⟦x⟧) (by simp))
  | m + 1, a => (X.powInv m).mapIso (X.inverseShiftIso a) ≪≫ powInvShiftIso m (a + 1) ≪≫
      eqToIso (congrArg (fun x : ℤ ↦ B⟦x⟧) (by push_cast; ring))

variable {P : C} (e : X.copower.obj P ≅ B)
include e

omit e in
/-- The evaluation triangles of the powers: `T_B^m` applied to `B → P → T_B P → B⟦1⟧`. -/
private theorem exists_distTriang_pow_map (m : ℕ) :
    ∃ (f : (X.pow m).obj (X.copower.obj P) ⟶ (X.pow m).obj P)
      (g : (X.pow m).obj P ⟶ (X.pow (m + 1)).obj P)
      (h : (X.pow (m + 1)).obj P ⟶ ((X.pow m).obj (X.copower.obj P))⟦(1 : ℤ)⟧),
      Triangle.mk f g h ∈ distTriang C := by
  induction m with
  | zero => exact ⟨_, _, _, X.distinguished P⟩
  | succ m ih =>
    obtain ⟨f, g, h, hT⟩ := ih
    exact ⟨_, _, _, X.T.map_distinguished _ hT⟩

/-- The copower at `P` after `m` twists: `T_B^m B ≅ B⟦-m⟧`. -/
private def powCopowerIso (m : ℕ) : (X.pow m).obj (X.copower.obj P) ≅ B⟦-(m : ℤ)⟧ :=
  (X.pow m).mapIso (e ≪≫ (shiftFunctorZero C ℤ).symm.app B) ≪≫ X.powShiftIso 0 m ≪≫
    eqToIso (congrArg (fun x : ℤ ↦ B⟦x⟧) (by simp))

/-- **The triangles of the positive powers**: `T_B^{m+1} P → T_B^{m+2} P → S⟦-(m + 1)⟧` with
`S = B⟦1⟧`, when `Hom^•(B, P) ⊗ B ≅ B`. -/
theorem exists_distTriang_pow (m : ℕ) :
    ∃ (Q : C) (_ : Q ≅ (B⟦(1 : ℤ)⟧)⟦(-((m + 1 : ℕ) : ℤ))⟧)
      (f : (X.pow (m + 1)).obj P ⟶ (X.pow (m + 1 + 1)).obj P)
      (g : (X.pow (m + 1 + 1)).obj P ⟶ Q) (h : Q ⟶ ((X.pow (m + 1)).obj P)⟦(1 : ℤ)⟧),
      Triangle.mk f g h ∈ distTriang C := by
  obtain ⟨f, g, h, hT⟩ := X.exists_distTriang_pow_map (P := P) (m + 1)
  exact ⟨_, (shiftFunctor C (1 : ℤ)).mapIso (X.powCopowerIso e (m + 1)) ≪≫
    (shiftFunctorComm C _ 1).app B, _, _, _, rot_of_distTriang _ hT⟩

/-- **The triangles of the negative powers**: `S⟦m + 1⟧ → T_B^{-(m+2)} P → T_B^{-(m+1)} P` with
`S = B⟦1⟧`, when `Hom^•(B, P) ⊗ B ≅ B`. -/
theorem exists_distTriang_powInv (m : ℕ) :
    ∃ (Q : C) (_ : Q ≅ (B⟦(1 : ℤ)⟧)⟦((m + 1 : ℕ) : ℤ)⟧)
      (f : Q ⟶ (X.powInv (m + 1 + 1)).obj P)
      (g : (X.powInv (m + 1 + 1)).obj P ⟶ (X.powInv (m + 1)).obj P)
      (h : (X.powInv (m + 1)).obj P ⟶ Q⟦(1 : ℤ)⟧), Triangle.mk f g h ∈ distTriang C := by
  obtain ⟨f, g, h, hT⟩ := X.exists_distTriang_powInv_map (m + 1 + 1) (X.distinguished P)
  have hT' := distTriang_of_iso₃ hT ((X.powInv (m + 1)).mapIso (X.inverseObjTwistIso P))
  exact ⟨_, (X.powInv (m + 2)).mapIso (e ≪≫ (shiftFunctorZero C ℤ).symm.app B) ≪≫
    X.powInvShiftIso (m + 2) 0 ≪≫
    (shiftFunctorAdd' C 1 ((m + 1 : ℕ) : ℤ) (0 + ((m + 2 : ℕ) : ℤ)) (by push_cast; ring)).app B,
    _, _, _, hT'⟩

/-- The rotated evaluation triangle `P → T_B P → B⟦1⟧`, up to the isomorphism of the copower. -/
private theorem exists_distTriang_twist :
    ∃ (Q : C) (_ : Q ≅ B⟦(1 : ℤ)⟧) (f : P ⟶ X.T.obj P) (g : X.T.obj P ⟶ Q)
      (h : Q ⟶ P⟦(1 : ℤ)⟧), Triangle.mk f g h ∈ distTriang C :=
  ⟨_, (shiftFunctor C (1 : ℤ)).mapIso e, _, _, _, rot_of_distTriang _ (X.distinguished P)⟩

/-- The inverse twist of the evaluation triangle, `B⟦1⟧ → T_B⁻¹ P → P`, up to isomorphism. -/
private theorem exists_distTriang_inverse :
    ∃ (Q : C) (_ : Q ≅ B⟦(1 : ℤ)⟧) (f : Q ⟶ X.equiv.e.inverse.obj P)
      (g : X.equiv.e.inverse.obj P ⟶ P) (h : P ⟶ Q⟦(1 : ℤ)⟧),
      Triangle.mk f g h ∈ distTriang C := by
  have hT := distTriang_of_iso₃ (X.equiv.e.inverse.map_distinguished _ (X.distinguished P))
    (X.inverseObjTwistIso P)
  exact ⟨_, X.equiv.e.inverse.mapIso (e ≪≫ (shiftFunctorZero C ℤ).symm.app B) ≪≫
    X.inverseShiftIso 0 ≪≫ eqToIso (congrArg (fun x : ℤ ↦ B⟦x⟧) (by simp)), _, _, _, hT⟩

variable [IsTriangulated C] {Λ : Type u'} [AddCommGroup Λ] {v : K₀ C →+ Λ}
  (σ : PreStabilityCondition.WithClassMap C v)

omit [IsTriangulated C] in
/-- **The charge of the inverse twist**: `Z(T_B⁻¹ P) = Z(B⟦1⟧) + Z(P)` when
`Hom^•(B, P) ⊗ B ≅ B`. -/
theorem charge_inverse :
    σ.charge (X.equiv.e.inverse.obj P) = σ.charge (B⟦(1 : ℤ)⟧) + σ.charge P := by
  obtain ⟨Q, eQ, f, g, h, hT⟩ := X.exists_distTriang_inverse e
  have h₂ : K₀.of C (X.equiv.e.inverse.obj P) = K₀.of C Q + K₀.of C P := K₀.of_triangle C _ hT
  rw [σ.charge_def, σ.charge_def, σ.charge_def, ← classOf_iso C v eQ, classOf, classOf, classOf,
    h₂, map_add, map_add]

omit [IsTriangulated C] in
/-- **The charge of the twist**: `Z(T_B P) = Z(P) + Z(B⟦1⟧)` when `Hom^•(B, P) ⊗ B ≅ B`. -/
theorem charge_twist : σ.charge (X.T.obj P) = σ.charge P + σ.charge (B⟦(1 : ℤ)⟧) := by
  obtain ⟨Q, eQ, f, g, h, hT⟩ := X.exists_distTriang_twist e
  have h₂ : K₀.of C (X.T.obj P) = K₀.of C P + K₀.of C Q := K₀.of_triangle C _ hT
  rw [σ.charge_def, σ.charge_def, σ.charge_def, ← classOf_iso C v eQ, classOf, classOf, classOf,
    h₂, map_add, map_add]

variable {φ ψ : ℝ} (hP : σ.slicing.P φ P) (hS : σ.slicing.P ψ (B⟦(1 : ℤ)⟧))
include hP hS

/-- The phases of `T_B P` are above `ψ - 1`. -/
theorem gtProp_twist (hφ : ψ - 1 < φ) : σ.slicing.gtProp C (ψ - 1) (X.T.obj P) := by
  obtain ⟨Q, eQ, f, g, h, hT⟩ := X.exists_distTriang_twist e
  exact σ.slicing.gtProp_ext₂ hT (σ.slicing.gtProp_of_semistable C hP hφ)
    (σ.slicing.gtProp_of_semistable C ((σ.slicing.P ψ).prop_of_iso eQ.symm hS) (by linarith))

/-- The phases of `T_B⁻¹ P` are below `ψ + 1`. -/
theorem ltProp_inverse (hφ : φ < ψ + 1) :
    σ.slicing.ltProp C (ψ + 1) (X.equiv.e.inverse.obj P) := by
  obtain ⟨Q, eQ, f, g, h, hT⟩ := X.exists_distTriang_inverse e
  exact σ.slicing.ltProp_ext₂ hT
    (Slicing.ltProp_of_semistable σ.slicing ((σ.slicing.P ψ).prop_of_iso eQ.symm hS)
      (by linarith))
    (Slicing.ltProp_of_semistable σ.slicing hP hφ)

/-- **The HN factors of the positive powers of a twist.** Let `B` be `2`-spherical with twist
`T_B`, `S = B⟦1⟧`, and `P` with `Hom^•(B, P) ⊗ B ≅ B`. If `P` and `S` are semistable of phases
`φ` and `ψ` with `ψ - 1 < φ`, then `T_B P` has an HN filtration `F₀` of phases above `ψ - 1`,
and for every `m` the object `T_B^{m+1} P` has the HN filtration with the factors of `F₀` followed
by `S⟦-1⟧, …, S⟦-m⟧` at the phases `ψ - 1, …, ψ - m`. -/
theorem exists_hnFiltration_pow (hφ : ψ - 1 < φ) :
    ∃ F₀ : HNFiltration C σ.slicing.P (X.T.obj P), (∀ i, ψ - 1 < F₀.φ i) ∧ ∀ m : ℕ,
      ∃ (F : HNFiltration C σ.slicing.P ((X.pow (m + 1)).obj P)) (hn : F.n = F₀.n + m),
        (∀ i : Fin F₀.n, F.φ ⟨i, by omega⟩ = F₀.φ i ∧
          Nonempty (F.factor ⟨i, by omega⟩ ≅ F₀.factor i)) ∧
        ∀ j : Fin m, F.φ ⟨F₀.n + j, by omega⟩ = ψ - ((j : ℕ) + 1) ∧
          Nonempty (F.factor ⟨F₀.n + j, by omega⟩ ≅ (B⟦(1 : ℤ)⟧)⟦(-((j + 1 : ℕ) : ℤ))⟧) := by
  obtain ⟨F₀, hF₀⟩ :=
    Slicing.exists_hnFiltration_of_gtProp (X.gtProp_twist e σ hP hS hφ)
  refine ⟨F₀, hF₀, fun m ↦ ?_⟩
  obtain ⟨F, hn, h₁, h₂, -⟩ := σ.exists_hnFiltration_tower_succ hS
    (fun m ↦ (X.pow (m + 1)).obj P) (X.exists_distTriang_pow e) F₀ hF₀ m
  exact ⟨F, hn, h₁, h₂⟩

/-- **The mass of the positive powers of a twist**: `m(T_B^{m+1} P) = m(T_B P) + m |Z(S)|`. -/
theorem mass_pow (hφ : ψ - 1 < φ) (m : ℕ) :
    σ.mass ((X.pow (m + 1)).obj P) = σ.mass (X.T.obj P) + m * ‖σ.charge (B⟦(1 : ℤ)⟧)‖ := by
  obtain ⟨F₀, hF₀⟩ :=
    Slicing.exists_hnFiltration_of_gtProp (X.gtProp_twist e σ hP hS hφ)
  exact σ.mass_tower_succ hS (fun m ↦ (X.pow (m + 1)).obj P) (X.exists_distTriang_pow e) F₀
    hF₀ m

/-- **The HN factors of the negative powers of a twist.** In the setting of
`exists_hnFiltration_pow`, if `φ < ψ + 1`, then `T_B⁻¹ P` has an HN filtration `F₀` of phases
below `ψ + 1`, and `T_B^{-(m+1)} P` has the HN filtration with the factors `S⟦m⟧, …, S⟦1⟧` at the
phases `ψ + m, …, ψ + 1` followed by those of `F₀`. -/
theorem exists_hnFiltration_powInv (hφ : φ < ψ + 1) :
    ∃ F₀ : HNFiltration C σ.slicing.P (X.equiv.e.inverse.obj P), (∀ i, F₀.φ i < ψ + 1) ∧
      ∀ m : ℕ, ∃ (F : HNFiltration C σ.slicing.P ((X.powInv (m + 1)).obj P))
        (hn : F.n = m + F₀.n),
        (∀ j : Fin m, F.φ ⟨j, by omega⟩ = ψ + ((m - j : ℕ) : ℝ) ∧
          Nonempty (F.factor ⟨j, by omega⟩ ≅ (B⟦(1 : ℤ)⟧)⟦((m - j : ℕ) : ℤ)⟧)) ∧
        ∀ i : Fin F₀.n, F.φ ⟨m + i, by omega⟩ = F₀.φ i ∧
          Nonempty (F.factor ⟨m + i, by omega⟩ ≅ F₀.factor i) := by
  obtain ⟨F₀, hF₀⟩ :=
    Slicing.exists_hnFiltration_of_ltProp (X.ltProp_inverse e σ hP hS hφ)
  refine ⟨F₀, hF₀, fun m ↦ ?_⟩
  obtain ⟨F, hn, h₁, h₂, -⟩ := σ.exists_hnFiltration_tower_pred hS
    (fun m ↦ (X.powInv (m + 1)).obj P) (X.exists_distTriang_powInv e) F₀ hF₀ m
  exact ⟨F, hn, h₁, h₂⟩

/-- **The mass of the negative powers of a twist**:
`m(T_B^{-(m+1)} P) = m(T_B⁻¹ P) + m |Z(S)|`. -/
theorem mass_powInv (hφ : φ < ψ + 1) (m : ℕ) :
    σ.mass ((X.powInv (m + 1)).obj P) =
      σ.mass (X.equiv.e.inverse.obj P) + m * ‖σ.charge (B⟦(1 : ℤ)⟧)‖ := by
  obtain ⟨F₀, hF₀⟩ :=
    Slicing.exists_hnFiltration_of_ltProp (X.ltProp_inverse e σ hP hS hφ)
  exact σ.mass_tower_pred hS (fun m ↦ (X.powInv (m + 1)).obj P) (X.exists_distTriang_powInv e) F₀
    hF₀ m

/-- `m(T_B^{m+1} P) - m(T_B^{-(m+1)} P) = m(T_B P) - m(T_B⁻¹ P)`. -/
theorem mass_pow_sub_mass_powInv (hφ : |φ - ψ| < 1) (m : ℕ) :
    σ.mass ((X.pow (m + 1)).obj P) - σ.mass ((X.powInv (m + 1)).obj P) =
      σ.mass (X.T.obj P) - σ.mass (X.equiv.e.inverse.obj P) := by
  rw [abs_lt] at hφ
  rw [X.mass_pow e σ hP hS (by linarith) m, X.mass_powInv e σ hP hS (by linarith) m]
  ring

/-- **The sign of the mass difference, `φ ≥ ψ`**: `m(T_B^{-(m+1)} P) ≤ m(T_B^{m+1} P)`. -/
theorem mass_powInv_le_mass_pow (hφ : |φ - ψ| < 1) (hle : ψ ≤ φ) (m : ℕ) :
    σ.mass ((X.powInv (m + 1)).obj P) ≤ σ.mass ((X.pow (m + 1)).obj P) := by
  have hd := X.mass_pow_sub_mass_powInv e σ hP hS hφ m
  obtain ⟨Q, eQ, f, g, h, hT⟩ := X.exists_distTriang_twist e
  obtain ⟨Q', eQ', f', g', h', hT'⟩ := X.exists_distTriang_inverse e
  have hQ := (σ.slicing.P ψ).prop_of_iso eQ.symm hS
  have hQ' := (σ.slicing.P ψ).prop_of_iso eQ'.symm hS
  have h₁ := σ.mass_eq_add_of_geProp_leProp hT
    (σ.slicing.geProp_anti C hle P (σ.slicing.geProp_of_semistable C hP))
    (σ.slicing.leProp_of_semistable C hQ le_rfl)
  have h₂ := σ.mass_le_mass_add_mass σ.massSubadditive hT'
  rw [σ.mass_iso eQ, σ.mass_eq_norm_charge_of_semistable hS] at h₁
  rw [σ.mass_iso eQ', σ.mass_eq_norm_charge_of_semistable hS] at h₂
  linarith

/-- **The sign of the mass difference, `φ ≤ ψ`**: `m(T_B^{m+1} P) ≤ m(T_B^{-(m+1)} P)`. -/
theorem mass_pow_le_mass_powInv (hφ : |φ - ψ| < 1) (hle : φ ≤ ψ) (m : ℕ) :
    σ.mass ((X.pow (m + 1)).obj P) ≤ σ.mass ((X.powInv (m + 1)).obj P) := by
  have hd := X.mass_pow_sub_mass_powInv e σ hP hS hφ m
  obtain ⟨Q, eQ, f, g, h, hT⟩ := X.exists_distTriang_twist e
  obtain ⟨Q', eQ', f', g', h', hT'⟩ := X.exists_distTriang_inverse e
  have hQ := (σ.slicing.P ψ).prop_of_iso eQ.symm hS
  have hQ' := (σ.slicing.P ψ).prop_of_iso eQ'.symm hS
  have h₁ := σ.mass_le_mass_add_mass σ.massSubadditive hT
  have h₂ := σ.mass_eq_add_of_geProp_leProp hT' (σ.slicing.geProp_of_semistable C hQ')
    (σ.slicing.leProp_of_semistable C hP hle)
  rw [σ.mass_iso eQ, σ.mass_eq_norm_charge_of_semistable hS] at h₁
  rw [σ.mass_iso eQ', σ.mass_eq_norm_charge_of_semistable hS] at h₂
  linarith

/-! ### One twist, and the same factors for different objects -/

/-- **The HN filtration of one twist, `φ > ψ`**: `T_B P` has the HN factors `P` and `S = B⟦1⟧`,
at the phases `φ` and `ψ`. -/
theorem exists_hnFiltration_twist_of_lt (hlt : ψ < φ) :
    ∃ (F : HNFiltration C σ.slicing.P (X.T.obj P)) (hn : F.n = 2),
      F.φ ⟨0, by omega⟩ = φ ∧ Nonempty (F.factor ⟨0, by omega⟩ ≅ P) ∧
        F.φ ⟨1, by omega⟩ = ψ ∧ Nonempty (F.factor ⟨1, by omega⟩ ≅ B⟦(1 : ℤ)⟧) := by
  obtain ⟨Q, eQ, f, g, h, hT⟩ := X.exists_distTriang_twist e
  have hQ := (σ.slicing.P ψ).prop_of_iso eQ.symm hS
  obtain ⟨F, hn, h₁, h₂⟩ := HNFiltration.exists_concat (HNFiltration.single C P φ hP)
    (HNFiltration.single C Q ψ hQ) hT (fun _ _ ↦ hlt)
  obtain ⟨h₁φ, ⟨e₁⟩⟩ := h₁ ⟨0, Nat.one_pos⟩
  obtain ⟨h₂φ, ⟨e₂⟩⟩ := h₂ ⟨0, Nat.one_pos⟩
  exact ⟨F, hn, h₁φ, ⟨e₁⟩, h₂φ, ⟨e₂ ≪≫ eQ⟩⟩

/-- **The HN filtration of one inverse twist, `φ < ψ`**: `T_B⁻¹ P` has the HN factors `S = B⟦1⟧`
and `P`, at the phases `ψ` and `φ`. -/
theorem exists_hnFiltration_inverse_of_lt (hlt : φ < ψ) :
    ∃ (F : HNFiltration C σ.slicing.P (X.equiv.e.inverse.obj P)) (hn : F.n = 2),
      F.φ ⟨0, by omega⟩ = ψ ∧ Nonempty (F.factor ⟨0, by omega⟩ ≅ B⟦(1 : ℤ)⟧) ∧
        F.φ ⟨1, by omega⟩ = φ ∧ Nonempty (F.factor ⟨1, by omega⟩ ≅ P) := by
  obtain ⟨Q, eQ, f, g, h, hT⟩ := X.exists_distTriang_inverse e
  have hQ := (σ.slicing.P ψ).prop_of_iso eQ.symm hS
  obtain ⟨F, hn, h₁, h₂⟩ := HNFiltration.exists_concat (HNFiltration.single C Q ψ hQ)
    (HNFiltration.single C P φ hP) hT (fun _ _ ↦ hlt)
  obtain ⟨h₁φ, ⟨e₁⟩⟩ := h₁ ⟨0, Nat.one_pos⟩
  obtain ⟨h₂φ, ⟨e₂⟩⟩ := h₂ ⟨0, Nat.one_pos⟩
  exact ⟨F, hn, h₁φ, ⟨e₁ ≪≫ eQ⟩, h₂φ, ⟨e₂⟩⟩

omit e in
/-- **The split extension has the same factors, `φ > ψ`**: `P ⊞ S` has the HN factors `P` and
`S = B⟦1⟧`, at the phases `φ` and `ψ`, as `T_B P` does (`exists_hnFiltration_twist_of_lt`). -/
theorem exists_hnFiltration_biprod_of_lt (hlt : ψ < φ) :
    ∃ (F : HNFiltration C σ.slicing.P (P ⊞ B⟦(1 : ℤ)⟧)) (hn : F.n = 2),
      F.φ ⟨0, by omega⟩ = φ ∧ Nonempty (F.factor ⟨0, by omega⟩ ≅ P) ∧
        F.φ ⟨1, by omega⟩ = ψ ∧ Nonempty (F.factor ⟨1, by omega⟩ ≅ B⟦(1 : ℤ)⟧) := by
  obtain ⟨F, hn, h₁, h₂⟩ := HNFiltration.exists_concat (HNFiltration.single C P φ hP)
    (HNFiltration.single C _ ψ hS) (binaryBiproductTriangle_distinguished P (B⟦(1 : ℤ)⟧))
    (fun _ _ ↦ hlt)
  obtain ⟨h₁φ, ⟨e₁⟩⟩ := h₁ ⟨0, Nat.one_pos⟩
  obtain ⟨h₂φ, ⟨e₂⟩⟩ := h₂ ⟨0, Nat.one_pos⟩
  exact ⟨F, hn, h₁φ, ⟨e₁⟩, h₂φ, ⟨e₂⟩⟩

omit e hP in
/-- **The inverse twist of the split extension.** If `T_B⁻¹ P` is semistable of a phase
`φ' < ψ + 1`, then `T_B⁻¹ (S ⊞ P)` has the HN factors `S⟦1⟧` and `T_B⁻¹ P`, at the phases
`ψ + 1` and `φ'`. Together with `exists_hnFiltration_biprod_of_lt`,
`exists_hnFiltration_twist_of_lt` and `T_B⁻¹ (T_B P) ≅ P` (`inverseObjTwistIso`), this shows
that the ordered HN factors do not determine an object: `T_B P` and `P ⊞ S` have the same
factors, and their inverse twists do not. -/
theorem exists_hnFiltration_inverse_biprod {φ' : ℝ}
    (hP' : σ.slicing.P φ' (X.equiv.e.inverse.obj P)) (hlt : φ' < ψ + 1) :
    ∃ (F : HNFiltration C σ.slicing.P (X.equiv.e.inverse.obj (B⟦(1 : ℤ)⟧ ⊞ P)))
      (hn : F.n = 2),
      F.φ ⟨0, by omega⟩ = ψ + 1 ∧
        Nonempty (F.factor ⟨0, by omega⟩ ≅ (B⟦(1 : ℤ)⟧)⟦(1 : ℤ)⟧) ∧
        F.φ ⟨1, by omega⟩ = φ' ∧ Nonempty (F.factor ⟨1, by omega⟩ ≅ X.equiv.e.inverse.obj P) := by
  let eS : X.equiv.e.inverse.obj (B⟦(1 : ℤ)⟧) ≅ (B⟦(1 : ℤ)⟧)⟦(1 : ℤ)⟧ :=
    X.inverseShiftIso 1 ≪≫ (shiftFunctorAdd' C 1 1 (1 + 1) rfl).app B
  have hS₁ : σ.slicing.P (ψ + 1) (X.equiv.e.inverse.obj (B⟦(1 : ℤ)⟧)) :=
    (σ.slicing.P _).prop_of_iso eS.symm ((σ.slicing.shift_iff ψ _).1 hS)
  obtain ⟨F, hn, h₁, h₂⟩ := HNFiltration.exists_concat (HNFiltration.single C _ _ hS₁)
    (HNFiltration.single C _ φ' hP')
    (X.equiv.e.inverse.map_distinguished _
      (binaryBiproductTriangle_distinguished (B⟦(1 : ℤ)⟧) P)) (fun _ _ ↦ hlt)
  obtain ⟨h₁φ, ⟨e₁⟩⟩ := h₁ ⟨0, Nat.one_pos⟩
  obtain ⟨h₂φ, ⟨e₂⟩⟩ := h₂ ⟨0, Nat.one_pos⟩
  exact ⟨F, hn, h₁φ, ⟨e₁ ≪≫ eS⟩, h₂φ, ⟨e₂⟩⟩

/-- **Equal phases**: if `φ = ψ`, then `T_B P` and `T_B⁻¹ P`, extensions of `P` and `S`, are
semistable of the same phase. -/
theorem semistable_twist_and_inverse_of_eq (heq : φ = ψ) :
    σ.slicing.P φ (X.T.obj P) ∧ σ.slicing.P φ (X.equiv.e.inverse.obj P) := by
  subst heq
  obtain ⟨Q, eQ, f, g, h, hT⟩ := X.exists_distTriang_twist e
  obtain ⟨Q', eQ', f', g', h', hT'⟩ := X.exists_distTriang_inverse e
  have hQ := (σ.slicing.P φ).prop_of_iso eQ.symm hS
  have hQ' := (σ.slicing.P φ).prop_of_iso eQ'.symm hS
  exact ⟨σ.slicing.semistable_of_geProp_of_leProp
      (σ.slicing.geProp_ext₂ hT (σ.slicing.geProp_of_semistable C hP)
        (σ.slicing.geProp_of_semistable C hQ))
      (σ.slicing.leProp_ext₂ hT (σ.slicing.leProp_of_semistable C hP le_rfl)
        (σ.slicing.leProp_of_semistable C hQ le_rfl)),
    σ.slicing.semistable_of_geProp_of_leProp
      (σ.slicing.geProp_ext₂ hT' (σ.slicing.geProp_of_semistable C hQ')
        (σ.slicing.geProp_of_semistable C hP))
      (σ.slicing.leProp_ext₂ hT' (σ.slicing.leProp_of_semistable C hQ' le_rfl)
        (σ.slicing.leProp_of_semistable C hP le_rfl))⟩

/-- **The square of the twist at equal phases**: if `φ = ψ`, then `T_B² P` has the HN factors
`T_B P` and `S⟦-1⟧`, at the phases `φ` and `φ - 1`. -/
theorem exists_hnFiltration_twist_sq_of_eq (heq : φ = ψ) :
    ∃ (F : HNFiltration C σ.slicing.P ((X.pow 2).obj P)) (hn : F.n = 2),
      F.φ ⟨0, by omega⟩ = φ ∧ Nonempty (F.factor ⟨0, by omega⟩ ≅ X.T.obj P) ∧
        F.φ ⟨1, by omega⟩ = φ - 1 ∧
        Nonempty (F.factor ⟨1, by omega⟩ ≅ (B⟦(1 : ℤ)⟧)⟦(-1 : ℤ)⟧) := by
  have hT₁ := (X.semistable_twist_and_inverse_of_eq e σ hP hS heq).1
  obtain ⟨F, hn, h₁, h₂, -⟩ := σ.exists_hnFiltration_tower_succ hS
    (fun m ↦ (X.pow (m + 1)).obj P) (X.exists_distTriang_pow e)
    (HNFiltration.single C _ φ hT₁) (fun _ ↦ by change ψ - 1 < φ; linarith) 1
  obtain ⟨h₁φ, ⟨e₁⟩⟩ := h₁ ⟨0, Nat.one_pos⟩
  obtain ⟨h₂φ, ⟨e₂⟩⟩ := h₂ ⟨0, Nat.one_pos⟩
  refine ⟨F, hn, h₁φ, ⟨e₁⟩,
    (show F.φ ⟨1, by rw [hn]; exact Nat.lt_succ_self 1⟩ = _ from h₂φ).trans ?_, ⟨e₂⟩⟩
  rw [heq]
  norm_num

/-- **The mass of one twist, `φ ≥ ψ`**: `m(T_B P) = |Z(P)| + |Z(S)|`. -/
theorem mass_twist_of_le (hle : ψ ≤ φ) :
    σ.mass (X.T.obj P) = ‖σ.charge P‖ + ‖σ.charge (B⟦(1 : ℤ)⟧)‖ := by
  obtain ⟨Q, eQ, f, g, h, hT⟩ := X.exists_distTriang_twist e
  have hQ := (σ.slicing.P ψ).prop_of_iso eQ.symm hS
  rw [σ.mass_eq_add_of_geProp_leProp hT
      (σ.slicing.geProp_anti C hle P (σ.slicing.geProp_of_semistable C hP))
      (σ.slicing.leProp_of_semistable C hQ le_rfl), σ.mass_iso eQ,
    σ.mass_eq_norm_charge_of_semistable hS, σ.mass_eq_norm_charge_of_semistable hP]

/-- **The mass of one inverse twist, `φ ≤ ψ`**: `m(T_B⁻¹ P) = |Z(S)| + |Z(P)|`. -/
theorem mass_inverse_of_le (hle : φ ≤ ψ) :
    σ.mass (X.equiv.e.inverse.obj P) = ‖σ.charge (B⟦(1 : ℤ)⟧)‖ + ‖σ.charge P‖ := by
  obtain ⟨Q, eQ, f, g, h, hT⟩ := X.exists_distTriang_inverse e
  have hQ := (σ.slicing.P ψ).prop_of_iso eQ.symm hS
  rw [σ.mass_eq_add_of_geProp_leProp hT (σ.slicing.geProp_of_semistable C hQ)
      (σ.slicing.leProp_of_semistable C hP hle), σ.mass_iso eQ,
    σ.mass_eq_norm_charge_of_semistable hS, σ.mass_eq_norm_charge_of_semistable hP]

end CategoryTheory.Triangulated.SphericalTwist.TwistFunctor
