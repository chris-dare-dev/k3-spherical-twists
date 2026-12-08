/-
Copyright (c) 2026 Chris Dare. All rights reserved.
Released under the MIT license.
-/
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Algebra.Group.Pointwise.Set.Finite
import Mathlib.Logic.Relation
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Topology.Sequences
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Topology.Maps.OpenQuotient

/-!
# Finiteness in a fibre of the central charge map

Let `Γ` be a group of autoequivalences which acts on a component of stability conditions and on
the isomorphism classes of objects of a category with Serre functor `[2]`, which acts trivially
on the lattice of classes (so it preserves the fibres of the central charge map) and contains the
even shifts. Fix objects `T₁, …, Tₙ` and a generator `G`. Consider three conditions:

* (T) `Γ` acts transitively on each fibre of the central charge map;
* (R) the `Tⱼ` are indecomposable and rigid, and the graph on them, with an edge between `Tᵢ`
  and `Tⱼ` when some `Hom^k` between them is nonzero, is connected;
* (F) an element of `Γ` fixing every `Tⱼ` up to isomorphism acts trivially on the component.

**Finite fibres** (`finite_fibre`). Under (T), (R) and (F), if the masses of the `Tⱼ` are
bounded by a multiple of the mass of `G`, and indecomposable rigid objects of bounded mass at
`τ` are shifts of finitely many objects, then the fibre of `τ` contains only finitely many points
of bounded generator mass, up to even shifts. An element `g` with `m_{gτ}(G) ≤ B` moves each `Tⱼ`
to `Aⱼ[bⱼ]` with `Aⱼ` in a finite set; the differences `bⱼ - b₁` take finitely many values along
the connected graph, because `Hom^•` between two objects is finite; and two elements with the
same objects, differences and parity of `b₁` differ by an even shift by (F).

The categorical data enter through `Setting`: the isomorphism classes of objects with the shift,
the non-vanishing of `Hom^k`, the masses and the central charges, with the compatibilities which
hold for autoequivalences.

**Compact superlevel sets** (`isCompact_of_finite_fibre`). If every fibre has only finitely many
points of bounded generator mass up to even shifts, and every sequence in a set `K` of the
quotient by `ℂ` has a subsequence which, after deformation to a fibre, comes within distance zero
of points of bounded generator mass of that fibre, then `K` is compact.

**The compactification** (`compactification_of_finite_fibre`): with the compactification
criterion for a continuous injective map, the two statements give the compactification.

## Main definitions

* `FiniteFibre.Setting`: objects up to isomorphism, shifts, `Hom` non-vanishing, masses and an
  action of `Γ`.

## Main statements

* `FiniteFibre.Setting.finite_fibre`: finitely many sheets of bounded generator mass.
* `FiniteFibre.isCompact_of_finite_fibre`: compactness of the superlevel sets.
* `FiniteFibre.compactification_of_finite_fibre`: the compactification.
-/

open Filter Topology Set
open scoped Pointwise

noncomputable section

namespace FiniteFibre

/-- **The setting.** `Obj` is the type of isomorphism classes of objects with the shift, `Stab`
a component of stability conditions with central charges in `Q` and masses, and `Γ` a group
acting on both through autoequivalences. `Hom^k(A, B) ≠ 0` is `homNZ A B k`. The element
`sh c` of `Γ` is the even shift `[2c]`. -/
structure Setting (Γ : Type*) [Group Γ] (Obj Stab Q : Type*) [MulAction Γ Obj]
    [MulAction Γ Stab] where
  /-- The shift `E ↦ E[n]` on isomorphism classes. -/
  shift : ℤ → Obj → Obj
  shift_zero : ∀ E, shift 0 E = E
  shift_add : ∀ a b E, shift (a + b) E = shift a (shift b E)
  /-- Autoequivalences commute with the shift. -/
  smul_shift : ∀ (g : Γ) n E, g • shift n E = shift n (g • E)
  /-- `Hom^k(A, B) ≠ 0`. -/
  homNZ : Obj → Obj → ℤ → Prop
  homNZ_shift : ∀ A B a b k, homNZ (shift a A) (shift b B) k ↔ homNZ A B (k + b - a)
  homNZ_smul : ∀ (g : Γ) A B k, homNZ (g • A) (g • B) k ↔ homNZ A B k
  /-- `Hom^•(A, B)` is finite-dimensional. -/
  finite_homNZ : ∀ A B, {k | homNZ A B k}.Finite
  /-- The central charge. -/
  Z : Stab → Q
  /-- `Γ` acts trivially on the lattice of classes. -/
  Z_smul : ∀ (g : Γ) σ, Z (g • σ) = Z σ
  /-- The mass `m_σ(E)`. -/
  mass : Stab → Obj → ℝ
  /-- `m_{gσ}(gE) = m_σ(E)`. -/
  mass_smul : ∀ (g : Γ) σ E, mass (g • σ) (g • E) = mass σ E
  /-- The even shifts. -/
  sh : ℤ → Γ
  sh_add : ∀ a b, sh (a + b) = sh a * sh b
  sh_zero : sh 0 = 1
  /-- `sh c` is the shift `[2c]`. -/
  sh_smul_obj : ∀ c E, sh c • E = shift (2 * c) E
  /-- Shifts commute with every autoequivalence. -/
  sh_comm : ∀ c (g : Γ), sh c * g = g * sh c

namespace Setting

variable {Γ : Type*} [Group Γ] {Obj Stab Q : Type*} [MulAction Γ Obj] [MulAction Γ Stab]
  (S : Setting Γ Obj Stab Q)

/-- The graph of (R): an edge where some `Hom^k` is nonzero in either direction. -/
def Adj {ι : Type*} (T : ι → Obj) (i j : ι) : Prop :=
  (∃ k, S.homNZ (T i) (T j) k) ∨ (∃ k, S.homNZ (T j) (T i) k)

/-- The differences of the shifts along an edge lie in a finite set which depends only on the
finite set `F` of objects. -/
theorem finite_diff_of_homNZ (F : Finset Obj) (k : ℤ) :
    {d : ℤ | ∃ A ∈ F, ∃ A' ∈ F, S.homNZ A A' (k + d)}.Finite := by
  have : {d : ℤ | ∃ A ∈ F, ∃ A' ∈ F, S.homNZ A A' (k + d)} =
      ⋃ A ∈ F, ⋃ A' ∈ F, (fun d => k + d) ⁻¹' {m | S.homNZ A A' m} := by
    ext d; simp
  rw [this]
  exact Set.Finite.biUnion F.finite_toSet fun A _ => Set.Finite.biUnion F.finite_toSet
    fun A' _ => (S.finite_homNZ A A').preimage (add_right_injective k).injOn

/-- **Finitely many sheets.** Let `τ ∈ Stab` and suppose:

* (T) `Γ` is transitive on the fibre of `τ`;
* (R) the `T j` are indecomposable and rigid (`IR`, a property invariant under `Γ`), and every
  `T j` is joined to `T i₀` in the graph `Adj`;
* (F) an element of `Γ` fixing each `T j` acts trivially on `Stab`;
* `m_η(T j) ≤ C m_η(G)` for all `η` and `j`;
* indecomposable rigid objects of mass at most `B'` at `τ` are shifts of the objects of a finite
  set, for every `B'`.

Then for every `B` the points `η` of the fibre with `m_η(G) ≤ B` are even shifts of the points of
a finite set. -/
theorem finite_fibre {ι : Type*} [Finite ι] (T : ι → Obj) (i₀ : ι) (G : Obj) (τ : Stab)
    (IR : Obj → Prop) (hIR : ∀ (g : Γ) E, IR (g • E) ↔ IR E) (hT : ∀ j, IR (T j))
    (hconn : ∀ j, Relation.ReflTransGen (S.Adj T) i₀ j)
    (htrans : ∀ η, S.Z η = S.Z τ → ∃ g : Γ, η = g • τ)
    (hfaith : ∀ g : Γ, (∀ j, g • T j = T j) → ∀ σ : Stab, g • σ = σ)
    (C : ℝ) (hC0 : 0 ≤ C) (hC : ∀ η j, S.mass η (T j) ≤ C * S.mass η G)
    (hrigid : ∀ B' : ℝ, ∃ F : Finset Obj, ∀ E, IR E → S.mass τ E ≤ B' →
      ∃ A ∈ F, ∃ b : ℤ, E = S.shift b A)
    (B : ℝ) :
    ∃ F' : Finset Stab, ∀ η, S.Z η = S.Z τ → S.mass η G ≤ B →
      ∃ η₀ ∈ F', ∃ c : ℤ, η = S.sh c • η₀ := by
  classical
  obtain ⟨F, hF⟩ := hrigid (C * B)
  -- The objects and shifts attached to an element of `Γ`.
  let Valid : Γ → (ι → Obj) → (ι → ℤ) → Prop := fun g A b =>
    ∀ j, A j ∈ F ∧ g⁻¹ • T j = S.shift (b j) (A j)
  -- Along the connected graph the differences `b j - b i₀` take finitely many values.
  have hdiff : ∀ j, ∃ D : Set ℤ, D.Finite ∧ ∀ g A b, Valid g A b → b j - b i₀ ∈ D := by
    intro j
    induction hconn j with
    | refl => exact ⟨{0}, finite_singleton 0, fun _ _ _ _ => by simp⟩
    | @tail i j _ hij ih =>
      obtain ⟨D, hD, hDv⟩ := ih
      -- The difference `b j - b i` along the edge.
      have hedge : ∃ E : Set ℤ, E.Finite ∧ ∀ g A b, Valid g A b → b j - b i ∈ E := by
        rcases hij with ⟨k, hk⟩ | ⟨k, hk⟩
        · refine ⟨_, S.finite_diff_of_homNZ F k, fun g A b hv => ?_⟩
          have h := (S.homNZ_smul g⁻¹ _ _ k).mpr hk
          rw [(hv i).2, (hv j).2, S.homNZ_shift] at h
          exact ⟨A i, (hv i).1, A j, (hv j).1, by
            convert h using 1; ring⟩
        · refine ⟨Neg.neg ⁻¹' _, (S.finite_diff_of_homNZ F k).preimage neg_injective.injOn,
            fun g A b hv => ?_⟩
          have h := (S.homNZ_smul g⁻¹ _ _ k).mpr hk
          rw [(hv i).2, (hv j).2, S.homNZ_shift] at h
          exact ⟨A j, (hv j).1, A i, (hv i).1, by
            convert h using 1; ring⟩
      obtain ⟨E, hE, hEv⟩ := hedge
      refine ⟨D + E, hD.add hE, fun g A b hv => ?_⟩
      have := Set.add_mem_add (hDv g A b hv) (hEv g A b hv)
      convert this using 1; ring
  choose D hD hDv using hdiff
  -- The points of the fibre with bounded generator mass.
  let P : Set Stab := {η | S.Z η = S.Z τ ∧ S.mass η G ≤ B}
  have hval : ∀ η : P, ∃ g : Γ, η.1 = g • τ ∧ ∀ j, ∃ A ∈ F, ∃ b : ℤ,
      g⁻¹ • T j = S.shift b A := by
    rintro ⟨η, hηZ, hηm⟩
    obtain ⟨g, rfl⟩ := htrans η hηZ
    refine ⟨g, rfl, fun j => hF _ ((hIR _ _).mpr (hT j)) ?_⟩
    have h1 : S.mass (g • τ) (g • (g⁻¹ • T j)) = S.mass τ (g⁻¹ • T j) := S.mass_smul _ _ _
    rw [smul_inv_smul] at h1
    rw [← h1]
    calc S.mass (g • τ) (T j) ≤ C * S.mass (g • τ) G := hC _ j
      _ ≤ C * B := mul_le_mul_of_nonneg_left hηm hC0
  choose gOf hgOf hAb using hval
  choose AOf hAF bOf hb using hAb
  have hValid : ∀ η, Valid (gOf η) (AOf η) (bOf η) := fun η j => ⟨hAF η j, hb η j⟩
  -- The data attached to a point: the objects, the differences of shifts, the parity.
  have : ∀ j, Finite (D j) := fun j => (hD j).to_subtype
  let f : P → (ι → F) × (∀ j, D j) × ZMod 2 := fun η =>
    (fun j => ⟨AOf η j, hAF η j⟩, fun j => ⟨bOf η j - bOf η i₀, hDv j _ _ _ (hValid η)⟩,
      (bOf η i₀ : ZMod 2))
  -- Points with the same data differ by an even shift.
  have hsame : ∀ η η' : P, f η = f η' → ∃ c : ℤ, η.1 = S.sh c • η'.1 := by
    intro η η' h
    simp only [f, Prod.mk.injEq] at h
    obtain ⟨hA, hd, hp⟩ := h
    have hA' : ∀ j, AOf η j = AOf η' j := fun j => congrArg Subtype.val (congrFun hA j)
    have hd' : ∀ j, bOf η j - bOf η i₀ = bOf η' j - bOf η' i₀ :=
      fun j => congrArg Subtype.val (congrFun hd j)
    obtain ⟨c, hc⟩ : (2 : ℤ) ∣ bOf η i₀ - bOf η' i₀ := by
      have := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ 2).mp hp.symm
      exact_mod_cast this
    have hbj : ∀ j, bOf η j = bOf η' j + 2 * c := fun j => by linarith [hd' j]
    have hfix : ∀ j, (gOf η' * S.sh (-c) * (gOf η)⁻¹) • T j = T j := by
      intro j
      rw [mul_smul, mul_smul, hb η j, S.sh_smul_obj, ← S.shift_add, hbj j, hA' j,
        show 2 * -c + (bOf η' j + 2 * c) = bOf η' j by ring, ← hb η' j, smul_inv_smul]
    have h1 := hfaith _ hfix (gOf η • τ)
    rw [mul_smul, mul_smul, inv_smul_smul] at h1
    refine ⟨-c, ?_⟩
    rw [hgOf η, hgOf η', ← h1, ← mul_smul, ← mul_smul, S.sh_comm]
  -- Finitely many data, hence finitely many representatives.
  have : Finite (Set.range f) := Subtype.finite
  let _ : Fintype (Set.range f) := Fintype.ofFinite _
  choose rep hrep using fun d : Set.range f => d.2
  refine ⟨Finset.univ.image fun d : Set.range f => (rep d).1, ?_⟩
  intro η hηZ hηm
  let η' : P := ⟨η, hηZ, hηm⟩
  let d : Set.range f := ⟨f η', η', rfl⟩
  obtain ⟨c, hc⟩ := hsame η' (rep d) (hrep d).symm
  exact ⟨(rep d).1, Finset.mem_image.mpr ⟨d, Finset.mem_univ _, rfl⟩, c, hc⟩

end Setting

/-- **Compact superlevel sets.** Let `π : Stab → M` be the continuous map to a pseudo-metrizable
space, constant on the orbits of maps `sh c` (the even shifts) which preserve the distance, and
let `K ⊆ M` be closed. Suppose that

* for every `τ` the points `η` with the central charge of `τ` and `m_η(G) ≤ B` are images under
  the `sh c` of the points of a finite set;
* every sequence of `K` has a subsequence with representatives `σ n` and points `η n` of one fibre
  with `m_{η n}(G) ≤ B` and `d(σ n, η n) → 0` (the deformation of a sequence of bounded central
  charges to its limiting central charge).

Then `K` is compact. -/
theorem isCompact_of_finite_fibre {Stab M Q : Type*} [PseudoMetricSpace Stab] [TopologicalSpace M]
    [TopologicalSpace.PseudoMetrizableSpace M] (π : Stab → M) (hπ : Continuous π) (Z : Stab → Q)
    (mG : Stab → ℝ) (sh : ℤ → Stab → Stab) (hshπ : ∀ c σ, π (sh c σ) = π σ)
    (hshd : ∀ c σ σ', dist (sh c σ) (sh c σ') = dist σ σ') (hshneg : ∀ c σ, sh (-c) (sh c σ) = σ)
    (K : Set M) (hK : IsClosed K) (B : ℝ)
    (hfin : ∀ τ, ∃ F : Finset Stab, ∀ η, Z η = Z τ → mG η ≤ B → ∃ η₀ ∈ F, ∃ c, η = sh c η₀)
    (hdeform : ∀ x : ℕ → M, (∀ n, x n ∈ K) → ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ σ η : ℕ → Stab,
      (∀ n, π (σ n) = x (φ n)) ∧ (∀ n, Z (η n) = Z (η 0)) ∧ (∀ n, mG (η n) ≤ B) ∧
        Tendsto (fun n => dist (σ n) (η n)) atTop (𝓝 0)) :
    IsCompact K := by
  classical
  refine IsSeqCompact.isCompact fun x hx => ?_
  obtain ⟨φ, hφ, σ, η, hσ, hηZ, hηm, hd⟩ := hdeform x hx
  obtain ⟨F, hF⟩ := hfin (η 0)
  choose ρ hρF c hc using fun n => hF (η n) (hηZ n) (hηm n)
  -- One point of `F` occurs infinitely often.
  obtain ⟨ρ₀, -, hfreq⟩ : ∃ ρ₀ ∈ F, ∃ᶠ n in atTop, ρ n = ρ₀ := by
    by_contra h
    push Not at h
    have hall := (Filter.eventually_all_finset F).mpr fun ρ₀ hρ₀ => h ρ₀ hρ₀
    obtain ⟨n, hn⟩ := hall.exists
    exact hn (ρ n) (hρF n) rfl
  obtain ⟨ψ, hψ, hψρ⟩ := Filter.extraction_of_frequently_atTop hfreq
  -- Along `ψ` the shifted representatives converge to `ρ₀`.
  have hlim : Tendsto (fun n => sh (-c (ψ n)) (σ (ψ n))) atTop (𝓝 ρ₀) := by
    rw [tendsto_iff_dist_tendsto_zero]
    refine (hd.comp hψ.tendsto_atTop).congr fun n => ?_
    simp only [Function.comp_apply]
    conv_rhs => rw [← hshneg (c (ψ n)) ρ₀, hshd, ← hψρ n, ← hc (ψ n)]
  have hxlim : Tendsto (x ∘ (φ ∘ ψ)) atTop (𝓝 (π ρ₀)) :=
    ((hπ.tendsto ρ₀).comp hlim).congr fun n => by simp [hshπ, hσ]
  exact ⟨π ρ₀, hK.mem_of_tendsto hxlim (Eventually.of_forall fun n => hx _), φ ∘ ψ,
    hφ.comp hψ, hxlim⟩

/-- **The compactification.** If every superlevel set `{x : ε ≤ c (J x)}` with `ε > 0` is compact
by `isCompact_of_finite_fibre`, the compactification theorem for `J` (a statement about a
continuous injective map with dense range into a compact space) gives that `J` is an open
embedding onto `{c > 0}`. -/
theorem compactification_of_finite_fibre {M Y : Type*} [TopologicalSpace M] [TopologicalSpace Y]
    (J : M → Y) (c : Y → ℝ) (hK : ∀ ε > 0, IsCompact {x | ε ≤ c (J x)})
    (hcompactification : (∀ ε > 0, IsCompact {x | ε ≤ c (J x)}) →
      Topology.IsOpenEmbedding J ∧ range J = {y | 0 < c y}) :
    Topology.IsOpenEmbedding J ∧ range J = {y | 0 < c y} :=
  hcompactification hK

end FiniteFibre
