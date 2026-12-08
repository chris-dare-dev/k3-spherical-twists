/-
Copyright (c) 2026 Chris Dare. All rights reserved.
Released under the MIT license.
-/
import K3Twists.CategoryTheory.Triangulated.DiscreteValuation.Saturation

/-!
# Extending a chain of morphisms of the generic fibre to the family

Let `E` be a family over a discrete valuation ring `R` and

  `X_N → ⋯ → X_1 → X_0 ≅ E_K`

a finite chain of morphisms over the fraction field, with distinguished triangles
`X_{n+1} → X_n → C_n`. If the objects `X_{n+1}` and the cones `C_n` have models among the
families, then there is a chain `Y_N → ⋯ → Y_1 → Y_0 = E` of families whose cones are families,
with isomorphisms `(Y_n)_K ≅ X_n` compatible with the maps and equal to the given one on `E_K`.

The proof applies `DVRFibreHypotheses.exists_saturation` to the last triangle, which replaces
`X_1` by a family `Y_1` with `(Y_1)_K ≅ X_1`, and then to the chain which ends at `Y_1`.

The models are what existence of limits supplies after an extension of `R`: every object of the
generic fibre whose fibres are semistable of the given phase has a model after a finite extension.
Since the chain is finite, one extension serves for all of its terms; this file works over the
extended ring and does not model the extension itself.

## Main results

* `DVRFibreHypotheses.exists_saturation_chain`: **the chain extends to the family.**

## Tags

discrete valuation ring, saturation, filtration, Langton
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated

universe v₁ v₂ v₃ u₁ u₂ u₃

namespace CategoryTheory.Triangulated

variable {D : Type u₁} [Category.{v₁} D] [HasZeroObject D] [HasShift D ℤ] [Preadditive D]
  [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D] [IsTriangulated D]
  {Dκ : Type u₂} [Category.{v₂} Dκ] [HasZeroObject Dκ] [HasShift Dκ ℤ] [Preadditive Dκ]
  [∀ n : ℤ, (shiftFunctor Dκ n).Additive] [Pretriangulated Dκ] [IsTriangulated Dκ]
  {DK : Type u₃} [Category.{v₃} DK] [HasZeroObject DK] [HasShift DK ℤ] [Preadditive DK]
  [∀ n : ℤ, (shiftFunctor DK n).Additive] [Pretriangulated DK]

namespace DVRFibreHypotheses

variable (H : DVRFibreHypotheses D Dκ DK)

/-- **A chain of morphisms of the generic fibre extends to the family.** Let `E` be a family and
`X_N → ⋯ → X_1 → X_0` a chain over `K` with distinguished triangles `X_{n+1} → X_n → C_n`, with
`e₀ : E_K ≅ X_0`, such that each `X_{n+1}` and each cone `C_n` (`n < N`) is the generic fibre of a
family. Then there are families `Y_0, …, Y_N` with `Y_0 ≅ E`, maps `a_n : Y_{n+1} → Y_n` whose
cones are families, and isomorphisms `e_n : (Y_n)_K ≅ X_n` with `e_0 = e₀` on `E_K` and
`(a_n)_K ≫ e_n = e_{n+1} ≫ f_n`. -/
theorem exists_saturation_chain (N : ℕ) :
    ∀ {X : ℕ → DK} (f : ∀ n, X (n + 1) ⟶ X n) {C : ℕ → DK} (g : ∀ n, X n ⟶ C n)
      (h : ∀ n, C n ⟶ (X (n + 1))⟦(1 : ℤ)⟧),
      (∀ n < N, Triangle.mk (f n) (g n) (h n) ∈ distTriang DK) →
      (∀ n < N, ∃ A : D, H.PR A ∧ Nonempty (H.gen.obj A ≅ X (n + 1))) →
      (∀ n < N, ∃ B : D, H.PR B ∧ Nonempty (H.gen.obj B ≅ C n)) →
      ∀ {E : D}, H.PR E → ∀ e₀ : H.gen.obj E ≅ X 0,
      ∃ (Y : ℕ → D) (a : ∀ n, Y (n + 1) ⟶ Y n) (e : ∀ n, n ≤ N → (H.gen.obj (Y n) ≅ X n))
        (i : Y 0 ≅ E), H.gen.map i.hom ≫ e₀.hom = (e 0 (Nat.zero_le N)).hom ∧
        (∀ n ≤ N, H.PR (Y n)) ∧
        (∀ n (hn : n < N), H.gen.map (a n) ≫ (e n hn.le).hom = (e (n + 1) hn).hom ≫ f n) ∧
        (∀ n < N, ∃ (Q : D) (b : Y n ⟶ Q) (c : Q ⟶ (Y (n + 1))⟦(1 : ℤ)⟧),
          Triangle.mk (a n) b c ∈ distTriang D ∧ H.PR Q) := by
  induction N with
  | zero =>
    intro X f C g h _ _ _ E hE e₀
    refine ⟨fun _ => E, fun _ => 𝟙 E, fun n hn => ?_, Iso.refl E, ?_, ?_, ?_, ?_⟩
    · obtain rfl : n = 0 := Nat.le_zero.mp hn
      exact e₀
    · simp
    · intro n _; exact hE
    · intro n hn; omega
    · intro n hn; omega
  | succ N ih =>
    intro X f C g h hT hA hB E hE e₀
    -- the last triangle, with middle term `E_K`
    have hT₀ : Triangle.mk (f 0 ≫ e₀.inv) (e₀.hom ≫ g 0) (h 0) ∈ distTriang DK :=
      isomorphic_distinguished _ (hT 0 (Nat.succ_pos N)) _
        (Triangle.isoMk _ _ (Iso.refl _) e₀ (Iso.refl _) (by simp) (by simp) (by simp))
    obtain ⟨A, hAR, ⟨α⟩⟩ := hA 0 (Nat.succ_pos N)
    obtain ⟨B, hBR, ⟨β⟩⟩ := hB 0 (Nat.succ_pos N)
    obtain ⟨F, Q, a₀, b₀, c₀, ε, hT', hF, hQ, hε⟩ := exists_saturation (H := H) hE hT₀ hAR hBR α β
    have hcomm : H.gen.map a₀ ≫ e₀.hom = (Triangle.π₁.mapIso ε).hom ≫ f 0 := by
      have := ε.hom.comm₁
      rw [hε] at this
      dsimp at this
      simp only [Category.comp_id] at this
      simp [this]
      rfl
    -- the rest of the chain
    obtain ⟨Y', a', e', i', hi', hY', hcomm', hcone'⟩ :=
      ih (fun n => f (n + 1)) (fun n => g (n + 1)) (fun n => h (n + 1))
        (fun n hn => hT (n + 1) (by omega)) (fun n hn => hA (n + 1) (by omega))
        (fun n hn => hB (n + 1) (by omega)) hF (Triangle.π₁.mapIso ε)
    refine ⟨fun n => Nat.casesOn n E Y', fun n => Nat.casesOn n (i'.hom ≫ a₀) a',
      fun n hn => Nat.casesOn (motive := fun n => n ≤ N + 1 →
        (H.gen.obj (Nat.casesOn n E Y' : D) ≅ X n)) n (fun _ => e₀)
          (fun n hn => e' n (by omega)) hn, Iso.refl E, by simp, ?_, ?_, ?_⟩
    · rintro (_ | n) hn
      · exact hE
      · exact hY' n (by omega)
    · rintro (_ | n) hn
      · dsimp
        rw [Functor.map_comp, Category.assoc, hcomm]
        exact (reassoc_of% hi') (f 0)
      · exact hcomm' n (by omega)
    · rintro (_ | n) hn
      · refine ⟨Q, b₀, c₀ ≫ i'.inv⟦(1 : ℤ)⟧', ?_, hQ⟩
        refine isomorphic_distinguished _ hT' _ (Triangle.isoMk _ _ i' (Iso.refl _) (Iso.refl _)
          (by simp) (by simp) (by simp [← Functor.map_comp]))
      · exact hcone' n (by omega)

end DVRFibreHypotheses

end CategoryTheory.Triangulated
