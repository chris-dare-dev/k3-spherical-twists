/-
Copyright (c) 2026 Chris Dare. All rights reserved.
Released under the MIT license.
-/
import K3Twists.Algebra.BigOperators.RealCornersGrid
import K3Twists.LinearAlgebra.Basis.VectorSpace
import K3Twists.CategoryTheory.Triangulated.StabilityCondition.Mass.RankZero

/-!
# The mass at every power of a spherical twist

Let `A` be a spherical object of mass `a = m_σ(A) > 0`, `F` an object with no nonzero summand in
the thick subcategory of `A`, `h = dim Hom^•(A, F)`, and `X_j = T_A^j F`. The twist triangles at
`X_j` are

  `B_j →f_j X_j → X_{j+1}` and `X_{j-1} → X_j →g_j B'_j`,

with `B_j = Hom^•(A, X_j) ⊗ A` and `B'_j = Hom^•(X_j, A)^∨ ⊗ A` sums of `h` shifts of `A`, so of
mass `h a` (Seidel–Thomas, *Braid group actions on derived categories of coherent sheaves*,
arXiv:math/0001043, Proposition 2.10). Their ranks are `r(f_j) = a (h - s_j)/2` and
`r(g_j) = a (h + s_{j-1})/2`, with `s_j = (m(X_{j+1}) - m(X_j))/a`
(`PreStabilityCondition.WithClassMap.rank_twist_triangle`). Suppose that

* the ranks are bounded by integers: `r(f_j) ≤ a d⁺_j` and `r(g_j) ≤ a d⁻_j` with
  `d⁺_j + d⁻_j ≤ h` (the *rank count*), and
* `|m(X_{i+j}) - |j| h a| ≤ m(X_i)` for all `i, j` (the twist estimate,
  `TwistConeHypotheses.abs_mass_twist_sub_le_of_string`).

Then (`PreStabilityCondition.WithClassMap.exists_mass_twist_eq_add_sum_abs`):

* `m(X_{j+1}) = m(X_j) + h a` and `m(X_{-j-1}) = m(X_{-j}) + h a` for every integer `j > m(F)/a`;
* `m(T_A^k F) = b + a ∑_{i<h} |k - ξ_i|` for all `k ∈ ℤ`, with `b ≥ 0` and `a ∑_i |ξ_i| ≤ m(F)`.

The rank count holds for the evaluation maps
(`PreStabilityCondition.WithClassMap.exists_bases_rank_count`): choose bases of the spaces
`Hom(A⟦n⟧, X_j)` and `Hom(X_j, S A⟦n⟧)` containing bases of the maps of rank zero
(`Submodule.exists_basis_card_filter_notMem_le`). The components of rank zero do not contribute
to the rank (`rank_biproduct_desc_le`, `rank_biproduct_lift_le`), and by the opposite-arrows
bound (`finrank_quotient_rankZero_add_le`) the remaining components number at most `h`. So when
the twist triangles are given for the evaluation maps of every choice of bases, the conclusions
hold without the rank count as a hypothesis
(`PreStabilityCondition.WithClassMap.exists_mass_twist_eq_add_sum_abs_of_bases`).
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated

universe w u v u'

namespace CategoryTheory.Triangulated

variable {C : Type u} [Category.{v} C] [HasZeroObject C] [HasShift C ℤ]
  [Preadditive C] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] [IsTriangulated C]

namespace PreStabilityCondition.WithClassMap

variable {Λ : Type u'} [AddCommGroup Λ] {v : K₀ C →+ Λ} (σ : WithClassMap C v)

omit [IsTriangulated C] in
/-- **The ranks of the twist triangles.** For distinguished triangles `B →f X → X'` and
`X'' → X →g B'` with `m(B) = m(B') = h a`: `2 r(f) = h a - (m(X') - m(X))` and
`2 r(g) = h a + (m(X) - m(X''))`. -/
theorem rank_twist_triangle {B X X' X'' B' : C} {f : B ⟶ X} {p : X ⟶ X'}
    {δ : X' ⟶ B⟦(1 : ℤ)⟧} (hf : Triangle.mk f p δ ∈ distTriang C) {i : X'' ⟶ X} {g : X ⟶ B'}
    {δ' : B' ⟶ X''⟦(1 : ℤ)⟧} (hg : Triangle.mk i g δ' ∈ distTriang C) :
    2 * σ.rank f = σ.mass B - (σ.mass X' - σ.mass X) ∧
      2 * σ.rank g = σ.mass B' + (σ.mass X - σ.mass X'') := by
  have hg' : Triangle.mk g δ' (-i⟦(1 : ℤ)⟧') ∈ distTriang C := rot_of_distTriang _ hg
  rw [σ.rank_mk hf, σ.rank_mk hg', σ.mass_shift]
  constructor <;> ring

/-- **The mass at every power of a twist.** Let `X : ℤ → C` (the powers `T_A^j F`) and
`a = m(A) > 0`, with distinguished triangles `B_j →f_j X_j → X_{j+1}` and
`X_{j-1} → X_j →g_j B'_j` whose terms `B_j`, `B'_j` have mass `h a`. Suppose the rank count
`r(f_j) ≤ a d⁺`, `r(g_j) ≤ a d⁻` with `d⁺ + d⁻ ≤ h`, and the twist estimate
`|m(X_{i+j}) - |j| h a| ≤ m(X_i)`. Then the mass grows by exactly `h a` per twist beyond
`±m(X_0)/a`, and `m(X_k) = b + a ∑_{i<h} |k - ξ_i|` with `b ≥ 0` and `a ∑_i |ξ_i| ≤ m(X_0)`. -/
theorem exists_mass_twist_eq_add_sum_abs {A : C} (ha : 0 < σ.mass A) (h : ℕ) (X B B' : ℤ → C)
    (hB : ∀ j, σ.mass (B j) = h * σ.mass A) (hB' : ∀ j, σ.mass (B' j) = h * σ.mass A)
    (f : ∀ j, B j ⟶ X j)
    (hf : ∀ j, ∃ (p : X j ⟶ X (j + 1)) (δ : X (j + 1) ⟶ (B j)⟦(1 : ℤ)⟧),
      Triangle.mk (f j) p δ ∈ distTriang C)
    (g : ∀ j, X j ⟶ B' j)
    (hg : ∀ j, ∃ (i : X (j - 1) ⟶ X j) (δ : B' j ⟶ (X (j - 1))⟦(1 : ℤ)⟧),
      Triangle.mk i (g j) δ ∈ distTriang C)
    (hcount : ∀ j, ∃ d₁ d₂ : ℕ, d₁ + d₂ ≤ h ∧ σ.rank (f j) ≤ d₁ * σ.mass A ∧
      σ.rank (g j) ≤ d₂ * σ.mass A)
    (hest : ∀ i j : ℤ, |σ.mass (X (i + j)) - |(j : ℝ)| * h * σ.mass A| ≤ σ.mass (X i)) :
    (∀ j : ℕ, σ.mass (X 0) / σ.mass A < j → σ.mass (X (j + 1)) = σ.mass (X j) + h * σ.mass A) ∧
      (∀ j : ℕ, σ.mass (X 0) / σ.mass A < j →
        σ.mass (X (-j - 1)) = σ.mass (X (-j)) + h * σ.mass A) ∧
      ∃ (ξ : ℕ → ℝ) (b : ℝ), 0 ≤ b ∧
        (∀ k : ℤ, σ.mass (X k) = b + σ.mass A * ∑ i ∈ Finset.range h, |(k : ℝ) - ξ i|) ∧
        σ.mass A * ∑ i ∈ Finset.range h, |ξ i| ≤ σ.mass (X 0) := by
  set a := σ.mass A
  have hranks : ∀ j, 2 * σ.rank (f j) = h * a - (σ.mass (X (j + 1)) - σ.mass (X j)) ∧
      2 * σ.rank (g j) = h * a + (σ.mass (X j) - σ.mass (X (j - 1))) := by
    intro j
    obtain ⟨p, δ, h₁⟩ := hf j
    obtain ⟨i, δ', h₂⟩ := hg j
    have := σ.rank_twist_triangle h₁ h₂
    rwa [hB j, hB' j] at this
  refine RealCorners.exists_eq_add_sum_abs_of_grid (fun k => σ.mass (X k)) ha h ?_ ?_ hest
  · intro j
    obtain ⟨d₁, d₂, hd, h₁, h₂⟩ := hcount j
    obtain ⟨e₁, -⟩ := hranks j
    obtain ⟨-, e₂⟩ := hranks j
    refine ⟨h - d₁, ?_, ?_⟩
    · have : (d₂ : ℝ) ≤ h - d₁ := by
        have : d₂ ≤ h - d₁ := by omega
        exact_mod_cast (Nat.cast_le.2 this).trans_eq (Nat.cast_sub (by omega))
      push_cast
      nlinarith
    · push_cast
      nlinarith
  · intro j
    obtain ⟨e₁, -⟩ := hranks j
    obtain ⟨-, e₂⟩ := hranks (j + 1)
    simp only [add_sub_cancel_right] at e₂
    have r₁ := σ.rank_nonneg (f j)
    have r₂ := σ.rank_nonneg (g (j + 1))
    rw [abs_le]
    constructor <;> linarith

/-! ### The rank count from bases -/

section Bases

open SerreFunctor Module

variable {k : Type w} [Field k] [Linear k C] (D : SerreFunctorData k C)

omit [IsTriangulated C] in
private lemma sum_filter_sigma_mass {κ : Type*} [Fintype κ] {n : κ → ℕ} {P : κ → C} {a : ℝ}
    (hP : ∀ c, σ.mass (P c) = a) (q : (Σ c, Fin (n c)) → Prop) [DecidablePred q] :
    ∑ x with q x, σ.mass (P x.1) =
      ((∑ c, (Finset.univ.filter fun i ↦ q ⟨c, i⟩).card : ℕ) : ℝ) * a := by
  rw [Finset.sum_filter, Fintype.sum_sigma]
  push_cast
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  rw [Finset.card_filter]
  push_cast
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  split_ifs <;> simp [hP]

/-- **The rank count from bases.** Let `S` be a full and faithful Serre functor raising phases by
two, `U_c` (`c ∈ κ`) finitely many objects of mass `a` with `S U_c` of mass `a`, and `V` an
object. There are bases `b_c` of `U_c ⟶ V` and `b'_c` of `V ⟶ S U_c` such that the evaluation
map `⨁_{c,i} U_c ⟶ V` (with components `b_c i`) and the coevaluation map
`V ⟶ ⨁_{c,i} S U_c` (with components `b'_c i`) have ranks at most `d₁ a` and `d₂ a`, with
`d₁ + d₂ ≤ ∑_c dim (U_c ⟶ V)`. Take bases containing bases of the maps of rank zero: those
components do not count (`rank_biproduct_desc_le`, `rank_biproduct_lift_le`), and the
remaining ones number at most the codimensions of the maps of rank zero, which add up to at most
`dim (U_c ⟶ V)` (`finrank_quotient_rankZero_add_le`). -/
theorem exists_bases_rank_count [HomFinite k C] [D.S.Full] [D.S.Faithful]
    (hS : ∀ (t : ℝ) (X : C), σ.slicing.geProp C t X → σ.slicing.geProp C (t + 2) (D.S.obj X))
    {κ : Type*} [Fintype κ] (U : κ → C) (V : C) {a : ℝ} (hU : ∀ c, σ.mass (U c) = a)
    (hSU : ∀ c, σ.mass (D.S.obj (U c)) = a) :
    ∃ (b : ∀ c, Basis (Fin (finrank k (U c ⟶ V))) k (U c ⟶ V))
      (b' : ∀ c, Basis (Fin (finrank k (V ⟶ D.S.obj (U c)))) k (V ⟶ D.S.obj (U c)))
      (d₁ d₂ : ℕ), d₁ + d₂ ≤ ∑ c, finrank k (U c ⟶ V) ∧
      σ.rank (biproduct.desc (f := fun x : Σ c, Fin (finrank k (U c ⟶ V)) ↦ U x.1)
        fun x ↦ b x.1 x.2) ≤ d₁ * a ∧
      σ.rank (biproduct.lift (f := fun x : Σ c, Fin (finrank k (V ⟶ D.S.obj (U c))) ↦
        D.S.obj (U x.1)) fun x ↦ b' x.1 x.2) ≤ d₂ * a := by
  classical
  choose b hb using fun c ↦ (σ.rankZero k (U c) V).exists_basis_card_filter_notMem_le
  choose b' hb' using fun c ↦
    (σ.rankZero k V (D.S.obj (U c))).exists_basis_card_filter_notMem_le
  refine ⟨b, b', ∑ c, (Finset.univ.filter fun i ↦ b c i ∉ σ.rankZero k (U c) V).card,
    ∑ c, (Finset.univ.filter fun i ↦ b' c i ∉ σ.rankZero k V (D.S.obj (U c))).card,
    ?_, ?_, ?_⟩
  · rw [← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun c _ ↦ (add_le_add (hb c) (hb' c)).trans
      (σ.finrank_quotient_rankZero_add_le D hS (U c) V)
  · refine (σ.rank_biproduct_desc_le (P := fun x : Σ c, Fin (finrank k (U c ⟶ V)) ↦ U x.1)
      (fun x ↦ b x.1 x.2) (fun x ↦ b x.1 x.2 ∈ σ.rankZero k (U x.1) V)
      fun x hx ↦ (σ.mem_rankZero (R := k)).1 hx).trans_eq ?_
    exact σ.sum_filter_sigma_mass hU _
  · refine (σ.rank_biproduct_lift_le
      (P := fun x : Σ c, Fin (finrank k (V ⟶ D.S.obj (U c))) ↦ D.S.obj (U x.1))
      (fun x ↦ b' x.1 x.2) (fun x ↦ b' x.1 x.2 ∈ σ.rankZero k V (D.S.obj (U x.1)))
      fun x hx ↦ (σ.mem_rankZero (R := k)).1 hx).trans_eq ?_
    exact σ.sum_filter_sigma_mass hSU _

/-- **The mass at every power of a twist, from bases.** As
`exists_mass_twist_eq_add_sum_abs`, with the rank count proved rather than assumed. Let `S` be
a full and faithful Serre functor raising phases by two, and `U_c` (`c ∈ κ`) finitely many
objects (the shifts `A⟦n⟧` with `Hom(A⟦n⟧, X_j) ≠ 0`) of mass `a = m(A) > 0`, with `S U_c` of
mass `a`, and `h = ∑_c dim (U_c ⟶ X_j)` for every `j`. Suppose that for every choice of bases
the evaluation map `⨁_{c,i} U_c ⟶ X_j` is the first map of a distinguished triangle with third
vertex `X_{j+1}`, and the coevaluation map `X_j ⟶ ⨁_{c,i} S U_c` is the second map of a
distinguished triangle with first vertex `X_{j-1}` (the twist triangles; the evaluation maps
for two bases differ by an automorphism of their source), and the twist estimate. Then the
conclusions of `exists_mass_twist_eq_add_sum_abs` hold. -/
theorem exists_mass_twist_eq_add_sum_abs_of_bases [HomFinite k C] [D.S.Full] [D.S.Faithful]
    (hS : ∀ (t : ℝ) (X : C), σ.slicing.geProp C t X → σ.slicing.geProp C (t + 2) (D.S.obj X))
    {κ : Type*} [Fintype κ] (U : κ → C) {A : C} (ha : 0 < σ.mass A)
    (hU : ∀ c, σ.mass (U c) = σ.mass A) (hSU : ∀ c, σ.mass (D.S.obj (U c)) = σ.mass A)
    (h : ℕ) (X : ℤ → C) (hh : ∀ j, ∑ c, finrank k (U c ⟶ X j) = h)
    (hf : ∀ j (b : ∀ c, Basis (Fin (finrank k (U c ⟶ X j))) k (U c ⟶ X j)),
      ∃ (p : X j ⟶ X (j + 1))
        (δ : X (j + 1) ⟶ (⨁ fun x : Σ c, Fin (finrank k (U c ⟶ X j)) ↦ U x.1)⟦(1 : ℤ)⟧),
        Triangle.mk (biproduct.desc fun x : Σ c, Fin (finrank k (U c ⟶ X j)) ↦ b x.1 x.2) p δ
          ∈ distTriang C)
    (hg : ∀ j (b : ∀ c, Basis (Fin (finrank k (X j ⟶ D.S.obj (U c)))) k
        (X j ⟶ D.S.obj (U c))),
      ∃ (i : X (j - 1) ⟶ X j)
        (δ : (⨁ fun x : Σ c, Fin (finrank k (X j ⟶ D.S.obj (U c))) ↦ D.S.obj (U x.1)) ⟶
          (X (j - 1))⟦(1 : ℤ)⟧),
        Triangle.mk i
          (biproduct.lift fun x : Σ c, Fin (finrank k (X j ⟶ D.S.obj (U c))) ↦ b x.1 x.2) δ
          ∈ distTriang C)
    (hest : ∀ i j : ℤ, |σ.mass (X (i + j)) - |(j : ℝ)| * h * σ.mass A| ≤ σ.mass (X i)) :
    (∀ j : ℕ, σ.mass (X 0) / σ.mass A < j → σ.mass (X (j + 1)) = σ.mass (X j) + h * σ.mass A) ∧
      (∀ j : ℕ, σ.mass (X 0) / σ.mass A < j →
        σ.mass (X (-j - 1)) = σ.mass (X (-j)) + h * σ.mass A) ∧
      ∃ (ξ : ℕ → ℝ) (b : ℝ), 0 ≤ b ∧
        (∀ k : ℤ, σ.mass (X k) = b + σ.mass A * ∑ i ∈ Finset.range h, |(k : ℝ) - ξ i|) ∧
        σ.mass A * ∑ i ∈ Finset.range h, |ξ i| ≤ σ.mass (X 0) := by
  choose b b' d₁ d₂ hd h₁ h₂ using fun j ↦ σ.exists_bases_rank_count D hS U (X j) hU hSU
  have hmass : ∀ (j : ℤ) (P : κ → C) (n : κ → ℕ), (∀ c, σ.mass (P c) = σ.mass A) →
      ∑ c, n c = h → σ.mass (⨁ fun x : Σ c, Fin (n c) ↦ P x.1) = h * σ.mass A := by
    intro j P n hP hn
    rw [σ.mass_biproduct, Fintype.sum_sigma, ← hn]
    push_cast
    rw [Finset.sum_mul]
    simp [hP]
  refine σ.exists_mass_twist_eq_add_sum_abs ha h X
    (fun j ↦ ⨁ fun x : Σ c, Fin (finrank k (U c ⟶ X j)) ↦ U x.1)
    (fun j ↦ ⨁ fun x : Σ c, Fin (finrank k (X j ⟶ D.S.obj (U c))) ↦ D.S.obj (U x.1))
    (fun j ↦ hmass j _ _ hU (hh j))
    (fun j ↦ hmass j _ _ hSU ((Finset.sum_congr rfl fun c _ ↦
      (D.finrank_hom_eq (U c) (X j)).symm).trans (hh j)))
    (fun j ↦ biproduct.desc fun x ↦ b j x.1 x.2) (fun j ↦ hf j (b j))
    (fun j ↦ biproduct.lift fun x ↦ b' j x.1 x.2) (fun j ↦ hg j (b' j))
    (fun j ↦ ⟨d₁ j, d₂ j, (hd j).trans (hh j).le, h₁ j, h₂ j⟩) hest

end Bases

end PreStabilityCondition.WithClassMap

end CategoryTheory.Triangulated
