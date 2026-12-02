/-
Copyright (c) 2026 Chris Dare. All rights reserved.
Released under the MIT license.
-/
import K3Twists.Analysis.Subadditive
import K3Twists.CategoryTheory.Triangulated.StabilityCondition.Mass.TwistCone

/-!
# The twist limit with an arbitrary centre, and several orthogonal centres

Let `A` be a spherical object of a 2-Calabi–Yau triangulated category and `T_A` its twist. For
an object `E` with no nonzero direct summand in the thick subcategory of `A` (a *probe*) and
`k ≥ 1`, the cone of the natural map `E → T_A^k E` is a sum `⨁_{i < h} Λ_k⟦d_i⟧` of
`h = dim Ext^*(A, E)` shifted copies of one object `Λ_k`, the `k`-cell object of `A`, built from
`k` shifted copies of `A` (`Λ_1 = A⟦1⟧`, with triangles `Λ_j → Λ_{j+k} → Λ_k⟦-j⟧`); the cone of
`T_A^{-k} E → E` is a sum of shifts of `Λ_k` as well. For a semistable centre this is
Bapat–Deopurkar–Licata (*Spherical objects and stability conditions on 2-CY quiver categories*,
arXiv:2011.07908, Lemma 4.11); for an arbitrary centre it has no published proof and no human
review. Mathlib has no twist functors, so these are the fields of `TwistConeHypotheses`, and no
semistability of `A` is assumed. Then, with `λ_k = m_σ(Λ_k)`:

* `TwistConeHypotheses.subadditive_mass_cell`, `TwistConeHypotheses.mass_cell_le`: `λ` is
  subadditive and `λ_k ≤ k m_σ(A)`;
* `TwistConeHypotheses.abs_mass_twist_sub_le`, `TwistConeHypotheses.abs_mass_twist_neg_sub_le`:
  `|m_σ(T_A^{±k} E) - h λ_k| ≤ m_σ(E)` for a probe `E` and `k ≥ 1`, at every `σ` satisfying
  Ikeda subadditivity (`abs_mass_sub_le_of_iso_biproduct_shift`);
* `TwistConeHypotheses.exists_tendsto_mass_twist`: **the twist limit**. If `λ_k ≥ s (k - w)` with
  `s > 0`, then `λ_k / k → c` for some `c ∈ [s, m_σ(A)]` (Fekete,
  `Subadditive.exists_tendsto_div_of_le`), and `m_σ(T_A^{±k} E)/k → c h(E)` for every probe;
* `TwistConeHypotheses.tendsto_profile_twist`, `TwistConeHypotheses.tendsto_ratio_mass_twist`:
  **the translated profiles converge**: `k⁻¹ m_σ(T_A^{±k} -) → c h` on any family of probes, and
  projectively `m_σ(T_A^{±k} E) / m_σ(T_A^{±k} G) → h(E) / h(G)`.

On probes `h` is the reduced Hom functional `h̄_A` of Bapat–Deopurkar–Licata. The lower bound on
`λ_k` is a hypothesis here; at every stability condition of a 2-Calabi–Yau category it follows
from the consecutive HN phases of the indecomposable object `Λ_k` and the support property
(`Mass/TwistLimitLowerBound.lean`).

For pairwise Ext-orthogonal spherical centres `A_i` and powers `k_i ≥ 1` the cone of
`E → ∏_i T_{A_i}^{k_i} E` is the biproduct over `i` of the single-centre cones, again with no
published proof and no human review; it is the field of `OrthogonalTwistConeHypotheses`. Then

* `OrthogonalTwistConeHypotheses.exists_mass_cone_eq`,
  `OrthogonalTwistConeHypotheses.abs_mass_twistProd_sub_le`: the cone has mass
  `∑_i h_i m_σ(Λ^{(i)}_{k_i})` and `|m_σ(∏ T_{A_i}^{k_i} E) - ∑_i h_i m_σ(Λ^{(i)}_{k_i})| ≤ m_σ(E)`;
* `OrthogonalTwistConeHypotheses.exists_mass_cone_eq_of_semistable`: when the cells of the centres
  have mass `k a_i` (semistable centres, whose cells are ladders, `Mass/TwistLadder.lean`), the cone
  has mass `∑_i k_i a_i h_i`.

## Real objects

Mathlib has no twist functors and no 2-Calabi–Yau category of a K3 surface, so neither structure
has an instance from real objects; those are the missing inputs.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated Filter Topology

universe u v u'

namespace CategoryTheory.Triangulated

variable {C : Type u} [Category.{v} C] [HasZeroObject C] [HasShift C ℤ]
  [Preadditive C] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] [IsTriangulated C]

/-- There is a distinguished triangle `X → Y → Z → X⟦1⟧`. -/
def HasDistTriangle (X Y Z : C) : Prop :=
  ∃ (f : X ⟶ Y) (g : Y ⟶ Z) (h : Z ⟶ X⟦(1 : ℤ)⟧), Triangle.mk f g h ∈ distTriang C

namespace PreStabilityCondition.WithClassMap

variable {Λ : Type u'} [AddCommGroup Λ] {v : K₀ C →+ Λ} (σ : WithClassMap C v)

omit [IsTriangulated C] in
theorem mass_le_of_hasDistTriangle (hσ : σ.MassSubadditive) {X Y Z : C}
    (h : HasDistTriangle X Y Z) : σ.mass Y ≤ σ.mass X + σ.mass Z := by
  obtain ⟨f, g, h, hT⟩ := h
  exact hσ _ hT

omit [IsTriangulated C] in
/-- `|m(X) - m(Z)| ≤ m(Y)` for a distinguished triangle `X → Y → Z → X⟦1⟧`, under Ikeda
subadditivity. -/
theorem abs_mass_sub_le_of_hasDistTriangle (hσ : σ.MassSubadditive) {X Y Z : C}
    (h : HasDistTriangle X Y Z) : |σ.mass X - σ.mass Z| ≤ σ.mass Y := by
  obtain ⟨f, g, h, hT⟩ := h
  have h₂ := hσ _ (rot_of_distTriang _ hT)
  have h₃ := hσ _ (inv_rot_of_distTriang _ hT)
  simp only [Triangle.mk_obj₁, Triangle.mk_obj₂, Triangle.mk_obj₃, Triangle.rotate_obj₁,
    Triangle.rotate_obj₂, Triangle.rotate_obj₃, Triangle.invRotate_obj₁, Triangle.invRotate_obj₂,
    Triangle.invRotate_obj₃, σ.mass_shift] at h₂ h₃
  rw [abs_sub_le_iff]
  constructor <;> linarith

omit [IsTriangulated C] in
/-- `|m(Y) - m(Z)| ≤ m(X)` for a distinguished triangle `X → Y → Z → X⟦1⟧`, under Ikeda
subadditivity. -/
theorem abs_mass_sub_le_of_hasDistTriangle' (hσ : σ.MassSubadditive) {X Y Z : C}
    (h : HasDistTriangle X Y Z) : |σ.mass Y - σ.mass Z| ≤ σ.mass X := by
  obtain ⟨f, g, h, hT⟩ := h
  exact σ.abs_mass_sub_le_of_triangle hσ hT

end PreStabilityCondition.WithClassMap

open PreStabilityCondition

/-- **The twist with an arbitrary spherical centre.** A spherical centre `A`, the powers `T_A^k`
of its twist on objects, the cell objects `Λ_k`, the count `h(E) = dim Ext^*(A, E)` and the
probes (objects with no nonzero direct summand in the thick subcategory of `A`), with the cone of
`E → T_A^{±k} E` as a sum of shifted copies of `Λ_k`. -/
structure TwistConeHypotheses where
  /-- The spherical centre `A`. -/
  centre : C
  /-- The power `T_A^k E`, `k ∈ ℤ`, of the twist. -/
  twist : ℤ → C → C
  /-- The `k`-cell object `Λ_k` of `A`. -/
  cell : ℕ → C
  /-- `h(E) = ∑_p dim Ext^p(A, E)`. -/
  hom : C → ℕ
  /-- The probes: the objects with no nonzero direct summand in the thick subcategory of `A`. -/
  IsProbe : C → Prop
  /-- `Λ_0 = 0`. -/
  isZero_cell_zero : IsZero (cell 0)
  /-- `Λ_1 = A⟦1⟧`. -/
  cellOneIso : cell 1 ≅ centre⟦(1 : ℤ)⟧
  /-- **The cells of `Λ_{j+k}`**: the first `j` cells form `Λ_j`, with quotient `Λ_k⟦-j⟧`, so
  `Λ_k` has a filtration by `A⟦1⟧, A, …, A⟦2 - k⟧`. For a semistable centre these are the cell
  objects of Bapat–Deopurkar–Licata (arXiv:2011.07908, Appendix B); for an arbitrary spherical
  centre, as objects of the thick subcategory of `A` with this filtration, **this statement has no
  published proof and no human review**. -/
  cell_add : ∀ j k : ℕ, 1 ≤ j → 1 ≤ k →
    HasDistTriangle (cell j) (cell (j + k)) ((cell k)⟦-(j : ℤ)⟧)
  /-- **The cone of a positive twist power, for an arbitrary spherical centre.** For a probe `E`
  and `k ≥ 1` the cone of the natural map `E → T_A^k E` is `⨁_{i < h(E)} Λ_k⟦d_i⟧`. Published for
  a semistable centre (Bapat–Deopurkar–Licata, arXiv:2011.07908, Lemma 4.11, under its two
  hypotheses on `E`: no shift of `A` as a summand and no endomorphisms of negative degree); for an
  arbitrary spherical centre **this statement has no published proof and no human review**. -/
  cone_pos : ∀ E, IsProbe E → ∀ k : ℕ, 1 ≤ k → ∃ (d : Fin (hom E) → ℤ) (Q : C),
    HasDistTriangle E (twist k E) Q ∧ Nonempty (Q ≅ ⨁ fun i => (cell k)⟦d i⟧)
  /-- **The cone of a negative twist power.** For a probe `E` and `k ≥ 1` the cone of the natural
  map `T_A^{-k} E → E` is a sum `⨁_{i < h(E)} Λ_k⟦d_i⟧`, the image of the positive cone under
  `T_A^{-k}` (`T_A^{-k} Λ_k ≅ Λ_k⟦k⟧`). For an arbitrary spherical centre **this statement has no
  published proof and no human review**. -/
  cone_neg : ∀ E, IsProbe E → ∀ k : ℕ, 1 ≤ k → ∃ (d : Fin (hom E) → ℤ) (Q : C),
    HasDistTriangle (twist (-k) E) E Q ∧ Nonempty (Q ≅ ⨁ fun i => (cell k)⟦d i⟧)

namespace TwistConeHypotheses

variable {Λ : Type u'} [AddCommGroup Λ] {v : K₀ C →+ Λ} {σ : WithClassMap C v}
  (H : TwistConeHypotheses (C := C)) (hσ : σ.MassSubadditive)
include hσ

omit [IsTriangulated C] in
/-- **The cell masses are subadditive**: `λ_{j+k} ≤ λ_j + λ_k`. -/
theorem subadditive_mass_cell : Subadditive fun k => σ.mass (H.cell k) := by
  intro j k
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · simp only [zero_add, le_add_iff_nonneg_left]; exact σ.mass_nonneg _
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp only [add_zero, le_add_iff_nonneg_right]; exact σ.mass_nonneg _
  have := σ.mass_le_of_hasDistTriangle hσ (H.cell_add j k hj hk)
  rwa [σ.mass_shift] at this

omit [IsTriangulated C] in
/-- `λ_k ≤ k m_σ(A)`. -/
theorem mass_cell_le (k : ℕ) : σ.mass (H.cell k) ≤ k * σ.mass H.centre := by
  induction k with
  | zero => simp [σ.mass_of_isZero H.isZero_cell_zero]
  | succ k ih =>
    have h1 : σ.mass (H.cell 1) = σ.mass H.centre := by rw [σ.mass_iso H.cellOneIso, σ.mass_shift]
    have := H.subadditive_mass_cell hσ k 1
    push_cast
    linarith

/-- **The twist estimate with an arbitrary centre**: `|m_σ(T_A^k E) - h(E) λ_k| ≤ m_σ(E)` for a
probe `E` and `k ≥ 1`. -/
theorem abs_mass_twist_sub_le {E : C} (hE : H.IsProbe E) {k : ℕ} (hk : 1 ≤ k) :
    |σ.mass (H.twist k E) - H.hom E * σ.mass (H.cell k)| ≤ σ.mass E := by
  obtain ⟨d, Q, hT, ⟨e⟩⟩ := H.cone_pos E hE k hk
  obtain ⟨f, g, h, hT⟩ := hT
  exact σ.abs_mass_sub_le_of_iso_biproduct_shift hσ d hT e

/-- `|m_σ(T_A^{-k} E) - h(E) λ_k| ≤ m_σ(E)` for a probe `E` and `k ≥ 1`. -/
theorem abs_mass_twist_neg_sub_le {E : C} (hE : H.IsProbe E) {k : ℕ} (hk : 1 ≤ k) :
    |σ.mass (H.twist (-k) E) - H.hom E * σ.mass (H.cell k)| ≤ σ.mass E := by
  obtain ⟨d, Q, hT, ⟨e⟩⟩ := H.cone_neg E hE k hk
  have hQ : σ.mass Q = H.hom E * σ.mass (H.cell k) := by
    rw [σ.mass_iso e, σ.mass_biproduct]
    simp only [σ.mass_shift, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [← hQ]
  exact σ.abs_mass_sub_le_of_hasDistTriangle hσ hT

omit hσ in
/-- If `|x_k - h λ_k| ≤ m` for `k ≥ 1` and `λ_k / k → c`, then `x_k / k → c h`. -/
theorem tendsto_div_of_abs_sub_le {x u : ℕ → ℝ} {h m c : ℝ}
    (hx : ∀ k : ℕ, 1 ≤ k → |x k - h * u k| ≤ m) (hu : Tendsto (fun k : ℕ => u k / k) atTop (𝓝 c)) :
    Tendsto (fun k : ℕ => x k / k) atTop (𝓝 (c * h)) := by
  have hdiff : Tendsto (fun k : ℕ => (x k - h * u k) / k) atTop (𝓝 0) := by
    refine squeeze_zero_norm' (eventually_atTop.2 ⟨1, fun k hk => ?_⟩)
      (tendsto_const_div_atTop_nhds_zero_nat m)
    have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
    rw [Real.norm_eq_abs, abs_div, abs_of_pos hk0]
    exact div_le_div_of_nonneg_right (hx k hk) hk0.le
  have := (hu.const_mul h).add hdiff
  rw [add_zero, mul_comm h c] at this
  refine this.congr' (eventually_atTop.2 ⟨1, fun k hk => ?_⟩)
  have hk0 : (k : ℝ) ≠ 0 := by positivity
  field_simp
  ring

/-- **The twist limit along a convergent cell sequence**: if `λ_k / k → c`, then
`m_σ(T_A^{±k} E) / k → c h(E)` for every probe `E`. -/
theorem tendsto_mass_twist {c : ℝ}
    (hc : Tendsto (fun k : ℕ => σ.mass (H.cell k) / k) atTop (𝓝 c)) {E : C} (hE : H.IsProbe E) :
    Tendsto (fun k : ℕ => σ.mass (H.twist k E) / k) atTop (𝓝 (c * H.hom E)) ∧
      Tendsto (fun k : ℕ => σ.mass (H.twist (-k) E) / k) atTop (𝓝 (c * H.hom E)) :=
  ⟨tendsto_div_of_abs_sub_le (fun _ hk => H.abs_mass_twist_sub_le hσ hE hk) hc,
    tendsto_div_of_abs_sub_le (fun _ hk => H.abs_mass_twist_neg_sub_le hσ hE hk) hc⟩

/-- **The twist limit with an arbitrary spherical centre.** If the cell masses grow at least
linearly, `λ_k ≥ s (k - w)`, then `λ_k / k → c` for some `c ∈ [s, m_σ(A)]`, and
`m_σ(T_A^{±k} E) / k → c h(E)` for every probe `E`. -/
theorem exists_tendsto_mass_twist {s w : ℝ} (hlow : ∀ k : ℕ, s * (k - w) ≤ σ.mass (H.cell k)) :
    ∃ c ∈ Set.Icc s (σ.mass H.centre),
      Tendsto (fun k : ℕ => σ.mass (H.cell k) / k) atTop (𝓝 c) ∧
      ∀ E, H.IsProbe E →
        Tendsto (fun k : ℕ => σ.mass (H.twist k E) / k) atTop (𝓝 (c * H.hom E)) ∧
          Tendsto (fun k : ℕ => σ.mass (H.twist (-k) E) / k) atTop (𝓝 (c * H.hom E)) := by
  obtain ⟨c, hcI, hc⟩ := (H.subadditive_mass_cell hσ).exists_tendsto_div_of_le hlow
    (H.mass_cell_le hσ)
  exact ⟨c, hcI, hc, fun E hE => H.tendsto_mass_twist hσ hc hE⟩

/-- **The translated profiles converge to the profile `h`.** On any family `obj : Obj → C` of
probes, `k⁻¹ m_σ(T_A^{±k} obj(-)) → c h(obj(-))` in the product topology. -/
theorem tendsto_profile_twist {c : ℝ}
    (hc : Tendsto (fun k : ℕ => σ.mass (H.cell k) / k) atTop (𝓝 c)) {Obj : Type*} (obj : Obj → C)
    (hobj : ∀ x, H.IsProbe (obj x)) :
    Tendsto (fun (k : ℕ) (x : Obj) => σ.mass (H.twist k (obj x)) / k) atTop
        (𝓝 fun x => c * H.hom (obj x)) ∧
      Tendsto (fun (k : ℕ) (x : Obj) => σ.mass (H.twist (-k) (obj x)) / k) atTop
        (𝓝 fun x => c * H.hom (obj x)) :=
  ⟨tendsto_pi_nhds.2 fun x => (H.tendsto_mass_twist hσ hc (hobj x)).1,
    tendsto_pi_nhds.2 fun x => (H.tendsto_mass_twist hσ hc (hobj x)).2⟩

/-- **Projective convergence**: for probes `E` and `G` with `h(G) ≠ 0` and a positive limit `c`,
`m_σ(T_A^{±k} E) / m_σ(T_A^{±k} G) → h(E) / h(G)`. -/
theorem tendsto_ratio_mass_twist {c : ℝ}
    (hc : Tendsto (fun k : ℕ => σ.mass (H.cell k) / k) atTop (𝓝 c)) (hc0 : 0 < c) {E G : C}
    (hE : H.IsProbe E) (hG : H.IsProbe G) (hG0 : H.hom G ≠ 0) :
    Tendsto (fun k : ℕ => σ.mass (H.twist k E) / σ.mass (H.twist k G)) atTop
        (𝓝 ((H.hom E : ℝ) / H.hom G)) ∧
      Tendsto (fun k : ℕ => σ.mass (H.twist (-k) E) / σ.mass (H.twist (-k) G)) atTop
        (𝓝 ((H.hom E : ℝ) / H.hom G)) := by
  have hden : c * (H.hom G : ℝ) ≠ 0 := mul_ne_zero hc0.ne' (by exact_mod_cast hG0)
  have key : ∀ x y : ℕ → ℝ, Tendsto (fun k : ℕ => x k / k) atTop (𝓝 (c * H.hom E)) →
      Tendsto (fun k : ℕ => y k / k) atTop (𝓝 (c * H.hom G)) →
      Tendsto (fun k : ℕ => x k / y k) atTop (𝓝 ((H.hom E : ℝ) / H.hom G)) := by
    intro x y hx hy
    have := hx.div hy hden
    rw [mul_div_mul_left _ _ hc0.ne'] at this
    refine this.congr' (eventually_atTop.2 ⟨1, fun k hk => ?_⟩)
    have hk0 : (k : ℝ) ≠ 0 := by positivity
    simp only [Pi.div_apply]
    rw [div_div_div_cancel_right₀ hk0]
  exact ⟨key _ _ (H.tendsto_mass_twist hσ hc hE).1 (H.tendsto_mass_twist hσ hc hG).1,
    key _ _ (H.tendsto_mass_twist hσ hc hE).2 (H.tendsto_mass_twist hσ hc hG).2⟩

end TwistConeHypotheses

/-- **Several pairwise orthogonal spherical centres.** Centres `A_i`, `i ∈ ι`, with
`Hom^*(A_i, A_j) = 0` for `i ≠ j`, their cell objects `Λ^{(i)}_k`, the counts
`h_i(E) = dim Ext^*(A_i, E)`, the probes (objects with no nonzero direct summand in any of the
thick subcategories of the `A_i`), and the products `∏_i T_{A_i}^{k_i}` of the twists on
objects. -/
structure OrthogonalTwistConeHypotheses (ι : Type*) [Fintype ι] where
  /-- The spherical centres `A_i`. -/
  centre : ι → C
  /-- The `k`-cell object `Λ^{(i)}_k` of `A_i`. -/
  cell : ι → ℕ → C
  /-- `h_i(E) = ∑_p dim Ext^p(A_i, E)`. -/
  hom : ι → C → ℕ
  /-- The probes. -/
  IsProbe : C → Prop
  /-- The product `∏_i T_{A_i}^{k_i} E` of the twist powers (the twists commute). -/
  twistProd : (ι → ℕ) → C → C
  /-- **The cone for several orthogonal centres.** For a probe `E` and powers `k_i ≥ 1`, the
  cone of the natural map `E → ∏_i T_{A_i}^{k_i} E` is `⨁_i ⨁_{j < h_i(E)} Λ^{(i)}_{k_i}⟦d_{ij}⟧`,
  by induction on the number of centres with the octahedral axiom, the connecting map vanishing
  by orthogonality. **This statement has no published proof and no human review.** -/
  cone : ∀ E, IsProbe E → ∀ k : ι → ℕ, (∀ i, 1 ≤ k i) →
    ∃ (d : (p : Σ i, Fin (hom i E)) → ℤ) (Q : C), HasDistTriangle E (twistProd k E) Q ∧
      Nonempty (Q ≅ ⨁ fun p : Σ i, Fin (hom i E) => (cell p.1 (k p.1))⟦d p⟧)

namespace OrthogonalTwistConeHypotheses

variable {Λ : Type u'} [AddCommGroup Λ] {v : K₀ C →+ Λ} {σ : WithClassMap C v}
  {ι : Type*} [Fintype ι] (H : OrthogonalTwistConeHypotheses (C := C) ι)

/-- **The mass of the cone for several centres**: the cone of `E → ∏_i T_{A_i}^{k_i} E` has mass
`∑_i h_i(E) m_σ(Λ^{(i)}_{k_i})`. -/
theorem exists_mass_cone_eq {E : C} (hE : H.IsProbe E) (k : ι → ℕ) (hk : ∀ i, 1 ≤ k i) :
    ∃ Q : C, HasDistTriangle E (H.twistProd k E) Q ∧
      σ.mass Q = ∑ i, H.hom i E * σ.mass (H.cell i (k i)) := by
  obtain ⟨d, Q, hT, ⟨e⟩⟩ := H.cone E hE k hk
  refine ⟨Q, hT, ?_⟩
  rw [σ.mass_iso e, σ.mass_biproduct, Fintype.sum_sigma]
  simp only [σ.mass_shift, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

/-- **The several-centre estimate**:
`|m_σ(∏_i T_{A_i}^{k_i} E) - ∑_i h_i(E) m_σ(Λ^{(i)}_{k_i})| ≤ m_σ(E)` for a probe `E`, under Ikeda
subadditivity and with no semistability of the centres. -/
theorem abs_mass_twistProd_sub_le (hσ : σ.MassSubadditive) {E : C} (hE : H.IsProbe E)
    (k : ι → ℕ) (hk : ∀ i, 1 ≤ k i) :
    |σ.mass (H.twistProd k E) - ∑ i, H.hom i E * σ.mass (H.cell i (k i))| ≤ σ.mass E := by
  obtain ⟨Q, hT, hQ⟩ := H.exists_mass_cone_eq (σ := σ) hE k hk
  rw [← hQ]
  exact σ.abs_mass_sub_le_of_hasDistTriangle' hσ hT

/-- **Several semistable centres.** If the cells of each centre have mass `m_σ(Λ^{(i)}_k) = k a_i`
(as for a centre semistable of mass `a_i`, whose cells are ladders), the cone of
`E → ∏_i T_{A_i}^{k_i} E` has mass `∑_i k_i a_i h_i(E)`. -/
theorem exists_mass_cone_eq_of_semistable {a : ι → ℝ}
    (hcell : ∀ i k, σ.mass (H.cell i k) = k * a i) {E : C} (hE : H.IsProbe E) (k : ι → ℕ)
    (hk : ∀ i, 1 ≤ k i) :
    ∃ Q : C, HasDistTriangle E (H.twistProd k E) Q ∧
      σ.mass Q = ∑ i, (k i : ℝ) * a i * H.hom i E := by
  obtain ⟨Q, hT, hQ⟩ := H.exists_mass_cone_eq (σ := σ) hE k hk
  refine ⟨Q, hT, ?_⟩
  rw [hQ]
  exact Finset.sum_congr rfl fun i _ => by rw [hcell]; ring

end OrthogonalTwistConeHypotheses

end CategoryTheory.Triangulated
