/-
Copyright (c) 2026 Chris Dare. All rights reserved.
Released under the MIT license.
-/
import K3Twists.CategoryTheory.Triangulated.StabilityCondition.Mass.CutLoss
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# The truncation inequality for two slicings

Let `P` be a slicing of a triangulated category and `W : K₀(C) → ℂ` an additive function taking
every `P`-semistable object of phase `φ` to a **nonnegative** multiple of `e^{iπφ}`
(`Slicing.IsLaxCharge`). Zero multiples are allowed, so `(P, W)` may be a lax prestability
condition: the slicing of a limit of stability conditions together with its limiting charge, on
which some nonzero objects are massless. For an object `x` with `P`-HN factors `F_i` of phases
`φ_i` write `w_i = W(F_i)`, so that `m_P(x) = Σ_i ‖w_i‖`, `W(x^P_{>b}) = Σ_{φ_i > b} w_i` and
`m_P(x^P_{(b-e, b+e]}) = Σ_{b - e < φ_i ≤ b + e} ‖w_i‖`.

Let `Q` be a second slicing whose intrinsic phases differ from those of `P` by less than `e` on
every nonzero object (`Slicing.PhaseClose`; this holds when Bridgeland's distance of the two
slicings is less than `e`, Bridgeland, *Stability conditions on triangulated categories*,
arXiv:math/0212237, §6). Then, for `0 ≤ e < 1/2`:

* `Slicing.norm_charge_sub_sum_ite_le`: **the truncation inequality.** For the `Q`-truncation
  `A = x^Q_{>b}` at any cut `b`,

    `‖W(x^Q_{>b}) - W(x^P_{>b})‖ ≤ (1 + sec πe) m_P(x^P_{(b-e, b+e]})`.

  The proof cuts `A` at `b + e` and `x^Q_{≤b}` at `b - e` for `P`. One octahedron identifies the
  part of `A` above `b + e` with `x^P_{>b+e}`, another the part of `x^Q_{≤b}` at most `b - e` with
  `x^P_{≤b-e}`, so the two remaining pieces `J` and `K`, both with `P`-phases in `(b - e, b + e]`,
  have `W(J) + W(K) = W(x^P_{(b-e, b+e]})`. Projection to the ray of phase `b` gives
  `cos(πe) m_P(J) ≤ Re(e^{-iπb} W(J)) ≤ Re(e^{-iπb} W(J + K)) ≤ m_P(x^P_{(b-e, b+e]})`, the middle
  step because the projection of `W(K)` is nonnegative; this is where zero charges are harmless.
* `Slicing.abs_re_sum_sub_sum_norm_le`: **the rotated sum over the `Q`-HN factors.** For the
  `Q`-HN factors `G_j` of `x`, of phases `ψ_j`,

    `|Re Σ_j e^{-iπψ_j} W(G_j) - m_P(x)| ≤ 2πe (1 + sec πe) m_P(x)`.

  For a step function `T(b) = Σ_{ψ_j > b} w_j` one has
  `Σ_j e^{-iπψ_j} w_j = e^{-iπa} T(a) - iπ ∫_a^c e^{-iπb} T(b) db` for `a` below and `c` above all
  the jumps (`sum_phaseRotation_mul_eq`). Both slicings have the same total charge `W(x)`, and
  `Re Σ_i e^{-iπφ_i} w_i = m_P(x)` for `P` itself, so the difference is `π` times the integral of
  the truncation inequality over the cuts; every `P`-phase lies in the sliding window for cuts
  of total length `2e`.

The constant `1/2` is what the proof needs (`cos πe > 0`); the applications use `e < 1/8`.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated MeasureTheory Set
open scoped Interval

universe u v

/-! ### Integrals of step functions -/

namespace intervalIntegral

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

omit [NormedSpace ℝ E] in
/-- A continuous function cut off above `s` is interval integrable. -/
theorem intervalIntegrable_ite_lt [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {f : ℝ → E} (hf : Continuous f) (s a c : ℝ) :
    IntervalIntegrable (fun b => if b < s then f b else 0) volume a c := by
  refine IntervalIntegrable.mono_fun' (g := fun b => ‖f b‖) (hf.norm.intervalIntegrable a c)
    ((Measurable.ite measurableSet_Iio hf.measurable measurable_const).aestronglyMeasurable)
    (Filter.Eventually.of_forall fun b => ?_)
  by_cases h : b < s
  · simp [h]
  · simp [h]

/-- `∫_a^c [b < s] f(b) db = ∫_a^s f(b) db` for `a ≤ s ≤ c`. -/
theorem integral_ite_lt {f : ℝ → E} {s a c : ℝ} (has : a ≤ s) (hsc : s ≤ c) :
    ∫ b in a..c, (if b < s then f b else 0) = ∫ b in a..s, f b := by
  rw [← intervalIntegral.integral_indicator (f := f) (μ := volume) ⟨has, hsc⟩]
  refine intervalIntegral.integral_congr_ae ?_
  filter_upwards [Measure.ae_ne volume s] with b hb _
  by_cases h : b < s
  · simp [h, h.le]
  · have : ¬b ≤ s := fun h' => h (lt_of_le_of_ne h' hb)
    simp [h, this]

omit [NormedSpace ℝ E] in
/-- A finite sum of interval integrable functions is interval integrable. -/
theorem intervalIntegrable_fun_sum {ι : Type*} [Fintype ι] {f : ι → ℝ → E} {a c : ℝ}
    (h : ∀ i, IntervalIntegrable (f i) volume a c) :
    IntervalIntegrable (fun b => ∑ i, f i b) volume a c := by
  have := IntervalIntegrable.sum Finset.univ fun i _ => h i
  convert this using 1
  funext b
  simp [Finset.sum_apply]

/-- **The sliding window.** For points `s_i` and weights `c_i`, the function counting `c_i` when
`s_i ∈ (b - e, b + e]` is interval integrable, and its integral over an interval containing every
`[s_i - e, s_i + e]` is `2e Σ_i c_i`. -/
theorem integral_window {n : ℕ} (s c : Fin n → ℝ) {e R : ℝ} (he : 0 ≤ e)
    (h₁ : ∀ i, -R ≤ s i - e) (h₂ : ∀ i, s i + e ≤ R) :
    IntervalIntegrable (fun b => ∑ i, if b - e < s i ∧ s i ≤ b + e then c i else 0) volume
        (-R) R ∧
      ∫ b in -R..R, (∑ i, if b - e < s i ∧ s i ≤ b + e then c i else 0) = 2 * e * ∑ i, c i := by
  have hfun : (fun b => ∑ i, if b - e < s i ∧ s i ≤ b + e then c i else 0) =
      fun b => ∑ i, ((if b < s i + e then c i else 0) - (if b < s i - e then c i else 0)) := by
    funext b
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases h1 : b < s i + e <;> by_cases h2 : b < s i - e
    · simp [h1, h2, show ¬ s i ≤ b + e by linarith]
    · simp [h1, h2, show b - e < s i by linarith, show s i ≤ b + e by linarith]
    · exact absurd (by linarith : b < s i + e) h1
    · simp [h1, h2, show ¬ b - e < s i by linarith]
  have hint : ∀ (x t : ℝ), IntervalIntegrable (fun b : ℝ => if b < t then x else 0) volume
      (-R) R := fun x t => intervalIntegrable_ite_lt continuous_const t _ _
  have hint' : ∀ i, IntervalIntegrable (fun b : ℝ => (if b < s i + e then c i else 0) -
      (if b < s i - e then c i else 0)) volume (-R) R := fun i => (hint _ _).sub (hint _ _)
  refine ⟨hfun ▸ intervalIntegrable_fun_sum hint', ?_⟩
  rw [hfun, intervalIntegral.integral_finsetSum fun i _ => hint' i, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [intervalIntegral.integral_sub (hint _ _) (hint _ _),
    integral_ite_lt (f := fun _ => c i) (by linarith [h₁ i]) (h₂ i),
    integral_ite_lt (f := fun _ => c i) (h₁ i) (by linarith [h₂ i]),
    intervalIntegral.integral_const, intervalIntegral.integral_const, smul_eq_mul, smul_eq_mul]
  ring

end intervalIntegral

namespace CategoryTheory.Triangulated

/-! ### Rotation to a phase -/

/-- The rotation `e^{-iπb}`, which takes the ray of phase `b` to the positive real axis. -/
def phaseRotation (b : ℝ) : ℂ :=
  Complex.exp (-(Real.pi * Complex.I) * b)

theorem norm_phaseRotation (b : ℝ) : ‖phaseRotation b‖ = 1 := by
  rw [phaseRotation, Complex.norm_exp]
  simp

/-- `Re(e^{-iπb} m e^{iπφ}) = m cos π(φ - b)`. -/
theorem re_phaseRotation_mul (b m φ : ℝ) :
    (phaseRotation b * ((m : ℂ) * Complex.exp ((Real.pi * φ : ℝ) * Complex.I))).re =
      m * Real.cos (Real.pi * (φ - b)) := by
  have e : phaseRotation b * ((m : ℂ) * Complex.exp ((Real.pi * φ : ℝ) * Complex.I)) =
      (m : ℂ) * Complex.exp (((Real.pi * (φ - b) : ℝ) : ℂ) * Complex.I) := by
    rw [phaseRotation, mul_left_comm, ← Complex.exp_add]
    congr 2
    push_cast
    ring
  rw [e, Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re]

theorem continuous_phaseRotation : Continuous phaseRotation := by
  unfold phaseRotation
  fun_prop

/-- `∫_a^s e^{-iπb} db = (e^{-iπs} - e^{-iπa}) / (-iπ)`. -/
theorem integral_phaseRotation (a s : ℝ) :
    ∫ b in a..s, phaseRotation b =
      (phaseRotation s - phaseRotation a) / (-(Real.pi * Complex.I)) := by
  have h : -(Real.pi * Complex.I) ≠ 0 := by
    simp [Real.pi_ne_zero, Complex.I_ne_zero]
  simpa only [phaseRotation] using integral_exp_mul_complex (a := a) (b := s) h

/-- **Summation by parts for a step function.** For jumps `w_j` at `ψ_j ∈ [a, c]`,
`Σ_j e^{-iπψ_j} w_j = e^{-iπa} Σ_j w_j - iπ ∫_a^c e^{-iπb} Σ_{ψ_j > b} w_j db`. -/
theorem sum_phaseRotation_mul_eq {n : ℕ} (ψ : Fin n → ℝ) (w : Fin n → ℂ) {a c : ℝ}
    (ha : ∀ j, a ≤ ψ j) (hc : ∀ j, ψ j ≤ c) :
    ∑ j, phaseRotation (ψ j) * w j = phaseRotation a * ∑ j, w j +
      -(Real.pi * Complex.I) *
        ∫ b in a..c, ∑ j, (if b < ψ j then phaseRotation b * w j else 0) := by
  have hint : ∀ j ∈ (Finset.univ : Finset (Fin n)), IntervalIntegrable
      (fun b => if b < ψ j then phaseRotation b * w j else 0) volume a c := fun j _ =>
    intervalIntegral.intervalIntegrable_ite_lt (continuous_phaseRotation.mul continuous_const) _ _ _
  rw [intervalIntegral.integral_finsetSum hint]
  have hπ : -(Real.pi * Complex.I) ≠ 0 := by
    simp [Real.pi_ne_zero, Complex.I_ne_zero]
  have hj : ∀ j, ∫ b in a..c, (if b < ψ j then phaseRotation b * w j else 0) =
      (phaseRotation (ψ j) - phaseRotation a) / (-(Real.pi * Complex.I)) * w j := fun j => by
    rw [intervalIntegral.integral_ite_lt (ha j) (hc j), intervalIntegral.integral_mul_const,
      integral_phaseRotation]
  simp only [hj, Finset.mul_sum]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  field_simp
  ring

/-! ### Lax charges -/

variable {C : Type u} [Category.{v} C] [HasZeroObject C] [HasShift C ℤ]
  [Preadditive C] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]

namespace Slicing

/-- `W` is a **lax charge** for the slicing `s`: every semistable object of phase `φ` has charge a
nonnegative multiple of `e^{iπφ}`. Zero charges are allowed on nonzero objects. -/
def IsLaxCharge (s : Slicing C) (W : K₀ C →+ ℂ) : Prop :=
  ∀ φ E, s.P φ E → ∃ m : ℝ, 0 ≤ m ∧
    W (K₀.of C E) = (m : ℂ) * Complex.exp ((Real.pi * φ : ℝ) * Complex.I)

/-- The charge of an object is the sum of the charges of the factors of any HN filtration. -/
theorem charge_eq_sum (s : Slicing C) (W : K₀ C →+ ℂ) {E : C} (F : HNFiltration C s.P E) :
    W (K₀.of C E) = ∑ i, W (K₀.of C (F.factor i)) := by
  rw [K₀.of_postnikovTower_eq_sum C F.toPostnikovTower, map_sum]

/-- `‖W(E)‖ ≤ Σ_i ‖W(F_i)‖`. -/
theorem norm_charge_le_sum (s : Slicing C) (W : K₀ C →+ ℂ) {E : C} (F : HNFiltration C s.P E) :
    ‖W (K₀.of C E)‖ ≤ ∑ i, ‖W (K₀.of C (F.factor i))‖ := by
  rw [s.charge_eq_sum W F]
  exact norm_sum_le _ _

/-- **Sector projection.** If all the HN phases of `E` lie within `e ≤ 1` of `b`, the projection
of `W(E)` to the ray of phase `b` is at least `cos(πe)` times the mass `Σ_i ‖W(F_i)‖`. -/
theorem cos_mul_sum_norm_le_re {s : Slicing C} {W : K₀ C →+ ℂ} (hW : s.IsLaxCharge W) {e b : ℝ}
    (he : e ≤ 1) {E : C} (F : HNFiltration C s.P E) (hF : ∀ i, |F.φ i - b| ≤ e) :
    Real.cos (Real.pi * e) * ∑ i, ‖W (K₀.of C (F.factor i))‖ ≤
      (phaseRotation b * W (K₀.of C E)).re := by
  rw [s.charge_eq_sum W F, Finset.mul_sum, Finset.mul_sum, Complex.re_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  obtain ⟨m, hm, hWi⟩ := hW _ _ (F.semistable i)
  rw [hWi, re_phaseRotation_mul, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one,
    Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hm, mul_comm]
  refine mul_le_mul_of_nonneg_left ?_ hm
  rw [← Real.cos_abs (Real.pi * (F.φ i - b)), abs_mul, abs_of_pos Real.pi_pos]
  exact Real.cos_le_cos_of_nonneg_of_le_pi (by positivity)
    (by nlinarith [Real.pi_pos]) (mul_le_mul_of_nonneg_left (hF i) Real.pi_pos.le)

/-- On `P` itself the rotated sum is the mass: `Re Σ_i e^{-iπφ_i} W(F_i) = Σ_i ‖W(F_i)‖`. -/
theorem re_sum_phaseRotation_eq {s : Slicing C} {W : K₀ C →+ ℂ} (hW : s.IsLaxCharge W) {E : C}
    (F : HNFiltration C s.P E) :
    (∑ i, phaseRotation (F.φ i) * W (K₀.of C (F.factor i))).re =
      ∑ i, ‖W (K₀.of C (F.factor i))‖ := by
  rw [Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  obtain ⟨m, hm, hWi⟩ := hW _ _ (F.semistable i)
  rw [hWi, re_phaseRotation_mul, sub_self, mul_zero, Real.cos_zero, mul_one, norm_mul,
    Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg hm]

/-- An object with all its phases in `(a, c]` has an HN filtration with all phases there. -/
theorem exists_hn_of_gtProp_leProp (s : Slicing C) {a c : ℝ} {E : C} (h₁ : s.gtProp C a E)
    (h₂ : s.leProp C c E) : ∃ F : HNFiltration C s.P E, ∀ i, a < F.φ i ∧ F.φ i ≤ c := by
  by_cases hE : IsZero E
  · exact ⟨HNFiltration.zero C E hE, fun i => i.elim0⟩
  obtain ⟨F, -, -, -, -, -, hF⟩ := s.exists_hn_phase_bounds hE
  exact ⟨F, fun i => ⟨(s.lt_phiMinus_of_gtProp hE h₁).trans_le (hF i).1,
    (hF i).2.trans (s.phiPlus_le_of_leProp' hE h₂)⟩⟩

private theorem exists_hn_of_gtProp (s : Slicing C) {t : ℝ} {X : C} (hX : s.gtProp C t X) :
    ∃ F : HNFiltration C s.P X, ∀ i, t < F.φ i := by
  rcases hX with hX | ⟨F, hF, hlt⟩
  · exact ⟨HNFiltration.zero C X hX, fun i => i.elim0⟩
  · exact ⟨F, fun i => hlt.trans_le (F.phase_mem_range C hF i).1⟩

private theorem exists_hn_of_leProp (s : Slicing C) {t : ℝ} {Y : C} (hY : s.leProp C t Y) :
    ∃ F : HNFiltration C s.P Y, ∀ i, F.φ i ≤ t := by
  rcases hY with hY | ⟨F, hF, hle⟩
  · exact ⟨HNFiltration.zero C Y hY, fun i => i.elim0⟩
  · exact ⟨F, fun i => (F.phase_mem_range C hF i).2.trans hle⟩

variable [IsTriangulated C]

/-- **The charge above a cut, from any HN filtration.** For a distinguished triangle
`X → E → Y → X⟦1⟧` with `X` of phases above `t` and `Y` of phases at most `t`, and any HN
filtration of `E` with factors `F_j` of phases `φ_j`, `W(X) = Σ_{φ_j > t} W(F_j)`. -/
theorem charge_eq_sum_ite_of_gtProp_leProp (s : Slicing C) (W : K₀ C →+ ℂ) {t : ℝ} {X E Y : C}
    {i : X ⟶ E} {p : E ⟶ Y} {q : Y ⟶ X⟦(1 : ℤ)⟧} (hT : Triangle.mk i p q ∈ distTriang C)
    (hX : s.gtProp C t X) (hY : s.leProp C t Y) (F : HNFiltration C s.P E) :
    W (K₀.of C X) = ∑ j, if t < F.φ j then W (K₀.of C (F.factor j)) else 0 := by
  obtain ⟨FX, hFX⟩ := s.exists_hn_of_gtProp hX
  obtain ⟨FY, hFY⟩ := s.exists_hn_of_leProp hY
  obtain ⟨FE, hn, hfirst, hsecond⟩ :=
    HNFiltration.exists_concat FX FY hT fun i j => (hFY j).trans_lt (hFX i)
  calc W (K₀.of C X) = ∑ i, W (K₀.of C (FX.factor i)) := s.charge_eq_sum W FX
    _ = ∑ j, if t < FE.φ j then W (K₀.of C (FE.factor j)) else 0 := by
        rw [Fin.sum_eq_add_of_eq hn]
        have hz : ∑ j : Fin FY.n, (if t < FE.φ ⟨FX.n + j, by omega⟩ then
            W (K₀.of C (FE.factor ⟨FX.n + j, by omega⟩)) else 0) = 0 :=
          Finset.sum_eq_zero fun j _ => by
            rw [(hsecond j).1, ite_eq_right (not_lt.2 (hFY j))]
        rw [hz, add_zero]
        refine Finset.sum_congr rfl fun j _ => ?_
        obtain ⟨hφ, ⟨e⟩⟩ := hfirst j
        rw [hφ, ite_eq_left (hFX j), K₀.of_iso C e]
    _ = ∑ j, if t < F.φ j then W (K₀.of C (F.factor j)) else 0 :=
        HNFiltration.sum_factor_eq s (fun φ X => if t < φ then W (K₀.of C X) else 0)
          (fun _ _ _ e => by simp only [K₀.of_iso C e])
          (fun _ _ hX => by simp [K₀.of_isZero C hX]) FE F

omit [IsTriangulated C] in
private theorem charge_triangle (W : K₀ C →+ ℂ) {X Y Z : C} {f : X ⟶ Y} {g : Y ⟶ Z}
    {h : Z ⟶ X⟦(1 : ℤ)⟧} (hT : Triangle.mk f g h ∈ distTriang C) :
    W (K₀.of C Y) = W (K₀.of C X) + W (K₀.of C Z) := by
  have := K₀.of_triangle C _ hT
  change K₀.of C Y = K₀.of C X + K₀.of C Z at this
  rw [this, map_add]

/-- **The truncation inequality for two slicings.** Let `W` be a lax charge for `P`, and `Q` a
slicing whose intrinsic phases differ from those of `P` by less than `e`, `0 ≤ e < 1/2`. For a
distinguished triangle `A → x → B → A⟦1⟧` with `A ∈ Q(> b)` and `B ∈ Q(≤ b)` (the
`Q`-truncation of `x` at `b`) and any `P`-HN filtration of `x` with factors `F_i` of phases
`φ_i`,

  `‖W(A) - Σ_{φ_i > b} W(F_i)‖ ≤ (1 + sec πe) Σ_{b - e < φ_i ≤ b + e} ‖W(F_i)‖`,

that is `‖W(x^Q_{>b}) - W(x^P_{>b})‖ ≤ (1 + sec πe) m_P(x^P_{(b-e, b+e]})`. -/
theorem norm_charge_sub_sum_ite_le {P Q : Slicing C} {W : K₀ C →+ ℂ} (hW : P.IsLaxCharge W)
    {e : ℝ} (he₀ : 0 ≤ e) (he : e < 1 / 2) (hPQ : P.PhaseClose Q e) {b : ℝ} {A X B : C}
    {f : A ⟶ X} {g : X ⟶ B} {h : B ⟶ A⟦(1 : ℤ)⟧} (hT : Triangle.mk f g h ∈ distTriang C)
    (hA : Q.gtProp C b A) (hB : Q.leProp C b B) (F : HNFiltration C P.P X) :
    ‖W (K₀.of C A) - ∑ i, if b < F.φ i then W (K₀.of C (F.factor i)) else 0‖ ≤
      (1 + 1 / Real.cos (Real.pi * e)) *
        ∑ i, if b - e < F.φ i ∧ F.φ i ≤ b + e then ‖W (K₀.of C (F.factor i))‖ else 0 := by
  set w : Fin F.n → ℂ := fun i => W (K₀.of C (F.factor i)) with hw
  set win := ∑ i, if b - e < F.φ i ∧ F.φ i ≤ b + e then ‖w i‖ else 0 with hwin
  have hQP := hPQ.symm
  have hAP : P.gtProp C (b - e) A := hQP.gtProp_of_geProp (Q.geProp_of_gtProp C _ hA)
  have hBP : P.leProp C (b + e) B := P.leProp_of_ltProp C _ (hQP.ltProp_of_leProp hB)
  -- the part `J` of `A` at most `b + e`
  obtain ⟨Ahi, J, ι, π, ε, hU, hAhi, hJle⟩ := P.exists_split_gtProp_leProp (b + e) A
  have hJgt : P.gtProp C (b - e) J := P.gtProp_ext₂ (rot_of_distTriang _ hU) hAP
    (P.gtProp_shift_one (P.gtProp_anti C (by linarith) _ hAhi))
  obtain ⟨E', p, w', m₁, m₃, hE', hM, -, -, -, -⟩ := exists_cofib_triangles hT hU
  have hE'le : P.leProp C (b + e) E' := P.leProp_ext₂ hM hJle hBP
  have hAhiW : W (K₀.of C Ahi) = ∑ i, if b + e < F.φ i then w i else 0 :=
    P.charge_eq_sum_ite_of_gtProp_leProp W hE' hAhi hE'le F
  have hAW := charge_triangle W hU
  -- the part `K` of `B` above `b - e`
  obtain ⟨K, Blo, ι', π', ε', hV, hKgt, hBlole⟩ := P.exists_split_gtProp_leProp (b - e) B
  have hKle : P.leProp C (b + e) K := P.leProp_ext₂ (inv_rot_of_distTriang _ hV)
    (P.leProp_shift_neg_one (P.leProp_mono C (by linarith) _ hBlole)) hBP
  obtain ⟨B', f', g', u, w'', h₁, h₂, -, -, -, -⟩ := exists_pullback_triangles hT hV
  have hB'gt : P.gtProp C (b - e) B' := P.gtProp_ext₂ h₁ hAP hKgt
  have hB'W : W (K₀.of C B') = ∑ i, if b - e < F.φ i then w i else 0 :=
    P.charge_eq_sum_ite_of_gtProp_leProp W h₂ hB'gt hBlole F
  have hB'A := charge_triangle W h₁
  -- `W(J) + W(K)` is the charge of the window
  have hsum : W (K₀.of C J) + W (K₀.of C K) =
      ∑ i, if b - e < F.φ i ∧ F.φ i ≤ b + e then w i else 0 := by
    have : W (K₀.of C J) + W (K₀.of C K) = (∑ i, if b - e < F.φ i then w i else 0) -
        ∑ i, if b + e < F.φ i then w i else 0 := by
      rw [← hB'W, ← hAhiW, hB'A]; rw [hAW]; ring
    rw [this, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases h1 : b - e < F.φ i <;> by_cases h2 : b + e < F.φ i
    · simp [h1, h2, not_le.2 h2]
    · simp [h1, h2, not_lt.1 h2]
    · exact absurd (by linarith : b - e < F.φ i) h1
    · simp [h1, h2]
  -- sector projections
  have hcos : 0 < Real.cos (Real.pi * e) := Real.cos_pos_of_mem_Ioo
    ⟨by nlinarith [Real.pi_pos], by nlinarith [Real.pi_pos]⟩
  obtain ⟨GJ, hGJ⟩ := P.exists_hn_of_gtProp_leProp hJgt hJle
  obtain ⟨GK, hGK⟩ := P.exists_hn_of_gtProp_leProp hKgt hKle
  have hwin_abs : ∀ {Y : C} (G : HNFiltration C P.P Y),
      (∀ i, b - e < G.φ i ∧ G.φ i ≤ b + e) → ∀ i, |G.φ i - b| ≤ e := fun G hG i =>
    abs_sub_le_iff.2 ⟨by linarith [(hG i).2], by linarith [(hG i).1]⟩
  have sJ := cos_mul_sum_norm_le_re hW (by linarith) GJ (hwin_abs GJ hGJ)
  have sK := cos_mul_sum_norm_le_re hW (by linarith) GK (hwin_abs GK hGK)
  set mJ := ∑ i, ‖W (K₀.of C (GJ.factor i))‖ with hmJ
  have hmK : 0 ≤ ∑ i, ‖W (K₀.of C (GK.factor i))‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hre : (phaseRotation b * (W (K₀.of C J) + W (K₀.of C K))).re ≤ win := by
    rw [hsum]
    refine (Complex.re_le_norm _).trans ?_
    rw [norm_mul, norm_phaseRotation, one_mul]
    refine (norm_sum_le _ _).trans (le_of_eq (Finset.sum_congr rfl fun i _ => ?_))
    split_ifs <;> simp
  have hJmass : Real.cos (Real.pi * e) * mJ ≤ win := by
    have := mul_nonneg hcos.le hmK
    rw [mul_add, Complex.add_re] at hre
    linarith
  have hmJ_le : mJ ≤ win / Real.cos (Real.pi * e) := by
    rw [le_div_iff₀ hcos]; linarith
  -- the comparison
  have hdiff : W (K₀.of C A) - (∑ i, if b < F.φ i then w i else 0) =
      W (K₀.of C J) - ∑ i, if b < F.φ i ∧ F.φ i ≤ b + e then w i else 0 := by
    have : (∑ i, if b < F.φ i then w i else 0) - (∑ i, if b + e < F.φ i then w i else 0) =
        ∑ i, if b < F.φ i ∧ F.φ i ≤ b + e then w i else 0 := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases h1 : b < F.φ i <;> by_cases h2 : b + e < F.φ i
      · simp [h1, h2, not_le.2 h2]
      · simp [h1, h2, not_lt.1 h2]
      · exact absurd (by linarith : b < F.φ i) h1
      · simp [h1, h2]
    rw [← this, hAW, hAhiW]
    ring
  rw [hdiff]
  have hsmall : ‖∑ i, if b < F.φ i ∧ F.φ i ≤ b + e then w i else 0‖ ≤ win := by
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    by_cases h1 : b < F.φ i ∧ F.φ i ≤ b + e
    · have h2 : b - e < F.φ i ∧ F.φ i ≤ b + e := ⟨by linarith [h1.1], h1.2⟩
      simp [h1, h2]
    · simp only [h1, ite_false, norm_zero]
      split_ifs <;> simp
  have hJn : ‖W (K₀.of C J)‖ ≤ mJ := P.norm_charge_le_sum W GJ
  calc ‖W (K₀.of C J) - ∑ i, if b < F.φ i ∧ F.φ i ≤ b + e then w i else 0‖
      ≤ ‖W (K₀.of C J)‖ + ‖∑ i, if b < F.φ i ∧ F.φ i ≤ b + e then w i else 0‖ :=
        norm_sub_le _ _
    _ ≤ win / Real.cos (Real.pi * e) + win := add_le_add (hJn.trans hmJ_le) hsmall
    _ = (1 + 1 / Real.cos (Real.pi * e)) * win := by ring

/-- **The truncation inequality at every cut**, for two HN filtrations `F` (for `P`) and `G`
(for `Q`) of one object: `‖Σ_{ψ_j > b} W(G_j) - Σ_{φ_i > b} W(F_i)‖ ≤
(1 + sec πe) Σ_{b - e < φ_i ≤ b + e} ‖W(F_i)‖`. -/
theorem norm_sum_ite_sub_sum_ite_le {P Q : Slicing C} {W : K₀ C →+ ℂ} (hW : P.IsLaxCharge W)
    {e : ℝ} (he₀ : 0 ≤ e) (he : e < 1 / 2) (hPQ : P.PhaseClose Q e) {X : C}
    (F : HNFiltration C P.P X) (G : HNFiltration C Q.P X) (b : ℝ) :
    ‖(∑ j, if b < G.φ j then W (K₀.of C (G.factor j)) else 0) -
        ∑ i, if b < F.φ i then W (K₀.of C (F.factor i)) else 0‖ ≤
      (1 + 1 / Real.cos (Real.pi * e)) *
        ∑ i, if b - e < F.φ i ∧ F.φ i ≤ b + e then ‖W (K₀.of C (F.factor i))‖ else 0 := by
  obtain ⟨X₁, Y₁, GX, GY, f, g, h, hT, hGX, hGY, -, -⟩ := G.exists_split_at_cutoff C b
  have hX₁ : Q.gtProp C b X₁ := by
    by_cases hn : 0 < GX.n
    · exact Q.gtProp_of_hn C GX b hGX hn
    · exact Or.inl (GX.isZero_of_length_zero (by omega))
  have hY₁ : Q.leProp C b Y₁ := by
    by_cases hn : 0 < GY.n
    · exact Q.leProp_of_hn C GY b hGY hn
    · exact Or.inl (GY.isZero_of_length_zero (by omega))
  rw [← Q.charge_eq_sum_ite_of_gtProp_leProp W hT hX₁ hY₁ G]
  exact norm_charge_sub_sum_ite_le hW he₀ he hPQ hT hX₁ hY₁ F

/-- **The rotated sum over the HN factors of a nearby slicing.** Let `W` be a lax charge for
`P`, and `Q` a slicing whose intrinsic phases differ from those of `P` by less than `e`,
`0 ≤ e < 1/2`. For a `P`-HN filtration of `x` with factors `F_i` and a `Q`-HN filtration with
factors `G_j` of phases `ψ_j`,

  `|Re Σ_j e^{-iπψ_j} W(G_j) - Σ_i ‖W(F_i)‖| ≤ 2πe (1 + sec πe) Σ_i ‖W(F_i)‖`,

that is `|Re Σ_j e^{-iπψ_j} W(G_j) - m_P(x)| ≤ 2πe (1 + sec πe) m_P(x)`. -/
theorem abs_re_sum_sub_sum_norm_le {P Q : Slicing C} {W : K₀ C →+ ℂ} (hW : P.IsLaxCharge W)
    {e : ℝ} (he₀ : 0 ≤ e) (he : e < 1 / 2) (hPQ : P.PhaseClose Q e) {X : C}
    (F : HNFiltration C P.P X) (G : HNFiltration C Q.P X) :
    |(∑ j, phaseRotation (G.φ j) * W (K₀.of C (G.factor j))).re -
        ∑ i, ‖W (K₀.of C (F.factor i))‖| ≤
      2 * Real.pi * e * (1 + 1 / Real.cos (Real.pi * e)) * ∑ i, ‖W (K₀.of C (F.factor i))‖ := by
  set wF : Fin F.n → ℂ := fun i => W (K₀.of C (F.factor i)) with hwF
  set wG : Fin G.n → ℂ := fun j => W (K₀.of C (G.factor j)) with hwG
  set κ := 1 + 1 / Real.cos (Real.pi * e) with hκ
  have hcos : 0 < Real.cos (Real.pi * e) := Real.cos_pos_of_mem_Ioo
    ⟨by nlinarith [Real.pi_pos], by nlinarith [Real.pi_pos]⟩
  have hκ0 : 0 ≤ κ := by positivity
  -- an interval containing every jump and every window
  set R := ∑ j, |G.φ j| + ∑ i, |F.φ i| + e + 1 with hR
  have hG0 : 0 ≤ ∑ j, |G.φ j| := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hF0 : 0 ≤ ∑ i, |F.φ i| := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hGb : ∀ j, |G.φ j| ≤ ∑ j, |G.φ j| := fun j =>
    Finset.single_le_sum (f := fun j => |G.φ j|) (fun _ _ => abs_nonneg _) (Finset.mem_univ j)
  have hFb : ∀ i, |F.φ i| ≤ ∑ i, |F.φ i| := fun i =>
    Finset.single_le_sum (f := fun i => |F.φ i|) (fun _ _ => abs_nonneg _) (Finset.mem_univ i)
  have haG : ∀ j, -R ≤ G.φ j := fun j => by linarith [neg_abs_le (G.φ j), hGb j]
  have hcG : ∀ j, G.φ j ≤ R := fun j => by linarith [le_abs_self (G.φ j), hGb j]
  have haF : ∀ i, -R ≤ F.φ i - e := fun i => by linarith [neg_abs_le (F.φ i), hFb i]
  have hcF : ∀ i, F.φ i + e ≤ R := fun i => by linarith [le_abs_self (F.φ i), hFb i]
  -- summation by parts for both filtrations
  have IG := sum_phaseRotation_mul_eq G.φ wG haG hcG
  have IF := sum_phaseRotation_mul_eq F.φ wF (a := -R) (c := R) (fun i => by linarith [haF i])
    (fun i => by linarith [hcF i])
  have htot : ∑ j, wG j = ∑ i, wF i := by
    rw [← Q.charge_eq_sum W G, ← P.charge_eq_sum W F]
  set gG : ℝ → ℂ := fun b => ∑ j, if b < G.φ j then phaseRotation b * wG j else 0 with hgG
  set gF : ℝ → ℂ := fun b => ∑ i, if b < F.φ i then phaseRotation b * wF i else 0 with hgF
  have iG : IntervalIntegrable gG volume (-R) R := intervalIntegral.intervalIntegrable_fun_sum
    fun j => intervalIntegral.intervalIntegrable_ite_lt
      (continuous_phaseRotation.mul continuous_const) _ _ _
  have iF : IntervalIntegrable gF volume (-R) R := intervalIntegral.intervalIntegrable_fun_sum
    fun i => intervalIntegral.intervalIntegrable_ite_lt
      (continuous_phaseRotation.mul continuous_const) _ _ _
  have hdiff : ∑ j, phaseRotation (G.φ j) * wG j - ∑ i, phaseRotation (F.φ i) * wF i =
      -(Real.pi * Complex.I) * ∫ b in -R..R, (gG b - gF b) := by
    rw [IG, IF, htot, intervalIntegral.integral_sub iG iF]
    ring
  -- the pointwise bound
  have hpt : ∀ b, ‖gG b - gF b‖ ≤
      κ * ∑ i, if b - e < F.φ i ∧ F.φ i ≤ b + e then ‖wF i‖ else 0 := by
    intro b
    have e₁ : gG b - gF b = phaseRotation b * ((∑ j, if b < G.φ j then wG j else 0) -
        ∑ i, if b < F.φ i then wF i else 0) := by
      simp only [hgG, hgF, mul_sub, Finset.mul_sum, mul_ite, mul_zero]
    rw [e₁, norm_mul, norm_phaseRotation, one_mul]
    exact norm_sum_ite_sub_sum_ite_le hW he₀ he hPQ F G b
  obtain ⟨iW, hW2⟩ := intervalIntegral.integral_window F.φ (fun i => ‖wF i‖) he₀ haF hcF
  have hint : ‖∫ b in -R..R, (gG b - gF b)‖ ≤ κ * (2 * e * ∑ i, ‖wF i‖) := by
    rw [← hW2, ← intervalIntegral.integral_const_mul]
    exact intervalIntegral.norm_integral_le_of_norm_le (by linarith)
      (Filter.Eventually.of_forall fun b _ => hpt b) (iW.const_mul κ)
  have hre := re_sum_phaseRotation_eq hW F
  have hπ : ‖-(Real.pi * Complex.I)‖ = Real.pi := by
    rw [norm_neg, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos Real.pi_pos]
  calc |(∑ j, phaseRotation (G.φ j) * wG j).re - ∑ i, ‖wF i‖|
      = |(∑ j, phaseRotation (G.φ j) * wG j - ∑ i, phaseRotation (F.φ i) * wF i).re| := by
        rw [Complex.sub_re, hre]
    _ ≤ ‖∑ j, phaseRotation (G.φ j) * wG j - ∑ i, phaseRotation (F.φ i) * wF i‖ :=
        Complex.abs_re_le_norm _
    _ = Real.pi * ‖∫ b in -R..R, (gG b - gF b)‖ := by rw [hdiff, norm_mul, hπ]
    _ ≤ Real.pi * (κ * (2 * e * ∑ i, ‖wF i‖)) :=
        mul_le_mul_of_nonneg_left hint Real.pi_pos.le
    _ = 2 * Real.pi * e * κ * ∑ i, ‖wF i‖ := by ring

end Slicing

end CategoryTheory.Triangulated
