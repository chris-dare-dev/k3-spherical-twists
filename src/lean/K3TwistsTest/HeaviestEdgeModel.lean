/-
Copyright (c) 2026 Chris Dare. All rights reserved.
Released under the MIT license.
-/
import K3Twists.GroupTheory.GroupAction.TwistSystem.HeaviestEdge
import Mathlib.Algebra.Group.Subgroup.Basic
import Mathlib.GroupTheory.Perm.Basic

/-!
# A skew lattice model of the heaviest-edge equality

For a skew integer matrix `K` (`K_{ba} = -K_{ab}`) on a finite set `ι`, the lattice `ℤ^ι` with the
form `B(u, v) = uᵀ K v`, the count

  `h(u, v) = |B(u, v)| + 2 [u = v]`

and the twists `T_e v = v - B(e, v) e` along the basis vectors is a twist system: invariance holds
for the group of permutations that preserve `h`, the bounds (U) and (L) follow from
`B(u, T_e v) = B(u, v) - B(e, v) B(u, e)` and the triangle inequality, with a case analysis at
`u = T_e v`, and `T_e e = e` because `B` is alternating. The count is symmetric, so the signed
alphabet `T_e^{±1}` is a twist system too (`HomTwistSystem.withInverses`).

On the orbit of `e_i` under `T_{e_i}` and `T_{e_j}⁻¹`, with `K_{ij} = -s`, the coordinates
`(v_i, v_j)` are acted on by `U_s` and `V_s`, and `|B(e_i, v)| = s |v_j|`, `|B(e_j, v)| = s |v_i|`:
this is the parity-graded class of the heaviest-edge hypotheses, and `HeaviestEdgeHypotheses` is
satisfied (`edgeHypotheses`). The skew form plays the role of the parity-graded Euler form.

* `edgeSystem_exp_homExponent`: two centres with `h(S_0, S_1) = s ≥ 1` have `e^η = ρ_s`;
* `edgeSystem_one_exp_homExponent`: the `A₂` configuration has `e^η = (1 + √5)/2`;
* `d4System_exp_homExponent`: the `D₄` configuration, a hub with three leaves, has
  `e^η = (1 + √5)/2`: the exponent, not only the joint spectral radius of the single twists, is
  the golden ratio at valence three.

Built by `lake test`.
-/

namespace K3TwistsTest.HeaviestEdgeModel

open Matrix Real HomTwistSystem₀

variable {ι : Type*} [Fintype ι]

/-- The form `B(u, v) = uᵀ K v` of an integer matrix. -/
def form (K : Matrix ι ι ℤ) (u v : ι → ℤ) : ℤ := u ⬝ᵥ (K *ᵥ v)

/-- `K` is skew: `K_{ba} = -K_{ab}`. -/
def IsSkew (K : Matrix ι ι ℤ) : Prop := ∀ a b, K b a = -K a b

variable {K : Matrix ι ι ℤ}

lemma form_sub_smul_right (u v e : ι → ℤ) (c : ℤ) :
    form K u (v - c • e) = form K u v - c * form K u e := by
  simp only [form, mulVec_sub, mulVec_smul, dotProduct_sub, dotProduct_smul, smul_eq_mul]

lemma form_add_smul_right (u v e : ι → ℤ) (c : ℤ) :
    form K u (v + c • e) = form K u v + c * form K u e := by
  simp only [form, mulVec_add, mulVec_smul, dotProduct_add, dotProduct_smul, smul_eq_mul]

lemma form_sub_smul_left (u v e : ι → ℤ) (c : ℤ) :
    form K (u - c • e) v = form K u v - c * form K e v := by
  simp only [form, sub_dotProduct, smul_dotProduct, smul_eq_mul]

lemma form_comm (hK : IsSkew K) (u v : ι → ℤ) : form K v u = -form K u v := by
  have hT : Kᵀ = -K := by ext a b; simp [transpose_apply, hK b a]
  unfold form
  rw [dotProduct_mulVec, ← mulVec_transpose, hT, neg_mulVec, neg_dotProduct, dotProduct_comm]

lemma form_self (hK : IsSkew K) (u : ι → ℤ) : form K u u = 0 := by
  have := form_comm hK u u
  omega

/-- The twist `T_e v = v - B(e, v) e`. -/
def twist (K : Matrix ι ι ℤ) (e v : ι → ℤ) : ι → ℤ := v - form K e v • e

/-- The inverse twist `T_e⁻¹ v = v + B(e, v) e`. -/
def twistInv (K : Matrix ι ι ℤ) (e v : ι → ℤ) : ι → ℤ := v + form K e v • e

lemma form_twist_centre (hK : IsSkew K) (e v : ι → ℤ) : form K e (twist K e v) = form K e v := by
  rw [twist, form_sub_smul_right, form_self hK]; ring

lemma form_twistInv_centre (hK : IsSkew K) (e v : ι → ℤ) :
    form K e (twistInv K e v) = form K e v := by
  rw [twistInv, form_add_smul_right, form_self hK]; ring

lemma twist_twistInv (hK : IsSkew K) (e v : ι → ℤ) : twist K e (twistInv K e v) = v := by
  rw [twist, form_twistInv_centre hK, twistInv]; abel

lemma twistInv_twist (hK : IsSkew K) (e v : ι → ℤ) : twistInv K e (twist K e v) = v := by
  rw [twistInv, form_twist_centre hK, twist]; abel

lemma twist_self (hK : IsSkew K) (e : ι → ℤ) : twist K e e = e := by
  simp [twist, form_self hK]

lemma twist_eq_self_iff (hK : IsSkew K) {e v : ι → ℤ} : twist K e v = e ↔ v = e := by
  constructor
  · intro h
    have := twistInv_twist hK e v
    rw [h, twistInv, form_self hK, zero_smul, add_zero] at this
    exact this.symm
  · intro h; rw [h]; exact twist_self hK e

lemma form_twist_twist (hK : IsSkew K) (e u v : ι → ℤ) :
    form K (twist K e u) (twist K e v) = form K u v := by
  simp only [twist, form_sub_smul_left, form_sub_smul_right, form_self hK]
  rw [form_comm hK e u]
  ring

/-- The count `h(u, v) = |B(u, v)| + 2 [u = v]`. -/
def count (K : Matrix ι ι ℤ) (u v : ι → ℤ) : ℕ := (form K u v).natAbs + if u = v then 2 else 0

lemma count_comm (hK : IsSkew K) (u v : ι → ℤ) : count K u v = count K v u := by
  simp only [count, form_comm hK u v, Int.natAbs_neg, eq_comm]

lemma natAbs_le_count (u v : ι → ℤ) : (form K u v).natAbs ≤ count K u v := by
  unfold count; omega

lemma count_of_ne {u v : ι → ℤ} (h : u ≠ v) : count K u v = (form K u v).natAbs := by
  simp [count, h]

lemma count_self (hK : IsSkew K) (u : ι → ℤ) : count K u u = 2 := by
  simp [count, form_self hK]

lemma count_twist (hK : IsSkew K) (e u v : ι → ℤ) :
    count K (twist K e u) (twist K e v) = count K u v := by
  have hinj : twist K e u = twist K e v ↔ u = v := by
    constructor
    · intro h
      rw [← twistInv_twist hK e u, h, twistInv_twist hK e v]
    · rintro rfl; rfl
  simp only [count, form_twist_twist hK, hinj]

/-- **(U)** for the twist along any vector: `h(u, T_e v) ≤ h(u, v) + h(u, e) h(e, v)`. -/
theorem count_twist_le (hK : IsSkew K) (e U V : ι → ℤ) :
    count K U (twist K e V) ≤ count K U V + count K U e * count K e V := by
  have hc : form K U (twist K e V) = form K U V - form K e V * form K U e := by
    rw [twist, form_sub_smul_right]
  by_cases hVe : V = e
  · subst hVe; rw [twist_self hK]; omega
  by_cases hUe : U = e
  · subst hUe
    rw [count_of_ne (fun h => hVe ((twist_eq_self_iff hK).1 h.symm)), form_twist_centre hK,
      count_of_ne (Ne.symm hVe)]
    omega
  rw [count_of_ne hUe, count_of_ne (Ne.symm hVe)]
  have htri : (form K U V - form K e V * form K U e).natAbs ≤
      (form K U V).natAbs + (form K U e).natAbs * (form K e V).natAbs := by
    refine (Int.natAbs_sub_le _ _).trans ?_
    rw [Int.natAbs_mul, mul_comm]
  have hle := natAbs_le_count (K := K) U V
  by_cases hUT : U = twist K e V
  · have hzero : form K U (twist K e V) = 0 := by rw [← hUT, form_self hK]
    by_cases h0 : form K e V = 0
    · have hTV : twist K e V = V := by simp [twist, h0]
      have hUV : U = V := hUT.trans hTV
      unfold count
      rw [hzero]
      split_ifs
      omega
    · have hUe' : form K U e = -form K e V := by
        rw [hUT, twist, form_sub_smul_left, form_self hK, form_comm hK e V]; ring
      have hUV : form K U V = -(form K e V * form K e V) := by
        rw [hUT, twist, form_sub_smul_left, form_self hK]; ring
      have h1 : 1 ≤ (form K e V).natAbs := Int.natAbs_pos.2 h0
      have h2 : 1 ≤ (form K U V).natAbs := by
        rw [hUV, Int.natAbs_neg, Int.natAbs_mul]; nlinarith
      have h3 : 1 ≤ (form K U e).natAbs := by rw [hUe', Int.natAbs_neg]; exact h1
      have : 1 ≤ (form K U e).natAbs * (form K e V).natAbs := by nlinarith
      unfold count
      rw [hzero]
      split_ifs <;> omega
  · rw [count_of_ne hUT, hc]
    omega

/-- **(L)** for the twist along any vector: `h(u, e) h(e, v) ≤ h(u, v) + h(u, T_e v)`. -/
theorem le_count_twist (hK : IsSkew K) (e U V : ι → ℤ) :
    count K U e * count K e V ≤ count K U V + count K U (twist K e V) := by
  have hdiff : form K U V - form K U (twist K e V) = form K e V * form K U e := by
    rw [twist, form_sub_smul_right]; ring
  by_cases hUe : U = e
  · subst hUe
    rw [count_self hK]
    by_cases hVe : V = U
    · subst hVe; rw [twist_self hK, count_self hK]
    · have hT : U ≠ twist K U V := fun h => hVe ((twist_eq_self_iff hK).1 h.symm)
      rw [count_of_ne (Ne.symm hVe), count_of_ne hT, form_twist_centre hK]
      omega
  by_cases hVe : V = e
  · subst hVe
    rw [twist_self hK, count_self hK]
    omega
  rw [count_of_ne hUe, count_of_ne (Ne.symm hVe)]
  have h1 := natAbs_le_count (K := K) U V
  have h2 := natAbs_le_count (K := K) U (twist K e V)
  have h3 : (form K e V * form K U e).natAbs ≤
      (form K U V).natAbs + (form K U (twist K e V)).natAbs := by
    rw [← hdiff]; exact Int.natAbs_sub_le _ _
  rw [Int.natAbs_mul] at h3
  nlinarith

/-- The permutations of `ℤ^ι` that preserve the count. -/
def isometries (K : Matrix ι ι ℤ) : Subgroup (Equiv.Perm (ι → ℤ)) where
  carrier := {g | ∀ u v, count K (g u) (g v) = count K u v}
  one_mem' := fun _ _ => rfl
  mul_mem' := fun hg hh u v => by
    simp only [Equiv.Perm.coe_mul, Function.comp_apply]
    rw [hg, hh]
  inv_mem' := fun {g} hg u v => by
    have := hg (g⁻¹ u) (g⁻¹ v)
    simpa using this.symm

/-- The twist along `e`, as a permutation preserving the count. -/
def twistIsometry (hK : IsSkew K) (e : ι → ℤ) : isometries K :=
  ⟨⟨twist K e, twistInv K e, twistInv_twist hK e, twist_twistInv hK e⟩,
    fun u v => count_twist hK e u v⟩

@[simp] lemma twistIsometry_smul (hK : IsSkew K) (e v : ι → ℤ) :
    twistIsometry hK e • v = twist K e v := rfl

@[simp] lemma twistIsometry_inv_smul (hK : IsSkew K) (e v : ι → ℤ) :
    (twistIsometry hK e)⁻¹ • v = twistInv K e v := rfl

variable [DecidableEq ι]

/-- **The skew lattice twist system**: centres the basis vectors `e_i`, letters the twists
`T_{e_i}`, count `|B(u, v)| + 2 [u = v]`. -/
def skewTwistSystem (hK : IsSkew K) : HomTwistSystem (isometries K) (ι → ℤ) ι ι where
  S i := Pi.single i 1
  T i := twistIsometry hK (Pi.single i 1)
  c := id
  h := count K
  h_smul g u v := g.2 u v
  upper a U V := count_twist_le hK (Pi.single a 1) U V
  h_twist_centre a U := by simp [twist_self hK]

/-- The signed alphabet `T_{e_i}^{±1}`. -/
def signedSystem (hK : IsSkew K) : HomTwistSystem (isometries K) (ι → ℤ) ι (ι × Bool) :=
  (skewTwistSystem hK).withInverses (count_comm hK)

lemma signedSystem_lowerBound (hK : IsSkew K) :
    (signedSystem hK).toHomTwistSystem₀.LowerBound :=
  (skewTwistSystem hK).toHomTwistSystem₀.lowerBound_withInverses (count_comm hK)
    fun a U Y => le_count_twist hK (Pi.single a 1) U Y

lemma signedSystem_isSpherical (hK : IsSkew K) :
    (signedSystem hK).toHomTwistSystem₀.IsSpherical := fun _ => count_self hK _

lemma form_single_single (i k : ι) : form K (Pi.single i 1) (Pi.single k 1) = K i k := by
  simp [form, single_dotProduct]

lemma signedSystem_h_centre (i k : ι) (hik : i ≠ k) (hK : IsSkew K) :
    (signedSystem hK).h ((signedSystem hK).S i) ((signedSystem hK).S k) = (K i k).natAbs := by
  change count K (Pi.single i 1) (Pi.single k 1) = _
  rw [count_of_ne (fun h => hik (Pi.single_left_injective one_ne_zero h)), form_single_single]

/-- **Directed connectivity through a hub**: if a centre `h₀` is joined to every other centre in
both directions, any two centres are joined within three letters. -/
lemma signedSystem_directedConnected (hK : IsSkew K) (h₀ : ι)
    (hhub : ∀ k, k ≠ h₀ → K h₀ k ≠ 0 ∧ K k h₀ ≠ 0) :
    (signedSystem hK).toHomTwistSystem₀.DirectedConnected 2 := by
  have hc : ∀ x y : ι, x ≠ y → K x y ≠ 0 →
      1 ≤ (signedSystem hK).h ((signedSystem hK).S x) ((signedSystem hK).S y) := by
    intro x y hxy hK0
    rw [signedSystem_h_centre x y hxy hK]
    exact Int.natAbs_pos.2 hK0
  intro i j
  by_cases hij : i = j
  · subst hij
    exact ⟨(i, true), [], rfl, rfl, by simp, List.isChain_singleton _⟩
  by_cases hj : j = h₀
  · subst hj
    refine ⟨(j, true), [(i, true)], rfl, rfl, by simp, ?_⟩
    exact List.isChain_pair.2 (hc j i (Ne.symm hij) (hhub i hij).1)
  by_cases hi : i = h₀
  · subst hi
    refine ⟨(j, true), [(i, true)], rfl, rfl, by simp, ?_⟩
    exact List.isChain_pair.2 (hc j i (Ne.symm hij) (hhub j hj).2)
  · refine ⟨(j, true), [(h₀, true), (i, true)], rfl, rfl, by simp, ?_⟩
    refine List.isChain_cons_cons.2 ⟨hc j h₀ hj (hhub j hj).2, ?_⟩
    exact List.isChain_pair.2 (hc h₀ i (Ne.symm hi) (hhub i hi).1)

/-! ### The heaviest-edge hypotheses on the lattice -/

variable {i₀ j₀ : ι}

/-- The orbit of `e_{i₀}` under `T_{e_{i₀}}` and `T_{e_{j₀}}⁻¹` lies in the span of `e_{i₀}`,
`e_{j₀}`. -/
lemma pairOrbit_support (hK : IsSkew K) {Y : ι → ℤ}
    (hY : Y ∈ (signedSystem hK).toHomTwistSystem₀.pairOrbit i₀ (i₀, true) (j₀, false))
    {k : ι} (hki : k ≠ i₀) (hkj : k ≠ j₀) : Y k = 0 := by
  obtain ⟨w, rfl⟩ := hY
  induction w with
  | nil =>
    show (Pi.single i₀ (1 : ℤ) : ι → ℤ) k = 0
    simp [hki]
  | cons x w ih =>
    rw [List.map_cons, word_cons, mul_smul]
    cases x
    · change twistInv K (Pi.single j₀ 1) _ k = 0
      simp [twistInv, ih, hkj]
    · change twist K (Pi.single i₀ 1) _ k = 0
      simp [twist, ih, hki]

lemma form_single_of_support (hij : i₀ ≠ j₀) (x : ι) {Y : ι → ℤ}
    (hY : ∀ k, k ≠ i₀ → k ≠ j₀ → Y k = 0) :
    form K (Pi.single x 1) Y = K x i₀ * Y i₀ + K x j₀ * Y j₀ := by
  rw [form, single_dotProduct, one_mul]
  simp only [mulVec, dotProduct]
  exact Fintype.sum_eq_add i₀ j₀ hij fun k hk => by rw [hY k hk.1 hk.2, mul_zero]

/-- **The heaviest-edge hypotheses on the lattice**, for `K_{i₀ j₀} = -s`: the class of `v` is
`(v_{i₀}, v_{j₀})`. -/
def edgeHypotheses (hK : IsSkew K) (hij : i₀ ≠ j₀) (s : ℕ) (hs : K i₀ j₀ = -s) :
    (signedSystem hK).toHomTwistSystem₀.HeaviestEdgeHypotheses i₀ j₀ (i₀, true) (j₀, false)
      s where
  cls Y k := (Y (![i₀, j₀] k) : ℝ)
  cls_centre := by
    show (fun k => ((Pi.single i₀ (1 : ℤ) : ι → ℤ) (![i₀, j₀] k) : ℝ)) = Pi.single 0 1
    funext k
    fin_cases k <;> simp [Ne.symm hij]
  cls_smul_left Y hY := by
    have hsupp := fun k => pairOrbit_support hK hY (k := k)
    have hB := form_single_of_support (K := K) hij i₀ hsupp
    have hii : K i₀ i₀ = 0 := by have := hK i₀ i₀; omega
    rw [hii, hs] at hB
    change (fun k => ((twist K (Pi.single i₀ 1) Y) (![i₀, j₀] k) : ℝ)) = _
    rw [signedLetter_edgeForm_zero]
    funext k
    fin_cases k
    · simp [twist, hB, mulVec, dotProduct, Fin.sum_univ_two]
    · simp [twist, Ne.symm hij, mulVec, dotProduct, Fin.sum_univ_two]
  cls_smul_right Y hY := by
    have hsupp := fun k => pairOrbit_support hK hY (k := k)
    have hB := form_single_of_support (K := K) hij j₀ hsupp
    have hjj : K j₀ j₀ = 0 := by have := hK j₀ j₀; omega
    rw [hjj, hK i₀ j₀, hs] at hB
    change (fun k => ((twistInv K (Pi.single j₀ 1) Y) (![i₀, j₀] k) : ℝ)) = _
    rw [signedLetter_edgeForm_one]
    funext k
    fin_cases k
    · simp [twistInv, hij, mulVec, dotProduct, Fin.sum_univ_two]
    · simp [twistInv, hB, mulVec, dotProduct, Fin.sum_univ_two]; ring
  abs_pairing_le Y hY k := by
    have hsupp := fun k => pairOrbit_support hK hY (k := k)
    have hii : K i₀ i₀ = 0 := by have := hK i₀ i₀; omega
    have hjj : K j₀ j₀ = 0 := by have := hK j₀ j₀; omega
    have hBi := form_single_of_support (K := K) hij i₀ hsupp
    have hBj := form_single_of_support (K := K) hij j₀ hsupp
    rw [hii, hs] at hBi
    rw [hjj, hK i₀ j₀, hs] at hBj
    fin_cases k
    · change |(edgeForm (s : ℝ) *ᵥ fun k => (Y (![i₀, j₀] k) : ℝ)) 0| ≤
        (count K (Pi.single i₀ 1) Y : ℝ)
      have h := natAbs_le_count (K := K) (Pi.single i₀ 1) Y
      have h' : ((form K (Pi.single i₀ 1) Y).natAbs : ℝ) ≤ count K (Pi.single i₀ 1) Y := by
        exact_mod_cast h
      rw [Nat.cast_natAbs, Int.cast_abs, hBi] at h'
      refine le_trans (le_of_eq ?_) h'
      simp [edgeForm, mulVec, dotProduct, Fin.sum_univ_two]
    · change |(edgeForm (s : ℝ) *ᵥ fun k => (Y (![i₀, j₀] k) : ℝ)) 1| ≤
        (count K (Pi.single j₀ 1) Y : ℝ)
      have h := natAbs_le_count (K := K) (Pi.single j₀ 1) Y
      have h' : ((form K (Pi.single j₀ 1) Y).natAbs : ℝ) ≤ count K (Pi.single j₀ 1) Y := by
        exact_mod_cast h
      rw [Nat.cast_natAbs, Int.cast_abs, hBj] at h'
      refine le_trans (le_of_eq ?_) h'
      simp [edgeForm, mulVec, dotProduct, Fin.sum_univ_two]

/-! ### Two centres, `A₂` and `D₄` -/

/-- The skew form of one edge of multiplicity `s`: rows `(0, -s)`, `(s, 0)`. -/
def edgeMatrix (s : ℕ) : Matrix (Fin 2) (Fin 2) ℤ := !![0, -(s : ℤ); s, 0]

lemma edgeMatrix_isSkew (s : ℕ) : IsSkew (edgeMatrix s) := by
  intro a b; fin_cases a <;> fin_cases b <;> simp [edgeMatrix]

/-- **Two centres with `h(S_0, S_1) = s ≥ 1` and the signed alphabet have `e^η = ρ_s`.** -/
theorem edgeSystem_exp_homExponent (s : ℕ) (hs : 1 ≤ s) :
    exp (signedSystem (edgeMatrix_isSkew s)).homExponent =
      ((s : ℝ) + √((s : ℝ) ^ 2 + 4)) / 2 := by
  have hK := edgeMatrix_isSkew s
  have hs' : (1 : ℝ) ≤ s := by exact_mod_cast hs
  refine (signedSystem hK).exp_homExponent_eq_of_heaviestEdge (signedSystem_lowerBound hK)
    (signedSystem_isSpherical hK) (signedSystem_directedConnected hK 0 ?_)
    (fun i => decide (i = 0)) (fun i k hik hp => ?_) hs' (fun i k hik => ?_)
    (edgeHypotheses hK (i₀ := 0) (j₀ := 1) (by decide) s (by simp [edgeMatrix]))
  · intro k hk
    fin_cases k
    · exact absurd rfl hk
    · simp [edgeMatrix]; omega
  · fin_cases i <;> fin_cases k <;> simp_all
  · rw [signedSystem_h_centre i k hik hK]
    fin_cases i <;> fin_cases k <;> simp_all [edgeMatrix]

/-- **The `A₂` configuration with the signed alphabet has `e^η = (1 + √5)/2`.** -/
theorem edgeSystem_one_exp_homExponent :
    exp (signedSystem (edgeMatrix_isSkew 1)).homExponent = goldenRatio := by
  rw [edgeSystem_exp_homExponent 1 le_rfl, goldenRatio]
  norm_num

/-- The parity-graded form of `D₄`: a hub `0` joined once to each of three leaves, with
`K_{0k} = -1`, `K_{k0} = 1`. -/
def d4Matrix : Matrix (Fin 4) (Fin 4) ℤ :=
  fun a b => if a = 0 ∧ b ≠ 0 then -1 else if a ≠ 0 ∧ b = 0 then 1 else 0

lemma d4Matrix_isSkew : IsSkew d4Matrix := by
  intro a b; fin_cases a <;> fin_cases b <;> simp [d4Matrix]

/-- **The `D₄` configuration with the signed alphabet has `e^η = (1 + √5)/2`**, as `A₂`: the valence
of the hub does not change the exponent. -/
theorem d4System_exp_homExponent :
    exp (signedSystem d4Matrix_isSkew).homExponent = goldenRatio := by
  have hK := d4Matrix_isSkew
  refine (signedSystem hK).exp_homExponent_eq_goldenRatio (signedSystem_lowerBound hK)
    (signedSystem_isSpherical hK) (signedSystem_directedConnected hK 0 ?_)
    (fun i => decide (i = 0)) (fun i k hik hp => ?_) (fun i k hik => ?_)
    (edgeHypotheses hK (i₀ := 0) (j₀ := 1) (by decide) 1 (by simp [d4Matrix]))
  · intro k hk
    fin_cases k <;> simp_all [d4Matrix]
  · rw [signedSystem_h_centre i k hik hK]
    fin_cases i <;> fin_cases k <;> simp_all [d4Matrix]
  · rw [signedSystem_h_centre i k hik hK]
    fin_cases i <;> fin_cases k <;> simp_all [d4Matrix]

lemma zero_isSkew : IsSkew (0 : Matrix (Fin 1) (Fin 1) ℤ) := fun _ _ => by simp

/-- **A single centre has multiplier one**, on the one-vertex lattice. -/
example : exp (signedSystem zero_isSkew).homExponent = 1 := by
  rw [HomTwistSystem.homExponent_eq_zero_of_subsingleton, exp_zero]

end K3TwistsTest.HeaviestEdgeModel
