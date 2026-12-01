/-
Copyright (c) 2026 Chris Dare. All rights reserved.
Released under the MIT license.
-/
import K3TwistsTest.SkewTwistModel
import K3Twists.GroupTheory.GroupAction.TwistSystem.LongSyllables

/-!
# The spherical skew model: a consistency model of `DoublePlaneRunSystem`

The skew model of `K3TwistsTest/SkewTwistModel.lean` (vectors of `ℤ²`, the deck representation
`ρ(T_i) v = v - det(v_i, v) v_i`, the centres `v_c = (1, 3c)`) with the count

  `h(u, v) = |det(u, v)| + 2 [u = ±v]`.

The added term makes the centres spherical, `h(v_c, v_c) = 2`, and the counts between the centres
are then those of the line bundles `𝒪, L, L²` of a double plane: `h(v_a, v_b) = 3 |a - b|` for
`a ≠ b`. The run bound still holds with no hypothesis, and the freeness field holds by ping-pong
(`DoublePlaneDeck.ivl_rep_mk_neg`): for a reduced word `x` that does not end at `b`, `ρ(x) v_b`
lies in the open interval of slopes of the first letter of `x`, which contains no slope of a
centre. So
`DoublePlaneRunSystem` has a model (`sphericalSkewSystem`), and its theorems, the cone conditions,
the column share, the weak reverse triangle inequality and the law with `1/331`, apply to it.

Built by `lake test`.
-/

open Matrix DoublePlaneDeck Syllables K3TwistsTest.SkewTwistModel
open scoped MatrixGroups

namespace K3TwistsTest.SphericalSkewModel

/-- `u = ±v`. -/
def PM (u v : SkewObj) : Prop := u = v ∨ u = -v

instance : DecidableRel PM := fun _ _ => by unfold PM; infer_instance

/-- The count `|det(u, v)| + 2 [u = ±v]`. -/
def hs (u v : SkewObj) : ℕ := (det2 u v).natAbs + if PM u v then 2 else 0

lemma smul_neg' (g : FreeGroup (Fin 3)) (v : SkewObj) : g • (-v) = -(g • v) := by
  rw [smul_def, smul_def, mulVec_neg]

lemma pm_smul (g : FreeGroup (Fin 3)) (u v : SkewObj) : PM (g • u) (g • v) ↔ PM u v := by
  unfold PM
  rw [← smul_neg', smul_left_cancel_iff, smul_left_cancel_iff]

lemma pm_comm (u v : SkewObj) : PM u v ↔ PM v u := by
  unfold PM
  constructor <;> rintro (h | h) <;> [left; right; left; right] <;> rw [h] <;> simp

lemma pm_neg_left (u v : SkewObj) : PM (-u) v ↔ PM u v := by
  unfold PM
  rw [neg_eq_iff_eq_neg, neg_eq_iff_eq_neg, neg_neg]
  exact or_comm

lemma pm_neg_right (u v : SkewObj) : PM u (-v) ↔ PM u v := by
  rw [pm_comm, pm_neg_left, pm_comm]

lemma det2_eq_zero_of_pm {u v : SkewObj} (h : PM u v) : det2 u v = 0 := by
  rcases h with rfl | rfl
  · exact det2_self u
  · rw [det2_neg_left, det2_self, neg_zero]

lemma natAbs_le_hs (u v : SkewObj) : (det2 u v).natAbs ≤ hs u v := Nat.le_add_right _ _

lemma hs_of_not_pm {u v : SkewObj} (h : ¬ PM u v) : hs u v = (det2 u v).natAbs := by
  simp [hs, h]

/-- A run fixes the vectors `w` with `det(v_i, w) = 0`. -/
lemma zpow_smul_of_det2_eq_zero (i : Fin 3) (N : ℤ) {w : SkewObj} (h : det2 (centre i) w = 0) :
    (FreeGroup.of i) ^ N • w = w := by
  rw [zpow_smul, h, mul_zero, zero_smul, sub_zero]

/-- The count is symmetric. -/
lemma hs_symm (u v : SkewObj) : hs u v = hs v u := by
  simp only [hs, det2_comm u v, Int.natAbs_neg, pm_comm v u]

/-- If `u = ±T_i^N v` and `v ≠ ±u`, then `det(u, v_i) ≠ 0` and `det(v_i, v) ≠ 0`. -/
lemma det2_ne_zero_of_pm_zpow {i : Fin 3} {N : ℤ} {u v : SkewObj}
    (h : PM u ((FreeGroup.of i) ^ N • v)) (huv : ¬ PM u v) :
    det2 u (centre i) ≠ 0 ∧ det2 (centre i) v ≠ 0 := by
  constructor
  · intro hu
    have hfix : (FreeGroup.of i) ^ N • u = u := by
      apply zpow_smul_of_det2_eq_zero
      rw [det2_comm, hu, neg_zero]
    apply huv
    rcases h with h | h
    · left
      apply smul_left_cancel ((FreeGroup.of i) ^ N)
      rw [hfix, ← h]
    · right
      apply smul_left_cancel ((FreeGroup.of i) ^ N)
      rw [hfix, smul_neg', ← neg_neg u, ← h, neg_neg]
  · intro hv
    rw [zpow_smul_of_det2_eq_zero i N hv] at h
    exact huv h

/-- The spherical skew model as a twist system. -/
def sphericalSystem : HomTwistSystem (FreeGroup (Fin 3)) SkewObj (Fin 3) (Fin 3) where
  S := centre
  T := FreeGroup.of
  c := id
  h := hs
  h_smul g u v := by simp only [hs, det2_smul, pm_smul]
  upper a U V := by
    show hs U (FreeGroup.of a • V) ≤ hs U V + hs U (centre a) * hs (centre a) V
    have e := signed_zpow a 1 U V
    rw [zpow_one, one_mul] at e
    have hm : (det2 U (centre a) * det2 (centre a) V).natAbs ≤
        hs U (centre a) * hs (centre a) V := by
      rw [Int.natAbs_mul]
      exact Nat.mul_le_mul (natAbs_le_hs _ _) (natAbs_le_hs _ _)
    by_cases hp : PM U (FreeGroup.of a • V)
    · have h0 := det2_eq_zero_of_pm hp
      have hle : hs U (FreeGroup.of a • V) = 2 := by simp [hs, hp, h0]
      rw [hle]
      by_cases huv : PM U V
      · have : hs U V = (det2 U V).natAbs + 2 := by simp [hs, huv]
        omega
      · have hne := det2_ne_zero_of_pm_zpow (N := 1) (by rwa [zpow_one]) huv
        have h1 : 1 ≤ (det2 U (centre a) * det2 (centre a) V).natAbs := by
          rw [Int.natAbs_mul]
          exact Nat.mul_le_mul (Int.natAbs_pos.2 hne.1) (Int.natAbs_pos.2 hne.2)
        have hd : det2 U V = det2 U (centre a) * det2 (centre a) V := by linarith
        have h2 := natAbs_le_hs U V
        rw [hd] at h2
        omega
    · rw [hs_of_not_pm hp, e]
      have := Int.natAbs_sub_le (det2 U V) (det2 U (centre a) * det2 (centre a) V)
      have := natAbs_le_hs U V
      omega
  h_twist_centre a U := by
    show hs U (FreeGroup.of a • centre a) = hs U (centre a)
    rw [← zpow_one (FreeGroup.of a), zpow_smul_of_det2_eq_zero a 1 (det2_self _)]

lemma isShift_iff_pm (u : SkewObj) (i : Fin 3) : IsShift u i ↔ PM u (centre i) := Iff.rfl

/-- The spherical skew model with the run bound. -/
def sphericalRunSystem : RunTwistSystem (FreeGroup (Fin 3)) SkewObj (Fin 3) (Fin 3) where
  toHomTwistSystem := sphericalSystem
  IsShift := IsShift
  isShift_centre i := Or.inl rfl
  h_shift_left := by
    intro U i W hU
    show hs U W = hs (centre i) W
    rcases hU with rfl | rfl
    · rfl
    · simp only [hs, det2_neg_left, Int.natAbs_neg, pm_neg_left]
  h_shift_right := by
    intro U i W hU
    show hs W U = hs W (centre i)
    rcases hU with rfl | rfl
    · rfl
    · simp only [hs, det2_neg_right, Int.natAbs_neg, pm_neg_right]
  isShift_zpow_smul_iff a N U := skewRunSystem.isShift_zpow_smul_iff a N U
  run_bound a N U V hU hV := by
    change |(hs U ((FreeGroup.of a) ^ N • V) : ℤ) -
      N.natAbs * (hs U (centre a) * hs (centre a) V)| ≤ hs U V
    have hUa : ¬ PM U (centre a) := hU
    have hVa : ¬ PM (centre a) V := by rw [pm_comm]; exact hV
    rw [hs_of_not_pm hUa, hs_of_not_pm hVa]
    have e := signed_zpow a N U V
    set A := det2 U (centre a)
    set B := det2 (centre a) V
    set d := det2 U V
    have key : (N.natAbs : ℤ) * ((A.natAbs : ℤ) * (B.natAbs : ℤ)) = |N * A * B| := by
      simp only [Int.natCast_natAbs, abs_mul]
      ring
    rw [key]
    by_cases hp : PM U ((FreeGroup.of a) ^ N • V)
    · have h0 := det2_eq_zero_of_pm hp
      rw [e] at h0
      have hle : hs U ((FreeGroup.of a) ^ N • V) = 2 := by simp [hs, hp, e, h0]
      rw [hle]
      by_cases huv : PM U V
      · have : hs U V = d.natAbs + 2 := by simp [hs, huv, d]
        rw [this]
        have hd0 : d = 0 := det2_eq_zero_of_pm huv
        have hN : N * A * B = 0 := by linarith
        rw [hN, hd0]
        simp
      · have hne := det2_ne_zero_of_pm_zpow hp huv
        have hs' : hs U V = d.natAbs := hs_of_not_pm huv
        rw [hs']
        have hd : d = N * A * B := by linarith
        have hN : N ≠ 0 := by
          rintro rfl
          apply huv
          simpa using hp
        have hd0 : d ≠ 0 := by
          rw [hd]
          exact mul_ne_zero (mul_ne_zero hN hne.1) hne.2
        rw [← hd, Int.natCast_natAbs]
        have : (1 : ℤ) ≤ |d| := Int.one_le_abs hd0
        rw [abs_le]
        constructor <;> push_cast <;> linarith
    · rw [hs_of_not_pm hp, Int.natCast_natAbs, e]
      have := abs_abs_sub_abs_le_abs_sub (d - N * A * B) (-(N * A * B))
      rw [abs_neg, sub_neg_eq_add, sub_add_cancel] at this
      have h2 : (d.natAbs : ℤ) ≤ hs U V := by exact_mod_cast natAbs_le_hs U V
      rw [Int.natCast_natAbs] at h2
      linarith

/-! ### Freeness by ping-pong -/

/-- The letters of a word by syllables. -/
def expand : List (Fin 3 × ℤ) → List (Fin 3 × Bool)
  | [] => []
  | s :: w => List.replicate s.2.natAbs (s.1, decide (0 < s.2)) ++ expand w

lemma expand_append (w w' : List (Fin 3 × ℤ)) : expand (w ++ w') = expand w ++ expand w' := by
  induction w with
  | nil => rfl
  | cons s w ih => simp [expand, ih]

lemma mk_replicate (x : Fin 3 × Bool) (k : ℕ) :
    FreeGroup.mk (List.replicate k x) = FreeGroup.mk [x] ^ k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [List.replicate_succ, pow_succ', ← ih, FreeGroup.mul_mk]
    rfl

lemma mk_replicate_syllable (a : Fin 3) (n : ℤ) :
    FreeGroup.mk (List.replicate n.natAbs (a, decide (0 < n))) = FreeGroup.of a ^ n := by
  rw [mk_replicate]
  rcases lt_trichotomy n 0 with hn | rfl | hn
  · have hd : decide (0 < n) = false := by simp; omega
    rw [hd]
    have : FreeGroup.mk [(a, false)] = (FreeGroup.of a)⁻¹ := by
      rw [FreeGroup.of, FreeGroup.inv_mk]
      rfl
    rw [this, inv_pow, ← zpow_natCast, ← zpow_neg]
    congr 1
    omega
  · simp
  · have hd : decide (0 < n) = true := by simp; omega
    rw [hd]
    rw [show FreeGroup.mk [(a, true)] = FreeGroup.of a from rfl, ← zpow_natCast]
    congr 1
    omega

lemma mk_expand (w : List (Fin 3 × ℤ)) :
    FreeGroup.mk (expand w) = (w.map fun s => FreeGroup.of s.1 ^ s.2).prod := by
  induction w with
  | nil => rfl
  | cons s w ih =>
    rw [expand, ← FreeGroup.mul_mk, ih, mk_replicate_syllable, List.map_cons, List.prod_cons]

lemma head?_expand {w : List (Fin 3 × ℤ)} (hw : ∀ s ∈ w, s.2 ≠ 0) :
    ∀ y ∈ (expand w).head?, ∃ t ∈ w.head?, y.1 = t.1 := by
  cases w with
  | nil => simp [expand]
  | cons s w =>
    intro y hy
    have hs : s.2.natAbs ≠ 0 := by simpa using hw s (List.mem_cons_self ..)
    simp only [expand, List.head?_append, List.head?_replicate, hs, ↓reduceIte, Option.some_or,
      Option.mem_def, Option.some.injEq] at hy
    exact ⟨s, rfl, by rw [← hy]⟩

lemma isReduced_expand {w : List (Fin 3 × ℤ)} (hw : IsReduced w) :
    FreeGroup.IsReduced (expand w) := by
  induction w with
  | nil => exact List.isChain_nil
  | cons s w ih =>
    rw [isReduced_cons] at hw
    obtain ⟨hst, -, hw'⟩ := hw
    unfold FreeGroup.IsReduced
    rw [expand, List.isChain_append]
    refine ⟨List.isChain_replicate_of_rel _ fun _ => rfl, ih hw', ?_⟩
    intro x hx y hy h
    rw [List.getLast?_replicate] at hx
    split_ifs at hx
    · simp at hx
    obtain ⟨t, ht, hyt⟩ := head?_expand hw'.2 y hy
    simp only [Option.mem_def, Option.some.injEq] at hx
    subst hx
    exact absurd ⟨t, ht, by rw [← hyt, ← h]⟩ hst

/-- The interval forms do not see the sign of a vector. -/
lemma ivl_neg (l : Fin 3 × Bool) (w : Fin 2 → ℤ) : ivl l (-w) = ivl l w := by
  rcases l with ⟨i, b⟩
  fin_cases i <;> cases b <;> simp [ivl] <;> ring

lemma centre_pm_centre {k b : Fin 3} (h : PM (centre k) (centre b)) : k = b := by
  fin_cases k <;> fin_cases b <;> simp_all [PM, centre, vc, funext_iff, Fin.forall_fin_two]

/-- **Freeness in the skew model.** For a reduced word `x` that does not end at `b`, `x⁻¹ v_k` is
`±v_b` only if `x` is empty and `k = b`. -/
theorem isShift_free (w : List (Fin 3 × ℤ)) (b k : Fin 3) (hw : IsReduced w)
    (hb : ¬ EndsAt w b)
    (h : IsShift ((w.map fun s => FreeGroup.of s.1 ^ s.2).prod⁻¹ • centre k) b) :
    w = [] ∧ k = b := by
  rcases List.eq_nil_or_concat w with rfl | ⟨w', s, rfl⟩
  · simp only [List.map_nil, List.prod_nil, inv_one, one_smul] at h
    exact ⟨rfl, centre_pm_centre h⟩
  exfalso
  rw [List.concat_eq_append] at hw hb h
  rw [endsAt_append_singleton] at hb
  have hs0 : s.2 ≠ 0 := ((isReduced_append_singleton w' s).1 hw).2.2
  set g := ((w' ++ [s]).map fun s => FreeGroup.of s.1 ^ s.2).prod
  -- `ρ(g) v_b = ±v_k`
  have hgb : PM (g • centre b) (centre k) := by
    rcases h with h | h
    · left; rw [← h, smul_inv_smul]
    · right
      have h' := congrArg (g • ·) h
      simp only [smul_inv_smul, smul_neg'] at h'
      rw [h', neg_neg]
  -- the letters of `w' ++ [s]`
  have hlast : (expand (w' ++ [s])).getLast? = some (s.1, decide (0 < s.2)) := by
    have hn : s.2.natAbs ≠ 0 := by simpa using hs0
    rw [expand_append, List.getLast?_append]
    simp [expand, List.getLast?_replicate, hn]
  obtain ⟨l, L, hlL⟩ : ∃ l L, expand (w' ++ [s]) = l :: L := by
    rcases h' : expand (w' ++ [s]) with _ | ⟨l, L⟩
    · rw [h'] at hlast; simp at hlast
    · exact ⟨l, L, rfl⟩
  have hred : FreeGroup.IsReduced (l :: L) := hlL ▸ isReduced_expand hw
  have hc : ((l :: L).getLast (List.cons_ne_nil _ _)).1 ≠ b := by
    have h1 : (l :: L).getLast? = some (s.1, decide (0 < s.2)) := hlL ▸ hlast
    rw [List.getLast?_eq_some_getLast (List.cons_ne_nil _ _)] at h1
    rw [Option.some.inj h1]
    exact hb
  have key := ivl_rep_mk_neg b L l hred hc
  rw [← hlL, mk_expand] at key
  have hgv : (rep g : Matrix (Fin 2) (Fin 2) ℤ) *ᵥ vc b = g • centre b := rfl
  rw [hgv] at key
  rcases hgb with h' | h'
  · rw [h'] at key
    exact absurd (ivl_vc_nonneg l k) (not_le.2 key)
  · rw [h', ivl_neg] at key
    exact absurd (ivl_vc_nonneg l k) (not_le.2 key)

/-- **The consistency model of `DoublePlaneRunSystem`.** -/
def sphericalSkewSystem : DoublePlaneRunSystem (FreeGroup (Fin 3)) SkewObj where
  toRunTwistSystem := sphericalRunSystem
  c_eq _ := rfl
  h_symm := hs_symm
  h_centres a b := by
    show hs (centre a) (centre b) = doublePlaneCount a b
    fin_cases a <;> fin_cases b <;> decide
  isShift_free := isShift_free

/-- The law for long syllables holds in the model, for instance at `T₀³ · T₁⁻³ T₂³`. -/
example : (sphericalSkewSystem.centreNorm (sphericalSkewSystem.sylWord [(0, 3)]) : ℝ) *
      sphericalSkewSystem.centreNorm (sphericalSkewSystem.sylWord [(1, -3), (2, 3)]) ≤
    331 * sphericalSkewSystem.centreNorm
      (sphericalSkewSystem.sylWord [(0, 3)] * sphericalSkewSystem.sylWord [(1, -3), (2, 3)]) := by
  refine sphericalSkewSystem.law_between_syllables (b := 1) ?_ ?_ ?_ ?_ (by simp) (by decide)
  · simp [IsLong, Syllables.IsReduced]
  · simp [IsLong, Syllables.IsReduced]
  · simp [EndsAt]
  · simp [StartsAt]

end K3TwistsTest.SphericalSkewModel
