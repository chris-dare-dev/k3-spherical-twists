/-
Copyright (c) 2026 Chris Dare. All rights reserved.
Released under the MIT license.
-/
import K3Twists.GroupTheory.GroupAction.TwistSystem

/-!
# The generator norm of a word and the counts between its centres

Let `H` be a twist system whose count is symmetric, `h(U, V) = h(V, U)` (Serre duality in a
2-Calabi–Yau category). A word is written by its *syllables* `g = s_r ⋯ s_1`, `s_i = T_{a_i}^{e_i}`
with centre `c_i = S_{c(a_i)}`, the syllable `s_1` acting first. For any object `G`,

  `h(G, g G) ≤ h(G, G) + ∑_i |e_i| h(G, c_i)² + ∑_{i < j} |e_i| |e_j| h(G, c_i) h(G, c_j)
      h(c_j, g_{(i,j)} c_i)`,

where `g_{(i,j)} = s_{j-1} ⋯ s_{i+1}` is the product of the syllables strictly between. So the
norm of any object along a word is governed by the counts between the centres of the word, taken
over all pairs of syllables. With `q = max_i h(G, c_i)` this is

  `h(G, g G) ≤ h(G, G) + q² ∑_i |e_i| + q² ∑_{i < j} |e_i| |e_j| h(c_j, g_{(i,j)} c_i)`.

The proof uses only the bound (U), its form for inverse letters (from symmetry), and
`T_S S = S[-1]` read through `h`; it does not use that the word is reduced, that consecutive
centres differ, or anything about the group.

## Main definitions

* `HomTwistSystem.sylWord`: the group element of a list of syllables `(a, e)`; the head acts last;
* `HomTwistSystem.crossSum`, `HomTwistSystem.normBound`: the right side of the inequality;
* `HomTwistSystem.pairSum`: `∑_{i < j} |e_i| |e_j| h(c_j, g_{(i,j)} c_i)`.

## Main results

* `HomTwistSystem.h_zpow_le`: **(U) for a power of a letter**,
  `h(U, T_a^e V) ≤ h(U, V) + |e| h(U, S) h(S, V)`;
* `HomTwistSystem.h_sylWord_le`: the bound (U) iterated syllable by syllable;
* `HomTwistSystem.h_generator_le`: the inequality with `h(G, c_i) h(G, c_j)`;
* `HomTwistSystem.h_generator_le_sq`: the inequality with `q²`.
-/

namespace HomTwistSystem

variable {G Obj ι α : Type*} [Group G] [MulAction G Obj] (H : HomTwistSystem G Obj ι α)

/-- With a symmetric count, a power of a letter does not change the count against its centre:
`h(S, T_a^e V) = h(S, V)`, `S = S_{c(a)}`. -/
theorem h_centre_zpow (hsym : ∀ U V, H.h U V = H.h V U) (a : α) (e : ℤ) (V : Obj) :
    H.h (H.S (H.c a)) (H.T a ^ e • V) = H.h (H.S (H.c a)) V := by
  have key : ∀ g : G, (∀ W, H.h W (g • H.S (H.c a)) = H.h W (H.S (H.c a))) →
      H.h (H.S (H.c a)) (g⁻¹ • V) = H.h (H.S (H.c a)) V := by
    intro g hg
    rw [H.h_smul_inv, hsym, hg, hsym]
  have hpow : ∀ n : ℕ, ∀ W, H.h W ((H.T a ^ n) • H.S (H.c a)) = H.h W (H.S (H.c a)) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      intro W
      rw [pow_succ', mul_smul, ← H.h_inv_smul, ih, H.h_inv_smul, H.h_twist_centre]
  have hpow' : ∀ n : ℕ, ∀ W, H.h W ((H.T a ^ n)⁻¹ • H.S (H.c a)) = H.h W (H.S (H.c a)) := by
    intro n W
    rw [H.h_smul_inv, ← hpow n ((H.T a ^ n) • W), H.h_smul]
  rcases Int.eq_nat_or_neg e with ⟨n, rfl | rfl⟩
  · have := key ((H.T a ^ n)⁻¹) (hpow' n)
    simpa using this
  · have := key (H.T a ^ n) (hpow n)
    simpa using this

/-- **The bound (U) for a power of a letter**: `h(U, T_a^e V) ≤ h(U, V) + |e| h(U, S) h(S, V)`,
`S = S_{c(a)}`; (U) iterated, with `T_S S = S[-1]` and symmetry. -/
theorem h_zpow_le (hsym : ∀ U V, H.h U V = H.h V U) (a : α) (e : ℤ) (U V : Obj) :
    H.h U (H.T a ^ e • V) ≤
      H.h U V + e.natAbs * (H.h U (H.S (H.c a)) * H.h (H.S (H.c a)) V) := by
  have hnat : ∀ (n : ℕ) (g : G), (∀ W Y, H.h W (g • Y) ≤
      H.h W Y + H.h W (H.S (H.c a)) * H.h (H.S (H.c a)) Y) →
      (∀ Y, H.h (H.S (H.c a)) (g • Y) = H.h (H.S (H.c a)) Y) →
      H.h U (g ^ n • V) ≤ H.h U V + n * (H.h U (H.S (H.c a)) * H.h (H.S (H.c a)) V) := by
    intro n g hg hc
    induction n with
    | zero => simp
    | succ n ih =>
      have h1 := hg U (g ^ n • V)
      have h2 : H.h (H.S (H.c a)) (g ^ n • V) = H.h (H.S (H.c a)) V := by
        clear h1 ih
        induction n with
        | zero => simp
        | succ n ihn => rw [pow_succ', mul_smul, hc, ihn]
      rw [pow_succ', mul_smul]
      rw [h2] at h1
      nlinarith
  rcases Int.eq_nat_or_neg e with ⟨n, rfl | rfl⟩
  · have := hnat n (H.T a) (fun W Y => H.upper a W Y) (fun Y => by
      simpa using H.h_centre_zpow hsym a 1 Y)
    simpa using this
  · have := hnat n (H.T a)⁻¹ (fun W Y => H.upper_inv hsym a W Y) (fun Y => by
      simpa using H.h_centre_zpow hsym a (-1) Y)
    simpa [Int.natAbs_neg, inv_pow, zpow_neg] using this

/-! ### Words written by syllables -/

/-- The group element of a list of syllables `(a, e) ↦ T_a^e`; the head acts last. -/
def sylWord : List (α × ℤ) → G
  | [] => 1
  | p :: l => H.T p.1 ^ p.2 * sylWord l

@[simp] lemma sylWord_nil : H.sylWord [] = 1 := rfl

lemma sylWord_cons (p : α × ℤ) (l : List (α × ℤ)) :
    H.sylWord (p :: l) = H.T p.1 ^ p.2 * H.sylWord l := rfl

/-- The leaf count of a syllable word: `∑_i |e_i| h(X, c_i) h(c_i, s_{i-1} ⋯ s_1 Y)`. -/
def runSum (X Y : Obj) : List (α × ℤ) → ℕ
  | [] => 0
  | p :: l => runSum X Y l +
      p.2.natAbs * (H.h X (H.S (H.c p.1)) * H.h (H.S (H.c p.1)) (H.sylWord l • Y))

/-- **The bound (U) iterated syllable by syllable**: `h(X, g Y) ≤ h(X, Y) + runSum`. -/
theorem h_sylWord_le (hsym : ∀ U V, H.h U V = H.h V U) (X Y : Obj) (l : List (α × ℤ)) :
    H.h X (H.sylWord l • Y) ≤ H.h X Y + H.runSum X Y l := by
  induction l with
  | nil => simp [runSum]
  | cons p l ih =>
    have h1 := H.h_zpow_le hsym p.1 p.2 X (H.sylWord l • Y)
    rw [sylWord_cons, mul_smul, runSum]
    omega

/-- The cross terms of one syllable `(a, e)` against the syllables `l` that act before it, `x`
the product of the syllables in between: `∑_j |e_j| h(G, c_j) h(S_a, x c_j)`. -/
def crossSum (Gobj : Obj) (a : α) : G → List (α × ℤ) → ℕ
  | _, [] => 0
  | x, q :: l => q.2.natAbs * (H.h Gobj (H.S (H.c q.1)) * H.h (H.S (H.c a)) (x • H.S (H.c q.1))) +
      crossSum Gobj a (x * H.T q.1 ^ q.2) l

/-- The right side of the inequality, without `h(G, G)`:
`∑_i |e_i| h(G, c_i) (h(G, c_i) + ∑_{j < i} |e_j| h(G, c_j) h(c_i, g_{(j,i)} c_j))`. -/
def normBound (Gobj : Obj) : List (α × ℤ) → ℕ
  | [] => 0
  | p :: l => normBound Gobj l +
      p.2.natAbs * (H.h Gobj (H.S (H.c p.1)) * (H.h Gobj (H.S (H.c p.1)) + H.crossSum Gobj p.1 1 l))

/-- The count of a centre against the inverse of a syllable word, expanded syllable by syllable. -/
theorem h_inv_sylWord_le (hsym : ∀ U V, H.h U V = H.h V U) (Gobj : Obj) (a : α) :
    ∀ (l : List (α × ℤ)) (x : G),
      H.h Gobj ((H.sylWord l)⁻¹ • x⁻¹ • H.S (H.c a)) ≤
        H.h Gobj (x⁻¹ • H.S (H.c a)) + H.crossSum Gobj a x l := by
  intro l
  induction l with
  | nil => intro x; simp [crossSum]
  | cons q l ih =>
    intro x
    have h1 := ih (x * H.T q.1 ^ q.2)
    have h2 := H.h_zpow_le hsym q.1 (-q.2) Gobj (x⁻¹ • H.S (H.c a))
    have e1 : (H.sylWord (q :: l))⁻¹ • x⁻¹ • H.S (H.c a) =
        (H.sylWord l)⁻¹ • (x * H.T q.1 ^ q.2)⁻¹ • H.S (H.c a) := by
      simp only [sylWord_cons, mul_inv_rev, mul_smul]
    have e2 : (x * H.T q.1 ^ q.2)⁻¹ • H.S (H.c a) = H.T q.1 ^ (-q.2) • x⁻¹ • H.S (H.c a) := by
      rw [mul_inv_rev, mul_smul, zpow_neg]
    have e3 : H.h (H.S (H.c q.1)) (x⁻¹ • H.S (H.c a)) = H.h (H.S (H.c a)) (x • H.S (H.c q.1)) := by
      rw [H.h_smul_inv, hsym]
    rw [e1, e2, crossSum]
    rw [e2] at h1
    rw [Int.natAbs_neg, e3] at h2
    omega

/-- **The generator norm and the centres**, with `h(G, c_i) h(G, c_j)`:
`h(G, g G) ≤ h(G, G) + normBound`. -/
theorem h_generator_le (hsym : ∀ U V, H.h U V = H.h V U) (Gobj : Obj) (l : List (α × ℤ)) :
    H.h Gobj (H.sylWord l • Gobj) ≤ H.h Gobj Gobj + H.normBound Gobj l := by
  induction l with
  | nil => simp [normBound]
  | cons p l ih =>
    have h1 := H.h_zpow_le hsym p.1 p.2 Gobj (H.sylWord l • Gobj)
    have h2 := H.h_inv_sylWord_le hsym Gobj p.1 l 1
    simp only [inv_one, one_smul] at h2
    have e : H.h (H.S (H.c p.1)) (H.sylWord l • Gobj) =
        H.h Gobj ((H.sylWord l)⁻¹ • H.S (H.c p.1)) := by
      rw [H.h_smul_inv, hsym]
    rw [sylWord_cons, mul_smul, normBound]
    rw [e] at h1
    have h3 : p.2.natAbs * (H.h Gobj (H.S (H.c p.1)) *
        H.h Gobj ((H.sylWord l)⁻¹ • H.S (H.c p.1))) ≤
        p.2.natAbs * (H.h Gobj (H.S (H.c p.1)) *
          (H.h Gobj (H.S (H.c p.1)) + H.crossSum Gobj p.1 1 l)) := by
      gcongr
    omega

/-! ### The form with `q = max_i h(G, c_i)` -/

/-- The cross terms without the counts against `G`: `∑_j |e_j| h(S_a, x c_j)`. -/
def crossSum₀ (a : α) : G → List (α × ℤ) → ℕ
  | _, [] => 0
  | x, q :: l => q.2.natAbs * H.h (H.S (H.c a)) (x • H.S (H.c q.1)) +
      crossSum₀ a (x * H.T q.1 ^ q.2) l

/-- `∑_{i < j} |e_i| |e_j| h(c_j, g_{(i,j)} c_i)`. -/
def pairSum : List (α × ℤ) → ℕ
  | [] => 0
  | p :: l => pairSum l + p.2.natAbs * H.crossSum₀ p.1 1 l

/-- `∑_i |e_i|`. -/
def expSum : List (α × ℤ) → ℕ
  | [] => 0
  | p :: l => expSum l + p.2.natAbs

lemma crossSum_le (Gobj : Obj) (q : ℕ) (a : α) :
    ∀ (l : List (α × ℤ)) (x : G), (∀ p ∈ l, H.h Gobj (H.S (H.c p.1)) ≤ q) →
      H.crossSum Gobj a x l ≤ q * H.crossSum₀ a x l := by
  intro l
  induction l with
  | nil => intro x _; simp [crossSum, crossSum₀]
  | cons p l ih =>
    intro x hq
    rw [crossSum, crossSum₀]
    have h1 := ih (x * H.T p.1 ^ p.2) (fun r hr => hq r (List.mem_cons_of_mem _ hr))
    have h2 := hq p List.mem_cons_self
    have h3 : p.2.natAbs * (H.h Gobj (H.S (H.c p.1)) * H.h (H.S (H.c a)) (x • H.S (H.c p.1))) ≤
        q * (p.2.natAbs * H.h (H.S (H.c a)) (x • H.S (H.c p.1))) := by
      calc _ = H.h Gobj (H.S (H.c p.1)) *
            (p.2.natAbs * H.h (H.S (H.c a)) (x • H.S (H.c p.1))) := by ring
        _ ≤ _ := Nat.mul_le_mul_right _ h2
    rw [mul_add]
    omega

lemma normBound_le (Gobj : Obj) (q : ℕ) :
    ∀ l : List (α × ℤ), (∀ p ∈ l, H.h Gobj (H.S (H.c p.1)) ≤ q) →
      H.normBound Gobj l ≤ q ^ 2 * expSum l + q ^ 2 * H.pairSum l := by
  intro l
  induction l with
  | nil => intro _; simp [normBound, expSum, pairSum]
  | cons p l ih =>
    intro hq
    rw [normBound, expSum, pairSum]
    have h1 := ih (fun r hr => hq r (List.mem_cons_of_mem _ hr))
    have h2 := hq p List.mem_cons_self
    have h3 := H.crossSum_le Gobj q p.1 l 1 (fun r hr => hq r (List.mem_cons_of_mem _ hr))
    have h4 : p.2.natAbs * (H.h Gobj (H.S (H.c p.1)) *
        (H.h Gobj (H.S (H.c p.1)) + H.crossSum Gobj p.1 1 l)) ≤
        p.2.natAbs * (q * (q + q * H.crossSum₀ p.1 1 l)) := by
      gcongr
    have h5 : p.2.natAbs * (q * (q + q * H.crossSum₀ p.1 1 l)) =
        q ^ 2 * p.2.natAbs + q ^ 2 * (p.2.natAbs * H.crossSum₀ p.1 1 l) := by ring
    nlinarith

/-- **The generator norm is bounded by the counts between the centres.** For a symmetric twist
system, any object `G` and a word `g = s_r ⋯ s_1` with syllables `T_{a_i}^{e_i}`, if
`h(G, c_i) ≤ q` for every syllable then
`h(G, g G) ≤ h(G, G) + q² ∑_i |e_i| + q² ∑_{i < j} |e_i| |e_j| h(c_j, g_{(i,j)} c_i)`. -/
theorem h_generator_le_sq (hsym : ∀ U V, H.h U V = H.h V U) (Gobj : Obj) (q : ℕ)
    (l : List (α × ℤ)) (hq : ∀ p ∈ l, H.h Gobj (H.S (H.c p.1)) ≤ q) :
    H.h Gobj (H.sylWord l • Gobj) ≤ H.h Gobj Gobj + q ^ 2 * expSum l + q ^ 2 * H.pairSum l := by
  have := H.h_generator_le hsym Gobj l
  have := H.normBound_le Gobj q l hq
  omega

end HomTwistSystem
