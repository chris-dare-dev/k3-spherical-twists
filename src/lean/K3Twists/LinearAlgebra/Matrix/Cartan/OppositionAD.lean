/-
Copyright (c) 2026 Chris Dare. All rights reserved.
Released under the MIT license.
-/
import K3Twists.LinearAlgebra.Matrix.Cartan.Opposition

/-!
# The matrices `(1 + ι) C⁻¹` of the types `A` and `D`

Let `C` be the Cartan matrix of a simply laced Dynkin diagram and `ι` its opposition involution.
For the exceptional types the matrix `P = (1 + ι) C⁻¹` is certified entry by entry in
`LinearAlgebra/Matrix/Cartan/Opposition.lean`. Here it is given in closed form for the two
infinite families, for every rank, by exhibiting `P` with `C P = 1 + J`, `J` the permutation
matrix of `ι`; `P` has nonnegative integer entries, so `(1 + ι) C⁻¹ f` is a vector of nonnegative
integers for every `f ∈ ℕ^I` (`CartanMatrix.oppositionMatrix_mulVec_nonneg`).

* Type `A` (Mathlib's `CartanMatrix.A n`, of rank `n` with nodes `0, …, n - 1` on a path): `ι` is
  the reflection `a ↦ n - 1 - a` and `P_{ab} = min(a + 1, b + 1, n - a, n - b)`
  (`CartanMatrix.A_mul_oppositionMatrixA`). In each column `b`, `P_{·b}` is the tent
  `min(a + 1, n - a)` cut off at the height `min(b + 1, n - b)`, whose second difference is
  `1` at `b` and at `ι b`.
* Type `D` (Mathlib's `CartanMatrix.D n`, `n ≥ 3`, with a path `0, …, n - 3` and the two leaves
  `n - 2`, `n - 1` attached to `n - 3`): `ι` is the identity for `n` even and exchanges the two
  leaves for `n` odd; `P_{ab} = 2 min(a + 1, b + 1)` on the path, `P_{a ℓ} = P_{ℓ a} = a + 1` for a
  path node `a` and a leaf `ℓ`, and on the leaves `n/2` on and `(n - 2)/2` off the diagonal for
  `n` even, `(n - 1)/2` for `n` odd (`CartanMatrix.D_mul_oppositionMatrixD`).

The longest element of the Weyl group and the identification of `(1 + ι) C⁻¹ f` with the
coordinates of `λ - w₀ λ`, `⟨λ, α_i^∨⟩ = f_i`, are not formalized here.
-/

namespace CartanMatrix

open Matrix

/-! ### Rows of a tridiagonal matrix -/

/-- A sum over `Fin n` of the values at one integer position. -/
lemma sum_ite_val_eq {n : ℕ} (g : ℤ → ℤ) (m : ℤ) :
    ∑ k : Fin n, (if ((k : ℕ) : ℤ) = m then g k else 0) = if 0 ≤ m ∧ m < n then g m else 0 := by
  split_ifs with h
  · rw [Finset.sum_eq_single ⟨m.toNat, by omega⟩]
    · simp [Int.toNat_of_nonneg h.1]
    · intro b _ hb
      rw [ite_eq_right_iff]
      intro hbm
      exact absurd (Fin.ext (by simp; omega)) hb
    · simp
  · exact Finset.sum_eq_zero fun k _ => by
      rw [ite_eq_right_iff]
      intro hk
      omega

/-- A sum over `Fin n` of the values at one integer position, under a condition. -/
lemma sum_ite_ite_val_eq {n : ℕ} (p : Prop) [Decidable p] (g : ℤ → ℤ) (m : ℤ) :
    ∑ k : Fin n, (if p then (if ((k : ℕ) : ℤ) = m then g k else 0) else 0) =
      if p then (if 0 ≤ m ∧ m < n then g m else 0) else 0 := by
  rw [Finset.sum_ite_irrel, sum_ite_val_eq, Finset.sum_const_zero]

/-- **The rows of `A n`**: for `g` vanishing at `-1` and `n`,
`∑_k (A n)_{ik} g(k) = 2 g(i) - g(i - 1) - g(i + 1)`. -/
lemma A_mul_apply (n : ℕ) (g : ℤ → ℤ) (h0 : g (-1) = 0) (hn : g n = 0) (i : Fin n) :
    ∑ k : Fin n, A n i k * g k = 2 * g i - g (i - 1) - g (i + 1) := by
  have hpt : ∀ k : Fin n, A n i k * g k =
      2 * (if ((k : ℕ) : ℤ) = i then g k else 0) -
        (if ((k : ℕ) : ℤ) = (i : ℤ) - 1 then g k else 0) -
        (if ((k : ℕ) : ℤ) = (i : ℤ) + 1 then g k else 0) := by
    intro k
    simp only [A, of_apply, Fin.ext_iff]
    split_ifs <;> first | ring1 | (exfalso; omega)
  rw [Finset.sum_congr rfl fun k _ => hpt k, Finset.sum_sub_distrib, Finset.sum_sub_distrib,
    ← Finset.mul_sum, sum_ite_val_eq, sum_ite_val_eq, sum_ite_val_eq]
  have e₀ : (0 ≤ ((i : ℕ) : ℤ) ∧ ((i : ℕ) : ℤ) < n) := ⟨by omega, by omega⟩
  rw [ite_eq_left_of_eq_true _ _ (eq_true e₀)]
  congr 1
  · congr 1
    split_ifs with h
    · rfl
    · rw [show ((i : ℕ) : ℤ) - 1 = -1 by omega, h0]
  · split_ifs with h
    · rfl
    · rw [show ((i : ℕ) : ℤ) + 1 = n by omega, hn]

/-! ### Type `A` -/

/-- The permutation matrix of the opposition involution `a ↦ n - 1 - a` of `A n`. -/
def oppositionA (n : ℕ) : Matrix (Fin n) (Fin n) ℤ :=
  of fun a b => if (a : ℕ) + b + 1 = n then 1 else 0

/-- The extension `P(a, b) = min(a + 1, b + 1, n - a, n - b)` of `(1 + ι) C⁻¹` for `A n` to
integer arguments. -/
def oppositionEntryA (n : ℤ) (a b : ℤ) : ℤ := min (min (a + 1) (n - a)) (min (b + 1) (n - b))

/-- `(1 + ι) C⁻¹` for `A n`: `P_{ab} = min(a + 1, b + 1, n - a, n - b)`. -/
def oppositionMatrixA (n : ℕ) : Matrix (Fin n) (Fin n) ℤ :=
  of fun a b => oppositionEntryA n a b

/-- **`C P = 1 + J` for `A n`**, every `n`. -/
theorem A_mul_oppositionMatrixA (n : ℕ) : A n * oppositionMatrixA n = 1 + oppositionA n := by
  ext i j
  rw [Matrix.mul_apply]
  have h := A_mul_apply n (fun a => oppositionEntryA n a j)
    (by simp only [oppositionEntryA]; omega) (by simp only [oppositionEntryA]; omega) i
  simp only [oppositionMatrixA, of_apply]
  rw [h]
  simp only [Matrix.add_apply, Matrix.one_apply, oppositionA, of_apply, oppositionEntryA,
    Fin.ext_iff]
  split_ifs <;> omega

theorem oppositionMatrixA_nonneg (n : ℕ) (i j : Fin n) : 0 ≤ oppositionMatrixA n i j := by
  simp only [oppositionMatrixA, of_apply, oppositionEntryA]
  omega

/-! ### Type `D` -/

/-- The entries of `D n`, `n ≥ 3`, in terms of the positions. -/
lemma D_apply_mk (n : ℕ) (hn : 3 ≤ n) (a c : ℕ) (ha : a < n) (hc : c < n) :
    D n ⟨a, ha⟩ ⟨c, hc⟩ = if a = c then 2 else if a + 1 = c ∧ c + 2 < n then -1
      else if c + 1 = a ∧ a + 2 < n then -1
      else if a + 3 = n ∧ (c + 2 = n ∨ c + 1 = n) then -1
      else if c + 3 = n ∧ (a + 2 = n ∨ a + 1 = n) then -1 else 0 := by
  simp only [D, of_apply, Fin.mk.injEq]
  rw [ite_eq_right_of_eq_false _ _ (eq_false (show ¬ n ≤ 2 by omega))]

/-- A value at a position in `[-1, n)`, read off the sum over `Fin n`, for `g` vanishing at
`-1`. -/
lemma ite_val_eq_self {n : ℕ} (g : ℤ → ℤ) (h0 : g (-1) = 0) {m : ℤ} (hm : -1 ≤ m)
    (hm' : m < n) : (if 0 ≤ m ∧ m < n then g m else 0) = g m := by
  split_ifs with h
  · rfl
  · rw [show m = -1 by omega, h0]

/-- **The rows of `D n` on the path**, `i + 3 < n`: `2 g(i) - g(i - 1) - g(i + 1)`. -/
lemma D_mul_apply_path (n : ℕ) (hn : 3 ≤ n) (g : ℤ → ℤ) (h0 : g (-1) = 0) (i : Fin n)
    (hi : (i : ℕ) + 3 < n) :
    ∑ k : Fin n, D n i k * g k = 2 * g i - g (i - 1) - g (i + 1) := by
  obtain ⟨a, ha⟩ := i
  have hpt : ∀ k : Fin n, D n ⟨a, ha⟩ k * g k =
      2 * (if ((k : ℕ) : ℤ) = a then g k else 0) -
        (if ((k : ℕ) : ℤ) = (a : ℤ) - 1 then g k else 0) -
        (if ((k : ℕ) : ℤ) = (a : ℤ) + 1 then g k else 0) := by
    rintro ⟨c, hc⟩
    rw [D_apply_mk n hn a c ha hc]
    simp only at hi ⊢
    split_ifs <;> first | ring1 | (exfalso; omega)
  simp only at hi ⊢
  rw [Finset.sum_congr rfl fun k _ => hpt k, Finset.sum_sub_distrib, Finset.sum_sub_distrib,
    ← Finset.mul_sum, sum_ite_val_eq, sum_ite_val_eq, sum_ite_val_eq,
    ite_val_eq_self g h0 (by omega) (by omega), ite_val_eq_self g h0 (by omega) (by omega),
    ite_val_eq_self g h0 (by omega) (by omega)]

/-- **The row of `D n` at the branch node** `n - 3`:
`2 g(n - 3) - g(n - 4) - g(n - 2) - g(n - 1)`. -/
lemma D_mul_apply_branch (n : ℕ) (hn : 3 ≤ n) (g : ℤ → ℤ) (h0 : g (-1) = 0) (i : Fin n)
    (hi : (i : ℕ) + 3 = n) :
    ∑ k : Fin n, D n i k * g k = 2 * g i - g (i - 1) - g (n - 2) - g (n - 1) := by
  obtain ⟨a, ha⟩ := i
  have hpt : ∀ k : Fin n, D n ⟨a, ha⟩ k * g k =
      2 * (if ((k : ℕ) : ℤ) = a then g k else 0) -
        (if ((k : ℕ) : ℤ) = (a : ℤ) - 1 then g k else 0) -
        (if ((k : ℕ) : ℤ) = (n : ℤ) - 2 then g k else 0) -
        (if ((k : ℕ) : ℤ) = (n : ℤ) - 1 then g k else 0) := by
    rintro ⟨c, hc⟩
    rw [D_apply_mk n hn a c ha hc]
    simp only at hi ⊢
    split_ifs <;> first | ring1 | (exfalso; omega)
  simp only at hi ⊢
  rw [Finset.sum_congr rfl fun k _ => hpt k, Finset.sum_sub_distrib, Finset.sum_sub_distrib,
    Finset.sum_sub_distrib, ← Finset.mul_sum, sum_ite_val_eq, sum_ite_val_eq, sum_ite_val_eq,
    sum_ite_val_eq, ite_val_eq_self g h0 (by omega) (by omega),
    ite_val_eq_self g h0 (by omega) (by omega), ite_val_eq_self g h0 (by omega) (by omega),
    ite_val_eq_self g h0 (by omega) (by omega)]

/-- **The rows of `D n` at the two leaves** `n - 2`, `n - 1`: `2 g(i) - g(n - 3)`. -/
lemma D_mul_apply_leaf (n : ℕ) (hn : 3 ≤ n) (g : ℤ → ℤ) (h0 : g (-1) = 0) (i : Fin n)
    (hi : n ≤ (i : ℕ) + 2) :
    ∑ k : Fin n, D n i k * g k = 2 * g i - g (n - 3) := by
  obtain ⟨a, ha⟩ := i
  have hpt : ∀ k : Fin n, D n ⟨a, ha⟩ k * g k =
      2 * (if ((k : ℕ) : ℤ) = a then g k else 0) -
        (if ((k : ℕ) : ℤ) = (n : ℤ) - 3 then g k else 0) := by
    rintro ⟨c, hc⟩
    rw [D_apply_mk n hn a c ha hc]
    simp only at hi ⊢
    split_ifs <;> first | ring1 | (exfalso; omega)
  simp only at hi ⊢
  rw [Finset.sum_congr rfl fun k _ => hpt k, Finset.sum_sub_distrib, ← Finset.mul_sum,
    sum_ite_val_eq, sum_ite_val_eq, ite_val_eq_self g h0 (by omega) (by omega),
    ite_val_eq_self g h0 (by omega) (by omega)]

/-- The opposition involution of `D n` on positions: the identity for `n` even, the exchange of
the leaves `n - 2` and `n - 1` for `n` odd. -/
def oppositionPosD (n : ℕ) (a : ℕ) : ℕ := if n % 2 = 1 ∧ n - 2 ≤ a then 2 * n - 3 - a else a

/-- The permutation matrix of the opposition involution of `D n`. -/
def oppositionD (n : ℕ) : Matrix (Fin n) (Fin n) ℤ :=
  of fun a b => if oppositionPosD n a = b then 1 else 0

/-- The extension of `(1 + ι) C⁻¹` for `D n` to integer arguments: `2 min(a + 1, b + 1)` on the
path, `a + 1` and `b + 1` between the path and a leaf, and on the leaves `n/2` on and `(n - 2)/2`
off the diagonal for `n` even, `(n - 1)/2` for `n` odd. -/
def oppositionEntryD (n : ℤ) (a b : ℤ) : ℤ :=
  if a ≤ n - 3 then (if b ≤ n - 3 then 2 * min (a + 1) (b + 1) else a + 1)
  else if b ≤ n - 3 then b + 1
  else if n % 2 = 0 then (if a = b then n / 2 else (n - 2) / 2) else (n - 1) / 2

/-- `(1 + ι) C⁻¹` for `D n`. -/
def oppositionMatrixD (n : ℕ) : Matrix (Fin n) (Fin n) ℤ :=
  of fun a b => oppositionEntryD n a b

/-- **`C P = 1 + J` for `D n`**, every `n ≥ 3`. -/
theorem D_mul_oppositionMatrixD (n : ℕ) (hn : 3 ≤ n) :
    D n * oppositionMatrixD n = 1 + oppositionD n := by
  ext i j
  rw [Matrix.mul_apply]
  have h0 : oppositionEntryD n (-1) j = 0 := by
    simp only [oppositionEntryD]; split_ifs <;> omega
  simp only [oppositionMatrixD, of_apply]
  have hi := i.isLt
  have hj := j.isLt
  rcases lt_trichotomy ((i : ℕ) + 3) n with hc | hc | hc
  · rw [D_mul_apply_path n hn (fun a => oppositionEntryD n a j) h0 i hc]
    simp only [Matrix.add_apply, Matrix.one_apply, oppositionD, oppositionPosD, of_apply,
      oppositionEntryD, Fin.ext_iff]
    split_ifs <;> omega
  · rw [D_mul_apply_branch n hn (fun a => oppositionEntryD n a j) h0 i hc]
    simp only [Matrix.add_apply, Matrix.one_apply, oppositionD, oppositionPosD, of_apply,
      oppositionEntryD, Fin.ext_iff]
    split_ifs <;> omega
  · rw [D_mul_apply_leaf n hn (fun a => oppositionEntryD n a j) h0 i (by omega)]
    have h₁ : ((i : ℕ) : ℤ) ≤ (n : ℤ) - 3 ↔ False := ⟨fun h => by omega, False.elim⟩
    have h₂ : (n : ℤ) - 3 ≤ (n : ℤ) - 3 ↔ True := ⟨fun _ => trivial, fun _ => le_rfl⟩
    have h₃ : (n : ℤ) - 3 + 1 = n - 2 := by ring
    simp only [Matrix.add_apply, Matrix.one_apply, oppositionD, oppositionPosD, of_apply,
      oppositionEntryD, Fin.ext_iff, h₁, h₂, h₃, ↓reduceIte]
    split_ifs <;> omega

theorem oppositionMatrixD_nonneg (n : ℕ) (i j : Fin n) : 0 ≤ oppositionMatrixD n i j := by
  have hi := i.isLt
  have hj := j.isLt
  simp only [oppositionMatrixD, of_apply, oppositionEntryD]
  split_ifs <;> omega

/-- **Nonnegative integer coordinates in types `A` and `D`.** For every `f ∈ ℕ^I`, the vector
`(1 + ι) C⁻¹ f` has nonnegative integer entries. -/
theorem oppositionMatrixA_mulVec_nonneg (n : ℕ) {f : Fin n → ℤ} (hf : ∀ i, 0 ≤ f i)
    (i : Fin n) : 0 ≤ (oppositionMatrixA n *ᵥ f) i :=
  oppositionMatrix_mulVec_nonneg (oppositionMatrixA_nonneg n) hf i

theorem oppositionMatrixD_mulVec_nonneg (n : ℕ) {f : Fin n → ℤ} (hf : ∀ i, 0 ≤ f i)
    (i : Fin n) : 0 ≤ (oppositionMatrixD n *ᵥ f) i :=
  oppositionMatrix_mulVec_nonneg (oppositionMatrixD_nonneg n) hf i

end CartanMatrix
