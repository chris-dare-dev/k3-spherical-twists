/-
Copyright (c) 2026 Chris Dare. All rights reserved.
Released under the MIT license.
-/
import K3Twists.Order.HarderNarasimhan.Destabilizer
import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Order.Hom.BoundedLattice
import Mathlib.Order.Preorder.Finite

/-!
# The lattice of pairs of a bundle–point wall

Let `α` and `β` be bounded lattices with a dimension `dim : α → ℝ` and a length `len : β → ℝ`,
strictly monotone valuations vanishing at `⊥` (`Order.PairLattice.DimLength`), and let
`I : α → β` preserve `⊔` and `⊥`. The model case is `α` the subspaces of a finite-dimensional
vector space `A`, `β` the subsheaves of a zero-dimensional sheaf `D`, and `I(U)` the image of
`V ⊗ U → D` for a map `f : V ⊗ A → D` from a locally free sheaf `V`. The **lattice of pairs**
(`Order.PairLattice I`) is the set of `(U, D')` with `I(U) ≤ D'`, a bounded sublattice of
`α × β`. At the wall where `V[1]` and the points `k_x` have one phase, the subobjects of the
cone `E_f` of `f` are these pairs, with charge `dim U · z - len D'` for `z = Z(V[1])` and
`Z(k_x) = -1`; that identification is `CategoryTheory.BundlePointWallHypotheses`.

* `Order.PairLattice.isModularLattice`: the lattice of pairs is modular.
* **The side `Im z > 0`** (`Order.PairLattice.upperCharge`, with `rk = Im Z`, `deg = -Re Z`, the
  points of phase one): the HN filtration is `0 < (0, D) < ⊤`
  (`Order.PairLattice.upperHN`, `Order.PairLattice.eq_upperHN`), the extension of `V[1] ⊗ A` by
  `D` itself, when `A ≠ 0` and `D ≠ 0`.
* **The side `Im z < 0`**: here `V[1]` has phase above that of the points, and the phases of
  `dim U · z - len D'` are ordered like the slopes `dim U / (dim U + len D')` of the charge
  function `Order.PairLattice.lowerCharge` (`Order.PairLattice.lowerCharge_phase_lt_phase_iff`:
  one phase is larger exactly when `Im(Z' · conj Z) > 0`). The function `U ↦ len I(U)` is
  submodular (`Order.PairLattice.len_sup_add_len_inf_le`), so the sum of two subspaces minimizing
  `len I(U) / dim U` is again a minimizer (`Order.PairLattice.IsMinRatio.sup`) and on a finite
  `α` there is a greatest one, `U₀` (`Order.PairLattice.exists_greatest_isMinRatio`). Then
  `(U₀, I(U₀))` is the maximal destabilizer (`Order.PairLattice.isMaxDestabilizer_lower`), so it is
  the first nonzero step of every HN filtration (`Order.PairLattice.lowerHN_chain_one`).

The rest of the lower-side filtration repeats the step on `A / U₀`, `D / I(U₀)` with the
induced map; that recursion goes through the interval `[(U₀, I(U₀)), ⊤]` and is not formalized
here. HN filtrations exist on both sides when `α` and `β` are finite
(`Order.PairLattice.nonempty_hnFiltration`). Dimensions of subspaces of finite-dimensional
vector spaces are a `DimLength` (`Order.PairLattice.DimLength.finrank`).

To read these results on another lattice, such as the subobjects of the cone, charge functions
and HN filtrations are pulled back along order isomorphisms (`Order.ChargeFunction.comap`,
`Order.ChargeFunction.HNChain.comap`, `Order.ChargeFunction.IsMaxDestabilizer.comap`).

## Tags

Harder–Narasimhan filtration, modular lattice, wall, spherical twist, zero-dimensional sheaf
-/

namespace Order

/-! ### Pulling back along an order isomorphism -/

namespace ChargeFunction

variable {L L' K : Type*} [Lattice L] [Lattice L'] [Field K] [LinearOrder K]

/-- A charge function pulled back along an order isomorphism. -/
def comap (c : ChargeFunction L' K) (e : L ≃o L') : ChargeFunction L K where
  rk x := c.rk (e x)
  deg x := c.deg (e x)
  lex_lt h := c.lex_lt (e.strictMono h)
  rk_sup_add_inf x y := by simpa [map_sup, map_inf] using c.rk_sup_add_inf (e x) (e y)
  deg_sup_add_inf x y := by simpa [map_sup, map_inf] using c.deg_sup_add_inf (e x) (e y)

variable {c : ChargeFunction L' K} {e : L ≃o L'}

lemma comap_phase (x y : L) : (c.comap e).phase x y = c.phase (e x) (e y) := rfl

lemma comap_isSemistable_iff {x y : L} :
    (c.comap e).IsSemistable x y ↔ c.IsSemistable (e x) (e y) := by
  constructor
  · rintro ⟨h, H⟩
    refine ⟨e.strictMono h, fun w h₁ h₂ => ?_⟩
    have := H (e.symm w) (by simpa using e.symm.monotone h₁) (by simpa using e.symm.monotone h₂)
    simpa [comap] using this
  · rintro ⟨h, H⟩
    exact ⟨e.lt_iff_lt.1 h, fun w h₁ h₂ => H (e w) (e.monotone h₁) (e.monotone h₂)⟩

variable [BoundedOrder L] [BoundedOrder L']

/-- An HN filtration pulled back along an order isomorphism. -/
def HNChain.comap (F : c.HNFiltration) : (c.comap e).HNFiltration where
  n := F.n
  chain i := e.symm (F.chain i)
  strictMono := e.symm.strictMono.comp F.strictMono
  chain_zero := by rw [F.chain_zero, map_bot]
  chain_last := by rw [F.chain_last, map_top]
  semistable i := comap_isSemistable_iff.2 (by simpa using F.semistable i)
  phase_strictAnti i j h := by simpa [comap_phase] using F.phase_strictAnti h

/-- A maximal destabilizer pulled back along an order isomorphism. -/
lemma IsMaxDestabilizer.comap {t : L'} (h : c.IsMaxDestabilizer ⊥ t) :
    (c.comap e).IsMaxDestabilizer ⊥ (e.symm t) := by
  obtain ⟨h₁, h₂, h₃⟩ := h
  refine ⟨by simpa using e.symm.strictMono h₁, fun w hw => ?_, fun w hw hph => ?_⟩
  · simpa [comap_phase] using h₂ (e w) (by simpa using e.strictMono hw)
  · have := h₃ (e w) (by simpa using e.strictMono hw) (by simpa [comap_phase] using hph)
    simpa using e.symm.monotone this

end ChargeFunction

variable {α β : Type*} [Lattice α] [BoundedOrder α] [Lattice β] [BoundedOrder β]

/-- **The lattice of pairs** `(U, D')` with `I(U) ≤ D'`. -/
def PairLattice (I : SupBotHom α β) : Type _ := {p : α × β // I p.1 ≤ p.2}

namespace PairLattice

variable {I : SupBotHom α β}

instance : Lattice (PairLattice I) :=
  Subtype.lattice (P := fun p : α × β => I p.1 ≤ p.2)
    (fun x y hx hy => by
      show I (x.1 ⊔ y.1) ≤ x.2 ⊔ y.2
      rw [map_sup]
      exact sup_le_sup hx hy)
    (fun x y hx hy => le_inf ((OrderHomClass.mono I inf_le_left).trans hx)
      ((OrderHomClass.mono I inf_le_right).trans hy))

instance : BoundedOrder (PairLattice I) :=
  Subtype.boundedOrder (p := fun p : α × β => I p.1 ≤ p.2)
    (show I ⊥ ≤ ⊥ by rw [map_bot]) le_top

@[simp] lemma coe_sup (x y : PairLattice I) : (x ⊔ y).1 = x.1 ⊔ y.1 := rfl

@[simp] lemma coe_inf (x y : PairLattice I) : (x ⊓ y).1 = x.1 ⊓ y.1 := rfl

@[simp] lemma coe_bot : (⊥ : PairLattice I).1 = ⊥ := rfl

@[simp] lemma coe_top : (⊤ : PairLattice I).1 = ⊤ := rfl

lemma le_iff {x y : PairLattice I} : x ≤ y ↔ x.1 ≤ y.1 := Iff.rfl

lemma lt_iff {x y : PairLattice I} : x < y ↔ x.1 < y.1 := Iff.rfl

/-- The pair `(U, D')`, for `I(U) ≤ D'`. -/
def mk (U : α) (D' : β) (h : I U ≤ D') : PairLattice I := ⟨(U, D'), h⟩

/-- `(0, D)`: the punctual part, all of `D` and no copy of `V[1]`. -/
def vertical : PairLattice I := mk ⊥ ⊤ le_top

/-- A dimension on `α` and a length on `β`: strictly monotone valuations vanishing at `⊥`. -/
structure DimLength (α β : Type*) [Lattice α] [OrderBot α] [Lattice β] [OrderBot β] where
  /-- The dimension, `dim U`. -/
  dim : α → ℝ
  /-- The length, `len D'`. -/
  len : β → ℝ
  dim_strictMono : StrictMono dim
  len_strictMono : StrictMono len
  dim_bot : dim ⊥ = 0
  len_bot : len ⊥ = 0
  dim_sup_add_inf (U U' : α) : dim (U ⊔ U') + dim (U ⊓ U') = dim U + dim U'
  len_sup_add_inf (D D' : β) : len (D ⊔ D') + len (D ⊓ D') = len D + len D'

variable (v : DimLength α β)

/-- **Dimensions of subspaces** of finite-dimensional vector spaces `A` and `D` are a
`DimLength`. For a zero-dimensional sheaf `D` over an algebraically closed field the length of a
subsheaf is the dimension of its sections. -/
noncomputable def DimLength.finrank (k A D : Type*) [Field k] [AddCommGroup A] [Module k A]
    [FiniteDimensional k A] [AddCommGroup D] [Module k D] [FiniteDimensional k D] :
    DimLength (Submodule k A) (Submodule k D) where
  dim U := (Module.finrank k U : ℝ)
  len D' := (Module.finrank k D' : ℝ)
  dim_strictMono _ _ h := by
    simp only
    exact_mod_cast Submodule.finrank_lt_finrank_of_lt h
  len_strictMono _ _ h := by
    simp only
    exact_mod_cast Submodule.finrank_lt_finrank_of_lt h
  dim_bot := by simp
  len_bot := by simp
  dim_sup_add_inf U U' := by exact_mod_cast Submodule.finrank_sup_add_finrank_inf_eq U U'
  len_sup_add_inf D' D'' := by exact_mod_cast Submodule.finrank_sup_add_finrank_inf_eq D' D''

lemma DimLength.dim_nonneg (U : α) : 0 ≤ v.dim U :=
  v.dim_bot ▸ v.dim_strictMono.monotone bot_le

lemma DimLength.len_nonneg (D : β) : 0 ≤ v.len D :=
  v.len_bot ▸ v.len_strictMono.monotone bot_le

lemma DimLength.dim_pos {U : α} (h : ⊥ < U) : 0 < v.dim U :=
  v.dim_bot ▸ v.dim_strictMono h

/-! ### The charge function where the points are higher, and modularity -/

/-- **The charge function of the side `Im z < 0`**, up to the order of phases: rank
`dim U + len D'` and degree `dim U`, so the slope from `⊥` is `dim U / (dim U + len D')`. -/
noncomputable def lowerCharge : ChargeFunction (PairLattice I) ℝ where
  rk p := v.dim p.1.1 + v.len p.1.2
  deg p := v.dim p.1.1
  lex_lt {x y} h := by
    left
    rcases Prod.lt_iff.1 (lt_iff.1 h) with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact add_lt_add_of_lt_of_le (v.dim_strictMono h1) (v.len_strictMono.monotone h2)
    · exact add_lt_add_of_le_of_lt (v.dim_strictMono.monotone h1) (v.len_strictMono h2)
  rk_sup_add_inf x y := by
    simp only [coe_sup, coe_inf, Prod.fst_sup, Prod.snd_sup, Prod.fst_inf, Prod.snd_inf]
    linarith [v.dim_sup_add_inf x.1.1 y.1.1, v.len_sup_add_inf x.1.2 y.1.2]
  deg_sup_add_inf x y := by
    simp only [coe_sup, coe_inf, Prod.fst_sup, Prod.fst_inf]
    exact v.dim_sup_add_inf x.1.1 y.1.1

include v in
/-- **The lattice of pairs is modular**: it carries a charge function. -/
theorem isModularLattice : IsModularLattice (PairLattice I) :=
  (lowerCharge (I := I) v).isModularLattice

/-! ### The side `Im z > 0` -/

/-- **The charge function of the side `Im z > 0`**: `Z(U, D') = dim U · z - len D'`, with
`rk = Im Z = dim U · Im z` and `deg = -Re Z = len D' - dim U · Re z`. The punctual steps are
vertical, of phase one. -/
noncomputable def upperCharge (z : ℂ) (hz : 0 < z.im) : ChargeFunction (PairLattice I) ℝ where
  rk p := v.dim p.1.1 * z.im
  deg p := v.len p.1.2 - v.dim p.1.1 * z.re
  lex_lt {x y} h := by
    have h' := lt_iff.1 h
    rcases (Prod.le_def.1 h'.le).1.lt_or_eq with h1 | h1
    · exact Or.inl (mul_lt_mul_of_pos_right (v.dim_strictMono h1) hz)
    · right
      have h2 : x.1.2 < y.1.2 := by
        rcases Prod.lt_iff.1 h' with ⟨h3, -⟩ | ⟨-, h3⟩
        · exact absurd h1 h3.ne
        · exact h3
      refine ⟨by rw [h1], ?_⟩
      rw [h1]
      linarith [v.len_strictMono h2]
  rk_sup_add_inf x y := by
    simp only [coe_sup, coe_inf, Prod.fst_sup, Prod.fst_inf]
    linear_combination z.im * v.dim_sup_add_inf x.1.1 y.1.1
  deg_sup_add_inf x y := by
    simp only [coe_sup, coe_inf, Prod.fst_sup, Prod.snd_sup, Prod.fst_inf, Prod.snd_inf]
    linear_combination v.len_sup_add_inf x.1.2 y.1.2 - z.re * v.dim_sup_add_inf x.1.1 y.1.1

variable {z : ℂ} (hz : 0 < z.im)

/-- `[0, (0, D)]` is vertical, hence semistable, if `D ≠ 0`. -/
lemma upper_isSemistable_bot_vertical (hD : (⊥ : β) < ⊤) :
    (upperCharge (I := I) v z hz).IsSemistable ⊥ vertical :=
  ChargeFunction.isSemistable_of_rk_eq _ (lt_iff.2 (Prod.lt_iff.2 (Or.inr ⟨le_rfl, hD⟩))) rfl

/-- `[(0, D), ⊤]`, the copies of `V[1]`, is semistable: all its steps have the phase of `z`. -/
lemma upper_isSemistable_vertical_top (hA : (⊥ : α) < ⊤) :
    (upperCharge (I := I) v z hz).IsSemistable vertical ⊤ := by
  refine ⟨lt_iff.2 (Prod.lt_iff.2 (Or.inl ⟨hA, le_rfl⟩)), fun w hw _ => ?_⟩
  have hw2 : w.1.2 = ⊤ := top_le_iff.1 (Prod.le_def.1 (le_iff.1 hw)).2
  simp only [upperCharge, vertical, mk, coe_top, Prod.fst_top, Prod.snd_top, hw2]
  exact le_of_eq (by ring)

/-- **The HN filtration of the side `Im z > 0`**: `0 < (0, D) < ⊤`, for `A ≠ 0` and `D ≠ 0`. The
punctual part `D` has phase one, above the phase of `V[1] ⊗ A`. -/
noncomputable def upperHN (hA : (⊥ : α) < ⊤) (hD : (⊥ : β) < ⊤) :
    (upperCharge (I := I) v z hz).HNFiltration :=
  ChargeFunction.HNChain.cons (upper_isSemistable_bot_vertical v hz hD)
    (ChargeFunction.HNChain.cons (upper_isSemistable_vertical_top v hz hA)
      ChargeFunction.HNChain.top fun h0 => absurd h0 (lt_irrefl 0))
    fun _ => by
      change (upperCharge (I := I) v z hz).phase vertical ⊤ <
        (upperCharge (I := I) v z hz).phase ⊥ vertical
      rw [(ChargeFunction.phase_eq_top_iff (upperCharge (I := I) v z hz) (x := ⊥)
        (y := vertical)).2 rfl, lt_top_iff_ne_top, Ne,
        ChargeFunction.phase_eq_top_iff]
      simp only [upperCharge, vertical, mk, coe_top, Prod.fst_top]
      exact fun h => (mul_lt_mul_of_pos_right (v.dim_strictMono hA) hz).ne h

lemma upperHN_chain (hA : (⊥ : α) < ⊤) (hD : (⊥ : β) < ⊤) :
    (upperHN (I := I) v hz hA hD).chain = ![⊥, vertical, ⊤] := by
  funext i
  fin_cases i <;> rfl

/-- **Every HN filtration of the side `Im z > 0` is `0 < (0, D) < ⊤`.** -/
theorem eq_upperHN (hA : (⊥ : α) < ⊤) (hD : (⊥ : β) < ⊤)
    (F : (upperCharge (I := I) v z hz).HNFiltration) : F = upperHN v hz hA hD :=
  Subsingleton.elim _ _

/-! ### The side `Im z < 0` -/

/-- The charge of the interval `[x, y]` at the wall, `Δdim · z - Δlen`. -/
noncomputable def wallCharge (z : ℂ) (x y : PairLattice I) : ℂ :=
  ((v.dim y.1.1 - v.dim x.1.1 : ℝ) : ℂ) * z - ((v.len y.1.2 - v.len x.1.2 : ℝ) : ℂ)

/-- **On the side `Im z < 0` the phases are ordered by `lowerCharge`**: the phase of `[x', y']`
exceeds that of `[x, y]` (both in `[1, 2)`) exactly when `Im(Z' · conj Z) > 0`. -/
theorem lowerCharge_phase_lt_phase_iff (hz : z.im < 0) {x y x' y' : PairLattice I} (h : x < y)
    (h' : x' < y') :
    (lowerCharge v).phase x y < (lowerCharge v).phase x' y' ↔
      0 < (wallCharge v z x' y' * (starRingEnd ℂ) (wallCharge v z x y)).im := by
  rw [ChargeFunction.phase_lt_phase_iff _ h h']
  have him : (wallCharge v z x' y' * (starRingEnd ℂ) (wallCharge v z x y)).im =
      z.im * ((v.dim y.1.1 - v.dim x.1.1) * (v.len y'.1.2 - v.len x'.1.2) -
        (v.dim y'.1.1 - v.dim x'.1.1) * (v.len y.1.2 - v.len x.1.2)) := by
    simp only [wallCharge, Complex.mul_im, Complex.sub_im, Complex.sub_re, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, Complex.conj_re, Complex.conj_im, map_sub, map_mul,
      Complex.conj_ofReal]
    ring
  rw [him]
  simp only [lowerCharge]
  constructor <;> intro h₁ <;> nlinarith

/-- `U` minimizes `len I(U) / dim U` among the nonzero `U`. -/
def IsMinRatio (U : α) : Prop :=
  ⊥ < U ∧ ∀ U', ⊥ < U' → v.len (I U) / v.dim U ≤ v.len (I U') / v.dim U'

/-- **Submodularity** of `U ↦ len I(U)`: `I(U ⊔ U') = I(U) ⊔ I(U')` and
`I(U ⊓ U') ≤ I(U) ⊓ I(U')`. -/
lemma len_sup_add_len_inf_le (U U' : α) :
    v.len (I (U ⊔ U')) + v.len (I (U ⊓ U')) ≤ v.len (I U) + v.len (I U') := by
  rw [map_sup, ← v.len_sup_add_inf (I U) (I U')]
  exact add_le_add le_rfl (v.len_strictMono.monotone
    (le_inf (OrderHomClass.mono I inf_le_left) (OrderHomClass.mono I inf_le_right)))

lemma len_map_bot : v.len (I ⊥) = 0 := by rw [map_bot, v.len_bot]

variable {v} in
/-- The defect `len I(W) - μ dim W` is nonnegative at a minimizer's ratio `μ`. -/
lemma IsMinRatio.defect_nonneg {U : α} (hU : IsMinRatio (I := I) v U) (W : α) :
    0 ≤ v.len (I W) - v.len (I U) / v.dim U * v.dim W := by
  rcases (bot_le (a := W)).lt_or_eq with hW | hW
  · have := hU.2 W hW
    have hd := v.dim_pos hW
    rw [div_le_div_iff₀ (v.dim_pos hU.1) hd] at this
    rw [div_mul_eq_mul_div, sub_nonneg, div_le_iff₀ (v.dim_pos hU.1)]
    linarith
  · rw [← hW, len_map_bot, v.dim_bot]
    simp

variable {v} in
/-- **The sum of two minimizers is a minimizer.** -/
theorem IsMinRatio.sup {U U' : α} (hU : IsMinRatio (I := I) v U)
    (hU' : IsMinRatio (I := I) v U') : IsMinRatio (I := I) v (U ⊔ U') := by
  set μ := v.len (I U) / v.dim U with hμ
  have hμ' : v.len (I U') / v.dim U' = μ :=
    le_antisymm (hU'.2 U hU.1) (hU.2 U' hU'.1)
  have hlt : ⊥ < U ⊔ U' := lt_of_lt_of_le hU.1 le_sup_left
  have hU0 : v.len (I U) - μ * v.dim U = 0 := by
    rw [hμ, div_mul_cancel₀ _ (v.dim_pos hU.1).ne', sub_self]
  have hU'0 : v.len (I U') - μ * v.dim U' = 0 := by
    rw [← hμ', div_mul_cancel₀ _ (v.dim_pos hU'.1).ne', sub_self]
  have hsup := hU.defect_nonneg (U ⊔ U')
  have hinf := hU.defect_nonneg (U ⊓ U')
  have hsub := len_sup_add_len_inf_le (I := I) v U U'
  have hdim := v.dim_sup_add_inf U U'
  have e : μ * v.dim (U ⊔ U') + μ * v.dim (U ⊓ U') = μ * v.dim U + μ * v.dim U' := by
    rw [← mul_add, ← mul_add, hdim]
  rw [← hμ] at hsup hinf
  have h0 : v.len (I (U ⊔ U')) - μ * v.dim (U ⊔ U') = 0 := by
    linarith
  refine ⟨hlt, fun W hW => ?_⟩
  have hd := v.dim_pos hlt
  have h1 : v.len (I (U ⊔ U')) / v.dim (U ⊔ U') = μ := by
    rw [div_eq_iff hd.ne']
    linarith
  rw [h1]
  exact hU.2 W hW

/-- **A greatest minimizer exists** when `α` is finite and nonzero. -/
theorem exists_greatest_isMinRatio [Finite α] (hA : (⊥ : α) < ⊤) :
    ∃ U₀, IsMinRatio (I := I) v U₀ ∧ ∀ U, IsMinRatio (I := I) v U → U ≤ U₀ := by
  obtain ⟨U, hU⟩ := Set.Finite.exists_minimalFor (fun U => v.len (I U) / v.dim U)
    {U : α | ⊥ < U} (Set.toFinite _) ⟨⊤, hA⟩
  have hmin : IsMinRatio (I := I) v U := ⟨hU.1, fun U' hU' => by
    by_contra hlt
    exact (not_le.1 hlt).not_ge (hU.2 hU' (not_le.1 hlt).le)⟩
  obtain ⟨U₀, hU₀⟩ := Set.Finite.exists_maximal (Set.toFinite {U : α | IsMinRatio (I := I) v U})
    ⟨U, hmin⟩
  refine ⟨U₀, hU₀.1, fun U' hU' => ?_⟩
  have := hU₀.2 (hU₀.1.sup hU') le_sup_left
  exact le_sup_right.trans this

variable {v}

/-- **The maximal destabilizer of the side `Im z < 0`**: for the greatest minimizer `U₀` of
`len I(U) / dim U`, the pair `(U₀, I(U₀))` has the largest phase from `0`, and every pair of that
phase lies below it. -/
theorem isMaxDestabilizer_lower {U₀ : α} (hU₀ : IsMinRatio (I := I) v U₀)
    (hgr : ∀ U, IsMinRatio (I := I) v U → U ≤ U₀) :
    (lowerCharge (I := I) v).IsMaxDestabilizer ⊥ (mk U₀ (I U₀) le_rfl) := by
  have hx₀ : (⊥ : PairLattice I) < mk U₀ (I U₀) le_rfl :=
    lt_iff.2 (Prod.lt_iff.2 (Or.inl ⟨hU₀.1, bot_le⟩))
  have hd₀ := v.dim_pos hU₀.1
  -- the cross-product form of the phase comparison from `⊥`
  have key : ∀ w : PairLattice I, ⊥ < w →
      v.dim w.1.1 * v.len (I U₀) ≤ v.dim U₀ * v.len w.1.2 := fun w hw => by
    rcases (bot_le (a := w.1.1)).lt_or_eq with h | h
    · have := hU₀.2 _ h
      rw [div_le_div_iff₀ hd₀ (v.dim_pos h)] at this
      have := v.len_strictMono.monotone w.2
      nlinarith [v.dim_nonneg w.1.1]
    · rw [← h, v.dim_bot, zero_mul]
      exact mul_nonneg hd₀.le (v.len_nonneg _)
  have hphase : ∀ w : PairLattice I, ⊥ < w →
      ((lowerCharge v).phase ⊥ w ≤ (lowerCharge v).phase ⊥ (mk U₀ (I U₀) le_rfl) ↔
        v.dim w.1.1 * v.len (I U₀) ≤ v.dim U₀ * v.len w.1.2) := fun w hw => by
    rw [ChargeFunction.phase_le_phase_iff _ hw hx₀]
    simp only [lowerCharge, mk, coe_bot, Prod.fst_bot, Prod.snd_bot, v.dim_bot, v.len_bot]
    constructor <;> intro h <;> nlinarith
  refine ⟨hx₀, fun w hw => (hphase w hw).2 (key w hw), fun w hw heq => ?_⟩
  -- equality of phases forces `w = (U, I U)` with `U` a minimizer
  have hge : v.dim U₀ * v.len w.1.2 ≤ v.dim w.1.1 * v.len (I U₀) := by
    have := (ChargeFunction.phase_le_phase_iff _ hx₀ hw).1 heq.ge
    simp only [lowerCharge, mk, coe_bot, Prod.fst_bot, Prod.snd_bot, v.dim_bot, v.len_bot] at this
    nlinarith
  rcases (bot_le (a := w.1.1)).lt_or_eq with h | h
  · have hdU := v.dim_pos h
    have hr := hU₀.2 _ h
    rw [div_le_div_iff₀ hd₀ hdU] at hr
    have hI := v.len_strictMono.monotone w.2
    have hlenEq : v.len w.1.2 = v.len (I w.1.1) := by nlinarith
    have hD : w.1.2 = I w.1.1 := by
      by_contra hne
      exact (v.len_strictMono (lt_of_le_of_ne w.2 (Ne.symm hne))).ne' hlenEq
    have hmin : IsMinRatio (I := I) v w.1.1 := ⟨h, fun U' hU' => by
      have h2 := hU₀.2 U' hU'
      have h3 : v.len (I w.1.1) / v.dim w.1.1 = v.len (I U₀) / v.dim U₀ := by
        rw [div_eq_div_iff hdU.ne' hd₀.ne']
        nlinarith
      rw [h3]
      exact h2⟩
    have hle := hgr _ hmin
    refine le_iff.2 (Prod.le_def.2 ⟨hle, ?_⟩)
    rw [hD]
    exact OrderHomClass.mono I hle
  · exfalso
    have h0 : v.len w.1.2 = 0 := by
      rw [← h, v.dim_bot, zero_mul] at hge
      nlinarith [v.len_nonneg w.1.2]
    have hD : w.1.2 = ⊥ := by
      by_contra hne
      exact (v.len_strictMono (bot_lt_iff_ne_bot.2 hne)).ne' (h0.trans v.len_bot.symm)
    exact hw.ne (Subtype.ext (Prod.ext h.symm hD)).symm

/-- **The first step of the HN filtration of the side `Im z < 0`** is `(U₀, I(U₀))`, for the
greatest minimizer `U₀` of `len I(U) / dim U`: the cone of `V ⊗ U₀ → I(U₀)`. -/
theorem lowerHN_chain_one {U₀ : α} (hU₀ : IsMinRatio (I := I) v U₀)
    (hgr : ∀ U, IsMinRatio (I := I) v U → U ≤ U₀) (F : (lowerCharge (I := I) v).HNFiltration) :
    ∃ h : 0 < F.n, F.chain ⟨1, by omega⟩ = mk U₀ (I U₀) le_rfl :=
  have h := isMaxDestabilizer_lower hU₀ hgr
  have hpos := ChargeFunction.HNChain.pos_n_of_isMaxDestabilizer F h
  ⟨hpos, F.chain_one_eq_of_isMaxDestabilizer hpos h⟩

variable (v)

/-- **HN filtrations exist** for both charge functions when `α` and `β` are finite. -/
theorem nonempty_hnFiltration [Finite α] [Finite β] (c : ChargeFunction (PairLattice I) ℝ) :
    Nonempty c.HNFiltration :=
  have : Finite (PairLattice I) := Subtype.finite
  c.nonempty_hnFiltration_of_finite_range (Set.finite_range _)

end PairLattice

end Order
