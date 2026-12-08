/-
Copyright (c) 2026 Chris Dare. All rights reserved.
Released under the MIT license.
-/
import K3Twists.AlgebraicGeometry.Surface.K3.PicardRankOne.Sight
import K3Twists.AlgebraicGeometry.Surface.K3.PicardRankOne.SignatureTwoOne
import K3Twists.AlgebraicGeometry.Surface.K3.PicardRankOne.WallArithmetic
import K3Twists.Combinatorics.Quiver.Kronecker.CentralCharge
import K3Twists.LinearAlgebra.Lattice.Mukai.HalfTurn

/-!
# The two kinds of geodesic of the rank-one period plane

Let `X` be a K3 surface with `Pic X = ℤH`, `H² = 2d > 0`. In the chart `z ↦ (Re z, |z|²)` of the
upper half-plane the geodesics are straight lines, the hole of a root `δ` of positive rank is the
point `(c/r, s/(dr))`, and the cusps are the chart points `(c/r, c²/r²)` of the integral isotropic
classes of nonzero rank on the parabola, with the cusp `∞` for the multiples of `(0, 0, 1)`. A
geodesic through two holes is of the first kind; one ending at a cusp is of the second kind. This
file proves that the two kinds are distinct and describes the first:

* `eq_zero_of_isIsotropic_smul_add_smul`: the rational plane spanned by two integral roots
  `δ' ≠ ±δ` contains no nonzero isotropic class;
* `eq_zero_of_wallDet_eq_zero`: an integral isotropic class `f` with `wallDet f δ δ' = 0`, that is
  with its chart point on the line through the holes of `δ` and `δ'`, is zero;
* `wallLine_toModel_ne_zero`, `slope_ne_of_ne`: so the geodesic through two holes ends at no
  cusp: neither at a finite cusp nor at `∞` (it is not vertical);
* `eq_of_wallDet_eq_zero_of_cusp`: a geodesic through a cusp and a hole has no other hole;
* `halfTurnChain_injective`, `infinite_setOf_wallLine_eq_zero`: the geodesic through two holes
  passes through infinitely many holes, those of the chain `v₀ = w`, `v₁ = u`,
  `v_{m+2} = g v_{m+1} - v_m`, `g = -⟨u, w⟩`, of half-turns;
* `tendsto_toModel_halfTurnChain`: these holes accumulate at an end of the geodesic, the chart
  point of the real isotropic class `u - μ⁻¹w` on the parabola, `μ = (g + √(g² - 4))/2`;
  exchanging `u` and `w` gives the other end. The two limits have different first coordinates
  (`chainEnd_slope_ne_swap`) and exhaust the intersections of the wall line with the parabola
  (`wallLine_on_parabola_iff`).

The proof of the second item writes `|m|² f = X δ + Y δ'` with `m` the cross product of `δ` and
`δ'`, integers `X`, `Y`, and applies the first; the first is the irrationality of
`(g ± √(g² - 4))/2` for `|g| ≥ 3` (`span_roots_anisotropic`, `three_le_abs_pairing`).
-/

noncomputable section

namespace AlgebraicGeometry.K3.PicardRankOne

open MukaiVector Filter Topology

variable {d : ℤ}

/-- An integral class as a rational class. -/
abbrev toRat (v : MukaiVector ℤ) : MukaiVector ℚ := v.map (Int.castRingHom ℚ)

lemma pairing_toRat (d : ℤ) (v w : MukaiVector ℤ) :
    pairing (d : ℚ) (toRat v) (toRat w) = pairing d v w := by
  rw [show (d : ℚ) = Int.castRingHom ℚ d from rfl, pairing_map]
  rfl

lemma toRat_injective : Function.Injective toRat := by
  intro v w h
  have h1 := congrArg MukaiVector.r h
  have h2 := congrArg MukaiVector.c h
  have h3 := congrArg MukaiVector.s h
  simp only [map_r, map_c, map_s, eq_intCast, Int.cast_inj] at h1 h2 h3
  exact MukaiVector.ext h1 h2 h3

lemma toRat_add_smul (x y : ℤ) (v w : MukaiVector ℤ) :
    toRat (x • v + y • w) = (x : ℚ) • toRat v + (y : ℚ) • toRat w := by
  ext <;> simp

/-- **No isotropic class in the plane of two roots.** For integral roots `δ' ≠ ±δ`, no nonzero
rational combination of `δ` and `δ'` is isotropic. -/
theorem eq_zero_of_isIsotropic_smul_add_smul (hd : 0 < d) {δ δ' : MukaiVector ℤ}
    (hδ : IsRoot d δ) (hδ' : IsRoot d δ') (h1 : δ' ≠ δ) (h2 : δ' ≠ -δ) {x y : ℚ}
    (h : IsIsotropic (d : ℚ) (x • toRat δ + y • toRat δ')) : x = 0 ∧ y = 0 := by
  have hr : ∀ {v : MukaiVector ℤ}, IsRoot d v → IsRoot (d : ℚ) (toRat v) := by
    intro v hv
    unfold IsRoot at hv ⊢
    rw [pairing_toRat, hv]
    norm_num
  exact span_roots_anisotropic (hr hδ) (hr hδ') (three_le_abs_pairing hd hδ hδ' h1 h2)
    (pairing_toRat d δ δ') h

/-! ### The determinant of three classes -/

/-- The cross product of two classes in the co-ordinates `(r, c, s)`. -/
def cross3 (a b : MukaiVector ℤ) : MukaiVector ℤ :=
  ⟨a.c * b.s - a.s * b.c, a.s * b.r - a.r * b.s, a.r * b.c - a.c * b.r⟩

/-- The Euclidean dot product in the co-ordinates `(r, c, s)`. -/
def dot3 (a b : MukaiVector ℤ) : ℤ := a.r * b.r + a.c * b.c + a.s * b.s

lemma wallDet_eq_neg_dot3 (f v w : MukaiVector ℤ) : wallDet f v w = -dot3 f (cross3 v w) := by
  unfold wallDet dot3 cross3
  ring

/-- Lagrange's identity: `|m|² f = ((f × w)·m) v - ((f × v)·m) w + (f·m) m` for `m = v × w`. -/
lemma dot3_smul_eq (f v w : MukaiVector ℤ) :
    dot3 (cross3 v w) (cross3 v w) • f =
      dot3 (cross3 f w) (cross3 v w) • v - dot3 (cross3 f v) (cross3 v w) • w +
        dot3 f (cross3 v w) • cross3 v w := by
  ext <;> simp [dot3, cross3] <;> ring

lemma dot3_self_pos {m : MukaiVector ℤ} (hm : m ≠ 0) : 0 < dot3 m m := by
  unfold dot3
  by_contra hle
  push Not at hle
  apply hm
  have h1 := mul_self_nonneg m.r
  have h2 := mul_self_nonneg m.c
  have h3 := mul_self_nonneg m.s
  refine MukaiVector.ext ?_ ?_ ?_ <;> simp only [zero_r, zero_c, zero_s] <;> nlinarith

/-- Two integral roots `δ' ≠ ±δ` are not proportional: their cross product is not zero. -/
lemma cross3_ne_zero {δ δ' : MukaiVector ℤ} (hδ : IsRoot d δ) (hδ' : IsRoot d δ')
    (h1 : δ' ≠ δ) (h2 : δ' ≠ -δ) : cross3 δ δ' ≠ 0 := by
  intro hm
  have hmr := congrArg MukaiVector.r hm
  have hmc := congrArg MukaiVector.c hm
  have hms := congrArg MukaiVector.s hm
  simp only [cross3, zero_r, zero_c, zero_s] at hmr hmc hms
  have hv : toRat δ ≠ 0 := by
    intro h0
    have := pairing_toRat d δ δ
    rw [h0, show pairing d δ δ = -2 from hδ] at this
    simp [pairing] at this
  obtain ⟨a, ha⟩ := exists_eq_smul_of_wallLine_coeff_eq_zero (v := toRat δ) (w := toRat δ') hv
    (by simp only [map_r, map_c, eq_intCast]; exact_mod_cast (by linear_combination -hms))
    (by simp only [map_r, map_s, eq_intCast]; exact_mod_cast (by linear_combination -hmc))
    (by simp only [map_s, map_c, eq_intCast]; exact_mod_cast (by linear_combination -hmr))
  have hroot : pairing (d : ℚ) (toRat δ') (toRat δ') = pairing (d : ℚ) (toRat δ) (toRat δ) := by
    rw [pairing_toRat, pairing_toRat, hδ, hδ']
  rw [ha, pairing_smul_left, pairing_smul_right, pairing_toRat, hδ] at hroot
  have ha2 : (a - 1) * (a + 1) = 0 := by push_cast at hroot; linear_combination -hroot / 2
  rcases mul_eq_zero.1 ha2 with h | h
  · apply h1
    apply toRat_injective
    rw [ha, show a = 1 by linarith, one_smul]
  · apply h2
    apply toRat_injective
    rw [ha, show a = -1 by linarith]
    ext <;> simp

/-- **No cusp on the line of two holes.** An integral isotropic class `f` whose chart point lies on
the line through those of two integral roots `δ' ≠ ±δ` (`wallDet f δ δ' = 0`) is zero. -/
theorem eq_zero_of_wallDet_eq_zero (hd : 0 < d) {δ δ' f : MukaiVector ℤ} (hδ : IsRoot d δ)
    (hδ' : IsRoot d δ') (h1 : δ' ≠ δ) (h2 : δ' ≠ -δ) (hf : IsIsotropic d f)
    (hdet : wallDet f δ δ' = 0) : f = 0 := by
  set m := cross3 δ δ'
  have hfm : dot3 f m = 0 := by rw [wallDet_eq_neg_dot3] at hdet; linarith
  have hN := dot3_self_pos (cross3_ne_zero hδ hδ' h1 h2)
  have key := dot3_smul_eq f δ δ'
  rw [hfm, zero_smul, add_zero, sub_eq_add_neg, ← neg_smul] at key
  set X := dot3 (cross3 f δ') m
  set Y := -dot3 (cross3 f δ) m
  have hiso : IsIsotropic (d : ℚ) ((X : ℚ) • toRat δ + (Y : ℚ) • toRat δ') := by
    rw [← toRat_add_smul, ← key]
    unfold IsIsotropic at hf ⊢
    rw [pairing_toRat, pairing_smul_left, pairing_smul_right, hf]
    simp
  obtain ⟨hX, hY⟩ := eq_zero_of_isIsotropic_smul_add_smul hd hδ hδ' h1 h2 hiso
  have hX' : X = 0 := by exact_mod_cast hX
  have hY' : Y = 0 := by exact_mod_cast hY
  rw [hX', hY', zero_smul, zero_smul, add_zero] at key
  have hr := congrArg MukaiVector.r key
  have hc := congrArg MukaiVector.c key
  have hs := congrArg MukaiVector.s key
  simp only [smul_r, smul_c, smul_s, zero_r, zero_c, zero_s] at hr hc hs
  exact MukaiVector.ext ((mul_eq_zero.1 hr).resolve_left hN.ne')
    ((mul_eq_zero.1 hc).resolve_left hN.ne') ((mul_eq_zero.1 hs).resolve_left hN.ne')

lemma ne_neg_of_r_pos {δ δ' : MukaiVector ℤ} (hr : 0 < δ.r) (hr' : 0 < δ'.r) : δ' ≠ -δ := by
  intro h
  have := congrArg MukaiVector.r h
  simp only [neg_r] at this
  linarith

/-- The geodesic from an integral cusp through a hole contains no second hole. In homogeneous
coordinates the cusp may have rank zero, so this includes the vertical geodesics from infinity. -/
theorem eq_of_wallDet_eq_zero_of_cusp (hd : 0 < d) {f u w : MukaiVector ℤ}
    (hf : IsIsotropic d f) (hf0 : f ≠ 0) (hu : IsRoot d u) (hw : IsRoot d w)
    (hur : 0 < u.r) (hwr : 0 < w.r) (h : wallDet w f u = 0) : w = u := by
  by_contra hne
  apply hf0 (eq_zero_of_wallDet_eq_zero hd hu hw hne (ne_neg_of_r_pos hur hwr) hf ?_)
  unfold wallDet at h ⊢
  linear_combination h

/-- **The geodesic through two holes ends at no finite cusp.** For distinct integral roots of
positive rank and a nonzero integral isotropic class `f` of nonzero rank, the chart point of `f`
is not on the wall line of `δ` and `δ'`. -/
theorem wallLine_toModel_ne_zero (hd : 0 < d) {δ δ' f : MukaiVector ℤ} (hδ : IsRoot d δ)
    (hδ' : IsRoot d δ') (hr : 0 < δ.r) (hr' : 0 < δ'.r) (hne : δ' ≠ δ) (hf : IsIsotropic d f)
    (hf0 : f ≠ 0) (hfr : f.r ≠ 0) :
    wallLine d δ.toReal δ'.toReal (toModel d f.toReal) ≠ 0 := by
  intro h
  have hd' : (d : ℝ) ≠ 0 := by exact_mod_cast hd.ne'
  have h' := wallLine_toModel_mul_r hd' (f := f.toReal) (by simpa using hfr) δ.toReal δ'.toReal
  rw [h, zero_mul, wallDet_map] at h'
  exact hf0 (eq_zero_of_wallDet_eq_zero hd hδ hδ' hne (ne_neg_of_r_pos hr hr') hf
    (by simpa using h'.symm))

/-- **The geodesic through two holes does not end at `∞`.** Two distinct integral roots of
positive rank have distinct slopes: their wall line is not vertical. -/
theorem slope_ne_of_ne (hd : 0 < d) {δ δ' : MukaiVector ℤ} (hδ : IsRoot d δ)
    (hδ' : IsRoot d δ') (hr : 0 < δ.r) (hr' : 0 < δ'.r) (hne : δ' ≠ δ) :
    δ.c * δ'.r - δ'.c * δ.r ≠ 0 := by
  intro h
  have := eq_zero_of_wallDet_eq_zero hd hδ hδ' hne (ne_neg_of_r_pos hr hr')
    (isIsotropic_point (d : ℤ)) (by simp [wallDet, point, h])
  have h1 := congrArg MukaiVector.s this
  simp [point] at h1

/-! ### Infinitely many holes on a geodesic of the first kind -/

/-- `x • u = y • w` for distinct integral roots of positive rank forces `x = 0`. -/
lemma eq_zero_of_smul_eq_smul {u w : MukaiVector ℤ} (hu : IsRoot d u)
    (hw : IsRoot d w) (hur : 0 < u.r) (hwr : 0 < w.r) (hne : u ≠ w) {x y : ℤ}
    (h : x • u = y • w) : x = 0 := by
  have hp := congrArg (fun v => pairing d v v) h
  simp only [pairing_smul_left, pairing_smul_right] at hp
  rw [show pairing d u u = -2 from hu, show pairing d w w = -2 from hw] at hp
  have hxy : (x - y) * (x + y) = 0 := by
    have h2 : (2 : ℤ) * ((x - y) * (x + y)) = 0 := by linear_combination -hp
    exact (mul_eq_zero.1 h2).resolve_left two_ne_zero
  have hrr := congrArg MukaiVector.r h
  simp only [smul_r] at hrr
  rcases mul_eq_zero.1 hxy with h1 | h1
  · have hxy' : x = y := by linarith
    by_contra hx
    apply hne
    rw [hxy'] at h hx
    ext
    · exact mul_left_cancel₀ hx (congrArg MukaiVector.r h)
    · exact mul_left_cancel₀ hx (congrArg MukaiVector.c h)
    · exact mul_left_cancel₀ hx (congrArg MukaiVector.s h)
  · have hy : y = -x := by linarith
    rw [hy] at hrr
    nlinarith [mul_pos hur hwr, sq_nonneg x]

/-- `g = -⟨u, w⟩ ≥ 3` for distinct integral roots of positive rank. -/
lemma three_le_neg_pairing (hd : 0 < d) {u w : MukaiVector ℤ} (hu : IsRoot d u)
    (hw : IsRoot d w) (hur : 0 < u.r) (hwr : 0 < w.r) (hne : u ≠ w) : 3 ≤ -pairing d u w := by
  have := pairing_le_neg_three hd hu hw hur hwr hne
  linarith

/-- **The chain of half-turns is injective.** -/
theorem halfTurnChain_injective (hd : 0 < d) {u w : MukaiVector ℤ} (hu : IsRoot d u)
    (hw : IsRoot d w) (hur : 0 < u.r) (hwr : 0 < w.r) (hne : u ≠ w) :
    Function.Injective (halfTurnChain (-pairing d u w) u w) := by
  have hg : 2 ≤ -pairing d u w := by linarith [three_le_neg_pairing hd hu hw hur hwr hne]
  have hmono : ∀ {m n : ℕ}, m < n → Quiver.Kronecker.u (-pairing d u w) m <
      Quiver.Kronecker.u (-pairing d u w) n := fun h => Quiver.Kronecker.u_strictMono_nat hg h
  intro m n hmn
  have e := halfTurnChain_eq (R := ℤ) (-pairing d u w) u w
  simp only [Int.cast_id] at e
  rw [e, e] at hmn
  have : (Quiver.Kronecker.u (-pairing d u w) m - Quiver.Kronecker.u (-pairing d u w) n) • u =
      (Quiver.Kronecker.u (-pairing d u w) ((m : ℤ) - 1) -
        Quiver.Kronecker.u (-pairing d u w) ((n : ℤ) - 1)) • w := by
    rw [sub_smul, sub_smul]
    exact sub_eq_sub_iff_sub_eq_sub.1 hmn
  have h0 := eq_zero_of_smul_eq_smul hu hw hur hwr hne this
  rcases lt_trichotomy m n with h | h | h
  · linarith [hmono h]
  · exact h
  · linarith [hmono h]

/-- The chain stays in the plane of `u` and `w`: `wallDet v_m u w = 0`. -/
lemma wallDet_halfTurnChain (g : ℤ) (u w : MukaiVector ℤ) (m : ℕ) :
    wallDet (halfTurnChain g u w m) u w = 0 := by
  have e := halfTurnChain_eq (R := ℤ) g u w m
  simp only [Int.cast_id] at e
  rw [e, sub_eq_add_neg, ← neg_smul]
  exact wallDet_smul_add_smul _ _ u w

/-- **A geodesic of the first kind passes through infinitely many holes.** For distinct integral
roots `u`, `w` of positive rank, infinitely many integral roots of positive rank have their hole
on the wall line of `u` and `w`, the geodesic through the holes of `u` and `w`. -/
theorem infinite_setOf_wallLine_eq_zero (hd : 0 < d) {u w : MukaiVector ℤ} (hu : IsRoot d u)
    (hw : IsRoot d w) (hur : 0 < u.r) (hwr : 0 < w.r) (hne : u ≠ w) :
    {δ : MukaiVector ℤ | IsRoot d δ ∧ 0 < δ.r ∧
      wallLine d u.toReal w.toReal (toModel d δ.toReal) = 0}.Infinite := by
  have hd' : (d : ℝ) ≠ 0 := by exact_mod_cast hd.ne'
  have huw : pairing d u w = -(-pairing d u w) := by rw [neg_neg]
  refine Set.infinite_of_injective_forall_mem (halfTurnChain_injective hd hu hw hur hwr hne)
    fun m => ⟨(halfTurnChain_isRoot hu hw huw m).1, r_pos_halfTurnChain hd hu hw hur hwr m, ?_⟩
  have hr := r_pos_halfTurnChain hd hu hw hur hwr m
  have h := wallLine_toModel_mul_r hd' (f := (halfTurnChain (-pairing d u w) u w m).toReal)
    (by simpa using hr.ne') u.toReal w.toReal
  rw [wallDet_map, wallDet_halfTurnChain, map_zero] at h
  have hr' : ((halfTurnChain (-pairing d u w) u w m).toReal.r) ≠ 0 := by simpa using hr.ne'
  exact (mul_eq_zero.1 h).resolve_right hr'

/-! ### The holes accumulate at an end -/

/-- The end `u - μ⁻¹ w` of the geodesic through the holes of `u` and `w`. -/
def chainEnd (d : ℤ) (u w : MukaiVector ℤ) : MukaiVector ℝ :=
  u.toReal - (Matrix.sl2Rate (-pairing d u w : ℤ))⁻¹ • w.toReal

/-- The end is isotropic. -/
theorem isIsotropic_chainEnd (hd : 0 < d) {u w : MukaiVector ℤ} (hu : IsRoot d u)
    (hw : IsRoot d w) (hur : 0 < u.r) (hwr : 0 < w.r) (hne : u ≠ w) :
    IsIsotropic (d : ℝ) (chainEnd d u w) := by
  have hg : (2 : ℝ) ≤ ((-pairing d u w : ℤ) : ℝ) := by
    have := three_le_neg_pairing hd hu hw hur hwr hne
    exact_mod_cast (by linarith : (2 : ℤ) ≤ -pairing d u w)
  have hμ := Matrix.sl2Rate_sq_sub_mul_add_one hg
  have hμ0 := (Matrix.sl2Rate_pos hg).ne'
  unfold IsIsotropic chainEnd
  rw [sub_eq_add_neg, ← neg_smul]
  simp only [pairing_add_left, pairing_add_right, pairing_smul_left, pairing_smul_right,
    pairing_toReal, pairing_comm d w u]
  rw [show pairing d u u = -2 from hu, show pairing d w w = -2 from hw]
  push_cast at hμ hμ0 ⊢
  field_simp
  linear_combination (-2 : ℝ) * hμ

/-- The end has nonzero rank: it is a point of the parabola, not the cusp `∞`. -/
theorem chainEnd_r_ne_zero (hd : 0 < d) {u w : MukaiVector ℤ} (hu : IsRoot d u)
    (hw : IsRoot d w) (hur : 0 < u.r) (hwr : 0 < w.r) (hne : u ≠ w) :
    (chainEnd d u w).r ≠ 0 := by
  set g := -pairing d u w
  have hg3 := three_le_neg_pairing hd hu hw hur hwr hne
  have hg : (2 : ℝ) ≤ g := by exact_mod_cast (by linarith : (2 : ℤ) ≤ g)
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  set x := (Matrix.sl2Rate (g : ℝ))⁻¹
  have hx1 : x < 1 := by
    have hg2 : (2 : ℝ) < g := by exact_mod_cast (by linarith : (2 : ℤ) < g)
    exact inv_lt_one_of_one_lt₀ (Matrix.one_lt_sl2Rate hg2)
  intro hr
  rcases (isIsotropic_iff hd' _).1 (isIsotropic_chainEnd hd hu hw hur hwr hne) with
    ⟨hr', -⟩ | ⟨s, hs⟩
  · exact hr' hr
  -- the end would be `s • (0, 0, 1)`
  have hdet : wallDet (chainEnd d u w) u.toReal w.toReal = 0 := by
    have : chainEnd d u w = (1 : ℝ) • u.toReal + (-x) • w.toReal := by
      unfold chainEnd
      rw [one_smul, neg_smul, ← sub_eq_add_neg]
    rw [this]
    exact wallDet_smul_add_smul _ _ _ _
  rw [hs] at hdet
  have hpt : wallDet (s • (point : MukaiVector ℝ)) u.toReal w.toReal =
      s * ((wallDet point u w : ℤ) : ℝ) := by
    simp [wallDet, point]
    ring
  rw [hpt] at hdet
  rcases mul_eq_zero.1 hdet with h0 | h0
  · -- `s = 0`: then `u = x • w`, and pairing with `w` gives `g = 2x < 2`
    rw [h0, zero_smul] at hs
    have huw : u.toReal = x • w.toReal := by
      have := hs
      unfold chainEnd at this
      exact sub_eq_zero.1 this
    have hp := congrArg (fun v => pairing (d : ℝ) v w.toReal) huw
    simp only [pairing_smul_left, pairing_toReal] at hp
    rw [show pairing d w w = -2 from hw, show pairing d u w = -g by simp [g]] at hp
    push_cast at hp
    have : (g : ℝ) = 2 * x := by linarith
    have hx0 : 0 < x := inv_pos.2 (Matrix.sl2Rate_pos hg)
    linarith
  · have h0' : wallDet point u w = 0 := by exact_mod_cast h0
    have := eq_zero_of_wallDet_eq_zero hd hu hw (Ne.symm hne) (ne_neg_of_r_pos hur hwr)
      (isIsotropic_point d) h0'
    have h1 := congrArg MukaiVector.s this
    simp [point] at h1

/-- **The holes of the chain accumulate at an end of the geodesic.** The chart points of the
classes `v_{k+1}` of the chain of half-turns of `u` and `w` converge to the chart point of the
isotropic class `u - μ⁻¹ w`, a point of the parabola (`isIsotropic_chainEnd`,
`chainEnd_r_ne_zero`, `MukaiVector.isIsotropic_iff`). -/
theorem tendsto_toModel_halfTurnChain (hd : 0 < d) {u w : MukaiVector ℤ} (hu : IsRoot d u)
    (hw : IsRoot d w) (hur : 0 < u.r) (hwr : 0 < w.r) (hne : u ≠ w) :
    Tendsto (fun k : ℕ => toModel d (halfTurnChain (-pairing d u w) u w (k + 1)).toReal) atTop
      (𝓝 (toModel d (chainEnd d u w))) := by
  set g := -pairing d u w
  have hg3 := three_le_neg_pairing hd hu hw hur hwr hne
  have hg : 2 ≤ g := by linarith
  -- the chart point of `u - x • w`
  set φ : ℝ → ℝ × ℝ := fun x => toModel d (u.toReal - x • w.toReal)
  have hφ : ∀ k : ℕ, toModel d (halfTurnChain g u w (k + 1)).toReal =
      φ ((Quiver.Kronecker.u g k : ℝ) / Quiver.Kronecker.u g (k + 1)) := by
    intro k
    have hpos : (0 : ℝ) < Quiver.Kronecker.u g ((k + 1 : ℕ) : ℤ) :=
      Quiver.Kronecker.u_pos hg (by omega)
    have e := halfTurnChain_eq (R := ℤ) g u w (k + 1)
    simp only [Int.cast_id] at e
    rw [e, ← toModel_smul (d := (d : ℝ)) (inv_ne_zero hpos.ne')]
    simp only [φ]
    congr 1
    have hne0 : (Quiver.Kronecker.u g ((k : ℤ) + 1) : ℝ) ≠ 0 := by
      have := hpos.ne'
      push_cast at this
      exact this
    push_cast
    ext <;> simp <;> field_simp
  simp only [hφ]
  have hlim := Quiver.Kronecker.tendsto_u_div_inv hg
  set ψ : ℝ → ℝ × ℝ := fun x =>
    (((u.c : ℝ) - x * w.c) / ((u.r : ℝ) - x * w.r),
      ((u.s : ℝ) - x * w.s) / ((d : ℝ) * ((u.r : ℝ) - x * w.r)))
  have hφψ : φ = ψ := by
    funext x
    simp [φ, ψ, toModel]
  have hcont : ContinuousAt ψ (Matrix.sl2Rate (g : ℝ))⁻¹ := by
    have hr := chainEnd_r_ne_zero hd hu hw hur hwr hne
    simp only [chainEnd, sub_r, smul_r, toReal_r] at hr
    have hr' : (u.r : ℝ) - (Matrix.sl2Rate (g : ℝ))⁻¹ * w.r ≠ 0 := hr
    have hd' : (d : ℝ) ≠ 0 := by exact_mod_cast hd.ne'
    have hlin : ∀ a b : ℝ, Continuous (fun x : ℝ => a - x * b) := fun a b =>
      continuous_const.sub (continuous_id.mul continuous_const)
    apply ContinuousAt.prodMk
    · exact ContinuousAt.div (hlin _ _).continuousAt (hlin _ _).continuousAt hr'
    · exact ContinuousAt.div (hlin _ _).continuousAt
        (continuous_const.mul (hlin _ _)).continuousAt (mul_ne_zero hd' hr')
  rw [← hφψ] at hcont
  have h := hcont.tendsto.comp hlim
  simp only [Function.comp_def] at h
  exact h

/-- The chains starting in opposite directions converge to different slopes. -/
theorem chainEnd_slope_ne_swap (hd : 0 < d) {u w : MukaiVector ℤ} (hu : IsRoot d u)
    (hw : IsRoot d w) (hur : 0 < u.r) (hwr : 0 < w.r) (hne : u ≠ w) :
    (toModel d (chainEnd d u w)).1 ≠ (toModel d (chainEnd d w u)).1 := by
  set g := -pairing d u w
  have hg : (2 : ℝ) < g := by
    have := three_le_neg_pairing hd hu hw hur hwr hne
    exact_mod_cast (show (2 : ℤ) < g by omega)
  set x := (Matrix.sl2Rate (g : ℝ))⁻¹
  have hx : x < 1 := inv_lt_one_of_one_lt₀ (Matrix.one_lt_sl2Rate hg)
  have hx0 : 0 < x := inv_pos.2 (Matrix.sl2Rate_pos hg.le)
  have hx2 : 1 - x ^ 2 ≠ 0 := by nlinarith [mul_pos (sub_pos.mpr hx) (show 0 < 1 + x by linarith)]
  have hs : (u.c : ℝ) * w.r - (w.c : ℝ) * u.r ≠ 0 := by
    exact_mod_cast slope_ne_of_ne hd hu hw hur hwr hne.symm
  intro heq
  have h := (div_eq_div_iff (chainEnd_r_ne_zero hd hu hw hur hwr hne)
    (chainEnd_r_ne_zero hd hw hu hwr hur hne.symm)).1 heq
  simp only [chainEnd, pairing_comm d w u, sub_r, sub_c, smul_r, smul_c, toReal_r, toReal_c] at h
  change ((u.c : ℝ) - x * w.c) * (w.r - x * u.r) =
    (w.c - x * u.c) * (u.r - x * w.r) at h
  apply mul_ne_zero hx2 hs
  linear_combination h

/-- The chart endpoint lies on the parabola at its intersection with the wall of the two holes. -/
theorem chainEnd_mem_wall (hd : 0 < d) {u w : MukaiVector ℤ} (hu : IsRoot d u)
    (hw : IsRoot d w) (hur : 0 < u.r) (hwr : 0 < w.r) (hne : u ≠ w) :
    let p := toModel d (chainEnd d u w)
    p.2 = p.1 ^ 2 ∧ wallLine d u.toReal w.toReal p = 0 := by
  have hd' : (d : ℝ) ≠ 0 := by exact_mod_cast hd.ne'
  have hr := chainEnd_r_ne_zero hd hu hw hur hwr hne
  constructor
  · apply sub_eq_zero.mp
    rw [toModel_snd_sub_sq hd' hr, show pairing (d : ℝ) (chainEnd d u w) (chainEnd d u w) = 0
      from isIsotropic_chainEnd hd hu hw hur hwr hne]
    simp
  · apply (mul_eq_zero.mp ?_).resolve_right hr
    rw [wallLine_toModel_mul_r hd' hr]
    simpa only [chainEnd, one_smul, neg_smul, sub_eq_add_neg] using
      wallDet_smul_add_smul (1 : ℝ) (-(Matrix.sl2Rate (-pairing d u w : ℤ))⁻¹) u.toReal w.toReal

/-- The two limits obtained by reversing the chain of half-turns are precisely the two ends of
the geodesic, where its wall line meets the boundary parabola. -/
theorem wallLine_on_parabola_iff (hd : 0 < d) {u w : MukaiVector ℤ} (hu : IsRoot d u)
    (hw : IsRoot d w) (hur : 0 < u.r) (hwr : 0 < w.r) (hne : u ≠ w) (x : ℝ) :
    wallLine d u.toReal w.toReal (x, x ^ 2) = 0 ↔
      x = (toModel d (chainEnd d u w)).1 ∨ x = (toModel d (chainEnd d w u)).1 := by
  set a := (toModel d (chainEnd d u w)).1
  set b := (toModel d (chainEnd d w u)).1
  have hab : a ≠ b := chainEnd_slope_ne_swap hd hu hw hur hwr hne
  obtain ⟨ha, ha0⟩ := chainEnd_mem_wall hd hu hw hur hwr hne
  obtain ⟨hb, hb0⟩ := chainEnd_mem_wall hd hw hu hwr hur hne.symm
  have hpa : (a, a ^ 2) = toModel d (chainEnd d u w) := Prod.ext rfl ha.symm
  have hpb : (b, b ^ 2) = toModel d (chainEnd d w u) := Prod.ext rfl hb.symm
  have hA : wallLine d u.toReal w.toReal (a, a ^ 2) = 0 := hpa ▸ ha0
  have hB : wallLine d u.toReal w.toReal (b, b ^ 2) = 0 := by
    rw [hpb]
    unfold wallLine at hb0 ⊢
    linear_combination -hb0
  refine ⟨fun hx => ?_, fun h => h.elim (fun e => e ▸ hA) (fun e => e ▸ hB)⟩
  set A := (d : ℝ) * (u.toReal.c * w.toReal.r - w.toReal.c * u.toReal.r)
  set B := u.toReal.r * w.toReal.s - w.toReal.r * u.toReal.s
  set C := u.toReal.s * w.toReal.c - w.toReal.s * u.toReal.c
  have hA0 : A ≠ 0 := mul_ne_zero (by exact_mod_cast hd.ne')
    (by simp only [toReal_c, toReal_r]; exact_mod_cast slope_ne_of_ne hd hu hw hur hwr hne.symm)
  change A * a ^ 2 + B * a + C = 0 at hA
  change A * b ^ 2 + B * b + C = 0 at hB
  change A * x ^ 2 + B * x + C = 0 at hx
  have hs : A * (a + b) + B = 0 := by
    apply (mul_eq_zero.mp ?_).resolve_left (sub_ne_zero.mpr hab)
    linear_combination hA - hB
  have : A * ((x - a) * (x - b)) = 0 := by
    linear_combination hx - hA - (x - a) * hs
  simpa [sub_eq_zero] using mul_eq_zero.mp ((mul_eq_zero.mp this).resolve_left hA0)

/-- Every end of the geodesic through two holes is the limit of a sequence of distinct holes of
positive-rank roots on that geodesic. -/
theorem exists_tendsto_holes_of_wallLine (hd : 0 < d) {u w : MukaiVector ℤ} (hu : IsRoot d u)
    (hw : IsRoot d w) (hur : 0 < u.r) (hwr : 0 < w.r) (hne : u ≠ w) {x : ℝ}
    (hx : wallLine d u.toReal w.toReal (x, x ^ 2) = 0) :
    ∃ f : ℕ → MukaiVector ℤ, Function.Injective f ∧
      (∀ n, IsRoot d (f n) ∧ 0 < (f n).r ∧ wallDet (f n) u w = 0) ∧
      Tendsto (fun n => toModel d (f n).toReal) atTop (𝓝 (x, x ^ 2)) := by
  have chain {v v' : MukaiVector ℤ} (hv : IsRoot d v) (hv' : IsRoot d v') (hr : 0 < v.r)
      (hr' : 0 < v'.r) (hvv : v ≠ v') :
      ∃ f : ℕ → MukaiVector ℤ, Function.Injective f ∧
        (∀ n, IsRoot d (f n) ∧ 0 < (f n).r ∧ wallDet (f n) v v' = 0) ∧
        Tendsto (fun n => toModel d (f n).toReal) atTop (𝓝 (toModel d (chainEnd d v v'))) := by
    let g := -pairing d v v'
    refine ⟨fun n => halfTurnChain g v v' (n + 1),
      (halfTurnChain_injective hd hv hv' hr hr' hvv).comp Nat.succ_injective,
      fun n => ⟨(halfTurnChain_isRoot hv hv' (neg_neg _).symm _).1,
        r_pos_halfTurnChain hd hv hv' hr hr' _, wallDet_halfTurnChain _ _ _ _⟩,
      tendsto_toModel_halfTurnChain hd hv hv' hr hr' hvv⟩
  rcases (wallLine_on_parabola_iff hd hu hw hur hwr hne x).1 hx with rfl | rfl
  · have hp := (chainEnd_mem_wall hd hu hw hur hwr hne).1
    rw [← hp, Prod.mk.eta]
    exact chain hu hw hur hwr hne
  · have hp := (chainEnd_mem_wall hd hw hu hwr hur hne.symm).1
    rw [← hp, Prod.mk.eta]
    obtain ⟨f, hf, hroot, hlim⟩ := chain hw hu hwr hur hne.symm
    refine ⟨f, hf, fun n => ⟨(hroot n).1, (hroot n).2.1, ?_⟩, hlim⟩
    have hdet := (hroot n).2.2
    unfold wallDet at hdet ⊢
    linear_combination -hdet

end AlgebraicGeometry.K3.PicardRankOne
