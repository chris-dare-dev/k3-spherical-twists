/-
Copyright (c) 2026 Chris Dare. All rights reserved.
Released under the MIT license.
-/
import K3Twists.LinearAlgebra.Lattice.Mukai.PicardRankOne
import K3Twists.LinearAlgebra.Matrix.SpecialLinearGroup.DeckRepresentation

/-!
# The three-by-three deck representation on Mukai vectors of a double plane

On a double plane (`d = 1`, `L² = 2`) write a Mukai vector as `(r, c, s)`, so that
`v(L^c) = lineBundle 1 c = (1, c, c² + 1)`, the Euler form is `M(a, b) = -pairing 1 a b =
r_a s_b + r_b s_a - 2 c_a c_b`, and `⊗L^n` acts by
`τ_n (r, c, s) = (r, c + n r, s + 2 n c + n² r)` (`DoublePlaneDeck.tensorL`). The representation
`ρ₃` sends the twist `T_i` along `L^i` to

  `ρ₃(T_i) u = u - 3 (c - i r) v(L^i)`, `ρ₃(T_i⁻¹) u = u + 3 (c - i r) v(L^i)`,

two maps inverse to each other because `u ↦ c - i r` vanishes on `v(L^i)`.

## Main results

* `DoublePlaneDeck.proj_rep3`: the map `(r, c, s) ↦ (r, 3c)` carries `ρ₃` to the two-by-two
  deck representation `DoublePlaneDeck.rep`; `DoublePlaneDeck.rep3_point`: `ρ₃` fixes the class
  of a point.
* `DoublePlaneDeck.rep3_D`: `ρ₃(T₀T₁T₂) = τ_{-3}`, and `DoublePlaneDeck.tensorL_conj_rho3`:
  `τ_n ρ₃(T_i) τ_{-n} = ρ₃(T_{i+n})`, the twist along `L^{i+n}`.
* `DoublePlaneDeck.euler_tensorL`, `DoublePlaneDeck.disc_tensorL`,
  `DoublePlaneDeck.euler_tensorL_eq_sq`: the expansion of `M(a, τ_n b)`, the invariance of
  `Δ = rs - c²` under `τ_n`, and the completed square.
* `DoublePlaneDeck.euler_not_invariant`: the Euler form is not `ρ₃`-invariant (two explicit
  vectors); `DoublePlaneDeck.chiMinus_rep3`: the antisymmetric form `3(r_a c_b - r_b c_a)` is.
* `DoublePlaneDeck.thetaThree`: `(r, c, s) ↦ τ₂(r, -c, s)`, an involution sending `v(L^c)` to
  `v(L^{2-c})` with `θ₃ ρ₃(T_a) θ₃⁻¹ = ρ₃(T_{2-a}⁻¹)`.
-/

open Matrix MukaiVector
open scoped MatrixGroups

namespace DoublePlaneDeck

variable {R : Type*} [CommRing R]

/-- `⊗L^n` on Mukai vectors of a double plane: `(r, c, s) ↦ (r, c + n r, s + 2 n c + n² r)`. -/
def tensorL (n : R) : MukaiVector R →ₗ[R] MukaiVector R where
  toFun u := ⟨u.r, u.c + n * u.r, u.s + 2 * n * u.c + n ^ 2 * u.r⟩
  map_add' u v := by ext <;> simp <;> ring
  map_smul' a u := by ext <;> simp <;> ring

@[simp] lemma tensorL_r (n : R) (u : MukaiVector R) : (tensorL n u).r = u.r := rfl
@[simp] lemma tensorL_c (n : R) (u : MukaiVector R) : (tensorL n u).c = u.c + n * u.r := rfl
@[simp] lemma tensorL_s (n : R) (u : MukaiVector R) :
    (tensorL n u).s = u.s + 2 * n * u.c + n ^ 2 * u.r := rfl

/-- `τ_n v(L^m) = v(L^{m+n})`. -/
theorem tensorL_lineBundle (n m : R) : tensorL n (lineBundle 1 m) = lineBundle 1 (m + n) := by
  ext <;> simp [lineBundle]; ring

theorem tensorL_add (m n : R) (u : MukaiVector R) :
    tensorL m (tensorL n u) = tensorL (m + n) u := by
  ext <;> simp <;> ring

/-- `ρ₃(T_i) u = u - 3 (c - i r) v(L^i)`. -/
def rho3 (i : R) : MukaiVector R →ₗ[R] MukaiVector R where
  toFun u := u - (3 * (u.c - i * u.r)) • lineBundle 1 i
  map_add' u v := by ext <;> simp [lineBundle] <;> ring
  map_smul' a u := by ext <;> simp [lineBundle] <;> ring

/-- `ρ₃(T_i⁻¹) u = u + 3 (c - i r) v(L^i)`. -/
def rho3Inv (i : R) : MukaiVector R →ₗ[R] MukaiVector R where
  toFun u := u + (3 * (u.c - i * u.r)) • lineBundle 1 i
  map_add' u v := by ext <;> simp [lineBundle] <;> ring
  map_smul' a u := by ext <;> simp [lineBundle] <;> ring

lemma rho3_apply (i : R) (u : MukaiVector R) :
    rho3 i u = u - (3 * (u.c - i * u.r)) • lineBundle 1 i := rfl

lemma rho3Inv_apply (i : R) (u : MukaiVector R) :
    rho3Inv i u = u + (3 * (u.c - i * u.r)) • lineBundle 1 i := rfl

theorem rho3_rho3Inv (i : R) (u : MukaiVector R) : rho3 i (rho3Inv i u) = u := by
  ext <;> simp [rho3_apply, rho3Inv_apply, lineBundle] <;> ring

theorem rho3Inv_rho3 (i : R) (u : MukaiVector R) : rho3Inv i (rho3 i u) = u := by
  ext <;> simp [rho3_apply, rho3Inv_apply, lineBundle] <;> ring

/-- `ρ₃(T_i)` as a unit of `End(MukaiVector R)`. -/
def rho3Unit (i : R) : (Module.End R (MukaiVector R))ˣ where
  val := rho3 i
  inv := rho3Inv i
  val_inv := LinearMap.ext fun u => rho3_rho3Inv i u
  inv_val := LinearMap.ext fun u => rho3Inv_rho3 i u

variable (R) in
/-- The representation `ρ₃` of the free group on `T₀, T₁, T₂`. -/
def rep3 : FreeGroup (Fin 3) →* (Module.End R (MukaiVector R))ˣ :=
  FreeGroup.lift fun i => rho3Unit (i : R)

lemma rep3_of (i : Fin 3) : rep3 R (FreeGroup.of i) = rho3Unit (i : R) := FreeGroup.lift_apply_of

/-- `ρ₃` fixes the class `(0, 0, 1)` of a point. -/
theorem rho3_point (i : R) : rho3 i (point : MukaiVector R) = point := by
  ext <;> simp [rho3_apply, point]

theorem rho3Inv_point (i : R) : rho3Inv i (point : MukaiVector R) = point := by
  ext <;> simp [rho3Inv_apply, point]

theorem rep3_point (g : FreeGroup (Fin 3)) :
    ((rep3 R g : Module.End R (MukaiVector R)) point) = point := by
  induction g using FreeGroup.induction_on with
  | one => rfl
  | of i => rw [rep3_of]; exact rho3_point _
  | inv_of i h => rw [map_inv, rep3_of]; exact rho3Inv_point _
  | mul x y hx hy => rw [map_mul, Units.val_mul, mul_apply_eq_comp, hy, hx]

/-! ### Comparison with the two-by-two representation -/

/-- The map `(r, c, s) ↦ (r, 3c)`. -/
def proj (u : MukaiVector ℤ) : Fin 2 → ℤ := ![u.r, 3 * u.c]

theorem proj_rho3 (i : ℤ) (u : MukaiVector ℤ) : proj (rho3 i u) = genMatrix i *ᵥ proj u := by
  ext a; fin_cases a <;>
    simp [proj, rho3_apply, lineBundle, genMatrix, mulVec, dotProduct, Fin.sum_univ_two] <;> ring

theorem proj_rho3Inv (i : ℤ) (u : MukaiVector ℤ) :
    proj (rho3Inv i u) = genInvMatrix i *ᵥ proj u := by
  ext a; fin_cases a <;>
    simp [proj, rho3Inv_apply, lineBundle, genInvMatrix, mulVec, dotProduct, Fin.sum_univ_two] <;>
    ring

/-- **`(r, c, s) ↦ (r, 3c)` carries `ρ₃` to `ρ`.** So the first two coordinates `(r, c)` of
`ρ₃(g) v(L^c)` satisfy `(r, 3c) = ρ(g) v_c`. -/
theorem proj_rep3 (g : FreeGroup (Fin 3)) (u : MukaiVector ℤ) :
    proj ((rep3 ℤ g : Module.End ℤ (MukaiVector ℤ)) u) = (rep g : Matrix (Fin 2) (Fin 2) ℤ) *ᵥ
      proj u := by
  induction g using FreeGroup.induction_on generalizing u with
  | one => simp
  | of i => rw [rep3_of, rep_of, coe_gen]; exact proj_rho3 _ _
  | inv_of i _ =>
    rw [map_inv, map_inv, rep3_of, rep_of, coe_gen_inv]; exact proj_rho3Inv _ _
  | mul x y hx hy =>
    rw [map_mul, Units.val_mul, mul_apply_eq_comp, hx, hy, map_mul, SpecialLinearGroup.coe_mul,
      mulVec_mulVec]

theorem proj_lineBundle (c : ℤ) : proj (lineBundle 1 c) = vc c := by
  ext a; fin_cases a <;> simp [proj, lineBundle, vc]

/-! ### The cusp `D = T₀T₁T₂` and the twists along all `L^m` -/

/-- `ρ₃(T₀) ρ₃(T₁) ρ₃(T₂) = τ_{-3}`. -/
theorem rho3_D (u : MukaiVector R) : rho3 0 (rho3 1 (rho3 2 u)) = tensorL (-3) u := by
  ext <;> simp [rho3_apply, lineBundle] <;> ring

theorem rep3_D (u : MukaiVector R) :
    (rep3 R (FreeGroup.of 0 * FreeGroup.of 1 * FreeGroup.of 2) : Module.End R (MukaiVector R)) u =
      tensorL (-3) u := by
  simp only [map_mul, Units.val_mul, mul_apply_eq_comp, rep3_of]
  convert rho3_D (R := R) u using 3 <;> simp [rho3Unit]

/-- `τ_n ρ₃(T_i) τ_{-n} = ρ₃(T_{i+n})`: conjugation by `⊗L^n` is the twist along `L^{i+n}`. -/
theorem tensorL_conj_rho3 (n i : R) (u : MukaiVector R) :
    tensorL n (rho3 i (tensorL (-n) u)) = rho3 (i + n) u := by
  ext <;> simp [rho3_apply, lineBundle] <;> ring

/-! ### The Euler form and the discriminant -/

/-- The Euler form `M(a, b) = r_a s_b + r_b s_a - 2 c_a c_b = -⟨a, b⟩` on a double plane. -/
def euler (a b : MukaiVector R) : R := a.r * b.s + b.r * a.s - 2 * a.c * b.c

lemma euler_eq_neg_pairing (a b : MukaiVector R) : euler a b = -pairing 1 a b := by
  simp [euler, pairing]; ring

/-- `Δ = rs - c²`. -/
def disc (u : MukaiVector R) : R := u.r * u.s - u.c ^ 2

theorem euler_tensorL (n : R) (a b : MukaiVector R) :
    euler a (tensorL n b) = n ^ 2 * a.r * b.r + 2 * n * (a.r * b.c - b.r * a.c) + euler a b := by
  simp [euler]; ring

theorem disc_tensorL (n : R) (u : MukaiVector R) : disc (tensorL n u) = disc u := by
  simp [disc]; ring

/-- The completed square: with `μ = c/r`,
`M(a, τ_n b) = r_a r_b [(n + μ_b - μ_a)² + Δ_a/r_a² + Δ_b/r_b²]`. -/
theorem euler_tensorL_eq_sq {K : Type*} [Field K] (n : K) {a b : MukaiVector K} (ha : a.r ≠ 0)
    (hb : b.r ≠ 0) :
    euler a (tensorL n b) = a.r * b.r * ((n + b.c / b.r - a.c / a.r) ^ 2 + disc a / a.r ^ 2 +
      disc b / b.r ^ 2) := by
  simp only [euler, disc, tensorL_r, tensorL_c, tensorL_s]
  field_simp
  ring

/-- `ρ₃(T₀⁻¹)` fixes `v(𝒪) = (1, 0, 1)` and sends `v(L) = (1, 1, 2)` to `(4, 1, 5)`, while
`M((1, 0, 1), (1, 1, 2)) = 3` and `M((1, 0, 1), (4, 1, 5)) = 9`. -/
theorem rho3Inv_zero_values :
    rho3Inv (0 : ℤ) ⟨1, 0, 1⟩ = ⟨1, 0, 1⟩ ∧ rho3Inv (0 : ℤ) ⟨1, 1, 2⟩ = ⟨4, 1, 5⟩ ∧
      euler (⟨1, 0, 1⟩ : MukaiVector ℤ) ⟨1, 1, 2⟩ = 3 ∧
      euler (⟨1, 0, 1⟩ : MukaiVector ℤ) ⟨4, 1, 5⟩ = 9 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · ext <;> simp [rho3Inv_apply, lineBundle]
  · ext <;> simp [rho3Inv_apply, lineBundle]
  · simp [euler]
  · simp [euler]

/-- **The Euler form is not `ρ₃`-invariant.** -/
theorem euler_not_invariant :
    ¬ ∀ a b : MukaiVector ℤ, euler ((rep3 ℤ (FreeGroup.of 0)⁻¹ : Module.End ℤ _) a)
      ((rep3 ℤ (FreeGroup.of 0)⁻¹ : Module.End ℤ _) b) = euler a b := by
  intro h
  have := h ⟨1, 0, 1⟩ ⟨1, 1, 2⟩
  rw [map_inv, rep3_of] at this
  change euler (rho3Inv (0 : ℤ) _) (rho3Inv (0 : ℤ) _) = _ at this
  obtain ⟨h1, h2, h3, h4⟩ := rho3Inv_zero_values
  rw [h1, h2, h3, h4] at this
  norm_num at this

/-- The antisymmetric form `χ⁻(a, b) = 3(r_a c_b - r_b c_a)`, the determinant in the coordinates
`(r, 3c)`. -/
def chiMinus (a b : MukaiVector R) : R := 3 * (a.r * b.c - b.r * a.c)

theorem chiMinus_rho3 (i : R) (a b : MukaiVector R) :
    chiMinus (rho3 i a) (rho3 i b) = chiMinus a b := by
  simp [chiMinus, rho3_apply, lineBundle]; ring

theorem chiMinus_rho3Inv (i : R) (a b : MukaiVector R) :
    chiMinus (rho3Inv i a) (rho3Inv i b) = chiMinus a b := by
  simp [chiMinus, rho3Inv_apply, lineBundle]; ring

/-- **`χ⁻` is `ρ₃`-invariant.** -/
theorem chiMinus_rep3 (g : FreeGroup (Fin 3)) (a b : MukaiVector R) :
    chiMinus ((rep3 R g : Module.End R (MukaiVector R)) a)
      ((rep3 R g : Module.End R (MukaiVector R)) b) = chiMinus a b := by
  induction g using FreeGroup.induction_on generalizing a b with
  | one => rfl
  | of i => rw [rep3_of]; exact chiMinus_rho3 _ _ _
  | inv_of i _ => rw [map_inv, rep3_of]; exact chiMinus_rho3Inv _ _ _
  | mul x y hx hy => rw [map_mul, Units.val_mul, mul_apply_eq_comp, mul_apply_eq_comp, hx, hy]

/-! ### The symmetry `θ₃` -/

/-- `θ₃ (r, c, s) = τ₂ (r, -c, s)`: duality followed by `⊗L²`. -/
def thetaThree (u : MukaiVector R) : MukaiVector R := tensorL 2 ⟨u.r, -u.c, u.s⟩

theorem thetaThree_thetaThree (u : MukaiVector R) : thetaThree (thetaThree u) = u := by
  ext <;> simp [thetaThree]; ring

/-- `θ₃ v(L^c) = v(L^{2-c})`. -/
theorem thetaThree_lineBundle (c : R) : thetaThree (lineBundle 1 c) = lineBundle 1 (2 - c) := by
  ext <;> simp [thetaThree, lineBundle] <;> ring

/-- `θ₃ ρ₃(T_a) θ₃⁻¹ = ρ₃(T_{2-a}⁻¹)`. -/
theorem thetaThree_rho3 (a : R) (u : MukaiVector R) :
    thetaThree (rho3 a (thetaThree u)) = rho3Inv (2 - a) u := by
  ext <;> simp [thetaThree, rho3_apply, rho3Inv_apply, lineBundle] <;> ring

end DoublePlaneDeck
