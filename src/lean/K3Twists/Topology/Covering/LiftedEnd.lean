/-
Copyright (c) 2026 Chris Dare. All rights reserved.
Released under the MIT license.
-/
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Topology.Algebra.Module.LocallyConvex
import Mathlib.Topology.Connected.TotallyDisconnected
import Mathlib.Topology.Homotopy.Lifting

/-!
# Components entered by a lifted ray

A mark over a neighbourhood `U` of an end is a connected component of the inverse image
of `U`. A continuous ray in the base which eventually lies in `U` has a unique such mark
once its initial lift is fixed. The ray is parametrized by real time, with its initial
point at zero and its end at positive infinity. Shrinking the neighbourhood sends the
mark of the ray to its original mark, and homeomorphisms over the base transport marks
and lifted rays together.
-/

open Set Filter Topology

/-- A connected component of the inverse image of a neighbourhood in the base. -/
abbrev CoveringComponent {E X : Type*} [TopologicalSpace E] (p : E → X) (U : Set X) :=
  ConnectedComponents (p ⁻¹' U)

namespace CoveringComponent

variable {E X E' X' : Type*} [TopologicalSpace E] [TopologicalSpace E']
  {p : E → X} {p' : E' → X'} {U V : Set X} {U' : Set X'}

/-- A point belongs to a specified component. -/
def Contains (c : CoveringComponent p U) (e : E) : Prop :=
  ∃ h : p e ∈ U, ConnectedComponents.mk (⟨e, h⟩ : p ⁻¹' U) = c

/-- A continuous map carrying one preimage into another takes components to components. -/
def map (f : C(E, E')) (hf : MapsTo f (p ⁻¹' U) (p' ⁻¹' U')) :
    CoveringComponent p U → CoveringComponent p' U' :=
  ((f.continuous.comp continuous_subtype_val).subtype_mk fun x => hf x.2).connectedComponentsMap

theorem contains_map (f : C(E, E')) (hf : MapsTo f (p ⁻¹' U) (p' ⁻¹' U'))
    {c : CoveringComponent p U} {e : E} (h : c.Contains e) :
    (map f hf c).Contains (f e) := by
  obtain ⟨he, rfl⟩ := h
  exact ⟨hf he, rfl⟩

/-- The component containing a mark after enlarging the neighbourhood. -/
def enlarge (h : U ⊆ V) : CoveringComponent p U → CoveringComponent p V :=
  map (ContinuousMap.id E) (preimage_mono h)

/-- A continuous path which eventually stays over a region eventually stays in exactly
one component of its preimage. -/
theorem existsUnique_eventually_contains (f : C(ℝ, E)) (hf : ∀ᶠ t in atTop, p (f t) ∈ U) :
    ∃! c : CoveringComponent p U, ∀ᶠ t in atTop, c.Contains (f t) := by
  obtain ⟨r, hr⟩ := eventually_atTop.1 hf
  let F : Ici r → p ⁻¹' U := fun t => ⟨f t, hr t t.2⟩
  have hc : Continuous F := (f.continuous.comp continuous_subtype_val).subtype_mk _
  let r₀ : Ici r := ⟨r, by simp⟩
  have hs : PreconnectedSpace (Ici r) := isPreconnected_iff_preconnectedSpace.1 isPreconnected_Ici
  let c : CoveringComponent p U := ConnectedComponents.mk (F r₀)
  have htail : ∀ᶠ t in atTop, c.Contains (f t) := by
    filter_upwards [eventually_ge_atTop r] with t ht
    exact ⟨hr t ht, congrArg hc.connectedComponentsMap
      (Subsingleton.elim (ConnectedComponents.mk (⟨t, ht⟩ : Ici r)) (ConnectedComponents.mk r₀))⟩
  refine ⟨c, htail, fun d hd => ?_⟩
  obtain ⟨t, ⟨_, hd'⟩, ⟨_, hc'⟩⟩ := (hd.and htail).exists
  exact hd'.symm.trans hc'

variable [TopologicalSpace X] [TopologicalSpace X']

/-- The lift of a nonempty connected piece of a sheet lies in a unique component above
the neighbourhood. This selects the marked puncture or cusp meeting a geometric section. -/
theorem existsUnique_contains_section {S : Set X} (hS : IsConnected S) (hU : S ⊆ U)
    (s : C(S, E)) (hs : ∀ x, p (s x) = x.1) :
    ∃! c : CoveringComponent p U, ∀ x, c.Contains (s x) := by
  obtain ⟨x₀, hx₀⟩ := hS.nonempty
  have : PreconnectedSpace S := isPreconnected_iff_preconnectedSpace.1 hS.isPreconnected
  let F : S → p ⁻¹' U := fun x => ⟨s x, show p (s x) ∈ U from (hs x).symm ▸ hU x.2⟩
  have hF : Continuous F := s.continuous.subtype_mk _
  let c : CoveringComponent p U := ConnectedComponents.mk (F ⟨x₀, hx₀⟩)
  have hall (x : S) : c.Contains (s x) := by
    exact ⟨(F x).2, congrArg hF.connectedComponentsMap
      (Subsingleton.elim (ConnectedComponents.mk x) (ConnectedComponents.mk (⟨x₀, hx₀⟩ : S)))⟩
  refine ⟨c, hall, fun d hd => ?_⟩
  obtain ⟨_, heq⟩ := hd ⟨x₀, hx₀⟩
  exact heq.symm

/-- The lift of the ray `γ` starting at `e` eventually enters the component `c`. -/
def Enters (γ : C(ℝ, X)) (e : E) (c : CoveringComponent p U) : Prop :=
  ∃ F : C(ℝ, E), F 0 = e ∧ p ∘ F = γ ∧ ∀ᶠ t in atTop, c.Contains (F t)

/-- On a covering, there is exactly one end component entered by a ray which eventually
stays in its base neighbourhood. -/
theorem existsUnique_enters (hp : IsCoveringMap p) (γ : C(ℝ, X)) (e : E)
    (he : p e = γ 0) (hU : ∀ᶠ t in atTop, γ t ∈ U) :
    ∃! c : CoveringComponent p U, Enters γ e c := by
  obtain ⟨F, ⟨hF₀, hF⟩, hu⟩ := hp.existsUnique_continuousMap_lifts γ 0 e he
  obtain ⟨c, hc, huniq⟩ := existsUnique_eventually_contains F
    (by simpa only [← hF, Function.comp_apply] using hU)
  refine ⟨c, ⟨F, hF₀, hF, hc⟩, ?_⟩
  rintro d ⟨G, hG₀, hG, hd⟩
  exact huniq d (hu G ⟨hG₀, hG⟩ ▸ hd)

/-- An entered component of a smaller neighbourhood lies in the entered component of
every larger one. -/
theorem Enters.enlarge {γ : C(ℝ, X)} {e : E} {c : CoveringComponent p U}
    (hc : Enters γ e c) (h : U ⊆ V) : Enters γ e (enlarge h c) := by
  obtain ⟨F, hF₀, hF, ht⟩ := hc
  exact ⟨F, hF₀, hF, ht.mono fun _ hmem => contains_map _ _ hmem⟩

/-- Shrinking a neighbourhood gives exactly one mark visible along the same ray above
its original mark. -/
theorem existsUnique_enters_of_shrink (hp : IsCoveringMap p) (γ : C(ℝ, X)) (e : E)
    (he : p e = γ 0) (h : U ⊆ V) (hU : ∀ᶠ t in atTop, γ t ∈ U)
    {c : CoveringComponent p V} (hc : Enters γ e c) :
    ∃! d : CoveringComponent p U, Enters γ e d ∧ enlarge h d = c := by
  obtain ⟨d, hd, huniq⟩ := existsUnique_enters hp γ e he hU
  have hV := existsUnique_enters hp γ e he (hU.mono fun _ hmem => h hmem)
  exact ⟨d, ⟨hd, hV.unique (hd.enlarge h) hc⟩, fun d' hd' => huniq d' hd'.1⟩

/-- A lift over a map of bases transports the end entered by every ray. In particular,
deck transformations preserve visibility and permute its markings. -/
theorem Enters.map {γ : C(ℝ, X)} {e : E} {c : CoveringComponent p U} (hc : Enters γ e c)
    (f : C(E, E')) (g : C(X, X')) (hfg : ∀ x, p' (f x) = g (p x)) (hg : MapsTo g U U') :
    Enters (g.comp γ) (f e) (map f (fun x hx => hfg x ▸ hg hx) c) := by
  obtain ⟨F, hF₀, hF, ht⟩ := hc
  refine ⟨f.comp F, congrArg f hF₀, funext fun t => ?_, ht.mono fun _ hmem => contains_map _ _ hmem⟩
  exact (hfg (F t)).trans (congrArg g (congrFun hF t))

/-- A homeomorphism carrying one preimage onto another permutes their marks. -/
def equiv (f : E ≃ₜ E') (hf : ∀ x, p x ∈ U ↔ p' (f x) ∈ U') :
    CoveringComponent p U ≃ CoveringComponent p' U' where
  toFun := map (⟨f, f.continuous⟩ : C(E, E')) (fun x hx => (hf x).1 hx)
  invFun := map (⟨f.symm, f.symm.continuous⟩ : C(E', E))
    (fun x hx => (hf (f.symm x)).2 (by simpa using hx))
  left_inv c := by
    obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe c
    exact congrArg ConnectedComponents.mk (Subtype.ext (f.symm_apply_apply x.1))
  right_inv c := by
    obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe c
    exact congrArg ConnectedComponents.mk (Subtype.ext (f.apply_symm_apply x.1))

/-- The marked end is visible precisely when its image is visible from the transported
initial point along the transported ray. The base homeomorphism may move the end. -/
theorem enters_equiv_iff (f : E ≃ₜ E') (g : X ≃ₜ X') (hfg : ∀ x, p' (f x) = g (p x))
    (hU : ∀ x, x ∈ U ↔ g x ∈ U') (γ : C(ℝ, X)) (e : E) (c : CoveringComponent p U) :
    Enters ((⟨g, g.continuous⟩ : C(X, X')).comp γ) (f e) (equiv f (fun x => hfg x ▸ hU (p x)) c) ↔
      Enters γ e c := by
  let h := fun x => hfg x ▸ hU (p x)
  change Enters _ _ (equiv f h c) ↔ _
  constructor
  · intro hc
    have hinv (x : E') : p (f.symm x) = g.symm (p' x) := by
      apply g.injective
      simpa using (hfg (f.symm x)).symm
    have hU' : MapsTo g.symm U' U := fun x hx => (hU (g.symm x)).2 (by simpa using hx)
    have he := hc.map (⟨f.symm, f.symm.continuous⟩ : C(E', E))
      (⟨g.symm, g.symm.continuous⟩ : C(X', X)) hinv hU'
    change Enters _ (f.symm (f e)) ((equiv f h).symm (equiv f h c)) at he
    rw [Equiv.symm_apply_apply, f.symm_apply_apply] at he
    convert he using 1
    ext t
    exact (g.symm_apply_apply _).symm
  · intro hc
    exact hc.map ⟨f, f.continuous⟩ ⟨g, g.continuous⟩ hfg fun x hx => (hU x).1 hx

private theorem component_endpoints_eq {T : Type*} [TopologicalSpace T]
    (F : C(unitInterval, T)) : ConnectedComponents.mk (F 1) = ConnectedComponents.mk (F 0) :=
  congrArg F.continuous.connectedComponentsMap
    (Subsingleton.elim (ConnectedComponents.mk (1 : unitInterval)) (ConnectedComponents.mk 0))

/-- If a homotopy compresses a neighbourhood into a smaller one while preserving the
smaller neighbourhood, inclusion induces a bijection on the components of their preimages
under any covering. The inverse comes from lifting the compression. -/
theorem bijective_enlarge_of_homotopy (hp : IsCoveringMap p) (h : U ⊆ V)
    (H : C(unitInterval × V, V)) (h₀ : ∀ x, H (0, x) = x)
    (h₁ : ∀ x, (H (1, x)).val ∈ U) (hU : ∀ t x, x.val ∈ U → (H (t, x)).val ∈ U) :
    Function.Bijective (enlarge (p := p) h) := by
  let q : C(p ⁻¹' V, V) := ⟨V.restrictPreimage p, hp.continuous.restrictPreimage⟩
  have hq := hp.restrictPreimage V
  let K : C(unitInterval × (p ⁻¹' V), V) :=
    ⟨fun x => H (x.1, q x.2), H.continuous.comp (continuous_fst.prodMk
      (q.continuous.comp continuous_snd))⟩
  let F := hq.liftHomotopy K (ContinuousMap.id _) (fun x => h₀ (q x))
  have hF₀ (x) : F (0, x) = x := hq.liftHomotopy_zero _ _ _ x
  have hF (t x) : p (F (t, x)).val = (H (t, q x)).val :=
    congrArg Subtype.val (congrFun (hq.liftHomotopy_lifts K _ _) (t, x))
  let endpoint : p ⁻¹' V → p ⁻¹' U := fun x => ⟨(F (1, x)).val,
    show p (F (1, x)).val ∈ U from (hF 1 x).symm ▸ h₁ (q x)⟩
  have hc : Continuous endpoint := (continuous_subtype_val.comp
    (F.continuous.comp (continuous_const.prodMk continuous_id))).subtype_mk _
  apply Function.bijective_iff_has_inverse.2
  refine ⟨hc.connectedComponentsMap, ?_, ?_⟩
  · intro c
    obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe c
    let x' : p ⁻¹' V := ⟨x.val, h x.property⟩
    let path : C(unitInterval, p ⁻¹' U) :=
      ⟨fun t => ⟨(F (t, x')).val, show p (F (t, x')).val ∈ U from
        (hF t x').symm ▸ hU t (q x') x.property⟩,
        (continuous_subtype_val.comp
          (F.continuous.comp (continuous_id.prodMk continuous_const))).subtype_mk _⟩
    have hstart : path 0 = x := Subtype.ext (congrArg (fun v : p ⁻¹' V => v.val) (hF₀ x'))
    exact (component_endpoints_eq path).trans (congrArg ConnectedComponents.mk hstart)
  · intro c
    obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe c
    let path : C(unitInterval, p ⁻¹' V) :=
      ⟨fun t => F (t, x), F.continuous.comp (continuous_id.prodMk continuous_const)⟩
    exact (component_endpoints_eq path).trans (congrArg ConnectedComponents.mk (hF₀ x))

section DeckAction

variable {G : Type*} [Group G] [MulAction G E] [ContinuousConstSMul G E]

/-- A group acting by transformations over the identity permutes the components over
each region. -/
def deckPerm (over : ∀ (g : G) x, p (g • x) = p x) (U : Set X) :
    G →* Equiv.Perm (CoveringComponent p U) where
  toFun g := equiv (Homeomorph.smul g) (fun x => by change _ ↔ p (g • x) ∈ U; rw [over])
  map_one' := by
    ext c
    obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe c
    exact congrArg ConnectedComponents.mk (Subtype.ext (one_smul G x.val))
  map_mul' g k := by
    ext c
    obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe c
    exact congrArg ConnectedComponents.mk (Subtype.ext (mul_smul g k x.val))

/-- A deck transformation takes the mark entered by a lifted ray to the mark
entered by the same base ray from its transformed initial point. -/
theorem enters_deckPerm_iff (over : ∀ (g : G) x, p (g • x) = p x) (g : G)
    (γ : C(ℝ, X)) (e : E) (c : CoveringComponent p U) :
    Enters γ (g • e) (deckPerm over U g c) ↔ Enters γ e c :=
  enters_equiv_iff (Homeomorph.smul g) (Homeomorph.refl X) (over g) (fun _ => Iff.rfl) γ e c

/-- Every component over a path-connected region meets every fibre of that region. -/
theorem exists_contains_over (hp : IsCoveringMap p) (hU : IsPathConnected U)
    (c : CoveringComponent p U) (y : U) : ∃ e, p e = y ∧ c.Contains e := by
  obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe c
  have : PathConnectedSpace U := isPathConnected_iff_pathConnectedSpace.1 hU
  let q := U.restrictPreimage p
  let γ := PathConnectedSpace.somePath (q x) y
  have hq := hp.restrictPreimage U
  let F := hq.liftPath γ.toContinuousMap x γ.source
  have hstart : F 0 = x := hq.liftPath_zero _ _ _
  have hend : q (F 1) = y := (congrFun (hq.liftPath_lifts _ _ _) 1).trans γ.target
  refine ⟨(F 1).val, congrArg Subtype.val hend, (F 1).property, ?_⟩
  rw [← hstart]
  exact congrArg F.continuous.connectedComponentsMap
    (Subsingleton.elim (ConnectedComponents.mk (1 : unitInterval)) (ConnectedComponents.mk 0))

/-- Fibre transitivity gives transitivity on marked ends above a path-connected region. -/
theorem exists_deckPerm_eq (over : ∀ (g : G) x, p (g • x) = p x)
    (trans : ∀ x y, p x = p y → ∃ g : G, g • x = y) (hp : IsCoveringMap p)
    (hU : IsPathConnected U) (c b : CoveringComponent p U) :
    ∃ g : G, deckPerm over U g c = b := by
  obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe c
  obtain ⟨y, hy, _, hb⟩ := exists_contains_over hp hU b ⟨p x.val, x.property⟩
  obtain ⟨g, hg⟩ := trans _ _ hy.symm
  exact ⟨g, (congrArg ConnectedComponents.mk (Subtype.ext hg)).trans hb⟩

end DeckAction

end CoveringComponent
