/-
Copyright (c) 2026 Chris Dare. All rights reserved.
Released under the MIT license.
-/
import Mathlib.Topology.Semicontinuity.Basic
import Mathlib.Topology.Sequences
import K3Twists.Topology.Compactification.SuperlevelEmbedding
import K3Twists.CategoryTheory.MassProfile.ClassInfimum

/-!
# Continuity of the inverse of the ordinary mass map

Let `M` be the distinguished component of the stability manifold of a projective K3 surface,
modulo the action of `ℂ`, `p_x` the masses of the spherical objects at `x ∈ M` normalized by a
split generator, and `W_x` the normalized period. The *ordinary mass map* `x ↦ p_x` is injective
(Kikuta–Koseki–Ouchi, arXiv:2504.12253, Theorem 1.2); whether it is a homeomorphism onto its
image is their Question 1.1, and it is open.

This file reduces the question to tests on one sequence. Fix `q ∈ M` and `x_n ∈ M` with
`p_{x_n} → p_q` pointwise. The following are equivalent (`OrdinaryMassMapData.tfae_of_tendsto`):

* (a) `x_n → q`;
* (b) the `x_n` lie in a compact subset of `M`;
* (c) `W_{x_n} → W_q`;
* (d) every cluster point of the periods `W_{x_n}` is a period of a point of `M`;
* (e) for three fixed roots `b₁, b₂, b₃`, the least masses `μ_{b_i}(p_{x_n})` of spherical
  objects of class `b_i` converge to `μ_{b_i}(p_q)`;
* (f) there are spherical objects `S_{i,n}` of class `b_i`, semistable at `x_n`, with finitely
  many values;
* (g) for every `c`, the spherical objects with `p_{x_n}(S) ≤ c` for some `n` are finitely many;
* (h) there is `κ > 0` with `κ p_q ≤ p_{x_n}` on every spherical object, for every `n`.

The geometry enters through the fields of `OrdinaryMassMapData`, each a theorem of the
literature or a statement about a K3 surface proved elsewhere:

* `injective_p`: Kikuta–Koseki–Ouchi, arXiv:2504.12253, Theorem 1.2;
* `exists_semistable`, `classInf_eq_of_semistable`: the same paper, Lemma 3.4 and
  Corollary 3.5 (every root class has a spherical object semistable at `x`, and it attains the
  least mass of the class);
* `isEmbedding_graph`, `range_graph`, `isCompact_closure_graph`: the compactification of `M` by
  masses and periods: `x ↦ (p_x, W_x)` is an embedding onto the part of the compact closure of its
  image where the period lies in the period domain;
* `exists_ratio_le_of_tendsto`: Bridgeland's metric on stability conditions (Bridgeland,
  arXiv:math/0212237, Proposition 8.1): masses at nearby points are comparable;
* `finite_setOf_le`: finitely many spherical objects of bounded mass up to shift;
* `tendsto_of_tendsto_classInf`: the gap theorem for three roots: if the masses converge and the
  least masses of the three roots converge, the points converge.

The set `𝒮` is a set of representatives of the spherical objects up to shift.

The equivalence of (a) to (d) is topology on the period graph; (h) ⇒ (g) ⇒ (f) ⇒ (e) is
order theory on profiles, with the upper semicontinuity `Profile.eventually_classInf_lt`.

`OrdinaryMassMapData.isEmbedding_p_iff`, `OrdinaryMassMapData.isEmbedding_p_iff_fibre` and
`OrdinaryMassMapData.isEmbedding_p_iff_classInf` give three equivalent forms of the question when
the spherical objects are countable up to shift: the period is sequentially continuous along the
masses; every point of the closure of the graph above `p_q` is `(p_q, W_q)`; and the three least
masses converge along sequences in the image. The four equivalent conditions in
`OrdinaryMassMapData.tfae_ordinaryInverse` use the topology of the mass image itself.
When they hold, `OrdinaryMassMapData.ordinaryMassCompactification` gives the compactification
of a locally compact component by the ordinary masses.
-/

open Filter Topology Set Function
open scoped NNReal

namespace Profile

variable {Obj : Type*}

instance : T2Space (Profile Obj) := inferInstanceAs (T2Space (Obj → ℝ≥0))

instance [Countable Obj] : FirstCountableTopology (Profile Obj) :=
  inferInstanceAs (FirstCountableTopology (Obj → ℝ≥0))

end Profile

/-- A cluster point of a filter below `𝓝 b` in a Hausdorff space is `b`. -/
theorem ClusterPt.eq_of_le_nhds' {α : Type*} [TopologicalSpace α] [T2Space α] {a b : α}
    {F : Filter α} (h : ClusterPt a F) (hF : F ≤ 𝓝 b) : a = b :=
  eq_of_nhds_neBot (NeBot.mono h (inf_le_inf_left _ hF))

/-- The data of the ordinary mass map of a component `M` of stability conditions modulo `ℂ`:
normalized masses `p`, normalized periods `W` in a space `P` with a period domain `P₀`, spherical
objects `𝒮` (up to shift) with classes `cl`, three roots `b`, and the semistability relation, with
the theorems of the literature listed in the module docstring as fields. -/
structure OrdinaryMassMapData (X Obj Λ P : Type*) [TopologicalSpace X] [TopologicalSpace P] where
  /-- The normalized masses of the spherical objects. -/
  p : X → Profile Obj
  /-- The normalized period. -/
  W : X → P
  /-- Representatives of the spherical objects up to shift. -/
  𝒮 : Set Obj
  /-- The class (Mukai vector) of an object. -/
  cl : Obj → Λ
  /-- The periods of the points of the component. -/
  P₀ : Set P
  /-- Three roots, whose least masses detect convergence. -/
  b : Fin 3 → Λ
  /-- Semistability of an object at a point. -/
  semistable : X → Obj → Prop
  /-- The normalized period is continuous. -/
  continuous_W : Continuous W
  /-- Kikuta–Koseki–Ouchi, arXiv:2504.12253, Theorem 1.2: the ordinary mass map is injective. -/
  injective_p : Injective p
  /-- Masses and periods together embed the component. -/
  isEmbedding_graph : IsEmbedding fun x => (p x, W x)
  /-- The image of the component is the part of the closure of the graph with period in `P₀`. -/
  range_graph :
    range (fun x => (p x, W x)) = closure (range fun x => (p x, W x)) ∩ {z | z.2 ∈ P₀}
  /-- The closure of the graph is compact. -/
  isCompact_closure_graph : IsCompact (closure (range fun x => (p x, W x)))
  /-- Kikuta–Koseki–Ouchi, arXiv:2504.12253, Lemma 3.4: each of the three root classes has a
  spherical object semistable at every point. -/
  exists_semistable : ∀ x i, ∃ S ∈ Profile.classFibre 𝒮 cl (b i), semistable x S
  /-- Kikuta–Koseki–Ouchi, arXiv:2504.12253, Corollary 3.5: a semistable spherical object attains
  the least mass of its class. -/
  classInf_eq_of_semistable : ∀ x S, S ∈ 𝒮 → semistable x S →
    Profile.classInf 𝒮 cl (p x) (cl S) = p x S
  /-- Bridgeland's metric (arXiv:math/0212237, Proposition 8.1): along a convergent sequence the
  masses are bounded below by a fixed multiple of the masses at the limit. -/
  exists_ratio_le_of_tendsto : ∀ (x : ℕ → X) (q : X), Tendsto x atTop (𝓝 q) →
    ∃ κ : ℝ≥0, 0 < κ ∧ ∀ n, ∀ S ∈ 𝒮, κ * p q S ≤ p (x n) S
  /-- Finitely many spherical objects up to shift have bounded mass at a point. -/
  finite_setOf_le : ∀ (q : X) (c : ℝ≥0), {S | S ∈ 𝒮 ∧ p q S ≤ c}.Finite
  /-- The gap theorem for three roots. -/
  tendsto_of_tendsto_classInf : ∀ (x : ℕ → X) (q : X), Tendsto (p ∘ x) atTop (𝓝 (p q)) →
    (∀ i, Tendsto (fun n => Profile.classInf 𝒮 cl (p (x n)) (b i)) atTop
      (𝓝 (Profile.classInf 𝒮 cl (p q) (b i)))) → Tendsto x atTop (𝓝 q)

namespace OrdinaryMassMapData

variable {X Obj Λ P : Type*} [TopologicalSpace X] [TopologicalSpace P] [T2Space P]
  (D : OrdinaryMassMapData X Obj Λ P)

/-- The graph map `x ↦ (p_x, W_x)`. -/
def graph (x : X) : Profile Obj × P := (D.p x, D.W x)

omit [T2Space P] in
theorem range_graph' : range D.graph = closure (range D.graph) ∩ {z | z.2 ∈ D.P₀} :=
  D.range_graph

omit [T2Space P] in
theorem isCompact_closure_range_graph : IsCompact (closure (range D.graph)) :=
  D.isCompact_closure_graph

omit [T2Space P] in
theorem graph_injective : Injective D.graph := D.isEmbedding_graph.injective

omit [T2Space P] in
theorem continuous_p : Continuous D.p :=
  continuous_fst.comp D.isEmbedding_graph.continuous

omit [T2Space P] in
theorem W_mem (q : X) : D.W q ∈ D.P₀ := by
  have : D.graph q ∈ range D.graph := mem_range_self q
  rw [D.range_graph'] at this
  exact this.2

omit [T2Space P] in
/-- A point of the closure of the graph above a mass profile of `M` whose period lies in `P₀`
is the graph point. -/
theorem eq_graph_of_mem_closure {q : X} {w : P} (hz : (D.p q, w) ∈ closure (range D.graph))
    (hw : w ∈ D.P₀) : w = D.W q := by
  have : (D.p q, w) ∈ range D.graph := by
    rw [D.range_graph']; exact ⟨hz, hw⟩
  obtain ⟨y, hy⟩ := this
  have hpy : D.p y = D.p q := congrArg Prod.fst hy
  rw [D.injective_p hpy] at hy
  exact (congrArg Prod.snd hy).symm

omit [T2Space P] in
/-- The key step of (d) ⇒ (a): convergence along any filter, if the masses converge and every
cluster point of the periods lies in `P₀`. -/
theorem tendsto_of_mapClusterPt {ι : Type*} {l : Filter ι} {x : ι → X} {q : X}
    (hx : Tendsto (D.p ∘ x) l (𝓝 (D.p q)))
    (hd : ∀ w, MapClusterPt w l (D.W ∘ x) → w ∈ D.P₀) : Tendsto x l (𝓝 q) := by
  rw [tendsto_nhds]
  intro U hU hqU
  by_contra hne
  -- the filter of indices where `x` leaves `U`
  set F := l ⊓ 𝓟 {i | x i ∉ U}
  have : F.NeBot := frequently_iff_neBot.1 (Filter.not_eventually.1 hne)
  have hFl : F ≤ l := inf_le_left
  -- a cluster point of the graph points along `F`
  obtain ⟨z, hzK, hz⟩ := D.isCompact_closure_range_graph.exists_clusterPt
    (f := map (D.graph ∘ x) F)
    (le_principal_iff.2 (mem_map.2 (Eventually.of_forall fun i =>
      subset_closure (mem_range_self (x i)))))
  have hz₁ : z.1 = D.p q := by
    have h1 : ClusterPt z.1 (map (D.p ∘ x) F) := by
      have := hz.map continuous_fst.continuousAt (tendsto_map)
      simpa [map_map, graph, Function.comp_def] using this
    exact h1.eq_of_le_nhds' ((hx.mono_left hFl))
  have hz₂ : MapClusterPt z.2 l (D.W ∘ x) := by
    have h2 : ClusterPt z.2 (map (D.W ∘ x) F) := by
      have := hz.map continuous_snd.continuousAt (tendsto_map)
      simpa [map_map, graph, Function.comp_def] using this
    exact h2.mono (map_mono hFl)
  have hw := D.W_mem q
  have hzq : z = D.graph q := by
    have : z.2 = D.W q := D.eq_graph_of_mem_closure (by rw [← hz₁]; exact hzK) (hd _ hz₂)
    exact Prod.ext hz₁ this
  -- the graph map is an embedding, so `graph '' U` is a neighbourhood of `graph q` in the image
  obtain ⟨V, hV, hVU⟩ : ∃ V, IsOpen V ∧ D.graph ⁻¹' V = U :=
    (D.isEmbedding_graph.isInducing.isOpen_iff).1 hU
  have hVq : z ∈ V := by rw [hzq]; rw [← hVU] at hqU; exact hqU
  have hfreq : ∃ᶠ i in F, D.graph (x i) ∈ V :=
    (hz.frequently (hV.mem_nhds hVq) |>.filter_mono le_rfl)
  have hev : ∀ᶠ i in F, x i ∉ U := inf_le_right (a := l) (mem_principal_self _)
  obtain ⟨i, hiV, hiU⟩ := (hfreq.and_eventually hev).exists
  exact hiU (hVU ▸ hiV)

variable {D}

theorem tfae_topology {x : ℕ → X} {q : X} (hx : Tendsto (D.p ∘ x) atTop (𝓝 (D.p q))) :
    [Tendsto x atTop (𝓝 q),
      ∃ K : Set X, IsCompact K ∧ ∀ n, x n ∈ K,
      Tendsto (D.W ∘ x) atTop (𝓝 (D.W q)),
      ∀ w, MapClusterPt w atTop (D.W ∘ x) → w ∈ D.P₀].TFAE := by
  tfae_have 1 → 2 := fun h => ⟨_, h.isCompact_insert_range, fun n => Or.inr (mem_range_self n)⟩
  tfae_have 1 → 3 := fun h => (D.continuous_W.tendsto q).comp h
  tfae_have 3 → 4 := fun h w hw => by
    rw [hw.eq_of_le_nhds' h]; exact D.W_mem q
  tfae_have 4 → 1 := D.tendsto_of_mapClusterPt hx
  tfae_have 2 → 1 := by
    rintro ⟨K, hK, hxK⟩
    rw [tendsto_nhds]
    intro U hU hqU
    by_contra hne
    set F := atTop ⊓ 𝓟 {i | x i ∉ U}
    have : F.NeBot := frequently_iff_neBot.1 (Filter.not_eventually.1 hne)
    obtain ⟨y, -, hy⟩ := hK.exists_clusterPt (f := map x F)
      (le_principal_iff.2 (mem_map.2 (Eventually.of_forall hxK)))
    have hpy : D.p y = D.p q := by
      have h1 : ClusterPt (D.p y) (map (D.p ∘ x) F) := by
        have := hy.map D.continuous_p.continuousAt tendsto_map
        simpa [map_map] using this
      exact h1.eq_of_le_nhds' (hx.mono_left inf_le_left)
    rw [D.injective_p hpy] at hy
    have hfreq : ∃ᶠ i in F, x i ∈ U := hy.frequently (hU.mem_nhds hqU)
    have hev : ∀ᶠ i in F, x i ∉ U := inf_le_right (a := atTop) (mem_principal_self _)
    obtain ⟨i, hiU, hiU'⟩ := (hfreq.and_eventually hev).exists
    exact hiU' hiU
  tfae_finish

/-- **Eight tests for a sequence.** For `q ∈ M` and `x_n` with `p_{x_n} → p_q`, the eight
conditions of the module docstring are equivalent. -/
theorem tfae_of_tendsto {x : ℕ → X} {q : X} (hx : Tendsto (D.p ∘ x) atTop (𝓝 (D.p q))) :
    [Tendsto x atTop (𝓝 q),
      ∃ K : Set X, IsCompact K ∧ ∀ n, x n ∈ K,
      Tendsto (D.W ∘ x) atTop (𝓝 (D.W q)),
      ∀ w, MapClusterPt w atTop (D.W ∘ x) → w ∈ D.P₀,
      ∀ i, Tendsto (fun n => Profile.classInf D.𝒮 D.cl (D.p (x n)) (D.b i)) atTop
        (𝓝 (Profile.classInf D.𝒮 D.cl (D.p q) (D.b i))),
      ∀ i, ∃ S : ℕ → Obj, (∀ n, S n ∈ Profile.classFibre D.𝒮 D.cl (D.b i) ∧
        D.semistable (x n) (S n)) ∧ (range S).Finite,
      ∀ c : ℝ≥0, {S | S ∈ D.𝒮 ∧ ∃ n, D.p (x n) S ≤ c}.Finite,
      ∃ κ : ℝ≥0, 0 < κ ∧ ∀ n, ∀ S ∈ D.𝒮, κ * D.p q S ≤ D.p (x n) S].TFAE := by
  have htop := tfae_topology (D := D) hx
  tfae_have 1 ↔ 2 := htop.out 1 2
  tfae_have 1 ↔ 3 := htop.out 1 3
  tfae_have 1 ↔ 4 := htop.out 1 4
  tfae_have 5 → 1 := D.tendsto_of_tendsto_classInf x q hx
  tfae_have 1 → 8 := D.exists_ratio_le_of_tendsto x q
  tfae_have 8 → 7 := by
    rintro ⟨κ, hκ, h⟩ c
    refine (D.finite_setOf_le q (c / κ)).subset ?_
    rintro S ⟨hS, n, hn⟩
    refine ⟨hS, ?_⟩
    rw [le_div_iff₀ hκ, mul_comm]
    exact (h n S hS).trans hn
  tfae_have 7 → 6 := by
    intro h i
    choose S hS using fun n => D.exists_semistable (x n) i
    obtain ⟨S₀, hS₀, -⟩ := D.exists_semistable q i
    -- the values `p_{x_n}(S₀)` converge, so they are bounded
    have hconv : Tendsto (fun n => D.p (x n) S₀) atTop (𝓝 (D.p q S₀)) :=
      (Profile.tendsto_nhds_iff.1 hx) S₀
    obtain ⟨c, hc⟩ : ∃ c, ∀ n, D.p (x n) S₀ ≤ c := by
      obtain ⟨c, hc⟩ := hconv.bddAbove_range
      exact ⟨c, fun n => hc (mem_range_self n)⟩
    refine ⟨S, fun n => hS n, (h c).subset ?_⟩
    rintro _ ⟨n, rfl⟩
    refine ⟨(hS n).1.1, n, ?_⟩
    have h1 := D.classInf_eq_of_semistable (x n) (S n) (hS n).1.1 (hS n).2
    rw [(hS n).1.2] at h1
    rw [← h1]
    exact (Profile.classInf_le_of_mem hS₀).trans (hc n)
  tfae_have 6 → 5 := by
    intro h i
    obtain ⟨S, hS, hfin⟩ := h i
    have hval : ∀ n, Profile.classInf D.𝒮 D.cl (D.p (x n)) (D.b i) = D.p (x n) (S n) := by
      intro n
      have h1 := D.classInf_eq_of_semistable (x n) (S n) (hS n).1.1 (hS n).2
      rwa [(hS n).1.2] at h1
    have hne : (Profile.classFibre D.𝒮 D.cl (D.b i)).Nonempty := ⟨S 0, (hS 0).1⟩
    rw [tendsto_order]
    constructor
    · intro a ha
      have hall : ∀ T ∈ range S, ∀ᶠ n in atTop, a < D.p (x n) T := by
        rintro _ ⟨m, rfl⟩
        have hlt : a < D.p q (S m) := ha.trans_le (Profile.classInf_le_of_mem (hS m).1)
        exact ((Profile.tendsto_nhds_iff.1 hx) (S m)).eventually (eventually_gt_nhds hlt)
      filter_upwards [hfin.eventually_all.2 hall] with n hn
      rw [hval n]
      exact hn (S n) (mem_range_self n)
    · intro a ha
      have := Profile.eventually_classInf_lt (𝒮 := D.𝒮) (v := D.cl) (γ := D.b i) hx hne
        (tsub_pos_of_lt ha)
      filter_upwards [this] with n hn
      rwa [add_tsub_cancel_of_le ha.le] at hn
  tfae_finish

/-! ### Equivalent forms of the question -/

omit [T2Space P] in
/-- With countably many spherical objects up to shift, the ordinary mass map is an embedding iff
every sequence whose masses converge to those of a point converges to it. -/
theorem isEmbedding_p_iff [Countable Obj] :
    IsEmbedding D.p ↔ ∀ (x : ℕ → X) (q : X), Tendsto (D.p ∘ x) atTop (𝓝 (D.p q)) →
      Tendsto x atTop (𝓝 q) := by
  constructor
  · intro h x q hx
    exact (h.tendsto_nhds_iff).2 hx
  · intro h
    -- the inverse on the image is sequentially continuous, hence continuous
    let e : X ≃ range D.p := Equiv.ofInjective D.p D.injective_p
    have hcont : Continuous e.symm := by
      rw [continuous_iff_seqContinuous]
      intro y q hy
      have hx : Tendsto (D.p ∘ fun n => e.symm (y n)) atTop (𝓝 (D.p (e.symm q))) := by
        have : ∀ z : range D.p, D.p (e.symm z) = z := fun z =>
          Equiv.apply_ofInjective_symm D.injective_p z
        simp only [Function.comp_def, this]
        exact (continuous_subtype_val.tendsto q).comp hy
      exact h _ _ hx
    have he : Continuous e := D.continuous_p.subtype_mk _
    let h' : X ≃ₜ range D.p := ⟨e, he, hcont⟩
    exact IsEmbedding.subtypeVal.comp h'.isEmbedding

/-- **The fibre form of the question.** With countably many spherical objects up to shift, the
ordinary mass map is an embedding iff above each mass profile `p_q` the closure of the graph has
the single point `(p_q, W_q)`, provided the graph closure is sequentially compact (for instance
metrizable). -/
theorem isEmbedding_p_iff_fibre [Countable Obj] [FirstCountableTopology P] :
    IsEmbedding D.p ↔ ∀ (q : X) (w : P), (D.p q, w) ∈ closure (range D.graph) → w = D.W q := by
  rw [isEmbedding_p_iff]
  constructor
  · intro h q w hw
    -- `(p_q, w)` is a limit of graph points `(p_{x_n}, W_{x_n})`
    obtain ⟨z, hz, hlim⟩ := mem_closure_iff_seq_limit.1 hw
    choose x hx using hz
    have hpx : Tendsto (D.p ∘ x) atTop (𝓝 (D.p q)) := by
      have := (continuous_fst.tendsto _).comp hlim
      simpa [Function.comp_def, ← hx, graph] using this
    have hWx : Tendsto (D.W ∘ x) atTop (𝓝 w) := by
      have := (continuous_snd.tendsto _).comp hlim
      simpa [Function.comp_def, ← hx, graph] using this
    exact tendsto_nhds_unique hWx ((D.continuous_W.tendsto q).comp (h x q hpx))
  · intro h x q hx
    refine D.tendsto_of_mapClusterPt hx fun w hw => ?_
    -- a cluster point of the periods gives a point of the closure of the graph above `p_q`
    have hcl : (D.p q, w) ∈ closure (range D.graph) := by
      rw [mem_closure_iff_clusterPt]
      have hpair : MapClusterPt (D.p q, w) atTop (D.graph ∘ x) := by
        rw [mapClusterPt_iff_frequently]
        intro s hs
        obtain ⟨u, hu, v, hv, huv⟩ := mem_nhds_prod_iff.1 hs
        have h1 : ∀ᶠ n in atTop, D.p (x n) ∈ u := hx hu
        have h2 : ∃ᶠ n in atTop, D.W (x n) ∈ v :=
          (mapClusterPt_iff_frequently.1 hw) v hv
        exact (h2.and_eventually h1).mono fun n hn => huv (mk_mem_prod hn.2 hn.1)
      exact ClusterPt.mono hpair
        (le_principal_iff.2 (mem_map.2 (Eventually.of_forall fun n => mem_range_self (x n))))
    rw [h q w hcl]
    exact D.W_mem q

/-- **The semicontinuity form of the question.** With countably many spherical objects up to
shift, the ordinary mass map is an embedding iff the least masses of the three roots are
sequentially lower semicontinuous along sequences in the image, that is, continuous there. -/
theorem isEmbedding_p_iff_classInf [Countable Obj] :
    IsEmbedding D.p ↔ ∀ (x : ℕ → X) (q : X), Tendsto (D.p ∘ x) atTop (𝓝 (D.p q)) →
      ∀ i, Tendsto (fun n => Profile.classInf D.𝒮 D.cl (D.p (x n)) (D.b i)) atTop
        (𝓝 (Profile.classInf D.𝒮 D.cl (D.p q) (D.b i))) := by
  rw [isEmbedding_p_iff]
  exact forall₂_congr fun x q => imp_congr_right fun hx => (tfae_of_tendsto hx).out 1 5

variable (D)

omit [T2Space P] in
/-- The normalized period as a function on the image of the ordinary mass map. -/
noncomputable def periodOnMassImage (m : range D.p) : P :=
  D.W ((Equiv.ofInjective D.p D.injective_p).symm m)

omit [T2Space P] in
@[simp] theorem periodOnMassImage_apply (x : X) :
    D.periodOnMassImage (rangeFactorization D.p x) = D.W x := by
  simp [periodOnMassImage, rangeFactorization]

omit [T2Space P] in
private theorem continuous_iff_massSequences [Countable Obj] {Y : Type*} [TopologicalSpace Y]
    (f : range D.p → Y) :
    Continuous f ↔ ∀ (x : ℕ → X) (q : X), Tendsto (D.p ∘ x) atTop (𝓝 (D.p q)) →
      Tendsto (fun n => f (rangeFactorization D.p (x n))) atTop
        (𝓝 (f (rangeFactorization D.p q))) := by
  rw [continuous_iff_seqContinuous]
  constructor
  · intro h x q hx
    exact h (tendsto_subtype_rng.2 hx)
  · intro h y m hy
    obtain ⟨q, rfl⟩ := rangeFactorization_surjective m
    choose x hx using fun n => rangeFactorization_surjective (y n)
    have heq : y = fun n => rangeFactorization D.p (x n) := funext fun n => (hx n).symm
    subst y
    exact h x q (tendsto_subtype_rng.1 hy)

/-- The embedding criterion in terms of the continuity of the period on the mass image. -/
theorem isEmbedding_p_iff_continuous_periodOnMassImage [Countable Obj] :
    IsEmbedding D.p ↔ Continuous D.periodOnMassImage := by
  rw [isEmbedding_p_iff, D.continuous_iff_massSequences]
  simp only [periodOnMassImage_apply]
  exact forall₂_congr fun x q => imp_congr_right fun hx => (tfae_topology hx).out 1 3

omit [T2Space P] in
/-- The infimum over representatives of a root class is upper semicontinuous on the mass image. -/
theorem upperSemicontinuous_classInf_massImage (i : Fin 3) :
    UpperSemicontinuous (fun m : range D.p => Profile.classInf D.𝒮 D.cl m.1 (D.b i)) := by
  rintro ⟨_, q, rfl⟩ a ha
  obtain ⟨S, hS, -⟩ := D.exists_semistable q i
  have h := Profile.eventually_classInf_lt
    (continuous_subtype_val.tendsto (rangeFactorization D.p q))
    (show (Profile.classFibre D.𝒮 D.cl (D.b i)).Nonempty from ⟨S, hS⟩) (tsub_pos_of_lt ha)
  simpa only [rangeFactorization, add_tsub_cancel_of_le ha.le] using h

/-- Lower semicontinuity of each of the three least masses on the mass image suffices for the
ordinary mass map to be an embedding, and is necessary. -/
theorem isEmbedding_p_iff_lowerSemicontinuous_classInf [Countable Obj] :
    IsEmbedding D.p ↔ ∀ i, LowerSemicontinuous
      (fun m : range D.p => Profile.classInf D.𝒮 D.cl m.1 (D.b i)) := by
  rw [isEmbedding_p_iff_classInf]
  constructor
  · intro h i
    exact ((D.continuous_iff_massSequences _).2 fun x q hx => h x q hx i).lowerSemicontinuous
  · intro h x q hx i
    have hcont := continuous_iff_lower_upperSemicontinuous.2
      ⟨h i, D.upperSemicontinuous_classInf_massImage i⟩
    exact (D.continuous_iff_massSequences _).1 hcont x q hx

/-- **Four equivalent forms of the ordinary inverse question**. -/
theorem tfae_ordinaryInverse [Countable Obj] [FirstCountableTopology P] :
    [IsEmbedding D.p,
      ∀ (q : X) (w : P), (D.p q, w) ∈ closure (range D.graph) → w = D.W q,
      Continuous D.periodOnMassImage,
      ∀ i, LowerSemicontinuous
        (fun m : range D.p => Profile.classInf D.𝒮 D.cl m.1 (D.b i))].TFAE := by
  tfae_have 1 ↔ 2 := isEmbedding_p_iff_fibre
  tfae_have 1 ↔ 3 := D.isEmbedding_p_iff_continuous_periodOnMassImage
  tfae_have 1 ↔ 4 := D.isEmbedding_p_iff_lowerSemicontinuous_classInf
  tfae_finish

omit [T2Space P] in
/-- **Compactification by ordinary masses.** If the ordinary mass map embeds
a locally compact component, its image is open and dense in its compact closure. -/
theorem ordinaryMassCompactification [LocallyCompactSpace X] (hp : IsEmbedding D.p) :
    IsCompact (closure (range D.p)) ∧ IsOpenEmbedding (closureCorestrict D.p) ∧
      DenseRange (closureCorestrict D.p) := by
  have hg := D.isCompact_closure_range_graph
  have hcompact := hg.image continuous_fst
  rw [image_closure_of_isCompact hg continuous_fst.continuousOn, ← range_comp] at hcompact
  let f := closureCorestrict D.p
  have hf : IsEmbedding f := hp.codRestrict _ _
  have hd : DenseRange f :=
    (denseRange_inclusion_iff (s := range D.p) subset_closure).2 (Subset.rfl) |>.comp
      rangeFactorization_surjective.denseRange (continuous_inclusion subset_closure)
  refine ⟨hcompact, ⟨hf, ?_⟩, hd⟩
  apply isOpen_iff_mem_nhds.2
  rintro _ ⟨x, rfl⟩
  obtain ⟨K, hK, hxK⟩ := exists_compact_mem_nhds x
  obtain ⟨U, hU, hUK⟩ := hf.isInducing.isOpen_iff.1 (isOpen_interior (s := K))
  have hpre : f ⁻¹' U ⊆ K := hUK ▸ interior_subset
  have hclosed := (hK.image hf.continuous).isClosed
  have hsub : U ⊆ f '' K := (hd.subset_closure_image_preimage_of_isOpen hU).trans
    (closure_minimal (image_mono hpre) hclosed)
  have hxU : x ∈ f ⁻¹' U := hUK ▸ mem_interior_iff_mem_nhds.2 hxK
  exact mem_of_superset (hU.mem_nhds hxU) (hsub.trans (image_subset_range _ _))

end OrdinaryMassMapData
