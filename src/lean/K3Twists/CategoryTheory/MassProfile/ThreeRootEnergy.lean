/-
Copyright (c) 2026 Chris Dare. All rights reserved.
Released under the MIT license.
-/
import K3Twists.AlgebraicGeometry.Surface.K3.OrdinaryReturn

/-!
# The energy of three roots and a finite window

Let `M` be the distinguished component of the stability manifold of a projective K3 surface,
modulo `ℂ`, with normalized masses `p_x` and normalized periods `W_x`, as in
`OrdinaryMassMapData`. For three roots `b₁, b₂, b₃` the *energy* of a period `W` is
`E(W) = ∑ⱼ |W(bⱼ)|²`. This file proves the topological half of the gap theorem for three
roots and the finite window that follows from it.

**The gap.** Suppose that the period domain `P₀` is open among the periods, and that at every
point `(p_q, w)` of the closure of the graph `x ↦ (p_x, W_x)` whose period `w` is not in `P₀`
the energy has dropped strictly, `E(w) < E(W_q)`. Then there is `δ > 0` such that every sequence
`x_n` which leaves every compact subset of `M` while `p_{x_n} → p_q` has
`limsup E(W_{x_n}) ≤ E(W_q) - δ` (`OrdinaryMassMapData.exists_isEnergyGap`). The pointwise drop is
the lattice half of the theorem: with `A = |W_q|² - |W|²`, which is nonnegative on the roots and
nonpositive on the kernel of `W_q`, it is `Mukai.threeRootSum_pos`; this file takes it as the
hypothesis `hdrop`. The uniform `δ` comes from compactness of the closure of the graph.

**Consequences of the gap.** Given the gap at `q` and `p_{x_n} → p_q`:

* `x_n → q` iff `E(W_{x_n}) → E(W_q)` (`OrdinaryMassMapData.tendsto_iff_tendsto_energy`);
* `x ↦ (p_x, E(W_x))` is an embedding (`OrdinaryMassMapData.isEmbedding_massEnergy`) whose image
  has compact closure (`OrdinaryMassMapData.isCompact_closure_range_massEnergy`);
* **the finite window**: for a neighbourhood `U` of `q` and levels
  `E(W_q) - δ < e₀` and `e₁ < E(W_q)` there are finitely many spherical objects and `ε > 0` such
  that every `x` whose masses on them are within `ε` of those of `q` and whose energy is at least
  `e₀` lies in `U` and has energy above `e₁` (`OrdinaryMassMapData.exists_finset_energyWindow`);
* the inverse of the mass map is continuous at `p_q` iff finitely many masses force the energy
  above `e₀` (`OrdinaryMassMapData.comap_le_nhds_iff_exists_finset`).

**Compact superlevel sets.** A continuous function of the period which vanishes at the limiting
periods outside the domain, such as the root systole, has compact superlevel sets `{s ≥ c}`,
`c > 0`, on the component (`OrdinaryMassMapData.isCompact_setOf_le_period`).

None of this uses the field `OrdinaryMassMapData.tendsto_of_tendsto_classInf`.
-/

open Filter Topology Set Function
open scoped NNReal

namespace Profile

variable {Obj : Type*}

/-- A neighbourhood of a profile contains all profiles close to it on finitely many objects. -/
theorem exists_finset_subset_of_mem_nhds {ν : Profile Obj} {t : Set (Profile Obj)}
    (ht : t ∈ 𝓝 ν) :
    ∃ F : Finset Obj, ∃ ε > 0, {μ : Profile Obj | ∀ S ∈ F, dist (μ S) (ν S) < ε} ⊆ t := by
  have ht' : (t : Set (Obj → ℝ≥0)) ∈ 𝓝 (show Obj → ℝ≥0 from ν) := ht
  rw [nhds_pi] at ht'
  obtain ⟨F, s, hs, hsub⟩ := Filter.mem_pi'.1 ht'
  have hball : ∀ S, ∃ ε > 0, Metric.ball (ν S) ε ⊆ s S := fun S => Metric.mem_nhds_iff.1 (hs S)
  choose ε hε hεs using hball
  classical
  refine ⟨F, if h : F.Nonempty then F.inf' h ε else 1, ?_, fun μ hμ => hsub fun S hS => ?_⟩
  · split_ifs with h
    · exact (Finset.lt_inf'_iff h).2 fun S _ => hε S
    · exact one_pos
  · have hF : F.Nonempty := ⟨S, hS⟩
    have h := hμ S hS
    simp only [hF, ↓reduceDIte] at h
    exact hεs S (lt_of_lt_of_le h (Finset.inf'_le ε hS))

/-- The profiles close to a given one on finitely many objects form a neighbourhood of it. -/
theorem setOf_dist_lt_mem_nhds (ν : Profile Obj) (F : Finset Obj) {ε : ℝ} (hε : 0 < ε) :
    {μ : Profile Obj | ∀ S ∈ F, dist (μ S) (ν S) < ε} ∈ 𝓝 ν := by
  have h : ∀ S ∈ F, ∀ᶠ μ : Profile Obj in 𝓝 ν, dist (μ S) (ν S) < ε := fun S _ =>
    ((continuous_apply S).tendsto ν).eventually (Metric.ball_mem_nhds (ν S) hε)
  exact (eventually_all_finset F).2 h

end Profile

namespace OrdinaryMassMapData

variable {X Obj Λ P : Type*} [TopologicalSpace X] [TopologicalSpace P]
  (D : OrdinaryMassMapData X Obj Λ P)

/-- The energy gap at `q` with margin `δ`: every sequence which leaves every compact set while its
masses converge to those of `q` has `limsup E(W_{x_n}) ≤ E(W_q) - δ`. -/
def IsEnergyGap (e : P → ℝ) (q : X) (δ : ℝ) : Prop :=
  ∀ x : ℕ → X, Tendsto x atTop (cocompact X) → Tendsto (D.p ∘ x) atTop (𝓝 (D.p q)) →
    ∀ c, e (D.W q) - δ < c → ∀ᶠ n in atTop, e (D.W (x n)) < c

/-- The limiting periods above `p_q` outside the period domain. -/
def escapeFibre (q : X) : Set P := {w | (D.p q, w) ∈ closure (range D.graph)} ∩ D.P₀ᶜ

theorem isCompact_escapeFibre (hP₀ : IsOpen D.P₀) (q : X) : IsCompact (D.escapeFibre q) := by
  refine (D.isCompact_closure_range_graph.image continuous_snd).of_isClosed_subset ?_ ?_
  · exact (isClosed_closure.preimage (Continuous.prodMk_right (D.p q))).inter hP₀.isClosed_compl
  · intro w hw
    exact ⟨(D.p q, w), hw.1, rfl⟩

/-- **Compact superlevel sets.** Let `s` be a continuous function of the period which is `≤ 0` at
every point of the closure of the graph whose period is outside the domain (for the root
systole, `Mukai.systole_eq_zero_of_isotropic` and `Mukai.systole_eq_zero_of_apply_eq_zero`).
Then `{x : s(W_x) ≥ c}` is compact for every `c > 0`. -/
theorem isCompact_setOf_le_period {s : P → ℝ} (hs : Continuous s)
    (hzero : ∀ z ∈ closure (range D.graph), z.2 ∉ D.P₀ → s z.2 ≤ 0) {c : ℝ} (hc : 0 < c) :
    IsCompact {x | c ≤ s (D.W x)} := by
  set K := closure (range D.graph) ∩ {z | c ≤ s z.2}
  have hK : IsCompact K := D.isCompact_closure_range_graph.of_isClosed_subset
    (isClosed_closure.inter (isClosed_le continuous_const (hs.comp continuous_snd)))
    inter_subset_left
  have hKr : K ⊆ range D.graph := by
    rintro z ⟨hz, hcz⟩
    rw [D.range_graph']
    refine ⟨hz, ?_⟩
    by_contra hz₂
    have := hzero z hz hz₂
    simp only [mem_ofPred_eq] at hcz
    linarith
  have heq : {x | c ≤ s (D.W x)} = D.graph ⁻¹' K := by
    ext x
    exact ⟨fun h => ⟨subset_closure (mem_range_self x), h⟩, fun h => h.2⟩
  rw [heq]
  exact D.isEmbedding_graph.isInducing.isCompact_preimage' hK hKr

variable {D}

/-- A sequence whose masses converge to those of `q` and which stays outside a neighbourhood of
`q` leaves every compact set. -/
theorem tendsto_cocompact_of_forall_not_mem {y : ℕ → X} {q : X} {U : Set X} (hU : U ∈ 𝓝 q)
    (hy : Tendsto (D.p ∘ y) atTop (𝓝 (D.p q))) (hyU : ∀ n, y n ∉ U) :
    Tendsto y atTop (cocompact X) := by
  intro s hs
  obtain ⟨K, hK, hKs⟩ := mem_cocompact.1 hs
  rw [mem_map]
  by_contra hne
  have hfreq : ∃ᶠ n in atTop, y n ∈ K := by
    rw [Filter.Frequently]
    intro hev
    exact hne (mem_of_superset hev fun n hn => hKs hn)
  set F := atTop ⊓ 𝓟 {n | y n ∈ K}
  have : F.NeBot := frequently_iff_neBot.1 hfreq
  obtain ⟨z, -, hz⟩ := hK.exists_clusterPt (f := map y F)
    (le_principal_iff.2 (mem_map.2 (inf_le_right (a := atTop) (mem_principal_self _))))
  have hpz : D.p z = D.p q := by
    have h1 : ClusterPt (D.p z) (map (D.p ∘ y) F) := by
      have := hz.map D.continuous_p.continuousAt tendsto_map
      simpa [map_map] using this
    exact h1.eq_of_le_nhds' (hy.mono_left inf_le_left)
  rw [D.injective_p hpz] at hz
  obtain ⟨n, hn⟩ := (Filter.frequently_map.1 (hz.frequently hU)).exists
  exact hyU n hn

variable (D)

/-- **The uniform gap.** If the period domain is open and the energy drops strictly at every
limiting period above `p_q` outside the domain, then the gap holds at `q` with some `δ > 0`. -/
theorem exists_isEnergyGap [Countable Obj] [FirstCountableTopology P] (hP₀ : IsOpen D.P₀)
    {e : P → ℝ} (he : Continuous e) (q : X)
    (hdrop : ∀ w ∈ D.escapeFibre q, e w < e (D.W q)) :
    ∃ δ > 0, D.IsEnergyGap e q δ := by
  -- a uniform drop on the compact escape fibre
  obtain ⟨δ, hδ, hle⟩ : ∃ δ > 0, ∀ w ∈ D.escapeFibre q, e w ≤ e (D.W q) - δ := by
    rcases (D.escapeFibre q).eq_empty_or_nonempty with h | h
    · exact ⟨1, one_pos, by simp [h]⟩
    · obtain ⟨w₀, hw₀, hmax⟩ :=
        (D.isCompact_escapeFibre hP₀ q).exists_isMaxOn h he.continuousOn
      refine ⟨e (D.W q) - e w₀, sub_pos.2 (hdrop w₀ hw₀), fun w hw => ?_⟩
      simpa using hmax hw
  refine ⟨δ, hδ, fun x hx hpx c hc => ?_⟩
  by_contra hne
  rw [not_eventually] at hne
  obtain ⟨φ, hφ, hφc⟩ := extraction_of_frequently_atTop (hne.mono fun n hn => not_lt.1 hn)
  obtain ⟨z, hz, ψ, hψ, hlim⟩ := D.isCompact_closure_range_graph.tendsto_subseq
    (x := D.graph ∘ x ∘ φ) fun n => subset_closure (mem_range_self _)
  have hsub : StrictMono (φ ∘ ψ) := hφ.comp hψ
  have hz₁ : z.1 = D.p q := tendsto_nhds_unique hlim.fst_nhds
    (hpx.comp hsub.tendsto_atTop)
  have hg : Tendsto (D.graph ∘ (x ∘ (φ ∘ ψ))) atTop (𝓝 (D.p q, z.2)) := by
    rw [← hz₁]; exact hlim
  have hesc : Tendsto (x ∘ (φ ∘ ψ)) atTop (cocompact X) := hx.comp hsub.tendsto_atTop
  have hw : z.2 ∈ D.escapeFibre q :=
    ⟨by rw [← hz₁]; exact hz, not_mem_periodDomain_of_escape hg hesc⟩
  have hcz : c ≤ e z.2 := ge_of_tendsto ((he.tendsto _).comp hlim.snd_nhds)
    (Eventually.of_forall fun n => hφc (ψ n))
  linarith [hle _ hw]

variable {D}

/-- Under the gap, masses converging to those of `q` and energies bounded below above the gap
force convergence to `q`. -/
theorem tendsto_of_isEnergyGap {e : P → ℝ} {q : X} {δ : ℝ} (hgap : D.IsEnergyGap e q δ)
    {x : ℕ → X} (hx : Tendsto (D.p ∘ x) atTop (𝓝 (D.p q))) {c : ℝ} (hc : e (D.W q) - δ < c)
    (hxc : ∀ᶠ n in atTop, c ≤ e (D.W (x n))) : Tendsto x atTop (𝓝 q) := by
  rw [tendsto_nhds]
  intro U hU hqU
  by_contra hne
  obtain ⟨φ, hφ, hφU⟩ := extraction_of_frequently_atTop (Filter.not_eventually.1 hne)
  have hy : Tendsto (D.p ∘ (x ∘ φ)) atTop (𝓝 (D.p q)) := hx.comp hφ.tendsto_atTop
  have hesc := tendsto_cocompact_of_forall_not_mem (hU.mem_nhds hqU) hy hφU
  obtain ⟨n, h1, h2⟩ := ((hgap _ hesc hy c hc).and (hφ.tendsto_atTop.eventually hxc)).exists
  exact (not_le.2 h1) h2

/-- **Convergence by energy.** Under the gap, if `p_{x_n} → p_q` then `x_n → q` iff
`E(W_{x_n}) → E(W_q)`. -/
theorem tendsto_iff_tendsto_energy {e : P → ℝ} (he : Continuous e) {q : X} {δ : ℝ} (hδ : 0 < δ)
    (hgap : D.IsEnergyGap e q δ) {x : ℕ → X} (hx : Tendsto (D.p ∘ x) atTop (𝓝 (D.p q))) :
    Tendsto x atTop (𝓝 q) ↔ Tendsto (fun n => e (D.W (x n))) atTop (𝓝 (e (D.W q))) := by
  refine ⟨fun h => (he.tendsto _).comp ((D.continuous_W.tendsto q).comp h), fun h => ?_⟩
  refine tendsto_of_isEnergyGap hgap hx (c := e (D.W q) - δ / 2) (by linarith) ?_
  exact (h.eventually (eventually_ge_nhds (by linarith))).mono fun n hn => hn

variable (D)

/-- **Masses and energy embed the component**, when the gap holds at every point. -/
theorem isEmbedding_massEnergy [Countable Obj] {e : P → ℝ} (he : Continuous e)
    (hgap : ∀ q, ∃ δ > 0, D.IsEnergyGap e q δ) :
    IsEmbedding fun x => (D.p x, e (D.W x)) := by
  set f : X → Profile Obj × ℝ := fun x => (D.p x, e (D.W x))
  have hinj : Injective f := fun x y h => D.injective_p (congrArg Prod.fst h)
  have hf : Continuous f := D.continuous_p.prodMk (he.comp D.continuous_W)
  let eq : X ≃ range f := Equiv.ofInjective f hinj
  have hfe : ∀ z : range f, f (eq.symm z) = z := fun z => Equiv.apply_ofInjective_symm hinj z
  have hcont : Continuous eq.symm := by
    rw [continuous_iff_seqContinuous]
    intro y z hy
    obtain ⟨δ, hδ, hg⟩ := hgap (eq.symm z)
    have hy' : Tendsto (fun n => f (eq.symm (y n))) atTop (𝓝 (f (eq.symm z))) := by
      simp only [hfe]
      exact (continuous_subtype_val.tendsto z).comp hy
    exact (tendsto_iff_tendsto_energy he hδ hg hy'.fst_nhds).2 hy'.snd_nhds
  let h' : X ≃ₜ range f := ⟨eq, hf.subtype_mk _, hcont⟩
  exact IsEmbedding.subtypeVal.comp h'.isEmbedding

/-- The image of the component under masses and energy has compact closure. -/
theorem isCompact_closure_range_massEnergy {e : P → ℝ} (he : Continuous e) :
    IsCompact (closure (range fun x => (D.p x, e (D.W x)))) := by
  have hK := D.isCompact_closure_range_graph.image (continuous_fst.prodMk (he.comp continuous_snd))
  refine hK.of_isClosed_subset isClosed_closure (closure_minimal ?_ hK.isClosed)
  rintro _ ⟨x, rfl⟩
  exact ⟨D.graph x, subset_closure (mem_range_self x), rfl⟩

/-- **The finite energy window.** Under the gap at `q` with margin `δ` and at every point, for a
neighbourhood `U` of `q` and levels `E(W_q) - δ < e₀`, `e₁ < E(W_q)`, there are finitely many
objects and `ε > 0` such that every `x` whose masses on them are within `ε` of those of `q`, and
whose energy is at least `e₀`, lies in `U` and has energy above `e₁`. -/
theorem exists_finset_energyWindow [Countable Obj] {e : P → ℝ}
    (he : Continuous e) (hgap : ∀ q, ∃ δ > 0, D.IsEnergyGap e q δ) {q : X} {δ : ℝ}
    (hq : D.IsEnergyGap e q δ) {U : Set X} (hU : U ∈ 𝓝 q) {e₀ e₁ : ℝ}
    (he₀ : e (D.W q) - δ < e₀) (he₁ : e₁ < e (D.W q)) :
    ∃ F : Finset Obj, ∃ ε > 0, ∀ x, (∀ S ∈ F, dist (D.p x S) (D.p q S) < ε) →
      e₀ ≤ e (D.W x) → x ∈ U ∧ e₁ < e (D.W x) := by
  set f : X → Profile Obj × ℝ := fun x => (D.p x, e (D.W x))
  have hemb := D.isEmbedding_massEnergy he hgap
  have hcont : Continuous fun x => e (D.W x) := he.comp D.continuous_W
  set U' := interior U ∩ {x | e₁ < e (D.W x)}
  have hU' : IsOpen U' := isOpen_interior.inter (isOpen_lt continuous_const hcont)
  have hqU' : q ∈ U' := ⟨mem_interior_iff_mem_nhds.2 hU, he₁⟩
  obtain ⟨V, hV, hVU⟩ := hemb.isInducing.isOpen_iff.1 hU'
  set C := closure (range f)
  set A := (C ∩ {z | e₀ ≤ z.2}) ∩ Vᶜ
  have hA : IsCompact A := (D.isCompact_closure_range_massEnergy he).of_isClosed_subset
    ((isClosed_closure.inter (isClosed_le continuous_const continuous_snd)).inter
      hV.isClosed_compl) (fun z hz => hz.1.1)
  have hA' : IsCompact (Prod.fst '' A) := hA.image continuous_fst
  -- `p_q` is not the mass coordinate of a point of `A`
  have hnot : D.p q ∉ Prod.fst '' A := by
    rintro ⟨z, ⟨⟨hzC, hz₀⟩, hzV⟩, hz₁⟩
    obtain ⟨y, hyr, hy⟩ := mem_closure_iff_seq_limit.1 hzC
    choose x hx using hyr
    have hfx : Tendsto (f ∘ x) atTop (𝓝 z) := by
      simpa [Function.comp_def, hx] using hy
    have hpx : Tendsto (D.p ∘ x) atTop (𝓝 (D.p q)) := by
      rw [← hz₁]; exact hfx.fst_nhds
    set c := (e₀ + (e (D.W q) - δ)) / 2
    have hc : e (D.W q) - δ < c := by simp only [c]; linarith
    have hce : ∀ᶠ n in atTop, c ≤ e (D.W (x n)) :=
      (hfx.snd_nhds.eventually (eventually_ge_nhds (show c < z.2 by
        simp only [c]; simp only [mem_ofPred_eq] at hz₀; linarith))).mono fun n hn => hn
    have hxq := tendsto_of_isEnergyGap hq hpx hc hce
    have hzq : z = f q := tendsto_nhds_unique hfx (hemb.continuous.tendsto q |>.comp hxq)
    apply hzV
    rw [hzq]
    exact (show q ∈ f ⁻¹' V by rw [hVU]; exact hqU')
  obtain ⟨F, ε, hε, hsub⟩ := Profile.exists_finset_subset_of_mem_nhds
    (hA'.isClosed.isOpen_compl.mem_nhds hnot)
  refine ⟨F, ε, hε, fun x hxF hx₀ => ?_⟩
  have hfV : f x ∈ V := by
    by_contra hfV
    exact hsub hxF ⟨f x, ⟨⟨subset_closure (mem_range_self x), hx₀⟩, hfV⟩, rfl⟩
  have hxU' : x ∈ U' := by rw [← hVU]; exact hfV
  exact ⟨interior_subset hxU'.1, hxU'.2⟩

/-- **Continuity of the inverse at one point.** Under the gap at `q` with margin `δ` and at every
point, and a level `E(W_q) - δ < e₀ < E(W_q)`, the inverse of the mass map is continuous at `p_q`
iff finitely many masses close to those of `q` force the energy above `e₀`. -/
theorem comap_le_nhds_iff_exists_finset [Countable Obj] {e : P → ℝ}
    (he : Continuous e) (hgap : ∀ q, ∃ δ > 0, D.IsEnergyGap e q δ) {q : X} {δ : ℝ}
    (hq : D.IsEnergyGap e q δ) {e₀ : ℝ} (he₀ : e (D.W q) - δ < e₀) (he₀' : e₀ < e (D.W q)) :
    comap D.p (𝓝 (D.p q)) ≤ 𝓝 q ↔
      ∃ F : Finset Obj, ∃ ε > 0, ∀ x, (∀ S ∈ F, dist (D.p x S) (D.p q S) < ε) →
        e₀ < e (D.W x) := by
  have hcont : Continuous fun x => e (D.W x) := he.comp D.continuous_W
  constructor
  · intro h
    have hU : {x | e₀ < e (D.W x)} ∈ 𝓝 q :=
      (isOpen_lt continuous_const hcont).mem_nhds he₀'
    obtain ⟨t, ht, hts⟩ := mem_comap.1 (h hU)
    obtain ⟨F, ε, hε, hsub⟩ := Profile.exists_finset_subset_of_mem_nhds ht
    exact ⟨F, ε, hε, fun x hx => hts (hsub hx)⟩
  · rintro ⟨F, ε, hε, hF⟩ U hU
    obtain ⟨F', ε', hε', hF'⟩ := D.exists_finset_energyWindow he hgap hq hU he₀ he₀'
    classical
    refine mem_comap.2 ⟨{μ | ∀ S ∈ F ∪ F', dist (μ S) (D.p q S) < min ε ε'},
      Profile.setOf_dist_lt_mem_nhds _ _ (lt_min hε hε'), fun x hx => ?_⟩
    have h1 : ∀ S ∈ F, dist (D.p x S) (D.p q S) < ε := fun S hS =>
      (hx S (Finset.mem_union_left _ hS)).trans_le (min_le_left _ _)
    have h2 : ∀ S ∈ F', dist (D.p x S) (D.p q S) < ε' := fun S hS =>
      (hx S (Finset.mem_union_right _ hS)).trans_le (min_le_right _ _)
    exact (hF' x h2 (hF x h1).le).1

end OrdinaryMassMapData
