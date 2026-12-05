module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mark Broderius, Alastair Fletcher, "An
   analogue of Green's Functions for Quasiregular Maps", arXiv:2408.11256v1,
   https://arxiv.org/abs/2408.11256v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Topology.JordanCurve.JordanDomainCover
public import Mathlib.Analysis.Complex.Circle
public import Mathlib.Topology.Connected.Basic
public import Mathlib.Topology.Maps.Proper.Basic
public import Papers.arxiv_2408_11256.Equipotentials

import PaperLib.Combinatorics.Digraph.Eulerian
import PaperLib.Topology.Covering.Section
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Data.Finset.Sort
import Papers.arxiv_2408_11256.EquipotentialTopology
import Papers.arxiv_2408_11256.RiemannHurwitz
import TauCeti.Analysis.Convex.SimplyConnected
import TauCeti.Topology.Circle.Loop
import TauCeti.Topology.ClusterSet
import TauCeti.Topology.ConnectedComponents
import TauCeti.Topology.Covering.Proper
import TauCeti.Topology.Covering.Pullback

/-!
# Jordan-Curve Preimage Decomposition for Planar Local-Power Proper Maps and Lemma 4.4(b)

Formalizes the general planar Jordan-curve preimage theorem and applies it to complete Lemma 4.4(b)
(`\label{lem:euprops}`, `BF_greens.tex` lines 549, 559) of Broderius and Fletcher, *An analogue of
Green's functions for quasiregular maps* (`arXiv:2408.11256`), under standard Lean axioms:

- `finite_connectedComponents_and_circle_surj_of_isJordanCurve_preimage`: general planar
  Jordan-curve preimage decomposition via uncritical open-arc covering lifts, continuum cluster-set
  endpoint extension, local-power degree balance, and Eulerian circuit traversal of the bipartite
  midpoint-subdivision graph.
- `finite_connectedComponents_and_circle_surj_equipotentialSet` & `lemma_euprops_b`: for every
  $t > 0$ (regardless of whether $c \in \mathcal{M}_{K,\theta}$ or $0$ is periodic),
  $E_{K,\theta,c}(t)$ has finitely many connected components, each the continuous image of
  `Circle`, and $U_{K,\theta,c}(t)$ is an open connected neighborhood of infinity.
-/

public section

namespace Papers.arxiv_2408_11256

open Set Filter Topology Metric TauCeti

/-! ### 1. Local-Power Mapping Properties and Covering Lifts -/

/-- A map locally modelled on `w ↦ w ^ 1` throughout `s` is a local homeomorphism on `s`. -/
private lemma isLocalHomeomorphOn_of_forall_isLocalPowerAt_one {X Y : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] {f : X → Y} {s : Set X}
    (h : ∀ x ∈ s, IsLocalPowerAt f x 1) : IsLocalHomeomorphOn f s := by
  intro x hx
  obtain ⟨φ, ψ, hxφ, hmaps, _, _, hpow⟩ := isLocalPowerAt_iff.mp (h x hx)
  have hmodel : ∀ z ∈ φ.source, ψ (f z) = φ z := fun z hz ↦ by
    have h1 := hpow (φ z) (φ.map_source hz)
    rwa [φ.left_inv hz, pow_one] at h1
  refine ⟨{
    toFun := f
    invFun := fun y ↦ φ.symm (ψ y)
    source := φ.source
    target := ψ.source ∩ ψ ⁻¹' φ.target
    map_source' := fun z hz ↦ ⟨hmaps hz, by
      change ψ (f z) ∈ φ.target; rw [hmodel z hz]; exact φ.map_source hz⟩
    map_target' := fun _ hy ↦ φ.map_target hy.2
    left_inv' := fun z hz ↦ by rw [hmodel z hz, φ.left_inv hz]
    right_inv' := fun y hy ↦ by
      have hsrc : φ.symm (ψ y) ∈ φ.source := φ.map_target hy.2
      apply ψ.injOn (hmaps hsrc) hy.1
      rw [hmodel _ hsrc, φ.right_inv hy.2]
    open_source := φ.open_source
    open_target := ψ.isOpen_inter_preimage φ.open_target
    continuousOn_toFun := fun z hz ↦ by
      have hc := (ψ.continuousAt_symm (ψ.map_source (hmaps hz))).comp_of_eq
        (φ.continuousAt hz) (hmodel z hz).symm
      have heq : f =ᶠ[𝓝 z] fun z' ↦ ψ.symm (φ z') := by
        filter_upwards [φ.open_source.mem_nhds hz] with z' hz'
        exact (ψ.left_inv (hmaps hz')).symm.trans (congrArg ψ.symm (hmodel z' hz'))
      exact (hc.congr_of_eventuallyEq heq).continuousWithinAt
    continuousOn_invFun := φ.symm.continuousOn.comp
      (ψ.continuousOn.mono inter_subset_left) fun _ hy ↦ hy.2
  }, hxφ, rfl⟩

/-- A continuous proper map `g : ℂ → ℂ` that is locally a power map everywhere is open, surjective,
and has finite fibers. -/
private lemma isOpenMap_surjective_finite_fiber_of_isLocalPowerAt {g : ℂ → ℂ}
    (hg_prop : IsProperMap g)
    (hg_pow : ∀ z : ℂ, ∃ e : ℕ, IsLocalPowerAt g z e) :
    IsOpenMap g ∧ Function.Surjective g ∧ ∀ w : ℂ, (g ⁻¹' {w}).Finite := by
  have hg_open : IsOpenMap g := by
    intro U hU
    rw [isOpen_iff_mem_nhds]
    rintro _ ⟨z, hzU, rfl⟩
    obtain ⟨e, he⟩ := hg_pow z
    obtain ⟨V, hVU, _, _, hcard⟩ := he.exists_ncard_inter_preimage_eq (hU.mem_nhds hzU)
    rw [eventually_nhdsWithin_iff] at hcard
    filter_upwards [hcard] with y hy
    rcases eq_or_ne y (g z) with rfl | hne
    · exact mem_image_of_mem g hzU
    · obtain ⟨x, hxV, hgx⟩ := Set.nonempty_of_ncard_ne_zero ((hy hne).trans_ne he.ne_zero)
      exact ⟨x, hVU hxV, hgx⟩
  have hg_surj : Function.Surjective g := by
    have hclopen : IsClopen (Set.range g) :=
      ⟨hg_prop.isClosedMap.isClosed_range, hg_open.isOpen_range⟩
    rw [← Set.range_eq_univ]
    exact hclopen.eq_univ (Set.range_nonempty g)
  have hg_fin : ∀ w : ℂ, (g ⁻¹' {w}).Finite := by
    intro w
    refine (hg_prop.isCompact_preimage isCompact_singleton).finite (isDiscrete_iff_nhdsNE.mpr ?_)
    intro z hz
    obtain ⟨e, he⟩ := hg_pow z
    rw [Filter.inf_principal_eq_bot]
    filter_upwards [he.eventually_ne] with z' hz' hmem
    exact hz' (hmem.trans hz.symm)
  exact ⟨hg_open, hg_surj, hg_fin⟩

/-- Unique lifting of a continuous curve on `(a, b)` into the base of a covering map over `s`. -/
private lemma existsUnique_lift_Ioo_of_isCoveringMapOn {E Y : Type*}
    [TopologicalSpace E] [TopologicalSpace Y] {g : E → Y} {s : Set Y}
    (hg : IsCoveringMapOn g s) {a b : ℝ} (_hab : a < b) {π : ℝ → Y}
    (hπ_cont : ContinuousOn π (Ioo a b)) (hπ_mem : ∀ t ∈ Ioo a b, π t ∈ s)
    {t₀ : ℝ} (ht₀ : t₀ ∈ Ioo a b) {w : E} (hw : g w = π t₀) :
    ∃ σ : ℝ → E, ContinuousOn σ (Ioo a b) ∧ σ t₀ = w ∧ (∀ t ∈ Ioo a b, g (σ t) = π t) ∧
      ∀ σ' : ℝ → E, ContinuousOn σ' (Ioo a b) → σ' t₀ = w →
        (∀ t ∈ Ioo a b, g (σ' t) = π t) → ∀ t ∈ Ioo a b, σ' t = σ t := by
  let Q := ↥(Ioo a b)
  have _ : Nonempty Q := ⟨⟨t₀, ht₀⟩⟩
  have _ : SimplyConnectedSpace Q :=
    ((convex_Ioo a b).isSimplyConnected ⟨t₀, ht₀⟩).simplyConnectedSpace
  have _ : LocallyPathConnectedSpace Q := isOpen_Ioo.locallyPathConnectedSpace
  let π_Q : Q → Y := fun q ↦ π q.1
  have hπQ_cont : Continuous π_Q := continuousOn_iff_continuous_domRestrict.mp hπ_cont
  have hpb_cov : IsCoveringMap (Function.Pullback.fst : π_Q.Pullback g → Q) :=
    hg.isCoveringMap_pullback_fst hπQ_cont (fun q ↦ hπ_mem q.1 q.2)
  have hpb_triv := hpb_cov.isGloballyTrivial_of_simplyConnectedSpace
  let e₀ : π_Q.Pullback g := ⟨(⟨t₀, ht₀⟩, w), hw.symm⟩
  obtain ⟨sec, ⟨hs_proj, hs_val⟩, _⟩ := hpb_triv.forall_existsUnique_section e₀
  classical
  let σ : ℝ → E := fun t ↦ if ht : t ∈ Ioo a b then Function.Pullback.snd (sec ⟨t, ht⟩) else w
  have hσ_cont : ContinuousOn σ (Ioo a b) := by
    rw [continuousOn_iff_continuous_domRestrict]
    have hfun : (Ioo a b).domRestrict σ = fun q ↦ Function.Pullback.snd (sec q) :=
      funext fun q ↦ by dsimp [σ]; simp only [q.2, ↓reduceDIte]
    rw [hfun]
    exact Function.Pullback.continuous_snd.comp sec.continuous
  have hσ_t₀ : σ t₀ = w := by
    dsimp [σ]
    simp only [ht₀, ↓reduceDIte]
    exact congrArg Function.Pullback.snd hs_val
  have hσ_proj : ∀ t ∈ Ioo a b, g (σ t) = π t := by
    intro t ht
    dsimp [σ]
    simp only [ht, ↓reduceDIte]
    have hmem : π_Q (Function.Pullback.fst (sec ⟨t, ht⟩)) =
        g (Function.Pullback.snd (sec ⟨t, ht⟩)) := (sec ⟨t, ht⟩).2
    rw [hs_proj ⟨t, ht⟩] at hmem
    exact hmem.symm
  refine ⟨σ, hσ_cont, hσ_t₀, hσ_proj, fun σ' hσ'_cont hσ'_t₀ hσ'_proj t ht ↦ ?_⟩
  let sec' : Q → π_Q.Pullback g := fun q ↦ ⟨(q, σ' q.1), (hσ'_proj q.1 q.2).symm⟩
  have hsec'_cont : Continuous sec' :=
    (continuous_id.prodMk (continuousOn_iff_continuous_domRestrict.mp hσ'_cont)).subtype_mk _
  have hsec'_eq : sec' = ⇑sec := hpb_cov.eq_of_leftInverse_of_apply_eq
    hsec'_cont sec.continuous (fun _ ↦ rfl) hs_proj
    (by dsimp [sec']; rw [hs_val]; exact Subtype.ext (Prod.ext rfl hσ'_t₀))
  have hval := congrArg Function.Pullback.snd (congrFun hsec'_eq ⟨t, ht⟩)
  have hσt : σ t = Function.Pullback.snd (sec ⟨t, ht⟩) := by
    dsimp [σ]; simp only [ht, ↓reduceDIte]
  exact hval.trans hσt.symm

/-- Continuous extension to `[0, 1]` of an open-arc lift `σ : (0, 1) → ℂ` along a continuous
proper map `g` with finite fibers. -/
private lemma exists_path_extend_Ioo_of_isProperMap {g : ℂ → ℂ} (hg_cont : Continuous g)
    (hg_prop : IsProperMap g) (hg_fin : ∀ w : ℂ, (g ⁻¹' {w}).Finite) {C₀ : Set ℂ}
    (hC₀_comp : IsCompact C₀) {π : ℝ → ℂ} (hπ_cont : Continuous π)
    (hπ_mem : ∀ t ∈ Icc 0 1, π t ∈ C₀)
    {σ : ℝ → ℂ} (hσ_cont : ContinuousOn σ (Ioo 0 1)) (hσ_proj : ∀ t ∈ Ioo 0 1, g (σ t) = π t) :
    ∃ γ : Path (extendFrom (Ioo 0 1) σ 0) (extendFrom (Ioo 0 1) σ 1),
      (∀ (t : ℝ) (ht : t ∈ Ioo 0 1), γ ⟨t, Ioo_subset_Icc_self ht⟩ = σ t) ∧
      (∀ t : unitInterval, g (γ t) = π t.1) := by
  have hK_comp : IsCompact (g ⁻¹' C₀) := hg_prop.isCompact_preimage hC₀_comp
  have hσ_maps : MapsTo σ (Ioo 0 1) (g ⁻¹' C₀) := fun t ht ↦ by
    rw [mem_preimage, hσ_proj t ht]
    exact hπ_mem t (Ioo_subset_Icc_self ht)
  have hsub : ∀ a ∈ frontier (Ioo (0 : ℝ) 1), (clusterSetOn σ (Ioo 0 1) a).Subsingleton := by
    intro a ha
    have ha_cl : a ∈ closure (Ioo (0 : ℝ) 1) := frontier_subset_closure ha
    have h_app : IsPreconnectedApproachAt (Ioo (0 : ℝ) 1) a :=
      isPreconnectedApproachAt_of_isPreconnected_inter_ball zero_lt_one fun δ _ _ ↦ by
        rw [Real.ball_eq_Ioo]
        exact ((convex_Ioo 0 1).inter (convex_Ioo (a - δ) (a + δ))).isPreconnected
    have h_conn : IsConnected (clusterSetOn σ (Ioo 0 1) a) :=
      isConnected_clusterSetOn hK_comp hσ_maps hσ_cont ha_cl h_app
    have h_fib : clusterSetOn σ (Ioo 0 1) a ⊆ g ⁻¹' {π a} := by
      intro z hz
      rw [mem_clusterSetOn_iff] at hz
      have hz' : MapClusterPt (g z) (𝓝[Ioo 0 1] a) (g ∘ σ) :=
        hz.continuousAt_comp hg_cont.continuousAt
      have hev : (g ∘ σ) =ᶠ[𝓝[Ioo 0 1] a] π :=
        eventually_nhdsWithin_of_forall fun t ht ↦ hσ_proj t ht
      have hzπ : g z ∈ clusterSetOn π (Ioo 0 1) a :=
        mem_clusterSetOn_iff.mpr (hev.mapClusterPt_iff.mp hz')
      rw [clusterSetOn_eq_singleton_of_tendsto ha_cl hπ_cont.continuousWithinAt] at hzπ
      exact hzπ
    exact h_conn.isPreconnected.isDiscrete_iff_subsingleton.mp
      ((hg_fin (π a)).subset h_fib).isDiscrete
  have hall : ∀ a ∈ closure (Ioo (0 : ℝ) 1), ∃ v, Tendsto σ (𝓝[Ioo 0 1] a) (𝓝 v) := by
    intro a ha
    by_cases ha_in : a ∈ Ioo (0 : ℝ) 1
    · exact ⟨σ a, hσ_cont a ha_in⟩
    · exact exists_tendsto_of_clusterSetOn_subsingleton hK_comp hσ_maps ha
        (hsub a ⟨ha, fun h_int ↦ ha_in (interior_subset h_int)⟩)
  have hext_cont : ContinuousOn (extendFrom (Ioo 0 1) σ) (Icc 0 1) := by
    rw [← closure_Ioo (zero_ne_one : (0 : ℝ) ≠ 1)]
    exact continuousOn_extendFrom subset_rfl hall
  have hext_eq : EqOn (extendFrom (Ioo 0 1) σ) σ (Ioo 0 1) := extendFrom_extends hσ_cont
  have hproj_Icc : ∀ t ∈ Icc (0 : ℝ) 1, g (extendFrom (Ioo 0 1) σ t) = π t := by
    intro t ht
    have ht_cl : t ∈ closure (Ioo (0 : ℝ) 1) := by
      rwa [closure_Ioo (zero_ne_one : (0 : ℝ) ≠ 1)]
    have _ : (𝓝[Ioo 0 1] t).NeBot := mem_closure_iff_nhdsWithin_neBot.mp ht_cl
    have h1 : Tendsto (fun s ↦ g (extendFrom (Ioo 0 1) σ s)) (𝓝[Ioo 0 1] t)
        (𝓝 (g (extendFrom (Ioo 0 1) σ t))) :=
      hg_cont.continuousAt.tendsto.comp
        ((hext_cont t ht).mono_left (nhdsWithin_mono t Ioo_subset_Icc_self))
    have hev : (fun s ↦ g (extendFrom (Ioo 0 1) σ s)) =ᶠ[𝓝[Ioo 0 1] t] π :=
      eventually_nhdsWithin_of_forall fun s hs ↦ by dsimp only; rw [hext_eq hs, hσ_proj s hs]
    exact tendsto_nhds_unique (h1.congr' hev) hπ_cont.continuousWithinAt
  refine ⟨{ toFun := fun t : unitInterval ↦ extendFrom (Ioo 0 1) σ t.1
            continuous_toFun := continuousOn_iff_continuous_domRestrict.mp hext_cont
            source' := rfl
            target' := rfl },
    fun t ht ↦ hext_eq ht, fun t ↦ hproj_Icc t.1 t.2⟩

/-! ### 2. Concatenating Arrow Walks into Paths -/

/-- Concatenate paths attached to each directed arrow along a `TauCeti.ArrowWalk`. -/
private noncomputable def walkToPath {V : Type*} {Q : V → V → Type*} {X : Type*}
    [TopologicalSpace X] (pt : V → X) (edge : ∀ {x y : V}, Q x y → Path (pt x) (pt y))
    {x : V} : ∀ {y : V}, TauCeti.ArrowWalk Q x y → Path (pt x) (pt y)
  | _, @Quiver.Path.nil _ .(_) _ => Path.refl (pt x)
  | _, @Quiver.Path.cons _ .(_) _ _ _ p e => (walkToPath pt edge p).trans (edge e)

private lemma range_walkToPath_subset {V : Type*} {Q : V → V → Type*} {X : Type*}
    [TopologicalSpace X] (pt : V → X) (edge : ∀ {x y : V}, Q x y → Path (pt x) (pt y))
    {K : Set X} (hK : ∀ {x y : V} (e : Q x y), Set.range (edge e) ⊆ K)
    {x : V} : ∀ {y : V} (p : TauCeti.ArrowWalk Q x y), pt x ∈ K →
      Set.range (walkToPath pt edge p) ⊆ K
  | _, @Quiver.Path.nil _ .(_) _, hx => by
    simpa [walkToPath, Path.refl_range] using hx
  | _, @Quiver.Path.cons _ .(_) _ _ _ p e, hx => by
    dsimp only [walkToPath]
    rw [Path.trans_range]
    exact union_subset (range_walkToPath_subset pt edge hK p hx) (hK e)

private lemma range_edge_subset_walkToPath {V : Type*} {Q : V → V → Type*} {X : Type*}
    [TopologicalSpace X] (pt : V → X) (edge : ∀ {x y : V}, Q x y → Path (pt x) (pt y))
    {x : V} : ∀ {y : V} (p : TauCeti.ArrowWalk Q x y) {u w : V} (e : Q u w),
      ⟨u, w, e⟩ ∈ p.arrows → Set.range (edge e) ⊆ Set.range (walkToPath pt edge p)
  | _, @Quiver.Path.nil _ .(_) _, _, _, _, ha => by
    change _ ∈ (TauCeti.ArrowWalk.nil x : TauCeti.ArrowWalk Q x x).arrows at ha
    rw [TauCeti.ArrowWalk.arrows_nil] at ha
    cases ha
  | _, @Quiver.Path.cons _ .(_) _ _ _ p e', u, w, e, ha => by
    change _ ∈ (TauCeti.ArrowWalk.cons p e').arrows at ha
    rw [TauCeti.ArrowWalk.arrows_cons, List.mem_append, List.mem_singleton] at ha
    dsimp only [walkToPath]
    rw [Path.trans_range]
    rcases ha with ha | ha
    · exact (range_edge_subset_walkToPath pt edge p e ha).trans subset_union_left
    · obtain ⟨rfl, h₁⟩ := Sigma.mk.inj_iff.mp ha
      obtain ⟨rfl, h₂⟩ := Sigma.mk.inj_iff.mp (eq_of_heq h₁)
      cases eq_of_heq h₂
      exact subset_union_right

/-! ### 3. Planar Jordan-Curve Preimage Decomposition -/

/-- For any continuous proper map `g : ℂ → ℂ` that is locally a power map everywhere with finite
branch locus `{z : ℂ | 1 < Topology.localDegreeAt g z}` and any planar Jordan curve `C₀ ⊆ ℂ`, the
preimage `g ⁻¹' C₀` has finitely many connected components, each the continuous image of
`Circle`. -/
theorem finite_connectedComponents_and_circle_surj_of_isJordanCurve_preimage
    {g : ℂ → ℂ} (hg_cont : Continuous g) (hg_prop : IsProperMap g)
    (hg_pow : ∀ z : ℂ, ∃ e : ℕ, TauCeti.IsLocalPowerAt g z e)
    (hg_crit : {z : ℂ | 1 < Topology.localDegreeAt g z}.Finite)
    {C₀ : Set ℂ} (hC₀ : TauCeti.IsJordanCurve C₀) :
    ∃ (_ : Finite (ConnectedComponents ↥(g ⁻¹' C₀))),
      ∀ cc : ConnectedComponents ↥(g ⁻¹' C₀),
        ∃ γ : Circle → ℂ, Continuous γ ∧
          Set.range γ = Subtype.val '' (ConnectedComponents.mk ⁻¹' {cc}) := by
  classical
  -- Step 1: Global mapping properties and covering over the complement of critical values.
  obtain ⟨_hg_open, hg_surj, hg_fin⟩ :=
    isOpenMap_surjective_finite_fiber_of_isLocalPowerAt hg_prop hg_pow
  let B_crit : Set ℂ := {z : ℂ | 1 < Topology.localDegreeAt g z}
  let B_val : Set ℂ := g '' B_crit
  have hBval_fin : B_val.Finite := hg_crit.image g
  let Ω_uncrit : Set ℂ := B_valᶜ
  have hΩ_open : IsOpen Ω_uncrit := hBval_fin.isClosed.isOpen_compl
  have hg_loc : IsLocalHomeomorphOn g (g ⁻¹' Ω_uncrit) := by
    refine isLocalHomeomorphOn_of_forall_isLocalPowerAt_one fun z hz ↦ ?_
    have hz_not : z ∉ B_crit := fun hzc ↦ hz ⟨z, hzc, rfl⟩
    have hdeg1 : Topology.localDegreeAt g z = 1 :=
      le_antisymm (not_lt.mp hz_not) (Topology.localDegreeAt_pos (hg_pow z))
    exact hdeg1 ▸ Topology.isLocalPowerAt_localDegreeAt (hg_pow z)
  have hg_cov : IsCoveringMapOn g Ω_uncrit :=
    IsCoveringMapOn.of_isLocalHomeomorph_of_isCompact_preimage hΩ_open hg_loc
      fun K _ hK ↦ hg_prop.isCompact_preimage hK
  -- Step 2: Partition C₀ \ P into k ≥ 2 injective arcs between marked points P ⊆ C₀.
  obtain ⟨e₀⟩ := TauCeti.isJordanCurve_iff.mp hC₀
  let q₁ : ℂ := (e₀.symm 1).1
  let q₂ : ℂ := (e₀.symm (-1)).1
  let P : Set ℂ := insert q₁ (insert q₂ (B_val ∩ C₀))
  have hP_fin : P.Finite := ((hBval_fin.inter_of_left C₀).insert q₂).insert q₁
  have hP_sub : P ⊆ C₀ := by
    rintro z (rfl | rfl | ⟨_, hzC⟩)
    exacts [(e₀.symm 1).2, (e₀.symm (-1)).2, hzC]
  have hB_inter_P : B_val ∩ C₀ ⊆ P := fun _ hz ↦ Or.inr (Or.inr hz)
  let P_circ : Set Circle := {u : Circle | (e₀.symm u : ℂ) ∈ P}
  have hPcirc_fin : P_circ.Finite :=
    hP_fin.preimage (Subtype.val_injective.comp e₀.symm.injective).injOn
  let S_circ : Finset Circle := hPcirc_fin.toFinset
  have h1_S : (1 : Circle) ∈ S_circ := hPcirc_fin.mem_toFinset.mpr (Or.inl rfl)
  have hneg1_S : (-1 : Circle) ∈ S_circ := hPcirc_fin.mem_toFinset.mpr (Or.inr (Or.inl rfl))
  let A_fin : Finset ℝ := S_circ.image (fun u : Circle ↦ Complex.arg (u : ℂ))
  have hA_card : 2 ≤ A_fin.card := by
    rw [Finset.card_image_of_injective S_circ Circle.injective_arg]
    exact Finset.one_lt_card.mpr ⟨1, h1_S, -1, hneg1_S, (Circle.neg_ne_self 1).symm⟩
  let k : ℕ := A_fin.card
  have hk_ge : 2 ≤ k := hA_card
  have hk_pos : 0 < k := lt_of_lt_of_le (by norm_num) hk_ge
  let θ : Fin k ↪o ℝ := A_fin.orderEmbOfFin rfl
  let i₀ : Fin k := ⟨0, hk_pos⟩
  let a₀ : ℝ := θ i₀
  have hθ_mem : ∀ j : Fin k, θ j ∈ A_fin := fun j ↦ A_fin.orderEmbOfFin_mem rfl j
  have hθ_bounds : ∀ j : Fin k, -Real.pi < θ j ∧ θ j ≤ Real.pi := fun j ↦ by
    obtain ⟨u, _, hu⟩ := Finset.mem_image.mp (hθ_mem j)
    rw [← hu]
    exact ⟨Complex.neg_pi_lt_arg _, Complex.arg_le_pi _⟩
  have hθ_Ico : ∀ j : Fin k, θ j ∈ Ico a₀ (a₀ + 2 * Real.pi) := fun j ↦
    ⟨θ.monotone (Nat.zero_le j.1), by linarith [(hθ_bounds i₀).1, (hθ_bounds j).2]⟩
  have hPcirc_iff : ∀ u : Circle, u ∈ P_circ ↔ ∃ j : Fin k, u = Circle.exp (θ j) := by
    intro u
    constructor
    · intro hu
      have harg : Complex.arg (u : ℂ) ∈ (A_fin : Set ℝ) :=
        Finset.mem_coe.mpr (Finset.mem_image_of_mem _ (hPcirc_fin.mem_toFinset.mpr hu))
      rw [← A_fin.range_orderEmbOfFin rfl] at harg
      obtain ⟨j, hj⟩ := harg
      exact ⟨j, by rw [hj, Circle.exp_arg]⟩
    · rintro ⟨j, rfl⟩
      obtain ⟨u', hu', harg⟩ := Finset.mem_image.mp (hθ_mem j)
      rw [← harg, Circle.exp_arg]
      exact hPcirc_fin.mem_toFinset.mp hu'
  let nextIdx (j : Fin k) : Fin k := if h : j.1 + 1 < k then ⟨j.1 + 1, h⟩ else i₀
  let prevIdx (j : Fin k) : Fin k :=
    if h : j.1 = 0 then ⟨k - 1, Nat.sub_lt hk_pos one_pos⟩ else ⟨j.1 - 1, by omega⟩
  have hprev_next : ∀ j : Fin k, prevIdx (nextIdx j) = j := fun j ↦ by
    have hj := j.2
    by_cases h1 : j.1 + 1 < k
    · have hnext : nextIdx j = ⟨j.1 + 1, h1⟩ := by simp [nextIdx, h1]
      have hprev : prevIdx ⟨j.1 + 1, h1⟩ = ⟨j.1 + 1 - 1, by omega⟩ := by
        simp [prevIdx]
      rw [hnext, hprev]; apply Fin.ext; dsimp
    · have hnext : nextIdx j = i₀ := by simp [nextIdx, h1]
      have hprev : prevIdx i₀ = ⟨k - 1, Nat.sub_lt hk_pos one_pos⟩ := by simp [prevIdx, i₀]
      rw [hnext, hprev]; apply Fin.ext; dsimp; omega
  have hnext_prev : ∀ j : Fin k, nextIdx (prevIdx j) = j := fun j ↦ by
    have hj := j.2; have hk := hk_pos
    by_cases h1 : j.1 = 0
    · have hprev : prevIdx j = ⟨k - 1, Nat.sub_lt hk_pos one_pos⟩ := by simp [prevIdx, h1]
      have hnlt : ¬ (k - 1 + 1 < k) := by omega
      have hnext : nextIdx ⟨k - 1, Nat.sub_lt hk_pos one_pos⟩ = i₀ := by simp [nextIdx, hnlt]
      rw [hprev, hnext]; apply Fin.ext; exact h1.symm
    · have hprev : prevIdx j = ⟨j.1 - 1, by omega⟩ := by simp [prevIdx, h1]
      have hlt : j.1 - 1 + 1 < k := by omega
      have hnext : nextIdx ⟨j.1 - 1, by omega⟩ = ⟨j.1 - 1 + 1, hlt⟩ := by simp [nextIdx, hlt]
      rw [hprev, hnext]; apply Fin.ext; dsimp; omega
  let θ_next (j : Fin k) : ℝ :=
    if h : j.1 + 1 < k then θ ⟨j.1 + 1, h⟩ else a₀ + 2 * Real.pi
  have hθ_lt : ∀ j : Fin k, θ j < θ_next j := fun j ↦ by
    dsimp [θ_next]
    split_ifs with h
    · exact θ.strictMono (Nat.lt_succ_self j.1)
    · linarith [(hθ_bounds j).2, (hθ_bounds i₀).1]
  have hθ_diff : ∀ j : Fin k, θ_next j - θ j < 2 * Real.pi := fun j ↦ by
    dsimp [θ_next]
    split_ifs with h
    · linarith [(hθ_bounds j).1, (hθ_bounds ⟨j.1 + 1, h⟩).2]
    · have hj_pos : 0 < j.1 := by omega
      have ha₀_lt : a₀ < θ j := θ.strictMono hj_pos
      linarith
  have hIco_part : ∀ t ∈ Ico a₀ (a₀ + 2 * Real.pi),
      ∃! j : Fin k, t ∈ Ico (θ j) (θ_next j) := by
    intro t ht
    let S_j : Finset (Fin k) := Finset.univ.filter fun j ↦ θ j ≤ t
    have hS_ne : S_j.Nonempty := ⟨i₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht.1⟩⟩
    let j₀ : Fin k := S_j.max' hS_ne
    have hj₀_mem : θ j₀ ≤ t := (Finset.mem_filter.mp (S_j.max'_mem hS_ne)).2
    have ht_lt : t < θ_next j₀ := by
      dsimp [θ_next]
      split_ifs with h
      · by_contra hle; push Not at hle
        have hle_max : ⟨j₀.1 + 1, h⟩ ≤ j₀ :=
          S_j.le_max' ⟨j₀.1 + 1, h⟩ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hle⟩)
        exact absurd (Nat.lt_succ_self j₀.1) (not_lt.mpr hle_max)
      · exact ht.2
    refine ⟨j₀, ⟨hj₀_mem, ht_lt⟩, fun j hj ↦ ?_⟩
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · have h1 : j.1 + 1 < k := lt_of_le_of_lt hlt j₀.2
      have hle : (⟨j.1 + 1, h1⟩ : Fin k) ≤ j₀ := hlt
      have hθ_le : θ_next j ≤ θ j₀ := by simpa [θ_next, h1] using θ.monotone hle
      linarith [hj.2, hj₀_mem]
    · have h1 : j₀.1 + 1 < k := lt_of_le_of_lt hlt j.2
      have hle : (⟨j₀.1 + 1, h1⟩ : Fin k) ≤ j := hlt
      have hθ_le : θ_next j₀ ≤ θ j := by simpa [θ_next, h1] using θ.monotone hle
      linarith [ht_lt, hj.1]
  let arc (j : Fin k) (t : ℝ) : ℂ :=
    (e₀.symm (Circle.exp ((1 - t) * θ j + t * θ_next j)) : ℂ)
  have harc_cont : ∀ j : Fin k, Continuous (arc j) := fun j ↦
    continuous_subtype_val.comp (e₀.symm.continuous.comp (Circle.exp.continuous.comp (by fun_prop)))
  have harc_mem : ∀ (j : Fin k) (t : ℝ), arc j t ∈ C₀ := fun j t ↦ (e₀.symm _).2
  have harc_zero : ∀ j : Fin k, arc j 0 = (e₀.symm (Circle.exp (θ j)) : ℂ) := fun j ↦ by
    simp [arc]
  have harc_one : ∀ j : Fin k, arc j 1 = (e₀.symm (Circle.exp (θ (nextIdx j))) : ℂ) := fun j ↦ by
    dsimp [arc, nextIdx, θ_next]
    split_ifs
    · simp
    · simp; rfl
  have harc_zero_P : ∀ j : Fin k, arc j 0 ∈ P := fun j ↦ by
    rw [harc_zero]
    exact (hPcirc_iff _).mpr ⟨j, rfl⟩
  have harc_one_P : ∀ j : Fin k, arc j 1 ∈ P := fun j ↦ by
    rw [harc_one]
    exact (hPcirc_iff _).mpr ⟨nextIdx j, rfl⟩
  have harc_inj : ∀ j : Fin k, InjOn (arc j) (Icc 0 1) := by
    intro j s hs t ht heq
    have hce : Circle.exp ((1 - s) * θ j + s * θ_next j) =
        Circle.exp ((1 - t) * θ j + t * θ_next j) :=
      e₀.symm.injective (Subtype.ext heq)
    have hgap := hθ_lt j
    have hmem_Icc : ∀ r ∈ Icc (0 : ℝ) 1, (1 - r) * θ j + r * θ_next j ∈ Icc (θ j) (θ_next j) :=
      fun r hr ↦ ⟨by nlinarith [hr.1, hr.2], by nlinarith [hr.1, hr.2]⟩
    have hlin : (1 - s) * θ j + s * θ_next j = (1 - t) * θ j + t * θ_next j :=
      Circle.exp_injOn_Icc (hθ_diff j) (hmem_Icc s hs) (hmem_Icc t ht) hce
    have hmul : (s - t) * (θ_next j - θ j) = 0 := by linarith
    exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_right (sub_pos.mpr hgap).ne')
  have harc_Ioo_mem : ∀ (j : Fin k) {t : ℝ}, t ∈ Ioo 0 1 → arc j t ∈ C₀ \ P := by
    intro j t ht
    refine ⟨harc_mem j t, fun hp ↦ ?_⟩
    obtain ⟨i, hi⟩ := (hPcirc_iff (e₀ ⟨arc j t, harc_mem j t⟩)).mp (by simpa [P_circ] using hp)
    have hce : Circle.exp ((1 - t) * θ j + t * θ_next j) = Circle.exp (θ i) := by
      have h1 : e₀ ⟨arc j t, harc_mem j t⟩ = Circle.exp ((1 - t) * θ j + t * θ_next j) :=
        e₀.apply_symm_apply _
      exact h1.symm.trans hi
    have hangle : (1 - t) * θ j + t * θ_next j ∈ Ioo (θ j) (θ_next j) :=
      ⟨by nlinarith [ht.1, ht.2, hθ_lt j], by nlinarith [ht.1, ht.2, hθ_lt j]⟩
    have hIco_mem : (1 - t) * θ j + t * θ_next j ∈ Ico a₀ (a₀ + 2 * Real.pi) := by
      refine ⟨le_trans (hθ_Ico j).1 hangle.1.le, lt_of_lt_of_le hangle.2 ?_⟩
      dsimp [θ_next]
      split_ifs with h
      · exact (hθ_Ico ⟨j.1 + 1, h⟩).2.le
      · exact le_rfl
    have heq_ang :=
      Circle.exp_injOn_Ico (by linarith : a₀ + 2 * Real.pi - a₀ ≤ 2 * Real.pi)
        hIco_mem (hθ_Ico i) hce
    obtain ⟨j', _, huniq⟩ := hIco_part _ (hθ_Ico i)
    have hj_eq_i : j = i := (huniq j (heq_ang ▸ Ioo_subset_Ico_self hangle)).trans
      (huniq i ⟨le_rfl, hθ_lt i⟩).symm
    rw [heq_ang] at hangle; rw [hj_eq_i] at hangle
    exact lt_irrefl (θ i) hangle.1
  have harc_Ioo_disj : Pairwise (Function.onFun Disjoint fun j : Fin k ↦ arc j '' Ioo 0 1) := by
    intro j₁ j₂ hne
    change Disjoint (arc j₁ '' Ioo 0 1) (arc j₂ '' Ioo 0 1)
    rw [disjoint_left]
    rintro _ ⟨t₁, ht₁, rfl⟩ ⟨t₂, ht₂, heq⟩
    have hce := e₀.symm.injective (Subtype.ext heq)
    have hIoo1 : (1 - t₁) * θ j₁ + t₁ * θ_next j₁ ∈ Ioo (θ j₁) (θ_next j₁) :=
      ⟨by nlinarith [ht₁.1, ht₁.2, hθ_lt j₁], by nlinarith [ht₁.1, ht₁.2, hθ_lt j₁]⟩
    have hIoo2 : (1 - t₂) * θ j₂ + t₂ * θ_next j₂ ∈ Ioo (θ j₂) (θ_next j₂) :=
      ⟨by nlinarith [ht₂.1, ht₂.2, hθ_lt j₂], by nlinarith [ht₂.1, ht₂.2, hθ_lt j₂]⟩
    have hIco1 : (1 - t₁) * θ j₁ + t₁ * θ_next j₁ ∈ Ico a₀ (a₀ + 2 * Real.pi) := by
      refine ⟨le_trans (hθ_Ico j₁).1 hIoo1.1.le, lt_of_lt_of_le hIoo1.2 ?_⟩
      dsimp [θ_next]; split_ifs with h
      · exact (hθ_Ico ⟨j₁.1 + 1, h⟩).2.le
      · exact le_rfl
    have hIco2 : (1 - t₂) * θ j₂ + t₂ * θ_next j₂ ∈ Ico a₀ (a₀ + 2 * Real.pi) := by
      refine ⟨le_trans (hθ_Ico j₂).1 hIoo2.1.le, lt_of_lt_of_le hIoo2.2 ?_⟩
      dsimp [θ_next]; split_ifs with h
      · exact (hθ_Ico ⟨j₂.1 + 1, h⟩).2.le
      · exact le_rfl
    have heq_ang :=
      Circle.exp_injOn_Ico (by linarith : a₀ + 2 * Real.pi - a₀ ≤ 2 * Real.pi) hIco1 hIco2 hce.symm
    obtain ⟨j', _, huniq⟩ := hIco_part _ hIco1
    exact hne ((huniq j₁ (Ioo_subset_Ico_self hIoo1)).trans
      (huniq j₂ (heq_ang ▸ Ioo_subset_Ico_self hIoo2)).symm)
  have harc_Ioo_cover : (⋃ j : Fin k, arc j '' Ioo 0 1) = C₀ \ P := by
    refine Subset.antisymm (iUnion_subset fun j _ ⟨t, ht, htz⟩ ↦ htz ▸ harc_Ioo_mem j ht) ?_
    rintro z ⟨hzC, hzP⟩
    have hu_mem : ∃ α ∈ Ico a₀ (a₀ + 2 * Real.pi), Circle.exp α = e₀ ⟨z, hzC⟩ := by
      let α₀ : ℝ := Complex.arg ((e₀ ⟨z, hzC⟩ : Circle) : ℂ)
      have hα₀_lo : -Real.pi < α₀ := Complex.neg_pi_lt_arg _
      have hα₀_hi : α₀ ≤ Real.pi := Complex.arg_le_pi _
      by_cases ha : a₀ ≤ α₀
      · refine ⟨α₀, ⟨ha, ?_⟩, Circle.exp_arg _⟩
        linarith [(hθ_bounds i₀).1]
      · refine ⟨α₀ + 2 * Real.pi, ⟨?_, by linarith⟩, ?_⟩
        · linarith [(hθ_bounds i₀).2]
        · rw [Circle.exp_add_two_pi]; exact Circle.exp_arg _
    obtain ⟨α, hα_Ico, hα_exp⟩ := hu_mem
    obtain ⟨j, hj_Ico, _⟩ := hIco_part α hα_Ico
    have hα_ne : α ≠ θ j := by
      rintro rfl
      apply hzP
      have h1 : (e₀.symm (Circle.exp (θ j)) : ℂ) = z := by rw [hα_exp, e₀.symm_apply_apply]
      rw [← h1]
      exact (hPcirc_iff _).mpr ⟨j, rfl⟩
    have hα_Ioo : α ∈ Ioo (θ j) (θ_next j) := ⟨lt_of_le_of_ne hj_Ico.1 hα_ne.symm, hj_Ico.2⟩
    let t : ℝ := (α - θ j) / (θ_next j - θ j)
    have hgap : 0 < θ_next j - θ j := sub_pos.mpr (hθ_lt j)
    have ht_Ioo : t ∈ Ioo 0 1 := ⟨div_pos (sub_pos.mpr hα_Ioo.1) hgap,
      (div_lt_one hgap).mpr (by linarith [hα_Ioo.2])⟩
    have ht_ang : (1 - t) * θ j + t * θ_next j = α := by
      dsimp [t]; field_simp [hgap.ne']; ring
    refine mem_iUnion.mpr ⟨j, t, ht_Ioo, ?_⟩
    dsimp [arc]
    rw [ht_ang, hα_exp]
    exact congrArg Subtype.val (e₀.symm_apply_apply ⟨z, hzC⟩)
  have harc_Ioo_uncrit : ∀ (j : Fin k) {t : ℝ}, t ∈ Ioo 0 1 → arc j t ∈ Ω_uncrit :=
    fun j t ht hB ↦ (harc_Ioo_mem j ht).2 (hB_inter_P ⟨hB, harc_mem j t⟩)
  have harc_zero_unique : ∀ {p : ℂ}, p ∈ P →
      ∃! j : Fin k, arc j 0 = p := fun {p} hp ↦ by
    obtain ⟨j, hj⟩ := (hPcirc_iff (e₀ ⟨p, hP_sub hp⟩)).mp (by simpa [P_circ] using hp)
    refine ⟨j, ?_, fun j' hj' ↦ ?_⟩
    · dsimp only
      rw [harc_zero, ← hj]; exact congrArg Subtype.val (e₀.symm_apply_apply ⟨p, hP_sub hp⟩)
    · have hce : Circle.exp (θ j') = Circle.exp (θ j) := by
        have h1 : (e₀.symm (Circle.exp (θ j')) : ℂ) = (e₀.symm (Circle.exp (θ j)) : ℂ) := by
          rw [← harc_zero j', hj', ← hj]
          exact (congrArg Subtype.val (e₀.symm_apply_apply ⟨p, hP_sub hp⟩)).symm
        exact e₀.symm.injective (Subtype.ext h1)
      have heq :=
        Circle.exp_injOn_Ico (by linarith : a₀ + 2 * Real.pi - a₀ ≤ 2 * Real.pi)
          (hθ_Ico j') (hθ_Ico j) hce
      exact θ.injective heq
  have harc_one_unique : ∀ {p : ℂ}, p ∈ P →
      ∃! j : Fin k, arc j 1 = p := fun {p} hp ↦ by
    obtain ⟨j, hj, hj_uniq⟩ := harc_zero_unique hp
    refine ⟨prevIdx j, ?_, fun j' hj' ↦ ?_⟩
    · dsimp only
      rw [harc_one, hnext_prev, ← harc_zero, hj]
    · dsimp only at hj' ⊢
      have hj'_eq : nextIdx j' = j := hj_uniq (nextIdx j') (by
        dsimp only; rw [harc_zero, ← harc_one, hj'])
      rw [← hprev_next j', hj'_eq]
  -- Step 3: Lift every open arc over Ω_uncrit and extend endpoints to P-fibers.
  let F : Fin k → Set ℂ := fun j ↦ g ⁻¹' {arc j (1 / 2)}
  have hF_fin : ∀ j : Fin k, Finite ↥(F j) := fun j ↦ (hg_fin (arc j (1 / 2))).to_subtype
  let EdgeIdx := Σ j : Fin k, ↥(F j)
  have hEdge_fin : Finite EdgeIdx := inferInstance
  have h_lift : ∀ ed : EdgeIdx,
      ∃ σ : ℝ → ℂ, ContinuousOn σ (Ioo 0 1) ∧ σ (1 / 2) = ed.2.1 ∧
        (∀ t ∈ Ioo 0 1, g (σ t) = arc ed.1 t) ∧
        ∀ σ' : ℝ → ℂ, ContinuousOn σ' (Ioo 0 1) → σ' (1 / 2) = ed.2.1 →
          (∀ t ∈ Ioo 0 1, g (σ' t) = arc ed.1 t) → ∀ t ∈ Ioo 0 1, σ' t = σ t := by
    intro ⟨j, w⟩
    exact existsUnique_lift_Ioo_of_isCoveringMapOn hg_cov zero_lt_one (harc_cont j).continuousOn
      (fun t ht ↦ harc_Ioo_uncrit j ht) (by norm_num : (1 / 2 : ℝ) ∈ Ioo 0 1) w.2
  choose σ hσ_cont hσ_mid hσ_proj hσ_uniq using h_lift
  have h_ext : ∀ ed : EdgeIdx,
      ∃ γ : Path (extendFrom (Ioo 0 1) (σ ed) 0) (extendFrom (Ioo 0 1) (σ ed) 1),
        (∀ (t : ℝ) (ht : t ∈ Ioo 0 1), γ ⟨t, Ioo_subset_Icc_self ht⟩ = σ ed t) ∧
        (∀ t : unitInterval, g (γ t) = arc ed.1 t.1) := fun ed ↦
    exists_path_extend_Ioo_of_isProperMap hg_cont hg_prop hg_fin hC₀.isCompact
      (harc_cont ed.1) (fun t _ ↦ harc_mem ed.1 t) (hσ_cont ed) (hσ_proj ed)
  choose edgePath hedge_Ioo hedge_proj using h_ext
  let src (ed : EdgeIdx) : ℂ := extendFrom (Ioo 0 1) (σ ed) 0
  let tgt (ed : EdgeIdx) : ℂ := extendFrom (Ioo 0 1) (σ ed) 1
  have hedge_sub_pre : ∀ ed : EdgeIdx, Set.range (edgePath ed) ⊆ g ⁻¹' C₀ := by
    rintro ed _ ⟨t, rfl⟩; rw [mem_preimage, hedge_proj ed t]; exact harc_mem ed.1 t.1
  have hsrc_mem : ∀ ed : EdgeIdx, src ed ∈ g ⁻¹' P := fun ed ↦ by
    dsimp [src]
    rw [mem_preimage, ← (edgePath ed).source, hedge_proj ed 0]; exact harc_zero_P ed.1
  have htgt_mem : ∀ ed : EdgeIdx, tgt ed ∈ g ⁻¹' P := fun ed ↦ by
    dsimp [tgt]
    rw [mem_preimage, ← (edgePath ed).target, hedge_proj ed 1]; exact harc_one_P ed.1
  have hedge_mid : ∀ ed : EdgeIdx, edgePath ed ⟨1 / 2, by norm_num⟩ = ed.2.1 := fun ed ↦ by
    rw [hedge_Ioo ed (1 / 2) (by norm_num), hσ_mid]
  have h_part : ∀ (z : ℂ) (j : Fin k) {t : ℝ} (ht : t ∈ Ioo 0 1), g z = arc j t →
      ∃! w : ↥(F j), edgePath ⟨j, w⟩ ⟨t, Ioo_subset_Icc_self ht⟩ = z := by
    intro z j t ht hgz
    obtain ⟨σ', hσ'_cont, hσ'_t, hσ'_proj, _⟩ :=
      existsUnique_lift_Ioo_of_isCoveringMapOn hg_cov zero_lt_one (harc_cont j).continuousOn
        (fun s hs ↦ harc_Ioo_uncrit j hs) ht hgz
    let w : ↥(F j) := ⟨σ' (1 / 2), hσ'_proj (1 / 2) (by norm_num)⟩
    have hσ'_eq : ∀ s ∈ Ioo 0 1, σ' s = σ ⟨j, w⟩ s :=
      hσ_uniq ⟨j, w⟩ σ' hσ'_cont rfl hσ'_proj
    refine ⟨w, ?_, fun w' hw' ↦ ?_⟩
    · dsimp only
      rw [hedge_Ioo ⟨j, w⟩ t ht, ← hσ'_eq t ht, hσ'_t]
    · dsimp only at hw'
      rw [hedge_Ioo ⟨j, w'⟩ t ht] at hw'
      have huniq' := existsUnique_lift_Ioo_of_isCoveringMapOn hg_cov zero_lt_one
        (harc_cont j).continuousOn (fun s hs ↦ harc_Ioo_uncrit j hs) ht hgz
      obtain ⟨_, _, _, _, huniq''⟩ := huniq'
      have heq1 := huniq'' (σ ⟨j, w⟩) (hσ_cont ⟨j, w⟩)
        (by rw [← hσ'_eq t ht, hσ'_t]) (hσ_proj ⟨j, w⟩)
      have heq2 := huniq'' (σ ⟨j, w'⟩) (hσ_cont ⟨j, w'⟩) hw' (hσ_proj ⟨j, w'⟩)
      apply Subtype.ext
      calc w'.1 = σ ⟨j, w'⟩ (1 / 2) := (hσ_mid ⟨j, w'⟩).symm
        _ = σ ⟨j, w⟩ (1 / 2) := (heq2 (1 / 2) (by norm_num)).trans (heq1 (1 / 2) (by norm_num)).symm
        _ = w.1 := hσ_mid ⟨j, w⟩
  have hedge_unique_interior : ∀ {ed₁ ed₂ : EdgeIdx} {t₁ t₂ : unitInterval},
      t₁.1 ∈ Ioo 0 1 → edgePath ed₁ t₁ = edgePath ed₂ t₂ → ed₁ = ed₂ ∧ t₁ = t₂ := by
    intro ed₁ ed₂ t₁ t₂ ht₁ heq
    have hg_eq : arc ed₁.1 t₁.1 = arc ed₂.1 t₂.1 := by
      rw [← hedge_proj ed₁ t₁, ← hedge_proj ed₂ t₂, heq]
    have ht₂_notP : g (edgePath ed₂ t₂) ∉ P := by
      rw [← heq, hedge_proj ed₁ t₁]; exact (harc_Ioo_mem ed₁.1 ht₁).2
    have ht₂_Ioo : t₂.1 ∈ Ioo 0 1 := by
      refine ⟨lt_of_le_of_ne t₂.2.1 ?_, lt_of_le_of_ne t₂.2.2 ?_⟩ <;> intro h01
      · apply ht₂_notP; rw [hedge_proj ed₂ t₂, ← h01]; exact harc_zero_P ed₂.1
      · apply ht₂_notP; rw [hedge_proj ed₂ t₂, h01]; exact harc_one_P ed₂.1
    have hj_eq : ed₁.1 = ed₂.1 := by
      by_contra hne
      exact disjoint_left.mp (harc_Ioo_disj hne) ⟨t₁.1, ht₁, rfl⟩ ⟨t₂.1, ht₂_Ioo, hg_eq.symm⟩
    have ht_eq : t₁ = t₂ := by
      apply Subtype.ext
      exact harc_inj ed₁.1 (Ioo_subset_Icc_self ht₁) (Ioo_subset_Icc_self ht₂_Ioo)
        (hg_eq.trans (by rw [hj_eq]))
    subst ht_eq
    obtain ⟨w, _, hw_uniq⟩ := h_part (edgePath ed₁ t₁) ed₁.1 ht₁ (hedge_proj ed₁ t₁)
    rcases ed₁ with ⟨j₁, w₁⟩
    rcases ed₂ with ⟨j₂, w₂⟩
    dsimp at hj_eq
    subst hj_eq
    have hw_eq : w₁ = w₂ := (hw_uniq w₁ rfl).trans (hw_uniq w₂ heq.symm).symm
    subst hw_eq
    exact ⟨rfl, rfl⟩
  -- Step 4: Finiteness of ConnectedComponents ↥(g ⁻¹' C₀).
  let V_set : Set ℂ := g ⁻¹' P
  have hV_fin : V_set.Finite := by
    have hV_eq : V_set = ⋃ p ∈ P, g ⁻¹' {p} := by ext z; simp [V_set]
    rw [hV_eq]
    exact hP_fin.biUnion fun p _ ↦ hg_fin p
  let 𝒞 : Set (Set ℂ) :=
    (fun v ↦ ({v} : Set ℂ)) '' V_set ∪ Set.range (fun ed ↦ Set.range (edgePath ed))
  have h𝒞_fin : 𝒞.Finite := (hV_fin.image _).union (Set.finite_range _)
  have h𝒞_pre : ∀ T ∈ 𝒞, IsPreconnected T := by
    rintro T (⟨v, _, rfl⟩ | ⟨ed, rfl⟩)
    · exact isPreconnected_singleton
    · exact (isConnected_range (edgePath ed).continuous).isPreconnected
  have h𝒞_cover : ⋃₀ 𝒞 = g ⁻¹' C₀ := by
    refine Subset.antisymm ?_ ?_
    · rintro z ⟨T, (⟨v, hv, rfl⟩ | ⟨ed, rfl⟩), hzT⟩
      · rw [mem_singleton_iff.mp hzT]; exact hP_sub hv
      · exact hedge_sub_pre ed hzT
    · intro z hz
      by_cases hzP : g z ∈ P
      · exact mem_sUnion.mpr ⟨{z}, Or.inl ⟨z, hzP, rfl⟩, mem_singleton z⟩
      · have hz_diff : g z ∈ C₀ \ P := ⟨hz, hzP⟩
        rw [← harc_Ioo_cover, mem_iUnion] at hz_diff
        obtain ⟨j, t, ht, hjt⟩ := hz_diff
        obtain ⟨w, hw, _⟩ := h_part z j ht hjt.symm
        exact mem_sUnion.mpr ⟨Set.range (edgePath ⟨j, w⟩), Or.inr ⟨⟨j, w⟩, rfl⟩,
          ⟨⟨t, Ioo_subset_Icc_self ht⟩, hw⟩⟩
  have hcc_img_fin : (connectedComponentIn (g ⁻¹' C₀) '' (g ⁻¹' C₀)).Finite := by
    rw [← h𝒞_cover]
    exact h𝒞_fin.image_connectedComponentIn_sUnion h𝒞_pre Subset.rfl
  have _ : Finite (ConnectedComponents ↥(g ⁻¹' C₀)) := by
    have _ : Finite ↥(connectedComponentIn (g ⁻¹' C₀) '' (g ⁻¹' C₀)) := hcc_img_fin.to_subtype
    let j_inj :
        ConnectedComponents ↥(g ⁻¹' C₀) → ↥(connectedComponentIn (g ⁻¹' C₀) '' (g ⁻¹' C₀)) :=
      fun c ↦ ⟨connectedComponentIn (g ⁻¹' C₀) (Quotient.out c).1, (Quotient.out c).1,
        (Quotient.out c).2, rfl⟩
    have hj_inj : Function.Injective j_inj := by
      intro c₁ c₂ heq
      have h := (ConnectedComponents.coe_eq_coe_iff_connectedComponentIn_eq
        (Quotient.out c₁).2 (Quotient.out c₂).2).2 (congrArg Subtype.val heq)
      exact (Quotient.out_eq' c₁).symm.trans (h.trans (Quotient.out_eq' c₂))
    exact Finite.of_injective j_inj hj_inj
  refine ⟨inferInstance, fun cc ↦ ?_⟩
  -- Step 5: Local degree balance at every vertex v ∈ V_set.
  have hdeg_out : ∀ (v : ℂ) (hv : v ∈ V_set) (j : Fin k), arc j 0 = g v →
      Nat.card ↥{w : ↥(F j) | src ⟨j, w⟩ = v} = Topology.localDegreeAt g v := by
    intro v hv j hj0
    let V_other : Set ℂ := (g ⁻¹' {g v}) \ {v}
    have hV_other_fin : V_other.Finite := (hg_fin (g v)).sdiff
    let N : Set ℂ :=
      if hemp : V_other.Nonempty then
        Metric.ball v ((hV_other_fin.toFinset.inf' (hV_other_fin.toFinset_nonempty.mpr hemp)
          (fun u ↦ dist v u)) / 2)
      else Metric.ball v 1
    have hN_open : IsOpen N := by dsimp [N]; split_ifs <;> exact Metric.isOpen_ball
    have hv_N : v ∈ N := by
      dsimp [N]
      split_ifs with hemp
      · refine Metric.mem_ball_self (half_pos ?_)
        rw [Finset.lt_inf'_iff]
        intro u hu
        exact dist_pos.mpr (fun h ↦ (hV_other_fin.mem_toFinset.mp hu).2 h.symm)
      · exact Metric.mem_ball_self zero_lt_one
    have hN_disj : ∀ u ∈ V_other, u ∉ closure N := by
      intro u hu hcl
      have hemp : V_other.Nonempty := ⟨u, hu⟩
      dsimp [N] at hcl
      simp only [hemp, ↓reduceDIte] at hcl
      have hle := Metric.closure_ball_subset_closedBall hcl
      rw [Metric.mem_closedBall, dist_comm] at hle
      have hinf : hV_other_fin.toFinset.inf' (hV_other_fin.toFinset_nonempty.mpr hemp)
          (fun x ↦ dist v x) ≤ dist v u :=
        Finset.inf'_le _ (hV_other_fin.mem_toFinset.mpr hu)
      have hpos : 0 < dist v u := dist_pos.mpr (fun h ↦ hu.2 h.symm)
      linarith
    obtain ⟨U_v, hUN, hUo, hvU, hU_card⟩ :=
      (Topology.isLocalPowerAt_localDegreeAt (hg_pow v)).exists_ncard_inter_preimage_eq
        (hN_open.mem_nhds hv_N)
    have harc_ne : ∀ t ∈ Ioo (0 : ℝ) 1, arc j t ≠ g v := fun t ht heq ↦ by
      have h0 := harc_inj j (Ioo_subset_Icc_self ht) (left_mem_Icc.mpr zero_le_one)
        (heq.trans hj0.symm)
      linarith [ht.1]
    have harc_tend : Tendsto (arc j) (𝓝[>] (0 : ℝ)) (𝓝[≠] g v) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨?_, ?_⟩
      · rw [← hj0]; exact (harc_cont j).continuousWithinAt
      · filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
        exact harc_ne t ht
    have ht_card : ∀ᶠ t in 𝓝[>] (0 : ℝ),
        (U_v ∩ g ⁻¹' {arc j t}).ncard = Topology.localDegreeAt g v :=
      harc_tend.eventually hU_card
    have hw_ev : ∀ w : ↥(F j), ∀ᶠ t in 𝓝[>] (0 : ℝ),
        src ⟨j, w⟩ = v ↔ edgePath ⟨j, w⟩ (Set.projIcc 0 1 zero_le_one t) ∈ U_v := by
      intro w
      let γw : ℝ → ℂ := fun t ↦ edgePath ⟨j, w⟩ (Set.projIcc 0 1 zero_le_one t)
      have hγ_cont : Continuous γw := (edgePath ⟨j, w⟩).continuous.comp continuous_projIcc
      have hγ0 : γw 0 = src ⟨j, w⟩ := by
        dsimp [γw]
        rw [Set.projIcc_left]
        exact (edgePath ⟨j, w⟩).source
      by_cases hsrc : src ⟨j, w⟩ = v
      · have hmem : γw ⁻¹' U_v ∈ 𝓝 (0 : ℝ) := hUo.preimage hγ_cont |>.mem_nhds (by
          rw [mem_preimage, hγ0, hsrc]; exact hvU)
        filter_upwards [nhdsWithin_le_nhds hmem] with t ht
        exact ⟨fun _ ↦ ht, fun _ ↦ hsrc⟩
      · have hother : src ⟨j, w⟩ ∈ V_other := by
          refine ⟨?_, hsrc⟩
          dsimp [src]
          rw [mem_preimage, mem_singleton_iff, ← (edgePath ⟨j, w⟩).source, hedge_proj ⟨j, w⟩ 0]
          exact hj0
        have hmem : γw ⁻¹' (closure N)ᶜ ∈ 𝓝 (0 : ℝ) :=
          isClosed_closure.isOpen_compl.preimage hγ_cont |>.mem_nhds (by
            rw [mem_preimage, hγ0]; exact hN_disj _ hother)
        filter_upwards [nhdsWithin_le_nhds hmem] with t ht
        exact ⟨fun h ↦ absurd h hsrc, fun hU ↦ absurd (subset_closure (hUN hU)) ht⟩
    have : Finite ↥(F j) := hF_fin j
    have ht_Ioo : ∀ᶠ t in 𝓝[>] (0 : ℝ), t ∈ Ioo (0 : ℝ) 1 := Ioo_mem_nhdsGT zero_lt_one
    have hall : ∀ᶠ t in 𝓝[>] (0 : ℝ),
        t ∈ Ioo (0 : ℝ) 1 ∧ (U_v ∩ g ⁻¹' {arc j t}).ncard = Topology.localDegreeAt g v ∧
          ∀ w : ↥(F j),
            src ⟨j, w⟩ = v ↔ edgePath ⟨j, w⟩ (Set.projIcc 0 1 zero_le_one t) ∈ U_v :=
      ht_Ioo.and (ht_card.and (Filter.eventually_all.mpr hw_ev))
    obtain ⟨t₀, ht₀, hnc₀, hw_t₀⟩ := hall.exists
    have hproj_eq : Set.projIcc 0 1 zero_le_one t₀ = ⟨t₀, Ioo_subset_Icc_self ht₀⟩ :=
      Set.projIcc_of_mem zero_le_one (Ioo_subset_Icc_self ht₀)
    have hto : ∀ w : ↥(F j), src ⟨j, w⟩ = v →
        edgePath ⟨j, w⟩ ⟨t₀, Ioo_subset_Icc_self ht₀⟩ ∈ U_v ∩ g ⁻¹' {arc j t₀} := fun w hw ↦
      ⟨by rw [← hproj_eq]; exact (hw_t₀ w).mp hw, hedge_proj ⟨j, w⟩ ⟨t₀, Ioo_subset_Icc_self ht₀⟩⟩
    let eqv : ↥{w : ↥(F j) | src ⟨j, w⟩ = v} ≃ ↥(U_v ∩ g ⁻¹' {arc j t₀}) :=
      { toFun := fun w ↦ ⟨edgePath ⟨j, w.1⟩ ⟨t₀, Ioo_subset_Icc_self ht₀⟩, hto w.1 w.2⟩
        invFun := fun z ↦
          ⟨(h_part z.1 j ht₀ z.2.2).choose,
            (hw_t₀ _).mpr (by
              rw [hproj_eq, (h_part z.1 j ht₀ z.2.2).choose_spec.1]
              exact z.2.1)⟩
        left_inv := fun w ↦ by
          apply Subtype.ext
          exact ((h_part (edgePath ⟨j, w.1⟩ ⟨t₀, Ioo_subset_Icc_self ht₀⟩) j ht₀
            (hedge_proj ⟨j, w.1⟩ ⟨t₀, Ioo_subset_Icc_self ht₀⟩)).choose_spec.2 w.1 rfl).symm
        right_inv := fun z ↦ by
          apply Subtype.ext
          exact (h_part z.1 j ht₀ z.2.2).choose_spec.1 }
    rw [Nat.card_congr eqv, Nat.card_coe_set_eq]
    exact hnc₀
  have hdeg_in : ∀ (v : ℂ) (hv : v ∈ V_set) (j : Fin k), arc j 1 = g v →
      Nat.card ↥{w : ↥(F j) | tgt ⟨j, w⟩ = v} = Topology.localDegreeAt g v := by
    intro v hv j hj1
    let V_other : Set ℂ := (g ⁻¹' {g v}) \ {v}
    have hV_other_fin : V_other.Finite := (hg_fin (g v)).sdiff
    let N : Set ℂ :=
      if hemp : V_other.Nonempty then
        Metric.ball v ((hV_other_fin.toFinset.inf' (hV_other_fin.toFinset_nonempty.mpr hemp)
          (fun u ↦ dist v u)) / 2)
      else Metric.ball v 1
    have hN_open : IsOpen N := by dsimp [N]; split_ifs <;> exact Metric.isOpen_ball
    have hv_N : v ∈ N := by
      dsimp [N]
      split_ifs with hemp
      · refine Metric.mem_ball_self (half_pos ?_)
        rw [Finset.lt_inf'_iff]
        intro u hu
        exact dist_pos.mpr (fun h ↦ (hV_other_fin.mem_toFinset.mp hu).2 h.symm)
      · exact Metric.mem_ball_self zero_lt_one
    have hN_disj : ∀ u ∈ V_other, u ∉ closure N := by
      intro u hu hcl
      have hemp : V_other.Nonempty := ⟨u, hu⟩
      dsimp [N] at hcl
      simp only [hemp, ↓reduceDIte] at hcl
      have hle := Metric.closure_ball_subset_closedBall hcl
      rw [Metric.mem_closedBall, dist_comm] at hle
      have hinf : hV_other_fin.toFinset.inf' (hV_other_fin.toFinset_nonempty.mpr hemp)
          (fun x ↦ dist v x) ≤ dist v u :=
        Finset.inf'_le _ (hV_other_fin.mem_toFinset.mpr hu)
      have hpos : 0 < dist v u := dist_pos.mpr (fun h ↦ hu.2 h.symm)
      linarith
    obtain ⟨U_v, hUN, hUo, hvU, hU_card⟩ :=
      (Topology.isLocalPowerAt_localDegreeAt (hg_pow v)).exists_ncard_inter_preimage_eq
        (hN_open.mem_nhds hv_N)
    have harc_ne : ∀ t ∈ Ioo (0 : ℝ) 1, arc j t ≠ g v := fun t ht heq ↦ by
      have h1 := harc_inj j (Ioo_subset_Icc_self ht) (right_mem_Icc.mpr zero_le_one)
        (heq.trans hj1.symm)
      linarith [ht.2]
    have harc_tend : Tendsto (arc j) (𝓝[<] (1 : ℝ)) (𝓝[≠] g v) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨?_, ?_⟩
      · rw [← hj1]; exact (harc_cont j).continuousWithinAt
      · filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with t ht
        exact harc_ne t ht
    have ht_card : ∀ᶠ t in 𝓝[<] (1 : ℝ),
        (U_v ∩ g ⁻¹' {arc j t}).ncard = Topology.localDegreeAt g v :=
      harc_tend.eventually hU_card
    have hw_ev : ∀ w : ↥(F j), ∀ᶠ t in 𝓝[<] (1 : ℝ),
        tgt ⟨j, w⟩ = v ↔ edgePath ⟨j, w⟩ (Set.projIcc 0 1 zero_le_one t) ∈ U_v := by
      intro w
      let γw : ℝ → ℂ := fun t ↦ edgePath ⟨j, w⟩ (Set.projIcc 0 1 zero_le_one t)
      have hγ_cont : Continuous γw := (edgePath ⟨j, w⟩).continuous.comp continuous_projIcc
      have hγ1 : γw 1 = tgt ⟨j, w⟩ := by
        dsimp [γw]
        rw [Set.projIcc_right]
        exact (edgePath ⟨j, w⟩).target
      by_cases htgt : tgt ⟨j, w⟩ = v
      · have hmem : γw ⁻¹' U_v ∈ 𝓝 (1 : ℝ) := hUo.preimage hγ_cont |>.mem_nhds (by
          rw [mem_preimage, hγ1, htgt]; exact hvU)
        filter_upwards [nhdsWithin_le_nhds hmem] with t ht
        exact ⟨fun _ ↦ ht, fun _ ↦ htgt⟩
      · have hother : tgt ⟨j, w⟩ ∈ V_other := by
          refine ⟨?_, htgt⟩
          dsimp [tgt]
          rw [mem_preimage, mem_singleton_iff, ← (edgePath ⟨j, w⟩).target, hedge_proj ⟨j, w⟩ 1]
          exact hj1
        have hmem : γw ⁻¹' (closure N)ᶜ ∈ 𝓝 (1 : ℝ) :=
          isClosed_closure.isOpen_compl.preimage hγ_cont |>.mem_nhds (by
            rw [mem_preimage, hγ1]; exact hN_disj _ hother)
        filter_upwards [nhdsWithin_le_nhds hmem] with t ht
        exact ⟨fun h ↦ absurd h htgt, fun hU ↦ absurd (subset_closure (hUN hU)) ht⟩
    have : Finite ↥(F j) := hF_fin j
    have ht_Ioo : ∀ᶠ t in 𝓝[<] (1 : ℝ), t ∈ Ioo (0 : ℝ) 1 := Ioo_mem_nhdsLT zero_lt_one
    have hall : ∀ᶠ t in 𝓝[<] (1 : ℝ),
        t ∈ Ioo (0 : ℝ) 1 ∧ (U_v ∩ g ⁻¹' {arc j t}).ncard = Topology.localDegreeAt g v ∧
          ∀ w : ↥(F j),
            tgt ⟨j, w⟩ = v ↔ edgePath ⟨j, w⟩ (Set.projIcc 0 1 zero_le_one t) ∈ U_v :=
      ht_Ioo.and (ht_card.and (Filter.eventually_all.mpr hw_ev))
    obtain ⟨t₀, ht₀, hnc₀, hw_t₀⟩ := hall.exists
    have hproj_eq : Set.projIcc 0 1 zero_le_one t₀ = ⟨t₀, Ioo_subset_Icc_self ht₀⟩ :=
      Set.projIcc_of_mem zero_le_one (Ioo_subset_Icc_self ht₀)
    have hto : ∀ w : ↥(F j), tgt ⟨j, w⟩ = v →
        edgePath ⟨j, w⟩ ⟨t₀, Ioo_subset_Icc_self ht₀⟩ ∈ U_v ∩ g ⁻¹' {arc j t₀} := fun w hw ↦
      ⟨by rw [← hproj_eq]; exact (hw_t₀ w).mp hw, hedge_proj ⟨j, w⟩ ⟨t₀, Ioo_subset_Icc_self ht₀⟩⟩
    let eqv : ↥{w : ↥(F j) | tgt ⟨j, w⟩ = v} ≃ ↥(U_v ∩ g ⁻¹' {arc j t₀}) :=
      { toFun := fun w ↦ ⟨edgePath ⟨j, w.1⟩ ⟨t₀, Ioo_subset_Icc_self ht₀⟩, hto w.1 w.2⟩
        invFun := fun z ↦
          ⟨(h_part z.1 j ht₀ z.2.2).choose,
            (hw_t₀ _).mpr (by
              rw [hproj_eq, (h_part z.1 j ht₀ z.2.2).choose_spec.1]
              exact z.2.1)⟩
        left_inv := fun w ↦ by
          apply Subtype.ext
          exact ((h_part (edgePath ⟨j, w.1⟩ ⟨t₀, Ioo_subset_Icc_self ht₀⟩) j ht₀
            (hedge_proj ⟨j, w.1⟩ ⟨t₀, Ioo_subset_Icc_self ht₀⟩)).choose_spec.2 w.1 rfl).symm
        right_inv := fun z ↦ by
          apply Subtype.ext
          exact (h_part z.1 j ht₀ z.2.2).choose_spec.1 }
    rw [Nat.card_congr eqv, Nat.card_coe_set_eq]
    exact hnc₀
  -- Step 6: Eulerian trail on each connected component K_cc yields a Circle surjection.
  let K_cc : Set ℂ := Subtype.val '' (ConnectedComponents.mk ⁻¹' {cc})
  obtain ⟨x₀, hx₀⟩ := ConnectedComponents.surjective_coe cc
  have hK_eq : K_cc = connectedComponentIn (g ⁻¹' C₀) x₀.1 := by
    ext z; simp only [K_cc, mem_image, mem_preimage, mem_singleton_iff]
    constructor
    · rintro ⟨x, hcc, rfl⟩
      have heq := (ConnectedComponents.coe_eq_coe_iff_connectedComponentIn_eq x.2 x₀.2).mp
        (hcc.trans hx₀.symm)
      exact heq ▸ mem_connectedComponentIn x.2
    · intro hz
      have hz_pre : z ∈ g ⁻¹' C₀ := connectedComponentIn_subset _ _ hz
      refine ⟨⟨z, hz_pre⟩, ?_, rfl⟩
      rw [← hx₀, ConnectedComponents.coe_eq_coe_iff_connectedComponentIn_eq hz_pre x₀.2]
      exact (connectedComponentIn_eq hz).symm
  have hK_conn : IsConnected K_cc := by
    rw [hK_eq]
    exact ⟨⟨x₀.1, mem_connectedComponentIn x₀.2⟩, isPreconnected_connectedComponentIn⟩
  have hK_sub : K_cc ⊆ g ⁻¹' C₀ := by
    rw [hK_eq]; exact connectedComponentIn_subset _ _
  have hedge_sub_K_of_inter : ∀ ed : EdgeIdx,
      (Set.range (edgePath ed) ∩ K_cc).Nonempty → Set.range (edgePath ed) ⊆ K_cc := by
    rintro ed ⟨y, hy_edge, hy_K⟩
    have hy_conn : K_cc = connectedComponentIn (g ⁻¹' C₀) y := by
      rw [hK_eq] at hy_K ⊢
      exact connectedComponentIn_eq hy_K
    rw [hy_conn]
    exact (isConnected_range (edgePath ed).continuous).isPreconnected.subset_connectedComponentIn
      hy_edge (hedge_sub_pre ed)
  let V_K : Set ℂ := V_set ∩ K_cc
  let E_K : Set EdgeIdx := {ed : EdgeIdx | Set.range (edgePath ed) ⊆ K_cc}
  have hV_K_fin : Finite ↥V_K := (hV_fin.inter_of_left K_cc).to_subtype
  have hE_K_fin : Finite ↥E_K := Subtype.finite
  have : Fintype ↥V_K := Fintype.ofFinite _
  have : Fintype ↥E_K := Fintype.ofFinite _
  have hsrc_K : ∀ ed : ↥E_K, src ed.1 ∈ V_K := fun ed ↦
    ⟨hsrc_mem ed.1, ed.2 ⟨0, (edgePath ed.1).source⟩⟩
  have htgt_K : ∀ ed : ↥E_K, tgt ed.1 ∈ V_K := fun ed ↦
    ⟨htgt_mem ed.1, ed.2 ⟨1, (edgePath ed.1).target⟩⟩
  have hdeg_out_K : ∀ v : ↥V_K, ∃ ed : ↥E_K, src ed.1 = v.1 := by
    intro v
    have hgvP : g v.1 ∈ P := v.2.1
    obtain ⟨j, hj, _⟩ := harc_zero_unique hgvP
    have hpos : 0 < Nat.card ↥{w : ↥(F j) | src ⟨j, w⟩ = v.1} := by
      rw [hdeg_out v.1 v.2.1 j hj]
      exact Topology.localDegreeAt_pos (hg_pow v.1)
    have : Finite ↥(F j) := hF_fin j
    obtain ⟨⟨w, hw⟩⟩ := Nat.card_pos_iff.mp hpos
    have hed_sub : Set.range (edgePath ⟨j, w⟩) ⊆ K_cc :=
      hedge_sub_K_of_inter ⟨j, w⟩
        ⟨v.1, ⟨0, (edgePath ⟨j, w⟩).source.trans hw⟩, v.2.2⟩
    exact ⟨⟨⟨j, w⟩, hed_sub⟩, hw⟩
  have hE_K_ne : Nonempty ↥E_K := by
    by_cases hxV : x₀.1 ∈ V_set
    · obtain ⟨ed, _⟩ := hdeg_out_K ⟨x₀.1, hxV, hK_eq ▸ mem_connectedComponentIn x₀.2⟩
      exact ⟨ed⟩
    · have hx_diff : g x₀.1 ∈ C₀ \ P := ⟨x₀.2, hxV⟩
      rw [← harc_Ioo_cover, mem_iUnion] at hx_diff
      obtain ⟨j, t, ht, hjt⟩ := hx_diff
      obtain ⟨w, hw, _⟩ := h_part x₀.1 j ht hjt.symm
      exact ⟨⟨⟨j, w⟩, hedge_sub_K_of_inter ⟨j, w⟩
        ⟨x₀.1, ⟨⟨t, Ioo_subset_Icc_self ht⟩, hw⟩, hK_eq ▸ mem_connectedComponentIn x₀.2⟩⟩⟩
  let D : Digraph (↥V_K ⊕ ↥E_K) :=
    { Adj := fun a b ↦ match a, b with
        | Sum.inl v, Sum.inr ed => src ed.1 = v.1
        | Sum.inr ed, Sum.inl v => tgt ed.1 = v.1
        | _, _ => False }
  have hD_bal : D.IsBalanced := by
    intro a
    rw [Digraph.inDegree_eq_ncard, Digraph.outDegree_eq_ncard]
    rcases a with v | ed
    · have hgvP : g v.1 ∈ P := v.2.1
      obtain ⟨j₀, hj₀, hj₀_uniq⟩ := harc_zero_unique hgvP
      obtain ⟨j₁, hj₁, hj₁_uniq⟩ := harc_one_unique hgvP
      have hsrc_tr : ∀ {a b : Fin k} (h : a = b) (x : ↥(F a)),
          src ⟨b, h ▸ x⟩ = src ⟨a, x⟩ := by rintro a _ rfl x; rfl
      have htgt_tr : ∀ {a b : Fin k} (h : a = b) (x : ↥(F a)),
          tgt ⟨b, h ▸ x⟩ = tgt ⟨a, x⟩ := by rintro a _ rfl x; rfl
      have hval_tr : ∀ {a b : Fin k} (h : a = b) (x : ↥(F a)),
          (h ▸ x).1 = x.1 := by rintro a _ rfl x; rfl
      have hEdge_eq : ∀ {j₁ j₂ : Fin k} {w₁ : ↥(F j₁)} {w₂ : ↥(F j₂)},
          j₁ = j₂ → w₁.1 = w₂.1 → (⟨j₁, w₁⟩ : EdgeIdx) = ⟨j₂, w₂⟩ := by
        rintro j₁ _ w₁ w₂ rfl hw; exact congrArg (Sigma.mk j₁) (Subtype.ext hw)
      let e_out : ↥(D.outNeighborSet (Sum.inl v)) ≃ ↥{w : ↥(F j₀) | src ⟨j₀, w⟩ = v.1} :=
        { toFun := fun b ↦
            match b with
            | ⟨Sum.inl _, h⟩ => False.elim h
            | ⟨Sum.inr ⟨⟨j', w'⟩, hK'⟩, hadj⟩ =>
              let hj : j' = j₀ := hj₀_uniq j' (by
                have hsrc : src ⟨j', w'⟩ = v.1 := hadj
                have hg : g (src ⟨j', w'⟩) = g v.1 := congrArg g hsrc
                dsimp [src] at hg
                rwa [← (edgePath ⟨j', w'⟩).source, hedge_proj ⟨j', w'⟩ 0] at hg)
              ⟨hj ▸ w', by change src ⟨j₀, hj ▸ w'⟩ = v.1; rw [hsrc_tr]; exact hadj⟩
          invFun := fun w ↦ ⟨Sum.inr ⟨⟨j₀, w.1⟩, hedge_sub_K_of_inter ⟨j₀, w.1⟩
            ⟨v.1, ⟨0, (edgePath ⟨j₀, w.1⟩).source.trans w.2⟩, v.2.2⟩⟩, w.2⟩
          left_inv := fun b ↦ by
            rcases b with ⟨u, hu⟩; cases u with
            | inl _ => exact False.elim hu
            | inr ed =>
              apply Subtype.ext; apply congrArg Sum.inr; apply Subtype.ext
              rcases ed with ⟨⟨j', w'⟩, hK'⟩
              have hj : j' = j₀ := hj₀_uniq j' (by
                have hsrc : src ⟨j', w'⟩ = v.1 := hu
                have hg : g (src ⟨j', w'⟩) = g v.1 := congrArg g hsrc
                dsimp [src] at hg
                rwa [← (edgePath ⟨j', w'⟩).source, hedge_proj ⟨j', w'⟩ 0] at hg)
              dsimp; exact hEdge_eq hj.symm (hval_tr _ w')
          right_inv := fun w ↦ by
            apply Subtype.ext; apply Subtype.ext; dsimp }
      let e_in : ↥(D.inNeighborSet (Sum.inl v)) ≃ ↥{w : ↥(F j₁) | tgt ⟨j₁, w⟩ = v.1} :=
        { toFun := fun b ↦
            match b with
            | ⟨Sum.inl _, h⟩ => False.elim h
            | ⟨Sum.inr ⟨⟨j', w'⟩, hK'⟩, hadj⟩ =>
              let hj : j' = j₁ := hj₁_uniq j' (by
                have htgt : tgt ⟨j', w'⟩ = v.1 := hadj
                have hg : g (tgt ⟨j', w'⟩) = g v.1 := congrArg g htgt
                dsimp [tgt] at hg
                rwa [← (edgePath ⟨j', w'⟩).target, hedge_proj ⟨j', w'⟩ 1] at hg)
              ⟨hj ▸ w', by change tgt ⟨j₁, hj ▸ w'⟩ = v.1; rw [htgt_tr]; exact hadj⟩
          invFun := fun w ↦ ⟨Sum.inr ⟨⟨j₁, w.1⟩, hedge_sub_K_of_inter ⟨j₁, w.1⟩
            ⟨v.1, ⟨1, (edgePath ⟨j₁, w.1⟩).target.trans w.2⟩, v.2.2⟩⟩, w.2⟩
          left_inv := fun b ↦ by
            rcases b with ⟨u, hu⟩; cases u with
            | inl _ => exact False.elim hu
            | inr ed =>
              apply Subtype.ext; apply congrArg Sum.inr; apply Subtype.ext
              rcases ed with ⟨⟨j', w'⟩, hK'⟩
              have hj : j' = j₁ := hj₁_uniq j' (by
                have htgt : tgt ⟨j', w'⟩ = v.1 := hu
                have hg : g (tgt ⟨j', w'⟩) = g v.1 := congrArg g htgt
                dsimp [tgt] at hg
                rwa [← (edgePath ⟨j', w'⟩).target, hedge_proj ⟨j', w'⟩ 1] at hg)
              dsimp; exact hEdge_eq hj.symm (hval_tr _ w')
          right_inv := fun w ↦ by
            apply Subtype.ext; apply Subtype.ext; dsimp }
      rw [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq,
        Nat.card_congr e_in, Nat.card_congr e_out,
        hdeg_in v.1 v.2.1 j₁ hj₁, hdeg_out v.1 v.2.1 j₀ hj₀]
    · have hin_eq : D.inNeighborSet (Sum.inr ed) = {Sum.inl ⟨src ed.1, hsrc_K ed⟩} := by
        ext u; rcases u with v | ed'
        · constructor
          · intro h; exact congrArg Sum.inl (Subtype.ext (h.symm : v.1 = src ed.1))
          · intro h; exact (Subtype.ext_iff.mp (Sum.inl.inj h)).symm
        · exact ⟨False.elim, fun h ↦ by cases h⟩
      have hout_eq : D.outNeighborSet (Sum.inr ed) = {Sum.inl ⟨tgt ed.1, htgt_K ed⟩} := by
        ext u; rcases u with v | ed'
        · constructor
          · intro h; exact congrArg Sum.inl (Subtype.ext (h.symm : v.1 = tgt ed.1))
          · intro h; exact (Subtype.ext_iff.mp (Sum.inl.inj h)).symm
        · exact ⟨False.elim, fun h ↦ by cases h⟩
      rw [hin_eq, hout_eq, Set.ncard_singleton, Set.ncard_singleton]
  obtain ⟨ed₀⟩ := hE_K_ne
  have hD_reach : ∀ u : ↥V_K ⊕ ↥E_K,
      D.IsActive u → D.toSimpleGraphInclusive.Reachable (Sum.inr ed₀) u := by
    let Comp : Set (↥V_K ⊕ ↥E_K) := {u | D.toSimpleGraphInclusive.Reachable (Sum.inr ed₀) u}
    suffices hfull : ∀ u : ↥V_K ⊕ ↥E_K, u ∈ Comp from fun u _ ↦ hfull u
    by_contra hnot
    push Not at hnot
    obtain ⟨u_out, hu_out⟩ := hnot
    let A : Set ℂ := ⋃ (ed : ↥E_K) (_ : Sum.inr ed ∈ Comp), Set.range (edgePath ed.1)
    let B : Set ℂ := ⋃ (ed : ↥E_K) (_ : Sum.inr ed ∉ Comp), Set.range (edgePath ed.1)
    have hA_eq : A = ⋃ ed ∈ Finset.univ.filter (fun ed : ↥E_K ↦ Sum.inr ed ∈ Comp),
        Set.range (edgePath ed.1) := by
      ext z; simp [A]
    have hB_eq : B = ⋃ ed ∈ Finset.univ.filter (fun ed : ↥E_K ↦ Sum.inr ed ∉ Comp),
        Set.range (edgePath ed.1) := by
      ext z; simp [B]
    have hA_closed : IsClosed A := by
      rw [hA_eq]
      exact isClosed_biUnion_finset fun ed _ ↦
        (isCompact_range (edgePath ed.1).continuous).isClosed
    have hB_closed : IsClosed B := by
      rw [hB_eq]
      exact isClosed_biUnion_finset fun ed _ ↦
        (isCompact_range (edgePath ed.1).continuous).isClosed
    have hA_ne : A.Nonempty :=
      ⟨edgePath ed₀.1 0, mem_iUnion₂.mpr ⟨ed₀, SimpleGraph.Reachable.refl _, 0, rfl⟩⟩
    have hB_ne : B.Nonempty := by
      cases u_out with
      | inr ed_out =>
        exact ⟨edgePath ed_out.1 0, mem_iUnion₂.mpr ⟨ed_out, hu_out, 0, rfl⟩⟩
      | inl v_out =>
        obtain ⟨ed_out, hed_src⟩ := hdeg_out_K v_out
        have hed_not : Sum.inr ed_out ∉ Comp := fun hed_in ↦ hu_out <| by
          refine hed_in.trans (SimpleGraph.Adj.reachable ?_)
          exact ⟨by simp, Or.inr hed_src⟩
        exact ⟨edgePath ed_out.1 0, mem_iUnion₂.mpr ⟨ed_out, hed_not, 0, rfl⟩⟩
    have hAB_eq : K_cc = A ∪ B := by
      refine Subset.antisymm (fun z hz ↦ ?_) (union_subset
        (iUnion₂_subset fun ed _ ↦ ed.2) (iUnion₂_subset fun ed _ ↦ ed.2))
      have hz_edge : ∃ ed : ↥E_K, z ∈ Set.range (edgePath ed.1) := by
        by_cases hzV : z ∈ V_set
        · obtain ⟨ed, hed⟩ := hdeg_out_K ⟨z, hzV, hz⟩
          exact ⟨ed, ⟨0, (edgePath ed.1).source.trans hed⟩⟩
        · have hz_diff : g z ∈ C₀ \ P := ⟨hK_sub hz, hzV⟩
          rw [← harc_Ioo_cover, mem_iUnion] at hz_diff
          obtain ⟨j, t, ht, hjt⟩ := hz_diff
          obtain ⟨w, hw, _⟩ := h_part z j ht hjt.symm
          exact ⟨⟨⟨j, w⟩, hedge_sub_K_of_inter ⟨j, w⟩
            ⟨z, ⟨⟨t, Ioo_subset_Icc_self ht⟩, hw⟩, hz⟩⟩,
            ⟨⟨t, Ioo_subset_Icc_self ht⟩, hw⟩⟩
      obtain ⟨ed, hed⟩ := hz_edge
      by_cases hed_in : Sum.inr ed ∈ Comp
      · exact Or.inl (mem_iUnion₂.mpr ⟨ed, hed_in, hed⟩)
      · exact Or.inr (mem_iUnion₂.mpr ⟨ed, hed_in, hed⟩)
    have hAB_disj : Disjoint A B := by
      rw [disjoint_left]
      intro z hzA hzB
      obtain ⟨ed₁, hed₁_in, ⟨t₁, ht₁⟩⟩ := mem_iUnion₂.mp hzA
      obtain ⟨ed₂, hed₂_out, ⟨t₂, ht₂⟩⟩ := mem_iUnion₂.mp hzB
      by_cases ht₁_Ioo : t₁.1 ∈ Ioo (0 : ℝ) 1
      · obtain ⟨hed_eq, _⟩ := hedge_unique_interior ht₁_Ioo (ht₁.trans ht₂.symm)
        have hed_sub : ed₁ = ed₂ := Subtype.ext hed_eq
        exact hed₂_out (hed_sub ▸ hed₁_in)
      · have hz_end₁ : z = src ed₁.1 ∨ z = tgt ed₁.1 := by
          rcases eq_or_lt_of_le t₁.2.1 with h0 | h0
          · left; have ht0 : t₁ = 0 := Subtype.ext h0.symm
            rw [← ht₁, ht0]; exact (edgePath ed₁.1).source
          · right
            have h1 : t₁.1 = 1 := le_antisymm t₁.2.2 (not_lt.mp fun hlt ↦ ht₁_Ioo ⟨h0, hlt⟩)
            have ht1 : t₁ = 1 := Subtype.ext h1
            rw [← ht₁, ht1]; exact (edgePath ed₁.1).target
        have hzP : g z ∈ P := by
          rcases hz_end₁ with rfl | rfl <;> [exact hsrc_mem ed₁.1; exact htgt_mem ed₁.1]
        have ht₂_not : t₂.1 ∉ Ioo (0 : ℝ) 1 := fun ht₂_Ioo ↦ by
          apply (harc_Ioo_mem ed₂.1.1 ht₂_Ioo).2
          rw [← hedge_proj ed₂.1 t₂, ht₂]; exact hzP
        have hz_end₂ : z = src ed₂.1 ∨ z = tgt ed₂.1 := by
          rcases eq_or_lt_of_le t₂.2.1 with h0 | h0
          · left; have ht0 : t₂ = 0 := Subtype.ext h0.symm
            rw [← ht₂, ht0]; exact (edgePath ed₂.1).source
          · right
            have h1 : t₂.1 = 1 := le_antisymm t₂.2.2 (not_lt.mp fun hlt ↦ ht₂_not ⟨h0, hlt⟩)
            have ht1 : t₂ = 1 := Subtype.ext h1
            rw [← ht₂, ht1]; exact (edgePath ed₂.1).target
        have hz_V : z ∈ V_K := ⟨hzP, ed₁.2 ⟨t₁, ht₁⟩⟩
        have hz_comp : Sum.inl ⟨z, hz_V⟩ ∈ Comp := by
          refine hed₁_in.trans (SimpleGraph.Adj.reachable ⟨by simp, ?_⟩)
          rcases hz_end₁ with h | h
          · exact Or.inr h.symm
          · exact Or.inl h.symm
        apply hed₂_out
        refine hz_comp.trans (SimpleGraph.Adj.reachable ⟨by simp, ?_⟩)
        rcases hz_end₂ with h | h
        · exact Or.inl h.symm
        · exact Or.inr h.symm
    have hK_sep := hK_conn.isPreconnected (Aᶜ) (Bᶜ) hA_closed.isOpen_compl hB_closed.isOpen_compl
      (fun z hz ↦ by
        rw [mem_union, mem_compl_iff, mem_compl_iff]
        by_contra hnot; push Not at hnot
        exact disjoint_left.mp hAB_disj hnot.1 hnot.2)
      (by
        obtain ⟨b, hb⟩ := hB_ne
        exact ⟨b, hAB_eq ▸ Or.inr hb, fun hbA ↦ disjoint_left.mp hAB_disj hbA hb⟩)
      (by
        obtain ⟨a, ha⟩ := hA_ne
        exact ⟨a, hAB_eq ▸ Or.inl ha, fun haB ↦ disjoint_left.mp hAB_disj ha haB⟩)
    obtain ⟨y, hyK, hyAc, hyBc⟩ := hK_sep
    rw [hAB_eq] at hyK
    exact hyK.elim hyAc hyBc
  obtain ⟨p, hp⟩ := (Digraph.exists_closed_isEulerianTrail_iff D (Sum.inr ed₀)).mpr
    ⟨hD_bal, hD_reach⟩
  let pt : (↥V_K ⊕ ↥E_K) → ℂ := fun a ↦ match a with
    | Sum.inl v => v.1
    | Sum.inr ed => edgePath ed.1 ⟨1 / 2, by norm_num⟩
  let arrowPath : ∀ {x y : ↥V_K ⊕ ↥E_K}, D.AdjHom x y → Path (pt x) (pt y)
    | Sum.inl _, Sum.inl _, e => False.elim e.down
    | Sum.inl v, Sum.inr ed, e =>
      { toFun := fun t ↦ edgePath ed.1 ⟨(1 / 2 : ℝ) * t.1, by
          constructor <;> nlinarith [t.2.1, t.2.2]⟩
        continuous_toFun := (edgePath ed.1).continuous.comp
          ((continuous_const.mul continuous_subtype_val).subtype_mk
            (fun t ↦ by simp only [Pi.mul_apply]; constructor <;> nlinarith [t.2.1, t.2.2]))
        source' := by
          have h0 : (⟨(1 / 2 : ℝ) * (0 : unitInterval).1, by
              constructor <;> norm_num⟩ : unitInterval) = 0 := Subtype.ext (by simp)
          rw [h0, (edgePath ed.1).source]; exact e.down
        target' := by
          have h1 : (⟨(1 / 2 : ℝ) * (1 : unitInterval).1, by
              constructor <;> norm_num⟩ : unitInterval) = ⟨1 / 2, by norm_num⟩ :=
            Subtype.ext (by simp)
          rw [h1] }
    | Sum.inr ed, Sum.inl v, e =>
      { toFun := fun t ↦ edgePath ed.1 ⟨(1 / 2 : ℝ) + (1 / 2 : ℝ) * t.1, by
          constructor <;> nlinarith [t.2.1, t.2.2]⟩
        continuous_toFun := (edgePath ed.1).continuous.comp
          ((continuous_const.add
            (continuous_const.mul continuous_subtype_val)).subtype_mk
            (fun t ↦ by
              simp only [Pi.add_apply, Pi.mul_apply]
              constructor <;> nlinarith [t.2.1, t.2.2]))
        source' := by
          have h0 : (⟨(1 / 2 : ℝ) + (1 / 2 : ℝ) * (0 : unitInterval).1, by
              constructor <;> norm_num⟩ : unitInterval) = ⟨1 / 2, by norm_num⟩ :=
            Subtype.ext (by simp)
          rw [h0]
        target' := by
          have h1 : (⟨(1 / 2 : ℝ) + (1 / 2 : ℝ) * (1 : unitInterval).1, by
              constructor <;> norm_num⟩ : unitInterval) = 1 :=
            Subtype.ext (by simp; norm_num)
          rw [h1, (edgePath ed.1).target]; exact e.down }
    | Sum.inr _, Sum.inr _, e => False.elim e.down
  have harrow_sub : ∀ {x y : ↥V_K ⊕ ↥E_K} (e : D.AdjHom x y),
      Set.range (arrowPath e) ⊆ K_cc := by
    intro x y e z hz
    rcases x with v | ed <;> rcases y with v' | ed'
    · exact False.elim e.down
    · obtain ⟨t, rfl⟩ := hz; exact ed'.2 ⟨_, rfl⟩
    · obtain ⟨t, rfl⟩ := hz; exact ed.2 ⟨_, rfl⟩
    · exact False.elim e.down
  let q : Path (pt (Sum.inr ed₀)) (pt (Sum.inr ed₀)) := walkToPath pt arrowPath p
  refine ⟨q.toCircle, q.toCircle.continuous, ?_⟩
  have hrange_circ : Set.range q.toCircle = Set.range q := by
    ext z; constructor
    · rintro ⟨c, rfl⟩
      obtain ⟨t, rfl⟩ := TauCeti.unitToCircle_surjective c
      rw [q.toCircle_unitToCircle]
      exact ⟨t, rfl⟩
    · rintro ⟨t, rfl⟩
      exact ⟨TauCeti.unitToCircle t, q.toCircle_unitToCircle t⟩
  rw [hrange_circ]
  refine Subset.antisymm
    (range_walkToPath_subset pt arrowPath harrow_sub p (ed₀.2 ⟨⟨1 / 2, by norm_num⟩, rfl⟩))
    (fun z hz ↦ ?_)
  have hz_edge : ∃ ed : ↥E_K, z ∈ Set.range (edgePath ed.1) := by
    by_cases hzV : z ∈ V_set
    · obtain ⟨ed, hed⟩ := hdeg_out_K ⟨z, hzV, hz⟩
      exact ⟨ed, ⟨0, (edgePath ed.1).source.trans hed⟩⟩
    · have hz_diff : g z ∈ C₀ \ P := ⟨hK_sub hz, hzV⟩
      rw [← harc_Ioo_cover, mem_iUnion] at hz_diff
      obtain ⟨j, t, ht, hjt⟩ := hz_diff
      obtain ⟨w, hw, _⟩ := h_part z j ht hjt.symm
      exact ⟨⟨⟨j, w⟩, hedge_sub_K_of_inter ⟨j, w⟩
        ⟨z, ⟨⟨t, Ioo_subset_Icc_self ht⟩, hw⟩, hz⟩⟩, ⟨⟨t, Ioo_subset_Icc_self ht⟩, hw⟩⟩
  obtain ⟨ed, s, rfl⟩ := hz_edge
  by_cases hs : s.1 ≤ (1 / 2 : ℝ)
  · let a : Σ x y, D.AdjHom x y :=
      ⟨Sum.inl ⟨src ed.1, hsrc_K ed⟩, Sum.inr ed, ⟨rfl⟩⟩
    refine range_edge_subset_walkToPath pt arrowPath p a.2.2 (hp.mem_arrows a) ?_
    refine ⟨⟨2 * s.1, by constructor <;> linarith [s.2.1]⟩, ?_⟩
    dsimp [a, arrowPath]
    apply congrArg (edgePath ed.1)
    apply Subtype.ext
    dsimp; ring
  · have hs_gt : (1 / 2 : ℝ) < s.1 := not_le.mp hs
    let a : Σ x y, D.AdjHom x y :=
      ⟨Sum.inr ed, Sum.inl ⟨tgt ed.1, htgt_K ed⟩, ⟨rfl⟩⟩
    refine range_edge_subset_walkToPath pt arrowPath p a.2.2 (hp.mem_arrows a) ?_
    refine ⟨⟨2 * s.1 - 1, by constructor <;> linarith [s.2.2]⟩, ?_⟩
    dsimp [a, arrowPath]
    apply congrArg (edgePath ed.1)
    apply Subtype.ext
    dsimp; ring

/-! ### 4. Application to Equipotentials $E_{K,\theta,c}(t)$ (Lemma 4.4 (b)) -/

/-- **Lemma 4.4 (b, part 1)** (`\label{lem:euprops}`): For every $t > 0$,
$E_{K,\theta,c}(t)$ has finitely many connected components, each the continuous image of
`Circle`. -/
theorem finite_connectedComponents_and_circle_surj_equipotentialSet
    {K : ℝ} (hK : 1 < K) (θ : ℝ) (c : ℂ) {t : ℝ} (ht : 0 < t) :
    ∃ (_ : Finite (ConnectedComponents ↥(equipotentialSet K θ c t))),
      ∀ cc : ConnectedComponents ↥(equipotentialSet K θ c t),
        ∃ γ : Circle → ℂ, Continuous γ ∧
          Set.range γ = Subtype.val '' (ConnectedComponents.mk ⁻¹' {cc}) := by
  obtain ⟨T, _, hT_jordan⟩ := exists_isJordanCurve_equipotentialSet hK θ c
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (T / t) (by norm_num : (1 : ℝ) < 2)
  have h2nt_gt_T : T < (2 : ℝ) ^ n * t := by
    have := (div_lt_iff₀ ht).mp hn
    linarith
  have hC₀ : IsJordanCurve (equipotentialSet K θ c ((2 : ℝ) ^ n * t)) :=
    hT_jordan _ h2nt_gt_T
  let g : ℂ → ℂ := (qrQuad K θ c)^[n]
  have hg_cont : Continuous g := (continuous_qrQuad K θ c).iterate n
  have hg_prop : IsProperMap g := by
    rw [isProperMap_iff_isCompact_preimage]
    refine ⟨hg_cont, fun K₀ hK₀ ↦ ?_⟩
    have hcomp_sph : IsCompact (onePointQrQuadIterate K θ c n ⁻¹' (OnePoint.some '' K₀)) :=
      (isProperMap_onePointQrQuadIterate hK θ c n).isCompact_preimage
        (hK₀.image OnePoint.continuous_coe)
    have hpre_eq : OnePoint.some '' (g ⁻¹' K₀) =
        onePointQrQuadIterate K θ c n ⁻¹' (OnePoint.some '' K₀) := by
      ext x; induction x using OnePoint.rec <;> simp [g]
    rw [← hpre_eq] at hcomp_sph
    exact OnePoint.isOpenEmbedding_coe.isInducing.isCompact_iff.mpr hcomp_sph
  have hg_open : IsOpenMap g := isOpenMap_iterate_qrQuad hK θ c n
  have hg_pow : ∀ z : ℂ, ∃ e : ℕ, TauCeti.IsLocalPowerAt g z e := by
    intro z
    have hne : ¬ EventuallyConst g (𝓝 z) := by
      intro hconst
      obtain ⟨w, hw⟩ := hconst.eventuallyEq_const
      obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.mp hw
      have hopen_im : IsOpen (g '' Metric.ball z r) := hg_open _ Metric.isOpen_ball
      have him_sub : g '' Metric.ball z r = {w} := by
        refine Subset.antisymm (by rintro _ ⟨u, hu, rfl⟩; exact hball hu) ?_
        rw [singleton_subset_iff]
        exact ⟨z, Metric.mem_ball_self hr, hball (Metric.mem_ball_self hr)⟩
      rw [him_sub] at hopen_im
      obtain ⟨ε, hε, hε_sub⟩ := Metric.isOpen_iff.mp hopen_im w rfl
      have hpt : w + ((ε / 2 : ℝ) : ℂ) ∈ Metric.ball w ε := by
        rw [Metric.mem_ball, dist_self_add_left, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos (half_pos hε)]
        exact half_lt_self hε
      have heq_w : w + ((ε / 2 : ℝ) : ℂ) = w := hε_sub hpt
      have hzero : ((ε / 2 : ℝ) : ℂ) = 0 := by linear_combination heq_w
      have hε0 : ε / 2 = 0 := Complex.ofReal_eq_zero.mp hzero
      linarith
    obtain ⟨e, _, he⟩ := isLocalPowerAt_of_isKQuasiregularOn_nonconst isOpen_univ
      (isKQuasiregularOn_iterate_qrQuad hK θ c n) trivial hne
    exact ⟨e, he⟩
  have hg_crit : {z : ℂ | 1 < Topology.localDegreeAt g z}.Finite := by
    let S : Set ℂ := ⋃ (j ∈ Finset.range n), ((qrQuad K θ c)^[j]) ⁻¹' {0}
    have hS_fin : S.Finite := (Finset.finite_toSet _).biUnion fun j _ ↦
      preimage_iterate_qrQuad_finite hK θ c j 0
    refine hS_fin.subset fun z hz ↦ ?_
    change 1 < Topology.localDegreeAt g z at hz
    simp only [S, mem_iUnion, Finset.mem_range, mem_preimage, mem_singleton_iff, exists_prop]
    by_contra hno0; push Not at hno0
    have hpow1 : TauCeti.IsLocalPowerAt g z 1 :=
      (isLocalPowerAt_iterate_qrQuad hK θ c n z).1 hno0
    rw [Topology.localDegreeAt_eq_of_isLocalPowerAt hpow1] at hz
    omega
  have hpre := preimage_iterate_equipotentialSet hK θ c n t
  change g ⁻¹' equipotentialSet K θ c ((2 : ℝ) ^ n * t) = equipotentialSet K θ c t at hpre
  rw [← hpre]
  exact finite_connectedComponents_and_circle_surj_of_isJordanCurve_preimage
    hg_cont hg_prop hg_pow hg_crit hC₀

/-- **Lemma 4.4 (b)** (`\label{lem:euprops}`): For every $t > 0$, $E_{K,\theta,c}(t)$ is a
finite collection of closed curves and $U_{K,\theta,c}(t)$ is an open connected neighborhood of
infinity. -/
theorem lemma_euprops_b {K : ℝ} (hK : 1 < K) (θ : ℝ) (c : ℂ) {t : ℝ} (ht : 0 < t) :
    (∃ (_ : Finite (ConnectedComponents ↥(equipotentialSet K θ c t))),
      ∀ cc : ConnectedComponents ↥(equipotentialSet K θ c t),
        ∃ γ : Circle → ℂ, Continuous γ ∧
          Set.range γ = Subtype.val '' (ConnectedComponents.mk ⁻¹' {cc})) ∧
    IsOpen (superlevelSet K θ c t) ∧
    IsConnected (superlevelSet K θ c t) ∧
    superlevelSet K θ c t ∈ Bornology.cobounded ℂ :=
  ⟨finite_connectedComponents_and_circle_surj_equipotentialSet hK θ c ht,
    isOpen_superlevelSet hK θ c t,
    isConnected_superlevelSet hK θ c ht,
    superlevelSet_mem_cobounded hK θ c t⟩

end Papers.arxiv_2408_11256
