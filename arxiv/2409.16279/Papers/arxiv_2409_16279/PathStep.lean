module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Prosenjit Bose, Jean-Lou De Carufel, Anil
   Maheshwari, Karthik Murali, "On 1-Planar Graphs with Bounded Cop-Number", arXiv:2409.16279,
   https://arxiv.org/abs/2409.16279, DOI: https://doi.org/10.1016/j.tcs.2025.115160. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_16279.Configurations
public import Papers.arxiv_2409_16279.Defs
public import Papers.arxiv_2409_16279.PlanarSeparation
public import Papers.arxiv_2409_16279.ShortestPathGuard
public import Papers.arxiv_2409_16279.Territory

/-!
# $\mathbb{P}$-Configuration Transitions and Unified Single-Neighbor Step

Formalisation of the $\mathbb{P}$-configuration inductive step and the unified single-neighbor
transition for Prosenjit Bose, Jean-Lou De Carufel, Anil Maheshwari, and Karthik Murali,
*On 1-Planar Graphs with Bounded Cop-Number* (`arXiv:2409.16279`), proved under standard Lean
axioms on `SimpleGraph`, `PlanarizedOnePlane`, `CycleDecomp`, and `Digraph.CopCapturesFrom`.

## Source correspondence

- Boundary-edge coverage in augmented robber territories (`main.tex` lines 457–461, 536–539):
  `mem_augmented_edges_of_adj_from_R`, `graphOfEdges_augmented_adj_iff`.
- Unified single-neighbor step covering Section 4.1 Case 1 (Subcases 1.1 and 1.2 and invariant
  preservation claim, `main.tex` lines 432–475) and Section 4.2 Case 1 (`main.tex` lines 536–539):
  `single_neighbor_step`.
- First/last boundary-neighbor path decomposition and Section 4.1 Case 2 (Subcases 2.1–2.3,
  disjoint cycle construction claim, lockstep tertiary cop claim, and invariant preservation
  claim, `main.tex` lines 478–530):
  `exists_first_last_subpath`, `claim_P1_P2_vertex_disjoint`,
  `claim_lockstep_tertiary_cop_path_case`, `path_case2_step`, `path_config_step`.
-/

public section

namespace Papers.arxiv_2409_16279

open Function Set SimpleGraph

universe u

/-! ### 1. Master Boundary-Edge Lemma and Shared Guarding Helpers -/

section BoundaryHelpers

variable {V : Type u} {G : SimpleGraph V}

/-- Every kite edge incident to a vertex `r_prev` of the robber territory belongs to the robber
territory augmented by boundary original-vertex edges over `A` and crossed-edge pairs over `B`
whenever `(Sum.inl '' A) ∪ (Sum.inr '' B)` covers all interface vertices adjacent to the robber
territory. -/
theorem mem_augmented_edges_of_adj_from_R (P : PlanarizedOnePlane G) {J : Set (V ⊕ P.C)}
    {r_ref : V} (hr_not : .inl r_ref ∉ J) {A : Set V} {B : Set P.C}
    (hcover : ∀ x ∈ J, HasNeighborInRobber P J r_ref x → x ∈ (Sum.inl '' A) ∪ (Sum.inr '' B))
    {r_prev r : V} (hr_prev : r_prev ∈ robberTerritoryVerts P J r_ref)
    {g : KiteEdge P} (hg : g.edgePair = s(r_prev, r)) :
    g ∈ robberTerritoryEdges P J r_ref ∪ (⋃ a ∈ A, adjEdgesOrig P J r_ref a) ∪
      (⋃ d ∈ B, {KiteEdge.crossedOne d, KiteEdge.crossedTwo d}) := by
  by_cases hdisj : Disjoint g.traceVerts J
  · have hr : r ∈ robberTerritoryVerts P J r_ref :=
      mem_robberTerritoryVerts_of_adj P hr_prev ⟨g, hdisj, hg⟩
    refine Or.inl (Or.inl ⟨hdisj, ?_⟩)
    rcases Sym2.eq_iff.mp hg with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ⟨h1.symm ▸ hr_prev, h2.symm ▸ hr⟩
    · exact ⟨h1.symm ▸ hr, h2.symm ▸ hr_prev⟩
  · have hne : (g.traceVerts ∩ J).Nonempty := Set.not_disjoint_iff_nonempty_inter.mp hdisj
    have hr_prev_not : .inl r_prev ∉ J :=
      robberTerritoryVerts_disjoint_H P hr_not r_prev hr_prev
    by_cases hdummy : ∃ d : P.C, .inr d ∈ g.traceVerts ∩ J
    · obtain ⟨d, hd_tr, hdJ⟩ := hdummy
      have hcross : g.crossing? = some d := (g.mem_traceVerts_inr_iff d).mp hd_tr
      have hadj_d : P.pGraph.Adj (.inr d) (.inl r_prev) := by
        rcases Sym2.eq_iff.mp hg with ⟨h1, _⟩ | ⟨_, h2⟩
        · exact h1 ▸ g.dummy_adj_fst hcross
        · exact h2 ▸ g.dummy_adj_snd hcross
      have hdB : d ∈ B := by
        rcases hcover (.inr d) hdJ ⟨hdJ, r_prev, hr_prev, hadj_d⟩ with
          ⟨_, _, ha⟩ | ⟨_, hd'B, hd'eq⟩
        · cases ha
        · exact Sum.inr.inj hd'eq ▸ hd'B
      refine Or.inr (Set.mem_biUnion hdB ?_)
      cases g with
      | uncrossed => simp at hcross
      | crossedOne _ => exact (Option.some.inj hcross) ▸ Set.mem_insert _ _
      | crossedTwo _ =>
        exact (Option.some.inj hcross) ▸ Set.mem_insert_of_mem _ (Set.mem_singleton _)
    · push Not at hdummy
      have hall : ∀ y ∈ g.traceVerts ∩ J, y = .inl r := by
        rintro (w | d) ⟨hy_tr, hyJ⟩
        · have hw := (g.mem_traceVerts_inl_iff w).mp hy_tr
          have hw' : w = r_prev ∨ w = r := by
            rcases Sym2.eq_iff.mp hg with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            exacts [hw, hw.symm]
          exact hw'.elim (fun h ↦ (hr_prev_not (h ▸ hyJ)).elim) (congrArg Sum.inl)
        · exact (hdummy d ⟨hy_tr, hyJ⟩).elim
      obtain ⟨y₀, hy₀⟩ := hne
      have hr_mem : .inl r ∈ g.traceVerts ∩ J := hall y₀ hy₀ ▸ hy₀
      have hinter : g.traceVerts ∩ J = {.inl r} :=
        Set.ext fun y ↦ ⟨hall y, fun hy ↦ hy ▸ hr_mem⟩
      have hep : (g.fst = r ∧ g.snd ∈ robberTerritoryVerts P J r_ref) ∨
          (g.snd = r ∧ g.fst ∈ robberTerritoryVerts P J r_ref) := by
        rcases Sym2.eq_iff.mp hg with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        exacts [Or.inr ⟨rfl, hr_prev⟩, Or.inl ⟨rfl, hr_prev⟩]
      have hg_adj : g ∈ adjEdgesOrig P J r_ref r := ⟨hep, hinter⟩
      have hrA : r ∈ A := by
        rcases hcover (.inl r) hr_mem.2 ⟨hr_mem.2, g, hg_adj⟩ with ⟨_, haA, haeq⟩ | ⟨_, _, h⟩
        · exact Sum.inl.inj haeq ▸ haA
        · cases h
      exact Or.inl (Or.inr (Set.mem_biUnion hrA hg_adj))

/-- Adjacency from a robber-territory vertex in the boundary-augmented subgraph coincides with
adjacency in `G`. -/
theorem graphOfEdges_augmented_adj_iff (P : PlanarizedOnePlane G) {J : Set (V ⊕ P.C)}
    {r_ref : V} (hr_not : .inl r_ref ∉ J) {A : Set V} {B : Set P.C}
    (hcover : ∀ x ∈ J, HasNeighborInRobber P J r_ref x → x ∈ (Sum.inl '' A) ∪ (Sum.inr '' B))
    {r_prev r : V} (hr_prev : r_prev ∈ robberTerritoryVerts P J r_ref) :
    (graphOfEdges P
      (robberTerritoryEdges P J r_ref ∪ (⋃ a ∈ A, adjEdgesOrig P J r_ref a) ∪
        (⋃ d ∈ B, {KiteEdge.crossedOne d, KiteEdge.crossedTwo d}))).Adj r_prev r ↔
      G.Adj r_prev r := by
  refine ⟨fun h ↦ graphOfEdges_le P _ h, fun hadj ↦ ?_⟩
  obtain ⟨g, -, hg⟩ :=
    show (graphOfEdges P Set.univ).Adj r_prev r from (graphOfEdges_univ P).symm ▸ hadj
  exact ⟨g, mem_augmented_edges_of_adj_from_R P hr_not hcover hr_prev hg, hg⟩

private lemma adj_of_mem_augmented {P : PlanarizedOnePlane G} {E : Set (KiteEdge P)} {R : Set V}
    (hmem : ∀ {w_prev w : V} {g : KiteEdge P}, w_prev ∈ R → g.edgePair = s(w_prev, w) → g ∈ E)
    {w_prev w : V} (hw_prev : w_prev ∈ R) (hadj : G.Adj w_prev w) :
    (graphOfEdges P E).Adj w_prev w := by
  obtain ⟨g, -, hg⟩ :=
    show (graphOfEdges P Set.univ).Adj _ _ from (graphOfEdges_univ P).symm ▸ hadj
  exact ⟨g, hmem hw_prev hg, hg⟩

private lemma mem_robberTerritoryEdges_of_edgePair {P : PlanarizedOnePlane G}
    {J : Set (V ⊕ P.C)} {r_ref a b : V} {e : KiteEdge P} (hdisj : Disjoint e.traceVerts J)
    (hp : e.edgePair = s(a, b)) (ha : a ∈ robberTerritoryVerts P J r_ref)
    (hb : b ∈ robberTerritoryVerts P J r_ref) :
    e ∈ robberTerritoryEdges P J r_ref := by
  refine ⟨hdisj, ?_⟩
  rcases Sym2.eq_iff.mp hp with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact ⟨h1.symm ▸ ha, h2.symm ▸ hb⟩
  · exact ⟨h1.symm ▸ hb, h2.symm ▸ ha⟩

private lemma inl_trace_notMem_of_edgePair {P : PlanarizedOnePlane G} {e : KiteEdge P}
    {a b : V} (hp : e.edgePair = s(a, b)) {K : Set (V ⊕ P.C)}
    (ha : .inl a ∉ K) (hb : .inl b ∉ K) {z : V} (hz : .inl z ∈ e.traceVerts) :
    .inl z ∉ K := fun hzK ↦ by
  have hzw := (e.mem_traceVerts_inl_iff z).mp hz
  rcases Sym2.eq_iff.mp hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact hzw.elim (fun h ↦ ha (h ▸ hzK)) (fun h ↦ hb (h ▸ hzK))
  · exact hzw.elim (fun h ↦ hb (h ▸ hzK)) (fun h ↦ ha (h ▸ hzK))

private lemma capturesImmediately_of_window5 {c₇ : Fin 7 → V} {r : V}
    (h : CapturesImmediately G (fun slot : Fin 5 ↦ c₇ ⟨slot.1, by omega⟩) r) :
    CapturesImmediately G c₇ r :=
  let ⟨slot, hslot⟩ := h; ⟨⟨slot.1, by omega⟩, hslot⟩

private lemma hasNeighborInRobber_iff_of_mem (P : PlanarizedOnePlane G) {H : Set (V ⊕ P.C)}
    {r r' : V} (hr' : r' ∈ robberTerritoryVerts P H r) {x : V ⊕ P.C} :
    HasNeighborInRobber P H r' x ↔ HasNeighborInRobber P H r x := by
  have hV := robberTerritoryVerts_eq_of_mem P hr'
  cases x <;> simp only [hasNeighborInRobber_inl_iff, hasNeighborInRobber_inr_iff,
    adjEdgesOrig_def, adjVertsDummy_def, hV]

private lemma isOpposite_of_crossing?_eq_some {P : PlanarizedOnePlane G} {e : KiteEdge P}
    {d : P.C} (hc : e.crossing? = some d) : (P.quad d).IsOpposite e.fst e.snd := by
  cases e with
  | uncrossed => simp at hc
  | crossedOne _ => exact (Option.some.inj hc) ▸ Or.inl ⟨rfl, rfl⟩
  | crossedTwo _ => exact (Option.some.inj hc) ▸ Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))

private lemma isOpposite_of_inr_mem_trace {P : PlanarizedOnePlane G} {e : KiteEdge P}
    {a b : V} (hp : e.edgePair = s(a, b)) {d : P.C} (hd : .inr d ∈ e.traceVerts) :
    (P.quad d).IsOpposite a b := by
  have hopp := isOpposite_of_crossing?_eq_some ((e.mem_traceVerts_inr_iff d).mp hd)
  rcases Sym2.eq_iff.mp hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  exacts [hopp, hopp.symm]

private lemma exists_crossed_edge_of_isOpposite (P : PlanarizedOnePlane G) {d : P.C} {a b : V}
    (hopp : (P.quad d).IsOpposite a b) :
    ∃ e : KiteEdge P, e.edgePair = s(a, b) ∧ e.crossing? = some d ∧
      e.traceVerts = {.inl a, .inr d, .inl b} := by
  rcases hopp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨.crossedOne d, rfl, rfl, rfl⟩
  · exact ⟨.crossedOne d, Sym2.eq_swap, rfl,
      Set.ext fun x ↦ by simp only [KiteEdge.traceVerts_crossedOne, Set.mem_insert_iff,
        Set.mem_singleton_iff]; tauto⟩
  · exact ⟨.crossedTwo d, rfl, rfl, rfl⟩
  · exact ⟨.crossedTwo d, Sym2.eq_swap, rfl,
      Set.ext fun x ↦ by simp only [KiteEdge.traceVerts_crossedTwo, Set.mem_insert_iff,
        Set.mem_singleton_iff]; tauto⟩

private lemma both_crossed_mem_of_ne_edgePair {P : PlanarizedOnePlane G} {E : Set (KiteEdge P)}
    {e₁ e₂ : KiteEdge P} {d : P.C} (he₁ : e₁ ∈ E) (he₂ : e₂ ∈ E)
    (hc₁ : e₁.crossing? = some d) (hc₂ : e₂.crossing? = some d)
    (hne : e₁.edgePair ≠ e₂.edgePair) :
    KiteEdge.crossedOne d ∈ E ∧ KiteEdge.crossedTwo d ∈ E := by
  have hmem : ∀ {e : KiteEdge P}, e.crossing? = some d →
      e = .crossedOne d ∨ e = .crossedTwo d := fun {e} hc ↦ by
    cases e with
    | uncrossed => simp at hc
    | crossedOne _ => exact Or.inl ((Option.some.inj hc) ▸ rfl)
    | crossedTwo _ => exact Or.inr ((Option.some.inj hc) ▸ rfl)
  rcases hmem hc₁ with rfl | rfl <;> rcases hmem hc₂ with rfl | rfl
  · exact (hne rfl).elim
  · exact ⟨he₁, he₂⟩
  · exact ⟨he₂, he₁⟩
  · exact (hne rfl).elim

private lemma guard_crossed_edge_on_path {P : PlanarizedOnePlane G} {T : TeamSpec G}
    {r_prev r : V} (hreach : T.H.Reachable T.u r_prev) (hadj_H : T.H.Adj r_prev r)
    {c₇ : Fin 7 → V} (hsync : T.IsSyncedAt c₇ r_prev) {e_p : KiteEdge P} {d : P.C}
    (hcross_p : e_p.crossing? = some d) (hfst_p : e_p.fst ∈ T.p.support)
    (hsnd_p : e_p.snd ∈ T.p.support) (hedge_p : e_p.edgePair ∈ T.p.edges)
    (hopp_r : (P.quad d).IsOpposite r_prev r)
    (hnotx : s(r_prev, r) ≠ e_p.edgePair →
      (∃ x y : V, (P.quad d).IsConsecutive x y ∧ T.H.Adj x y) ∨
        (P.quad d).IsConsecutive T.u T.v) :
    CapturesImmediately G c₇ r := by
  by_cases heq_pair : s(r_prev, r) = e_p.edgePair
  · have hr_sup : r ∈ T.p.support := by
      rcases Sym2.eq_iff.mp heq_pair with ⟨_, rfl⟩ | ⟨_, rfl⟩
      exacts [hsnd_p, hfst_p]
    exact ⟨⟨2, by decide⟩, lemma_five_cops_guard_path_vertex T.hle T.hp hreach
      hsync.window_eq (.inr hadj_H) hr_sup⟩
  · rcases hnotx heq_pair with hcons_xy | hcons_uv
    · exact capturesImmediately_of_window5
        (lemma_five_cops_guard_path_crossing T.hle T.hp hreach hsync.window_eq
          hsync.no_adj_support hadj_H hedge_p (isOpposite_of_crossing?_eq_some hcross_p)
          hopp_r hcons_xy)
    · exact obs_guarding_crossing_point_capture hcons_uv hopp_r
        (fun h ↦ hsync.notMem_support (h ▸ T.p.start_mem_support))
        (fun h ↦ hsync.notMem_support (h ▸ T.p.end_mem_support))
        (fun hr_eq ↦ ⟨⟨2, by decide⟩, lemma_five_cops_guard_path_vertex T.hle T.hp hreach
          hsync.window_eq (.inr hadj_H) (hr_eq ▸ T.p.start_mem_support)⟩)
        (fun hr_eq ↦ ⟨⟨2, by decide⟩, lemma_five_cops_guard_path_vertex T.hle T.hp hreach
          hsync.window_eq (.inr hadj_H) (hr_eq ▸ T.p.end_mem_support)⟩)

private lemma adjOrig_reachable_R {P : PlanarizedOnePlane G} {J : Set (V ⊕ P.C)} {r_ref v₀ : V}
    {E_H : Set (KiteEdge P)} (hR_sub : robberTerritoryEdges P J r_ref ⊆ E_H)
    (hv₀_sub : adjEdgesOrig P J r_ref v₀ ⊆ E_H)
    (hnb : HasNeighborInRobber P J r_ref (.inl v₀)) :
    ∀ r ∈ robberTerritoryVerts P J r_ref, (graphOfEdges P E_H).Reachable v₀ r := by
  obtain ⟨_, e₀, hep₀, hinter₀⟩ := hnb
  have hle : robberTerritory P J r_ref ≤ graphOfEdges P E_H := graphOfEdges_mono P hR_sub
  rcases hep₀ with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · have hadj : (graphOfEdges P E_H).Adj v₀ e₀.snd :=
      ⟨e₀, hv₀_sub ⟨Or.inl ⟨h1, h2⟩, hinter₀⟩, by rw [KiteEdge.edgePair_def, h1]⟩
    exact fun r hr ↦ hadj.reachable.trans ((robberTerritory_reachable_of_mem P J h2 hr).mono hle)
  · have hadj : (graphOfEdges P E_H).Adj v₀ e₀.fst :=
      ⟨e₀, hv₀_sub ⟨Or.inr ⟨h1, h2⟩, hinter₀⟩, by rw [KiteEdge.edgePair_def, h1, Sym2.eq_swap]⟩
    exact fun r hr ↦ hadj.reachable.trans ((robberTerritory_reachable_of_mem P J h2 hr).mono hle)

private lemma robber_step_in_new_interface (P : PlanarizedOnePlane G) {J : Set (V ⊕ P.C)}
    (K : Set (V ⊕ P.C)) {r_ref r_prev' r' : V}
    (hstep' : r' = r_prev' ∨ (robberTerritory P J r_ref).Adj r_prev' r')
    (hdisj_edge : ∀ e ∈ robberTerritoryEdges P J r_ref,
      e.edgePair = s(r_prev', r') → Disjoint e.traceVerts K) :
    r_prev' ∈ robberTerritoryVerts P K r' ∧
      (r' = r_prev' ∨ (robberTerritory P K r').Adj r_prev' r') := by
  rcases hstep' with rfl | ⟨e, heR, hp⟩
  · exact ⟨mem_robberTerritoryVerts_self P K r', .inl rfl⟩
  · have hamb : (robberAmbientGraph P K).Adj r_prev' r' := ⟨e, hdisj_edge e heR hp, hp⟩
    have hr_prev'_K : r_prev' ∈ robberTerritoryVerts P K r' :=
      mem_robberTerritoryVerts_of_adj P (mem_robberTerritoryVerts_self P K r') hamb.symm
    exact ⟨hr_prev'_K,
      .inr ((robberTerritory_adj_iff P K).mpr
        ⟨hr_prev'_K, mem_robberTerritoryVerts_self P K r', hamb⟩)⟩

end BoundaryHelpers

/-! ### 2. Unified Single-Neighbor Step (`single_neighbor_step`) -/

section SingleNeighborStep

variable {V : Type u} {G : SimpleGraph V}

private lemma exists_consecutive_endpoint {q : CrossingQuad V} {a₁ : V} (ha₁ : a₁ ∈ q.endpoints) :
    ∃ a₂ : V, q.IsConsecutive a₁ a₂ := by
  rw [CrossingQuad.mem_endpoints_iff] at ha₁
  rcases ha₁ with rfl | rfl | rfl | rfl
  exacts [⟨q.u₂, by simp⟩, ⟨q.u₂, by simp⟩, ⟨q.u₁, by simp⟩, ⟨q.u₁, by simp⟩]

private lemma finish_single_neighbor_step (hconn : G.Connected) (P : PlanarizedOnePlane G)
    (st : IterationState P) (t_new : Fin 3) (ht_free : t_new ∉ st.cfg.activeTeams)
    {a : V ⊕ P.C} (ha_uniq : ∀ x ∈ st.cfg.interface,
      HasNeighborInRobber P st.cfg.interface st.r_ref x → x = a)
    (T_new : TeamSpec G) (hval_new : T_new.ValidOnStep st.robberVerts st.robberStep)
    {s_q t_q : V ⊕ P.C} (q_walk : P.pGraph.Walk s_q t_q) (hq_path : q_walk.IsPath)
    (ha_in_Q : a ∈ walkVerts q_walk) (hv_in_Q : .inl st.r_ref ∈ walkVerts q_walk)
    (hinl_sub : ∀ z : V, .inl z ∈ walkVerts q_walk → z ∈ T_new.p.support)
    (hprim_R : ∀ w_prev ∈ st.robberVerts, ∀ w : V, G.Adj w_prev w →
      .inl w ∈ walkVerts q_walk →
      w = retractVert T_new.H T_new.p w_prev ∨ G.Adj (retractVert T_new.H T_new.p w_prev) w)
    (hdummy_R : ∀ w_prev ∈ st.robberVerts, ∀ w : V, G.Adj w_prev w →
      ∀ c₇ : Fin 7 → V, T_new.IsSyncedAt c₇ w_prev →
      (∃ d : P.C, .inr d ∈ walkVerts q_walk ∧ (P.quad d).IsOpposite w_prev w) →
      CapturesImmediately G c₇ w)
    {c₀ : Fin 21 → V} {r₀ : V} (hact₀ : st.Active c₀ r₀)
    (hcont : ∀ (st' : IterationState P) (c' : Fin 21 → V) (r' : V),
      st.L ⊂ st'.L → st'.Active c' r' → G.toDigraph.CopCapturesFrom 1 c' r') :
    G.toDigraph.CopCapturesFrom 1 c₀ r₀ := by
  refine st.sync_free_team hconn t_new ht_free T_new hval_new hact₀ ?_
  intro c' r_prev' r' hr_prev' hr' hstep' hnocap _ hsync_new
  let Q : Set (V ⊕ P.C) := walkVerts q_walk
  have hr'_L : r' ∈ robberTerritoryVerts P st.L st.r_ref := st.robberVerts_eq_L ▸ hr'
  have hr'_not_L : .inl r' ∉ st.L := robberTerritoryVerts_disjoint_H P st.hr_not r' hr'_L
  have hr_prev'_not_Q : .inl r_prev' ∉ Q := fun h ↦ hsync_new.notMem_support (hinl_sub r_prev' h)
  have hr'_not_Q : .inl r' ∉ Q := fun hr'Q ↦
    hstep'.elim (fun h ↦ hr_prev'_not_Q (h ▸ hr'Q)) fun hst ↦
      hnocap (capturesImmediately_of_teamSub ⟨⟨2, by decide⟩,
        hsync_new.primary_eq ▸ hprim_R r_prev' hr_prev' r' (st.robberStep_le hst) hr'Q⟩)
  have hr'LQ : .inl r' ∉ st.L ∪ Q := fun h ↦ h.elim hr'_not_L hr'_not_Q
  have hI3_no_r' : ∀ x ∈ st.L \ st.cfg.interface, ¬ HasNeighborInRobber P st.L r' x :=
    fun x hx hnb ↦ st.hI3_no x hx ((hasNeighborInRobber_iff_of_mem P hr'_L).mp hnb)
  have hcover_r' : ∀ x ∈ st.cfg.interface,
      HasNeighborInRobber P st.cfg.interface r' x → x ∈ Q := fun x hx hnb ↦ by
    rw [ha_uniq x hx ((hasNeighborInRobber_iff_of_mem P hr').mp hnb)]; exact ha_in_Q
  obtain ⟨hI3_eq', hI3_no'⟩ := interface_update P st.hJ_sub hI3_no_r' hcover_r'
    (mem_robberTerritoryVerts_self P (st.L ∪ Q) r') hr'LQ
  have hRQ_sub : robberTerritoryVerts P Q r' ⊆ st.robberVerts := by
    rw [← hI3_eq', st.robberVerts_eq_L, ← robberTerritoryVerts_eq_of_mem P hr'_L]
    exact robberTerritoryVerts_anti P Set.subset_union_left r'
  have hGQ_le : robberTerritory P Q r' ≤ st.robberGraph := by
    rw [← robberTerritory_eq_of_no_extra_neighbor P Set.subset_union_right hr'LQ hI3_no',
      st.robberGraph_eq_L, ← robberTerritory_eq_of_mem P hr'_L]
    exact robberTerritory_anti P Set.subset_union_left r'
  have hcfg_new : IsPathConfig P T_new q_walk r' :=
    { hr_not := hr'_not_Q
      valid := hval_new.anti hRQ_sub fun _ _ _ _ h ↦ hGQ_le h
      primary_guards_G := fun w_prev hw_prev w hadj hwQ ↦
        hprim_R w_prev (hRQ_sub hw_prev) w hadj hwQ
      team_guards_dummy := fun w_prev hw_prev w hadj c₇ hsync₇ hd ↦
        hdummy_R w_prev (hRQ_sub hw_prev) w hadj c₇ hsync₇ hd }
  let st' : IterationState P :=
    { L := st.L ∪ Q, r_ref := r', cfg := .path t_new T_new q_walk hq_path hcfg_new
      hJ_sub := Set.subset_union_right, hr_not := hr'LQ, hI3_eq := hI3_eq', hI3_no := hI3_no' }
  have hssub : st.L ⊂ st'.L :=
    ⟨Set.subset_union_left, fun hsub ↦ st.hr_not (hsub (Or.inr hv_in_Q))⟩
  obtain ⟨hr_prev'_Q, hstep'_Q⟩ := robber_step_in_new_interface P Q hstep' fun e heR hp ↦ by
    rw [Set.disjoint_left]
    rintro (w | d) hxe hxQ
    · exact inl_trace_notMem_of_edgePair hp hr_prev'_not_Q hr'_not_Q hxe hxQ
    · exact hnocap (capturesImmediately_of_teamSub
        (hdummy_R r_prev' hr_prev' r' (graphOfEdges_le P _ ⟨e, heR, hp⟩)
          (teamSub c' t_new) hsync_new ⟨d, hxQ, isOpposite_of_inr_mem_trace hp hxe⟩))
  exact hcont st' c' r' hssub ⟨r_prev', hr_prev'_Q, hstep'_Q, hsync_new⟩

/-- **Unified Single-Neighbor Step**: when a single vertex `a` of the active interface
`st.cfg.interface` has a neighbor in the robber territory, a free 7-cop team `t_new` guards a new
shortest path in $\mathbb{P}$-configuration covering `a` and `st.r_ref`, strictly enlarging `st.L`
while preserving all four iteration invariants and freeing the previously active team(s). -/
theorem single_neighbor_step (hconn : G.Connected)
    (P : PlanarizedOnePlane G) (hK : P.HasAllKiteEdges)
    (st : IterationState P) (t_new : Fin 3) (ht_free : t_new ∉ st.cfg.activeTeams)
    {a : V ⊕ P.C} (ha_mem : a ∈ st.cfg.interface)
    (ha_nb : HasNeighborInRobber P st.cfg.interface st.r_ref a)
    (ha_uniq : ∀ x ∈ st.cfg.interface,
      HasNeighborInRobber P st.cfg.interface st.r_ref x → x = a)
    {c₀ : Fin 21 → V} {r₀ : V} (hact₀ : st.Active c₀ r₀)
    (hcont : ∀ (st' : IterationState P) (c' : Fin 21 → V) (r' : V),
      st.L ⊂ st'.L → st'.Active c' r' → G.toDigraph.CopCapturesFrom 1 c' r') :
    G.toDigraph.CopCapturesFrom 1 c₀ r₀ := by
  let J := st.cfg.interface
  have hr_not_J : .inl st.r_ref ∉ J := st.cfg.hr_not
  have hv_R : st.r_ref ∈ st.robberVerts := mem_robberTerritoryVerts_self P J st.r_ref
  cases a with
  | inl a₀ =>
    let E_H : Set (KiteEdge P) :=
      robberTerritoryEdges P J st.r_ref ∪ adjEdgesOrig P J st.r_ref a₀
    let H : SimpleGraph V := graphOfEdges P E_H
    have hle : H ≤ G := graphOfEdges_le P E_H
    have hR_le_H : st.robberGraph ≤ H := graphOfEdges_mono P Set.subset_union_left
    have hmem_E : ∀ {w_prev w : V} {g : KiteEdge P},
        w_prev ∈ st.robberVerts → g.edgePair = s(w_prev, w) → g ∈ E_H := fun hw_prev hg ↦ by
      have hcov : ∀ x ∈ J, HasNeighborInRobber P J st.r_ref x →
          x ∈ (Sum.inl '' ({a₀} : Set V)) ∪ (Sum.inr '' (∅ : Set P.C)) := fun x hx hnb ↦ by
        rw [ha_uniq x hx hnb]; simp
      simpa only [Set.biUnion_singleton, Set.biUnion_empty, Set.union_empty] using
        mem_augmented_edges_of_adj_from_R P hr_not_J hcov hw_prev hg
    have ha₀_reach := adjOrig_reachable_R (E_H := E_H) Set.subset_union_left
      Set.subset_union_right ha_nb
    obtain ⟨p', hp'⟩ := exists_isShortestPath (ha₀_reach st.r_ref hv_R)
    let T_new : TeamSpec G :=
      { H := H, hle := hle, u := a₀, v := st.r_ref, p := p', hp := hp',
        aux5 := .free, aux6 := .free }
    have hval_new : T_new.ValidOnStep st.robberVerts st.robberStep :=
      (T_new.validOnStep_iff _ _).mpr ⟨⟨ha₀_reach, fun _ _ _ _ h ↦ hR_le_H h⟩, trivial, trivial⟩
    let q_walk := shortcutLiftWalk P p'
    refine finish_single_neighbor_step hconn P st t_new ht_free ha_uniq T_new hval_new
      q_walk (shortcutLiftWalk_isPath P p') q_walk.start_mem_support q_walk.end_mem_support
      (fun _ hz ↦ mem_support_of_inl_mem_shortcutLiftWalk_support P p' hz)
      (fun w_prev hw_prev w hadj hwQ ↦
        (primary_captures_of_mem_support hp' (ha₀_reach w_prev hw_prev)
          (.inr (adj_of_mem_augmented hmem_E hw_prev hadj))
          (mem_support_of_inl_mem_shortcutLiftWalk_support P p' hwQ)).imp id fun h ↦ hle h)
      (fun w_prev hw_prev w hadj c₇ hsync₇ ⟨d, hdQ, hopp_w⟩ ↦ ?_) hact₀ hcont
    obtain ⟨e_p, he_p, hcross_p, hfst_p, hsnd_p, hedge_p⟩ :=
      exists_crossed_edge_of_inr_mem_shortcutLiftWalk_support P p' hdQ
    refine guard_crossed_edge_on_path (ha₀_reach w_prev hw_prev)
      (adj_of_mem_augmented hmem_E hw_prev hadj) hsync₇ hcross_p hfst_p hsnd_p hedge_p hopp_w
      fun hne ↦ Or.inl ?_
    obtain ⟨g_w, hg_pair, hg_cross, -⟩ := exists_crossed_edge_of_isOpposite P hopp_w
    obtain ⟨h1, h2⟩ := both_crossed_mem_of_ne_edgePair he_p (hmem_E hw_prev hg_pair)
      hcross_p hg_cross (Ne.symm (hg_pair.symm ▸ hne))
    exact add_vertex_hasNoXCrossing P hK J hr_not_J ha_mem d h1 h2
  | inr d_a =>
    obtain ⟨_, a₁, ha₁_R, hda_a₁⟩ := ha_nb
    obtain ⟨a₂, hcons₁₂⟩ := exists_consecutive_endpoint ((P.dummy_adj_iff d_a a₁).mp hda_a₁)
    let E_H : Set (KiteEdge P) :=
      robberTerritoryEdges P J st.r_ref ∪ {KiteEdge.crossedOne d_a, KiteEdge.crossedTwo d_a}
    let H : SimpleGraph V := graphOfEdges P E_H
    have hle : H ≤ G := graphOfEdges_le P E_H
    have hR_le_H : st.robberGraph ≤ H := graphOfEdges_mono P Set.subset_union_left
    have hmem_E : ∀ {w_prev w : V} {g : KiteEdge P},
        w_prev ∈ st.robberVerts → g.edgePair = s(w_prev, w) → g ∈ E_H := fun hw_prev hg ↦ by
      have hcov : ∀ x ∈ J, HasNeighborInRobber P J st.r_ref x →
          x ∈ (Sum.inl '' (∅ : Set V)) ∪ (Sum.inr '' ({d_a} : Set P.C)) := fun x hx hnb ↦ by
        rw [ha_uniq x hx hnb]; simp
      simpa only [Set.biUnion_empty, Set.union_empty, Set.biUnion_singleton] using
        mem_augmented_edges_of_adj_from_R P hr_not_J hcov hw_prev hg
    have ha₁_reach : ∀ r ∈ st.robberVerts, H.Reachable a₁ r := fun r hr ↦
      (robberTerritory_reachable_of_mem P J ha₁_R hr).mono hR_le_H
    obtain ⟨p', hp'⟩ := exists_isShortestPath (ha₁_reach st.r_ref hv_R)
    let T_new : TeamSpec G :=
      { H := H, hle := hle, u := a₁, v := st.r_ref, p := p', hp := hp',
        aux5 := .stationary a₂, aux6 := .free }
    have hval_new : T_new.ValidOnStep st.robberVerts st.robberStep :=
      (T_new.validOnStep_iff _ _).mpr ⟨⟨ha₁_reach, fun _ _ _ _ h ↦ hR_le_H h⟩, trivial, trivial⟩
    let q₀ := shortcutLiftWalk P p'
    have hex_q : ∃ (s_q : V ⊕ P.C) (q_walk : P.pGraph.Walk s_q (.inl st.r_ref)),
        q_walk.IsPath ∧ .inr d_a ∈ walkVerts q_walk ∧ .inl st.r_ref ∈ walkVerts q_walk ∧
        (∀ x ∈ walkVerts q_walk, x = .inr d_a ∨ x ∈ q₀.support) := by
      by_cases hda_in : .inr d_a ∈ q₀.support
      · exact ⟨.inl a₁, q₀, shortcutLiftWalk_isPath P p', hda_in, q₀.end_mem_support,
          fun _ hx ↦ Or.inr hx⟩
      · refine ⟨.inr d_a, .cons hda_a₁ q₀,
          (SimpleGraph.Walk.cons_isPath_iff _ _).mpr ⟨shortcutLiftWalk_isPath P p', hda_in⟩,
          SimpleGraph.Walk.start_mem_support _, List.mem_cons_of_mem _ q₀.end_mem_support,
          fun x hx ↦ by simpa only [mem_walkVerts_iff, SimpleGraph.Walk.support_cons,
            List.mem_cons] using hx⟩
    obtain ⟨s_q, q_walk, hq_path, ha_in_Q, hv_in_Q, hq_sub⟩ := hex_q
    have hinl_q : ∀ z : V, .inl z ∈ walkVerts q_walk → z ∈ p'.support := fun z hz ↦
      mem_support_of_inl_mem_shortcutLiftWalk_support P p'
        ((hq_sub (.inl z) hz).resolve_left fun h ↦ by cases h)
    refine finish_single_neighbor_step hconn P st t_new ht_free ha_uniq T_new hval_new
      q_walk hq_path ha_in_Q hv_in_Q hinl_q
      (fun w_prev hw_prev w hadj hwQ ↦
        (primary_captures_of_mem_support hp' (ha₁_reach w_prev hw_prev)
          (.inr (adj_of_mem_augmented hmem_E hw_prev hadj)) (hinl_q w hwQ)).imp id fun h ↦ hle h)
      (fun w_prev hw_prev w hadj c₇ hsync₇ ⟨d, hdQ, hopp_w⟩ ↦ ?_) hact₀ hcont
    have hadj_H : H.Adj w_prev w := adj_of_mem_augmented hmem_E hw_prev hadj
    by_cases hdd : d = d_a
    · subst hdd
      exact obs_guarding_crossing_point_capture hcons₁₂ hopp_w
        (fun h ↦ hsync₇.notMem_support (h ▸ p'.start_mem_support))
        (hsync₇.aux5_clean : w_prev ≠ a₂ ∧ ¬ G.Adj a₂ w_prev).1
        (fun hw_eq ↦ ⟨⟨2, by decide⟩, lemma_five_cops_guard_path_vertex hle hp'
          (ha₁_reach w_prev hw_prev) hsync₇.window_eq (.inr hadj_H)
          (hw_eq ▸ p'.start_mem_support)⟩)
        (fun hw_eq ↦ ⟨5, .inl (hw_eq.trans (hsync₇.aux5_synced : c₇ 5 = a₂).symm)⟩)
    · have hd_q₀ : .inr d ∈ q₀.support :=
        (hq_sub (.inr d) hdQ).resolve_left fun h ↦ hdd (Sum.inr.inj h)
      obtain ⟨e_p, he_p, hcross_p, hfst_p, hsnd_p, hedge_p⟩ :=
        exists_crossed_edge_of_inr_mem_shortcutLiftWalk_support P p' hd_q₀
      have hnot_da : ∀ {e : KiteEdge P}, e ∈ E_H → e.crossing? = some d →
          e ∈ robberTerritoryEdges P J st.r_ref := by
        rintro e (hR | (rfl | rfl)) hc
        exacts [hR, (hdd (Option.some.inj hc).symm).elim, (hdd (Option.some.inj hc).symm).elim]
      refine guard_crossed_edge_on_path (ha₁_reach w_prev hw_prev) hadj_H hsync₇
        hcross_p hfst_p hsnd_p hedge_p hopp_w fun hne ↦ Or.inl ?_
      obtain ⟨g_w, hg_pair, hg_cross, -⟩ := exists_crossed_edge_of_isOpposite P hopp_w
      obtain ⟨h1, h2⟩ := both_crossed_mem_of_ne_edgePair (hnot_da he_p hcross_p)
        (hnot_da (hmem_E hw_prev hg_pair) hg_cross) hcross_p hg_cross
        (Ne.symm (hg_pair.symm ▸ hne))
      obtain ⟨x, y, hcons_xy, hadj_xy⟩ := robberTerritory_hasNoXCrossing P hK J hr_not_J d h1 h2
      exact ⟨x, y, hcons_xy, hR_le_H hadj_xy⟩

end SingleNeighborStep

/-! ### 3. First/Last Subpath Split and Section 4.1 Case 2 (`path_config_step`) -/

section PathCase2

variable {V : Type u} {G : SimpleGraph V}

private lemma exists_first_vertex_split {W : Type*} {H : SimpleGraph W} {s t : W}
    (p : H.Walk s t) {Pred : W → Prop} (hex : ∃ x ∈ p.support, Pred x) :
    ∃ (u : W) (p_pre : H.Walk s u) (p_rest : H.Walk u t),
      p = p_pre.append p_rest ∧ Pred u ∧ ∀ x ∈ p.support, Pred x → x ∈ p_rest.support := by
  induction p with
  | nil =>
    obtain ⟨x, hx, hPx⟩ := hex
    simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hx
    exact ⟨_, .nil, .nil, rfl, hx ▸ hPx, fun _ h _ ↦ h⟩
  | @cons s w t h q ih =>
    by_cases hPs : Pred s
    · exact ⟨s, .nil, .cons h q, rfl, hPs, fun _ hx _ ↦ hx⟩
    · obtain ⟨x, hx, hPx⟩ := hex
      simp only [SimpleGraph.Walk.support_cons, List.mem_cons] at hx
      obtain ⟨u, q_pre, p_rest, hq_eq, hPu, hall⟩ :=
        ih ⟨x, hx.resolve_left fun heq ↦ hPs (heq ▸ hPx), hPx⟩
      refine ⟨u, .cons h q_pre, p_rest, by simp [hq_eq], hPu, fun y hy hPy ↦ ?_⟩
      simp only [SimpleGraph.Walk.support_cons, List.mem_cons] at hy
      exact hall y (hy.resolve_left fun heq ↦ hPs (heq ▸ hPy)) hPy

/-- **First-and-Last Subpath Decomposition**: if a predicate `Pred` holds for at least two
distinct vertices on a simple path `p : H.Walk s t`, then `p` decomposes as
`p_pre.append (p_mid.append p_post)` between distinct vertices `u ≠ v` satisfying `Pred` such
that every vertex of `p` satisfying `Pred` lies on `p_mid`. -/
theorem exists_first_last_subpath {W : Type*} {H : SimpleGraph W} {s t : W}
    (p : H.Walk s t) (hp : p.IsPath) {Pred : W → Prop}
    {x₁ x₂ : W} (hx₁ : x₁ ∈ p.support) (hx₂ : x₂ ∈ p.support) (hne : x₁ ≠ x₂)
    (hP₁ : Pred x₁) (hP₂ : Pred x₂) :
    ∃ (u v : W) (_ : u ≠ v) (p_pre : H.Walk s u) (p_mid : H.Walk u v) (p_post : H.Walk v t),
      p = p_pre.append (p_mid.append p_post) ∧ Pred u ∧ Pred v ∧
      ∀ x ∈ p.support, Pred x → x ∈ p_mid.support := by
  obtain ⟨u, p_pre, p_rest, hp_eq₁, hPu, hall₁⟩ := exists_first_vertex_split p ⟨x₁, hx₁, hP₁⟩
  have hx₁_rev : x₁ ∈ p_rest.reverse.support := by
    rw [SimpleGraph.Walk.support_reverse, List.mem_reverse]; exact hall₁ x₁ hx₁ hP₁
  obtain ⟨v, q_pre, q_rest, hq_eq, hPv, hall₂⟩ :=
    exists_first_vertex_split p_rest.reverse ⟨x₁, hx₁_rev, hP₁⟩
  let p_mid : H.Walk u v := q_rest.reverse
  let p_post : H.Walk v t := q_pre.reverse
  have hrest_eq : p_rest = p_mid.append p_post := by
    calc p_rest = p_rest.reverse.reverse := (SimpleGraph.Walk.reverse_reverse p_rest).symm
      _ = (q_pre.append q_rest).reverse := by rw [hq_eq]
      _ = p_mid.append p_post := SimpleGraph.Walk.reverse_append q_pre q_rest
  have hp_eq : p = p_pre.append (p_mid.append p_post) := hp_eq₁.trans (by rw [hrest_eq])
  have hall_mid : ∀ x ∈ p.support, Pred x → x ∈ p_mid.support := fun x hx hPx ↦ by
    have h1 : x ∈ p_rest.reverse.support := by
      rw [SimpleGraph.Walk.support_reverse, List.mem_reverse]; exact hall₁ x hx hPx
    simpa only [p_mid, SimpleGraph.Walk.support_reverse, List.mem_reverse] using hall₂ x h1 hPx
  have huv : u ≠ v := fun heq ↦ by
    subst heq
    have hmid_path : p_mid.IsPath := SimpleGraph.Walk.IsPath.of_append_left
      (SimpleGraph.Walk.IsPath.of_append_right (hp_eq ▸ hp))
    have h1 := hall_mid x₁ hx₁ hP₁
    have h2 := hall_mid x₂ hx₂ hP₂
    generalize hpm : p_mid = pm at hmid_path h1 h2
    cases pm with
    | nil =>
      simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at h1 h2
      exact hne (h1.trans h2.symm)
    | cons _ r => exact ((SimpleGraph.Walk.cons_isPath_iff _ _).mp hmid_path).2 r.end_mem_support
  exact ⟨u, v, huv, p_pre, p_mid, p_post, hp_eq, hPu, hPv, hall_mid⟩

private lemma strip_first_step_of_isPath {W : Type*} {G' : SimpleGraph W} {a b : W}
    (w : G'.Walk a b) (hw : w.IsPath) (hab : a ≠ b) :
    ∃ (c : W) (p' : G'.Walk c b),
      p'.IsPath ∧ G'.Adj a c ∧ ∀ x ∈ p'.support, x ∈ w.support ∧ x ≠ a := by
  cases w with
  | nil => exact (hab rfl).elim
  | @cons _ c _ hac p' =>
    obtain ⟨hp', ha_not⟩ := (SimpleGraph.Walk.cons_isPath_iff _ _).mp hw
    exact ⟨c, p', hp', hac, fun x hx ↦ ⟨List.mem_cons_of_mem a hx, fun hxa ↦ ha_not (hxa ▸ hx)⟩⟩

private lemma strip_last_step_of_isPath {W : Type*} {G' : SimpleGraph W} {a b : W}
    (w : G'.Walk a b) (hw : w.IsPath) (hab : a ≠ b) :
    ∃ (c : W) (p' : G'.Walk a c),
      p'.IsPath ∧ G'.Adj b c ∧ ∀ x ∈ p'.support, x ∈ w.support ∧ x ≠ b := by
  obtain ⟨c, r, hr_path, hbc, hsub⟩ := strip_first_step_of_isPath w.reverse hw.reverse hab.symm
  refine ⟨c, r.reverse, hr_path.reverse, hbc, fun x hx ↦ ?_⟩
  rw [SimpleGraph.Walk.support_reverse, List.mem_reverse] at hx
  obtain ⟨hxr, hxb⟩ := hsub x hx
  rw [SimpleGraph.Walk.support_reverse, List.mem_reverse] at hxr
  exact ⟨hxr, hxb⟩

private lemma strip_both_ends_of_isPath {W : Type*} {G' : SimpleGraph W} {a b : W}
    (w : G'.Walk a b) (hw : w.IsPath) (hab : a ≠ b) (hno_ab : s(a, b) ∉ w.edges) :
    ∃ (w_a w_b : W) (p' : G'.Walk w_a w_b),
      p'.IsPath ∧ G'.Adj a w_a ∧ G'.Adj b w_b ∧
      ∀ x ∈ p'.support, x ∈ w.support ∧ x ≠ a ∧ x ≠ b := by
  cases w with
  | nil => exact (hab rfl).elim
  | @cons _ w_a _ ha_wa q =>
    obtain ⟨hq_path, ha_not⟩ := (SimpleGraph.Walk.cons_isPath_iff _ _).mp hw
    obtain ⟨w_b, p', hp'_path, hb_wb, hsub⟩ :=
      strip_last_step_of_isPath q hq_path fun heq ↦ hno_ab (by simp [heq])
    refine ⟨w_a, w_b, p', hp'_path, ha_wa, hb_wb, fun x hx ↦ ?_⟩
    obtain ⟨hxq, hxb⟩ := hsub x hx
    exact ⟨List.mem_cons_of_mem a hxq, fun hxa ↦ ha_not (hxa ▸ hxq), hxb⟩

private lemma mem_R_of_inl_mem_disj_walk {P : PlanarizedOnePlane G} {J : Set (V ⊕ P.C)}
    {r_ref : V} {E : Set (KiteEdge P)}
    (hE : ∀ e ∈ E, (e.fst ∈ robberTerritoryVerts P J r_ref ∨ .inl e.fst ∈ J) ∧
      (e.snd ∈ robberTerritoryVerts P J r_ref ∨ .inl e.snd ∈ J))
    {a b : V} (ha : a ∈ robberTerritoryVerts P J r_ref ∨ .inl a ∈ J)
    (w : (graphOfEdges P E).Walk a b) {z : V} (hz_sup : z ∈ w.support) (hz_notJ : .inl z ∉ J) :
    z ∈ robberTerritoryVerts P J r_ref := by
  refine (?_ : z ∈ robberTerritoryVerts P J r_ref ∨ .inl z ∈ J).resolve_right hz_notJ
  revert ha hz_sup
  induction w with
  | nil =>
    intro ha hz_sup
    rw [SimpleGraph.Walk.support_nil, List.mem_singleton] at hz_sup
    exact hz_sup ▸ ha
  | cons h _ ih =>
    intro ha hz_sup
    rw [SimpleGraph.Walk.support_cons, List.mem_cons] at hz_sup
    obtain ⟨e, heE, hp⟩ := h
    have hc := (Sym2.eq_iff.mp hp).elim (fun h' ↦ h'.2 ▸ (hE e heE).2)
      (fun h' ↦ h'.1 ▸ (hE e heE).1)
    exact hz_sup.elim (fun h' ↦ h' ▸ ha) (ih hc)

private lemma mkCycleDecompWitness (P : PlanarizedOnePlane G) {J : Set (V ⊕ P.C)} {r_ref : V}
    {u v s₂ t₂ : V ⊕ P.C} (huv : u ≠ v) (p₁ : P.pGraph.Walk u v) (hp₁ : p₁.IsPath)
    (hp₁_sub : ∀ x ∈ p₁.support, x ∈ J) (E_H : Set (KiteEdge P)) {u_q v_q : V}
    (q' : (graphOfEdges P E_H).Walk u_q v_q) (hq' : IsShortestPath (graphOfEdges P E_H) q')
    (p₂ : P.pGraph.Walk s₂ t₂) (hp₂ : p₂.IsPath)
    (hadj_s : P.pGraph.Adj u s₂) (hadj_t : P.pGraph.Adj v t₂)
    (hp₂_disj : ∀ x ∈ p₂.support, x ∉ J)
    (hp₂_sub_q : ∀ x ∈ p₂.support, x ∈ (shortcutLiftWalk P q').support)
    (hu_q_RJ : u_q ∈ robberTerritoryVerts P J r_ref ∨ .inl u_q ∈ J)
    (hR_sub_E : robberTerritoryEdges P J r_ref ⊆ E_H)
    (hE_RJ : ∀ e ∈ E_H,
      ((e.fst ∈ robberTerritoryVerts P J r_ref ∨ .inl e.fst ∈ J) ∧
        (e.snd ∈ robberTerritoryVerts P J r_ref ∨ .inl e.snd ∈ J)) ∧
      (e.fst ∈ robberTerritoryVerts P J r_ref ∨ e.snd ∈ robberTerritoryVerts P J r_ref))
    (hu_reach : ∀ r ∈ robberTerritoryVerts P J r_ref, (graphOfEdges P E_H).Reachable u_q r)
    (hno_x : ∀ c : P.C, KiteEdge.crossedOne c ∈ E_H → KiteEdge.crossedTwo c ∈ E_H →
      HasConsecutiveEdge (graphOfEdges P E_H) (P.quad c).edgePair ∨
        (P.quad c).IsConsecutive u_q v_q) :
    ∃ (E_H' : Set (KiteEdge P)) (u_q' v_q' : V)
      (q'' : (graphOfEdges P E_H').Walk u_q' v_q') (_ : IsShortestPath (graphOfEdges P E_H') q'')
      (D : CycleDecomp P),
      D.s₁ = u ∧ D.t₁ = v ∧ HEq D.p₁ p₁ ∧ walkVerts D.p₁ = walkVerts p₁ ∧
      (∀ x ∈ D.p₂.support, x ∉ J) ∧
      (∀ x ∈ D.p₂.support, x ∈ (shortcutLiftWalk P q'').support) ∧
      (∀ z : V, .inl z ∈ D.p₂.support → z ∈ robberTerritoryVerts P J r_ref) ∧
      robberTerritoryEdges P J r_ref ⊆ E_H' ∧
      (∀ e ∈ E_H', e.fst ∈ robberTerritoryVerts P J r_ref ∨
        e.snd ∈ robberTerritoryVerts P J r_ref) ∧
      (∀ r ∈ robberTerritoryVerts P J r_ref, (graphOfEdges P E_H').Reachable u_q' r) ∧
      (∀ c : P.C, KiteEdge.crossedOne c ∈ E_H' → KiteEdge.crossedTwo c ∈ E_H' →
        HasConsecutiveEdge (graphOfEdges P E_H') (P.quad c).edgePair ∨
          (P.quad c).IsConsecutive u_q' v_q') := by
  let D : CycleDecomp P :=
    { s₁ := u, t₁ := v, s₂ := s₂, t₂ := t₂, p₁ := p₁, p₂ := p₂, hp₁ := hp₁, hp₂ := hp₂
      disjoint := fun x hx₁ hx₂ ↦ hp₂_disj x hx₂ (hp₁_sub x hx₁)
      adj_s := hadj_s, adj_t := hadj_t, ne_endpoints := Or.inl huv }
  exact ⟨E_H, u_q, v_q, q', hq', D, rfl, rfl, HEq.rfl, rfl, hp₂_disj, hp₂_sub_q,
    fun z hz ↦ mem_R_of_inl_mem_disj_walk (E := E_H) (fun e he ↦ (hE_RJ e he).1) hu_q_RJ q'
      (mem_support_of_inl_mem_shortcutLiftWalk_support P q' (hp₂_sub_q (.inl z) hz))
      (hp₂_disj (.inl z) hz),
    hR_sub_E, fun e he ↦ (hE_RJ e he).2, hu_reach, hno_x⟩

/-- **Disjoint Two-Path Cycle Construction**: when distinct first and last vertices `u ≠ v` on a
simple path `p` have neighbors in the robber territory, across all four original/dummy subcases of
`(u, v)` there exist a boundary-augmented edge set `E_H`, a shortest path `q'` in
`graphOfEdges P E_H`, and a two-path cycle decomposition `D : CycleDecomp P` with `D.p₁ = p₁`
whose second path `D.p₂` is lifted from `q'` and completely vertex-disjoint from `p`. -/
theorem claim_P1_P2_vertex_disjoint (P : PlanarizedOnePlane G) (hK : P.HasAllKiteEdges)
    {s_p t_p u v : V ⊕ P.C} (p : P.pGraph.Walk s_p t_p) (hp : p.IsPath)
    {r_ref : V} (hr_not : .inl r_ref ∉ walkVerts p)
    (huv : u ≠ v) (p₁_pre : P.pGraph.Walk s_p u) (p₁ : P.pGraph.Walk u v)
    (p₁_post : P.pGraph.Walk v t_p) (hp_eq : p = p₁_pre.append (p₁.append p₁_post))
    (hu_nb : HasNeighborInRobber P (walkVerts p) r_ref u)
    (hv_nb : HasNeighborInRobber P (walkVerts p) r_ref v) :
    ∃ (E_H : Set (KiteEdge P)) (u_q v_q : V)
      (q' : (graphOfEdges P E_H).Walk u_q v_q) (_ : IsShortestPath (graphOfEdges P E_H) q')
      (D : CycleDecomp P),
      D.s₁ = u ∧ D.t₁ = v ∧ HEq D.p₁ p₁ ∧ walkVerts D.p₁ = walkVerts p₁ ∧
      (∀ x ∈ D.p₂.support, x ∉ walkVerts p) ∧
      (∀ x ∈ D.p₂.support, x ∈ (shortcutLiftWalk P q').support) ∧
      (∀ z : V, .inl z ∈ D.p₂.support → z ∈ robberTerritoryVerts P (walkVerts p) r_ref) ∧
      robberTerritoryEdges P (walkVerts p) r_ref ⊆ E_H ∧
      (∀ e ∈ E_H, e.fst ∈ robberTerritoryVerts P (walkVerts p) r_ref ∨
        e.snd ∈ robberTerritoryVerts P (walkVerts p) r_ref) ∧
      (∀ r ∈ robberTerritoryVerts P (walkVerts p) r_ref, (graphOfEdges P E_H).Reachable u_q r) ∧
      (∀ c : P.C, KiteEdge.crossedOne c ∈ E_H → KiteEdge.crossedTwo c ∈ E_H →
        HasConsecutiveEdge (graphOfEdges P E_H) (P.quad c).edgePair ∨
          (P.quad c).IsConsecutive u_q v_q) := by
  let J := walkVerts p
  let R := robberTerritoryVerts P J r_ref
  let R_edges := robberTerritoryEdges P J r_ref
  have hp₁ : p₁.IsPath :=
    SimpleGraph.Walk.IsPath.of_append_left (SimpleGraph.Walk.IsPath.of_append_right (hp_eq ▸ hp))
  have hp₁_sub : ∀ x ∈ p₁.support, x ∈ J := fun x hx ↦ by
    rw [mem_walkVerts_iff, hp_eq, SimpleGraph.Walk.mem_support_append_iff,
      SimpleGraph.Walk.mem_support_append_iff]
    exact Or.inr (Or.inl hx)
  have hadj_RJ : ∀ {w₀ : V} {e : KiteEdge P}, .inl w₀ ∈ J → e ∈ adjEdgesOrig P J r_ref w₀ →
      ((e.fst ∈ R ∨ .inl e.fst ∈ J) ∧ (e.snd ∈ R ∨ .inl e.snd ∈ J)) ∧
      (e.fst ∈ R ∨ e.snd ∈ R) := fun {w₀ e} hw₀ he ↦ by
    rcases he.1 with ⟨h1, h2⟩ | ⟨h1, h2⟩
    exacts [⟨⟨Or.inr (h1 ▸ hw₀), Or.inl h2⟩, Or.inr h2⟩,
      ⟨⟨Or.inl h2, Or.inr (h1 ▸ hw₀)⟩, Or.inl h2⟩]
  cases u with
  | inl u₀ =>
    cases v with
    | inl v₀ =>
      let E_H : Set (KiteEdge P) :=
        R_edges ∪ adjEdgesOrig P J r_ref u₀ ∪ adjEdgesOrig P J r_ref v₀
      have hu_reach := adjOrig_reachable_R (E_H := E_H)
        (Set.subset_union_left.trans Set.subset_union_left)
        (Set.subset_union_right.trans Set.subset_union_left) hu_nb
      have hv_reach := adjOrig_reachable_R (E_H := E_H)
        (Set.subset_union_left.trans Set.subset_union_left) Set.subset_union_right hv_nb
      obtain ⟨q', hq'⟩ := exists_isShortestPath
        ((hu_reach r_ref (mem_robberTerritoryVerts_self P J r_ref)).trans
          (hv_reach r_ref (mem_robberTerritoryVerts_self P J r_ref)).symm)
      have hE_RJ : ∀ e ∈ E_H, ((e.fst ∈ R ∨ .inl e.fst ∈ J) ∧ (e.snd ∈ R ∨ .inl e.snd ∈ J)) ∧
          (e.fst ∈ R ∨ e.snd ∈ R) := by
        rintro e ((he | he) | he)
        exacts [⟨⟨Or.inl he.2.1, Or.inl he.2.2⟩, Or.inl he.2.1⟩,
          hadj_RJ hu_nb.1 he, hadj_RJ hv_nb.1 he]
      have hno_uv : s((.inl u₀ : V ⊕ P.C), .inl v₀) ∉ (shortcutLiftWalk P q').edges :=
        not_mem_shortcutLiftWalk_edges_inl_pair P (fun e he ↦ (hE_RJ e he).2)
          (fun h ↦ robberTerritoryVerts_disjoint_H P hr_not u₀ h hu_nb.1)
          (fun h ↦ robberTerritoryVerts_disjoint_H P hr_not v₀ h hv_nb.1) q'
      obtain ⟨w_u, w_v, p₂, hp₂, h_u, h_v, hp₂_sub⟩ :=
        strip_both_ends_of_isPath (shortcutLiftWalk P q') (shortcutLiftWalk_isPath P q')
          huv hno_uv
      refine mkCycleDecompWitness P huv p₁ hp₁ hp₁_sub E_H q' hq' p₂ hp₂ h_u h_v
        (fun x hx hxJ ↦ (shortcutLiftWalk_add_two_vertices_inter_subset P hr_not
          (Or.inr (Or.inl rfl)) q' x (hp₂_sub x hx).1 hxJ).elim (hp₂_sub x hx).2.1
          (hp₂_sub x hx).2.2)
        (fun x hx ↦ (hp₂_sub x hx).1) (Or.inr hu_nb.1)
        (Set.subset_union_left.trans Set.subset_union_left) hE_RJ hu_reach fun c h1 h2 ↦ ?_
      by_cases hce : HasConsecutiveEdge (graphOfEdges P E_H) (P.quad c).edgePair
      · exact Or.inl hce
      · exact Or.inr (add_two_vertices_xCrossing_endpoints P hK J hr_not hu_nb.1 hv_nb.1 c h1 h2
          fun h ↦ hce (((P.quad c).hasConsecutiveEdge_iff _).mpr h))
    | inr d_v =>
      obtain ⟨_, b_v, hbv_R, hdv_bv⟩ := hv_nb
      let E_H : Set (KiteEdge P) := R_edges ∪ adjEdgesOrig P J r_ref u₀
      have hu_reach := adjOrig_reachable_R (E_H := E_H) Set.subset_union_left
        Set.subset_union_right hu_nb
      obtain ⟨q', hq'⟩ := exists_isShortestPath (hu_reach b_v hbv_R)
      obtain ⟨w_u, p₂, hp₂, h_u, hp₂_sub⟩ := strip_first_step_of_isPath (shortcutLiftWalk P q')
        (shortcutLiftWalk_isPath P q')
        (fun h ↦ robberTerritoryVerts_disjoint_H P hr_not b_v hbv_R (Sum.inl.inj h ▸ hu_nb.1))
      exact mkCycleDecompWitness P huv p₁ hp₁ hp₁_sub E_H q' hq' p₂ hp₂ h_u hdv_bv
        (fun x hx hxJ ↦ (hp₂_sub x hx).2
          (shortcutLiftWalk_add_vertex_inter_subset P hr_not (Or.inr rfl) q' x
            (hp₂_sub x hx).1 hxJ))
        (fun x hx ↦ (hp₂_sub x hx).1) (Or.inr hu_nb.1) Set.subset_union_left
        (by rintro e (he | he); exacts [⟨⟨Or.inl he.2.1, Or.inl he.2.2⟩, Or.inl he.2.1⟩,
          hadj_RJ hu_nb.1 he])
        hu_reach fun c h1 h2 ↦ Or.inl (((P.quad c).hasConsecutiveEdge_iff _).mpr
          (add_vertex_hasNoXCrossing P hK J hr_not hu_nb.1 c h1 h2))
  | inr d_u =>
    cases v with
    | inl v₀ =>
      obtain ⟨_, a_u, hau_R, hdu_au⟩ := hu_nb
      let E_H : Set (KiteEdge P) := R_edges ∪ adjEdgesOrig P J r_ref v₀
      have hau_reach : ∀ r ∈ R, (graphOfEdges P E_H).Reachable a_u r := fun r hr ↦
        (robberTerritory_reachable_of_mem P J hau_R hr).mono
          (graphOfEdges_mono P Set.subset_union_left)
      have hv_reach := adjOrig_reachable_R (E_H := E_H) Set.subset_union_left
        Set.subset_union_right hv_nb
      obtain ⟨q', hq'⟩ := exists_isShortestPath (hv_reach a_u hau_R).symm
      obtain ⟨w_v, p₂, hp₂, h_v, hp₂_sub⟩ := strip_last_step_of_isPath (shortcutLiftWalk P q')
        (shortcutLiftWalk_isPath P q')
        (fun h ↦ robberTerritoryVerts_disjoint_H P hr_not a_u hau_R (Sum.inl.inj h ▸ hv_nb.1))
      exact mkCycleDecompWitness P huv p₁ hp₁ hp₁_sub E_H q' hq' p₂ hp₂ hdu_au h_v
        (fun x hx hxJ ↦ (hp₂_sub x hx).2
          (shortcutLiftWalk_add_vertex_inter_subset P hr_not (Or.inl hau_R) q' x
            (hp₂_sub x hx).1 hxJ))
        (fun x hx ↦ (hp₂_sub x hx).1) (Or.inl hau_R) Set.subset_union_left
        (by rintro e (he | he); exacts [⟨⟨Or.inl he.2.1, Or.inl he.2.2⟩, Or.inl he.2.1⟩,
          hadj_RJ hv_nb.1 he])
        hau_reach fun c h1 h2 ↦ Or.inl (((P.quad c).hasConsecutiveEdge_iff _).mpr
          (add_vertex_hasNoXCrossing P hK J hr_not hv_nb.1 c h1 h2))
    | inr d_v =>
      obtain ⟨_, a_u, hau_R, hdu_au⟩ := hu_nb
      obtain ⟨_, b_v, hbv_R, hdv_bv⟩ := hv_nb
      have hau_reach : ∀ r ∈ R, (graphOfEdges P R_edges).Reachable a_u r := fun r hr ↦
        robberTerritory_reachable_of_mem P J hau_R hr
      obtain ⟨q', hq'⟩ := exists_isShortestPath (hau_reach b_v hbv_R)
      exact mkCycleDecompWitness P huv p₁ hp₁ hp₁_sub R_edges q' hq'
        (shortcutLiftWalk P q') (shortcutLiftWalk_isPath P q') hdu_au hdv_bv
        (shortcutLiftWalk_robberTerritory_disjoint P hr_not hau_R q') (fun _ hx ↦ hx)
        (Or.inl hau_R) Subset.rfl (fun _ he ↦ ⟨⟨Or.inl he.2.1, Or.inl he.2.2⟩, Or.inl he.2.1⟩)
        hau_reach fun c h1 h2 ↦ Or.inl (((P.quad c).hasConsecutiveEdge_iff _).mpr
          (robberTerritory_hasNoXCrossing P hK J hr_not c h1 h2))

/-- **Lockstep Auxiliary Cop Guards Dummy Vertices of $P_2$**: when team `T₂` guards `q'` with
auxiliary slot `5` moving in lockstep with `T₁.primaryTarget`, every dummy vertex on `p₂` is
guarded against single-step opposite-endpoint robber transitions from `robberTerritoryVerts`. -/
theorem claim_lockstep_tertiary_cop_path_case (P : PlanarizedOnePlane G)
    {T₁ : TeamSpec G} {s_p t_p : V ⊕ P.C} {p : P.pGraph.Walk s_p t_p} {r_ref : V}
    (hcfg : IsPathConfig P T₁ p r_ref)
    {E_H : Set (KiteEdge P)} (hR_sub_E : robberTerritoryEdges P (walkVerts p) r_ref ⊆ E_H)
    {u_q v_q : V} (q' : (graphOfEdges P E_H).Walk u_q v_q)
    (hq' : IsShortestPath (graphOfEdges P E_H) q')
    (hreach_q : ∀ r ∈ robberTerritoryVerts P (walkVerts p) r_ref,
      (graphOfEdges P E_H).Reachable u_q r)
    (hno_x : ∀ c : P.C, KiteEdge.crossedOne c ∈ E_H → KiteEdge.crossedTwo c ∈ E_H →
      HasConsecutiveEdge (graphOfEdges P E_H) (P.quad c).edgePair ∨
        (P.quad c).IsConsecutive u_q v_q)
    {s₂ t₂ : V ⊕ P.C} (p₂ : P.pGraph.Walk s₂ t₂)
    (hp₂_disj : ∀ x ∈ p₂.support, x ∉ walkVerts p)
    (hp₂_sub_q : ∀ x ∈ p₂.support, x ∈ (shortcutLiftWalk P q').support)
    {r_prev r : V} (hr_prev : r_prev ∈ robberTerritoryVerts P (walkVerts p) r_ref)
    (hadj : G.Adj r_prev r) {c₇ : Fin 7 → V}
    (hsync₂ : (TeamSpec.mk (graphOfEdges P E_H) (graphOfEdges_le P E_H) u_q v_q q' hq'
      T₁.primaryTarget .free).IsSyncedAt c₇ r_prev)
    {d : P.C} (hd_p₂ : .inr d ∈ walkVerts p₂) (hopp_r : (P.quad d).IsOpposite r_prev r) :
    CapturesImmediately G c₇ r := by
  let H := graphOfEdges P E_H
  obtain ⟨e_q, he_q, hcross_q, hfst_q, hsnd_q, hedge_q⟩ :=
    exists_crossed_edge_of_inr_mem_shortcutLiftWalk_support P q' (hp₂_sub_q (.inr d) hd_p₂)
  by_cases hr_in_p : .inl r ∈ walkVerts p
  · have hc₇_5 : c₇ 5 = retractVert T₁.H T₁.p r_prev := hsync₂.aux5_synced
    exact ⟨5, hc₇_5.symm ▸ hcfg.primary_guards_G r_prev hr_prev r hadj hr_in_p⟩
  · obtain ⟨e_r, her_pair, her_cross, her_tr⟩ := exists_crossed_edge_of_isOpposite P hopp_r
    have hdisj_r : Disjoint e_r.traceVerts (walkVerts p) := by
      rw [her_tr, Set.disjoint_left]
      rintro x (rfl | rfl | rfl) hxp
      exacts [robberTerritoryVerts_disjoint_H P hcfg.hr_not r_prev hr_prev hxp,
        hp₂_disj (.inr d) hd_p₂ hxp, hr_in_p hxp]
    have hr_mem_R : r ∈ robberTerritoryVerts P (walkVerts p) r_ref :=
      mem_robberTerritoryVerts_of_adj P hr_prev ⟨e_r, hdisj_r, her_pair⟩
    have he_r_E : e_r ∈ E_H :=
      hR_sub_E (mem_robberTerritoryEdges_of_edgePair hdisj_r her_pair hr_prev hr_mem_R)
    have hadj_H : H.Adj r_prev r := ⟨e_r, he_r_E, her_pair⟩
    refine guard_crossed_edge_on_path (hreach_q r_prev hr_prev) hadj_H hsync₂
      hcross_q hfst_q hsnd_q hedge_q hopp_r fun hne ↦ ?_
    obtain ⟨h1, h2⟩ := both_crossed_mem_of_ne_edgePair he_q he_r_E hcross_q her_cross
      (Ne.symm (her_pair.symm ▸ hne))
    exact (hno_x d h1 h2).imp (((P.quad d).hasConsecutiveEdge_iff H).mp) id

/-- **Multi-Neighbor $\mathbb{P}$-Configuration Transition**: when at least two distinct vertices
of the guarded path `p` have neighbors in the robber territory, taking the first and last such
vertices `u ≠ v` and deploying a second 7-cop team `t₂` along a shortest path `q'` with a lockstep
auxiliary cop transitions the cops into a $\mathbb{C}$-configuration on $D = [P_1, P_2]$ and
strictly enlarges `st.L`. -/
theorem path_case2_step (hconn : G.Connected)
    (P : PlanarizedOnePlane G) (hK : P.HasAllKiteEdges)
    (st : IterationState P) (t₁ : Fin 3) (T₁ : TeamSpec G) {s_p t_p u v : V ⊕ P.C}
    (p : P.pGraph.Walk s_p t_p) (hp : p.IsPath) (hcfg : IsPathConfig P T₁ p st.r_ref)
    (hst_cfg : st.cfg = .path t₁ T₁ p hp hcfg)
    (huv : u ≠ v) (p₁_pre : P.pGraph.Walk s_p u) (p₁ : P.pGraph.Walk u v)
    (p₁_post : P.pGraph.Walk v t_p) (hp_eq : p = p₁_pre.append (p₁.append p₁_post))
    (hu_nb : HasNeighborInRobber P (walkVerts p) st.r_ref u)
    (hv_nb : HasNeighborInRobber P (walkVerts p) st.r_ref v)
    (hfirst_last : ∀ x ∈ p.support,
      HasNeighborInRobber P (walkVerts p) st.r_ref x → x ∈ p₁.support)
    {c₀ : Fin 21 → V} {r₀ : V} (hact₀ : st.Active c₀ r₀)
    (hcont : ∀ (st' : IterationState P) (c' : Fin 21 → V) (r' : V),
      st.L ⊂ st'.L → st'.Active c' r' → G.toDigraph.CopCapturesFrom 1 c' r') :
    G.toDigraph.CopCapturesFrom 1 c₀ r₀ := by
  let J := walkVerts p
  have hst_J : st.cfg.interface = J := by rw [hst_cfg]; rfl
  have hJL : J ⊆ st.L := hst_J ▸ st.hJ_sub
  obtain ⟨E_H, u_q, v_q, q', hq', D, -, -, -, hp₁_verts, hp₂_disj, hp₂_sub_q, hp₂_inl_R,
    hR_sub_E, hE_endR, hreach_q, hno_x⟩ :=
    claim_P1_P2_vertex_disjoint P hK p hp hcfg.hr_not huv p₁_pre p₁ p₁_post hp_eq hu_nb hv_nb
  let H := graphOfEdges P E_H
  have hle : H ≤ G := graphOfEdges_le P E_H
  have hR_le_H : robberTerritory P J st.r_ref ≤ H := graphOfEdges_mono P hR_sub_E
  let T₂ : TeamSpec G :=
    { H := H, hle := hle, u := u_q, v := v_q, p := q', hp := hq',
      aux5 := T₁.primaryTarget, aux6 := .free }
  let t₂ : Fin 3 := otherTeam t₁
  have ht₁₂_ne : t₁ ≠ t₂ := (otherTeam_ne t₁).symm
  have ht₂_free : t₂ ∉ st.cfg.activeTeams := by
    rw [hst_cfg, GuardConfig.activeTeams_path, Set.mem_singleton_iff]; exact otherTeam_ne t₁
  have hval₂_J : T₂.ValidOnStep (robberTerritoryVerts P J st.r_ref)
      (robberTerritory P J st.r_ref).Adj :=
    (T₂.validOnStep_iff _ _).mpr
      ⟨⟨hreach_q, fun _ _ _ _ h ↦ hR_le_H h⟩, hcfg.valid.primaryTarget, trivial⟩
  have hval₂_st : T₂.ValidOnStep st.robberVerts st.robberStep := by
    simpa only [IterationState.robberVerts_def, IterationState.robberStep_def, hst_J]
      using hval₂_J
  refine st.sync_free_team hconn t₂ ht₂_free T₂ hval₂_st hact₀ ?_
  intro c' r_prev' r' hr_prev'_st hr'_st hstep'_st hnocap hsync_cfg hsync₂
  have hr_prev' : r_prev' ∈ robberTerritoryVerts P J st.r_ref := hst_J ▸ hr_prev'_st
  have hr' : r' ∈ robberTerritoryVerts P J st.r_ref := hst_J ▸ hr'_st
  have hstep' : r' = r_prev' ∨ (robberTerritory P J st.r_ref).Adj r_prev' r' := by
    simpa only [IterationState.robberStep_def, hst_J] using hstep'_st
  have hsync₁ : T₁.IsSyncedAt (teamSub c' t₁) r_prev' := by
    simpa only [hst_cfg, GuardConfig.synced_path] using hsync_cfg
  have hp₁_sub_J : walkVerts D.p₁ ⊆ J := by
    rw [hp₁_verts]
    intro x hx
    rw [mem_walkVerts_iff, hp_eq, SimpleGraph.Walk.mem_support_append_iff,
      SimpleGraph.Walk.mem_support_append_iff]
    exact Or.inr (Or.inl hx)
  have hD_sub_Lnew : D.verts ⊆ st.L ∪ walkVerts D.p₂ := fun x hx ↦
    hx.elim (fun h1 ↦ Or.inl (hJL (hp₁_sub_J h1))) Or.inr
  have hLnew_eq : st.L ∪ walkVerts D.p₂ = st.L ∪ D.verts :=
    Set.Subset.antisymm (Set.union_subset Set.subset_union_left
      (fun _ h ↦ Or.inr (Or.inr h))) (Set.union_subset Set.subset_union_left hD_sub_Lnew)
  have hr'_L : r' ∈ robberTerritoryVerts P st.L st.r_ref := st.robberVerts_eq_L ▸ hr'_st
  have hr'_not_L : .inl r' ∉ st.L := robberTerritoryVerts_disjoint_H P st.hr_not r' hr'_L
  have hr_prev'_not_p₂ : .inl r_prev' ∉ walkVerts D.p₂ := fun h ↦
    hsync₂.notMem_support (mem_support_of_inl_mem_shortcutLiftWalk_support P q' (hp₂_sub_q _ h))
  have hr'_not_p₂ : .inl r' ∉ walkVerts D.p₂ := fun hr'₂ ↦ by
    have hr'_q := mem_support_of_inl_mem_shortcutLiftWalk_support P q' (hp₂_sub_q _ hr'₂)
    exact hnocap (capturesImmediately_of_teamSub ⟨⟨2, by decide⟩,
      lemma_five_cops_guard_path_vertex hle hq' (hreach_q r_prev' hr_prev')
        hsync₂.window_eq (hstep'.imp id fun h ↦ hR_le_H h) hr'_q⟩)
  have hr'_not_D : .inl r' ∉ D.verts := fun h ↦
    h.elim (fun h1 ↦ hr'_not_L (hJL (hp₁_sub_J h1))) hr'_not_p₂
  have hr'LD : .inl r' ∉ st.L ∪ D.verts := fun h ↦ h.elim hr'_not_L hr'_not_D
  have hI3_no_r' : ∀ x ∈ st.L \ J, ¬ HasNeighborInRobber P st.L r' x := fun x hx hnb ↦
    st.hI3_no x (by simpa only [hst_J] using hx)
      ((hasNeighborInRobber_iff_of_mem P hr'_L).mp hnb)
  have hcover_r' : ∀ x ∈ J, HasNeighborInRobber P J r' x → x ∈ D.verts := fun x hx hnb ↦ by
    have hx₁ : x ∈ walkVerts p₁ :=
      hfirst_last x hx ((hasNeighborInRobber_iff_of_mem P hr').mp hnb)
    rw [← hp₁_verts] at hx₁; exact Or.inl hx₁
  obtain ⟨hI3_eqD, hI3_noD⟩ := interface_update P hJL hI3_no_r' hcover_r'
    (mem_robberTerritoryVerts_self P (st.L ∪ D.verts) r') hr'LD
  have hRD_sub : robberTerritoryVerts P D.verts r' ⊆ robberTerritoryVerts P J st.r_ref := by
    rw [← hI3_eqD, ← hst_J, ← st.hI3_eq, ← robberTerritoryVerts_eq_of_mem P hr'_L]
    exact robberTerritoryVerts_anti P Set.subset_union_left r'
  have hGD_le : robberTerritory P D.verts r' ≤ robberTerritory P J st.r_ref := by
    rw [← robberTerritory_eq_of_no_extra_neighbor P Set.subset_union_right hr'LD hI3_noD,
      ← hst_J, ← robberTerritory_eq_of_no_extra_neighbor P st.hJ_sub st.hr_not st.hI3_no,
      ← robberTerritory_eq_of_mem P hr'_L]
    exact robberTerritory_anti P Set.subset_union_left r'
  have hcfg_D : IsCycleConfig P T₁ T₂ D r' :=
    { hr_not := hr'_not_D
      valid₁ := hcfg.valid.anti hRD_sub fun _ _ _ _ h ↦ hGD_le h
      valid₂ := hval₂_J.anti hRD_sub fun _ _ _ _ h ↦ hGD_le h
      primary₁_guards_G := fun w_prev hw_prev w hadj _ _ hw₁ _ _ ↦
        hcfg.primary_guards_G w_prev (hRD_sub hw_prev) w hadj (hp₁_sub_J hw₁)
      team₁_guards_dummy := fun w_prev hw_prev w hadj c₇ hsync₇ ⟨d, hd₁, hopp⟩ ↦
        hcfg.team_guards_dummy w_prev (hRD_sub hw_prev) w hadj c₇ hsync₇
          ⟨d, hp₁_sub_J hd₁, hopp⟩
      primary₂_guards_G := fun w_prev hw_prev w _ e he hw₂ hdisj₁ _ ↦ by
        have hw_prev_R : w_prev ∈ robberTerritoryVerts P J st.r_ref := hRD_sub hw_prev
        have hw_R : w ∈ robberTerritoryVerts P J st.r_ref := hp₂_inl_R w hw₂
        have hw_q : w ∈ q'.support :=
          mem_support_of_inl_mem_shortcutLiftWalk_support P q' (hp₂_sub_q _ hw₂)
        have hdisj_J : Disjoint e.traceVerts J := by
          rw [Set.disjoint_left]
          rintro (z | c) hye hyJ
          · exact inl_trace_notMem_of_edgePair he
              (robberTerritoryVerts_disjoint_H P hcfg.hr_not _ hw_prev_R)
              (robberTerritoryVerts_disjoint_H P hcfg.hr_not _ hw_R) hye hyJ
          · have hcross : e.crossing? = some c := (e.mem_traceVerts_inr_iff c).mp hye
            have hadj_cw : P.pGraph.Adj (.inr c) (.inl w_prev) :=
              (Sym2.eq_iff.mp he).elim (fun h1 ↦ h1.1 ▸ e.dummy_adj_fst hcross)
                (fun h2 ↦ h2.2 ▸ e.dummy_adj_snd hcross)
            have hc₁ : .inr c ∈ walkVerts D.p₁ := by
              rw [hp₁_verts]
              exact hfirst_last (.inr c) hyJ ⟨hyJ, w_prev, hw_prev_R, hadj_cw⟩
            exact Set.disjoint_left.mp hdisj₁ hye hc₁
        have he_E : e ∈ E_H :=
          hR_sub_E (mem_robberTerritoryEdges_of_edgePair hdisj_J he hw_prev_R hw_R)
        exact (primary_captures_of_mem_support hq' (hreach_q w_prev hw_prev_R)
          (.inr ⟨e, he_E, he⟩) hw_q).imp id fun h ↦ hle h
      team₂_guards_dummy := fun w_prev hw_prev w hadj c₇ hsync₇ ⟨d, hd₂, hopp⟩ ↦
        claim_lockstep_tertiary_cop_path_case P hcfg hR_sub_E q' hq' hreach_q hno_x D.p₂
          hp₂_disj hp₂_sub_q (hRD_sub hw_prev) hadj hsync₇ hd₂ hopp }
  let st' : IterationState P :=
    { L := st.L ∪ walkVerts D.p₂, r_ref := r', cfg := .cycle t₁ t₂ ht₁₂_ne T₁ T₂ D hcfg_D
      hJ_sub := hD_sub_Lnew, hr_not := hLnew_eq.symm ▸ hr'LD
      hI3_eq := by simpa only [hLnew_eq, GuardConfig.interface_cycle] using hI3_eqD
      hI3_no := fun x hx ↦ by
        rw [GuardConfig.interface_cycle] at hx
        simpa only [hLnew_eq] using hI3_noD x (hLnew_eq ▸ hx) }
  have hw_u_not_L : D.s₂ ∉ st.L := by
    have hwu_p₂ : D.s₂ ∈ D.p₂.support := D.p₂.start_mem_support
    have hwu_notJ : D.s₂ ∉ J := hp₂_disj D.s₂ hwu_p₂
    cases hs₂ : D.s₂ with
    | inl z =>
      have hz_L : z ∈ robberTerritoryVerts P st.L st.r_ref := by
        rw [st.hI3_eq, hst_J]; exact hp₂_inl_R z (hs₂ ▸ hwu_p₂)
      exact robberTerritoryVerts_disjoint_H P st.hr_not z hz_L
    | inr c =>
      intro hcL
      obtain ⟨e, heE, hcross, -⟩ := exists_crossed_edge_of_inr_mem_shortcutLiftWalk_support P q'
        (hp₂_sub_q (.inr c) (hs₂ ▸ hwu_p₂))
      have hnot_c := st.hI3_no (.inr c) ⟨hcL, hst_J ▸ hs₂ ▸ hwu_notJ⟩
      rcases hE_endR e heE with hfst | hsnd
      · exact hnot_c ⟨hcL, e.fst, by rw [st.hI3_eq, hst_J]; exact hfst, e.dummy_adj_fst hcross⟩
      · exact hnot_c ⟨hcL, e.snd, by rw [st.hI3_eq, hst_J]; exact hsnd, e.dummy_adj_snd hcross⟩
  have hssub : st.L ⊂ st'.L :=
    ⟨Set.subset_union_left, fun hsub ↦ hw_u_not_L (hsub (Or.inr D.p₂.start_mem_support))⟩
  obtain ⟨hr_prev'_D, hstep'_D⟩ :=
      robber_step_in_new_interface P D.verts hstep' fun e heJ hp_e ↦ by
    rw [Set.disjoint_left]
    rintro y hye (hy₁ | hy₂)
    · exact Set.disjoint_left.mp heJ.1 hye (hp₁_sub_J hy₁)
    · cases y with
      | inl _ => exact inl_trace_notMem_of_edgePair hp_e hr_prev'_not_p₂ hr'_not_p₂ hye hy₂
      | inr _ =>
        exact hnocap (capturesImmediately_of_teamSub
          (claim_lockstep_tertiary_cop_path_case P hcfg hR_sub_E q' hq' hreach_q hno_x D.p₂
            hp₂_disj hp₂_sub_q hr_prev' (graphOfEdges_le P _ ⟨e, heJ, hp_e⟩) hsync₂ hy₂
            (isOpposite_of_inr_mem_trace hp_e hye)))
  exact hcont st' c' r' hssub ⟨r_prev', hr_prev'_D, hstep'_D, hsync₁, hsync₂⟩

/-- **Master $\mathbb{P}$-Configuration Step**: from any active iteration state whose active
configuration is a $\mathbb{P}$-configuration `.path t₁ T₁ p hp hcfg`, either a single vertex of
`p` has a neighbor in the robber territory (`single_neighbor_step`) or at least two vertices of
`p` have neighbors in the robber territory (`path_case2_step`), in both cases strictly enlarging
`st.L` and maintaining all iteration invariants. -/
theorem path_config_step (hconn : G.Connected)
    (P : PlanarizedOnePlane G) (hK : P.HasAllKiteEdges)
    (st : IterationState P)
    (t₁ : Fin 3) (T₁ : TeamSpec G) {s_p t_p : V ⊕ P.C}
    (p : P.pGraph.Walk s_p t_p) (hp : p.IsPath)
    (hcfg : IsPathConfig P T₁ p st.r_ref)
    (hst_cfg : st.cfg = .path t₁ T₁ p hp hcfg)
    {c₀ : Fin 21 → V} {r₀ : V} (hact₀ : st.Active c₀ r₀)
    (hcont : ∀ (st' : IterationState P) (c' : Fin 21 → V) (r' : V),
      st.L ⊂ st'.L → st'.Active c' r' → G.toDigraph.CopCapturesFrom 1 c' r') :
    G.toDigraph.CopCapturesFrom 1 c₀ r₀ := by
  obtain ⟨a, ha_mem, ha_nb⟩ :=
    exists_hasNeighborInRobber P hconn st.cfg.interface_nonempty st.cfg.hr_not
  by_cases huniq : ∀ x ∈ st.cfg.interface,
      HasNeighborInRobber P st.cfg.interface st.r_ref x → x = a
  · exact single_neighbor_step hconn P hK st (otherTeam t₁)
      (by rw [hst_cfg, GuardConfig.activeTeams_path, Set.mem_singleton_iff]
          exact otherTeam_ne t₁)
      ha_mem ha_nb huniq hact₀ hcont
  · push Not at huniq
    obtain ⟨b, hb_mem, hb_nb, hba⟩ := huniq
    have hst_J : st.cfg.interface = walkVerts p := by rw [hst_cfg]; rfl
    rw [hst_J] at ha_mem ha_nb hb_mem hb_nb
    obtain ⟨u, v, huv, p₁_pre, p₁, p₁_post, hp_eq, hu_nb, hv_nb, hfirst_last⟩ :=
      exists_first_last_subpath p hp ha_mem hb_mem hba.symm ha_nb hb_nb
    exact path_case2_step hconn P hK st t₁ T₁ p hp hcfg hst_cfg huv p₁_pre p₁ p₁_post hp_eq
      hu_nb hv_nb hfirst_last hact₀ hcont

end PathCase2

end Papers.arxiv_2409_16279

end
