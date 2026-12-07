module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luigi Caputi, Carlo Collari, Sabino Di
   Trani, "Multipath matroids, digraph colourings, and the Tutte polynomial", arXiv:2409.14528,
   https://arxiv.org/abs/2409.14528, DOI: https://doi.org/10.1016/j.disc.2026.115320. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Graph.Tree
public import Papers.arxiv_2409_14528.DeletionContraction
public import Papers.arxiv_2409_14528.Components

/-!
# Flowing Colourings, Loops, Reversal, Coloops, and Contraction

This module formalizes the first half of Section 5.2 (*Digraph colourings*) of Luigi Caputi,
Carlo Collari, and Sabino Di Trani, *Multipath matroids, digraph colourings, and the Tutte
polynomial* (`arXiv:2409.14528v1`, *Discrete Mathematics*, 2026):

- General subgraph/component/rank/Tutte helpers for MP-digraphs;
- Remark `rem:colorloop`: vanishing of `\tau_G(k)` on looped digraphs (`rem_colorloop_loop`),
  invariance under edge reversal (`rem_colorloop_reverse`), and multiplicativity across disjoint
  components (`tau_mul_of_disjoint_components`);
- Lemma `lem:treeisth`: coloop characterization in cycle-free MP-digraphs (`lem_treeisth`) and
  coincidence of MP-contraction with classical contraction (`lem_treeisth_classical_contraction`);
- Lemma `lem:colouringcontraction`: contraction identity `\tau_G(k) = (k - 1)\tau_{G/e}(k)` for
  trees along coloops (`lem_colouringcontraction`, `lem_colouringcontraction_int`).

All declarations live strictly inside `namespace Papers.arxiv_2409_14528`.
-/

public section

namespace Papers.arxiv_2409_14528

open Set Matroid Function
open scoped Graph Matroid

namespace MPDigraph

universe u v

variable {V : Type u} {E : Type v}

/-! ### 0. General Helpers -/

/-- Every subgraph of an MP-digraph is again an MP-digraph (via `rmk_circ` and `thm_boom`). -/
theorem isMPDigraph_of_isSubgraph {G H : MPDigraph V E} (hG : G.IsMPDigraph)
    (h : H.IsSubgraph G) : H.IsMPDigraph :=
  (thm_boom H).mp (rmk_circ h ((thm_boom G).mpr hG))

theorem tau_eq_card (G : MPDigraph V E) (k : ℕ) :
    G.tau k = Nat.card (G.FlowingColoring k) := rfl

theorem reverse_isTree_iff (G : MPDigraph V E) : G.reverse.IsTree ↔ G.IsTree := by
  rw [isTree_def, isTree_def, reverse_toGraph G]

theorem delEdge_toGraph (G : MPDigraph V E) (e : E) :
    (G.delEdge e).toGraph = G.toGraph.deleteEdges {e} := by
  refine Graph.ext (by rw [toGraph_vertexSet, Graph.vertexSet_deleteEdges, toGraph_vertexSet,
    delEdge_vertexSet]) fun f x y ↦ ?_
  rw [toGraph_isLink, Graph.deleteEdges_isLink, toGraph_isLink, delEdge_edgeSet, delEdge_src,
    delEdge_tgt, mem_sdiff, mem_singleton_iff]
  tauto

theorem delEdge_isSubgraph (G : MPDigraph V E) (e : E) :
    (G.delEdge e).IsSubgraph G :=
  ⟨by rw [delEdge_vertexSet], by rw [delEdge_edgeSet]; exact Set.sdiff_subset,
   fun a _ ↦ ⟨delEdge_src G e a, delEdge_tgt G e a⟩⟩

private lemma natCard_eq_zero_of_isEmpty {α : Type*} (h : IsEmpty α) : Nat.card α = 0 :=
  Nat.card_eq_zero.mpr (Or.inl h)

theorem tau_of_edgeSet_eq_empty {G : MPDigraph V E} (hE : G.edgeSet = ∅) (k : ℕ) :
    G.tau k = k ^ G.vertexSet.ncard := by
  rw [tau_eq_card]
  have : Finite G.vertexSet := G.vertexSet_finite.to_subtype
  let e : G.FlowingColoring k ≃ (G.vertexSet → Fin k) :=
    { toFun := fun c ↦ c.toFun
      invFun := fun f ↦
        { toFun := f
          ne_of_edge := fun _ ha ↦ (hE ▸ ha).elim
          eq_src_of_same_tgt := fun _ ha ↦ (hE ▸ ha).elim
          eq_tgt_of_same_src := fun _ ha ↦ (hE ▸ ha).elim }
      left_inv := fun _ ↦ FlowingColoring.ext rfl
      right_inv := fun _ ↦ rfl }
  rw [Nat.card_congr e, Nat.card_fun, Nat.card_fin, Nat.card_coe_set_eq]

theorem tau_zero_of_nonempty {G : MPDigraph V E} (hV : G.vertexSet.Nonempty) :
    G.tau 0 = 0 := by
  rw [tau_eq_card]
  obtain ⟨v, hv⟩ := hV
  exact natCard_eq_zero_of_isEmpty ⟨fun c ↦ (c.toFun ⟨v, hv⟩).elim0⟩

/-- Restrict a flowing `k`-colouring of `G` along a subgraph `H ≤ G`. -/
def restrictColoring {H G : MPDigraph V E} (h : H.IsSubgraph G) {k : ℕ}
    (c : G.FlowingColoring k) : H.FlowingColoring k where
  toFun u := c.toFun ⟨u.1, h.1 u.2⟩
  ne_of_edge a ha _ _ := by
    have hne := c.ne_of_edge a (h.2.1 ha) (G.src_mem (h.2.1 ha)) (G.tgt_mem (h.2.1 ha))
    convert hne using 2 <;> exact Subtype.ext (by simp [(h.2.2 a ha).1, (h.2.2 a ha).2])
  eq_src_of_same_tgt a₁ ha₁ a₂ ha₂ ht _ _ := by
    have ht' : G.tgt a₁ = G.tgt a₂ := by rw [← (h.2.2 a₁ ha₁).2, ← (h.2.2 a₂ ha₂).2, ht]
    have hq := c.eq_src_of_same_tgt a₁ (h.2.1 ha₁) a₂ (h.2.1 ha₂) ht'
      (G.src_mem (h.2.1 ha₁)) (G.src_mem (h.2.1 ha₂))
    convert hq using 2 <;> exact Subtype.ext (by simp [(h.2.2 a₁ ha₁).1, (h.2.2 a₂ ha₂).1])
  eq_tgt_of_same_src a₁ ha₁ a₂ ha₂ hs _ _ := by
    have hs' : G.src a₁ = G.src a₂ := by rw [← (h.2.2 a₁ ha₁).1, ← (h.2.2 a₂ ha₂).1, hs]
    have hq := c.eq_tgt_of_same_src a₁ (h.2.1 ha₁) a₂ (h.2.1 ha₂) hs'
      (G.tgt_mem (h.2.1 ha₁)) (G.tgt_mem (h.2.1 ha₂))
    convert hq using 2 <;> exact Subtype.ext (by simp [(h.2.2 a₁ ha₁).2, (h.2.2 a₂ ha₂).2])

@[simp] theorem restrictColoring_apply {H G : MPDigraph V E} (h : H.IsSubgraph G) {k : ℕ}
    (c : G.FlowingColoring k) (u : H.vertexSet) :
    (restrictColoring h c).toFun u = c.toFun ⟨u.1, h.1 u.2⟩ := by
  dsimp only [restrictColoring]

/-- The complement MP-digraph `G \ K` obtained by deleting a connected component `K` of `G`. -/
@[expose] def compComplement (G K : MPDigraph V E) (hK : K.IsConnectedComponentOf G) :
    MPDigraph V E where
  toMultigraph := G.toMultigraph
  vertexSet := G.vertexSet \ K.vertexSet
  edgeSet := G.edgeSet \ K.edgeSet
  vertexSet_finite := G.vertexSet_finite.sdiff
  edgeSet_finite := G.edgeSet_finite.sdiff
  src_mem := fun ⟨he, hne⟩ ↦ ⟨G.src_mem he, fun hs ↦ hne (hK.2.2 _ he (Or.inl hs))⟩
  tgt_mem := fun ⟨he, hne⟩ ↦ ⟨G.tgt_mem he, fun ht ↦ hne (hK.2.2 _ he (Or.inr ht))⟩
  simple_nonloop := fun h₁ h₂ ↦ G.simple_nonloop h₁.1 h₂.1

@[simp] theorem compComplement_vertexSet (G K : MPDigraph V E) (hK : K.IsConnectedComponentOf G) :
    (compComplement G K hK).vertexSet = G.vertexSet \ K.vertexSet := rfl

@[simp] theorem compComplement_edgeSet (G K : MPDigraph V E) (hK : K.IsConnectedComponentOf G) :
    (compComplement G K hK).edgeSet = G.edgeSet \ K.edgeSet := rfl

@[simp] theorem compComplement_src (G K : MPDigraph V E) (hK : K.IsConnectedComponentOf G) (e : E) :
    (compComplement G K hK).src e = G.src e := rfl

@[simp] theorem compComplement_tgt (G K : MPDigraph V E) (hK : K.IsConnectedComponentOf G) (e : E) :
    (compComplement G K hK).tgt e = G.tgt e := rfl

private lemma reachable_stay_of_disjoint {G G₁ G₂ : MPDigraph V E}
    (h1 : G₁.IsSubgraph G) (h2 : G₂.IsSubgraph G)
    (hVdisj : Disjoint G₁.vertexSet G₂.vertexSet)
    (hEunion : G.edgeSet = G₁.edgeSet ∪ G₂.edgeSet) {x y : V}
    (hr : G.toGraph.Reachable x y) (hx : x ∈ G₁.vertexSet) :
    y ∈ G₁.vertexSet ∧ G₁.toGraph.Reachable x y := by
  obtain ⟨_, ⟨w⟩⟩ := Graph.reachable_def.mp hr
  have hwalk : ∀ {a b}, G.toGraph.Walk a b → a ∈ G₁.vertexSet →
      b ∈ G₁.vertexSet ∧ G₁.toGraph.Reachable a b := by
    intro a b w
    induction w with
    | nil => intro ha; exact ⟨ha, Graph.Reachable.refl ((toGraph_vertexSet G₁).superset ha)⟩
    | @cons a b c f hf w' ih =>
      intro ha
      rw [toGraph_isLink] at hf
      rcases hEunion ▸ hf.1 with hf1 | hf2
      · have hlink : G₁.toGraph.IsLink f a b := by
          rw [toGraph_isLink]
          have hst := hf.2
          rw [← (h1.2.2 f hf1).1, ← (h1.2.2 f hf1).2] at hst
          exact ⟨hf1, hst⟩
        have hb : b ∈ G₁.vertexSet := (toGraph_vertexSet G₁).subset hlink.right_mem
        obtain ⟨hc, hbc⟩ := ih hb
        exact ⟨hc, hlink.reachable.trans hbc⟩
      · exfalso
        have hlink : G₂.toGraph.IsLink f a b := by
          rw [toGraph_isLink]
          have hst := hf.2
          rw [← (h2.2.2 f hf2).1, ← (h2.2.2 f hf2).2] at hst
          exact ⟨hf2, hst⟩
        have ha2 : a ∈ G₂.vertexSet := (toGraph_vertexSet G₂).subset hlink.left_mem
        exact Set.disjoint_left.mp hVdisj ha ha2
  exact hwalk w hx

private lemma finite_connectedComponent (G : MPDigraph V E) :
    Finite G.toGraph.toSimpleGraph.ConnectedComponent := by
  have : Finite V(G.toGraph) := by rw [toGraph_vertexSet]; exact G.vertexSet_finite.to_subtype
  exact Finite.of_surjective _ fun C ↦ C.exists_rep

theorem p0_eq_add_of_disjoint_components {G G₁ G₂ : MPDigraph V E}
    (h1 : G₁.IsSubgraph G) (h2 : G₂.IsSubgraph G)
    (hVdisj : Disjoint G₁.vertexSet G₂.vertexSet)
    (hVunion : G.vertexSet = G₁.vertexSet ∪ G₂.vertexSet)
    (hEunion : G.edgeSet = G₁.edgeSet ∪ G₂.edgeSet) :
    G.p0 = G₁.p0 + G₂.p0 := by
  classical
  let toSum : G.toGraph.toSimpleGraph.ConnectedComponent →
      G₁.toGraph.toSimpleGraph.ConnectedComponent ⊕ G₂.toGraph.toSimpleGraph.ConnectedComponent :=
    SimpleGraph.ConnectedComponent.lift
      (fun v ↦
        if hv1 : v.1 ∈ G₁.vertexSet then
          Sum.inl (G₁.toGraph.toSimpleGraph.connectedComponentMk
            ⟨v.1, (toGraph_vertexSet G₁).superset hv1⟩)
        else
          have hv2 : v.1 ∈ G₂.vertexSet := by
            have hv : v.1 ∈ G.vertexSet := (toGraph_vertexSet G).subset v.2
            rw [hVunion] at hv
            exact hv.resolve_left hv1
          Sum.inr (G₂.toGraph.toSimpleGraph.connectedComponentMk
            ⟨v.1, (toGraph_vertexSet G₂).superset hv2⟩))
      (fun v w hvw _ ↦ by
        have hr : G.toGraph.Reachable v.1 w.1 :=
          Graph.toSimpleGraph_reachable_iff.mp hvw.reachable
        split_ifs with hv1 hw1 hw1
        · exact congrArg Sum.inl (Graph.toSimpleGraph_connectedComponentMk_eq_iff.mpr
            (reachable_stay_of_disjoint h1 h2 hVdisj hEunion hr hv1).2)
        · exact absurd (reachable_stay_of_disjoint h1 h2 hVdisj hEunion hr hv1).1 hw1
        · have hv2 : v.1 ∈ G₂.vertexSet := by
            have hv : v.1 ∈ G.vertexSet := (toGraph_vertexSet G).subset v.2
            rw [hVunion] at hv
            exact hv.resolve_left hv1
          have hw2 := (reachable_stay_of_disjoint h2 h1 hVdisj.symm
            (by rw [union_comm]; exact hEunion) hr hv2).1
          exact absurd hw1 (Set.disjoint_right.mp hVdisj hw2)
        · have hv2 : v.1 ∈ G₂.vertexSet := by
            have hv : v.1 ∈ G.vertexSet := (toGraph_vertexSet G).subset v.2
            rw [hVunion] at hv
            exact hv.resolve_left hv1
          exact congrArg Sum.inr (Graph.toSimpleGraph_connectedComponentMk_eq_iff.mpr
            (reachable_stay_of_disjoint h2 h1 hVdisj.symm
              (by rw [union_comm]; exact hEunion) hr hv2).2))
  let mapSub1 : G₁.toGraph.toSimpleGraph.ConnectedComponent →
      G.toGraph.toSimpleGraph.ConnectedComponent :=
    SimpleGraph.ConnectedComponent.lift
      (fun v ↦ G.toGraph.toSimpleGraph.connectedComponentMk
        ⟨v.1, (toGraph_vertexSet G).superset (h1.1 ((toGraph_vertexSet G₁).subset v.2))⟩)
      (fun _ _ hvw _ ↦ Graph.toSimpleGraph_connectedComponentMk_eq_iff.mpr
        ((Graph.toSimpleGraph_reachable_iff.mp hvw.reachable).mono h1.toGraph_le))
  let mapSub2 : G₂.toGraph.toSimpleGraph.ConnectedComponent →
      G.toGraph.toSimpleGraph.ConnectedComponent :=
    SimpleGraph.ConnectedComponent.lift
      (fun v ↦ G.toGraph.toSimpleGraph.connectedComponentMk
        ⟨v.1, (toGraph_vertexSet G).superset (h2.1 ((toGraph_vertexSet G₂).subset v.2))⟩)
      (fun _ _ hvw _ ↦ Graph.toSimpleGraph_connectedComponentMk_eq_iff.mpr
        ((Graph.toSimpleGraph_reachable_iff.mp hvw.reachable).mono h2.toGraph_le))
  let fromSum :
      G₁.toGraph.toSimpleGraph.ConnectedComponent ⊕ G₂.toGraph.toSimpleGraph.ConnectedComponent →
      G.toGraph.toSimpleGraph.ConnectedComponent :=
    Sum.elim mapSub1 mapSub2
  have e : G.toGraph.toSimpleGraph.ConnectedComponent ≃
      G₁.toGraph.toSimpleGraph.ConnectedComponent ⊕ G₂.toGraph.toSimpleGraph.ConnectedComponent :=
    { toFun := toSum
      invFun := fromSum
      left_inv := fun C ↦ by
        induction C using SimpleGraph.ConnectedComponent.ind with | h v =>
        dsimp only [toSum, fromSum, mapSub1, mapSub2]
        rw [SimpleGraph.ConnectedComponent.lift_mk]
        split_ifs with hv1
        · rw [Sum.elim_inl, SimpleGraph.ConnectedComponent.lift_mk]
        · rw [Sum.elim_inr, SimpleGraph.ConnectedComponent.lift_mk]
      right_inv := fun s ↦ by
        rcases s with C₁ | C₂
        · induction C₁ using SimpleGraph.ConnectedComponent.ind with | h v =>
          have hv1 : v.1 ∈ G₁.vertexSet := (toGraph_vertexSet G₁).subset v.2
          dsimp only [toSum, fromSum, mapSub1, mapSub2]
          rw [Sum.elim_inl, SimpleGraph.ConnectedComponent.lift_mk,
            SimpleGraph.ConnectedComponent.lift_mk]
          split_ifs with h
          · rfl
          · exact absurd hv1 h
        · induction C₂ using SimpleGraph.ConnectedComponent.ind with | h v =>
          have hv2 : v.1 ∈ G₂.vertexSet := (toGraph_vertexSet G₂).subset v.2
          have hv1 : v.1 ∉ G₁.vertexSet := Set.disjoint_right.mp hVdisj hv2
          dsimp only [toSum, fromSum, mapSub1, mapSub2]
          rw [Sum.elim_inr, SimpleGraph.ConnectedComponent.lift_mk,
            SimpleGraph.ConnectedComponent.lift_mk]
          split_ifs with h
          · exact absurd h hv1
          · rfl }
  have := finite_connectedComponent G₁
  have := finite_connectedComponent G₂
  rw [p0_def, p0_def, p0_def, Graph.componentCount_eq_natCard_toSimpleGraph,
    Graph.componentCount_eq_natCard_toSimpleGraph,
    Graph.componentCount_eq_natCard_toSimpleGraph, Nat.card_congr e, Nat.card_sum]

theorem p0_eq_one_of_connected {G : MPDigraph V E} (hconn : G.Connected) : G.p0 = 1 := by
  rw [p0_def]; exact Graph.componentCount_eq_one_iff.mpr hconn

theorem p0_eq_zero_of_vertexSet_empty {G : MPDigraph V E} (hV : G.vertexSet = ∅) :
    G.p0 = 0 := by
  rw [p0_def, Graph.componentCount_eq_natCard_toSimpleGraph]
  have hEmpV : IsEmpty V(G.toGraph) :=
    ⟨fun v ↦ by have hv := (toGraph_vertexSet G).subset v.2; rw [hV] at hv; exact hv⟩
  exact natCard_eq_zero_of_isEmpty ⟨fun C ↦ C.ind fun v ↦ hEmpV.false v⟩

theorem p0_pos_of_nonempty {G : MPDigraph V E} (hV : G.vertexSet.Nonempty) : 0 < G.p0 := by
  rw [p0_def, Graph.componentCount_eq_natCard_toSimpleGraph]
  obtain ⟨v, hv⟩ := hV
  have : Nonempty G.toGraph.toSimpleGraph.ConnectedComponent :=
    ⟨G.toGraph.toSimpleGraph.connectedComponentMk ⟨v, (toGraph_vertexSet G).superset hv⟩⟩
  have := finite_connectedComponent G
  exact Nat.card_pos

theorem p0_le_of_isSpanningSubgraph {S G : MPDigraph V E} (hS : S.IsSpanningSubgraph G) :
    G.p0 ≤ S.p0 := by
  rw [p0_def, p0_def, Graph.componentCount_eq_natCard_toSimpleGraph,
    Graph.componentCount_eq_natCard_toSimpleGraph]
  have := finite_connectedComponent S
  let f : S.toGraph.toSimpleGraph.ConnectedComponent →
      G.toGraph.toSimpleGraph.ConnectedComponent :=
    SimpleGraph.ConnectedComponent.lift
      (fun v ↦ G.toGraph.toSimpleGraph.connectedComponentMk
        ⟨v.1, (toGraph_vertexSet G).superset (hS.1.1 ((toGraph_vertexSet S).subset v.2))⟩)
      (fun _ _ hvw _ ↦ Graph.toSimpleGraph_connectedComponentMk_eq_iff.mpr
        ((Graph.toSimpleGraph_reachable_iff.mp hvw.reachable).mono hS.1.toGraph_le))
  refine Nat.card_le_card_of_surjective f fun C ↦ ?_
  induction C using SimpleGraph.ConnectedComponent.ind with | h v =>
  have hvS : v.1 ∈ V(S.toGraph) :=
    (toGraph_vertexSet S).superset (hS.2.symm.subset ((toGraph_vertexSet G).subset v.2))
  refine ⟨S.toGraph.toSimpleGraph.connectedComponentMk ⟨v.1, hvS⟩, ?_⟩
  dsimp only [f]
  rw [SimpleGraph.ConnectedComponent.lift_mk]

theorem subgraph_rank_le {H G : MPDigraph V E} (hG : G.IsMPDigraph)
    (h : H.IsSubgraph G) :
    (H.multipathMatroid (isMPDigraph_of_isSubgraph hG h)).rank ≤
      (G.multipathMatroid hG).rank := by
  have := H.multipathMatroid_finite (isMPDigraph_of_isSubgraph hG h)
  have := G.multipathMatroid_finite hG
  obtain ⟨B, hB⟩ := (H.multipathMatroid (isMPDigraph_of_isSubgraph hG h)).exists_isBase
  have hBind : (G.multipathMatroid hG).Indep B := by
    rw [multipathMatroid_indep_iff]
    exact (h.isMultipathSet_iff ((multipathMatroid_indep_iff _ _ _).mp hB.indep).1).mp
      ((multipathMatroid_indep_iff _ _ _).mp hB.indep)
  have hle := hBind.encard_le_eRank
  rw [hB.encard_eq_eRank, ← Matroid.cast_rank_eq, ← Matroid.cast_rank_eq] at hle
  exact Nat.cast_le.mp hle

theorem multipathMatroid_eq_emptyOn {G : MPDigraph V E} (hG : G.IsMPDigraph)
    (hE : G.edgeSet = ∅) : G.multipathMatroid hG = Matroid.emptyOn E := by
  refine Matroid.ext_indep (by rw [multipathMatroid_ground, hE, Matroid.emptyOn_ground])
    fun I hI ↦ ?_
  rw [multipathMatroid_ground, hE, Set.subset_empty_iff] at hI
  subst hI
  simp [multipathMatroid_indep_iff, isMultipathSet_empty]

theorem rank_eq_zero_of_edgeSet_empty {G : MPDigraph V E} (hG : G.IsMPDigraph)
    (hE : G.edgeSet = ∅) : (G.multipathMatroid hG).rank = 0 := by
  simp [multipathMatroid_eq_emptyOn hG hE, Matroid.rank_def, Matroid.eRank_emptyOn]

theorem tuttePoly_eq_one_of_edgeSet_empty {G : MPDigraph V E} (hG : G.IsMPDigraph)
    (hE : G.edgeSet = ∅) : (G.multipathMatroid hG).tuttePoly = 1 := by
  rw [multipathMatroid_eq_emptyOn hG hE, Matroid.emptyOn_tuttePoly]

/-! ### 1. Remark `rem:colorloop` and Disjoint Component Multiplicativity -/

/-- Remark `rem:colorloop` (loops): if `G` has a loop edge, then `\tau_G(k) = 0` for all `k`. -/
theorem rem_colorloop_loop {G : MPDigraph V E} {e : E} (he : G.IsLoopEdge e) (k : ℕ) :
    G.tau k = 0 := by
  rw [tau_eq_card]
  exact natCard_eq_zero_of_isEmpty ⟨fun c ↦
    c.ne_of_edge e he.1 (G.src_mem he.1) (G.tgt_mem he.1) (by congr 1; exact Subtype.ext he.2)⟩

private def reverseColoring {G : MPDigraph V E} {k : ℕ}
    (c : G.FlowingColoring k) : G.reverse.FlowingColoring k where
  toFun u := c.toFun ⟨u.1, (reverse_vertexSet G).subset u.2⟩
  ne_of_edge a ha _ _ := by
    have ha' : a ∈ G.edgeSet := (reverse_edgeSet G).subset ha
    have hne := c.ne_of_edge a ha' (G.src_mem ha') (G.tgt_mem ha')
    exact Ne.symm (by
      convert hne using 2 <;> exact Subtype.ext (by simp [reverse_src, reverse_tgt]))
  eq_src_of_same_tgt a₁ ha₁ a₂ ha₂ ht _ _ := by
    have ha₁' : a₁ ∈ G.edgeSet := (reverse_edgeSet G).subset ha₁
    have ha₂' : a₂ ∈ G.edgeSet := (reverse_edgeSet G).subset ha₂
    rw [reverse_tgt, reverse_tgt] at ht
    have hq := c.eq_tgt_of_same_src a₁ ha₁' a₂ ha₂' ht (G.tgt_mem ha₁') (G.tgt_mem ha₂')
    convert hq using 2 <;> exact Subtype.ext (by simp [reverse_src])
  eq_tgt_of_same_src a₁ ha₁ a₂ ha₂ hs _ _ := by
    have ha₁' : a₁ ∈ G.edgeSet := (reverse_edgeSet G).subset ha₁
    have ha₂' : a₂ ∈ G.edgeSet := (reverse_edgeSet G).subset ha₂
    rw [reverse_src, reverse_src] at hs
    have hq := c.eq_src_of_same_tgt a₁ ha₁' a₂ ha₂' hs (G.src_mem ha₁') (G.src_mem ha₂')
    convert hq using 2 <;> exact Subtype.ext (by simp [reverse_tgt])

/-- Remark `rem:colorloop` (edge reversal): `\tau_{G^{\mathrm{op}}}(k) = \tau_G(k)`. -/
theorem rem_colorloop_reverse (G : MPDigraph V E) (k : ℕ) :
    G.reverse.tau k = G.tau k := by
  rw [tau_eq_card, tau_eq_card]
  let e : G.reverse.FlowingColoring k ≃ G.FlowingColoring k :=
    { toFun := fun c ↦
        { toFun := fun u ↦ c.toFun ⟨u.1, (reverse_vertexSet G).superset u.2⟩
          ne_of_edge := fun a ha _ _ ↦ by
            have ha' : a ∈ G.reverse.edgeSet := (reverse_edgeSet G).superset ha
            have hne := c.ne_of_edge a ha' (G.reverse.src_mem ha') (G.reverse.tgt_mem ha')
            exact Ne.symm (by
              convert hne using 2 <;> exact Subtype.ext (by simp [reverse_src, reverse_tgt]))
          eq_src_of_same_tgt := fun a₁ ha₁ a₂ ha₂ ht _ _ ↦ by
            have ha₁' : a₁ ∈ G.reverse.edgeSet := (reverse_edgeSet G).superset ha₁
            have ha₂' : a₂ ∈ G.reverse.edgeSet := (reverse_edgeSet G).superset ha₂
            have ht' : G.reverse.src a₁ = G.reverse.src a₂ := by simp [reverse_src, ht]
            have hq := c.eq_tgt_of_same_src a₁ ha₁' a₂ ha₂' ht'
              (G.reverse.tgt_mem ha₁') (G.reverse.tgt_mem ha₂')
            convert hq using 2 <;> exact Subtype.ext (by simp [reverse_tgt])
          eq_tgt_of_same_src := fun a₁ ha₁ a₂ ha₂ hs _ _ ↦ by
            have ha₁' : a₁ ∈ G.reverse.edgeSet := (reverse_edgeSet G).superset ha₁
            have ha₂' : a₂ ∈ G.reverse.edgeSet := (reverse_edgeSet G).superset ha₂
            have hs' : G.reverse.tgt a₁ = G.reverse.tgt a₂ := by simp [reverse_tgt, hs]
            have hq := c.eq_src_of_same_tgt a₁ ha₁' a₂ ha₂' hs'
              (G.reverse.src_mem ha₁') (G.reverse.src_mem ha₂')
            convert hq using 2 <;> exact Subtype.ext (by simp [reverse_src]) }
      invFun := reverseColoring
      left_inv := fun _ ↦ FlowingColoring.ext rfl
      right_inv := fun _ ↦ FlowingColoring.ext rfl }
  exact Nat.card_congr e

/-- Multiplicativity of `\tau_G(k)` across two vertex-disjoint subgraphs partitioning `V(G)` and
`E(G)`. -/
theorem tau_mul_of_disjoint_components {G G₁ G₂ : MPDigraph V E}
    (h1 : G₁.IsSubgraph G) (h2 : G₂.IsSubgraph G)
    (hVdisj : Disjoint G₁.vertexSet G₂.vertexSet)
    (hVunion : G.vertexSet = G₁.vertexSet ∪ G₂.vertexSet)
    (hEunion : G.edgeSet = G₁.edgeSet ∪ G₂.edgeSet) (k : ℕ) :
    G.tau k = G₁.tau k * G₂.tau k := by
  classical
  rw [tau_eq_card, tau_eq_card, tau_eq_card]
  have h1src : ∀ {e}, e ∈ G₁.edgeSet → G.src e ∈ G₁.vertexSet := fun he ↦ by
    rw [← (h1.2.2 _ he).1]; exact G₁.src_mem he
  have h1tgt : ∀ {e}, e ∈ G₁.edgeSet → G.tgt e ∈ G₁.vertexSet := fun he ↦ by
    rw [← (h1.2.2 _ he).2]; exact G₁.tgt_mem he
  have h2src : ∀ {e}, e ∈ G₂.edgeSet → G.src e ∈ G₂.vertexSet := fun he ↦ by
    rw [← (h2.2.2 _ he).1]; exact G₂.src_mem he
  have h2tgt : ∀ {e}, e ∈ G₂.edgeSet → G.tgt e ∈ G₂.vertexSet := fun he ↦ by
    rw [← (h2.2.2 _ he).2]; exact G₂.tgt_mem he
  let glue : G₁.FlowingColoring k × G₂.FlowingColoring k → G.FlowingColoring k := fun ⟨c₁, c₂⟩ ↦
    { toFun := fun u ↦
        if hu1 : u.1 ∈ G₁.vertexSet then c₁.toFun ⟨u.1, hu1⟩
        else c₂.toFun ⟨u.1, (hVunion ▸ u.2 : u.1 ∈ G₁.vertexSet ∪ G₂.vertexSet).resolve_left hu1⟩
      ne_of_edge := fun a ha _ _ ↦ by
        rcases hEunion ▸ ha with ha1 | ha2
        · have hs1 := h1src ha1; have ht1 := h1tgt ha1
          dsimp only; split_ifs
          have hne := c₁.ne_of_edge a ha1 (G₁.src_mem ha1) (G₁.tgt_mem ha1)
          convert hne using 2 <;> exact Subtype.ext (by simp [(h1.2.2 a ha1).1, (h1.2.2 a ha1).2])
        · have hs1 : G.src a ∉ G₁.vertexSet := Set.disjoint_right.mp hVdisj (h2src ha2)
          have ht1 : G.tgt a ∉ G₁.vertexSet := Set.disjoint_right.mp hVdisj (h2tgt ha2)
          dsimp only; split_ifs
          have hne := c₂.ne_of_edge a ha2 (G₂.src_mem ha2) (G₂.tgt_mem ha2)
          convert hne using 2 <;> exact Subtype.ext (by simp [(h2.2.2 a ha2).1, (h2.2.2 a ha2).2])
      eq_src_of_same_tgt := fun a₁ ha₁ a₂ ha₂ ht _ _ ↦ by
        rcases hEunion ▸ ha₁ with h1a | h2a <;> rcases hEunion ▸ ha₂ with h1b | h2b
        · have hs1 := h1src h1a; have hs2 := h1src h1b; dsimp only; split_ifs
          have ht1 : G₁.tgt a₁ = G₁.tgt a₂ := by rw [(h1.2.2 a₁ h1a).2, (h1.2.2 a₂ h1b).2, ht]
          have hq := c₁.eq_src_of_same_tgt a₁ h1a a₂ h1b ht1 (G₁.src_mem h1a) (G₁.src_mem h1b)
          convert hq using 2 <;> exact Subtype.ext (by simp [(h1.2.2 a₁ h1a).1, (h1.2.2 a₂ h1b).1])
        · exact absurd (ht ▸ h1tgt h1a) (Set.disjoint_right.mp hVdisj (h2tgt h2b))
        · exact absurd (ht.symm ▸ h1tgt h1b) (Set.disjoint_right.mp hVdisj (h2tgt h2a))
        · have hs1 : G.src a₁ ∉ G₁.vertexSet := Set.disjoint_right.mp hVdisj (h2src h2a)
          have hs2 : G.src a₂ ∉ G₁.vertexSet := Set.disjoint_right.mp hVdisj (h2src h2b)
          dsimp only; split_ifs
          have ht2 : G₂.tgt a₁ = G₂.tgt a₂ := by rw [(h2.2.2 a₁ h2a).2, (h2.2.2 a₂ h2b).2, ht]
          have hq := c₂.eq_src_of_same_tgt a₁ h2a a₂ h2b ht2 (G₂.src_mem h2a) (G₂.src_mem h2b)
          convert hq using 2 <;> exact Subtype.ext (by simp [(h2.2.2 a₁ h2a).1, (h2.2.2 a₂ h2b).1])
      eq_tgt_of_same_src := fun a₁ ha₁ a₂ ha₂ hs _ _ ↦ by
        rcases hEunion ▸ ha₁ with h1a | h2a <;> rcases hEunion ▸ ha₂ with h1b | h2b
        · have ht1 := h1tgt h1a; have ht2 := h1tgt h1b; dsimp only; split_ifs
          have hs1 : G₁.src a₁ = G₁.src a₂ := by rw [(h1.2.2 a₁ h1a).1, (h1.2.2 a₂ h1b).1, hs]
          have hq := c₁.eq_tgt_of_same_src a₁ h1a a₂ h1b hs1 (G₁.tgt_mem h1a) (G₁.tgt_mem h1b)
          convert hq using 2 <;> exact Subtype.ext (by simp [(h1.2.2 a₁ h1a).2, (h1.2.2 a₂ h1b).2])
        · exact absurd (hs ▸ h1src h1a) (Set.disjoint_right.mp hVdisj (h2src h2b))
        · exact absurd (hs.symm ▸ h1src h1b) (Set.disjoint_right.mp hVdisj (h2src h2a))
        · have ht1 : G.tgt a₁ ∉ G₁.vertexSet := Set.disjoint_right.mp hVdisj (h2tgt h2a)
          have ht2 : G.tgt a₂ ∉ G₁.vertexSet := Set.disjoint_right.mp hVdisj (h2tgt h2b)
          dsimp only; split_ifs
          have hs2 : G₂.src a₁ = G₂.src a₂ := by rw [(h2.2.2 a₁ h2a).1, (h2.2.2 a₂ h2b).1, hs]
          have hq := c₂.eq_tgt_of_same_src a₁ h2a a₂ h2b hs2 (G₂.tgt_mem h2a) (G₂.tgt_mem h2b)
          convert hq using 2 <;>
            exact Subtype.ext (by simp [(h2.2.2 a₁ h2a).2, (h2.2.2 a₂ h2b).2]) }
  let e : G.FlowingColoring k ≃ G₁.FlowingColoring k × G₂.FlowingColoring k :=
    { toFun := fun c ↦ (restrictColoring h1 c, restrictColoring h2 c)
      invFun := glue
      left_inv := fun c ↦ FlowingColoring.ext (funext fun ⟨u, hu⟩ ↦ by
        dsimp only [glue, restrictColoring]; split_ifs <;> rfl)
      right_inv := fun ⟨c₁, c₂⟩ ↦ Prod.ext
        (FlowingColoring.ext (funext fun ⟨u, hu⟩ ↦ by
          dsimp only [glue, restrictColoring]; split_ifs; rfl))
        (FlowingColoring.ext (funext fun ⟨u, hu⟩ ↦ by
          have hu1 : u ∉ G₁.vertexSet := Set.disjoint_right.mp hVdisj hu
          dsimp only [glue, restrictColoring]; split_ifs; rfl)) }
  rw [Nat.card_congr e, Nat.card_prod]

/-! ### 2. Lemma `lem:treeisth` and MP-Contraction Helpers -/

/-- A digraph with no coherently oriented cycle subgraph is loopless (since a single loop spans a
coherently oriented 1-cycle). -/
theorem loopless_of_no_coherentCycle {G : MPDigraph V E}
    (hnoCyc : ∀ C : MPDigraph V E, C.IsSubgraph G → ¬ C.IsCoherentCycleGraph) :
    G.Loopless := by
  intro e he hst
  let C := G.edgeSpan {e}
  have hCV : C.vertexSet = {G.src e} := by
    ext x
    simp only [C, edgeSpan_vertexSet, mem_inter_iff, mem_singleton_iff, Set.mem_ofPred_eq]
    exact ⟨fun ⟨_, _, ⟨_, hf⟩, h⟩ ↦ by subst hf; rcases h with rfl | rfl; exacts [rfl, hst.symm],
      fun hx ↦ hx ▸ ⟨G.src_mem he, e, ⟨he, rfl⟩, Or.inl rfl⟩⟩
  have hCE : C.edgeSet = {e} := by ext f; simp [C, edgeSpan_edgeSet, he]
  have hCcyc : C.IsCoherentCycleGraph := by
    refine ⟨⟨G.src e, by rw [hCV]; exact mem_singleton _⟩, ?_, fun x hx ↦ ?_⟩
    · rw [connected_iff_forall_reachable]
      refine ⟨⟨G.src e, by rw [hCV]; exact mem_singleton _⟩, fun x y hx hy ↦ ?_⟩
      rw [hCV, mem_singleton_iff] at hx hy; subst hx; subst hy
      exact Graph.Reachable.refl (by rw [toGraph_vertexSet, hCV]; exact mem_singleton _)
    · rw [hCV, mem_singleton_iff] at hx; subst hx
      have hout : C.outEdges (G.src e) = {e} := by
        ext f; rw [mem_outEdges, hCE, mem_singleton_iff, edgeSpan_src]
        exact ⟨And.left, fun h ↦ ⟨h, h ▸ rfl⟩⟩
      have hin : C.inEdges (G.src e) = {e} := by
        ext f; rw [mem_inEdges, hCE, mem_singleton_iff, edgeSpan_tgt]
        exact ⟨And.left, fun h ↦ ⟨h, h ▸ hst.symm⟩⟩
      rw [outdeg_def, indeg_def, hout, hin, ncard_singleton]
      exact ⟨rfl, rfl⟩
  exact hnoCyc C (G.edgeSpan_isSubgraph {e}) hCcyc

/-- Every forest has no coherently oriented cycle subgraph. -/
theorem no_coherentCycle_of_isForest {G : MPDigraph V E} (hF : G.IsForest) :
    ∀ C : MPDigraph V E, C.IsSubgraph G → ¬ C.IsCoherentCycleGraph := by
  intro C hC hCcyc
  have hCF : C.toGraph.IsForest := hF.anti hC.toGraph_le
  have hCT : C.toGraph.IsTree := (Graph.isTree_def _).mpr ⟨hCcyc.2.1, hCF⟩
  have : Finite V(C.toGraph) := by rw [toGraph_vertexSet]; exact C.vertexSet_finite.to_subtype
  have hcard := hCT.ncard_vertexSet_eq_ncard_edgeSet_add_one
  rw [toGraph_vertexSet, toGraph_edgeSet] at hcard
  have hbij : BijOn C.src C.edgeSet C.vertexSet := by
    refine ⟨fun e he ↦ C.src_mem he, fun e₁ he₁ e₂ he₂ hs ↦ ?_, fun x hx ↦ ?_⟩
    · have hout : C.outdeg (C.src e₁) ≤ 1 := by rw [(hCcyc.2.2 _ (C.src_mem he₁)).1]
      exact (outdeg_le_one_iff C _).mp hout e₁ he₁ e₂ he₂ rfl hs.symm
    · exact (C.outdeg_pos_iff x).mp (by rw [(hCcyc.2.2 x hx).1]; exact Nat.zero_lt_one)
  have heq : C.edgeSet.ncard = C.vertexSet.ncard :=
    Set.ncard_congr (fun e _ ↦ C.src e) (fun _ he ↦ C.src_mem he)
      (fun e₁ e₂ he₁ he₂ hs ↦ hbij.injOn he₁ he₂ hs)
      (fun x hx ↦ let ⟨e, he, hxe⟩ := hbij.surjOn hx; ⟨e, he, hxe⟩)
  omega

/-- Lemma `lem:treeisth` (coloop criterion): in an MP-digraph `G` without coherently oriented
cycles, an edge `e ∈ E(G)` is a coloop of `M_G` iff `outdeg_G(src e) ≤ 1` and
`indeg_G(tgt e) ≤ 1`. -/
theorem lem_treeisth {G : MPDigraph V E} (hG : G.IsMPDigraph)
    (hnoCyc : ∀ C : MPDigraph V E, C.IsSubgraph G → ¬ C.IsCoherentCycleGraph)
    {e : E} (he : e ∈ G.edgeSet) :
    (G.multipathMatroid hG).IsColoop e ↔ G.outdeg (G.src e) ≤ 1 ∧ G.indeg (G.tgt e) ≤ 1 := by
  have hloop : G.Loopless := loopless_of_no_coherentCycle hnoCyc
  have := G.multipathMatroid_finite hG
  constructor
  · intro hcol
    have hcontra : ∀ {f : E}, f ∈ G.edgeSet → f ≠ e →
        (G.src f = G.src e ∨ G.tgt f = G.tgt e) → False := by
      intro f hf hfe hst
      have hfind : (G.multipathMatroid hG).Indep {f} := by
        rw [multipathMatroid_indep_iff, isMultipathSet_singleton_iff]; exact ⟨hf, hloop f hf⟩
      obtain ⟨B, hB, hfB⟩ := hfind.exists_isBase_superset
      have hBmp : G.IsMultipathSet B := (multipathMatroid_indep_iff G hG B).mp hB.indep
      have heB : e ∈ B := hcol.mem_of_isBase hB
      rcases hst with hs | ht
      · have houtB := (hBmp.2.2.1 (G.src e) (by rw [restrictEdges_vertexSet]; exact G.src_mem he)).1
        exact hfe ((outdeg_le_one_iff _ _).mp houtB
          f (by rw [restrictEdges_edgeSet]; exact ⟨hf, hfB (mem_singleton f)⟩)
          e (by rw [restrictEdges_edgeSet]; exact ⟨he, heB⟩)
          (by rw [restrictEdges_src]; exact hs) (by rw [restrictEdges_src]))
      · have hinB := (hBmp.2.2.1 (G.tgt e) (by rw [restrictEdges_vertexSet]; exact G.tgt_mem he)).2
        exact hfe ((indeg_le_one_iff _ _).mp hinB
          f (by rw [restrictEdges_edgeSet]; exact ⟨hf, hfB (mem_singleton f)⟩)
          e (by rw [restrictEdges_edgeSet]; exact ⟨he, heB⟩)
          (by rw [restrictEdges_tgt]; exact ht) (by rw [restrictEdges_tgt]))
    refine ⟨(outdeg_le_one_iff G _).mpr fun a₁ ha₁ a₂ ha₂ hs₁ hs₂ ↦ ?_,
      (indeg_le_one_iff G _).mpr fun a₁ ha₁ a₂ ha₂ ht₁ ht₂ ↦ ?_⟩
    · by_contra hne
      by_cases h1 : a₁ = e
      · exact hcontra ha₂ (fun h ↦ hne (h1.trans h.symm)) (Or.inl hs₂)
      · exact hcontra ha₁ h1 (Or.inl hs₁)
    · by_contra hne
      by_cases h1 : a₁ = e
      · exact hcontra ha₂ (fun h ↦ hne (h1.trans h.symm)) (Or.inr ht₂)
      · exact hcontra ha₁ h1 (Or.inr ht₁)
  · rintro ⟨hout, hin⟩
    have hins : ∀ I : Set E, (G.multipathMatroid hG).Indep I →
        (G.multipathMatroid hG).Indep (insert e I) := by
      intro I hI
      rw [multipathMatroid_indep_iff] at hI ⊢
      refine ⟨insert_subset he hI.1,
        (G.restrictEdges_isSpanningSubgraph (insert e I)).1.loopless hloop, fun x hx ↦ ?_,
        fun C hC hCcyc ↦ hnoCyc C (hC.trans (G.restrictEdges_isSpanningSubgraph _).1) hCcyc⟩
      rw [restrictEdges_vertexSet] at hx
      refine ⟨(outdeg_le_one_iff _ _).mpr fun a₁ ha₁ a₂ ha₂ hs₁ hs₂ ↦ ?_,
        (indeg_le_one_iff _ _).mpr fun a₁ ha₁ a₂ ha₂ ht₁ ht₂ ↦ ?_⟩
      · rw [restrictEdges_edgeSet] at ha₁ ha₂; rw [restrictEdges_src] at hs₁ hs₂
        by_cases hxs : x = G.src e
        · subst hxs; exact (outdeg_le_one_iff G _).mp hout a₁ ha₁.1 a₂ ha₂.1 hs₁ hs₂
        · have ha₁I := ha₁.2.resolve_left fun h ↦ hxs (hs₁.symm.trans (congrArg G.src h))
          have ha₂I := ha₂.2.resolve_left fun h ↦ hxs (hs₂.symm.trans (congrArg G.src h))
          have hxR : x ∈ (G.restrictEdges I).vertexSet := by rw [restrictEdges_vertexSet]; exact hx
          exact (outdeg_le_one_iff _ _).mp (hI.2.2.1 x hxR).1
            a₁ (by rw [restrictEdges_edgeSet]; exact ⟨ha₁.1, ha₁I⟩)
            a₂ (by rw [restrictEdges_edgeSet]; exact ⟨ha₂.1, ha₂I⟩)
            (by rw [restrictEdges_src]; exact hs₁) (by rw [restrictEdges_src]; exact hs₂)
      · rw [restrictEdges_edgeSet] at ha₁ ha₂; rw [restrictEdges_tgt] at ht₁ ht₂
        by_cases hxt : x = G.tgt e
        · subst hxt; exact (indeg_le_one_iff G _).mp hin a₁ ha₁.1 a₂ ha₂.1 ht₁ ht₂
        · have ha₁I := ha₁.2.resolve_left fun h ↦ hxt (ht₁.symm.trans (congrArg G.tgt h))
          have ha₂I := ha₂.2.resolve_left fun h ↦ hxt (ht₂.symm.trans (congrArg G.tgt h))
          exact (indeg_le_one_iff _ _).mp (hI.2.2.1 x (by rw [restrictEdges_vertexSet]; exact hx)).2
            a₁ (by rw [restrictEdges_edgeSet]; exact ⟨ha₁.1, ha₁I⟩)
            a₂ (by rw [restrictEdges_edgeSet]; exact ⟨ha₂.1, ha₂I⟩)
            (by rw [restrictEdges_tgt]; exact ht₁) (by rw [restrictEdges_tgt]; exact ht₂)
    rw [Matroid.isColoop_iff_forall_mem_isBase]
    intro B hB
    rw [hB.eq_of_subset_indep (hins B hB.indep) (subset_insert e B)]
    exact mem_insert e B

/-- Lemma `lem:treeisth` (classical contraction): when `e` is a coloop of `M_G` in a cycle-free
MP-digraph `G`, MP-contraction `G.mpContract e` coincides with classical contraction of `e` and is
loopless. -/
theorem lem_treeisth_classical_contraction [DecidableEq V] {G : MPDigraph V E}
    (hG : G.IsMPDigraph)
    (hnoCyc : ∀ C : MPDigraph V E, C.IsSubgraph G → ¬ C.IsCoherentCycleGraph)
    {e : E} (he : e ∈ G.edgeSet) (hcol : (G.multipathMatroid hG).IsColoop e) :
    (∀ a ∈ (G.mpContract e).edgeSet,
      (G.mpContract e).src a =
        (if G.src a = G.src e ∨ G.src a = G.tgt e then none else some (G.src a)) ∧
      (G.mpContract e).tgt a =
        (if G.tgt a = G.src e ∨ G.tgt a = G.tgt e then none else some (G.tgt a))) ∧
    (G.mpContract e).Loopless := by
  have hloop : G.Loopless := loopless_of_no_coherentCycle hnoCyc
  obtain ⟨hout, hin⟩ := (lem_treeisth hG hnoCyc he).mp hcol
  have hformula : ∀ a ∈ (G.mpContract e).edgeSet,
      (G.mpContract e).src a =
        (if G.src a = G.src e ∨ G.src a = G.tgt e then none else some (G.src a)) ∧
      (G.mpContract e).tgt a =
        (if G.tgt a = G.src e ∨ G.tgt a = G.tgt e then none else some (G.tgt a)) := by
    intro a ha
    rw [mpContract_edgeSet, mem_sdiff, mem_singleton_iff] at ha
    have hsa : G.src a ≠ G.src e := fun hs ↦
      ha.2 ((outdeg_le_one_iff G _).mp hout a ha.1 e he hs rfl)
    have hta : G.tgt a ≠ G.tgt e := fun ht ↦
      ha.2 ((indeg_le_one_iff G _).mp hin a ha.1 e he ht rfl)
    constructor
    · split_ifs with h
      · exact mpContract_src_eq_none G e a (by tauto)
      · push Not at h; exact mpContract_src_eq_some G e a hsa h.2 hta
    · split_ifs with h
      · exact mpContract_tgt_eq_none G e a (by tauto)
      · push Not at h; exact mpContract_tgt_eq_some G e a hsa h.1 hta
  refine ⟨hformula, fun a ha hst ↦ ?_⟩
  obtain ⟨hsrc, htgt⟩ := hformula a ha
  rw [mpContract_edgeSet, mem_sdiff, mem_singleton_iff] at ha
  have hsa : G.src a ≠ G.src e := fun hs ↦
    ha.2 ((outdeg_le_one_iff G _).mp hout a ha.1 e he hs rfl)
  have hta : G.tgt a ≠ G.tgt e := fun ht ↦
    ha.2 ((indeg_le_one_iff G _).mp hin a ha.1 e he ht rfl)
  rw [hsrc, htgt] at hst
  split_ifs at hst with h1 h2 h2
  · have hsw : G.src a = G.tgt e := h1.resolve_left hsa
    have htv : G.tgt a = G.src e := h2.resolve_right hta
    let C := G.edgeSpan {e, a}
    have hCE : C.edgeSet = {e, a} := by
      ext f; simp only [C, edgeSpan_edgeSet, mem_inter_iff, mem_insert_iff, mem_singleton_iff]
      exact ⟨And.right, fun h ↦ ⟨by rcases h with rfl | rfl; exacts [he, ha.1], h⟩⟩
    have hCV : C.vertexSet = {G.src e, G.tgt e} := by
      ext x
      simp only [C, edgeSpan_vertexSet, mem_inter_iff, mem_insert_iff, mem_singleton_iff,
        Set.mem_ofPred_eq]
      constructor
      · rintro ⟨_, f, ⟨_, rfl | rfl⟩, h⟩
        · exact h.imp Eq.symm Eq.symm
        · rw [hsw, htv] at h; exact h.symm.imp Eq.symm Eq.symm
      · rintro (rfl | rfl)
        · exact ⟨G.src_mem he, e, ⟨he, Or.inl rfl⟩, Or.inl rfl⟩
        · exact ⟨G.tgt_mem he, e, ⟨he, Or.inl rfl⟩, Or.inr rfl⟩
    have hvw : G.src e ≠ G.tgt e := hloop e he
    have hCcyc : C.IsCoherentCycleGraph := by
      refine ⟨⟨G.src e, by rw [hCV]; exact mem_insert _ _⟩, ?_, fun x hx ↦ ?_⟩
      · rw [connected_iff_forall_reachable]
        refine ⟨⟨G.src e, by rw [hCV]; exact mem_insert _ _⟩, fun x y hx hy ↦ ?_⟩
        have hlink : C.toGraph.IsLink e (G.src e) (G.tgt e) := by
          rw [toGraph_isLink, hCE, edgeSpan_src, edgeSpan_tgt]
          exact ⟨Or.inl rfl, Or.inl ⟨rfl, rfl⟩⟩
        rw [hCV, mem_insert_iff, mem_singleton_iff] at hx hy
        rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
        · exact Graph.Reachable.refl hlink.left_mem
        · exact hlink.reachable
        · exact hlink.symm.reachable
        · exact Graph.Reachable.refl hlink.right_mem
      · rw [hCV, mem_insert_iff, mem_singleton_iff] at hx
        rcases hx with rfl | rfl
        · have houtC : C.outEdges (G.src e) = {e} := by
            ext f; rw [mem_outEdges, hCE, mem_insert_iff, mem_singleton_iff, edgeSpan_src]
            exact ⟨fun ⟨hf, hs⟩ ↦ hf.resolve_right (fun h ↦ hsa (h ▸ hs)),
              fun h ↦ ⟨Or.inl h, h ▸ rfl⟩⟩
          have hinC : C.inEdges (G.src e) = {a} := by
            ext f; rw [mem_inEdges, hCE, mem_insert_iff, mem_singleton_iff, edgeSpan_tgt]
            exact ⟨fun ⟨hf, ht⟩ ↦ hf.resolve_left (fun h ↦ hvw (h ▸ ht).symm),
              fun h ↦ ⟨Or.inr h, h ▸ htv⟩⟩
          rw [outdeg_def, indeg_def, houtC, hinC, ncard_singleton, ncard_singleton]
          exact ⟨rfl, rfl⟩
        · have houtC : C.outEdges (G.tgt e) = {a} := by
            ext f; rw [mem_outEdges, hCE, mem_insert_iff, mem_singleton_iff, edgeSpan_src]
            exact ⟨fun ⟨hf, hs⟩ ↦ hf.resolve_left (fun h ↦ hvw (h ▸ hs)),
              fun h ↦ ⟨Or.inr h, h ▸ hsw⟩⟩
          have hinC : C.inEdges (G.tgt e) = {e} := by
            ext f; rw [mem_inEdges, hCE, mem_insert_iff, mem_singleton_iff, edgeSpan_tgt]
            exact ⟨fun ⟨hf, ht⟩ ↦ hf.resolve_right (fun h ↦ hta (h ▸ ht)),
              fun h ↦ ⟨Or.inl h, h ▸ rfl⟩⟩
          rw [outdeg_def, indeg_def, houtC, hinC, ncard_singleton, ncard_singleton]
          exact ⟨rfl, rfl⟩
    exact hnoCyc C (G.edgeSpan_isSubgraph {e, a}) hCcyc
  · exact hloop a ha.1 (Option.some.inj hst)

theorem connected_mpContract_of_isColoop [DecidableEq V] {G : MPDigraph V E}
    (hG : G.IsMPDigraph)
    (hnoCyc : ∀ C : MPDigraph V E, C.IsSubgraph G → ¬ C.IsCoherentCycleGraph)
    (hconn : G.Connected) {e : E} (he : e ∈ G.edgeSet)
    (hcol : (G.multipathMatroid hG).IsColoop e) :
    (G.mpContract e).Connected := by
  have hcl := (lem_treeisth_classical_contraction hG hnoCyc he hcol).1
  let π : V → Option V := fun x ↦ if x = G.src e ∨ x = G.tgt e then none else some x
  have hπ_mem : ∀ x ∈ G.vertexSet, π x ∈ (G.mpContract e).vertexSet := by
    intro x hx; dsimp only [π]; rw [mpContract_vertexSet]
    split_ifs with h
    · exact mem_insert none _
    · push Not at h
      exact mem_insert_of_mem none (mem_image_of_mem some ⟨hx, by simp [h.1, h.2]⟩)
  have hπ_reach : ∀ {x y}, G.toGraph.Reachable x y →
      (G.mpContract e).toGraph.Reachable (π x) (π y) := by
    intro x y hr
    obtain ⟨_, ⟨w⟩⟩ := Graph.reachable_def.mp hr
    have hwalk : ∀ {a b}, G.toGraph.Walk a b → a ∈ G.vertexSet →
        (G.mpContract e).toGraph.Reachable (π a) (π b) := by
      intro a b w
      induction w with
      | nil =>
        intro ha
        exact Graph.Reachable.refl ((toGraph_vertexSet (G.mpContract e)).superset (hπ_mem _ ha))
      | @cons a b c f hf w' ih =>
        intro _
        have hb : b ∈ G.vertexSet := (toGraph_vertexSet G).subset hf.right_mem
        rw [toGraph_isLink] at hf
        by_cases hfe : f = e
        · subst hfe
          have hπeq : π a = π b := by
            rcases hf.2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [π]
          rw [hπeq]; exact ih hb
        · have hfC : f ∈ (G.mpContract e).edgeSet := by rw [mpContract_edgeSet]; exact ⟨hf.1, hfe⟩
          have hlink : (G.mpContract e).toGraph.IsLink f (π a) (π b) := by
            rw [toGraph_isLink]
            refine ⟨hfC, ?_⟩
            obtain ⟨hfs, hft⟩ := hcl f hfC
            rcases hf.2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact Or.inl ⟨hfs, hft⟩
            · exact Or.inr ⟨hfs, hft⟩
          exact hlink.reachable.trans (ih hb)
    exact hwalk w ((toGraph_vertexSet G).subset hr.left_mem)
  rw [connected_iff_forall_reachable]
  refine ⟨⟨none, by rw [mpContract_vertexSet]; exact mem_insert _ _⟩, fun x' y' hx' hy' ↦ ?_⟩
  have hsurj : ∀ z' ∈ (G.mpContract e).vertexSet, ∃ z ∈ G.vertexSet, π z = z' := by
    intro z' hz'
    rw [mpContract_vertexSet, mem_insert_iff] at hz'
    rcases hz' with rfl | ⟨z, ⟨hzV, hznot⟩, rfl⟩
    · exact ⟨G.src e, G.src_mem he, by simp [π]⟩
    · simp only [mem_insert_iff, mem_singleton_iff, not_or] at hznot
      exact ⟨z, hzV, by simp [π, hznot.1, hznot.2]⟩
  obtain ⟨x, hxV, rfl⟩ := hsurj x' hx'
  obtain ⟨y, hyV, rfl⟩ := hsurj y' hy'
  exact hπ_reach (hconn.reachable ((toGraph_vertexSet G).superset hxV)
    ((toGraph_vertexSet G).superset hyV))

/-- Contracting a coloop of an MP-tree yields an MP-tree. -/
theorem isTree_mpContract_of_isColoop [DecidableEq V] {G : MPDigraph V E} (hG : G.IsMPDigraph)
    (hT : G.IsTree) {e : E} (hcol : (G.multipathMatroid hG).IsColoop e) :
    (G.mpContract e).IsTree := by
  have he : e ∈ G.edgeSet := mem_edgeSet_of_isColoop hcol
  have hne : G.src e ≠ G.tgt e := src_ne_tgt_of_isColoop hcol
  have hconn := connected_mpContract_of_isColoop hG
    (no_coherentCycle_of_isForest hT.isForest) hT.connected he hcol
  rw [isTree_def]
  have : Finite V((G.mpContract e).toGraph) := by
    rw [toGraph_vertexSet]; exact (G.mpContract e).vertexSet_finite.to_subtype
  have : Finite E((G.mpContract e).toGraph) := by
    rw [toGraph_edgeSet]; exact (G.mpContract e).edgeSet_finite.to_subtype
  rw [Graph.isTree_iff_connected_and_ncard_vertexSet_eq]
  refine ⟨hconn, ?_⟩
  rw [toGraph_vertexSet, toGraph_edgeSet, mpContract_vertexSet, mpContract_edgeSet]
  have : Finite V(G.toGraph) := by rw [toGraph_vertexSet]; exact G.vertexSet_finite.to_subtype
  have hTG := hT.ncard_vertexSet_eq_ncard_edgeSet_add_one
  rw [toGraph_vertexSet, toGraph_edgeSet] at hTG
  have hsub2 : ({G.src e, G.tgt e} : Set V) ⊆ G.vertexSet :=
    insert_subset (G.src_mem he) (singleton_subset_iff.mpr (G.tgt_mem he))
  have hfin2 : ({G.src e, G.tgt e} : Set V).Finite :=
    (Set.finite_singleton _).insert _
  have hVcard : (insert none (some '' (G.vertexSet \ {G.src e, G.tgt e}))).ncard =
      G.vertexSet.ncard - 1 := by
    rw [Set.ncard_insert_of_notMem (by simp) (G.vertexSet_finite.sdiff.image some),
      Set.ncard_image_of_injective _ (Option.some_injective V),
      Set.ncard_sdiff hsub2 hfin2, Set.ncard_pair hne]
    have hge2 : 2 ≤ G.vertexSet.ncard := by
      have h1 := Set.ncard_le_ncard hsub2 G.vertexSet_finite
      rwa [Set.ncard_pair hne] at h1
    omega
  have hEcard : (G.edgeSet \ {e}).ncard = G.edgeSet.ncard - 1 := by
    rw [Set.ncard_sdiff (singleton_subset_iff.mpr he) (Set.finite_singleton e),
      Set.ncard_singleton]
  have hEpos : 1 ≤ G.edgeSet.ncard := (Set.ncard_pos G.edgeSet_finite).mpr ⟨e, he⟩
  omega

/-- If an edge `e ∈ E(G)` fails the coloop degree condition
`outdeg_G(src e) ≤ 1 ∧ indeg_G(tgt e) ≤ 1`, then `G.mpContract e` has a loop edge. -/
theorem exists_loop_mpContract_of_not_coloop [DecidableEq V] {G : MPDigraph V E}
    {e : E} (_he : e ∈ G.edgeSet)
    (hnot : ¬ (G.outdeg (G.src e) ≤ 1 ∧ G.indeg (G.tgt e) ≤ 1)) :
    ∃ f, (G.mpContract e).IsLoopEdge f := by
  rw [not_and_or] at hnot
  rcases hnot with hout | hin
  · rw [outdeg_le_one_iff] at hout; push Not at hout
    obtain ⟨a₁, ha₁, a₂, ha₂, hs₁, hs₂, hne⟩ := hout
    obtain ⟨f, hf, hfe, hsf⟩ : ∃ f ∈ G.edgeSet, f ≠ e ∧ G.src f = G.src e := by
      by_cases h1 : a₁ = e
      · exact ⟨a₂, ha₂, fun h ↦ hne (h1.trans h.symm), hs₂⟩
      · exact ⟨a₁, ha₁, h1, hs₁⟩
    exact ⟨f, by rw [mpContract_edgeSet]; exact ⟨hf, hfe⟩, by
      rw [mpContract_src_eq_none G e f (Or.inl hsf), mpContract_tgt_eq_none G e f (Or.inl hsf)]⟩
  · rw [indeg_le_one_iff] at hin; push Not at hin
    obtain ⟨a₁, ha₁, a₂, ha₂, ht₁, ht₂, hne⟩ := hin
    obtain ⟨f, hf, hfe, htf⟩ : ∃ f ∈ G.edgeSet, f ≠ e ∧ G.tgt f = G.tgt e := by
      by_cases h1 : a₁ = e
      · exact ⟨a₂, ha₂, fun h ↦ hne (h1.trans h.symm), ht₂⟩
      · exact ⟨a₁, ha₁, h1, ht₁⟩
    exact ⟨f, by rw [mpContract_edgeSet]; exact ⟨hf, hfe⟩, by
      rw [mpContract_src_eq_none G e f (Or.inr (Or.inl htf)),
        mpContract_tgt_eq_none G e f (Or.inr (Or.inl htf))]⟩

/-- If an MP-digraph `G` contains a loop edge, then `T_{M_G}(x, 0) = 0`. -/
theorem eval_zero_tuttePoly_of_isLoop {G : MPDigraph V E} (hG : G.IsMPDigraph) {f : E}
    (hf : G.IsLoopEdge f) (x : ℤ) :
    MvPolynomial.eval ![x, 0] (G.multipathMatroid hG).tuttePoly = 0 := by
  rw [cor_tuttegraph_loop hG ((multipathMatroid_isLoop_iff hG).mpr hf), map_mul,
    MvPolynomial.eval_X]
  simp

/-! ### 3. Lemma `lem:colouringcontraction` -/

/-- Lemma `lem:colouringcontraction`: if `G` is an MP-tree and `e` is a coloop of `M_G`, then
`\tau_G(k) = (k - 1) \tau_{G \mpslash e}(k)` for all `k ≠ 0`. -/
theorem lem_colouringcontraction [DecidableEq V] {G : MPDigraph V E} (hG : G.IsMPDigraph)
    (hT : G.IsTree) {e : E} (hcol : (G.multipathMatroid hG).IsColoop e)
    {k : ℕ} (hk : k ≠ 0) :
    G.tau k = (k - 1) * (G.mpContract e).tau k := by
  classical
  have he : e ∈ G.edgeSet := mem_edgeSet_of_isColoop hcol
  have hvw : G.src e ≠ G.tgt e := src_ne_tgt_of_isColoop hcol
  have hnoCyc := no_coherentCycle_of_isForest hT.isForest
  obtain ⟨hout, hin⟩ := (lem_treeisth hG hnoCyc he).mp hcol
  have hcl := (lem_treeisth_classical_contraction hG hnoCyc he hcol).1
  set v0 := G.src e
  set w0 := G.tgt e
  have hvG : v0 ∈ G.vertexSet := G.src_mem he
  have hwG : w0 ∈ G.vertexSet := G.tgt_mem he
  have hsrc_ne_v : ∀ a ∈ G.edgeSet, a ≠ e → G.src a ≠ v0 := fun a ha hne hs ↦
    hne ((outdeg_le_one_iff G v0).mp hout a ha e he hs rfl)
  have htgt_ne_w : ∀ a ∈ G.edgeSet, a ≠ e → G.tgt a ≠ w0 := fun a ha hne ht ↦
    hne ((indeg_le_one_iff G w0).mp hin a ha e he ht rfl)
  let A : Set V := {x ∈ G.vertexSet | (G.delEdge e).toGraph.Reachable v0 x}
  have hvA : v0 ∈ A :=
    ⟨hvG, Graph.Reachable.refl (by rw [toGraph_vertexSet, delEdge_vertexSet]; exact hvG)⟩
  have hwA : w0 ∉ A := by
    intro ⟨_, hr⟩
    have hr' : (G.toGraph.deleteEdges {e}).Reachable v0 w0 := by rwa [delEdge_toGraph] at hr
    have hb : G.toGraph.IsBridge e := hT.isForest.isBridge ((toGraph_edgeSet G).superset he)
    obtain ⟨x, y, hxy, hnotreach⟩ := Graph.isBridge_iff_exists_not_reachable_deleteEdges.mp hb
    rw [toGraph_isLink] at hxy
    have hxe : x = v0 ∧ y = w0 ∨ x = w0 ∧ y = v0 := by
      rcases hxy.2 with ⟨hs, ht⟩ | ⟨hs, ht⟩
      · exact Or.inl ⟨hs.symm, ht.symm⟩
      · exact Or.inr ⟨ht.symm, hs.symm⟩
    rcases hxe with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hnotreach hr'
    · exact hnotreach hr'.symm
  have hedge_side : ∀ a ∈ G.edgeSet, a ≠ e → (G.src a ∈ A ↔ G.tgt a ∈ A) := by
    intro a ha hne
    have hlink : (G.delEdge e).toGraph.IsLink a (G.src a) (G.tgt a) := by
      rw [toGraph_isLink, delEdge_edgeSet, delEdge_src, delEdge_tgt]
      exact ⟨⟨ha, hne⟩, Or.inl ⟨rfl, rfl⟩⟩
    exact ⟨fun hs ↦ ⟨G.tgt_mem ha, hs.2.trans hlink.reachable⟩,
      fun ht ↦ ⟨G.src_mem ha, ht.2.trans hlink.symm.reachable⟩⟩
  let π : V → Option V := fun x ↦ if x = v0 ∨ x = w0 then none else some x
  have hπ_mem : ∀ x ∈ G.vertexSet, π x ∈ (G.mpContract e).vertexSet := by
    intro x hx; dsimp only [π]; rw [mpContract_vertexSet]
    split_ifs with h
    · exact mem_insert none _
    · push Not at h
      exact mem_insert_of_mem none (mem_image_of_mem some ⟨hx, by
        simp only [mem_insert_iff, mem_singleton_iff, not_or]; exact ⟨h.1, h.2⟩⟩)
  have hπ_inj_ne_v : ∀ {x y}, x ≠ v0 → y ≠ v0 → π x = π y → x = y := by
    intro x y hx hy hxy; dsimp only [π] at hxy
    split_ifs at hxy with h1 h2
    · exact (h1.resolve_left hx).trans (h2.resolve_left hy).symm
    · exact Option.some.inj hxy
  have hπ_inj_ne_w : ∀ {x y}, x ≠ w0 → y ≠ w0 → π x = π y → x = y := by
    intro x y hx hy hxy; dsimp only [π] at hxy
    split_ifs at hxy with h1 h2
    · exact (h1.resolve_right hx).trans (h2.resolve_right hy).symm
    · exact Option.some.inj hxy
  let x₀ : (G.mpContract e).vertexSet := ⟨none, by rw [mpContract_vertexSet]; exact mem_insert _ _⟩
  let z₀ : Fin k := ⟨0, Nat.pos_of_ne_zero hk⟩
  have hπ_v : (⟨π v0, hπ_mem v0 hvG⟩ : (G.mpContract e).vertexSet) = x₀ :=
    Subtype.ext (by simp [π, x₀])
  have hπ_w : (⟨π w0, hπ_mem w0 hwG⟩ : (G.mpContract e).vertexSet) = x₀ :=
    Subtype.ext (by simp [π, x₀])
  let toPair : G.FlowingColoring k →
      (G.mpContract e).FlowingColoring k × {b : Fin k // b ≠ z₀} := fun c ↦
    let α := c.toFun ⟨v0, hvG⟩
    let β := c.toFun ⟨w0, hwG⟩
    have hαβ : α ≠ β := c.ne_of_edge e he hvG hwG
    let σ := Equiv.swap α β
    let f' : (G.mpContract e).vertexSet → Fin k := fun u' ↦
      match u' with
      | ⟨none, _⟩ => α
      | ⟨some x, hx'⟩ =>
        have hxG : x ∈ G.vertexSet := by
          rw [mpContract_vertexSet, mem_insert_iff] at hx'
          rcases hx' with h | ⟨z, ⟨hz, _⟩, hzx⟩
          · exact absurd h (by simp)
          · exact (Option.some.inj hzx) ▸ hz
        if x ∈ A then c.toFun ⟨x, hxG⟩ else σ (c.toFun ⟨x, hxG⟩)
    have hf'_π : ∀ (x : V) (hx : x ∈ G.vertexSet) (hπx : π x ∈ (G.mpContract e).vertexSet),
        f' ⟨π x, hπx⟩ = if x ∈ A then c.toFun ⟨x, hx⟩ else σ (c.toFun ⟨x, hx⟩) := by
      intro x hx hπx
      by_cases h1 : x = v0 ∨ x = w0
      · have hsub : (⟨π x, hπx⟩ : (G.mpContract e).vertexSet) = x₀ :=
          Subtype.ext (by simp [π, x₀, h1])
        rw [hsub]
        rcases h1 with rfl | rfl
        · simp [f', x₀, hvA, α]
        · simp [f', x₀, hwA, σ, α, β]
      · push Not at h1
        have hπeq : π x = some x := by simp [π, h1.1, h1.2]
        have hsub : (⟨π x, hπx⟩ : (G.mpContract e).vertexSet) = ⟨some x, hπeq ▸ hπx⟩ :=
          Subtype.ext hπeq
        rw [hsub]
    let c' : (G.mpContract e).FlowingColoring k :=
      { toFun := f'
        ne_of_edge := fun a ha hsu htu ↦ by
          obtain ⟨hsa, hta⟩ := hcl a ha
          have ha' : a ∈ G.edgeSet ∧ a ≠ e := by
            rwa [mpContract_edgeSet, mem_sdiff, mem_singleton_iff] at ha
          rw [show (⟨(G.mpContract e).src a, hsu⟩ : (G.mpContract e).vertexSet) =
                ⟨π (G.src a), hπ_mem _ (G.src_mem ha'.1)⟩ from Subtype.ext hsa,
              show (⟨(G.mpContract e).tgt a, htu⟩ : (G.mpContract e).vertexSet) =
                ⟨π (G.tgt a), hπ_mem _ (G.tgt_mem ha'.1)⟩ from Subtype.ext hta,
              hf'_π _ (G.src_mem ha'.1), hf'_π _ (G.tgt_mem ha'.1)]
          have hne := c.ne_of_edge a ha'.1 (G.src_mem ha'.1) (G.tgt_mem ha'.1)
          by_cases hsA : G.src a ∈ A
          · have htA := (hedge_side a ha'.1 ha'.2).mp hsA
            rw [ite_eq_left_iff.mpr (fun h ↦ absurd hsA h),
              ite_eq_left_iff.mpr (fun h ↦ absurd htA h)]
            exact hne
          · have htA := mt (hedge_side a ha'.1 ha'.2).mpr hsA
            rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hsA),
              ite_eq_right_iff.mpr (fun h ↦ absurd h htA)]
            exact σ.injective.ne hne
        eq_src_of_same_tgt := fun a₁ ha₁ a₂ ha₂ ht hs₁ hs₂ ↦ by
          obtain ⟨hsa₁, hta₁⟩ := hcl a₁ ha₁; obtain ⟨hsa₂, hta₂⟩ := hcl a₂ ha₂
          have ha₁' : a₁ ∈ G.edgeSet ∧ a₁ ≠ e := by
            rwa [mpContract_edgeSet, mem_sdiff, mem_singleton_iff] at ha₁
          have ha₂' : a₂ ∈ G.edgeSet ∧ a₂ ≠ e := by
            rwa [mpContract_edgeSet, mem_sdiff, mem_singleton_iff] at ha₂
          have hteq : G.tgt a₁ = G.tgt a₂ :=
            hπ_inj_ne_w (htgt_ne_w a₁ ha₁'.1 ha₁'.2) (htgt_ne_w a₂ ha₂'.1 ha₂'.2)
              (hta₁.symm.trans (ht.trans hta₂))
          rw [show (⟨(G.mpContract e).src a₁, hs₁⟩ : (G.mpContract e).vertexSet) =
                ⟨π (G.src a₁), hπ_mem _ (G.src_mem ha₁'.1)⟩ from Subtype.ext hsa₁,
              show (⟨(G.mpContract e).src a₂, hs₂⟩ : (G.mpContract e).vertexSet) =
                ⟨π (G.src a₂), hπ_mem _ (G.src_mem ha₂'.1)⟩ from Subtype.ext hsa₂,
              hf'_π _ (G.src_mem ha₁'.1), hf'_π _ (G.src_mem ha₂'.1)]
          have hceq := c.eq_src_of_same_tgt a₁ ha₁'.1 a₂ ha₂'.1 hteq
            (G.src_mem ha₁'.1) (G.src_mem ha₂'.1)
          have hiff : G.src a₁ ∈ A ↔ G.src a₂ ∈ A := by
            rw [hedge_side a₁ ha₁'.1 ha₁'.2, hteq, ← hedge_side a₂ ha₂'.1 ha₂'.2]
          by_cases h1A : G.src a₁ ∈ A
          · have h2A := hiff.mp h1A
            rw [ite_eq_left_iff.mpr (fun h ↦ absurd h1A h),
              ite_eq_left_iff.mpr (fun h ↦ absurd h2A h)]
            exact hceq
          · have h2A := mt hiff.mpr h1A
            rw [ite_eq_right_iff.mpr (fun h ↦ absurd h h1A),
              ite_eq_right_iff.mpr (fun h ↦ absurd h h2A)]
            exact congrArg σ hceq
        eq_tgt_of_same_src := fun a₁ ha₁ a₂ ha₂ hs ht₁ ht₂ ↦ by
          obtain ⟨hsa₁, hta₁⟩ := hcl a₁ ha₁; obtain ⟨hsa₂, hta₂⟩ := hcl a₂ ha₂
          have ha₁' : a₁ ∈ G.edgeSet ∧ a₁ ≠ e := by
            rwa [mpContract_edgeSet, mem_sdiff, mem_singleton_iff] at ha₁
          have ha₂' : a₂ ∈ G.edgeSet ∧ a₂ ≠ e := by
            rwa [mpContract_edgeSet, mem_sdiff, mem_singleton_iff] at ha₂
          have hseq : G.src a₁ = G.src a₂ :=
            hπ_inj_ne_v (hsrc_ne_v a₁ ha₁'.1 ha₁'.2) (hsrc_ne_v a₂ ha₂'.1 ha₂'.2)
              (hsa₁.symm.trans (hs.trans hsa₂))
          rw [show (⟨(G.mpContract e).tgt a₁, ht₁⟩ : (G.mpContract e).vertexSet) =
                ⟨π (G.tgt a₁), hπ_mem _ (G.tgt_mem ha₁'.1)⟩ from Subtype.ext hta₁,
              show (⟨(G.mpContract e).tgt a₂, ht₂⟩ : (G.mpContract e).vertexSet) =
                ⟨π (G.tgt a₂), hπ_mem _ (G.tgt_mem ha₂'.1)⟩ from Subtype.ext hta₂,
              hf'_π _ (G.tgt_mem ha₁'.1), hf'_π _ (G.tgt_mem ha₂'.1)]
          have hceq := c.eq_tgt_of_same_src a₁ ha₁'.1 a₂ ha₂'.1 hseq
            (G.tgt_mem ha₁'.1) (G.tgt_mem ha₂'.1)
          have hiff : G.tgt a₁ ∈ A ↔ G.tgt a₂ ∈ A := by
            rw [← hedge_side a₁ ha₁'.1 ha₁'.2, hseq, hedge_side a₂ ha₂'.1 ha₂'.2]
          by_cases h1A : G.tgt a₁ ∈ A
          · have h2A := hiff.mp h1A
            rw [ite_eq_left_iff.mpr (fun h ↦ absurd h1A h),
              ite_eq_left_iff.mpr (fun h ↦ absurd h2A h)]
            exact hceq
          · have h2A := mt hiff.mpr h1A
            rw [ite_eq_right_iff.mpr (fun h ↦ absurd h h1A),
              ite_eq_right_iff.mpr (fun h ↦ absurd h h2A)]
            exact congrArg σ hceq }
    (c', ⟨Equiv.swap α z₀ β, fun h ↦
      hαβ ((Equiv.swap α z₀).injective (h.trans (Equiv.swap_apply_left α z₀).symm)).symm⟩)
  let fromPair : (G.mpContract e).FlowingColoring k × {b : Fin k // b ≠ z₀} →
      G.FlowingColoring k := fun ⟨c', ⟨y, hy⟩⟩ ↦
    let α := c'.toFun x₀
    let β := Equiv.swap α z₀ y
    have hαβ : α ≠ β := fun h ↦
      hy ((Equiv.swap α z₀).injective (h.symm.trans (Equiv.swap_apply_right α z₀).symm))
    let σ := Equiv.swap α β
    { toFun := fun x ↦
        if x.1 ∈ A then c'.toFun ⟨π x.1, hπ_mem x.1 x.2⟩
        else σ (c'.toFun ⟨π x.1, hπ_mem x.1 x.2⟩)
      ne_of_edge := fun a ha hsu htu ↦ by
        by_cases hae : a = e
        · subst a
          change (if v0 ∈ A then _ else _) ≠ (if w0 ∈ A then _ else _)
          rw [ite_eq_left_iff.mpr (fun h ↦ absurd hvA h),
            ite_eq_right_iff.mpr (fun h ↦ absurd h hwA), hπ_v, hπ_w]
          change α ≠ σ α; rw [Equiv.swap_apply_left]; exact hαβ
        · have haC : a ∈ (G.mpContract e).edgeSet := by rw [mpContract_edgeSet]; exact ⟨ha, hae⟩
          obtain ⟨hsa, hta⟩ := hcl a haC
          have hne := c'.ne_of_edge a haC ((G.mpContract e).src_mem haC)
            ((G.mpContract e).tgt_mem haC)
          have hne' : c'.toFun ⟨π (G.src a), hπ_mem _ hsu⟩ ≠
              c'.toFun ⟨π (G.tgt a), hπ_mem _ htu⟩ := by
            rw [show (⟨π (G.src a), hπ_mem _ hsu⟩ : (G.mpContract e).vertexSet) =
                  ⟨(G.mpContract e).src a, (G.mpContract e).src_mem haC⟩ from Subtype.ext hsa.symm,
                show (⟨π (G.tgt a), hπ_mem _ htu⟩ : (G.mpContract e).vertexSet) =
                  ⟨(G.mpContract e).tgt a, (G.mpContract e).tgt_mem haC⟩ from Subtype.ext hta.symm]
            exact hne
          by_cases hsA : G.src a ∈ A
          · have htA := (hedge_side a ha hae).mp hsA; dsimp only; split_ifs; exact hne'
          · have htA := mt (hedge_side a ha hae).mpr hsA; dsimp only; split_ifs
            exact σ.injective.ne hne'
      eq_src_of_same_tgt := fun a₁ ha₁ a₂ ha₂ ht hs₁ hs₂ ↦ by
        by_cases h1 : a₁ = e
        · subst a₁
          have h2 : a₂ = e := (indeg_le_one_iff G w0).mp hin a₂ ha₂ e he ht.symm rfl
          subst a₂; rfl
        · have h2 : a₂ ≠ e := fun h2 ↦
            h1 ((indeg_le_one_iff G w0).mp hin a₁ ha₁ e he (ht.trans (h2 ▸ rfl)) rfl)
          have ha₁C : a₁ ∈ (G.mpContract e).edgeSet := by rw [mpContract_edgeSet]; exact ⟨ha₁, h1⟩
          have ha₂C : a₂ ∈ (G.mpContract e).edgeSet := by rw [mpContract_edgeSet]; exact ⟨ha₂, h2⟩
          obtain ⟨hsa₁, hta₁⟩ := hcl a₁ ha₁C; obtain ⟨hsa₂, hta₂⟩ := hcl a₂ ha₂C
          have hceq := c'.eq_src_of_same_tgt a₁ ha₁C a₂ ha₂C (by rw [hta₁, hta₂, ht])
            ((G.mpContract e).src_mem ha₁C) ((G.mpContract e).src_mem ha₂C)
          have hceq' : c'.toFun ⟨π (G.src a₁), hπ_mem _ hs₁⟩ =
              c'.toFun ⟨π (G.src a₂), hπ_mem _ hs₂⟩ := by
            rw [show (⟨π (G.src a₁), hπ_mem _ hs₁⟩ : (G.mpContract e).vertexSet) =
                  ⟨(G.mpContract e).src a₁, (G.mpContract e).src_mem ha₁C⟩ from
                  Subtype.ext hsa₁.symm,
                show (⟨π (G.src a₂), hπ_mem _ hs₂⟩ : (G.mpContract e).vertexSet) =
                  ⟨(G.mpContract e).src a₂, (G.mpContract e).src_mem ha₂C⟩ from
                  Subtype.ext hsa₂.symm]
            exact hceq
          have hiff : G.src a₁ ∈ A ↔ G.src a₂ ∈ A := by
            rw [hedge_side a₁ ha₁ h1, ht, ← hedge_side a₂ ha₂ h2]
          by_cases h1A : G.src a₁ ∈ A
          · have h2A := hiff.mp h1A; dsimp only; split_ifs; exact hceq'
          · have h2A := mt hiff.mpr h1A; dsimp only; split_ifs; exact congrArg σ hceq'
      eq_tgt_of_same_src := fun a₁ ha₁ a₂ ha₂ hs ht₁ ht₂ ↦ by
        by_cases h1 : a₁ = e
        · subst a₁
          have h2 : a₂ = e := (outdeg_le_one_iff G v0).mp hout a₂ ha₂ e he hs.symm rfl
          subst a₂; rfl
        · have h2 : a₂ ≠ e := fun h2 ↦
            h1 ((outdeg_le_one_iff G v0).mp hout a₁ ha₁ e he (hs.trans (h2 ▸ rfl)) rfl)
          have ha₁C : a₁ ∈ (G.mpContract e).edgeSet := by rw [mpContract_edgeSet]; exact ⟨ha₁, h1⟩
          have ha₂C : a₂ ∈ (G.mpContract e).edgeSet := by rw [mpContract_edgeSet]; exact ⟨ha₂, h2⟩
          obtain ⟨hsa₁, hta₁⟩ := hcl a₁ ha₁C; obtain ⟨hsa₂, hta₂⟩ := hcl a₂ ha₂C
          have hceq := c'.eq_tgt_of_same_src a₁ ha₁C a₂ ha₂C (by rw [hsa₁, hsa₂, hs])
            ((G.mpContract e).tgt_mem ha₁C) ((G.mpContract e).tgt_mem ha₂C)
          have hceq' : c'.toFun ⟨π (G.tgt a₁), hπ_mem _ ht₁⟩ =
              c'.toFun ⟨π (G.tgt a₂), hπ_mem _ ht₂⟩ := by
            rw [show (⟨π (G.tgt a₁), hπ_mem _ ht₁⟩ : (G.mpContract e).vertexSet) =
                  ⟨(G.mpContract e).tgt a₁, (G.mpContract e).tgt_mem ha₁C⟩ from
                  Subtype.ext hta₁.symm,
                show (⟨π (G.tgt a₂), hπ_mem _ ht₂⟩ : (G.mpContract e).vertexSet) =
                  ⟨(G.mpContract e).tgt a₂, (G.mpContract e).tgt_mem ha₂C⟩ from
                  Subtype.ext hta₂.symm]
            exact hceq
          have hiff : G.tgt a₁ ∈ A ↔ G.tgt a₂ ∈ A := by
            rw [← hedge_side a₁ ha₁ h1, hs, hedge_side a₂ ha₂ h2]
          by_cases h1A : G.tgt a₁ ∈ A
          · have h2A := hiff.mp h1A; dsimp only; split_ifs; exact hceq'
          · have h2A := mt hiff.mpr h1A; dsimp only; split_ifs; exact congrArg σ hceq' }
  let equiv : G.FlowingColoring k ≃
      (G.mpContract e).FlowingColoring k × {b : Fin k // b ≠ z₀} :=
    { toFun := toPair
      invFun := fromPair
      left_inv := fun c ↦ FlowingColoring.ext (funext fun ⟨x, hx⟩ ↦ by
        dsimp only [fromPair, toPair]
        have hβ : Equiv.swap (c.toFun ⟨v0, hvG⟩) z₀ (Equiv.swap (c.toFun ⟨v0, hvG⟩) z₀
            (c.toFun ⟨w0, hwG⟩)) = c.toFun ⟨w0, hwG⟩ := Equiv.swap_apply_self _ _ _
        change (if x ∈ A then _ else Equiv.swap (c.toFun ⟨v0, hvG⟩)
          (Equiv.swap (c.toFun ⟨v0, hvG⟩) z₀
            (Equiv.swap (c.toFun ⟨v0, hvG⟩) z₀ (c.toFun ⟨w0, hwG⟩)))
          _) = c.toFun ⟨x, hx⟩
        rw [hβ]
        by_cases hx1 : x = v0 ∨ x = w0
        · have hsub : (⟨π x, hπ_mem x hx⟩ : (G.mpContract e).vertexSet) = x₀ :=
            Subtype.ext (by simp [π, x₀, hx1])
          rcases hx1 with rfl | rfl
          · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hvA h), hsub]
          · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hwA), hsub]
            exact Equiv.swap_apply_left (c.toFun ⟨v0, hvG⟩) (c.toFun ⟨w0, hwG⟩)
        · push Not at hx1
          have hπeq : π x = some x := by simp [π, hx1.1, hx1.2]
          have hsub : (⟨π x, hπ_mem x hx⟩ : (G.mpContract e).vertexSet) =
              ⟨some x, hπeq ▸ hπ_mem x hx⟩ := Subtype.ext hπeq
          by_cases hxA : x ∈ A
          · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hxA h), hsub]
            change (if x ∈ A then c.toFun ⟨x, hx⟩ else _) = c.toFun ⟨x, hx⟩
            rw [ite_eq_left_iff.mpr (fun h ↦ absurd hxA h)]
          · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hxA), hsub]
            change Equiv.swap (c.toFun ⟨v0, hvG⟩) (c.toFun ⟨w0, hwG⟩)
              (if x ∈ A then c.toFun ⟨x, hx⟩
               else Equiv.swap (c.toFun ⟨v0, hvG⟩) (c.toFun ⟨w0, hwG⟩) (c.toFun ⟨x, hx⟩)) =
              c.toFun ⟨x, hx⟩
            rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hxA), Equiv.swap_apply_self])
      right_inv := fun ⟨c', ⟨y, hy⟩⟩ ↦ by
        have hαeq : (fromPair (c', ⟨y, hy⟩)).toFun ⟨v0, hvG⟩ = c'.toFun x₀ := by
          change (if v0 ∈ A then c'.toFun ⟨π v0, hπ_mem v0 hvG⟩ else _) = c'.toFun x₀
          rw [ite_eq_left_iff.mpr (fun h ↦ absurd hvA h), hπ_v]
        have hβeq : (fromPair (c', ⟨y, hy⟩)).toFun ⟨w0, hwG⟩ = Equiv.swap (c'.toFun x₀) z₀ y := by
          change (if w0 ∈ A then _ else Equiv.swap (c'.toFun x₀) (Equiv.swap (c'.toFun x₀) z₀ y)
            (c'.toFun ⟨π w0, hπ_mem w0 hwG⟩)) = _
          rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hwA), hπ_w, Equiv.swap_apply_left]
        refine Prod.ext (FlowingColoring.ext (funext fun ⟨u', hu'⟩ ↦ ?_)) (Subtype.ext ?_)
        · rcases u' with _ | x
          · change (fromPair (c', ⟨y, hy⟩)).toFun ⟨v0, hvG⟩ = c'.toFun ⟨none, hu'⟩; exact hαeq
          · have hxG : x ∈ G.vertexSet ∧ x ≠ v0 ∧ x ≠ w0 := by
              rw [mpContract_vertexSet, mem_insert_iff] at hu'
              rcases hu' with h | ⟨z, ⟨hz, hnot⟩, hzx⟩
              · exact absurd h (by simp)
              · have hEq := Option.some.inj hzx; subst hEq
                simp only [mem_insert_iff, mem_singleton_iff, not_or] at hnot
                exact ⟨hz, hnot.1, hnot.2⟩
            have hπeq : π x = some x := by simp [π, hxG.2.1, hxG.2.2]
            change (if x ∈ A then (fromPair (c', ⟨y, hy⟩)).toFun ⟨x, hxG.1⟩
              else Equiv.swap ((fromPair (c', ⟨y, hy⟩)).toFun ⟨v0, hvG⟩)
                ((fromPair (c', ⟨y, hy⟩)).toFun ⟨w0, hwG⟩)
                ((fromPair (c', ⟨y, hy⟩)).toFun ⟨x, hxG.1⟩)) = c'.toFun ⟨some x, hu'⟩
            rw [hαeq, hβeq]
            dsimp only [fromPair]
            by_cases hxA : x ∈ A
            · split_ifs; congr 1; exact Subtype.ext hπeq
            · split_ifs; rw [Equiv.swap_apply_self]; congr 1; exact Subtype.ext hπeq
        · change Equiv.swap ((fromPair (c', ⟨y, hy⟩)).toFun ⟨v0, hvG⟩) z₀
            ((fromPair (c', ⟨y, hy⟩)).toFun ⟨w0, hwG⟩) = y
          rw [hαeq, hβeq, Equiv.swap_apply_self] }
  rw [tau_eq_card, tau_eq_card, Nat.card_congr equiv, Nat.card_prod]
  have hsubcard : Nat.card {b : Fin k // b ≠ z₀} = k - 1 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype_compl, Fintype.card_fin,
      Fintype.card_unique]
  rw [hsubcard, mul_comm]

/-- Integer form of Lemma `lem:colouringcontraction`, valid for all `k : ℕ` (including `k = 0`). -/
theorem lem_colouringcontraction_int [DecidableEq V] {G : MPDigraph V E} (hG : G.IsMPDigraph)
    (hT : G.IsTree) {e : E} (hcol : (G.multipathMatroid hG).IsColoop e) (k : ℕ) :
    (G.tau k : ℤ) = ((k : ℤ) - 1) * ((G.mpContract e).tau k : ℤ) := by
  by_cases hk : k = 0
  · subst hk
    have h1 : G.tau 0 = 0 := tau_zero_of_nonempty (by
      have := hT.nonempty; rwa [toGraph_vertexSet] at this)
    have h2 : (G.mpContract e).tau 0 = 0 :=
      tau_zero_of_nonempty ⟨none, by rw [mpContract_vertexSet]; exact mem_insert _ _⟩
    simp [h1, h2]
  · have hnat := lem_colouringcontraction hG hT hcol hk
    have hk1 : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr hk
    have hcast : ((G.tau k : ℕ) : ℤ) = (((k - 1) * (G.mpContract e).tau k : ℕ) : ℤ) :=
      congrArg Nat.cast hnat
    simpa [Nat.cast_mul, Nat.cast_sub hk1] using hcast

end MPDigraph

end Papers.arxiv_2409_14528
