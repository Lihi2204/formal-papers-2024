module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ruben Hoeksma, Gavin Speek, Marc Uetz,
   "Stochastic Minimum Spanning Trees with a Single Sample", arXiv:2409.16119,
   https://arxiv.org/abs/2409.16119. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Graph.CycleMatroid
public import Papers.arxiv_2409_16119.MatroidCombinatorics

import TauCeti.Combinatorics.Graph.Connectivity.Bond

/-!
# Multigraph Bonds, Loopless Contraction, and Section 3 Preparatory Results

This module formalizes the multigraph definitions (Section 2, `sec:notation`, `main.tex:113-310`)
and all four preparatory lemmas of Section 3 (`sec:tech_lemmas`, `main.tex:312-356`) of
*Stochastic Minimum Spanning Trees with a Single Sample* (Hoeksma, Speek, and Uetz,
`arXiv:2409.16119`), built directly on Mathlib's `Graph α β`, TauCeti's `Graph.IsBond`, and
PaperLib's `Graph.IsSpanningTree` and `Graph.cycleMatroid`.

## Main definitions

* `Papers.arxiv_2409_16119.maxBondCard`: maximum cardinality `|B(G)|` of a bond of `G`.
* `Papers.arxiv_2409_16119.contractEdgeLoopless`: edge contraction `G / e` deleting any loops
  created from parallel edges (`main.tex:206`).
* `Papers.arxiv_2409_16119.IsMinSpanningTree`: minimum spanning tree of a weighted multigraph.

## Main results

* `Papers.arxiv_2409_16119.maxBondCard_contractEdgeLoopless_le` and
  `Papers.arxiv_2409_16119.maxBondCard_contractEdges_le`: Lemma 1 (`lemma_bond_decrease`,
  `main.tex:317-321`).
* `Papers.arxiv_2409_16119.exists_contractEdgeLoopless_isBond_and_maxBondCard_eq`: Lemma 2
  (`lemma_contract_bond`, `main.tex:327-330`).
* `Papers.arxiv_2409_16119.ncard_edgeSet_le_maxBondCard_mul_ncard_spanningTree`: Lemma 3
  (`lemma_edge_bound`, `main.tex:336-342`).
* `Papers.arxiv_2409_16119.weight_eq_of_isMinSpanningTree_path_max`: Lemma 4
  (`lemma_circuit_same_weight`, `main.tex:348-351`).
-/

public section

open Set Graph Matroid
open scoped Graph Matroid

namespace Papers.arxiv_2409_16119

section GraphBondsAndContraction

variable {α β : Type*}

/-- The maximum cardinality `|B(G)|` of a bond in a multigraph `G`, or `0` if `G` has no bonds. -/
noncomputable def maxBondCard (G : Graph α β) : ℕ :=
  sSup {k : ℕ | ∃ B : Set β, G.IsBond B ∧ B.ncard = k}

/-- `maxBondCard G` coincides with `maxCocircuitCard G.cycleMatroid`, since bonds of `G` are
precisely cocircuits of its graphic cycle matroid `G.cycleMatroid`. -/
theorem maxBondCard_eq_maxCocircuitCard (G : Graph α β) :
    maxBondCard G = maxCocircuitCard G.cycleMatroid := by
  rw [maxBondCard, maxCocircuitCard_eq_sSup]
  simp only [Graph.cycleMatroid_isCocircuit_iff]

/-- Every bond of a finite-edge multigraph `G` has size at most `maxBondCard G`. -/
theorem ncard_le_maxBondCard (G : Graph α β) [Finite E(G)] {B : Set β} (hB : G.IsBond B) :
    B.ncard ≤ maxBondCard G := by
  rw [maxBondCard_eq_maxCocircuitCard]
  exact ncard_le_maxCocircuitCard G.cycleMatroid (Graph.cycleMatroid_isCocircuit_iff.mpr hB)

/-- If `G` is a loopless multigraph, then its cycle matroid `G.cycleMatroid` is loopless. -/
theorem cycleMatroid_loopless_of_graph_loopless {G : Graph α β} (hG : G.Loopless) :
    G.cycleMatroid.Loopless := by
  rw [Matroid.loopless_iff_forall_not_isLoop]
  intro e _ hloop
  obtain ⟨x, hx⟩ := Graph.cycleMatroid_isLoop_iff_exists_isLoopAt.mp hloop
  exact hG.not_isLoopAt e x hx

/-- If `G` is a connected finite-vertex multigraph with at least two vertices, then
`G.cycleMatroid` has positive rank. -/
theorem cycleMatroid_rankPos_of_connected {G : Graph α β} [Finite V(G)] (hG : G.Connected)
    (hV : V(G).Nontrivial) : G.cycleMatroid.RankPos := by
  have hcc : G.componentCount = 1 := Graph.componentCount_eq_one_iff.mpr hG
  have hfin : V(G).Finite := Set.toFinite V(G)
  have hcard : 1 < V(G).ncard := (Set.one_lt_ncard hfin).mpr hV
  have hr : 0 < G.cycleMatroid.rank := by
    rw [Graph.cycleMatroid_rank_eq, hcc]
    omega
  obtain ⟨B, hB⟩ := G.cycleMatroid.exists_isBase
  have hBne : B.Nonempty := Set.nonempty_of_ncard_ne_zero (by rw [hB.ncard_eq_rank]; omega)
  exact hB.rankPos_of_nonempty hBne

/-- Every connected finite multigraph with at least two vertices admits a maximum-cardinality bond.
-/
theorem exists_isBond_ncard_eq_maxBondCard (G : Graph α β) [Finite V(G)] [Finite E(G)]
    (hG : G.Connected) (hV : V(G).Nontrivial) :
    ∃ B : Set β, G.IsBond B ∧ B.ncard = maxBondCard G := by
  have _ : G.cycleMatroid.RankPos := cycleMatroid_rankPos_of_connected hG hV
  obtain ⟨B, hB, hcard⟩ := exists_isCocircuit_ncard_eq_maxCocircuitCard G.cycleMatroid
  exact ⟨B, Graph.cycleMatroid_isCocircuit_iff.mp hB,
    hcard.trans (maxBondCard_eq_maxCocircuitCard G).symm⟩

/-- Every connected finite multigraph with at least two vertices has `0 < maxBondCard G`. -/
theorem maxBondCard_pos (G : Graph α β) [Finite V(G)] [Finite E(G)] (hG : G.Connected)
    (hV : V(G).Nontrivial) : 0 < maxBondCard G := by
  have _ : G.cycleMatroid.RankPos := cycleMatroid_rankPos_of_connected hG hV
  rw [maxBondCard_eq_maxCocircuitCard]
  exact maxCocircuitCard_pos G.cycleMatroid

/-- The loopless edge contraction `G / e` obtained by contracting edge `e` in `G` and deleting any
resulting loops (parallel edges to `e`), matching Section 2 (`main.tex:206`). -/
def contractEdgeLoopless (G : Graph α β) (e : β) :
    Graph (Quotient (G.contractSetoid {e})) β :=
  (G.contractEdges {e}).deleteEdges {f : β | ∃ x, (G.contractEdges {e}).IsLoopAt f x}

/-- `contractEdgeLoopless G e` is always loopless. -/
theorem contractEdgeLoopless_loopless (G : Graph α β) (e : β) :
    (contractEdgeLoopless G e).Loopless := by
  refine ⟨fun f x hx ↦ ?_⟩
  rw [contractEdgeLoopless, Graph.deleteEdges_isLoopAt] at hx
  exact hx.2 ⟨x, hx.1⟩

/-- The vertex set of `contractEdgeLoopless G e` is the image of `V(G)` under `G.contractProj {e}`.
-/
@[simp]
theorem vertexSet_contractEdgeLoopless (G : Graph α β) (e : β) :
    V(contractEdgeLoopless G e) = G.contractProj {e} '' V(G) := by
  simp [contractEdgeLoopless]

/-- Every edge of `contractEdgeLoopless G e` lies in `E(G) \ {e}`. -/
theorem edgeSet_contractEdgeLoopless_subset (G : Graph α β) (e : β) :
    E(contractEdgeLoopless G e) ⊆ E(G) \ {e} := by
  intro f hf
  rw [contractEdgeLoopless, Graph.edgeSet_deleteEdges, Graph.edgeSet_contractEdges] at hf
  exact hf.1

/-- The vertex set of `contractEdgeLoopless G e` is finite when `V(G)` is finite. -/
instance instFiniteVertexSetContractEdgeLoopless (G : Graph α β) [Finite V(G)] (e : β) :
    Finite V(contractEdgeLoopless G e) := by
  rw [vertexSet_contractEdgeLoopless]
  have hfin : V(G).Finite := Set.toFinite V(G)
  exact (hfin.image (G.contractProj {e})).to_subtype

/-- The edge set of `contractEdgeLoopless G e` is finite when `E(G)` is finite. -/
instance instFiniteEdgeSetContractEdgeLoopless (G : Graph α β) [Finite E(G)] (e : β) :
    Finite E(contractEdgeLoopless G e) := by
  have hfin : E(G).Finite := Set.toFinite E(G)
  exact (hfin.subset ((edgeSet_contractEdgeLoopless_subset G e).trans Set.sdiff_subset)).to_subtype

/-- The cycle matroid of `contractEdgeLoopless G e` equals `contractRemoveLoops G.cycleMatroid e`.
-/
theorem cycleMatroid_contractEdgeLoopless (G : Graph α β) (e : β) :
    (contractEdgeLoopless G e).cycleMatroid = contractRemoveLoops G.cycleMatroid e := by
  rw [contractEdgeLoopless, Graph.cycleMatroid_deleteEdges, Graph.cycleMatroid_contractEdges,
    contractRemoveLoops_eq]
  have hloops : {f : β | ∃ x, (G.contractEdges {e}).IsLoopAt f x} = (G.cycleMatroid ／ {e}).loops :=
    by
    ext f
    change (∃ x, (G.contractEdges {e}).IsLoopAt f x) ↔ (G.cycleMatroid ／ {e}).IsLoop f
    rw [← Graph.cycleMatroid_contractEdges, Graph.cycleMatroid_isLoop_iff_exists_isLoopAt]
  rw [hloops]
  refine Matroid.ext_indep ?_ fun I _ ↦ ?_
  · rw [Matroid.delete_ground, Matroid.removeLoops_ground_eq]
    ext x
    simp only [Set.mem_sdiff, Set.mem_ofPred_eq, Matroid.isNonloop_iff]
    change (x ∈ (G.cycleMatroid ／ {e}).E ∧ ¬ (G.cycleMatroid ／ {e}).IsLoop x) ↔
      ¬ (G.cycleMatroid ／ {e}).IsLoop x ∧ x ∈ (G.cycleMatroid ／ {e}).E
    exact and_comm
  · rw [Matroid.delete_indep_iff, Matroid.removeLoops_indep_eq]
    refine ⟨fun h ↦ h.1, fun h ↦ ⟨h, ?_⟩⟩
    exact h.disjoint_loops

/-- Contracting an edge (and deleting resulting loops) preserves connectedness. -/
theorem contractEdgeLoopless_connected {G : Graph α β} (hG : G.Connected) (e : β) :
    (contractEdgeLoopless G e).Connected := by
  rw [Graph.connected_iff_forall_reachable]
  obtain ⟨v₀, hv₀⟩ := hG.nonempty
  refine ⟨⟨G.contractProj {e} v₀, by simp [mem_image_of_mem _ hv₀]⟩, fun u v hu hv ↦ ?_⟩
  rw [vertexSet_contractEdgeLoopless] at hu hv
  obtain ⟨x, hx, rfl⟩ := hu
  obtain ⟨y, hy, rfl⟩ := hv
  obtain ⟨-, ⟨p⟩⟩ := Graph.reachable_def.mp (hG.reachable hx hy)
  suffices ∀ {a b : α} (q : G.Walk a b), a ∈ V(G) →
      (contractEdgeLoopless G e).Reachable (G.contractProj {e} a) (G.contractProj {e} b) from
    this p hx
  intro a b q ha
  induction q with
  | nil =>
    exact Graph.Reachable.refl (by simp [mem_image_of_mem _ ha])
  | @cons a b c f hfab p' ih =>
    by_cases hproj : G.contractProj {e} a = G.contractProj {e} b
    · rw [hproj]
      exact ih hfab.right_mem
    · have hfe : f ≠ e := by
        rintro rfl
        have hr : (G.restrict {f}).Reachable a b :=
          Graph.IsLink.reachable (e := f) ⟨mem_singleton f, hfab⟩
        exact hproj ((G.contractProj_eq_iff_reachable_restrict hfab.left_mem).mpr hr)
      have hlink : (G.contractEdges {e}).IsLink f (G.contractProj {e} a)
          (G.contractProj {e} b) := by
        rw [Graph.contractEdges_isLink]
        exact ⟨a, b, hfab, hfe, rfl, rfl⟩
      have hnotloop : ¬ ∃ z, (G.contractEdges {e}).IsLoopAt f z := by
        rintro ⟨z, hz⟩
        have hzz : (G.contractEdges {e}).IsLink f z z := Graph.isLink_self_iff.mpr hz
        rcases hlink.eq_and_eq_or_eq_and_eq hzz with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact hproj (h1.trans h2.symm)
        · exact hproj (h1.trans h2.symm)
      have hstep : (contractEdgeLoopless G e).IsLink f (G.contractProj {e} a)
          (G.contractProj {e} b) := by
        rw [contractEdgeLoopless, Graph.deleteEdges_isLink]
        exact ⟨hlink, hnotloop⟩
      exact hstep.reachable.trans (ih hfab.right_mem)

/-- **Lemma 1 (`lemma_bond_decrease`, `main.tex:317-321`).** For any finite-edge multigraph `G`
and any edge `e`, contracting `e` (with loop deletion) cannot increase the maximum bond size:
`|B(G / e)| ≤ |B(G)|`. -/
theorem maxBondCard_contractEdgeLoopless_le (G : Graph α β) [Finite E(G)] (e : β) :
    maxBondCard (contractEdgeLoopless G e) ≤ maxBondCard G := by
  rw [maxBondCard_eq_maxCocircuitCard, maxBondCard_eq_maxCocircuitCard,
    cycleMatroid_contractEdgeLoopless]
  exact maxCocircuitCard_contractRemoveLoops_le G.cycleMatroid e

/-- Variant of Lemma 1 for raw `Graph.contractEdges {e}` (without loop deletion). -/
theorem maxBondCard_contractEdges_le (G : Graph α β) [Finite E(G)] (e : β) :
    maxBondCard (G.contractEdges {e}) ≤ maxBondCard G := by
  rw [maxBondCard_eq_maxCocircuitCard, maxBondCard_eq_maxCocircuitCard,
    Graph.cycleMatroid_contractEdges]
  exact maxCocircuitCard_contract_le G.cycleMatroid e

/-- **Lemma 2 (`lemma_contract_bond`, `main.tex:327-330`).** If `G` is a connected finite
multigraph with `|V(G)| > 2`, then for any maximum-cardinality bond `B` of `G` there exists an
edge `e ∈ E(G) \ B` such that `B` remains a bond of `G / e` and `|B(G / e)| = |B(G)|`. -/
theorem exists_contractEdgeLoopless_isBond_and_maxBondCard_eq (G : Graph α β) [Finite V(G)]
    [Finite E(G)] (hG : G.Connected) (hV : 2 < V(G).ncard) {B : Set β} (hB : G.IsBond B)
    (hBcard : B.ncard = maxBondCard G) :
    ∃ e ∈ E(G), e ∉ B ∧ (contractEdgeLoopless G e).IsBond B ∧
      maxBondCard (contractEdgeLoopless G e) = maxBondCard G := by
  let M := G.cycleMatroid.removeLoops
  have _ : M.Finite := by
    have hsub : M.E ⊆ G.cycleMatroid.E := by
      rw [Matroid.removeLoops_ground_eq]
      intro x hx
      exact hx.mem_ground
    exact ⟨G.cycleMatroid.ground_finite.subset hsub⟩
  have hMrank : 2 ≤ M.rank := by
    rw [removeLoops_rank, Graph.cycleMatroid_rank_eq, Graph.componentCount_eq_one_iff.mpr hG]
    omega
  have hBM : M.IsCocircuit B :=
    (removeLoops_isCocircuit_iff G.cycleMatroid).mpr (Graph.cycleMatroid_isCocircuit_iff.mpr hB)
  have hBcardM : B.ncard = maxCocircuitCard M := by
    rw [hBcard, maxBondCard_eq_maxCocircuitCard, maxCocircuitCard_removeLoops]
  obtain ⟨e, heM, heB, _, _⟩ :=
    exists_contractRemoveLoops_isCocircuit_and_maxCocircuitCard_eq M hMrank hBM hBcardM
  have heE : e ∈ E(G) := by
    rw [← Graph.cycleMatroid_ground]
    rw [Matroid.removeLoops_ground_eq] at heM
    exact heM.mem_ground
  have hB' : (contractEdgeLoopless G e).IsBond B := by
    rw [← Graph.cycleMatroid_isCocircuit_iff, cycleMatroid_contractEdgeLoopless,
      contractRemoveLoops_isCocircuit_iff]
    exact ⟨Graph.cycleMatroid_isCocircuit_iff.mpr hB, heB⟩
  refine ⟨e, heE, heB, hB', le_antisymm (maxBondCard_contractEdgeLoopless_le G e) ?_⟩
  rw [← hBcard]
  exact ncard_le_maxBondCard (contractEdgeLoopless G e) hB'

/-- Any spanning subgraph `T ≤s G` equals the edge restriction `G.restrict E(T)`. -/
theorem restrict_edgeSet_eq_of_isSpanningSubgraph {G T : Graph α β} (hT : T ≤s G) :
    G.restrict E(T) = T := by
  refine Graph.ext (by rw [Graph.vertexSet_restrict, hT.vertexSet_eq]) fun e u v ↦ ?_
  rw [Graph.restrict_isLink, hT.le.isLink_iff', and_comm]

/-- **Lemma 3 (`lemma_edge_bound`, `main.tex:336-342`).** Let `G` be a connected loopless finite
multigraph, and let `T` be a spanning tree of `G`. Then `|E(G)| ≤ |B(G)| · |E(T)|`. -/
theorem ncard_edgeSet_le_maxBondCard_mul_ncard_spanningTree (G : Graph α β) [Finite E(G)]
    (hG : G.Connected) (hloop : G.Loopless) {T : Graph α β} (hT : T.IsSpanningTree G) :
    E(G).ncard ≤ maxBondCard G * E(T).ncard := by
  have _ : G.cycleMatroid.Loopless := cycleMatroid_loopless_of_graph_loopless hloop
  have hTrestrict : G.restrict E(T) = T :=
    restrict_edgeSet_eq_of_isSpanningSubgraph hT.isSpanningSubgraph
  have hBase : G.cycleMatroid.IsBase E(T) :=
    (hG.cycleMatroid_isBase_iff).mpr ⟨hT.le.edgeSet_mono, hTrestrict.symm ▸ hT⟩
  have hcard : E(T).ncard = G.cycleMatroid.rank := hBase.ncard_eq_rank
  have hbound := ncard_ground_le_rank_mul_maxCocircuitCard G.cycleMatroid
  rw [Graph.cycleMatroid_ground, ← hcard, ← maxBondCard_eq_maxCocircuitCard, Nat.mul_comm] at hbound
  exact hbound

end GraphBondsAndContraction

section MinimumSpanningTrees

variable {α β : Type*}

/-- A subgraph `T` is a minimum spanning tree (MST) of a weighted multigraph `(G, w)` if `T` is a
spanning tree of `G` minimizing `setWeight w E(T)` over all spanning trees of `G`. -/
def IsMinSpanningTree (G : Graph α β) (w : β → ℝ) (T : Graph α β) : Prop :=
  T.IsSpanningTree G ∧ ∀ T' : Graph α β, T'.IsSpanningTree G → setWeight w E(T) ≤ setWeight w E(T')

/-- Equivalence unfolding `IsMinSpanningTree`. -/
theorem isMinSpanningTree_iff (G : Graph α β) (w : β → ℝ) (T : Graph α β) :
    IsMinSpanningTree G w T ↔
      T.IsSpanningTree G ∧
        ∀ T' : Graph α β, T'.IsSpanningTree G → setWeight w E(T) ≤ setWeight w E(T') := by
  rfl

/-- A minimum spanning tree of `(G, w)` is in particular a spanning tree of `G`. -/
theorem IsMinSpanningTree.isSpanningTree {G : Graph α β} {w : β → ℝ} {T : Graph α β}
    (hT : IsMinSpanningTree G w T) : T.IsSpanningTree G := by
  exact hT.1

/-- For a spanning tree `T` of a connected multigraph `G`, `T` is a minimum spanning tree of
`(G, w)` if and only if its edge set `E(T)` is a minimum-weight base of `G.cycleMatroid`. -/
theorem isMinSpanningTree_iff_isMinWeightBase {G : Graph α β} (hG : G.Connected)
    (w : β → ℝ) {T : Graph α β} (hT : T.IsSpanningTree G) :
    IsMinSpanningTree G w T ↔ IsMinWeightBase G.cycleMatroid w E(T) := by
  have hBase : G.cycleMatroid.IsBase E(T) :=
    (hG.cycleMatroid_isBase_iff).mpr
      ⟨hT.le.edgeSet_mono, (restrict_edgeSet_eq_of_isSpanningSubgraph hT.isSpanningSubgraph).symm ▸
        hT⟩
  rw [isMinSpanningTree_iff, isMinWeightBase_iff]
  constructor
  · rintro ⟨_, hmin⟩
    refine ⟨hBase, fun B hB ↦ ?_⟩
    obtain ⟨hBE, hST⟩ := (hG.cycleMatroid_isBase_iff).mp hB
    have hEeq : E(G.restrict B) = B := by
      rw [Graph.edgeSet_restrict, inter_eq_right.mpr hBE]
    simpa only [hEeq] using hmin (G.restrict B) hST
  · rintro ⟨_, hmin⟩
    refine ⟨hT, fun T' hT' ↦ ?_⟩
    have hBase' : G.cycleMatroid.IsBase E(T') :=
      (hG.cycleMatroid_isBase_iff).mpr
        ⟨hT'.le.edgeSet_mono,
          (restrict_edgeSet_eq_of_isSpanningSubgraph hT'.isSpanningSubgraph).symm ▸ hT'⟩
    exact hmin E(T') hBase'

/-- For a spanning tree `T` of `G`, an edge `e` linking `u` and `v` in `G` with `e ∉ E(T)`, and
the `{u, v}`-path `p` in `T`, the edge set of `p` equals `G.cycleMatroid.fundCircuit e E(T) \ {e}`.
-/
theorem path_edges_eq_fundCircuit_sdiff {G T : Graph α β} (hT : T.IsSpanningTree G)
    {e : β} {u v : α} (he : G.IsLink e u v) (heT : e ∉ E(T))
    {p : T.Walk u v} (hp : p.IsPath) :
    {f : β | f ∈ p.edges} = G.cycleMatroid.fundCircuit e E(T) \ {e} := by
  have hG : G.Connected := hT.connected
  have hBase : G.cycleMatroid.IsBase E(T) :=
    (hG.cycleMatroid_isBase_iff).mpr
      ⟨hT.le.edgeSet_mono, (restrict_edgeSet_eq_of_isSpanningSubgraph hT.isSpanningSubgraph).symm ▸
        hT⟩
  let q : G.Walk u v := p.mapLe hT.le
  have hqpath : q.IsPath := (Graph.Walk.isPath_mapLe hT.le p).mpr hp
  have hqedges : q.edges = p.edges := Graph.Walk.edges_mapLe_eq_edges hT.le p
  have he_not_q : e ∉ q.edges := by
    rw [hqedges]
    intro hmem
    exact heT (p.edges_subset_edgeSet hmem)
  let c : G.Walk v v := Graph.Walk.cons e he.symm q
  have hc : c.IsCycle := (Graph.Walk.cons_isCycle_iff e he.symm q).mpr ⟨hqpath, he_not_q⟩
  have hC : G.cycleMatroid.IsCircuit {f : β | f ∈ c.edges} :=
    Graph.cycleMatroid_isCircuit_iff.mpr ⟨v, he.right_mem, c, hc, rfl⟩
  have hcedges : c.edges = e :: p.edges := by
    simp only [c, Graph.Walk.edges_cons, hqedges]
  have hCsub : {f : β | f ∈ c.edges} ⊆ insert e E(T) := by
    intro f hf
    rw [Set.mem_ofPred_eq, hcedges, List.mem_cons] at hf
    rcases hf with hfe | hf'
    · rw [hfe]
      exact mem_insert e E(T)
    · exact mem_insert_of_mem e (p.edges_subset_edgeSet hf')
  have hCeq : {f : β | f ∈ c.edges} = G.cycleMatroid.fundCircuit e E(T) :=
    hC.eq_fundCircuit_of_subset hBase.indep hCsub
  ext f
  rw [← hCeq, Set.mem_sdiff, mem_singleton_iff, Set.mem_ofPred_eq, Set.mem_ofPred_eq, hcedges,
    List.mem_cons]
  constructor
  · intro hf
    exact ⟨Or.inr hf, fun hfe ↦ heT (hfe ▸ p.edges_subset_edgeSet hf)⟩
  · rintro ⟨rfl | hf, hne⟩
    · exact absurd rfl hne
    · exact hf

/-- **Lemma 4 (`lemma_circuit_same_weight`, `main.tex:348-356`).** Suppose `T₁` and `T₂` are two
minimum spanning trees of a finite-edge weighted multigraph `(G, w)`. For an edge `e` linking `u`
and `v` in `G` that is in neither `T₁` nor `T₂`, let `f₁` (resp. `f₂`) be a maximum-weight edge on
`T₁`'s (resp. `T₂`'s) `{u, v}`-path. Then `w f₁ = w f₂`. -/
theorem weight_eq_of_isMinSpanningTree_path_max (G : Graph α β) [Finite E(G)] (w : β → ℝ)
    {T₁ T₂ : Graph α β} (hT₁ : IsMinSpanningTree G w T₁) (hT₂ : IsMinSpanningTree G w T₂)
    {e : β} {u v : α} (he : G.IsLink e u v) (he₁ : e ∉ E(T₁)) (he₂ : e ∉ E(T₂))
    {p₁ : T₁.Walk u v} (hp₁ : p₁.IsPath) {p₂ : T₂.Walk u v} (hp₂ : p₂.IsPath)
    {f₁ f₂ : β} (hf₁ : f₁ ∈ p₁.edges) (hf₂ : f₂ ∈ p₂.edges)
    (hmax₁ : ∀ g ∈ p₁.edges, w g ≤ w f₁) (hmax₂ : ∀ g ∈ p₂.edges, w g ≤ w f₂) :
    w f₁ = w f₂ := by
  have hG : G.Connected := hT₁.isSpanningTree.connected
  have hB₁ : IsMinWeightBase G.cycleMatroid w E(T₁) :=
    (isMinSpanningTree_iff_isMinWeightBase hG w hT₁.isSpanningTree).mp hT₁
  have hB₂ : IsMinWeightBase G.cycleMatroid w E(T₂) :=
    (isMinSpanningTree_iff_isMinWeightBase hG w hT₂.isSpanningTree).mp hT₂
  have hfc₁ := path_edges_eq_fundCircuit_sdiff hT₁.isSpanningTree he he₁ hp₁
  have hfc₂ := path_edges_eq_fundCircuit_sdiff hT₂.isSpanningTree he he₂ hp₂
  have heE : e ∈ G.cycleMatroid.E := by
    rw [Graph.cycleMatroid_ground]
    exact he.edge_mem
  have hf₁' : f₁ ∈ G.cycleMatroid.fundCircuit e E(T₁) \ {e} := hfc₁ ▸ hf₁
  have hf₂' : f₂ ∈ G.cycleMatroid.fundCircuit e E(T₂) \ {e} := hfc₂ ▸ hf₂
  refine weight_eq_of_isMinWeightBase_fundCircuit_max G.cycleMatroid w hB₁ hB₂ heE he₁ he₂ hf₁' hf₂'
    (fun g hg ↦ hmax₁ g ?_) (fun g hg ↦ hmax₂ g ?_)
  · have : g ∈ {f : β | f ∈ p₁.edges} := hfc₁.symm ▸ hg
    exact this
  · have : g ∈ {f : β | f ∈ p₂.edges} := hfc₂.symm ▸ hg
    exact this

end MinimumSpanningTrees

end Papers.arxiv_2409_16119
