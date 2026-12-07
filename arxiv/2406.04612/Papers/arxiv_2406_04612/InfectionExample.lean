module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yong-Min Shin, Siqing Li, Xin Cao, Won-Yong
   Shin, "Faithful and Accurate Self-Attention Attribution for Message Passing Neural Networks
   via the Computation Tree Viewpoint", arXiv:2406.04612 (v2), https://arxiv.org/abs/2406.04612.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_04612.ComplexityAndAblation

/-!
# Worked Infection-Dataset Computation Tree and Examples (Figure 2, Examples 1 & 2)

This module formalizes the concrete `10`-vertex Infection-dataset subgraph and `2`-layer GAT
computation tree from Figure 2, Observations `(O1)` and `(O2)`,
Example 1, and Example 2 (`main.tex:362-367`) of Yong-Min Shin,
Siqing Li, Xin Cao, and Won-Yong Shin, *"Faithful and Accurate Self-Attention Attribution for
Message Passing Neural Networks via the Computation Tree Viewpoint"* (`arXiv:2406.04612v2`), and
verifies joint non-vacuity of Proposition 3.5, the Section 3.5 sparsity bounds, and the Table 3
method separation on a genuine row-stochastic `2`-layer GAT:

1. **General short-flow characterizations (`flowsOfLength_one_self`, `flowsOfLength_two_of_adj`)
   and tree-node multiplicity (`card_compTreeNodes_at_depth_vertex`, `card_compTreeNodes`)**:
   explicit closed forms for length-`1` and length-`2` flow sets and node counts on any finite
   `Digraph V`.
2. **Figure 2 Infection-dataset subgraph (`InfectionNode`, `infectionDigraph`)**: the `10`-vertex
   self-looped directed subgraph on $\{6, 25, 27, 32, 40, 46, 53, 70, 75, 76\}$ centered at target
   node `27` (`20` directed arcs: `10` self-loops + `10` non-loop directed edges including both
   $e_{40,27}$ and $e_{27,40}$), verifying Observation `(O1)` (`#(flows ... .v40 .v27) = 2` vs
   `#(flows ... .v70 .v40) = 1`), Observation `(O2)` (node `70` appears `0` times at depths `0`
   and `1` and `1` time at depth `2`; node `40` appears `3` times in total across depths `0..2`),
   and total Figure 2(b) tree size `1 + 4 + 14 = 19` (`4` occurrences of target node `27`).
3. **Row-stochastic `2`-layer GAT (`infectionAttention`), Example 1 & Example 2**: verifies
   $\Lambda_{27}(e_{40,27}) = \{[e_{40,27}], [e_{40,27}, e_{27,27}]\}$, attention flows $[0.25]$ and
   $[0.9, 0.25]$, exact `GAtt` score $\phi_{40,27}^{27} = 1 \times 0.25 + 0.25 \times 0.9 = 0.475$
   (`19 / 40`), joint satisfaction of all hypotheses of Proposition 3.5 and Section 3.5, and strict
   separation `gattAvg < gatt < avgAtt < gattSim` (`19/80 < 19/40 < 23/40 < 23/20`) on $e_{40,27}$.

## Main declarations

- `Papers.arxiv_2406_04612.flowsOfLength_one_self`
- `Papers.arxiv_2406_04612.flowsOfLength_two_of_adj`
- `Papers.arxiv_2406_04612.flowsOfLength_two_of_not_adj`
- `Papers.arxiv_2406_04612.card_compTreeNodes_at_depth_vertex`
- `Papers.arxiv_2406_04612.card_compTreeNodes`
- `Papers.arxiv_2406_04612.InfectionNode`
- `Papers.arxiv_2406_04612.infectionDigraph`
- `Papers.arxiv_2406_04612.card_compTreeNodes_infectionDigraph`
- `Papers.arxiv_2406_04612.infection_flows_v40_v27`
- `Papers.arxiv_2406_04612.infection_card_flows_v40_v27`
- `Papers.arxiv_2406_04612.infection_card_flows_v70_v40`
- `Papers.arxiv_2406_04612.infection_obs_o2_v70_counts`
- `Papers.arxiv_2406_04612.infection_obs_o2_v40_counts`
- `Papers.arxiv_2406_04612.infectionAttention`
- `Papers.arxiv_2406_04612.infectionAttention_row_sum_eq_one`
- `Papers.arxiv_2406_04612.infection_example1_attentionFlows`
- `Papers.arxiv_2406_04612.infection_example2_gatt`
- `Papers.arxiv_2406_04612.infection_methods_strict_order`
- `Papers.arxiv_2406_04612.infection_section35_sparsity_bound`

## Source correspondence

- `main.tex` (`arXiv:2406.04612v2`) and Figure 2
  (`Example_Graph_infection_dataset_3.pdf`, `Example_ComputationGraph_infection_dataset_5.pdf`):
  - Figure 2 (`\label{fig:infectiondataset}`, `main.tex:252-263`): `InfectionNode`,
    `infectionDigraph`, `arcCount_infectionDigraph`, `card_compTreeNodes`,
    `card_compTreeNodes_infectionDigraph`.
  - Observation `(O1)` (`\label{obs:nonunique}`, `main.tex:273`) and `main.tex:286`:
    `infection_flows_v40_v27`, `infection_card_flows_v40_v27`, `infection_flows_v70_v40`,
    `infection_card_flows_v70_v40`.
  - Observation `(O2)` (`main.tex:274`): `card_compTreeNodes_at_depth_vertex`,
    `infection_obs_o2_v70_counts`, `infection_obs_o2_v40_counts`, `infection_obs_o2_v27_counts`.
  - Example 1 (`\label{ex:flowattentionflow}`, `main.tex:308-311`):
    `infection_example1_attentionFlows`.
  - Example 2 (`main.tex:362-367`): `infection_example2_gatt`, `infection_methods_strict_order`,
    `infection_section35_sparsity_bound`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2406_04612

open Finset Function

/-! ### Explicit Closed Forms for Length-`1` and Length-`2` Flows and Node Multiplicities -/

section ShortFlowsAndNodeCounts

variable {V : Type*}

/-- For `1 ≤ L` and `D.Adj i v`, the unique flow of length `1` starting at `(i, v)` and ending at
`v` is `[(i, v)]`. -/
theorem flowsOfLength_one_self [Fintype V] {D : Digraph V} {L : ℕ} (hL : 1 ≤ L)
    {v i : V} (hadj : D.Adj i v) :
    flowsOfLength D L v 1 i v = {[(i, v)]} := by
  classical
  rw [flowsOfLength_eq_map_finsetWalkLength le_rfl hL hadj, Nat.sub_self,
    Digraph.finsetWalkLength_zero]
  simp only [↓reduceDIte, Finset.map_singleton]
  change [(i, v) :: walkEdges (TauCeti.ArrowWalk.nil (Q := D.AdjHom) v)].toFinset = _
  simp [walkEdges_nil]

/-- In any finite digraph `D`, `D.finsetWalkLength 1 j v` is the singleton
`{(TauCeti.ArrowWalk.nil j).cons ⟨hjv⟩}` whenever `hjv : D.Adj j v`. -/
theorem finsetWalkLength_one_of_adj [Fintype V] {D : Digraph V} {j v : V} (hjv : D.Adj j v) :
    D.finsetWalkLength 1 j v =
      {TauCeti.ArrowWalk.cons (TauCeti.ArrowWalk.nil (Q := D.AdjHom) j) ⟨hjv⟩} := by
  classical
  ext p
  rw [Digraph.mem_finsetWalkLength_iff, Finset.mem_singleton]
  constructor
  · intro hp
    cases p with
    | nil =>
      change 0 = 1 at hp
      omega
    | @cons b _ q e =>
      cases q with
      | nil =>
        rcases e with ⟨_⟩
        rfl
      | cons q' _ =>
        change TauCeti.ArrowWalk.length q' + 1 + 1 = 1 at hp
        omega
  · rintro rfl
    rfl

/-- In any finite digraph `D`, `D.finsetWalkLength 1 j v = ∅` whenever `¬ D.Adj j v`. -/
theorem finsetWalkLength_one_of_not_adj [Fintype V] {D : Digraph V} {j v : V}
    (hnjv : ¬ D.Adj j v) :
    D.finsetWalkLength 1 j v = ∅ := by
  classical
  rw [Finset.eq_empty_iff_forall_notMem]
  intro p hp
  rw [Digraph.mem_finsetWalkLength_iff] at hp
  cases p with
  | nil =>
    change 0 = 1 at hp
    omega
  | @cons b _ q e =>
    cases q with
    | nil =>
      exact hnjv e.down
    | cons q' _ =>
      change TauCeti.ArrowWalk.length q' + 1 + 1 = 1 at hp
      omega

/-- For `2 ≤ L`, `D.Adj i j`, and `D.Adj j v`, the unique flow of length `2` starting at `(i, j)`
and ending at `v` is `[(i, j), (j, v)]`. -/
theorem flowsOfLength_two_of_adj [Fintype V] {D : Digraph V} {L : ℕ} (hL : 2 ≤ L)
    {v i j : V} (hij : D.Adj i j) (hjv : D.Adj j v) :
    flowsOfLength D L v 2 i j = {[(i, j), (j, v)]} := by
  classical
  rw [flowsOfLength_eq_map_finsetWalkLength (by omega) hL hij, show 2 - 1 = 1 from rfl,
    finsetWalkLength_one_of_adj hjv, Finset.map_singleton]
  change { (i, j) :: walkEdges (TauCeti.ArrowWalk.cons
      (TauCeti.ArrowWalk.nil (Q := D.AdjHom) j) ⟨hjv⟩) } = _
  rw [walkEdges_cons, walkEdges_nil, List.nil_append]

/-- For `2 ≤ L` and `¬ D.Adj j v`, no flow of length `2` from `(i, j)` can reach `v`. -/
theorem flowsOfLength_two_of_not_adj [Fintype V] {D : Digraph V} {L : ℕ} (hL : 2 ≤ L)
    {v i j : V} (hnjv : ¬ D.Adj j v) :
    flowsOfLength D L v 2 i j = ∅ := by
  by_cases hij : D.Adj i j
  · rw [flowsOfLength_eq_map_finsetWalkLength (by omega) hL hij, show 2 - 1 = 1 from rfl,
      finsetWalkLength_one_of_not_adj hnjv, Finset.map_empty]
  · exact flowsOfLength_eq_empty_of_not_adj hij

/-- Number of computation-tree nodes at depth `d ≤ L` in `CompTreeNode D L v` labeled by graph
vertex `u`: equals `#(D.finsetWalkLength d u v) = (D.adjMatrix ℕ ^ d) u v`. -/
theorem card_compTreeNodes_at_depth_vertex [Fintype V] [DecidableEq V]
    (D : Digraph V) {L d : ℕ} (hdL : d ≤ L) (v u : V) :
    #{x : CompTreeNode D L v | x.depth = d ∧ x.vertex = u} =
      (D.adjMatrix ℕ ^ d) u v := by
  classical
  rw [D.adjMatrix_pow_apply_eq_card_finsetWalkLength ℕ d u v, Nat.cast_id]
  rw [← Finset.card_image_of_injective _ (treeWalkEdges_walkToRoot_injective (D := D) (L := L)
      (v := v)),
    ← Finset.card_image_of_injective _ (walkEdges_injective (D := D) (u := u) (w := v))]
  congr 1
  ext es
  simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
    Digraph.mem_finsetWalkLength_iff]
  constructor
  · rintro ⟨x, ⟨hdep, rfl⟩, rfl⟩
    exact ⟨x.graphWalkToRoot, x.length_graphWalkToRoot.trans hdep,
      x.treeWalkEdges_walkToRoot_eq_walkEdges.symm⟩
  · rintro ⟨q, hqlen, rfl⟩
    have hqL : q.length ≤ L := hqlen.trans_le hdL
    refine ⟨CompTreeNode.ofGraphWalk q hqL, ?_, ?_⟩
    · exact ⟨(CompTreeNode.ofGraphWalk_depth q hqL).trans hqlen,
        CompTreeNode.ofGraphWalk_vertex q hqL⟩
    · rw [CompTreeNode.treeWalkEdges_walkToRoot_eq_walkEdges,
        CompTreeNode.walkEdges_graphWalkToRoot_ofGraphWalk]

/-- Total number of nodes in the height-`L` computation tree `CompTreeNode D L v`, equal to
`∑ d ∈ Finset.Iic L, ∑ u : V, (D.adjMatrix ℕ ^ d) u v`. -/
theorem card_compTreeNodes [Fintype V] [DecidableEq V] (D : Digraph V) (L : ℕ) (v : V) :
    Fintype.card (CompTreeNode D L v) =
      ∑ d ∈ Finset.Iic L, ∑ u : V, (D.adjMatrix ℕ ^ d) u v := by
  classical
  rw [← Finset.card_univ,
    Finset.card_eq_sum_card_fiberwise
      (f := fun x : CompTreeNode D L v ↦ x.depth) (t := Finset.Iic L)
      (fun x _ ↦ Finset.mem_Iic.mpr x.depth_le)]
  refine Finset.sum_congr rfl fun d hd ↦ ?_
  rw [Finset.card_eq_sum_card_fiberwise
      (f := fun x : CompTreeNode D L v ↦ x.vertex) (t := Finset.univ)
      (fun x _ ↦ Finset.mem_univ x.vertex)]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  rw [Finset.filter_filter]
  exact card_compTreeNodes_at_depth_vertex D (Finset.mem_Iic.mp hd) v u

end ShortFlowsAndNodeCounts

/-! ### `10`-Vertex Infection-Dataset Subgraph and `2`-Layer GAT Computation Tree -/

section InfectionDatasetSubgraph

/-- The `10` vertices $\{6, 25, 27, 32, 40, 46, 53, 70, 75, 76\}$ of the `2`-hop Infection-dataset
subgraph around target node `27`. -/
inductive InfectionNode : Type
  | v6 | v25 | v27 | v32 | v40 | v46 | v53 | v70 | v75 | v76
  deriving DecidableEq, Repr

/-- Finite enumeration of the `10` vertices of `InfectionNode`. -/
instance instFintypeInfectionNode : Fintype InfectionNode where
  elems := {.v6, .v25, .v27, .v32, .v40, .v46, .v53, .v70, .v75, .v76}
  complete x := by cases x <;> decide

@[simp]
theorem card_infectionNode : Fintype.card InfectionNode = 10 := by
  decide

/-- Decidable edge predicate for the `10`-vertex Infection-dataset message-passing digraph
(including GAT self-loops on every vertex and the `10` non-loop directed edges into nodes `27`,
`6`, and `40`, with bidirectional edges between `27` and `40`). -/
def infectionAdj (u w : InfectionNode) : Bool :=
  u == w ||
    match u, w with
    | .v6, .v27 | .v40, .v27 | .v75, .v27 => true
    | .v25, .v6 | .v46, .v6 | .v76, .v6 => true
    | .v27, .v40 | .v32, .v40 | .v53, .v40 | .v70, .v40 => true
    | _, _ => false

/-- The Infection-dataset message-passing digraph on `InfectionNode`. -/
def infectionDigraph : Digraph InfectionNode where
  Adj u w := infectionAdj u w = true

/-- Decidability of adjacency in `infectionDigraph`. -/
instance instDecidableRelInfectionAdj : DecidableRel infectionDigraph.Adj :=
  fun u w ↦ inferInstanceAs (Decidable (infectionAdj u w = true))

@[simp]
theorem infectionDigraph_adj_iff (u w : InfectionNode) :
    infectionDigraph.Adj u w ↔ infectionAdj u w = true := by
  rfl

/-- Every vertex in `infectionDigraph` carries a self-loop. -/
theorem infectionDigraph_adj_self (u : InfectionNode) :
    infectionDigraph.Adj u u := by
  cases u <;> decide

/-- Total directed arc count (`10` self-loops + `10` non-loop directed edges = `20`). -/
theorem arcCount_infectionDigraph :
    infectionDigraph.arcCount = 20 := by
  rw [infectionDigraph.arcCount_eq_card_filter]
  decide

/-- In the `2`-layer computation tree rooted at `v27`, the cumulative flow set
$\Lambda_{27}(e_{40,27})$ consists of the two flows `[(.v40, .v27)]` (length `1`) and
`[(.v40, .v27), (.v27, .v27)]` (length `2`). -/
theorem infection_flows_v40_v27 :
    flows infectionDigraph 2 .v27 .v40 .v27 =
      {[(.v40, .v27)], [(.v40, .v27), (.v27, .v27)]} := by
  classical
  have h1 : flowsOfLength infectionDigraph 2 .v27 1 .v40 .v27 = {[(.v40, .v27)]} :=
    flowsOfLength_one_self (by omega) (by decide)
  have h2 :
      flowsOfLength infectionDigraph 2 .v27 2 .v40 .v27 = {[(.v40, .v27), (.v27, .v27)]} :=
    flowsOfLength_two_of_adj le_rfl (by decide) (by decide)
  ext lam
  rw [mem_flows_iff]
  have hIcc : Finset.Icc (1 : ℕ) 2 = {1, 2} := by decide
  rw [hIcc]
  simp only [Finset.mem_insert, Finset.mem_singleton, exists_eq_or_imp, exists_eq_left]
  rw [h1, h2]
  simp

/-- Edge $e_{40,27}$ appears twice in the height-`2` computation tree rooted at `v27`. -/
theorem infection_card_flows_v40_v27 :
    #(flows infectionDigraph 2 .v27 .v40 .v27) = 2 := by
  rw [infection_flows_v40_v27]
  decide

/-- Distant edge $e_{70,40}$ has the single flow `[(.v70, .v40), (.v40, .v27)]` of length `2`. -/
theorem infection_flows_v70_v40 :
    flows infectionDigraph 2 .v27 .v70 .v40 = {[(.v70, .v40), (.v40, .v27)]} := by
  classical
  have h1 : flowsOfLength infectionDigraph 2 .v27 1 .v70 .v40 = ∅ :=
    flowsOfLength_one_eq_empty_of_ne (by decide)
  have h2 :
      flowsOfLength infectionDigraph 2 .v27 2 .v70 .v40 = {[(.v70, .v40), (.v40, .v27)]} :=
    flowsOfLength_two_of_adj le_rfl (by decide) (by decide)
  ext lam
  rw [mem_flows_iff]
  have hIcc : Finset.Icc (1 : ℕ) 2 = {1, 2} := by decide
  rw [hIcc]
  simp only [Finset.mem_insert, Finset.mem_singleton, exists_eq_or_imp, exists_eq_left]
  rw [h1, h2]
  simp

/-- Distant edge $e_{70,40}$ appears once in the height-`2` computation tree rooted at `v27`. -/
theorem infection_card_flows_v70_v40 :
    #(flows infectionDigraph 2 .v27 .v70 .v40) = 1 := by
  rw [infection_flows_v70_v40]
  decide

/-- Computable Boolean-to-`ℕ` adjacency matrix of `infectionDigraph`, coinciding with
`infectionDigraph.adjMatrix ℕ` so matrix powers evaluate directly via `decide`. -/
private def infectionNatAdj : Matrix InfectionNode InfectionNode ℕ :=
  Matrix.of fun u w ↦ if infectionAdj u w then 1 else 0

private theorem infectionDigraph_adjMatrix_eq :
    infectionDigraph.adjMatrix ℕ = infectionNatAdj := by
  ext u w
  simp [Digraph.adjMatrix_apply, infectionNatAdj]

/-- The height-`2` computation tree `CompTreeNode infectionDigraph 2 .v27` has `1 + 4 + 14 = 19`
nodes across depths `0`, `1`, and `2`. -/
theorem card_compTreeNodes_infectionDigraph :
    Fintype.card (CompTreeNode infectionDigraph 2 .v27) = 19 := by
  rw [card_compTreeNodes, infectionDigraph_adjMatrix_eq]
  decide

/-- Node `v70` (`2` hops from `v27`) has `0` occurrences at depth `0`, `0` occurrences at depth `1`,
and `1` occurrence at depth `2` in `CompTreeNode infectionDigraph 2 .v27`. -/
theorem infection_obs_o2_v70_counts :
    #{x : CompTreeNode infectionDigraph 2 .v27 | x.depth = 0 ∧ x.vertex = .v70} = 0 ∧
      #{x : CompTreeNode infectionDigraph 2 .v27 | x.depth = 1 ∧ x.vertex = .v70} = 0 ∧
      #{x : CompTreeNode infectionDigraph 2 .v27 | x.depth = 2 ∧ x.vertex = .v70} = 1 := by
  rw [card_compTreeNodes_at_depth_vertex infectionDigraph (by omega) .v27 .v70,
    card_compTreeNodes_at_depth_vertex infectionDigraph (by omega) .v27 .v70,
    card_compTreeNodes_at_depth_vertex infectionDigraph le_rfl .v27 .v70,
    infectionDigraph_adjMatrix_eq]
  decide

/-- Node `v40` (`1` hop from `v27`) has `0` occurrences at depth `0`, `1` occurrence at depth `1`,
and `2` occurrences at depth `2` (`0 + 1 + 2 = 3` occurrences in total) in
`CompTreeNode infectionDigraph 2 .v27`. -/
theorem infection_obs_o2_v40_counts :
    #{x : CompTreeNode infectionDigraph 2 .v27 | x.depth = 0 ∧ x.vertex = .v40} = 0 ∧
      #{x : CompTreeNode infectionDigraph 2 .v27 | x.depth = 1 ∧ x.vertex = .v40} = 1 ∧
      #{x : CompTreeNode infectionDigraph 2 .v27 | x.depth = 2 ∧ x.vertex = .v40} = 2 := by
  rw [card_compTreeNodes_at_depth_vertex infectionDigraph (by omega) .v27 .v40,
    card_compTreeNodes_at_depth_vertex infectionDigraph (by omega) .v27 .v40,
    card_compTreeNodes_at_depth_vertex infectionDigraph le_rfl .v27 .v40,
    infectionDigraph_adjMatrix_eq]
  decide

/-- Target node `v27` appears `1` time at depth `0`, `1` time at depth `1` (via `v27 -> v27`), and
`2` times at depth `2` (via `v27 -> v27 -> v27` and `v27 -> v40 -> v27`, giving `4` occurrences in
total) in `CompTreeNode infectionDigraph 2 .v27`. -/
theorem infection_obs_o2_v27_counts :
    #{x : CompTreeNode infectionDigraph 2 .v27 | x.depth = 0 ∧ x.vertex = .v27} = 1 ∧
      #{x : CompTreeNode infectionDigraph 2 .v27 | x.depth = 1 ∧ x.vertex = .v27} = 1 ∧
      #{x : CompTreeNode infectionDigraph 2 .v27 | x.depth = 2 ∧ x.vertex = .v27} = 2 := by
  rw [card_compTreeNodes_at_depth_vertex infectionDigraph (by omega) .v27 .v27,
    card_compTreeNodes_at_depth_vertex infectionDigraph (by omega) .v27 .v27,
    card_compTreeNodes_at_depth_vertex infectionDigraph le_rfl .v27 .v27,
    infectionDigraph_adjMatrix_eq]
  decide

end InfectionDatasetSubgraph

/-! ### Row-Stochastic `2`-Layer GAT Weights and Worked Attribution Comparisons -/

section WorkedAttributionExamples

/-- Edge attention weights $\alpha_{i,j}^l$ on `infectionDigraph` for a row-stochastic `2`-layer GAT
realizing $\alpha_{40,27}^1 = 0.9$, $\alpha_{40,27}^2 = 0.25$, and $\alpha_{27,27}^2 = 0.25$. -/
noncomputable def infectionAlpha (l : ℕ) (i j : InfectionNode) : ℝ :=
  if j == .v27 then
    if l == 1 then
      if i == .v40 then 9 / 10
      else if i == .v6 || i == .v75 || i == .v27 then 1 / 30
      else 0
    else
      if i == .v6 || i == .v40 || i == .v75 || i == .v27 then 1 / 4
      else 0
  else if j == .v6 then
    if i == .v25 || i == .v46 || i == .v76 || i == .v6 then 1 / 4 else 0
  else if j == .v40 then
    if i == .v27 || i == .v32 || i == .v53 || i == .v70 || i == .v40 then 1 / 5 else 0
  else
    if i == j then 1 else 0

/-- The `2`-layer GAT attention-matrix family $\mathbf{A}(l)$ on `infectionDigraph`. -/
noncomputable def infectionAttention (l : ℕ) : Matrix InfectionNode InfectionNode ℝ :=
  gatLayerMatrix infectionDigraph infectionAlpha l

/-- Every entry of `infectionAttention l` lies in `[0, 1]`. -/
theorem infectionAttention_bounds (l : ℕ) (u w : InfectionNode) :
    0 ≤ infectionAttention l w u ∧ infectionAttention l w u ≤ 1 := by
  simp only [infectionAttention, gatLayerMatrix_apply, infectionDigraph_adj_iff]
  by_cases hl : l == 1 <;> cases u <;> cases w <;>
    simp [infectionAdj, infectionAlpha, hl] <;> norm_num

/-- Every row of `infectionAttention l` sums to `1` (row-stochastic softmax normalization over
incoming neighbors in `infectionDigraph`). -/
theorem infectionAttention_row_sum_eq_one (l : ℕ) (j : InfectionNode) :
    ∑ i : InfectionNode, infectionAttention l j i = 1 := by
  have huniv : (Finset.univ : Finset InfectionNode) =
      {.v6, .v25, .v27, .v32, .v40, .v46, .v53, .v70, .v75, .v76} := rfl
  rw [huniv]
  by_cases hl : l == 1 <;> cases j <;>
    simp [infectionAttention, gatLayerMatrix_apply, infectionDigraph_adj_iff, infectionAdj,
      infectionAlpha, hl] <;> norm_num

/-- `infectionAttention` vanishes outside the directed arcs of `infectionDigraph`. -/
theorem infectionAttention_supported (l : ℕ) {i j : InfectionNode}
    (hnadj : ¬ infectionDigraph.Adj i j) :
    infectionAttention l j i = 0 :=
  gatLayerMatrix_eq_zero_of_not_adj infectionDigraph infectionAlpha l hnadj

/-- Under `infectionAttention`, the two flows $\lambda_{40,27,27}^1 = [e_{40,27}]$ and
$\lambda_{40,27,27}^2 = [e_{40,27}, e_{27,27}]$ have attention flows `[1 / 4]` ($[0.25]$) and
`[9 / 10, 1 / 4]` ($[0.9, 0.25]$), respectively. -/
theorem infection_example1_attentionFlows :
    attentionFlow 2 infectionAttention [(.v40, .v27)] = [1 / 4] ∧
      attentionFlow 2 infectionAttention [(.v40, .v27), (.v27, .v27)] = [9 / 10, 1 / 4] := by
  constructor
  · rw [attentionFlow_singleton 2 infectionAttention (by omega)]
    simp [infectionAttention, gatLayerMatrix_apply, infectionDigraph_adj_iff, infectionAdj,
      infectionAlpha]
  · rw [attentionFlow_cons 2 infectionAttention (.v40, .v27) [(.v27, .v27)] le_rfl,
      attentionFlow_singleton 2 infectionAttention (by omega)]
    simp [infectionAttention, gatLayerMatrix_apply, infectionDigraph_adj_iff, infectionAdj,
      infectionAlpha]

/-- Exact evaluation of `gatt` on $e_{40,27}$ for target `v27`:
$\phi_{40,27}^{27} = 1 \times 0.25 + 0.25 \times 0.9 = 19 / 40$ ($0.475$), coinciding with the
cumulative matrix-product sum on a genuine `10`-vertex row-stochastic `2`-layer GAT. -/
theorem infection_example2_gatt :
    gatt infectionDigraph 2 infectionAttention .v27 .v40 .v27 =
        1 * (1 / 4) + (1 / 4) * (9 / 10) ∧
      gatt infectionDigraph 2 infectionAttention .v27 .v40 .v27 = 19 / 40 ∧
      (∑ m ∈ Finset.Icc 1 2,
          cumulAttention 2 infectionAttention (2 - m) .v27 .v27 *
            infectionAttention m .v27 .v40) = 19 / 40 := by
  obtain ⟨haf1, haf2⟩ := infection_example1_attentionFlows
  have hgatt :
      gatt infectionDigraph 2 infectionAttention .v27 .v40 .v27 =
        1 * (1 / 4) + (1 / 4) * (9 / 10) := by
    rw [gatt_eq_sum_flows, infection_flows_v40_v27, Finset.sum_pair (by decide), haf1, haf2,
      contribAdjust_singleton, firstAttentionWeight_cons, contribAdjust_cons,
      firstAttentionWeight_cons, List.prod_singleton]
  have hval : (1 : ℝ) * (1 / 4) + (1 / 4) * (9 / 10) = 19 / 40 := by norm_num
  have hprop :=
    gatt_gatLayerMatrix_eq_sum_cumulAttention infectionDigraph 2 infectionAlpha .v27 .v40 .v27
  exact ⟨hgatt, hgatt.trans hval, hprop.symm.trans (hgatt.trans hval)⟩

/-- Exact evaluation of `gattAvg`, `gatt`, `avgAtt`, and `gattSim` on $e_{40,27}$ for target `v27`,
exhibiting the strict separation `gattAvg < gatt < avgAtt < gattSim`
(`19/80 < 19/40 < 23/40 < 23/20`). -/
theorem infection_methods_strict_order :
    gattAvg infectionDigraph 2 infectionAttention .v27 .v40 .v27 = 19 / 80 ∧
      gatt infectionDigraph 2 infectionAttention .v27 .v40 .v27 = 19 / 40 ∧
      avgAtt 2 infectionAttention .v40 .v27 = 23 / 40 ∧
      gattSim infectionDigraph 2 infectionAttention .v27 .v40 .v27 = 23 / 20 ∧
      gattAvg infectionDigraph 2 infectionAttention .v27 .v40 .v27 <
        gatt infectionDigraph 2 infectionAttention .v27 .v40 .v27 ∧
      gatt infectionDigraph 2 infectionAttention .v27 .v40 .v27 <
        avgAtt 2 infectionAttention .v40 .v27 ∧
      avgAtt 2 infectionAttention .v40 .v27 <
        gattSim infectionDigraph 2 infectionAttention .v27 .v40 .v27 := by
  obtain ⟨_, hgatt, _⟩ := infection_example2_gatt
  obtain ⟨haf1, haf2⟩ := infection_example1_attentionFlows
  have hgattAvg :
      gattAvg infectionDigraph 2 infectionAttention .v27 .v40 .v27 = 19 / 80 := by
    rw [gattAvg_eq_gatt_div_card, hgatt, infection_card_flows_v40_v27]
    norm_num
  have havgAtt : avgAtt 2 infectionAttention .v40 .v27 = 23 / 40 := by
    have hIcc : Finset.Icc (1 : ℕ) 2 = {1, 2} := by decide
    rw [avgAtt_def, hIcc, Finset.sum_pair (by decide)]
    simp [infectionAttention, gatLayerMatrix_apply, infectionDigraph_adj_iff, infectionAdj,
      infectionAlpha]
    norm_num
  have hgattSim :
      gattSim infectionDigraph 2 infectionAttention .v27 .v40 .v27 = 23 / 20 := by
    rw [gattSim_eq_sum_flows, infection_flows_v40_v27, Finset.sum_pair (by decide), haf1, haf2,
      firstAttentionWeight_cons, firstAttentionWeight_cons]
    norm_num
  refine ⟨hgattAvg, hgatt, havgAtt, hgattSim, ?_, ?_, ?_⟩
  · rw [hgattAvg, hgatt]; norm_num
  · rw [hgatt, havgAtt]; norm_num
  · rw [havgAtt, hgattSim]; norm_num

/-- Non-vacuity witness for `sum_entryZeroNorm_cumulAttention_add_layers_le` on the `10`-vertex
`2`-layer Infection-dataset GAT: total nonzeros across `C_2(1), C_2(0), A(1), A(2)`
(`20 + 10 + 20 + 20 = 70`) are bounded by `2 * ‖T^1‖_0 + 2 * |E| = 2 * 20 + 2 * 20 = 80`. -/
theorem infection_section35_sparsity_bound :
    (∑ m ∈ Finset.Icc 1 2, (cumulAttention 2 infectionAttention (2 - m)).entryZeroNorm) +
        (∑ m ∈ Finset.Icc 1 2, (infectionAttention m).entryZeroNorm) ≤
      2 * (infectionDigraph.adjMatrix ℝ ^ (2 - 1)).entryZeroNorm +
        2 * infectionDigraph.arcCount :=
  sum_entryZeroNorm_cumulAttention_add_layers_le
    infectionDigraph_adj_self 2 (fun l _ _ _ hnadj ↦ infectionAttention_supported l hnadj)

end WorkedAttributionExamples

end Papers.arxiv_2406_04612
