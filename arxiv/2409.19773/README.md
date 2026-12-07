# The problem of computing a $2$-T-connected spanning subgraph with minimum number of edges in directed graphs

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Raed Jaberi and Reham Mansour (`arXiv:2409.19773v1`), proved entirely under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) — including complete proofs of
all four cited graph-theoretic pillars (Italiano–Laura–Santaroni 2012, Georgiadis–Tarjan 2005,
Edmonds 1972 for $k = 2$, and Mader 1985 for $k = 2$).

## Source & Attribution

- **Title**: *The problem of computing a $2$-T-connected spanning subgraph with minimum number of edges in directed graphs*
- **Author(s)**: Raed Jaberi, Reham Mansour
- **Copyright**: Copyright © 2024 Raed Jaberi, Reham Mansour (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2409.19773 (`arXiv:2409.19773v1`, September 2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Formalization License**: Apache License 2.0 (`Apache-2.0`, https://www.apache.org/licenses/LICENSE-2.0)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

Given a directed graph $G = (V, E)$ on $n = |V|$ vertices with $m = |E|$ directed edges and a
subset $T \subseteq V$, $G$ is **$2$-$T$-connected** if $G$ is $2$-edge-connected and no vertex in
$T$ is a strong articulation point. The **M2TC** problem asks for a $2$-$T$-connected spanning
subgraph of $G$ with minimum number of edges, generalizing both minimum $2$-edge-connected
spanning subgraph ($T = \emptyset$) and minimum $2$-vertex-connected spanning subgraph ($T = V$,
$n \ge 3$).

This formalization builds directly on Mathlib's `Digraph`, TauCeti's directed-connectivity and
Menger-theorem library (`TauCeti.IsArcStrong`, `TauCeti.IsVertexStrong`, `TauCeti.ArrowWalk`,
`Digraph.forall_reachableAvoiding_iff_exists_paths`), CslibFrontier's `Digraph.reverse`,
`Digraph.IsOutArborescence`, and `CslibFrontier.Computability.WordRAM`, and Cslib's `Cslib.WordRAM`
and `Cslib.FreeM` models.

## Formalized Results

| Source item (`main.tex`) | Lean declaration(s) | Summary |
| :--- | :--- | :--- |
| Section 1 definitions (`main.tex:64-71`) | `IsStronglyConnected`, `IsStrongArticulationPoint`, `IsStrongBridge`, `IsTwoEdgeConnected`, `IsTwoVertexConnected`, `IsTwoTConnected`, `IsOptimalM2TC`, `Dominates`, `IsNontrivialDominator`, `AreIndependentSpanningTrees` (`Defs.lean`) | Core connectivity predicates, equivalences with `TauCeti.IsArcStrong 2` / `IsVertexStrong 2`, specializations at `T = ∅` and `T = Set.univ`, and `2n ≤ \|E\|` lower bound (`two_mul_card_le_arcCount_of_isTwoTConnected`). |
| Figure 1(b) observation (`main.tex:283`) | `twoEdgeConnected_not_implies_twoTConnected` (`Algorithms.lean`) | Concrete `Fin 5` digraph that is $2$-edge-connected but not $2$-$T$-connected. |
| Italiano–Laura–Santaroni (2012, Thm 5.2) | `isStrongArticulationPoint_iff_isNontrivialDominator_or_reverse` (`Dominators.lean`) | Characterization of strong articulation points as non-trivial dominators in `G(u)` or `G^R(u)`. |
| Georgiadis–Tarjan (2005) | `exists_lowHighRank_of_isFlatFlowgraph` (`LowHighOrder.lean`), `exists_independentSpanningTrees` (`IndependentTrees.lean`), `dominates_iff_of_independentSpanningTrees` (`Dominators.lean`) | Existence of two independent spanning out-arborescences in every finite flowgraph and preservation of non-trivial dominators. |
| Edmonds (1972, $k=2$) & Mader (1985, $k=2$) | `exists_two_disjoint_outArborescences`, `arcCount_le_four_mul_sub_one_of_isMinimalTwoEdgeConnected`, `arcCount_le_four_mul_of_isMinimalTwoVertexConnected` (`MinimalBounds.lean`) | `≤ 4(n - 1) ≤ 4n` edges for minimal $2$-edge-connected digraphs and `≤ 4n` edges for minimal $2$-vertex-connected digraphs. |
| Algorithm 2.1 (`main.tex:289-324`) | `algo1WordRAMProgram`, `algo1CoreCode` (`WordRAMAlgos.lean`); `algo1Prog`, `algo1`, `algo1LiteralCase3b_not_twoTConnected_counterexample` (`Algorithms.lean`) | Repaired Algorithm 2.1 both as a concrete `Cslib.WordRAM` standard-basis program (`Program .standard 40`) and as a `Cslib.FreeM` program with proved canonical oracle (`canonicalM2TCOracle`), plus `Fin 4` counterexample to the literal overwrite on line 22 (`main.tex:317`). |
| Lemma 2.2 (`main.tex:328`) | `algo1WordRAM_execWithin_spec` (`WordRAMAlgos.lean`); `algo1Prog_feasible`, `algo1_feasible` (`Algorithms.lean`) | Output of repaired Algorithm 2.1 is a feasible $2$-$T$-connected spanning subgraph of `G`. |
| Theorem 2.3 (`main.tex:340`) | `algo1WordRAM_four_approximation` (`WordRAMAlgos.lean`); `algo1Prog_arcCount_le_eight_mul`, `algo1_arcCount_le_eight_mul`, `algo1_four_approximation` (`Algorithms.lean`) | Output of repaired Algorithm 2.1 has at most `8n` edges, yielding a $4$-approximation for M2TC. |
| Theorem 2.4 (`main.tex:358-360`) | `algo1WordRAM_executesList_quadratic` (`WordRAMAlgos.lean`); `algo1Prog_cost_le_quadratic` (`Algorithms.lean`) | Concrete `Cslib.WordRAM` `ExecutesList` runtime `≤ (6 * C + 200) * m^2` ($O((C + 1)m^2)$) charging every executed instruction including input parsing, scanning, deduplication, subroutine calls, and `halt` (and `≤ 10 * C * m^2` subroutine query cost via `FreeM`). |
| Lemma 3.1 (`main.tex:369-374`) | `minimalTwoTWordRAMProgram`, `minimalTwoTWordRAM_executesList_quadratic`, `minimalTwoTWordRAM_approx_of_edge_bound` (`WordRAMAlgos.lean`); `minimalTwoTProg`, `lemma_3_1_approx_of_minimalTwoT_edge_bound` (`Algorithms.lean`) | If every minimal $2$-$T$-connected digraph has at most `rn` edges (`r > 1`), greedy pruning is an `(r / 2)`-approximation algorithm running in `≤ (2 * C + 40) * m^2` ($O((C + 1)m^2)$) Word-RAM instructions. |
| Algorithm 4.1 (`main.tex:382-395`) | `algo2WordRAMProgram`, `algo2WordRAM_execWithin_spec`, `algo2WordRAM_four_approximation` (`WordRAMAlgos.lean`); `algo2Prog`, `algo2`, `algo2Prog_spec`, `algo2_four_approximation` (`Algorithms.lean`) | Algorithm 2.1 followed by $2$-$T$-connected edge pruning outputs a minimal $2$-$T$-connected spanning subgraph with at most `8n` edges and approximation factor `4`. |
| Theorem 4.2 (`main.tex:396-398`) | `algo2_pruning_execWithin_n_nm`, `algo2WordRAM_executesList_quadratic` (`WordRAMAlgos.lean`); `algo2Prog_pruning_cost_le`, `algo2Prog_cost_le_quadratic` (`Algorithms.lean`) | Concrete `Cslib.WordRAM` runtime bounds: lines 2–5 take `≤ (72 * C + 1800) * n * (n + m + 1) + 22` ($O((C+1)n(n+m))$) instructions and all of Algorithm 4.1 takes `≤ (78 * C + 2000) * m^2` ($O((C+1)m^2)$) instructions including `halt`. |
| Section 4 observation (`main.tex:402`) | `algo2_eq_self_of_isMinimalTwoTConnected`, `arcCount_le_eight_mul_of_isMinimalTwoTConnected` (`Algorithms.lean`) | Algorithm 4.1 is the identity on minimal $2$-$T$-connected digraphs; consequently every finite minimal $2$-$T$-connected digraph has at most `8n` edges. |

## Module Structure

- `Papers/arxiv_2409_19773/Defs.lean`: Core digraph connectivity, minimality, M2TC optimality, and
  flowgraph dominator definitions and foundational lemmas.
- `Papers/arxiv_2409_19773/Dominators.lean`: Italiano–Laura–Santaroni (2012, Theorem 5.2),
  Georgiadis–Tarjan (2005) dominator preservation, spanning out-arborescences, and complement-graph
  lifting for Algorithm 2.1 Case 3(a).
- `Papers/arxiv_2409_19773/LowHighOrder.lean`: Low-high ordering existence for finite flat
  flowgraphs via edge-minimal Menger in-degree 2 and vertex-bypass recursion.
- `Papers/arxiv_2409_19773/IndependentTrees.lean`: Georgiadis–Tarjan (2005) construction of two
  independent spanning trees via dominator trees, flat derived graphs, and twin lexicographic codes.
- `Papers/arxiv_2409_19773/MinimalBounds.lean`: Self-contained proofs of Edmonds' branching theorem
  for $k = 2$ (via Lovász 1976) and Mader's minimal $2$-vertex-connected edge bound for $k = 2$.
- `Papers/arxiv_2409_19773/Algorithms.lean`: `Cslib.FreeM` query/cost formalization of Algorithms
  2.1 and 4.1 and greedy minimal $2$-$T$-connected pruning, Theorems 2.3, 2.4, and 4.2, Lemmas 2.2
  and 3.1, the line-22 counterexample, and concrete non-vacuity witnesses
  (`joint_nonvacuity_witness_K4`).
- `Papers/arxiv_2409_19773/WordRAMDefs.lean`: Concrete `Cslib.WordRAM` graph/instance encodings,
  memory layout, register bank, `M2TCWordRAMSubroutines` contracts (`SubroutineSpecFor`), and
  shared insertion/buffer primitives.
- `Papers/arxiv_2409_19773/WordRAMCopy.lean`: Concrete Word-RAM loops for active-sublist
  filtering, boolean vector copying, and edge-list appending (`O(m)` / `O(n + m)`).
- `Papers/arxiv_2409_19773/WordRAMAppend.lean`: Specifications for deduplicated edge-list
  appending (`appendEdgeListCode`, `appendSkipEdgeListCode`) and output formatting
  (`copyEdgeListToResCode`, `copyResToOutCode`).
- `Papers/arxiv_2409_19773/WordRAMPrune.lean`: Concrete Word-RAM greedy $2$-edge-connected
  (`pruneTwoEdgeCode`) and $2$-$T$-connected (`pruneTwoTLoopCode`, `minimalTwoTLoopCode`,
  `pruneTwoTOnResCode`) pruning loops with exact instruction bounds.
- `Papers/arxiv_2409_19773/WordRAMHelpers.lean`: Word-RAM setup (`setupAlgoCode`), target-set
  counting, input edge copying (`copyInputToWbCode`), and complement-graph construction
  (`copyComplToWbCode`).
- `Papers/arxiv_2409_19773/WordRAMCases.lean`: Concrete Word-RAM implementations and proofs for
  Algorithm 2.1 Case 3(a) (`case3aOneVertexCode`, `case3aCode`) and Case 3(b) (`case3bCode`).
- `Papers/arxiv_2409_19773/WordRAMAlgos.lean`: Top-level computable `Program .standard 40`
  implementations (`algo1WordRAMProgram`, `minimalTwoTWordRAMProgram`, `algo2WordRAMProgram`)
  and full `ExecWithin`/`ExecutesList` specifications for Theorem 2.4, Lemma 3.1, and
  Theorem 4.2.
- `Papers/arxiv_2409_19773/WordRAMWitness.lean`: Concrete `sub3 : M2TCWordRAMSubroutines`
  implementation on `Fin 3` and unconditional non-degenerate `K₃` joint non-vacuity witness
  (`joint_nonvacuity_witness_K3_wordRAM`) instantiating Theorems 2.3, 2.4, and 4.2 and Lemma 3.1
  on `Cslib.WordRAM` across all target subsets `T : Fin 3 → Bool`.

## Formalization Notes

1. **Algorithm 2.1, line 22 (`main.tex:317`, `arXiv:2409.19773v1`)**:
   In the pseudocode of Algorithm 2.1 (Case 3(b), when $2 < |T| < n$), line 6 computes a minimal
   $2$-edge-connected subgraph $G_\alpha = (V, E_\alpha)$, lines 19–20 add $T_1^w \cup T_2^w$ into
   $E_\alpha$, line 21 computes independent spanning trees $T_1^R, T_2^R$ of $G^R(w)$, and line 22
   then writes $E_\alpha \to T_1^w \cup T_2^w$ before lines 23–24 add the reversals of
   $T_1^R \cup T_2^R$. Executed literally, line 22 overwrites $E_\alpha$ and discards the minimal
   $2$-edge-connected subgraph computed on line 6, which can produce a subgraph that is not
   $2$-edge-connected (and hence not $2$-$T$-connected). The theorem
   `Papers.arxiv_2409_19773.algo1LiteralCase3b_not_twoTConnected_counterexample` establishes this
   on the complete loopless digraph $K_4$ (`Fin 4`) with $T = \{1, 2, 3\}$, $w = 0 \notin T$, and
   both independent-tree pairs chosen as the out-star rooted at $0$ (whose union with its reversal
   gives vertex $1$ in-degree $1 < 2$). The proof of Theorem 2.3 (`main.tex:354`) clearly intends
   that $E_\alpha$ retain the minimal $2$-edge-connected subgraph from line 6 alongside the four
   spanning trees (giving at most $4n + 4(n-1) \le 8n$ edges). Omitting the stray overwrite on
   line 22 restores Lemma 2.2 and all downstream results (`algo1WordRAMProgram`, `algo1Prog`,
   `algo1_feasible`, `algo1_arcCount_le_eight_mul`, `algo2WordRAMProgram`, `algo2Prog_spec`).

2. **Running-time model for Theorems 2.4 and 4.2 and Lemma 3.1 (`main.tex:358-363, 369-374, 396-401`)**:
   The proofs of Theorems 2.4 and 4.2 and Lemma 3.1 in `arXiv:2409.19773v1` invoke five literature
   subroutines ($O(n+m)$ $2$-edge- and $2$-$T$-connectivity testing from Italiano–Laura–Santaroni
   2012; $O(n^2)$ minimal $2$-vertex-connected subgraph from Georgiadis 2011 /
   Georgiadis–Italiano–Karanasiou 2020; $O(n+m)$ spanning trees; and $O(n+m)$ independent spanning
   trees from Georgiadis–Tarjan 2005). In `WordRAMDefs.lean`–`WordRAMWitness.lean`, all three
   algorithms are formalized as concrete, computable `Cslib.WordRAM` standard-basis programs
   (`algo1WordRAMProgram`, `minimalTwoTWordRAMProgram`, `algo2WordRAMProgram`) parameterized by
   concrete `M2TCWordRAMSubroutines` satisfying `SubroutineSpecFor sub n C W`. The theorems
   `algo1WordRAM_executesList_quadratic`, `minimalTwoTWordRAM_executesList_quadratic`,
   `minimalTwoTWordRAM_approx_of_edge_bound`, `algo2_pruning_execWithin_n_nm`, and
   `algo2WordRAM_executesList_quadratic` charge **100% of executed Word-RAM instructions**
   (including input parsing, target-set counting, array copying, complement re-indexing, edge
   deduplication, greedy pruning loops, subroutine setup and calls, output encoding, and `halt`)
   under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). The complementary
   `Cslib.FreeM` query-cost theorems in `Algorithms.lean` (`algo1Prog_cost_le_quadratic`,
   `minimalTwoTProg_cost_le_quadratic`, `algo2Prog_pruning_cost_le`,
   `algo2Prog_cost_le_quadratic`) are also retained alongside their proved canonical oracle.
