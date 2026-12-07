# Weakly Negative Circles Versus Best Clustering in Signed Graphs (`arXiv:2405.03114`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *Weakly Negative Circles Versus Best Clustering in Signed Graphs* by
Michael G. Gottstein, Leila Parsaei-Majd, and Thomas Zaslavsky.

## Source & Attribution

- **Title**: *Weakly Negative Circles Versus Best Clustering in Signed Graphs*
- **Authors**: Michael G. Gottstein, Leila Parsaei-Majd, Thomas Zaslavsky
- **Source**: [https://arxiv.org/abs/2405.03114](https://arxiv.org/abs/2405.03114)
  (`arXiv:2405.03114v1`, published 2024-05-05; staged TeX source: `main.tex`;
  no DOI supplied)
- **Copyright**: Copyright © 2024 Michael G. Gottstein, Leila Parsaei-Majd, Thomas Zaslavsky
  (retained under CC BY 4.0)
- **License**: Creative Commons Attribution 4.0 International (**CC BY 4.0**) —
  [https://creativecommons.org/licenses/by/4.0/](https://creativecommons.org/licenses/by/4.0/)
  (legal code: [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode))
- **Disclaimer of Warranties**: The source work and this adapted formalization are provided
  "AS-IS" without warranties or representations of any kind (see Section 5 of CC BY 4.0).
- **Adaptation Notice**: The Lean 4 modules (`Papers/arxiv-2405.03114.lean`,
  `Papers/arxiv-2405.03114/*.lean`) and accompanying documentation (`README.md`) are
  an AI-generated formalization adapted and modified from the source preprint.
- **Non-Endorsement**: Neither the authors nor the licensors endorse this formalization, and no
  endorsement by the authors is implied.

## Scope

All formalizable statements in `main.tex` are proved under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s, no
external axioms, and no conjectural hypotheses:

- Underlying multigraphs are modeled via Mathlib's `Graph α β` (allowing parallel edges while
  forbidding loops via `[G.Loopless]`, matching the paper's standing assumption).
- Equality and packing characterizations (`Proposition`) are proved under the natural finite-edge
  assumption `[Finite E(Sg.graph)]`.
- Both the `Observation` and the main structural `Theorem` (including both forward and converse
  directions) are proved without any finiteness restriction.
- The informal $O(n^2)$ asymptotic complexity estimate for Steps 1–6 is an informal runtime remark
  without a formal RAM complexity model; the exact mathematical equivalence of the six-step
  recognition conditions and the optimality of the positive-component clustering (Step 6) are
  fully proved.

## Module and Result Mapping

| Source item (`main.tex`) | Lean declaration(s) | Module |
|:--- |:--- |:--- |
| Signed multigraphs, $\Sigma^+$, weakly negative circles, Davis's theorem, $Q, w, t$ | `SignedGraph`, `SignedGraph.davis_isClusterable_iff`, `SignedGraph.inclusterabilityIndex`, `SignedGraph.weaklyNegPackingNum`, `SignedGraph.weaklyNegCircleCount` | `PaperLib.Combinatorics.SignedGraph.Basic` |
| Multigraph circles, $F(\Gamma)$, subgraph blocks, cactus graphs | `Graph.IsCircle`, `Graph.bridgeSubgraph`, `Graph.IsBlockSubgraph`, `Graph.IsCactus`, `Graph.isCactus_iff_connected_and_pairwise_disjoint_isCircle` | `PaperLib.Combinatorics.SignedGraph.Cactus` |
| Proposition: $Q = t \iff w = t \iff$ edge-disjoint weakly negative circles | `SignedGraph.tfae_inclusterabilityIndex_eq_weaklyNegCircleCount` | `Papers.«arxiv-2405.03114».IndexBounds` |
| Example ($K_4$ with two nonadjacent negative edges, $w = 1 < Q = 2 < t = 4$) | `SignedGraph.k4TwoNeg`, `SignedGraph.k4TwoNeg_invariants` | `Papers.«arxiv-2405.03114».IndexBounds` |
| Observation: at most one shared vertex with any all-positive or other weakly negative circle | `SignedGraph.inter_circleVertexSet_subsingleton_of_disjoint_weaklyNegCircle`, `SignedGraph.ncard_inter_circleVertexSet_le_one_of_disjoint_weaklyNegCircle` | `Papers.«arxiv-2405.03114».IndexBounds` |
| Main Theorem: bridge-forest cactus characterization | `SignedGraph.HasBridgeCactusDecomposition`, `SignedGraph.pairwise_disjoint_isWeaklyNegCircle_iff_hasBridgeCactusDecomposition` | `Papers.«arxiv-2405.03114».Characterization` |
| Optimal clustering and minimum disagreeing set | `SignedGraph.posComponentPartition_optimal_of_pairwise_disjoint` | `Papers.«arxiv-2405.03114».Characterization` |
| Steps 1–6 recognition equivalence | `SignedGraph.recognitionCondition`, `SignedGraph.recognitionCondition_iff_pairwise_disjoint`, `SignedGraph.posComponentPartition_optimal_of_recognitionCondition` | `Papers.«arxiv-2405.03114».Characterization` |
| Non-degenerate witness ($K_3$ positive block + 2-triangle cactus + cross-component negative edges, $w = Q = t = 2$) | `SignedGraph.bridgeCactusWitness`, `SignedGraph.bridgeCactusWitness_invariants` | `Papers.«arxiv-2405.03114».Characterization` |

## Build and Verification

```bash
lake build
lake exe runLinter --no-build
lake exe axioms --module 'Papers.«arxiv-2405.03114»'
```
