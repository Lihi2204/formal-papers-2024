# Formalization of *On the mod $k$ chromatic index of graphs* (`arXiv:2403.03614v3`)

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *On the mod $k$ chromatic index of graphs*
- **Author(s)**: Oothan Nweit, Daqing Yang
- **Copyright**: Copyright © 2024 Oothan Nweit, Daqing Yang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2403.03614 (`arXiv:2403.03614v3` / `arXiv:2403.03614`, `mkkk-11-07-dmtcs-episciences.tex`); DOI: https://doi.org/10.46298/dmtcs.13187; *Discrete Mathematics & Theoretical Computer Science*, vol. 26:3, Graph Theory (November 10, 2024) dmtcs:13187
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Conditional Hypotheses

All definitions, lemmas, theorems, Section 2's Remark bound $\chi'_k(G) \le 171k - 87$, and the Botler–Colucci–Kohayakawa conjecture predicate in `mkkk-11-07-dmtcs-episciences.tex` (`arXiv:2403.03614v3`) are formalized in Lean 4 on canonical `SimpleGraph` and `Digraph` carriers:

- **Formalized components**:
  - Mod-$k$ edge colorings, $\chi'_k(G)$, closure and splitting properties, exact evaluations ($K_2, K_3, K_{1,k}, K_{1,k+1}$), subgraph non-monotonicity, and the `SimpleGraph.BotlerColucciKohayakawaConjecture` `Prop` predicate (`PaperLib/Combinatorics/EdgeColoring/ModColoring.lean`).
  - Mader's $k$-connected subgraph theorem (Lemma 1.4, `PaperLib/Combinatorics/SimpleGraph/ConnectivityDensity.lean`), Hakimi's bounded-outdegree orientation theorem, maximum-average-degree equivalence, and Yang's backward-peeling linear ordering lemma (Theorem 1.7, Lemma 2.1, `PaperLib/Combinatorics/SimpleGraph/OrientationDensity.lean` and `Papers/arxiv_2403_03614/PartialColoring.lean`).
  - The $7d + 2k - 3$ oriented mod-$k$ edge-coloring theorem (Lemma 2.2, `Papers/arxiv_2403_03614/KeyLemma.lean`), the $7d_0 + 3k - 4$ split-ordering coloring engine (`Papers/arxiv_2403_03614/SplitColoring.lean`), and the $K_3$ non-vacuity benchmark `Papers.arxiv_2403_03614.keyLemma_top_fin_three_witness` (`Papers/arxiv_2403_03614/Main.lean`).
  - Botler–Colucci–Kohayakawa's $k$-divisible edge-density bound (Lemma 1.6, `SimpleGraph.card_edgeFinset_lt_of_not_hasNonemptyKDivisibleSubgraph`, built on Thomassen's 2014 modulo-$2k$ factor theorem, Lemma 1.5, in `PaperLib/Combinatorics/GraphFactor/ModuloFactor.lean`) and the resulting global chromatic bounds `Papers.arxiv_2403_03614.modEdgeChromaticIndex_le` ($177k - 93$), `Papers.arxiv_2403_03614.modEdgeChromaticIndex_le_bck` ($198k - 101$), and `Papers.arxiv_2403_03614.modEdgeChromaticIndex_le_split_orientation` ($171k - 87$).
- **Section 2 Remark bound ($\chi'_k(G) \le 171k - 87$)**:
  - Section 2's closing Remark notes that ordering $V(G) \setminus V(H)$ before $V(H)$ and adapting Lemma 2.2 yields $\chi'_k(G) \le 171k - 87$. This bound is proved in full via `Papers.arxiv_2403_03614.isModEdgeColorable_of_split_orientation` ($7d_0 + 3k - 4 = 171k - 88$ colors on $G \setminus H$ for $d_0 = 24k - 12$) and `Papers.arxiv_2403_03614.modEdgeChromaticIndex_le_split_orientation`.
- **Open conjecture hypothesis**:
  - Conjecture 1.2 (`SimpleGraph.BotlerColucciKohayakawaConjecture`) is passed as an explicit hypothesis binder in `Papers.arxiv_2403_03614.exists_constant_modEdgeChromaticIndex_le_of_bckConjecture`.

## Section-to-Module Mapping

| Source item (`mkkk-11-07-dmtcs-episciences.tex`) | Formalization module & primary declarations |
|:--- |:--- |
| Section 1 definitions (`lines 125–130`, `174`) | `PaperLib/Combinatorics/EdgeColoring/ModColoring.lean` (`SimpleGraph.EdgeLabeling.IsModEdgeColoring`, `SimpleGraph.IsModEdgeColorable`, `SimpleGraph.modEdgeChromaticIndex`), `PaperLib/Combinatorics/GraphFactor/ModuloFactor.lean` (`SimpleGraph.IsKDivisible`, `SimpleGraph.HasNonemptyKDivisibleSubgraph`) |
| Theorem 1.1 (`lines 134–136`) | `Papers/arxiv_2403_03614/Main.lean` (`Papers.arxiv_2403_03614.modEdgeChromaticIndex_le_bck`) |
| Conjecture 1.2 (`lines 139–141`) | `PaperLib/Combinatorics/EdgeColoring/ModColoring.lean` (`SimpleGraph.BotlerColucciKohayakawaConjecture`), `Papers/arxiv_2403_03614/Main.lean` (`Papers.arxiv_2403_03614.exists_constant_modEdgeChromaticIndex_le_of_bckConjecture`) |
| Theorem 1.3 (`lines 149–151`, `385–408`) | `Papers/arxiv_2403_03614/Main.lean` (`Papers.arxiv_2403_03614.modEdgeChromaticIndex_le`) |
| Lemma 1.4 (`lines 161–164`) | `PaperLib/Combinatorics/SimpleGraph/ConnectivityDensity.lean` (`SimpleGraph.exists_induce_isVertexConnected_of_two_mul_le`) |
| Lemma 1.5 (`lines 167–170`) | `PaperLib/Combinatorics/GraphFactor/ModuloFactor.lean` (`SimpleGraph.exists_subgraph_degree_modEq_of_isEdgeConnected`) |
| Lemma 1.6 (`lines 180–182`) | `PaperLib/Combinatorics/GraphFactor/ModuloFactor.lean` (`SimpleGraph.card_edgeFinset_lt_of_not_hasNonemptyKDivisibleSubgraph`) |
| Theorem 1.7 (`lines 209–213`) | `PaperLib/Combinatorics/SimpleGraph/OrientationDensity.lean` (`SimpleGraph.exists_isOrientationOf_outDegree_le_iff_maxAverageDegree_le`) |
| Section 2 Lemma 2.1 (`lines 232–247`) | `PaperLib/Combinatorics/SimpleGraph/OrientationDensity.lean` (`Digraph.exists_equiv_fin_ncard_inNeighbors_lt_le`), `Papers/arxiv_2403_03614/PartialColoring.lean` (`Papers.arxiv_2403_03614.exists_linearOrder_ncard_inNeighbors_lt_le`, `Papers.arxiv_2403_03614.exists_linearOrder_ncard_inNeighbors_lt_le_of_outDegree`) |
| Section 2 partial star-coloring primitives (`lines 315–369`, `413–418`) | `Papers/arxiv_2403_03614/PartialColoring.lean` (`Papers.arxiv_2403_03614.exists_injOn_avoiding`, `Papers.arxiv_2403_03614.exists_max_modEq_partial_assignment`, `Papers.arxiv_2403_03614.exists_max_modEq_mixed_partial_assignment`, `Papers.arxiv_2403_03614.updateStar`, `Papers.arxiv_2403_03614.usedC1`, `Papers.arxiv_2403_03614.usedX`) |
| Section 2 Lemma 2.2 (`lines 258–369`) | `Papers/arxiv_2403_03614/KeyLemma.lean` (`Papers.arxiv_2403_03614.isModEdgeColorable_of_isOrientationOf_outDegree_le`, `Papers.arxiv_2403_03614.modEdgeChromaticIndex_le_of_isOrientationOf_outDegree_le`, `Papers.arxiv_2403_03614.isModEdgeColorable_of_isOrientationOf_outNeighborSet_le`, `Papers.arxiv_2403_03614.modEdgeChromaticIndex_le_of_isOrientationOf_outNeighborSet_le`), `Papers/arxiv_2403_03614/Main.lean` (`Papers.arxiv_2403_03614.keyLemma_top_fin_three_witness`) |
| Section 2 Remark (`lines 413–418`) | `Papers/arxiv_2403_03614/SplitColoring.lean` (`Papers.arxiv_2403_03614.isModEdgeColorable_of_split_orientation`, `Papers.arxiv_2403_03614.modEdgeChromaticIndex_le_of_split_orientation`), `Papers/arxiv_2403_03614/Main.lean` (`Papers.arxiv_2403_03614.modEdgeChromaticIndex_le_split_orientation`, `Papers.arxiv_2403_03614.top_fin_three_modEdgeChromaticIndex_bounds`, `Papers.arxiv_2403_03614.starGraph_modEdgeChromaticIndex_bounds`) |

## Build & Verification

```bash
lake build
lake exe runLinter --no-build Papers.arxiv_2403_03614.PartialColoring Papers.arxiv_2403_03614.KeyLemma Papers.arxiv_2403_03614.SplitColoring Papers.arxiv_2403_03614.Main
lake exe module-system Papers.arxiv_2403_03614
lake exe axioms --module Papers.arxiv_2403_03614
```
