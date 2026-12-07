# Formalization of `arXiv:2405.13363v1` (Choi–Chu–Kim)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Myungho Choi, Hojin Chu, and Suh-Ryung Kim, *"Competition-common enemy graphs of degree-bounded digraphs"* (`arXiv:2405.13363v1`, 2024-05-22).

## Source & Attribution

- **Title**: *Competition-common enemy graphs of degree-bounded digraphs*
- **Author(s)**: Myungho Choi, Hojin Chu, Suh-Ryung Kim
- **Copyright**: Copyright © 2024 Myungho Choi, Hojin Chu, Suh-Ryung Kim (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2405.13363 (`arXiv:2405.13363v1`, 2024-05-22); arXiv math.CO (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Namespace**: Every paper declaration lives strictly inside `namespace Papers.arxiv_2405_13363`.
- **Coverage**: All compiled definitions, propositions, lemmas, theorems, corollaries, remarks, and explicit digraph constructions (`D_3`, `D_4`, `D_5`, `D_6`, cyclic shifts, and `layeredCycleDigraph`) from `main.tex` (`arXiv:2405.13363v1`) are formalized.
- **Statement discrepancy**: The quoted Section 1 background theorem Theorem 1.1 has a discrepancy in its literal isolated-vertex threshold condition; `Papers/arxiv_2405_13363/CompetitionBackground.lean` provides formal counterexamples (`C_3 ⊔ P_1`, `C_4 ⊔ P_1`), refutes the literal equivalence, and proves the sharp repaired characterization `isAcyclicCompetitionGraph_two_two_iff`. See [Formalization Notes](#formalization-notes).

## Module Map

### Shared Reusable Foundations (`PaperLib/`)

- [`PaperLib/Combinatorics/Digraph/Competition.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Combinatorics/Digraph/Competition.lean): canonical `Digraph.competitionGraph`, `Digraph.cceGraph`, `Digraph.IsDegreeBounded`, `Digraph.IsAcyclicDegreeBounded`, and graph classes `SimpleGraph.IsBoundedCompetitionGraph`, `SimpleGraph.IsAcyclicCompetitionGraph`, `SimpleGraph.IsBoundedCCEGraph`, `SimpleGraph.IsAcyclicCCEGraph`.
- [`PaperLib/Combinatorics/SimpleGraph/MaxDegreeTwo.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Combinatorics/SimpleGraph/MaxDegreeTwo.lean): finite component classification into `pathGraph n` (`1 ≤ n`) and `cycleGraph n` (`3 ≤ n`) under `degree ≤ 2`.

### Paper Modules (`Papers/arxiv_2405_13363/`)

- [`Papers/arxiv_2405_13363.lean`](Papers/arxiv_2405_13363/): root umbrella re-exporting all eight paper modules.
- [`Defs.lean`](Papers/arxiv_2405_13363/Defs.lean): path/cycle/triangle/trivial component predicates, `ValidTwoTwoCCECondition`, `ValidTwoTwoIntervalCCECondition`, isomorphism transport, disjoint-sum additivity, `outBoundary`/`inBoundary`, `IsMinimalBoundedCCE`, `cyclicShiftDigraph`, and `uniqueCommonPrey`/`uniqueCommonPred`.
- [`Preliminaries.lean`](Papers/arxiv_2405_13363/Preliminaries.lean): Section 2 structural lemmas (Propositions 2.1–2.4, Theorem 2.5, Proposition 2.6) and non-adjacency degree bounds.
- [`CompetitionBackground.lean`](Papers/arxiv_2405_13363/CompetitionBackground.lean): Section 1 competition-graph degree/edge bounds, literal Theorem 1.1 refutation (`C_3 ⊔ P_1`, `C_4 ⊔ P_1`), sink-source gluing (`glueOneSink`, `glueTwoSinks`), gadgets, and sharp repaired `isAcyclicCompetitionGraph_two_two_iff`.
- [`ForbiddenSubdigraph.lean`](Papers/arxiv_2405_13363/ForbiddenSubdigraph.lean): Section 1 forbidden-subdigraph characterizations (Theorem 1.2 and its CCE analogue), chordality iff intervality under `PathOrCycleComponents`, hereditary preservation along `Digraph.Copy`/`≤`, and non-vacuity witnesses.
- [`CharacterizationPaths.lean`](Papers/arxiv_2405_13363/CharacterizationPaths.lean): Section 3 converse principle (Proposition 3.1), path non-realizability (Lemma 3.2), cycle realizability (Lemma 3.3), disjoint sums (Lemma 3.5), two/three-path realizations (Propositions 3.4, 3.6, 3.7), and all-path characterization (Lemma 3.8).
- [`CharacterizationMain.lean`](Papers/arxiv_2405_13363/CharacterizationMain.lean): Theorem 1.3, Corollary 1.4, and `(⋆)`.
- [`MinimalDigraphs.lean`](Papers/arxiv_2405_13363/MinimalDigraphs.lean): Section 4 existence and converse invariance of minimal `(2, 2)`-digraphs (Propositions 4.1–4.2), local minimality (Proposition 4.3 (i)–(iii) and Remark 4.4), absence of arcs inside CCE cycles (Proposition 4.5), and cycle-boundary bounds (Lemma 4.6).
- [`AcyclicInterval.lean`](Papers/arxiv_2405_13363/AcyclicInterval.lean): `layeredCycleDigraph`, `d5Digraph`, `d6Digraph`, `C_3` non-`(2, 2)`-CCE witness, Theorem 4.7 (i)–(ii), and Theorem 1.5 (at most 7 components implies interval, with 8-component tightness).

## Result Correspondence (`main.tex`)

| Paper Result | Description | Lean Declaration(s) |
| :--- | :--- | :--- |
| Theorem 1.1 | `(2, 2)` competition graph literal refutation & sharp repair | `theorem_competition_literal_claim`, `counterexample_cycleThree_sum_bot_literal`, `counterexample_cycleFour_sum_bot`, `not_forall_isAcyclicCompetitionGraph_iff_theorem_competition_literal_claim`, `ValidTwoTwoCompetitionCondition`, `isAcyclicCompetitionGraph_two_two_iff` |
| Theorem 1.2 | Forbidden subdigraph characterization for `(2, 2)` competition graphs | `IsMinimalForbiddenCompDigraph`, `forbidden_subdigraph_characterization_competition`, `forbidden_subdigraph_characterization_competition_finite`, `exists_isMinimalForbiddenCompDigraph` |
| CCE analogue (§1) | Forbidden subdigraph characterization for `(2, 2)` CCE graphs | `IsMinimalForbiddenCCEDigraph`, `forbidden_subdigraph_characterization_cce`, `forbidden_subdigraph_characterization_cce_finite`, `exists_isMinimalForbiddenCCEDigraph` |
| Theorem 1.3 | Characterization of `⟨2, 2⟩` CCE graphs | `ValidTwoTwoCCECondition`, `isBoundedCCEGraph_two_two_iff` |
| Corollary 1.4 | Characterization of interval `⟨2, 2⟩` CCE graphs | `ValidTwoTwoIntervalCCECondition`, `isIntervalGraph_and_isBoundedCCEGraph_iff` |
| `(⋆)` | Every `(2, 2)` CCE graph has path or cycle components | `pathOrCycleComponents_of_isAcyclicCCEGraph` |
| §1 Remark (`C_3`) | `C_3` satisfies Theorem 1.3(b) yet is not a `(2, 2)` CCE graph | `validTwoTwoCCECondition_cycleGraph_three_and_not_isAcyclicCCEGraph` |
| Theorem 1.5 | `(2, 2)` CCE graph with ≤ 7 components is interval; tight at 8 | `isIntervalGraph_of_isAcyclicCCEGraph_of_componentCount_le_seven`, `exists_fin_eleven_isAcyclicCCEGraph_componentCount_eight_not_isIntervalGraph`, `d6Digraph_cceGraph_iso` |
| Proposition 2.1 | `⟨2, 2⟩` CCE graphs have path/cycle components | `pathOrCycleComponents_of_isDegreeBounded`, `pathOrCycleComponents_of_isBoundedCCEGraph` |
| Proposition 2.2 | In-/out-degree 2 and unique common prey/predator at degree-2 CCE vertices | `ncard_inNeighborSet_eq_two_of_two_le_ncard_cceGraph`, `ncard_outNeighborSet_eq_two_of_two_le_ncard_cceGraph`, `existsUnique_commonPrey_of_two_le_ncard_cceGraph`, `existsUnique_commonPred_of_two_le_ncard_cceGraph` |
| Proposition 2.3 | Non-adjacent prey (or predators) have CCE degree ≤ 1 | `ncard_cceGraph_neighborSet_le_one_of_commonPred_not_adj`, `ncard_cceGraph_neighborSet_le_one_of_commonPrey_not_adj` |
| Proposition 2.4 | Alternating prey/predator alignment between two paths | `uniqueCommonPrey_eq_of_pathGraph_start`, `adj_of_pathGraph_start`, `uniqueCommonPred_eq_of_pathGraph_start` |
| Theorem 2.5 | Self-sufficing prey/predator shift along a path | `uniqueCommonPrey_and_pred_eq_of_pathGraph_self`, `uniqueCommonPrey_and_pred_eq_of_pathGraph_self_direct`, `uniqueCommonPred_and_prey_eq_of_pathGraph_self` |
| Proposition 2.6 | Distinctness and neighbor structure of common preys/predators | `uniqueCommonPrey_injective_of_pathGraph`, `uniqueCommonPred_injective_of_pathGraph`, `cceGraph_adj_uniqueCommonPrey_of_pathGraph`, `uniqueCommonPrey_injective_of_cycleGraph`, `cceGraph_adj_uniqueCommonPrey_of_cycleGraph` |
| Proposition 3.1 | Converse symmetry for `⟨2, 2⟩` CCE realizations | `forall_reverse_of_isDegreeBounded_cceGraph` |
| Lemma 3.2 | No nontrivial path is a `⟨2, 2⟩` CCE graph | `not_isBoundedCCEGraph_pathGraph` |
| Lemma 3.3 | Every cycle `C_m` (`m ≥ 3`) is a `⟨2, 2⟩` CCE graph | `isBoundedCCEGraph_cycleGraph` |
| Proposition 3.4 | `P_m ⊔ P_n` is a `⟨2, 2⟩` CCE graph | `isBoundedCCEGraph_pathGraph_sum` |
| Lemma 3.5 | Disjoint union of `⟨2, 2⟩` CCE graphs is `⟨2, 2⟩` CCE | `isBoundedCCEGraph_sum` |
| Proposition 3.6 | `2 P_m ⊔ P_n` is a `⟨2, 2⟩` CCE graph | `isBoundedCCEGraph_two_pathGraph_sum` |
| Proposition 3.7 | `P_l ⊔ P_m ⊔ P_n` is a `⟨2, 2⟩` CCE graph (`D_3` + `D_4` gluing) | `isBoundedCCEGraph_three_pathGraph_sum` |
| Lemma 3.8 | Union of paths is `⟨2, 2⟩` CCE iff not a single nontrivial path | `isBoundedCCEGraph_iff_of_forall_isPathComp` |
| Proposition 4.1 | Existence of minimal `(2, 2)` digraph realizations | `exists_isMinimalBoundedCCE` |
| Proposition 4.2 | Converse symmetry for minimal `(2, 2)` digraph realizations | `forall_reverse_of_isMinimalBoundedCCE` |
| Proposition 4.3 & Remark 4.4 | Local properties (i)–(iii) and unique common prey/predator on edges | `minimal_inDegree_eq_one`, `minimal_outDegree_eq_one`, `minimal_inDegree_eq_two`, `minimal_outDegree_eq_two`, `minimal_ncard_commonPreys_le_one`, `minimal_ncard_commonPreds_le_one`, `minimal_existsUnique_commonPrey_of_adj`, `minimal_existsUnique_commonPred_of_adj` |
| Proposition 4.5 | No digraph arcs between vertices of a `(2, 2)` CCE cycle | `not_adj_of_cycleGraph_copy` |
| Lemma 4.6 | Boundary bounds `|N⁺(C) ∪ N⁻(C)| ≥ m + 3` and intersection `≤ m - 3` | `ncard_outBoundary_cycleGraph`, `ncard_inBoundary_cycleGraph`, `ncard_outBoundary_union_inBoundary_ge_of_cycleGraph`, `ncard_outBoundary_inter_inBoundary_le_of_cycleGraph` |
| Theorem 4.7 | `G_ℓ` has `≥ 6` isolated vertices; `G_3` uniquely realizes `C_3 ⊔ 6 P_1` | `exists_isMinOrderInCycleFamily`, `six_le_isolatedCount_of_isMinOrderInCycleFamily`, `unique_six_isolated_cycle_in_minCompFamily`, `isMinOrderInCycleFamily_three_iso`, `d5Digraph_cceGraph_iso` |

## Formalization Notes

This note records formalization discrepancies identified while formalizing Myungho Choi, Hojin Chu, and Suh-Ryung Kim, *"Competition-common enemy graphs of degree-bounded digraphs"* (`arXiv:2405.13363v1`, 2024-05-22), under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

### 1. Quoted `(2, 2)`-Competition Graph Condition (Theorem 1.1, `main.tex:205–207`)

- **Compiled source claim**: Theorem 1.1 (`main.tex:205–207`, quoting Hefner, Jones, Kim, Lundgren, and Roberts, *Discrete Appl. Math.* 32(3), 1991):
  > *"A graph is a $(2,2)$ competition graph if and only if each component is an isolated vertex, a path, or a cycle, and the number of isolated vertices is at least $2$ if every component is a cycle of length $> 3$ and at least $1$ otherwise."*

- **Discrepancy under the literal wording**:
  In the literal wording, the `≥ 2` isolated-vertex threshold is triggered only *"if every component is a cycle of length $> 3$"*. Under that literal phrasing:
  1. Any graph of the form $C_n \sqcup P_1$ ($n \ge 3$), such as $C_3 \sqcup P_1$ or $C_4 \sqcup P_1$, contains an isolated-vertex component ($P_1$), so *not* every component is a cycle of length $> 3$. It also has `1` isolated vertex, so it satisfies the literal condition (`Papers.arxiv_2405_13363.theorem_competition_literal_claim`).
  2. Conversely, any finite acyclic `(2, 2)`-digraph $D$ on $N$ vertices has at most $N - 2$ edges in its competition graph (`Papers.arxiv_2405_13363.competitionGraph_ncard_edgeSet_le`), because the two vertices lowest in a topological ordering cannot serve as a common prey for two distinct predators. Since $C_n \sqcup P_1$ has $n + 1$ vertices and $n$ edges ($n > (n + 1) - 2 = n - 1$), no $C_n \sqcup P_1$ ($n \ge 3$) is a `(2, 2)` competition graph.
  3. More generally, the intended threshold `≥ 2` isolated vertices applies whenever the graph has at least one cycle component and *no nontrivial path component* (every component other than cycles is an isolated vertex, so the graph has no $P_k$ with $k \ge 2$). A single nontrivial path component (`pathGraph k`, `k ≥ 2`) contributes a gadget with a source/sink surplus that reduces the required number of global isolated vertices to `1` (`glueOneSink` + `pathOneSinkGadget`).

- **Formalized counterexamples, refutation, and sharp repair (`Papers/arxiv_2405_13363/CompetitionBackground.lean`)**:
  - `Papers.arxiv_2405_13363.theorem_competition_literal_claim`: exact formalization of the literal compiled wording of Theorem 1.1.
  - `Papers.arxiv_2405_13363.counterexample_cycleThree_sum_bot` and `Papers.arxiv_2405_13363.counterexample_cycleThree_sum_bot_literal`: prove under standard Lean axioms that $C_3 \sqcup P_1$ satisfies `theorem_competition_literal_claim` (and has `PathOrCycleComponents` and `isolatedCount = 1`) yet is not a `(2, 2)` competition graph (`¬ ...IsAcyclicCompetitionGraph 2 2`).
  - `Papers.arxiv_2405_13363.counterexample_cycleFour_sum_bot`: proves that $C_4 \sqcup P_1$ likewise satisfies `theorem_competition_literal_claim` while failing `(2, 2)` competition-graph realizability.
  - `Papers.arxiv_2405_13363.not_forall_isAcyclicCompetitionGraph_iff_theorem_competition_literal_claim`: formal disproof showing the literal equivalence fails over finite graphs.
  - `Papers.arxiv_2405_13363.ValidTwoTwoCompetitionCondition` and `Papers.arxiv_2405_13363.isAcyclicCompetitionGraph_two_two_iff`: sharp repaired characterization proving that a finite simple graph $G$ is a `(2, 2)` competition graph if and only if every component is a path or cycle, $G$ has at least $1$ isolated vertex when nonempty, and $G$ has at least $2$ isolated vertices whenever it has a cycle component and every path component is trivial. (Note: Theorem 1.1 is only cited as background motivation in Section 1 and no Section 2–4 CCE theorems depend on it.)
