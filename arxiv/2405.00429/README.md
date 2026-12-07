# Clique-Free $t$-Matchings in Degree-Bounded Graphs

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Katarzyna Paluch and Mateusz Wasylkiewicz, *Clique-free t-matchings in degree-bounded graphs* (`arXiv:2405.00429v1`), verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

Source paper: Katarzyna Paluch and Mateusz Wasylkiewicz, *Clique-free t-matchings in degree-bounded graphs*, `arXiv:2405.00429v1` (https://arxiv.org/abs/2405.00429), licensed under CC BY 4.0.

All main algorithmic, structural, and optimality results of `arXiv:2405.00429v1` hold as stated under standard Lean axioms. One auxiliary complement-graph observation inside Case 3 of the proof of Lemma `lem:find-kpq-naive` requires a strengthened statement characterization, documented below together with concrete finite-graph counterexamples and the amended theorem.

### 1. Observation `obs:partite-3-search-plus` (`running.tex`, lines 245–247)

- **Compiled statement in `arXiv:2405.00429v1`**:
  For $q \ge 3$, a $((p - 1) q)$-bounded graph $\tilde{G}$, a vertex subset $A \subseteq V(\tilde{G})$ with $|A| = p q + 1$, and a $K^p_q$ subgraph $H$ of $\tilde{G}$ with $V(H) \subseteq A$, Observation `obs:partite-3-search-plus` states that the unique vertex $x \in A \setminus V(H)$ is the unique vertex of $A$ that is either an isolated vertex or a nontrivial cut vertex of the complement $K = \overline{\tilde{G}[A]}$.

- **Statement discrepancy under standing assumptions**:
  Since $\deg_{\tilde{G}}(x) \le (p - 1) q + 1$ and $|V(H)| = p q$, vertex $x$ has at least $q - 1 \ge 2$ non-neighbors in $V(H)$, so $x$ is never isolated in $K$. Moreover, both parts of the literal characterization ("$x$ is isolated or a nontrivial cut vertex of $K$" and "$x$ is the *only* such vertex of $A$") admit counterexamples on $10$-vertex $6$-bounded graphs ($p = 3$, $q = 3$, $t = (p - 1) q = 6$) in which every vertex has degree in $\{6, 7\} \subseteq [1, t + 1]$:
  1. **Non-cut-vertex case (`Papers.arxiv_2405_00429.counterexampleGraph`, `Papers.arxiv_2405_00429.obs_partite_3_search_plus_counterexample` in `SubgraphSearchObs.lean`)**:
     On `Fin 10`, let $H = K^3_3$ have color classes $\{0, 1, 2\}$, $\{3, 4, 5\}$, and $\{6, 7, 8\}$, and let vertex $9$ be adjacent in $\tilde{G}$ to $\{0, 1, 2, 3, 4, 5\}$ and non-adjacent to $\{6, 7, 8\}$. Then $\tilde{G}$ is $6$-bounded with minimum degree $6 \ge 1$, but the connected components of $K = \overline{\tilde{G}[A]}$ are the cliques $\{0, 1, 2\}$, $\{3, 4, 5\}$, and $\{6, 7, 8, 9\}$, so $9$ is neither isolated nor a cut vertex of $K$.
  2. **Multiple nontrivial cut vertices (`Papers.arxiv_2405_00429.counterexampleUniqueGraph`, `Papers.arxiv_2405_00429.obs_partite_3_search_plus_not_unique_cut_vertex` in `SubgraphSearchObs.lean`)**:
     On `Fin 10`, let $H = K^3_3$ have color classes $\{0, 1, 2\}$, $\{3, 4, 5\}$, and $\{6, 7, 8\}$, and let vertex $9$ be adjacent in $\tilde{G}$ to $\{1, 2, 4, 5, 6, 7, 8\}$ (missing only $0$ and $3$). Then $\tilde{G}$ is $6$-bounded with minimum degree $6 \ge 1$ and $H$ is the unique $K^3_3$ subgraph of $\tilde{G}$, yet in $K = \overline{\tilde{G}[A]}$ both $9$ (separating $\{0, 1, 2\}$ from $\{3, 4, 5\}$) and $0 \in V(H)$ (separating $\{1, 2\}$ of size $2$ from $\{9, 3, 4, 5\}$ of size $4$) are nontrivial cut vertices.

- **Amended formulation (`Papers.arxiv_2405_00429.obs_partite_3_search_plus_repaired` and `Papers.arxiv_2405_00429.obs_partite_3_search_plus_of_unique` in `SubgraphSearchObs.lean`)**:
  Under the hypotheses $q \ge 3$, `IsBoundedGraph G ((p - 1) * q)`, $|A| = p q + 1$, $V(H) \subseteq A$, and $x \in A \setminus V(H)$:
  - $x$ is never isolated in $K = \overline{G[A]}$;
  - Either (i) $x$ is a nontrivial cut vertex of $K$ and is the **unique** vertex $v \in A$ whose deletion from $K$ leaves every connected component of cardinality $q$ (which holds in particular whenever $H$ is the unique $K^p_q$ subgraph in $G[A]$), or (ii) $x$ is not a cut vertex of $K$, the connected component of $x$ in $K$ is the **unique** connected component of $K$ of cardinality $q + 1$, and $G[A]$ contains a second $K^p_q$ subgraph $H' \ne H$.
  This dichotomy suffices to identify $x$ (or the single size-$(q + 1)$ component containing $x$) in $O(t^2)$ time in Case 3 of Lemma `lem:find-kpq-naive`.

## Source & Attribution

- **Title**: *Clique-free t-matchings in degree-bounded graphs*
- **Author(s)**: Katarzyna Paluch, Mateusz Wasylkiewicz
- **Copyright**: Copyright © 2024 Katarzyna Paluch, Mateusz Wasylkiewicz (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2405.00429 (`arXiv:2405.00429v1`); arXiv cs.DS (2024), submitted 2024-05-01
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All results are proved under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), building on `PaperLib.Combinatorics.PartiteMatching.PartiteGraph`, `PaperLib.Combinatorics.PartiteMatching.EdgePotential`, and `PaperLib.Combinatorics.PartiteMatching.IntervalMatching` (alongside `TauCeti.Combinatorics.SimpleGraph.Connectivity.CutVertex`). The formalization covers every compiled definition, construction, lemma, claim, observation, algorithm, and theorem in the source archive (`cli.tex` through `conclusion3.tex`, `arXiv:2405.00429v1`):

1. **Preliminaries & Complement Duality (`preliminaries.tex`, `outline.tex`)**:
   - Bounded graphs ($\Delta(G) \le t + 1$), vertex-induced weights and potential functions on complete equipartite subgraphs, $t$-matchings, co-$t$-matchings, $K^p_q$-covering and restricted ($K_{t+1}$- and $K_{t,t}$-covering) co-$t$-matchings, and exact complement duality.
   - Constructive existence of minimum- and maximum-weight/cardinality $(l, b)$-matchings on finite multigraphs (`Graph.exists_minWeight_isIntervalMatching`, `Graph.exists_maxWeight_isIntervalMatching`, `Graph.exists_minCard_isIntervalMatching`, `Graph.exists_maxCard_isIntervalMatching`) together with Gabow's weighted and unweighted work bounds.
2. **Bounded Restricted $t$-Matching Problem (`cliques.tex`, Section 4, $t \ge 3$)**:
   - Overlap characterization for distinct $K_{t+1}$ subgraphs ($H_1 \cap H_2 = K_t$), distinct $K_{t,t}$ subgraphs ($H_1 \cap H_2 \supseteq K_{t-1, t-1}$), and $(K_{t+1}, K_{t,t})$ pairs ($t = 3$ and $H_1 \cap H_2 = K_{2,2}$).
   - Unproblematic vs. problematic forbidden subgraphs, pairwise vertex-disjointness of problematic subgraphs, and weight-nonincreasing edge-replacement covering (`cliques_removing`).
   - Subdivision-vertex gadget multigraph $G'$ (`cliquesAuxGraph`), capacities $[l, b]$, half-edge weights $w'$, bidirectional optimality theorems (`thm_cliques_opt_to_matching`, `thm_cliques_matching_to_opt`), end-to-end existence and duality (`exists_maxWeight_restrictedTMatching`), size bounds $|V'| \le 2|V|$ and $|E'| \le 3|E|$, unweighted cardinality-weight identity $|M'| - w'(M') = k_{t+1} + k_{t,t}$, and $\mathcal{O}(n)$ initial $(l, b)$-matching.
3. **Bounded $K^p_q$-Free $t$-Matching Problem (`partite.tex`, Section 5, $t = (p - 1)q$, $p \ge 3$, $q \ge 2$)**:
   - **Case $q \ge 3$ (Subsection 5.1)**: color-class alignment and $I_{q-1} \times K^{p-1}_q$ overlap structure, problematic $K^p_q$ disjointness, global-vertex + subdivision-vertex gadget multigraph (`partiteAuxGraph`), bidirectional optimality (`thm_partite_opt_to_matching`, `thm_partite_matching_to_opt`), end-to-end existence (`exists_maxWeight_partiteFreeTMatching`), size bounds, unweighted identity $|M'| - w'(M') = (p - 1)k^p_q$, and $\mathcal{O}(n)$ initial matching.
   - **Case $q = 2$ (Subsection 5.2)**: $K^p_2$ overlap dichotomy, dense subgraphs and cores ($|C_H| \ge 4$ even), vertex-disjointness from other dense subgraphs and problematic $K^p_2$'s, characterization of all $K^p_2$'s inside a dense subgraph, extension of vertex-induced potentials to dense subgraphs, three-way edge-covering equivalence (`partite2_edges_tfae`), parallel-edge center gadget multigraph (`denseAuxGraph`) for nonnegative-potential centers, bidirectional optimality (`thm_partite_2_opt_to_matching`, `thm_partite_2_matching_to_opt`, `exists_maxWeight_partiteTwoFreeTMatching`), size bounds, unweighted identity, and $\mathcal{O}(n)$ initial matching.
4. **Running-Time Analysis (`running.tex`, Section 6)**:
   - **Weighted $\mathcal{O}(\min\{nm \log n, n^3\})$ speed-up (Subsection 6.1)**: added-path graph $G^*$, vertex-splitting substitute graph $\hat{G}$ with Berge $(b^*, b^*)$-to-perfect-matching correspondence, extreme matchings, and vertex-role edge partitioning constructing an extreme matching $M_1$ with $\mathcal{O}(n)$ unmatched vertices and $\mathcal{O}(n)$ augmentation phases (`exists_speedup_extreme_matching`, `phase_cost_product_le`).
   - **Unweighted $\mathcal{O}(\sqrt{n} m)$ speed-up (Subsection 6.2)**: minimum-to-maximum cardinality $(l, b)$-matching reduction (`lem_running_minimum_cardinality`), degree-bounded minimum-cardinality refinement (`lem_running_bounded_degree`), and concrete $\le 6\sqrt{|V|}|E|$ speed-up theorems (`cliques_unweighted_speedup`, `partite_unweighted_speedup`, `dense_unweighted_speedup`).
   - **Linear-time forbidden-subgraph and overlap enumeration (Subsection 6.3)**: friend-vertex search (`lem_find_kpq_friend`), $\mathcal{O}(t^2)$ local neighborhood search (`lem_find_kpq_naive`), overlap transitivity, $\mathcal{O}(m)$ Algorithm 2 (`algFindKpq_correct_and_linear_cost`), $\mathcal{O}(m)$ $(K_{t+1}, K_{t,t})$ overlap search (`restricted_kt_ktt_overlap_linear_search`), $\mathcal{O}(t)$ adjacent weight updates (`adjacent_forbidden_weight_diff`), complement observations (including the repaired dichotomy and `Fin 10` counterexamples for `obs:partite-3-search-plus` in `## Formalization Notes`), and potential extraction (`obs_triangle_potentials`, `obs_ktt_potentials`, `obs_multipartite_potentials`).
5. **Intended-Domain Non-Vacuity Witnesses**:
   - Concrete finite-graph witnesses (`witnessRestrictedGraph` on `Fin 11`, `witnessPartiteGraph` on `Fin 10`, and `witnessDenseGraph` on `Fin 6`) jointly satisfying all standing hypotheses with non-constant vertex-induced weights.

## Module Map

- [`Papers/arxiv_2405_00429.lean`](Papers/arxiv_2405_00429/): Root umbrella importing all 19 paper modules.
- [`Defs.lean`](Papers/arxiv_2405_00429/Defs.lean): Shared definitions, optimality predicates, and complement duality bridges.
- [`CliquesOverlap.lean`](Papers/arxiv_2405_00429/CliquesOverlap.lean): $K_{t+1}$ and $K_{t,t}$ overlap lemmas, problematic classification, and unproblematic covering.
- [`CliquesGadget.lean`](Papers/arxiv_2405_00429/CliquesGadget.lean): Restricted $t$-matching gadget multigraph, bidirectional optimality, size bounds, and unweighted identity.
- [`PartiteOverlap.lean`](Papers/arxiv_2405_00429/PartiteOverlap.lean): $K^p_q$ ($p \ge 3$) overlap structure, problematic classification, and unproblematic covering.
- [`PartiteGadget.lean`](Papers/arxiv_2405_00429/PartiteGadget.lean): $K^p_q$-free ($q \ge 3$) gadget multigraph, bidirectional optimality, size bounds, and unweighted identity.
- [`DenseSubgraph.lean`](Papers/arxiv_2405_00429/DenseSubgraph.lean): $q = 2$ overlap dichotomy, dense subgraphs, cores, potential extension, and three-way covering equivalence.
- [`DenseGadget.lean`](Papers/arxiv_2405_00429/DenseGadget.lean): Parallel-edge dense gadget multigraph construction, cardinality bounds, and edge decomposition.
- [`DenseGadgetSlices.lean`](Papers/arxiv_2405_00429/DenseGadgetSlices.lean): Dense and problematic gadget slices and linear-size initial $(l, b)$-matching.
- [`DenseGadgetForward.lean`](Papers/arxiv_2405_00429/DenseGadgetForward.lean): Forward optimality reduction for $q = 2$.
- [`DenseGadgetOpt.lean`](Papers/arxiv_2405_00429/DenseGadgetOpt.lean): Backward optimality reduction, end-to-end $q = 2$ duality, and unweighted identity.
- [`AddedPathReduction.lean`](Papers/arxiv_2405_00429/AddedPathReduction.lean): Added-path multigraph $G^*$ reduction for weighted $(l, b)$-matchings.
- [`SubstituteGraph.lean`](Papers/arxiv_2405_00429/SubstituteGraph.lean): Vertex-splitting substitute graph $\hat{G}$, Berge correspondence, and extreme matchings.
- [`SpeedupPartition.lean`](Papers/arxiv_2405_00429/SpeedupPartition.lean): Gabow weighted phase-cost bounds and edge-partition components.
- [`WeightedSpeedup.lean`](Papers/arxiv_2405_00429/WeightedSpeedup.lean): Subsection 6.1 extreme matching $M_1$ with $\mathcal{O}(n)$ unmatched vertices and phases.
- [`SubgraphSearch.lean`](Papers/arxiv_2405_00429/SubgraphSearch.lean): Common-neighbor bounds, friend-vertex search, overlap transitivity, and Algorithm 2.
- [`SubgraphSearchObs.lean`](Papers/arxiv_2405_00429/SubgraphSearchObs.lean): Complement search observations, `obs:partite-3-search-plus` repair and counterexamples, and potential extraction.
- [`NaiveSearchAndUnweighted.lean`](Papers/arxiv_2405_00429/NaiveSearchAndUnweighted.lean): Local $\mathcal{O}(t^2)$ subgraph search, uncovered disjointness, and unweighted $\mathcal{O}(\sqrt{n} m)$ speed-ups for restricted and $q \ge 3$ problems.
- [`DenseUnweightedAndMisc.lean`](Papers/arxiv_2405_00429/DenseUnweightedAndMisc.lean): Unweighted $\mathcal{O}(\sqrt{n} m)$ speed-up for $q = 2$, $\mathcal{O}(t)$ adjacent weight updates, and $\mathcal{O}(m)$ $(K_{t+1}, K_{t,t})$ overlap search.
- [`NonVacuity.lean`](Papers/arxiv_2405_00429/NonVacuity.lean): Intended-domain non-vacuity witnesses and theorem instantiations.
- [Formalization Notes](#formalization-notes): Formalization notes and `Fin 10` counterexamples for Observation `obs:partite-3-search-plus`.
