# Characterization of graphs with orientable total domination number equal to $|V|-1$

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of:

- **Title:** Characterization of graphs with orientable total domination number equal to $|V|-1$
- **Authors:** Zoltán L. Blázsik, Leila Vivien Nagy
- **Source:** `arXiv:2411.04560v1` ([https://arxiv.org/abs/2411.04560](https://arxiv.org/abs/2411.04560))
- **Compiled TeX Source:** `orientable_total_dom_ZLB_LVN.tex`

## Source & Attribution

- **Title:** Characterization of graphs with orientable total domination number equal to $|V|-1$
- **Authors:** Zoltán L. Blázsik, Leila Vivien Nagy
- **Copyright:** © 2024 the author(s)
- **Source:** `arXiv:2411.04560v1` ([https://arxiv.org/abs/2411.04560](https://arxiv.org/abs/2411.04560))
- **License:** Creative Commons Attribution 4.0 International (`CC BY 4.0`, [https://creativecommons.org/licenses/by/4.0/](https://creativecommons.org/licenses/by/4.0/); legal code: [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode))
- **Warranty:** Provided as-is without warranties of any kind (Section 5 of the CC BY 4.0 license).
- **Adaptation:** This directory contains an AI-generated Lean 4 adaptation translating and formalizing the mathematical definitions, statements, and proofs of the source paper. No endorsement by the original authors is implied.

## Formalization Notes

- **Consistent cyclic-orientation condition in $\mathcal{F}_3$ (`orientable_total_dom_ZLB_LVN.tex:82` vs. `orientable_total_dom_ZLB_LVN.tex:496`, `arXiv:2411.04560v1`):**
  In the Introduction (`orientable_total_dom_ZLB_LVN.tex:82`), when $R \in \mathcal{F}_1$ has $d_R(w_k) = 3$ and two added edges $e_1, e_2$ incident to $s$ are chosen without $s w_k$, the informal prose describes the two other degree-$3$ vertices $x, y \in V(R) \setminus \{w_k\}$ and states that if $y$ lies on a cycle component it does not matter which neighbor of $y$ is joined to $s$. In the Section 3 proof (`orientable_total_dom_ZLB_LVN.tex:496`), however, $s$ must dominate the out-neighbors of $x$ and $y$ under a *single consistent cyclic orientation* of each cycle component when $x$ and $y$ lie on the same cycle.
  - `Papers.arxiv_2411_04560.InFamilyF3` formalizes the sharp Section 3 condition (requiring a cyclic orientation `oc` of $R - \{s, w_1, \dots, w_k\}$ whose targets `f1TargetOf k w oc x` are adjacent to $s$).
  - `Papers.arxiv_2411_04560.InFamilyF3Literal` captures the literal Section 1 wording, and `Papers.arxiv_2411_04560.f3LiteralCounterexample` (the 6-vertex triangular prism $C_3 \square K_2$) proves that `InFamilyF3Literal f3LiteralCounterexample` holds while `upperOrientableTotalDomNumber f3LiteralCounterexample = 4 < 5` and `¬ InFamilyF3 f3LiteralCounterexample`.
- **Minor prose index note (`orientable_total_dom_ZLB_LVN.tex:80`, `arXiv:2411.04560v1`):**
  Line 80 remarks that $\ell = 1$ and $d(w_k) = 2$ in $\mathcal{F}_1$ yields $\mathcal{F}$, whereas Section 3 (`orientable_total_dom_ZLB_LVN.tex:378`) correctly identifies $\ell = 0$ and $d(w_k) = 2$ as $\mathcal{F}$ (covering the shortest path $P_2$ attached to a cycle as well as longer paths; `InFamilyF.of_isF1Spine_deg_two` shows every $\mathcal{F}_1$ graph with $d(w_k) = 2$ belongs to $\mathcal{F}$).

## Module Overview

- `Papers/arxiv_2411_04560.lean` — Root re-export module (`Papers.arxiv_2411_04560`).
- `Papers/arxiv_2411_04560/Defs.lean` — Total domination on simple graphs (reusing `SimpleGraph.IsTotalDominatingSet`, `SimpleGraph.HasNoIsolatedVertices`, and `SimpleGraph.totalDominationNumber` from `PaperLib.Combinatorics.TotalDomination.Basic`) and digraphs, valid orientations, class $\mathcal{C}$, $\DOM_t$, $\dom_t$, extremal orientations, and families $\mathcal{F}, \mathcal{F}_1, \mathcal{F}_2, \mathcal{F}_3, \mathcal{F}_3^{\mathrm{lit}}$ (using `SimpleGraph.diamondGraph` from `PaperLib.Combinatorics.SimpleGraph.Chordal.Perfection`).
- `Papers/arxiv_2411_04560/CycleUnions.lean` — Degree identities, cyclic orientations of $2$-regular graphs (`IsDisjointUnionOfCycles`), and characterization of class $\mathcal{C}$.
- `Papers/arxiv_2411_04560/Preliminaries.lean` — Section 2 results (`r:equality`, `p:concomp`, `o:1`, `o:gen`, `c:2`, `c:3`, `o:4`).
- `Papers/arxiv_2411_04560/Sufficiency.lean` — Extremal orientations for all graphs in $\mathcal{F}_1 \cup \mathcal{F}_2 \cup \mathcal{F}_3$.
- `Papers/arxiv_2411_04560/NecessityCaseAnalysis.lean` — Section 3 first proof (case analysis) for an extremal orientation with $d^o_+(s) = 0$.
- `Papers/arxiv_2411_04560/NecessityRecursive.lean` — Section 3 second proof (recursive vertex peeling and private-out-neighbor cycle cover) for $d^o_+(s) = 0$.
- `Papers/arxiv_2411_04560/PositiveOutdegreeHelpers.lean` — Structural cycle-extension and attachment helpers for the positive out-degree case.
- `Papers/arxiv_2411_04560/MainTheorem.lean` — Positive out-degree necessity, Theorem `t:main` (connected and disconnected cases), and $\dom_t(G) \ge 3$.
- `Papers/arxiv_2411_04560/LowerOrientableBasics.lean` — Isomorphism/subgraph monotonicity of $\dom_t$, verification of $K_4, K_{2,3}, K_4 - e \in \mathcal{F}_2$ with exact $\dom_t$, and the $\mathcal{F}_1$ dichotomy.
- `Papers/arxiv_2411_04560/LowerOrientableF2.lean` — Characterization of $\mathcal{F}_2$ graphs with $\dom_t(G) = |V(G)| - 1$.
- `Papers/arxiv_2411_04560/LowerOrientableChar.lean` — $\mathcal{F}_3$ reduction, Result `r:char`, and non-vacuity witnesses (`pawGraph4`, `bowtieGraph5`).
- `Papers/arxiv_2411_04560/ExtremalExamples.lean` — Figure 8 (`fig8Graph`), Figure 9 (`fig9Family` for all $3 \le m \le |V|-1$), edge bound $|E(G)| \le 2|V(G)| - 2$ with equality, and `f3LiteralCounterexample`.

## Statement Correspondence

| Source Item (`orientable_total_dom_ZLB_LVN.tex`) | Lean Declaration (`Papers.arxiv_2411_04560.*`) |
|---|---|
| Sec. 1 (L61): isolate-free $\iff \exists$ undirected TDS | `exists_isUndirectedTotalDominatingSet_iff` |
| Sec. 1 (L63): positive in-degree $\iff \exists$ directed TDS | `isTotalDominatingSet_univ_iff` |
| Sec. 1 (L65): $G \in \mathcal{C} \iff$ every component has a cycle | `inClassC_iff_forall_component_not_isAcyclic` |
| Result `r:char` (L69–71): $\dom_t(G) = |V|-1 \iff G \in \mathcal{F} \cup \{K_4, K_{2,3}, K_4 - e\}$ | `lowerOrientableTotalDomNumber_eq_card_sub_one_iff_connected`, `InClassC.lowerOrientableTotalDomNumber_eq_card_sub_one_iff_connected` |
| Sec. 1 (L73): $\dom_t(G) = |V|-1 \implies \DOM_t(G) = |V|-1$ | `InClassC.upperOrientableTotalDomNumber_eq_card_sub_one_of_lower` |
| Sec. 1 (L80): $\mathcal{F} \subseteq \mathcal{F}_1$; $K_4, K_{2,3}, K_4 - e \in \mathcal{F}_2$ | `InFamilyF.inFamilyF1`, `completeGraph_fin4_inFamilyF2`, `completeBipartiteGraph_fin2_fin3_inFamilyF2`, `diamondGraph_inFamilyF2` |
| Theorem `t:main` (L86–88): characterization of $\DOM_t(G) = |V|-1$ | `upperOrientableTotalDomNumber_eq_card_sub_one_iff_connected`, `InClassC.upperOrientableTotalDomNumber_eq_card_sub_one_iff_connected`, `upperOrientableTotalDomNumber_eq_card_sub_one_iff`, `exists_component_families_and_nonempty_cycles_of_not_connected` |
| Result `r:equality` (L96–98): $\DOM_t(G) = |V| \iff$ disjoint union of cycles | `upperOrientableTotalDomNumber_eq_card_iff`, `upper_and_lower_eq_card_iff` |
| Proposition `p:concomp` (L102–104): additivity over components | `upperOrientableTotalDomNumber_eq_sum_components`, `upperOrientableTotalDomNumber_eq_card_sub_one_iff_components` |
| Observation `o:1` (L110–112): $d^o_-(v) \ge 1$ | `IsExtremalOrientation.one_le_inDegree` |
| Observation `o:gen` (L114–119): $|\bigcup_{v \in S} N^o_+(v)| \le |S| + 1$ | `IsExtremalOrientation.card_biUnion_outNeighborSet_le` |
| Corollary `c:2` (L121–123): $d^o_+(v) \le 2$ | `IsExtremalOrientation.outDegree_le_two` |
| Corollary `c:3` (L125–127): common out-neighbor for out-degree-$2$ vertices | `IsExtremalOrientation.ncard_union_outNeighborSet_le_three`, `IsExtremalOrientation.outNeighborSet_inter_nonempty` |
| Observation `o:4` (L129–133): at most one $v$ with $d^o_+(v) = 0$ | `IsExtremalOrientation.subsingleton_outDegree_zero` |
| Sec. 3 (L145–380): 1st proof for $d^o_+(s) = 0$ | `inFamilyF1_or_inFamilyF2_of_isExtremalOrientation_outDegree_zero` |
| Sec. 3 (L386–476): 2nd (recursive) proof for $d^o_+(s) = 0$ | `inFamilyF1_or_inFamilyF2_of_outDegree_zero_recursive` |
| Sec. 3 (L483–598): positive out-degree case | `inFamilyF1_or_inFamilyF2_or_inFamilyF3_of_isExtremalOrientation_positive_outDegree` |
| Sec. 4 (L609): $\dom_t(G) \ge 3$ | `three_le_totalDominationNumber_of_isValidOrientation`, `three_le_lowerOrientableTotalDomNumber` |
| Sec. 4, Fig. `fig:8` (L606–688): $G \in \mathcal{F}_2$ with $\dom_t = 3, \DOM_t = 11$ | `fig8Graph_inFamilyF2`, `fig8Graph_lowerOrientableTotalDomNumber`, `fig8Graph_upperOrientableTotalDomNumber` |
| Sec. 4, Fig. `fig:9` (L690–745): $\dom_t(G) = m, \DOM_t(G) = |V|-1$ ($3 \le m \le |V|-1$) | `fig9Family_inFamilyF1`, `exists_inFamilyF1_upper_and_lower` |
| Sec. 4 (L749): $|E(G)| \le 2|V(G)| - 2$ and equality | `card_edgeFinset_le_two_mul_card_sub_two`, `card_edgeFinset_eq_two_mul_card_sub_two_of_inFamilyF2_full` |
