# Erdős–Rogers Functions for Arbitrary Pairs of Graphs (`arXiv:2407.03121v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Dhruv Mubayi and Jacques Verstraëte, *Erdős-Rogers functions for arbitrary
pairs of graphs* (`arXiv:2407.03121v1`).

## Formalization Notes

All references below are to the compiled LaTeX source `main.tex`
(lines 1–581, strictly before `\end{document}`) of Dhruv Mubayi and Jacques Verstraëte,
*Erdős-Rogers functions for arbitrary pairs of graphs* (`arXiv:2407.03121v1`).

### 1. Theorem 3, Part 1: Necessity of $2$-Vertex-Connectivity of $G$

- **Source location**: `main.tex`, lines 155–158 (statement of Theorem 3, Part 1) and lines 373–390
  (proof of Theorem 3, Part 1), `arXiv:2407.03121v1`.
- **Note**: Theorem 3, Part 1 states that *for every graph $G$*, there exists
  $\varepsilon_G > 0$ such that if $F$ is any $\mathrm{hom}(G)$-free graph containing at least one
  edge, then $f_{F, G}(n) = O(n^{1 - \varepsilon_G})$. In the proof (`main.tex`, line 378), the
  authors form a graph $H'$ consisting of $n$ cliques $K^1, \dots, K^n$ of order $d = n^{1/(3k)}$
  obtained from the square of a $d$-regular bipartite graph $H$ of girth $> 2k$, and write:
  *"Since $G$ is not acyclic, every copy of $G$ in $H'$ is contained in one of those cliques."*
  When $G$ is non-acyclic but not $2$-vertex-connected, two distinct cliques $K^i$ and $K^j$ in
  $H'$ can share a vertex (corresponding to two neighbors of a vertex in $H$), so a copy of $G$
  with a cut vertex—or with multiple connected components—can straddle multiple cliques $K^i$.
  Consequently, placing $\mathrm{hom}(G)$-free blowups of $F$ inside each $K^i$ need not make
  the resulting graph $H^*$ free of $G$, and the conclusion $f_{F,G}(n) = O(n^{1 - \varepsilon_G})$
  can fail.
- **Concrete counterexample**: Let $C_{16}$ be the $16$-vertex Clebsch graph (a triangle-free
  strongly regular graph with independence number $\alpha(C_{16}) = 5$ and chromatic number
  $\chi(C_{16}) = 4$). Set $G = C_{16} \vee_0 K_3$ (`clebschWedgeTriangle`, the $1$-vertex wedge
  joining $C_{16}$ and $K_3$ at a single cut vertex, which is connected and contains cycles) and
  $F = C_{16} \sqcup K_3$ (`clebschDisjointTriangle`, which has $43$ edges).
  1. $F$ is $\mathrm{hom}(G)$-free (`isHomFree_clebschDisjointTriangle_clebschWedgeTriangle`): any
     connected component of a blowup of $F$ is either a blowup of $C_{16}$ (which is triangle-free)
     or a blowup of $K_3$ (which is $3$-colorable), whereas $G$ is connected, contains $K_3$, and
     requires at least $4$ colors since $\chi(C_{16}) = 4$.
  2. For every $n \ge 1$ and every $n$-vertex $G$-free graph $H$, let $R \subseteq V(H)$ be the
     set of vertices $u \in V(H)$ that root a copy of $C_{16}$ in $H$, and for each $u \in R$ fix
     one witness copy $c_u : C_{16} \hookrightarrow H$ with $c_u(0) = u$ and let
     $W(u) = c_u(V(C_{16}) \setminus \{0\})$ be its $15$ remaining vertices (setting
     $W(u) = \emptyset$ for $u \notin R$). In the conflict graph $L$ on $V(H)$ where distinct
     vertices $u, w$ are adjacent whenever $w \in W(u)$ or $u \in W(w)$, every nonempty induced
     subgraph $L[U]$ has average degree at most $30$, so $L$ is $30$-degenerate and hence
     $31$-colorable (`colorable_thirty_one_of_forall_card_le_fifteen`). Partitioning $V(H)$ into
     the non-root set $V(H) \setminus R$ (which is $C_{16}$-free, hence $F$-free) together with
     the $31$ color classes $R_i = \{u \in R : \chi(u) = i\}$ yields $32$ induced $F$-free
     subgraphs: each $R_i$ is $K_3$-free (hence $F$-free), since any triangle $\{u, v, w\}$ in
     $R_i$ would have $v, w \notin W(u)$ and would combine with $c_u$ to form a copy of
     $G = C_{16} \vee_0 K_3$ in $H$. By pigeonhole, some class has size at least $\lceil n / 32 \rceil$,
     giving $32 \cdot f_{F, G}(n) \ge n$ (`le_thirty_two_mul_erdosRogers_clebsch`). Thus
     $f_{F, G}(n) = \Omega(n)$, contradicting $f_{F, G}(n) = O(n^{1 - \varepsilon_G})$ for any
     $\varepsilon_G > 0$.
  - Formalized in `Papers/arxiv_2407_03121/ClebschGraph.lean` as
    `not_exists_erdosRogers_isBigO_sub_eps_clebsch` and
    `not_forall_exists_eps_isBigO_rpow_erdosRogers`.
- **Formalized statement**: Assuming $G$ is `2`-vertex-connected (`G.IsVertexConnected 2`), every
  copy of $G$ in $H'$ must lie entirely within a single clique $K^i$, so for every finite
  $\mathrm{hom}(G)$-free graph $F$ with at least one edge,
  $f_{F, G}(n) = O(n^{1 - 1/(3|V(G)|)})$ as $n \to \infty$.
  - Formalized in `Papers/arxiv_2407_03121/GeneralGraphsUpper.lean` as
    `isBigO_rpow_erdosRogers_of_isVertexConnected_two` and
    `exists_eps_isBigO_rpow_erdosRogers_of_isVertexConnected_two`.

### 2. Lemma 3: Small Average Degree $0 < d < 1$ in Spencer's Hypergraph Bound

- **Source location**: `main.tex`, lines 312–314 (statement of Lemma 3), `arXiv:2407.03121v1`.
- **Note**: Lemma 3 states that *for every $k \ge 2$, every $n$-vertex $k$-uniform
  hypergraph with average degree $d > 0$ has an independent set of size at least
  $(1 - 1/k) n / d^{1/(k-1)}$*. In Spencer's probabilistic deletion proof, the sampling
  probability $p = d^{-1/(k-1)}$ must satisfy $p \le 1$, which requires $d \ge 1$. When
  $0 < d < 1$, the expression $(1 - 1/k) n / d^{1/(k-1)}$ exceeds $(1 - 1/k) n$ and can exceed
  both the actual independence number and $n$ itself.
- **Concrete counterexamples**:
  1. At $k = 2, n = 4$, the single-edge $2$-uniform hypergraph $\{\{0, 1\}\}$ on `Fin 4` has
     average degree $d = 2 \cdot 1 / 4 = 1/2 > 0$, so $(1 - 1/2) \cdot 4 / (1/2)^1 = 4$, whereas
     the maximum independent set has size $3 < 4$.
  2. In the paper's intended application (`main.tex`, line 327) to the $k$-cycle hypergraph
     $\mathcal{H}$ of a connected $K_4$-free graph on $n$ vertices, take $k = 3, n = 10$ and let
     $G$ (`tadpoleTenGraph`) be the connected $K_4$-free graph consisting of one triangle attached
     to a $7$-vertex path. Its $3$-cycle hypergraph $\mathcal{H}$ (`tadpoleCycleHypergraph`) has
     a single edge, so $d = 3/10 > 0$, while $(1 - 1/3) \cdot 10 / (3/10)^{1/2} = 20\sqrt{30}/9 > 10 = |V(\mathcal{H})|$.
  - Formalized in `Papers/arxiv_2407_03121/CycleCliques.lean` as
    `not_forall_exists_isStrongIndep_of_pos_avgDegree`.
- **Formalized statement**: Replacing $d$ by $\max(d, 1)$ (so $p = \max(d, 1)^{-1/(k-1)} \le 1$)
  yields an independent set of size at least $(1 - 1/k) n / \max(d, 1)^{1/(k-1)}$ for every
  $k \ge 2$ and every $k$-uniform hypergraph on $n \ge 1$ vertices (with $d \ge 0$), recovering
  $(1 - 1/k) n / d^{1/(k-1)}$ whenever $d \ge 1$.
  - Formalized in `Papers/arxiv_2407_03121/CycleCliques.lean` as
    `exists_isStrongIndep_card_ge_max_avgDegree` and
    `exists_isStrongIndep_card_ge_of_one_le_avgDegree`.

### 3. Lemma 1: Domain Guards ($d \ge 2$, $k \ge 3$) and Unordered vs. Ordered Edge Counting

- **Source location**: `main.tex`, lines 260–302 (definition of $e(X, Y)$ and Lemma 1),
  `arXiv:2407.03121v1`.
- **Note**: Lemma 1 assumes a graph $G$ of maximum degree $d$ and a vertex $v_0$ lying in at least
  $\delta d^{k-1}$ cycles of length $k$ ($\delta > 0$). In Lean, we include the explicit guards
  `2 ≤ d` (ensuring $\log_2 d \ge 1$ and $(\log_2 d)^{k-3} > 0$; for $d \le 1$, no vertex lies in
  any $k$-cycle of length $k \ge 3$ by `cyclesThrough_eq_empty_of_forall_degree_le_one`, while
  $d = 0$ would make $\log_2 d$ ill-defined) and `3 ≤ k` (the minimum length of a simple cycle,
  matching the natural-number subtraction `k - 3`). Furthermore, the subsets $X, Y \subseteq V(G)$
  produced by geometric degree bucketing are not guaranteed to be disjoint, so $(X, Y)$ need not
  form a bipartite subgraph. Because the bucketing argument yields the stronger bound
  $\delta |X||Y| / (2\log_2 d)^{k-3}$ for ordered pairs in `G.interedges X Y` (and
  $2\log_2 d \ge 2$ gives $(2\log_2 d)^3 / 2 \ge 4$ to spare), both the literal unordered-edge
  bound (`main.tex:260-261`) and the ordered-pair `G.interedges X Y` bound hold.
- **Formalized statements**:
  - `Papers/arxiv_2407_03121/CycleBucketing.lean`: `exists_dense_edgeFinset_of_cyclesThrough_ge`
    (literal unordered-edge count $e(X, Y)$) and `exists_dense_interedges_of_cyclesThrough_ge`
    (ordered-pair `G.interedges X Y` count used downstream in `CycleCliques.lean`).

## Source & Attribution

- **Title**: *Erdős-Rogers functions for arbitrary pairs of graphs*
- **Author(s)**: Dhruv Mubayi, Jacques Verstraëte
- **Copyright**: Copyright © 2024 Dhruv Mubayi, Jacques Verstraëte (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2407.03121 (`arXiv:2407.03121v1`); arXiv math.CO (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

For two simple graphs $F$ and $G$, the generalized Erdős–Rogers function $f_{F,G}(n)$ is the
maximum integer $m \le n$ such that every $n$-vertex $G$-free graph contains an induced $F$-free
subgraph on at least $m$ vertices.

Every compiled theorem, proposition, lemma, and appendix proposition in `arXiv:2407.03121v1`
(`main.tex`, lines 1–581) is formalized in `namespace Papers.arxiv_2407_03121` and proved
unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Foundations & Ramsey Upper Bound (Section 1)**:
   - Definition and threshold characterizations of $f_{F,G}(n)$ (`erdosRogers`) and $f_{s,t}(n)$
     (`erdosRogersClique`), monotonicity laws, greedy degree lower bounds, and
     $f_{K_2,K_3}(n) = \Omega(\sqrt{n})$.
   - Characterization of $\mathrm{hom}(G)$-freeness (`IsHomFree F G`) via graph blowups
     (`IsBlowup`) and homomorphisms.
   - **Proposition 1**: $f_{F,G}(r(G, t) - 1) < r(F, t)$ for all nonempty finite graphs $F, G$ and
     $t \ge 1$.
2. **Triangle-Free Target Graphs vs. $K_3$ (Section 2 & Appendix Proposition A)**:
   - **Theorem 4 / Appendix Proposition A**: Existence of dense linear triangle-free $R$-uniform
     $N$-vertex hypergraphs with $|E(H)| \ge N^2 / R^{8\sqrt{\log_R N}}$ for $N \ge R \ge \log N$
     via Behrend spheres in $\mathbb{Z}^d$.
   - **Theorem 1**: For every finite triangle-free graph $F$ containing at least one edge,
     $f_{F,K_3}(n) = n^{1/2 + O(\sqrt{\log\log n / \log n})} = f_{K_2,K_3}(n)^{1 + o(1)}$.
3. **Graphs Containing a Cycle vs. Cliques $K_s$ (Section 3)**:
   - **Lemma 1**: Dyadic degree bucketing of $k$-cycles through a high-degree vertex to extract a
     dense pair of vertex subsets $(X, Y)$ (proved for both literal unordered edges $e(X, Y)$
     and ordered pairs `G.interedges X Y`; see `## Formalization Notes` for the forced
     $d \ge 2$, $k \ge 3$ domain guards and non-disjointness).
   - **Lemma 2**: Dependent random choice for pairs of vertex subsets $(X, Y)$.
   - **Lemma 3**: Spencer's hypergraph independent-set lower bound (repaired by clamping average
     degree at $\max(d, 1)$; see `## Formalization Notes` for a counterexample when $0 < d < 1$).
   - **Theorem 5**: For every $k \ge 3$ and every finite graph $F$ containing $C_k$, there exists
     $\varepsilon_k > 1/(100k)$ with $f_{F,K_4}(n) = \Omega(n^{1/3 + \varepsilon_k})$.
   - **Theorem 2**: For every $s \ge 4$ and every finite graph $F$ containing a cycle, there
     exists $c_F > 0$ with $f_{F,K_s}(n) = \Omega(n^{1/(s-1) + c_F})$.
4. **General Pairs of Graphs $(F, G)$ (Section 4 & Appendix Proposition B)**:
   - **Lemma 4**: Erdős–Rado sunflower lemma for $t$-uniform hypergraphs.
   - **Appendix Proposition B**: Alteration construction of $t$-vertex $r$-uniform hypergraphs of
     Berge girth $\ge r + 2$ with dense $(r-1)$-projections across all large vertex subsets.
   - **Theorem 3, Part 1**: For every finite `2`-vertex-connected graph $G$, there exists
     $\varepsilon_G > 0$ (specifically $\varepsilon_G = 1/(3|V(G)|)$) such that
     $f_{F,G}(n) = O(n^{1 - \varepsilon_G})$ for every finite $\mathrm{hom}(G)$-free graph $F$
     with at least one edge. As shown in `ClebschGraph.lean` and `## Formalization Notes`, the $2$-connectivity
     hypothesis is necessary when $G$ is non-acyclic.
   - **Theorem 3, Part 2**: For every finite non-complete graph $G \ne \top$ and every
     $\varepsilon > 0$, there exists a $G$-free graph $F$ such that
     $f_{F,G}(n) = \Omega(n^{1 - \varepsilon})$, proved across all three structural cases
     ($G$ acyclic, $G$ non-acyclic and not $2$-connected, and $G$ `2`-connected non-complete).

## Module Map

| Paper Statement (`arXiv:2407.03121v1`) | Lean Module | Key Declarations (`Papers.arxiv_2407_03121`) |
|:--- |:--- |:--- |
| Section 1: $f_{F,G}(n)$, $f_{s,t}(n)$, $\mathrm{hom}(G)$-free | `Papers/arxiv_2407_03121/Defs.lean` | `erdosRogers`, `erdosRogersClique`, `IsBlowup`, `IsHomFree`, `nonempty_hom_iff_exists_isBlowup_isContained` |
| Proposition 1 | `Papers/arxiv_2407_03121/Defs.lean` | `erdosRogers_ramsey_sub_one_lt` |
| Theorem 3, Part 1 counterexample (non-$2$-connected $G$) | `Papers/arxiv_2407_03121/ClebschGraph.lean` | `clebschWedgeTriangle`, `clebschDisjointTriangle`, `not_exists_erdosRogers_isBigO_sub_eps_clebsch`, `not_forall_exists_eps_isBigO_rpow_erdosRogers` |
| Theorem 4 & Appendix Proposition A | `Papers/arxiv_2407_03121/BehrendHypergraph.lean` | `IsLinear`, `IsTriangleFree`, `exists_linear_triangleFree_uniformHypergraph` |
| Theorem 1 | `Papers/arxiv_2407_03121/TriangleFreeAsymptotics.lean` | `erdosRogers_completeGraph_three_rpow_bounds`, `isBigO_abs_log_erdosRogers_completeGraph_three_div_log_sub_half`, `tendsto_log_erdosRogers_completeGraph_three_div_log` |
| Lemma 4 & girth obstructions | `Papers/arxiv_2407_03121/HypergraphGirth.lean` | `exists_sunflower_of_card_lt`, `exists_isSunflowerWithCore_of_card_lt`, `free_of_isVertexConnected_two_of_card_eq_add_one`, `not_hasLooseCycle_of_le_egirth` |
| Lemma 1 | `Papers/arxiv_2407_03121/CycleBucketing.lean` | `cyclesThrough`, `exists_dense_edgeFinset_of_cyclesThrough_ge`, `exists_dense_interedges_of_cyclesThrough_ge` |
| Appendix Proposition B | `Papers/arxiv_2407_03121/RandomHypergraph.lean` | `eventually_exists_egirth_ge_and_sEdge_card_ge`, `exists_threshold_egirth_ge_and_sEdge_card_ge` |
| Lemma 2 | `Papers/arxiv_2407_03121/CycleCliques.lean` | `exists_subset_commonNeighbors_ge_of_interedges_ge`, `exists_subset_commonNeighbors_ge_of_disjoint_interedges_ge` |
| Lemma 3 & counterexample | `Papers/arxiv_2407_03121/CycleCliques.lean` | `not_forall_exists_isStrongIndep_of_pos_avgDegree`, `exists_isStrongIndep_card_ge_max_avgDegree`, `exists_isStrongIndep_card_ge_of_one_le_avgDegree` |
| Theorem 5 | `Papers/arxiv_2407_03121/CycleCliques.lean` | `exists_rpow_le_erdosRogers_completeGraph_four_of_cycleGraph_isContained`, `exists_eps_gt_div_hundred_erdosRogers_completeGraph_four` |
| Theorem 2 | `Papers/arxiv_2407_03121/CycleCliques.lean` | `cycleCliqueExponent`, `exists_rpow_le_erdosRogers_completeGraph_of_cycleGraph_isContained` |
| Theorem 3, Part 1 (repaired) | `Papers/arxiv_2407_03121/GeneralGraphsUpper.lean` | `isBigO_rpow_erdosRogers_of_isVertexConnected_two`, `exists_eps_isBigO_rpow_erdosRogers_of_isVertexConnected_two` |
| Theorem 3, Part 2 (Cases 1–2) | `Papers/arxiv_2407_03121/GeneralGraphsLowerCases.lean` | `exists_rpow_le_erdosRogers_of_isAcyclic_of_ne_top`, `exists_rpow_le_erdosRogers_of_not_isAcyclic_of_not_isVertexConnected_two` |
| Twin-clone extension $G^+$ & random orientation (Equation (4)) | `Papers/arxiv_2407_03121/RandomOrientations.lean` | `cloneGraph`, `orientGraph`, `free_orientGraph_of_isVertexConnected_two`, `exists_orientGraph_sEdge_property` |
| Theorem 3, Part 2 (Case 3 & full) | `Papers/arxiv_2407_03121/GeneralGraphsLower.lean` | `exists_rpow_le_erdosRogers_of_isVertexConnected_two_of_ne_top`, `exists_rpow_le_erdosRogers_of_ne_top` |
