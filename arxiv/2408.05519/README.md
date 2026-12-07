# $k$-Edge Geodetic Graphs (`arXiv:2408.05519`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of Satyam Guragain and Ravi Srivastava, *"$k$-edge geodetic graphs"* (`arXiv:2408.05519`).

## Formalization Notes

Source: Satyam Guragain and Ravi Srivastava, *"$k$-edge geodetic graphs"*, `arXiv:2408.05519` (`main.tex`). All counterexamples below are formalized on canonical `SimpleGraph` carriers in [`Errata.lean`](Papers/arxiv_2408_05519/Errata.lean) under standard Lean axioms.

### 1. Tree Equality Characterization (Corollary 3.10)

**Source statement:**
> For a tree $T$, $|gen(T)| = |S_T| - 1$ if and only if either $|V(T)| \le 3$ or there exists one and only one pendant vertex $u$ such that $e(u) = \min_{v \in V(T)} e(v)$.

**Discrepancy:**
1. **Forward direction (`⇒`):** For every tree with $|V(T)| \ge 3$, the center vertices achieving the graph radius $\min_{v \in V(T)} e(v)$ have degree at least $2$, so no pendant vertex can attain $\min_{v \in V(T)} e(v)$. Even if $\min_{v \in V(T)} e(v)$ is replaced by the minimum leaf eccentricity $\min_{v \in S_T} e(v)$, uniqueness still fails: the 3-leaf claw $K_{1,3}$ (`clawGraph 3`) satisfies $|V(K_{1,3})| = 4 > 3$, $|S_T| = 3$, and $|\mathrm{gen}(K_{1,3})| = 2 = |S_T| - 1$, yet its center has eccentricity $1$, no leaf attains eccentricity $1$, and all three leaves attain $\min_{v \in S_T} e(v) = 2$.
2. **Backward direction (`⇐`):** Under the leaf-minimum reading $\min_{v \in S_T} e(v)$, having a unique minimum-eccentricity leaf does not force $|\mathrm{gen}(T)| = |S_T| - 1$. The 9-vertex asymmetric spider tree `asymSpiderTree` (center `0` joined to paths of lengths $1, 2, 2, 3$) has $4$ leaves $\{1, 3, 5, 8\}$ with eccentricities $e(1) = 4$ and $e(3) = e(5) = e(8) = 5$. Thus leaf `1` is the unique leaf attaining $\min_{v \in S_T} e(v) = 4$, yet two $4$-geodesics cover all edges, so $|\mathrm{gen}(T)| = 2 \neq 3 = |S_T| - 1$.

**Formalization:**
- Valid $|V(T)| \le 3$ sufficiency (for $2 \le |V(T)| \le 3$): `maxGeodesicGenNum_eq_card_leaves_sub_one_of_card_le_three` in [`TreesAndBounds.lean`](Papers/arxiv_2408_05519/TreesAndBounds.lean).
- Counterexamples: `tree_corollary_forward_counterexample` and `tree_corollary_backward_counterexample` in [`Errata.lean`](Papers/arxiv_2408_05519/Errata.lean).

### 2. Vertex-vs-Generator Forward Direction (Theorem 3.11)

**Source statement:**
> A connected graph $G$ with $|E(G)| \ge 2$ is $[k]$-edge geodetic ($k \ge 2$) if and only if $|V(G)| > |gen(G)|$.

**Discrepancy:**
The backward implication ($|V(G)| > |\mathrm{gen}(G)| \implies k \ge 2$) holds, whereas the forward implication does not: the inductive claim in the proof that adding another $k$-geodesic always introduces a new vertex outside earlier geodesics fails once a cover reuses vertices across different paths. The complete bipartite graph $K_{4,4}$ is connected with $|V(K_{4,4})| = 8$, $|E(K_{4,4})| = 16 \ge 2$, and is $[2]$-edge geodetic, yet $|\mathrm{gen}(K_{4,4})| = \lceil 16 / 2 \rceil = 8 = |V(K_{4,4})|$ (and more generally $K_{m,m}$ violates $|V| > |\mathrm{gen}|$ for all $m \ge 4$).

**Formalization:**
- Valid backward direction: `two_le_edgeGeodesicDim_of_maxGeodesicGenNum_lt_card` and `exists_isExactEdgeGeodetic_ge_two_of_maxGeodesicGenNum_lt_card` in [`TreesAndBounds.lean`](Papers/arxiv_2408_05519/TreesAndBounds.lean).
- Counterexample: `vertex_vs_generator_forward_counterexample` in [`Errata.lean`](Papers/arxiv_2408_05519/Errata.lean).

### 3. Exact $[p + q]$-Edge Geodeticity of Cartesian Products (Theorem 3.13)

**Source statement:**
> Let $G$ be $[p]$-edge geodetic graph and $H$ be $[q]$-edge geodetic graph. Then $G \square H$ is $[p + q]$-edge geodetic graph.

**Discrepancy:**
1. **Isolated vertices:** If $G$ contains an isolated vertex $u_0$, then $(u_0, v)$ lies in no $p$-geodesic of $G$ ($p \ge 1$), so edges $(u_0, v_1)(u_0, v_2)$ in $G \square H$ need not lie on any $(p + q)$-geodesic. Concretely, `twoPlusIsolated` ($K_2 \sqcup K_1$) and `pathGraph 2` ($K_2$) are both $[1]$-edge geodetic, yet `twoPlusIsolated □ pathGraph 2` is not $2$-edge geodetic.
2. **Non-$(p + q + 1)$-edge geodeticity:** Even for connected graphs with no isolated vertices, an edge $uv$ of $G$ that avoids all $(p + 1)$-geodesics of $G$ can still lie in a $(p + q + 1)$-geodesic of $G \square H$ whenever every vertex $x \in V(H)$ lies on some $(q + 1)$-geodesic of $H$. The 4-vertex paw graph `pawGraph` ($K_3$ with a pendant edge) is connected, has no isolated vertices, and is $[1]$-edge geodetic, yet every vertex of `pawGraph` lies on a $2$-geodesic, so `pawGraph □ pawGraph` is $3$-edge geodetic and hence not $[2]$-edge geodetic.

**Formalization:**
- Valid $(p + q)$-edge geodeticity (under no isolated vertices), generator upper bound, and repaired exact $[p + q]$-edge geodeticity criteria (e.g., $\mathrm{ediam}(H) \le q$, or finite trees with $|V| \ge 2$): [`CartesianProduct.lean`](Papers/arxiv_2408_05519/CartesianProduct.lean).
- Counterexamples: `cartesian_product_isolated_counterexample` and `cartesian_product_connected_counterexample` in [`Errata.lean`](Papers/arxiv_2408_05519/Errata.lean).

### 4. Upper Bounds in the Corona Generator Corollary (Corollary 3.16)

**Source statement:**
> For graphs $G$ and $H$ with $|V(G)| = n, |V(H)| = m$,
> (i) if $|E(G)| < nm$ then $\left\lceil |gen_2(H)| \cdot n + \frac{1}{2}|E(G)| + \frac{1}{2}nm \right\rceil \le |gen(G \circ H)| \le \left\lceil |gen_2(H)| \cdot n + |E(G)| + \frac{1}{2}nm \right\rceil$;
> (ii) if $|E(G)| \ge nm$ then $\left\lceil |gen_2(H)| \cdot n + \frac{1}{2}|E(G)| \right\rceil \le |gen(G \circ H)| \le |gen_2(H)| \cdot n + |E(G)|$.

**Discrepancy:**
Both lower bounds hold, but both upper bounds fail when vertices of $H$ have high degree (forcing spoke edges in $G \circ H$ to pair with $G$-edges rather than other spokes in the same copy) or when edges of $G$ lie in cliques (preventing two $G$-edges from sharing a $2$-geodesic):
1. **Case (i) ($|E(G)| < nm$):** Let $G = K_2$ (`pathGraph 2`, $n = 2$, $|E(G)| = 1$) and $H = K_{1,3}$ (`clawGraph 3`, $m = 4$, $|E(H)| = 3$, $[2]$-edge geodetic with $|\mathrm{gen}_2(H)| = 2$). Then $|E(G)| = 1 < 8 = nm$ and $G \circ H$ is $[2]$-edge geodetic. The claimed upper bound is $\lceil 2 \cdot 2 + 1 + 4 \rceil = 9$, whereas any $2$-geodesic covering a center spoke must also use the unique $G$-edge and covers no other spoke, forcing $|\mathrm{gen}(K_2 \circ K_{1,3})| \ge 10$.
2. **Case (ii) ($|E(G)| \ge nm$):** Let $G = \mathrm{cliquePlusLeaf8}$ ($K_8$ on vertices $1\dots 8$ plus pendant edge $0\text{--}1$; $n = 9$, $|E(G)| = 29$) and $H = P_3$ (`pathGraph 3`, $m = 3$, $|E(H)| = 2$, $[2]$-edge geodetic with $|\mathrm{gen}_2(H)| = 1$). Then $|E(G)| = 29 \ge 27 = nm$ and $G \circ H$ is $[2]$-edge geodetic. The claimed upper bound is $1 \cdot 9 + 29 = 38$, whereas each of the $28$ edges of $K_8$ requires a distinct $2$-geodesic that covers no spoke at vertex $0$, forcing $|\mathrm{gen}(G \circ P_3)| \ge 9 + 28 + 2 = 39$.

**Formalization:**
- Valid lower bounds and repaired general upper bound $|\mathrm{gen}(G \circ H)| \le |\mathrm{gen}_2(H)| \cdot |V(G)| + |E(G)| + |V(G)| \cdot |V(H)|$: [`CoronaProduct.lean`](Papers/arxiv_2408_05519/CoronaProduct.lean).
- Counterexamples: `corona_sparse_upper_counterexample` and `corona_dense_upper_counterexample` in [`Errata.lean`](Papers/arxiv_2408_05519/Errata.lean).

## Source & Attribution

- **Title**: *$k$-edge geodetic graphs*
- **Author(s)**: Satyam Guragain, Ravi Srivastava
- **Copyright**: Copyright © 2024 Satyam Guragain, Ravi Srivastava (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2408.05519 (`arXiv:2408.05519v1`); arXiv math.CO (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- Every declaration lives inside `namespace Papers.arxiv_2408_05519` and is proved strictly under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and no additional axioms.
- Canonical shared graph carriers (`SimpleGraph`, `Walk.IsGeodesic`, `boxProd`, `strongProd`, `corona`, `clawGraph`, `IsTree.splitSide`) are reused directly from `Mathlib` and `PaperLib`.
- All valid theorems, propositions, lemmas, and remarks in `main.tex` are formalized faithfully. Four claims in the preprint fail on concrete graphs under the stated hypotheses: for those four claims, we formalize the valid directions/lower bounds, repaired exact formulations where applicable, and explicit compiling counterexamples in [`Errata.lean`](Papers/arxiv_2408_05519/Errata.lean) (see `## Formalization Notes`).

## Module Architecture

| Module | Contents |
|:--- |:--- |
| [`Defs.lean`](Papers/arxiv_2408_05519/Defs.lean) | $k$-geodesics, $k$-edge geodetic and $[n]$-edge geodetic graphs, $k$-geodesic edge covers, `geodesicGenNum`, `edgeGeodesicDim`, `maxGeodesicGenNum`, downward monotonicity, isomorphism invariance, degree bound $\Delta(G) \le 2\lvert \mathrm{gen}(G)\rvert$. |
| [`PathsCycles.lean`](Papers/arxiv_2408_05519/PathsCycles.lean) | Exact distances and exact edge geodetic dimensions/generator numbers for paths (`pathGraph (n + 1)` and `pathGraph n`), even cycles $C_{2n}$ (plus $C_2$), and odd cycles $C_{2n+1}$. |
| [`CompleteBipartite.lean`](Papers/arxiv_2408_05519/CompleteBipartite.lean) | $[2]$-edge geodeticity and $\lvert \mathrm{gen}(K_{n,m})\rvert = \lceil mn/2 \rceil$ for complete bipartite graphs (with $K_{1,1}$ handled separately). |
| [`TreesAndBounds.lean`](Papers/arxiv_2408_05519/TreesAndBounds.lean) | Exact edge geodetic dimension $\min_{v \in S_T} e(v)$ for finite trees, leaf-count generator bounds $\lceil \lvert S_T\rvert / 2 \rceil \le \lvert \mathrm{gen}(T)\rvert \le \lvert S_T\rvert - 1$, the $\lvert V(T)\rvert \le 3$ sufficiency case, and the valid converse of the vertex-vs-generator theorem. |
| [`CartesianProduct.lean`](Papers/arxiv_2408_05519/CartesianProduct.lean) | $(p+q)$-edge geodeticity and generator bound for $G \square H$, together with repaired exact $[p+q]$-edge geodeticity criteria and `maxGeodesicGenNum` upper bounds. |
| [`StrongProduct.lean`](Papers/arxiv_2408_05519/StrongProduct.lean) | Distance formula $\max(d_G, d_H)$, exact $[\min(p,q)]$-edge geodeticity, and generator upper bound for strong products $G \boxtimes H$. |
| [`CoronaProduct.lean`](Papers/arxiv_2408_05519/CoronaProduct.lean) | $[2]$-edge geodetic characterization for $G \circ H$, both valid generator lower bounds, and the valid general upper bound $\lvert \mathrm{gen}(G \circ H)\rvert \le \lvert \mathrm{gen}_2(H)\rvert \cdot \lvert V(G)\rvert + \lvert E(G)\rvert + \lvert V(G)\rvert \cdot \lvert V(H)\rvert$. |
| [`Errata.lean`](Papers/arxiv_2408_05519/Errata.lean) | Compiling counterexamples for both directions of the tree corollary, the forward direction of the vertex-vs-generator theorem, Cartesian product exactness, and both corona generator upper bounds. |

## Paper-to-Lean Correspondence

| Source (`main.tex`) | Lean Declaration(s) | Status |
|:--- |:--- |:--- |
| Definition 3.1: $k$-geodesic | `IsKGeodesic` | Exact |
| Definition 3.2: $k$-edge geodetic | `IsEdgeGeodetic` | Exact |
| Remark 3.3: downward monotonicity | `IsEdgeGeodetic.mono` | Exact |
| Section 3 (inline definitions): $[n]$-edge geodetic, $gen_i$, $gen$ | `IsExactEdgeGeodetic`, `geodesicGenNum`, `edgeGeodesicDim`, `maxGeodesicGenNum` | Exact |
| Proposition 3.4: $C_{2n}$ ($n \ge 2$) | `isExactEdgeGeodetic_cycleGraph_two_mul`, `maxGeodesicGenNum_cycleGraph_two_mul` | Exact |
| Proposition 3.5: $P_n$ | `isExactEdgeGeodetic_pathGraph_add_one`, `maxGeodesicGenNum_pathGraph_add_one`, `isExactEdgeGeodetic_pathGraph`, `maxGeodesicGenNum_pathGraph` | Exact |
| Proposition 3.6: $C_{2n+1}$ ($n \ge 1$) | `isExactEdgeGeodetic_cycleGraph_two_mul_add_one`, `maxGeodesicGenNum_cycleGraph_two_mul_add_one` | Exact |
| Theorem 3.7: $K_{n,m}$ | `isExactEdgeGeodetic_completeBipartiteGraph`, `maxGeodesicGenNum_completeBipartiteGraph` | Exact |
| Theorem 3.8: trees | `isExactEdgeGeodetic_minLeafEccent_of_isTree`, `edgeGeodesicDim_of_isTree` | Exact ($\lvert V\rvert \ge 2$) |
| Remark 3.9: tree leaf bounds | `ceil_div_card_leaves_le_geodesicGenNum_of_isTree`, `geodesicGenNum_le_card_leaves_sub_one_of_isTree`, `maxGeodesicGenNum_bounds_of_isTree` | Exact ($\lvert V\rvert \ge 2$) |
| Corollary 3.10: tree equality characterization | `maxGeodesicGenNum_eq_card_leaves_sub_one_of_card_le_three`, `tree_corollary_forward_counterexample`, `tree_corollary_backward_counterexample` | Partial / Formalization note |
| Theorem 3.11: $\lvert V\rvert > \lvert \mathrm{gen}(G)\rvert$ iff $k \ge 2$ | `two_le_edgeGeodesicDim_of_maxGeodesicGenNum_lt_card`, `vertex_vs_generator_forward_counterexample` | Partial / Formalization note |
| Corollary 3.12: $\Delta(G) \le 2\lvert \mathrm{gen}(G)\rvert$ | `degree_le_two_mul_maxGeodesicGenNum`, `maxDegree_le_two_mul_maxGeodesicGenNum` | Exact |
| Theorem 3.13: $G \square H$ | `isEdgeGeodetic_boxProd_add`, `geodesicGenNum_boxProd_add_le`, `isExactEdgeGeodetic_boxProd_add_of_*`, `maxGeodesicGenNum_boxProd_le_of_*`, `cartesian_product_*_counterexample` | Repaired / Formalization note |
| Theorem 3.14: $G \boxtimes H$ | `isExactEdgeGeodetic_strongProd_min`, `geodesicGenNum_strongProd_le`, `maxGeodesicGenNum_strongProd_le` | Exact |
| Theorem 3.15: $G \circ H$ $[2]$-edge geodetic | `isExactEdgeGeodetic_two_corona_iff`, `isExactEdgeGeodetic_two_corona_iff_card` | Exact |
| Corollary 3.16: $G \circ H$ generator bounds | `maxGeodesicGenNum_corona_lower_bound`, `maxGeodesicGenNum_corona_lower_bound_weak`, `maxGeodesicGenNum_corona_upper_bound`, `corona_*_upper_counterexample` | Generalized lower bounds & repaired upper bound / Formalization note |

## Building & Checking

```bash
lake build
lake exe runLinter --no-build
lake exe module-system Papers.arxiv_2408_05519
lake exe axioms --module Papers.arxiv_2408_05519
```
