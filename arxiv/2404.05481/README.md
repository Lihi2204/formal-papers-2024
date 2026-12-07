# General Position Sets, Colinear Sets, and Sierpiński Product Graphs (`arXiv:2404.05481`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

The notes below record verified statement and proof discrepancies observed while formalizing Jing Tian and Sandi Klavžar, *General position sets, colinear sets, and Sierpiński product graphs* (`arXiv:2404.05481`; *Ann. Combin.* 29 (2025), 837–852). Each entry cites the exact source location, states the discrepancy, points to a compiling counterexample on canonical `SimpleGraph` carriers in `namespace Papers.arxiv_2404_05481`, and identifies the verified theorem.

### 1. Proposition 3.3 (Section 3) — Pendant Bridges in Block Graphs

- **Source text** (Section 3, Proposition 3.3 and its proof): The first sentence assumes that $e = u_1 u_2$ is a bridge of a connected graph $G$ with $\deg_G(u_1) \ge 2$ and $\deg_G(u_2) \ge 2$, and concludes $\mathrm{gp}(G) \ge \xi_{G_1}(u_1) + \xi_{G_2}(u_2)$. The second sentence states: *"Moreover, the equality holds in block graphs containing at least one bridge"*, and the proof lets $e = u_1 u_2$ be *"an arbitrary bridge of $G$"*, claiming that $S_i = S \cap V(G_i)$ is a $u_i$-colinear set of $G_i$ for the set $S$ of simplicial vertices of $G$.
- **Note**: While the lower bound $\mathrm{gp}(G) \ge \xi_{G_1}(u_1) + \xi_{G_2}(u_2)$ holds for every bridge of any finite connected graph without degree assumptions, the block-graph equality fails at any pendant bridge ($\deg_G(u_1) = 1$ or $\deg_G(u_2) = 1$). When $\deg_G(u_1) = 1$, $u_1$ is itself a simplicial vertex of $G$ and the sole vertex of $G_1$, so $u_1 \in S_1$ prevents $S_1$ from being $u_1$-colinear in $G_1$, and $\xi_{G_1}(u_1) = 0$. In particular, $P_3$ is a connected block graph with bridges in which no bridge satisfies the equality, and $P_4$ has both a pendant bridge where equality fails and an internal bridge where equality holds.
- **Compiling counterexamples**:
  - `Papers.arxiv_2404_05481.pathGraph_three_generalPositionNumber_ne_colinearNum_add_of_pendant_bridge` (`ColinearSets.lean`): on `pathGraph 3`, $\mathrm{gp}(P_3) = 2 \ne \xi_{G_1}(0) + \xi_{G_2}(1)$ for the pendant bridge $s(0, 1)$.
  - `Papers.arxiv_2404_05481.pathGraph_four_pendant_and_internal_bridge_witness` (`ErrataWitnesses.lean`): on `pathGraph 4`, the pendant bridge $s(0, 1)$ ($\deg 0 = 1$) gives $2 \ne 0 + 1$, whereas the internal bridge $s(1, 2)$ ($\deg 1 \ge 2$, $\deg 2 \ge 2$) attains equality $2 = 1 + 1$.
- **Amended formalization**: `connected_generalPositionNumber_ge_colinearNum_add_of_isBridge` proves the unconditional lower bound for every bridge, and `isBlockGraph_generalPositionNumber_eq_colinearNum_add_of_isBridge` proves equality in finite connected block graphs under the explicit hypotheses `2 ≤ G.degree u₁` and `2 ≤ G.degree u₂`.

### 2. Theorem 4.2 Proof (Section 4) — Choice of $f$ and Application of Lemma 4.1

- **Source text** (Section 4, proof of Theorem 4.2): In proving that $\mathrm{gp}_{\mathrm{S}}(G, H) = n(G)\mathrm{gp}(H)$ implies $\xi(H) = \mathrm{gp}(H)$, the proof begins *"Consider an arbitrary function $f \in H^G$. Using once more the convexity of the subgraph $gH$, there exists a gp-set $X$ of $G \otimes_f H$, such that $|V(gH) \cap X| = \mathrm{gp}(H)$ for each $g \in V(G)$."* It then fixes $gH$ and an edge $gg' \in E(G)$ and applies Lemma 4.1 to deduce $(g, f(g')) \notin X$ and $\xi_{gH}((g, f(g'))) = \mathrm{gp}(H)$.
- **Note**: Two proof steps do not hold as written:
  1. An arbitrary linking function $f \in H^G$ need not attain $\mathrm{gp}_{\mathrm{S}}(G, H)$: for $G = K_2$ and $H = P_5$, $\mathrm{gp}_{\mathrm{S}}(K_2, P_5) = 2 \cdot \mathrm{gp}(P_5) = 4$, yet for the constant map $f \equiv 0$ we have $\mathrm{gp}(K_2 \otimes_f P_5) = 2 < 4$. One must choose a linking function $f$ attaining $\mathrm{gp}_{\mathrm{S}}(G, H)$.
  2. Even for an optimal linking function $f$ and a general position set $X$ meeting every fiber $gH$ in $\mathrm{gp}(H)$ vertices, Lemma 4.1 applies to $K_2 \otimes_f H$ (where every cross-fiber walk uses the unique connecting edge), not to an arbitrary edge $gg' \in E(G)$ in a general graph $G$: shortest paths from $gH$ to $g'H$ can bypass the connecting edge $(g, f(g'))(g', f(g))$ via a third fiber. On $K_3 \otimes_f P_5$ with $f = (1, 1, 3)$, $X = \{(0, 2), (0, 4), (1, 2), (1, 4), (2, 0), (2, 2)\}$ is a general position set of size $6 = 3 \cdot \mathrm{gp}(P_5)$, yet the $0$-fiber slice $\{2, 4\}$ is not $f(1)$-colinear in $P_5$ since $2 \in I_{P_5}[4, 1]$.
- **Compiling counterexamples** (`ErrataWitnesses.lean`):
  - `Papers.arxiv_2404_05481.sierpinskiProduct_top_fin_two_pathGraph_five_const_generalPositionNumber_witness` (arbitrary $f \equiv 0$ on $K_2 \otimes_f P_5$).
  - `Papers.arxiv_2404_05481.sierpinskiProduct_top_fin_three_pathGraph_five_noncolinear_witness` (optimal $f = (1, 1, 3)$ on $K_3 \otimes_f P_5$ with a non-colinear fiber slice).
- **Verified theorem**: Theorem 4.2 itself holds as stated (`connected_sierpinskiGpNum_eq_card_mul_iff` in `SierpinskiGeneralPosition.lean`). Choosing an optimal $f$, fixing any $g' \in V(G)$ and $y_0 \in X_{g'}$, and picking $g^* \in N_G(g')$ maximizing $\Phi(k) = d_H(f(k), f(g')) - d_H(f(k), y_0)$ guarantees that every shortest path from $(g^*, h)$ to $(g', y_0)$ achieves distance $d_H(h, f(g')) + 1 + d_H(f(g^*), y_0)$, forcing $X_{g^*}$ to be $f(g')$-colinear of size $\mathrm{gp}(H)$.

### 3. Theorem 5.1 Proof (Section 5) — Length-2 Shortest-Path Claim and $n = 2$

- **Source text** (Section 5, proof of Theorem 5.1): Assuming $S$ is a general position set of $K_m \otimes_{f'} K_n$ containing an entire fiber $V(i K_n)$ and an external vertex $(i', x_j) \in S$ ($i \ne i'$), the proof sets $f'(i') = x_p$, takes any $q \in [n]$ with $q \ne p$, and claims that $(i, x_q)$, $(i, x_p)$, and $(i', x_j)$ lie on a common shortest path of length $2$.
- **Note**:
  1. When $x_j \ne f'(i)$, the path $(i, x_q) - (i, x_p) - (i', f'(i)) - (i', x_j)$ has length $3$ rather than $2$ (for instance, in $K_2 \otimes_f K_3$ with $f \equiv 0$, $d((0, 2), (1, 1)) = 3 \ne 2$).
  2. Merely choosing $q \ne p$ does not prevent a length-$2$ shortcut between $(i, x_q)$ and $(i', x_j)$ through a third fiber $k \notin \{i, i'\}$ when $x_q = x_j = f'(k)$ and $f'(i) = f'(i')$. In $K_3 \otimes_f K_3$ with $f = (0, 0, 1)$, the vertices $(0, 1)$, $(0, 0)$, and $(1, 1)$ have pairwise distances $1, 2, 2$ and lie on no common shortest walk. For $n \ge 3$, one should choose $x_q \notin \{f'(i'), x_j\}$.
  3. When $n = 2$, no such third vertex $x_q$ exists, and in fact a general position set can contain a full fiber together with an external vertex: in $K_3 \otimes_f K_2$ with $f = (0, 0, 1)$, $S = \{(0, 0), (0, 1), (1, 1)\}$ is a general position set containing all of $0 K_2$ and $(1, 1)$. Thus the $n = 2$ case requires using the global cardinality assumption $|S| \ge m + 1$.
- **Compiling counterexamples** (`ErrataWitnesses.lean`):
  - `Papers.arxiv_2404_05481.sierpinskiProduct_top_fin_two_top_fin_three_dist_witness` (distance $3 \ne 2$ in $K_2 \otimes_f K_3$).
  - `Papers.arxiv_2404_05481.sierpinskiProduct_top_fin_three_noncollinear_triple_witness` (non-collinear triple in $K_3 \otimes_f K_3$).
  - `Papers.arxiv_2404_05481.sierpinskiProduct_top_fin_three_fin_two_gpSet_witness` (full fiber plus external vertex in $K_3 \otimes_f K_2$).
- **Verified theorem**: Theorem 5.1 itself holds as stated (`sierpinskiGpNum_completeGraph` in `CompleteGraphs.lean`), handled separately for $n = 2$ (using $|X| \ge m + 1$) and $n \ge 3$ (choosing $q \notin \{f'(i'), x_j\}$).

### 4. Theorem 5.3 Proof (Section 5) — Index Domain in the Fiber-Exclusion Claim

- **Source text** (Section 5, proof of Theorem 5.3): For $G = K_m \otimes_f K_n$ with $f(i) = x_i$ and a maximum general position set $R$ with $|V(1 K_n) \cap R| \ge 2$, the proof claims: *"if $(1, x_j) \in V(1 K_n) \cap R$, then $V(j K_n) \cap R = \emptyset$, $j \in [m]$. Indeed, since $|V(1 K_n) \cap R| \ge 2$, there exists a vertex $(1, x_{j'}) \in R$, where $j' \ne j$ and $j' \in [m]$."* It then forms the four-vertex shortest path $(1, x_{j'}), (1, x_j), (j, x_1), (j, x_p)$.
- **Note**: The index $j = 1$ must be excluded from the claim (since $V(1 K_n) \cap R$ is nonempty by assumption), $j'$ need only lie in $[n] \setminus \{j\}$ rather than $[m]$, and when $p = 1$ the shortest path is the three-vertex path $(1, x_{j'}), (1, x_j), (j, x_1)$ of length $2$. In $K_2 \otimes_f K_3$ ($m = 2$, $n = 3 \ge 2m - 2$) with $f(i) = i$, $R = \{(0, 0), (0, 2), (1, 1), (1, 2)\}$ is a maximum general position set containing $(0, f(0))$ while meeting fiber $0$ in two vertices (and the other vertex $(0, 2)$ in fiber $0$ has second coordinate outside $\{0, 1\}$).
- **Compiling counterexample** (`ErrataWitnesses.lean`):
  - `Papers.arxiv_2404_05481.sierpinskiProduct_top_fin_two_top_fin_three_diag_gpSet_witness`.
- **Verified theorem**: Restricting the claim to $j \in [m] \setminus \{1\}$ (which is all that the subsequent counting inequality uses) and $j' \in [n] \setminus \{j\}$ proves Theorem 5.3 as stated (`lowerSierpinskiGpNum_completeGraph` in `CompleteGraphs.lean`).

## Source & Attribution

- **Title**: *General position sets, colinear sets, and Sierpiński product graphs*
- **Author(s)**: Jing Tian, Sandi Klavžar
- **Copyright**: Copyright © 2024 Jing Tian, Sandi Klavžar (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2404.05481 (`arXiv:2404.05481v2`); DOI: https://doi.org/10.1007/s00026-024-00732-z; *Ann. Combin.* 29 (2025), 837–852.
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode).
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This directory formalizes the mathematical results of Jing Tian and Sandi Klavžar, *General position sets, colinear sets, and Sierpiński product graphs* (`arXiv:2404.05481`; *Ann. Combin.* 29 (2025), 837–852).

- **Axioms**: Every declaration is proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero additional axioms.
- **Scope**: Every formal theorem, proposition, lemma, and corollary in Sections 2–5 is formalized on canonical `SimpleGraph` carriers. The four cited background results recalled in Section 2 are proved in shared `PaperLib` modules (`PaperLib.Combinatorics.GeneralPosition.Basic`, `PaperLib.Combinatorics.GeneralPosition.IsometricCover`, `PaperLib.Combinatorics.GeneralPosition.ComponentPartition`, and `PaperLib.Combinatorics.SimpleGraph.SierpinskiProduct`), while all definitions and theorems introduced by the paper live inside `namespace Papers.arxiv_2404_05481` and are exported by `Papers/arxiv_2404_05481.lean`. Informal illustrative prose examples (such as $K_{n,n}$, the Petersen graph, cycle chains $C_{2k}^\ell$, and the non-block graphs $H, H'$) and the open problems in Section 6 are not formalized as standalone theorems.
- **Statement and proof notes**: Proposition 3.3's block-graph bridge equality requires retaining the degree condition $\deg_G(u_1), \deg_G(u_2) \ge 2$ on the bridge (which fails at pendant bridges such as $s(0, 1)$ in $P_3$ and $P_4$), and the proofs of Theorems 4.2, 5.1, and 5.3 require local repairs while their statements hold as given. See `## Formalization Notes` for exact citations and compiling counterexamples.

## Shared Mathematical Foundations

The cited preliminary results from Section 2 are formalized on `SimpleGraph V` in:

- `PaperLib.Combinatorics.GeneralPosition.IsometricCover` (extending `SimpleGraph.IsGeneralPositionSet`, `SimpleGraph.generalPositionNumber`, and `SimpleGraph.IsBlockGraph.generalPositionNumber_eq_simplicialNumber` from `PaperLib.Combinatorics.GeneralPosition.Basic`, together with `SimpleGraph.Subgraph.IsConvex` and `SimpleGraph.IsBlockGraph` from `PaperLib.Combinatorics.TotalMutualVisibility.Convexity`):
  - Isometric covers (`SimpleGraph.Subgraph.IsIsometricCover`), subgraph transport along convex subgraphs and distance-preserving subgraphs, and Theorem 2.1 (Isometric Cover Lemma): `SimpleGraph.Subgraph.IsIsometricCover.generalPositionNumber_le_sum`.
  - Theorem 2.2 (block-graph formula): `SimpleGraph.IsBlockGraph.generalPositionNumber_eq_ncard_isSimplicial` and `SimpleGraph.IsBlockGraph.generalPositionNumber_eq_card_isSimplicial` (bridging `SimpleGraph.IsBlockGraph.generalPositionNumber_eq_simplicialNumber`), plus tree specialization `SimpleGraph.IsTree.generalPositionNumber_eq_card_leaves`.
- `PaperLib.Combinatorics.GeneralPosition.ComponentPartition`:
  - Distance-constant partitions (`SimpleGraph.IsDistanceConstant`), in-transitive partitions (`SimpleGraph.IsIntransitivePartition`), and induced-component partitions (`SimpleGraph.induceComponentSets`).
  - Theorem 2.3 (partition characterization): `SimpleGraph.isGeneralPositionSet_iff_induceComponentSets` and `SimpleGraph.Connected.isGeneralPositionSet_iff_components`.
- `PaperLib.Combinatorics.SimpleGraph.SierpinskiProduct`:
  - Sierpiński product graphs (`SimpleGraph.sierpinskiProduct`), fiber subgraphs (`SimpleGraph.sierpinskiFiber`), connecting-edge parity bounds, and exact cross-fiber distances for $K_2 \otimes_f H$.
  - Theorem 2.4 (fiber convexity): `SimpleGraph.sierpinskiFiber_isConvex`.
- `PaperLib.Combinatorics.TopologicalIndex.VertexFunction`:
  - Degree-count invariant `SimpleGraph.degreeCount` ($v_k(G)$) and basic API.
- `PaperLib.Combinatorics.VertexSpan.BridgeMetric`:
  - Bridge reachability sets (`SimpleGraph.bridgeReachSet`), component isometry, and additive distance decomposition across a bridge.

## Section-to-Module Mapping

All paper declarations live in `namespace Papers.arxiv_2404_05481` (with canonical Section 2 background carriers imported from `PaperLib`):

| Paper section / result | Module | Key Lean declaration(s) |
|:--- |:--- |:--- |
| Section 2: $\mathrm{gp}_{\mathrm{S}}(G, H)$, $\underline{\mathrm{gp}}_{\mathrm{S}}(G, H)$ | `SierpinskiGeneralPosition.lean` | `sierpinskiGpNum`, `lowerSierpinskiGpNum` |
| Section 2: $v_k(G)$ | `CompleteGraphs.lean` (reusing `PaperLib.Combinatorics.TopologicalIndex.VertexFunction`) | `SimpleGraph.degreeCount` |
| Section 3: $u$-colinear sets, $\xi_G(u)$, $\xi^-(G)$, $\xi(G)$ | `ColinearSets.lean` | `IsColinearSet`, `colinearNum`, `minColinearNum`, `maxColinearNum` |
| Proposition 3.1: colinear numbers of trees | `ColinearSets.lean` | `isTree_colinearNum_eq_of_mem_leaves`, `isTree_colinearNum_eq_of_notMem_leaves`, `isTree_colinearNum_eq`, `isTree_minColinearNum_eq`, `isTree_maxColinearNum_eq` |
| Theorem 3.2: $\xi^-(G) \le \xi_G(u) \le \xi(G) \le \mathrm{gp}(G) \le 2\xi^-(G)$ | `ColinearSets.lean` | `connected_generalPositionNumber_le_two_mul_minColinearNum`, `connected_colinearNum_ineq_chain` |
| Proposition 3.3: bridge lower bound & block-graph equality | `ColinearSets.lean` | `connected_generalPositionNumber_ge_colinearNum_add_of_isBridge`, `isBlockGraph_generalPositionNumber_eq_colinearNum_add_of_isBridge`, `pathGraph_three_generalPositionNumber_ne_colinearNum_add_of_pendant_bridge` |
| Lemma 4.1: cross-fiber exclusion in $K_2 \otimes_f H$ | `SierpinskiGeneralPosition.lean` | `isGeneralPositionSet_sierpinskiProduct_top_fin_two_disjoint`, `isGeneralPositionSet_sierpinskiProduct_top_fin_two_disjoint_zero_one` |
| Theorem 4.2: general bounds & $\mathrm{gp}_{\mathrm{S}}(G, H) = n(G)\mathrm{gp}(H) \iff \mathrm{gp}(H) = \xi(H)$ | `SierpinskiGeneralPosition.lean` | `connected_sierpinskiGpNum_bounds`, `connected_sierpinskiGpNum_eq_card_mul_iff` |
| Corollary 4.3: $\mathrm{gp}_{\mathrm{S}}(G, T) = n(G)\ell(T)$ | `SierpinskiGeneralPosition.lean` | `isTree_sierpinskiGpNum_eq` |
| Theorem 4.4: $\underline{\mathrm{gp}}_{\mathrm{S}}(K_2, H) = 2\xi^-(H)$ and $\mathrm{gp}_{\mathrm{S}}(K_2, H) = 2\xi(H)$ | `SierpinskiGeneralPosition.lean` | `connected_lowerSierpinskiGpNum_top_fin_two`, `connected_sierpinskiGpNum_top_fin_two` |
| Theorem 5.1: $\mathrm{gp}_{\mathrm{S}}(K_m, K_n) = m(n - 1)$ | `CompleteGraphs.lean` | `sierpinskiGpNum_completeGraph` |
| Lemma 5.2: lower bounds for $K_m \otimes_f K_n$ | `CompleteGraphs.lean` | `generalPositionNumber_sierpinskiProduct_top_ge_degreeCount`, `lowerSierpinskiGpNum_top_ge_mul_of_le`, `generalPositionNumber_sierpinskiProduct_top_ge_max`, `lowerSierpinskiGpNum_top_ge_max_of_ge` |
| Theorem 5.3: $\underline{\mathrm{gp}}_{\mathrm{S}}(K_m, K_n) = m(n - m + 1)$ for $n \ge 2m - 2$ | `CompleteGraphs.lean` | `lowerSierpinskiGpNum_completeGraph` |
| Proposition 5.4: $\underline{\mathrm{gp}}_{\mathrm{S}}(K_6, K_9) = 25$ | `CompleteGraphs.lean` | `generalPositionNumber_sierpinskiProduct_top_fin_six_nine_injective`, `generalPositionNumber_sierpinskiProduct_top_fin_six_nine_not_injective`, `lowerSierpinskiGpNum_top_fin_six_nine` |
| Statement and proof discrepancy witnesses | `ErrataWitnesses.lean` | 7 compiling witnesses (see `## Formalization Notes`) |
