# The Strong Vertex Span of Trees (`arXiv:2412.03266v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Mateja Grašič, Chris Mouron, and Andrej Taranenko, *"The strong vertex span of trees"* (`arXiv:2412.03266v2`, 2024-12-04).

All definitions, intermediate lemmas, main characterization theorems, linear-time algorithms, and counterexamples are formalized in `namespace Papers.arxiv_2412_03266` under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry` placeholders and zero extra axioms.

## Formalization Notes

The notes below record a minor omitted boundary hypothesis in Lemma 2.4 of Mateja Grašič, Chris Mouron, and Andrej Taranenko, *"The strong vertex span of trees"* (`arXiv:2412.03266v2`, 2024-12-04).

### 1. Lemma 2.4 (`\label{switch}`, `main.tex:128-135`): Missing Hypothesis $B(j) \ne A(i)$

#### Statement in `main.tex:128-135`

> Let $T$ be a tree and $A : P \longrightarrow T$ and $B : P \longrightarrow T$ weak homomorphisms with $d(A(t), B(t)) \ge 2$ for all $t \in V(P)$. If there exist $i, j \in V(P)$, where $i < j$, such that
> 1. For all $i \le t < j$, $B(t)$ is not in the path between $A(i)$ and $A(t)$,
> 2. $B(j)$ is in the path between $A(i)$ and $A(j)$,
>
> then $B$ switches with $A$ at the vertex $B(j)$.

#### Note

In Definition 2.1 (`\label{def:switch}`, `main.tex:113-115`), "$B$ switches with $A$ at vertex $v = B(j)$" requires $A(i)$ to belong to a connected component $C_\alpha(v)$ of $T - \{v\}$, which implicitly requires $A(i) \ne v = B(j)$.

When $i = 1$ (the first vertex of $P$), condition (1) at $t = i$ requires only $B(i) \ne A(i)$ (which already holds from $d(A(i), B(i)) \ge 2$). If $B$ later moves onto $A(i)$ at some $j > i$ (while $A$ moves away so that $d(A(j), B(j)) \ge 2$), then $B(j) = A(i)$ lies at the endpoint of the path between $A(i)$ and $A(j)$, satisfying condition (2), even though $A(i) = B(j) \notin V(T - \{B(j)\})$ and $B$ does not switch with $A$ at $B(j)$.

#### Formalized Repair and Compiling Counterexamples

- **Amended statement (`Papers/arxiv_2412_03266/Defs.lean`)**: `exists_switchesWithComponents_of_path_crossing` and `switchesWithAt_of_path_crossing` add the hypothesis `B j ≠ A i`, under which the proof in `main.tex:137-177` holds verbatim.
- **Counterexample on $P_5$ (`Papers/arxiv_2412_03266/Defs.lean`)**: `not_switchesWithAt_pathGraph_five_counterexample` constructs weak homomorphisms $A, B : P_3 \to P_5$ (`A = ![2, 3, 4]`, `B = ![0, 1, 2]`) with $d(A(t), B(t)) \ge 2$ for all $t$, satisfying conditions (1) and (2) at $(i, j) = (0, 2)$ with $B(2) = A(0) = 2$, while `¬ SwitchesWithAt (SimpleGraph.pathGraph 5) A B (B 2)`.
- **Surjective counterexample on $BT_3$ (`Papers/arxiv_2412_03266/TreeSpan.lean`)**: `not_switchesWithAt_perfectBinaryTree_three_surjective_counterexample` constructs surjective weak homomorphisms $A, B : P_n \to BT_3$ into the height-3 perfect binary tree (which has $\sigma_V^\boxtimes(BT_3) = 2$) with $d(A(t), B(t)) \ge 2$ for all $t$, satisfying conditions (1) and (2) at $(i, j) = (0, 3)$ with $B(3) = A(0) = \mathrm{root}$, while `¬ SwitchesWithAt (SimpleGraph.perfectBinaryTree 3) A B (B j)`.

#### Impact on Theorem 2.6

Theorem 2.6 (`strongVertexSpan_le_triodSize` in `Papers/arxiv_2412_03266/TreeSpan.lean`) holds unconditionally as stated. In its proof, reindexing the initial walk so that $A(0)$ is a leaf of $T$ ensures that at the first crossing index $\hat{t}$, $B(\hat{t})$ cannot equal $A(0)$ (since $B(\hat{t})$ lies on the path between $A(0)$ and $A(\hat{t})$ and $d(A(\hat{t}), B(\hat{t})) \ge 2$), so $B(\hat{t}) \ne A(0)$ holds automatically and the amended Lemma 2.4 applies directly.

## Source & Attribution

- **Title**: *The strong vertex span of trees*
- **Author(s)**: Mateja Grašič, Chris Mouron, Andrej Taranenko
- **Copyright**: Copyright © 2024 Mateja Grašič, Chris Mouron, Andrej Taranenko (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2412.03266 (`arXiv:2412.03266v2`); arXiv math.CO (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Structure

- [`Papers/arxiv_2412_03266.lean`](Papers/arxiv_2412_03266/): Public umbrella re-exporting all four sub-modules.
- [`Papers/arxiv_2412_03266/Defs.lean`](Papers/arxiv_2412_03266/Defs.lean): Weak homomorphisms, path-graph characterizations, deleted components $T - \{v\}$, borders, closures, reaches, switching walks, Lemma 2.3, amended Lemma 2.4 (`B j ≠ A i`) with a counterexample on `pathGraph 5`, and sorted component reaches / triod size $\eta(v), \mathfrak{H}(T)$.
- [`Papers/arxiv_2412_03266/TreeSpan.lean`](Papers/arxiv_2412_03266/TreeSpan.lean): Upper bound $\sigma_V^\boxtimes(T) \le \mathfrak{H}(T)$ (Theorem 2.6), lower bound $\sigma_V^\boxtimes(T) \ge \mathfrak{H}(T)$ (Proposition 2.7), exact tree span formula (Corollary 2.8), strong edge span $\sigma_E^\boxtimes(T)$ and equality $\sigma_E^\boxtimes(T) = \sigma_V^\boxtimes(T)$ on trees (Definition 2.9, Corollary 2.10), exact computations on perfect binary trees $BT_{h+2}$, and a surjective counterexample to unguarded Lemma 2.4 on $BT_3$.
- [`Papers/arxiv_2412_03266/RootedCenter.lean`](Papers/arxiv_2412_03266/RootedCenter.lean): Rooted subtree heights, Jordan's center theorems, path alignment of maximum triod-size vertices (Lemma 3.1), eccentricity realization in $C_1(v)$ (Lemma 3.2), parent-component dominance when rooted at a central vertex (Lemma 3.3), and equality of rooted subtree height with $\mathfrak{R}(C_2(v))$ / $\mathfrak{R}(C_1(c))$ (Lemma 3.4).
- [`Papers/arxiv_2412_03266/Algorithm.lean`](Papers/arxiv_2412_03266/Algorithm.lean): Linear-time DFS algorithm `algHeight` (Algorithm 1, Theorem 3.5) and linear-time strong vertex span algorithm `algStrongVertexSpan` (Algorithm 2, Theorem 3.6) with explicit step bounds and executable witnesses.
- `## Formalization Notes`: Documentation and counterexamples for the missing `B(j) ≠ A(i)` guard in Lemma 2.4.

## Paper-to-Lean Correspondence

| Paper reference (`main.tex`, `arXiv:2412.03266v2`) | Lean declaration(s) in `Papers.arxiv_2412_03266` | File |
|:--- |:--- |:--- |
| Sec. 1: Weak & surjective weak homomorphisms, $m_G(f, g) \le \rad(H)$ | `IsWeakHom`, `IsSurjectiveWeakHom`, `pairDistMin_le_toNat_radius` | `Defs.lean` |
| Definition 1.1: $\sigma_V^\boxtimes(H)$ | `SimpleGraph.strongVertexSpan`, `strongVertexSpan_eq_sSup_pathGraph_weakHom`, `exists_pathGraph_surjectiveWeakHom_eq_strongVertexSpan` | `Defs.lean` |
| Sec. 1: Components $C(v)$ of $G - \{v\}$, $\bor(C(v))$, $\overline{C(v)}$, $\mathfrak{R}(C(v))$ | `DeletedComponent`, `DeletedComponent.verts`, `DeletedComponent.border`, `DeletedComponent.closure`, `DeletedComponent.reach`, `treeNeighborEquivDeletedComponent` | `Defs.lean` |
| Definition 2.1 & Remark 2.2: $B$ switches with $A$ at $v$ | `SwitchesWithComponents`, `SwitchesWithAt`, `exists_switchesWithAt_not_symm` | `Defs.lean` |
| Lemma 2.3: $m_P(A, B) \le \min\{\mathfrak{R}(C_\beta(v)), \mathfrak{R}(C_\gamma(v))\}$ | `pairDistMin_le_min_reach_of_switchesWithComponents` | `Defs.lean` |
| Lemma 2.4: Path-crossing implies switching (with $B(j) \ne A(i)$) | `exists_switchesWithComponents_of_path_crossing`, `switchesWithAt_of_path_crossing`, `not_switchesWithAt_pathGraph_five_counterexample`, `not_switchesWithAt_perfectBinaryTree_three_surjective_counterexample` | `Defs.lean`, `TreeSpan.lean` |
| Definition 2.5: Triod size $\eta(v)$ and $\mathfrak{H}(T)$ | `sortedCompReaches`, `nthCompReach`, `triodSizeVertex`, `triodSize`, `triodSize_eq_zero_iff_isPathGraph` | `Defs.lean` |
| Theorem 2.6: $\sigma_V^\boxtimes(T) \ge 2 \implies \sigma_V^\boxtimes(T) \le \mathfrak{H}(T)$ | `strongVertexSpan_le_triodSize` | `TreeSpan.lean` |
| Proposition 2.7: $\sigma_V^\boxtimes(T) \ge \mathfrak{H}(T)$ | `triodSize_le_strongVertexSpan` | `TreeSpan.lean` |
| Corollary 2.8: Exact formula for $\sigma_V^\boxtimes(T)$ | `strongVertexSpan_eq_zero_of_subsingleton`, `strongVertexSpan_eq_one_of_isPathGraph`, `strongVertexSpan_eq_triodSize_of_not_isPathGraph`, `strongVertexSpan_eq_of_isTree` | `TreeSpan.lean` |
| Definition 2.9: Edge-surjective weak hom. & $\sigma_E^\boxtimes(H)$ | `IsEdgeSurjectiveWeakHom`, `strongEdgeSpan` | `TreeSpan.lean` |
| Corollary 2.10: $\sigma_E^\boxtimes(T) = \sigma_V^\boxtimes(T)$ for every tree $T$ | `isEdgeSurjectiveWeakHom_of_isTree`, `strongEdgeSpan_eq_strongVertexSpan_of_isTree`, `strongEdgeSpan_eq_of_isTree` | `TreeSpan.lean` |
| Sec. 3: Rooted subtree height & tree center ($\lvert\cen(T)\rvert \in \{1, 2\}$, adjacent) | `subtreeHeight`, `toNat_radius_eq_diam_add_one_div_two`, `ncard_center_eq_one_or_two`, `exists_adj_of_ncard_center_eq_two` | `RootedCenter.lean` |
| Lemma 3.1: $\{v \mid \eta(v) = \mathfrak{H}(T)\}$ lies on a path | `exists_isPath_triodMaxSet` | `RootedCenter.lean` |
| Lemma 3.2: $\mathfrak{R}(C_1(v)) = \mathrm{ecc}(v)$ | `nthCompReach_one_eq_toNat_eccent`, `exists_deletedComp_reach_eq_toNat_eccent` | `RootedCenter.lean` |
| Lemma 3.3: For $v \ne c \in \cen(T)$, $C_1(v)$ contains parent of $v$ | `reach_lt_toNat_radius_of_ne_parentDeletedComp`, `reach_parentDeletedComp_eq_nthCompReach_one`, `reach_eq_nthCompReach_one_iff_eq_parentDeletedComp` | `RootedCenter.lean` |
| Lemma 3.4: Subtree height equals $\mathfrak{R}(C_2(v))$ (or $\mathfrak{R}(C_1(c))$) | `subtreeHeight_eq_nthCompReach`, `subtreeHeight_eq_nthCompReach_two_of_ne`, `subtreeHeight_center_eq_nthCompReach_one` | `RootedCenter.lean` |
| Algorithm 1 & Theorem 3.5 | `topThreeInsert`, `DfsHeightState`, `algHeightAux`, `algHeight`, `algHeight_vertex_spec`, `algHeight_spec`, `algHeight_steps_le` | `Algorithm.lean` |
| Algorithm 2 & Theorem 3.6 | `isPathAdjList`, `isPathAdjList_spec`, `findTreeCenterAndRadius`, `findTreeCenterAndRadius_spec`, `algStrongVertexSpan`, `algStrongVertexSpan_spec` | `Algorithm.lean` |
