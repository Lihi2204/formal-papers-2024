# Lower Bounds for the Minimum Spanning Tree Cycle Intersection Problem

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of Manuel Dubinsky, Kun-Mao Chao, César Massri, and Gabriel
Taubin, *Lower Bounds for the Minimum Spanning Tree Cycle Intersection Problem*
(`arXiv:2404.17428v1`).

All definitions, intermediate lemmas, and theorems are proved under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`) on Mathlib's `SimpleGraph` carrier inside
`namespace Papers.arxiv_2404_17428`. In particular, the cited star spanning tree optimality
theorem for graphs with a universal vertex (Theorem 7, `teo:universal_vertex`, Chen et al. 2022)
is proved unconditionally from first principles via leaf-deletion induction and a bond-degree
injection. The paper's open conjecture (Conjecture 17, `conj:mu_equidistributed`) is formulated
as an explicit `Prop` definition `NuRegularConjecture`, and Corollary 18 (`conj:lower_bound`)
together with the spanning-tree bound from the Conclusion are proved conditionally on
`NuRegularConjecture`. Empirical simulation remarks and Figure 1 (`main.tex:749-764`) are
computational observations rather than formal theorem statements.

## Source & Attribution

- **Title**: *Lower Bounds for the Minimum Spanning Tree Cycle Intersection Problem*
- **Author(s)**: Manuel Dubinsky, Kun-Mao Chao, César Massri, Gabriel Taubin
- **Copyright**: Copyright © 2024 Manuel Dubinsky, Kun-Mao Chao, César Massri, Gabriel Taubin (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2404.17428 (`arXiv:2404.17428v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Conditional Hypotheses

- **Explicit conjecture/preprint hypotheses (not kernel axioms):**
  - `Papers.arxiv_2404_17428.NuRegularConjecture` (`Papers/arxiv_2404_17428/Defs.lean`) — Conjecture 17 (`conj:mu_equidistributed`, `main.tex:682-687`). Passed as an explicit `Prop` hypothesis to `conjecturedLowerBound_le_intersectionNumber`, `conjecturedLowerBound_split_le_intersectionNumber`, and `conjecturedLowerBound_le_capGraph`.

## Module Structure

- `Papers/arxiv_2404_17428.lean`: Top-level package re-exporting all submodules.
- `Papers/arxiv_2404_17428/Defs.lean`: Core definitions (`cyclomaticNumber`, `treePath`,
  `treeCycleEdges`, `treeCyclesIntersect`, `intersectingCyclePairs`, `capGraph`,
  `IsMSTCISolution`, `intersectionNumber`, `bond`, `IsNonRedundantBondSet`, `graphLowerBound`,
  `conjecturedLowerBound`, `IsNuRegular`, `IsNuRegularCount`, `NuRegularConjecture`) and
  isomorphism-invariance API.
- `Papers/arxiv_2404_17428/Bonds.lean`: Fundamental bond lemmas (Lemmas 2, 3, 6, Corollary 4,
  bond overestimation inequality, and existence of non-redundant bond sets).
- `Papers/arxiv_2404_17428/UniversalVertex.lean`: Unconditional proof of star spanning tree
  optimality (Theorem 7, Corollary 8, Lemma 9) and the dense-graph universal-vertex remark.
- `Papers/arxiv_2404_17428/ConvexBound.lean`: Strict convexity of quadratic forms (Lemmas 10–11),
  strict convexity and unique global minimum of the reduced objective $\hat f$, Theorem 12
  (`teo:main`), and the regular-subgraph ratio Lemma 13 (`lemma:bound_regular_graph`).
- `Papers/arxiv_2404_17428/NuRegular.lean`: Degree-sum identity on $G - \{u\}$, equivalence of
  the two $\nu$-regular definitions (Definitions 14–15), existence of $\nu$-regular graphs,
  equidistribution minimality (Lemma 16), Corollary 18 (`conj:lower_bound`), the Conclusion
  bound, and concrete non-degenerate joint-hypothesis witnesses
  (`nonvacuity_regular_subgraph_K6`, `nonvacuity_nuRegular_fin5`).

## Source-to-Lean Correspondence

| Compiled source item (`main.tex`) | Lean declaration (`Papers.arxiv_2404_17428.*`) |
| :--- | :--- |
| Dense-graph remark (`main.tex:165`) | `exists_isUniversal_of_dense` |
| Definition 1: bond $b_e$ (`main.tex:238-245`) | `bond`, `deleteEdges_two_components`, `mem_bond_iff_mem_treePath_edges` |
| Lemma 2 (`lemma:bond_pairwise_intersect`, `main.tex:247-251`) | `bond_pairwise_intersect` |
| Lemma 3 (`lemma:cycle_edge_every_bond`, `main.tex:262-266`) | `cycle_edge_mem_bond_of_mem_treePath` |
| Corollary 4 (`coro:cycle_edge_2_bonds`, `main.tex:274-276`) | `two_le_card_bonds_of_cycle_edge` |
| Displayed overestimation (`main.tex:288-289`) | `capGraph_le_sum_bond_choose_two` |
| Definition 5: non-redundant bond set (`main.tex:294-305`) | `IsNonRedundantBondSet`, `exists_isNonRedundantBondSet` |
| Lemma 6 (`lemma:bound`, `main.tex:307-316`) | `sum_choose_two_le_intersectionNumber_and_cyclomaticNumber_eq`, `nonRedundantBondSet_bound` |
| Theorem 7 (`teo:universal_vertex`, `main.tex:335-341`) | `capGraph_starGraph_le` |
| Corollary 8 (`coro:star_solves_mstci`, `main.tex:343-346`) | `starGraph_isMSTCISolution` |
| Lemma 9 (`lemma:star_formula`, `main.tex:348-351`) | `intersectionNumber_eq_star_formula`, `capGraph_starGraph_eq_sum_choose_two` |
| Lemma 10 (`lemma:strictly_convex`, `main.tex:355-361`) | `quadratic_strictConvexOn_iff_posDef`, `quadratic_strictConvexOn_iff_forall_pos` |
| Lemma 11 (`lemma:matrix_is_strictly_convex`, `main.tex:363-374`) | `one_add_allOnes_posDef` |
| Theorem 12 (`teo:main`, `main.tex:385-458`) | `lowerBound_le_intersectionNumber` |
| Lemma 13 (`lemma:bound_regular_graph`, `main.tex:528-558`) | `lowerBound_ratio_regular_subgraph`, `lowerBound_ratio_regular_subgraph_eq` |
| Degree-sum identity (`main.tex:575`) | `sum_degrees_delete_universal_eq_two_mul_cyclomaticNumber` |
| Definitions 14–15: $\nu$-regular (`main.tex:583-601`) | `IsNuRegular`, `IsNuRegularCount`, `isNuRegular_iff_isNuRegularCount`, `exists_isNuRegular` |
| Lemma 16 (`lemma:mu_equidistributed`, `main.tex:609-662`) | `intersectionNumber_lt_of_isNuRegular_not_isNuRegular` |
| Conjecture 17 (`conj:mu_equidistributed`, `main.tex:682-687`) | `NuRegularConjecture` |
| Corollary 18 (`conj:lower_bound`, `main.tex:693-699`) | `conjecturedLowerBound_split_le_intersectionNumber`, `conjecturedLowerBound_le_intersectionNumber` |
| Conclusion bound (`main.tex:808-813`) | `conjecturedLowerBound_le_capGraph` |

## Formalization Notes

- **Nontrivial vertex count (`1 < Nat.card V`)**: Statements that divide by $n - 1$ or form the
  nonempty induced subgraph $G - \{u\}$ (`lowerBound_le_intersectionNumber`,
  `lowerBound_ratio_regular_subgraph`, `IsNuRegular`, `IsNuRegularCount`, and
  `conjecturedLowerBound_le_intersectionNumber`) explicitly require $n = |V| > 1$ to guard
  against division by zero and vacuous regularity of an empty subgraph at $n = 1$.
- **Matrix symmetry in Lemma 10 (`main.tex:355-361`)**: Following the cited reference
  (Boyd & Vandenberghe, §3.1.4), `quadratic_strictConvexOn_iff_posDef` assumes `Q.IsHermitian`
  (i.e. real symmetry), matching Mathlib's `Matrix.PosDef`. We also include the symmetry-free
  equivalence `quadratic_strictConvexOn_iff_forall_pos`.
- **Degree counting in Definition 15 (the second $\nu$-regular definition, `main.tex:591-597`)**:
  In `IsNuRegularCount`, the counts of vertices with degrees $q + 1$ and $q + 2$ are taken over
  $V \setminus \{u\}$ (matching Definition 14 at `main.tex:583-589`, whose two degree classes
  partition the $n - 1$ vertices of $V \setminus \{u\}$; the universal vertex $u$ itself can
  also have degree $q + 1$ or $q + 2$, as in $K_n$).
- **Exact ratio in Lemma 13 (`main.tex:528-558`)**: The stated inequality
  $\frac{1}{8} \le \frac{l_{n,m}}{\cap(G)} \le \frac{1}{4}$ holds for every graph with a
  universal vertex $u$ whose nonempty induced subgraph $G - \{u\}$ is $k$-regular with
  $k \ge 4$. Because each $v \in V \setminus \{u\}$ has degree $k + 1$ in $G$ (rather than $k$),
  the exact ratio established in `lowerBound_ratio_regular_subgraph_eq` is
  $\frac{k - 2}{4(k - 1)}$ (which lies in $[\frac{1}{6}, \frac{1}{4}) \subset [\frac{1}{8},
  \frac{1}{4}]$ for all $k \ge 4$, and attains $\frac{1}{8}$ at $k = 3$).
