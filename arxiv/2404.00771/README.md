# Metric Dimensions of Generalized Sierpiński Graphs over Squares

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

- **Authors**: S. Prabhu, T. Jenifer Janany, and Sandi Klavžar
- **Publication**: *Applied Mathematics and Computation* **505** (2025), Paper 129528, 10 pp. (`DOI: 10.1016/j.amc.2025.129528`)
- **e-Print**: `arXiv:2404.00771v1` (`gsemd15arXiv.tex`)

## Formalization Notes

The notes below record three minor statement and proof-step discrepancies encountered while formalizing
S. Prabhu, T. Jenifer Janany, and Sandi Klavžar, *Metric Dimensions of Generalized Sierpiński
Graphs over Squares* (`arXiv:2404.00771v1`, `gsemd15arXiv.tex`). None
of these affect the main result of the paper (Theorem 4.1), which holds verbatim as
stated for all $r \ge 2$.

---

### 1. Order Condition $|V(G)| \ge 3$ in Lemma 3.3 and Proposition 3.4

- **Source location**: `gsemd15arXiv.tex` (`arXiv:2404.00771v1`),
  Section 3, Lemma 3.3 (lines 203–209) and Proposition 3.4 (lines 213–226).
- **Note**: Lemma 3.3 states that for any edge metric basis $S \subset V(G)$ of a connected
  graph $G$ and any twins $u, v$, one has $|S \cap \{u, v\}| \ge 1$, arguing in the proof that
  $u$ and $v$ have a common neighbor $x$ so that the distinct edges $ux$ and $vx$ lie at equal
  distance from every vertex outside $\{u, v\}$. Proposition 3.4 deduces from this that
  $\dim_E(G) \ge |\mathcal{T}| - k$ and $\dim'_E(G) \ge |\mathcal{T}|$ on every connected graph $G$.
  When $|V(G)| = 2$, the unique connected graph is $K_2$, whose two vertices $0$ and $1$ are
  adjacent twins ($N_{K_2}[0] = \{0, 1\} = N_{K_2}[1]$) with no third vertex $x \notin \{0, 1\}$ to
  serve as a common neighbor. Because $K_2$ has only a single edge, the empty set $S = \emptyset
  \subset V(K_2)$ vacuously distinguishes all pairs of distinct edges, so $\dim_E(K_2) =
  \dim'_E(K_2) = 0$, whereas $|\mathcal{T}| = 2$ and $k = 1$ give $|\mathcal{T}| - k = 1 > 0$ and
  $|\mathcal{T}| = 2 > 0$.
- **Lean counterexamples**:
  - `Papers.arxiv_2404_00771.completeGraph_fin_two_edgeMetricBasis_counterexample`
    (`Papers/arxiv_2404_00771/TwinDimensions.lean`): certifies on `completeGraph (Fin 2)` that the
    graph is connected, `0` and `1` are twins, `∅ ⊂ Set.univ` is an edge metric basis, and
    `(∅ ∩ {0, 1}).ncard = 0`.
  - `Papers.arxiv_2404_00771.completeGraph_fin_two_edgeMetricDim_twin_counterexample`
    (`Papers/arxiv_2404_00771/TwinDimensions.lean`): certifies on `completeGraph (Fin 2)` that
    `twinVertices.ncard = 2`, `twinSets.ncard = 1`, `edgeMetricDim < twinVertices.ncard -
    twinSets.ncard`, and `faultTolerantEdgeMetricDim < twinVertices.ncard`.
- **Sharp amended statements**:
  - `Papers.arxiv_2404_00771.Connected.isEdgeMetricBasis_twin_inter_and_swap_of_three_le_natCard` and
    `Papers.arxiv_2404_00771.Connected.edgeMetric_twin_bounds_of_three_le_natCard`
    (`Papers/arxiv_2404_00771/TwinDimensions.lean`): prove Lemma 3.3 and Proposition 3.4 under the
    hypothesis `3 ≤ Nat.card V` (which holds for all $S_{C_4}^r$ with $r \ge 1$, since
    $|V(S_{C_4}^r)| = 4^r \ge 4$).
  - `Papers.arxiv_2404_00771.Connected.edgeMetric_twin_bound_fails_iff_natCard_eq_two`
    (`Papers/arxiv_2404_00771/TwinDimensions.lean`): proves that on a finite connected graph with at
    least one twin set, either of the two bounds in Proposition 3.4 fails if and only if
    `Nat.card V = 2` (equivalently $G \simeq_g K_2$ via
    `Papers.arxiv_2404_00771.Connected.iso_completeGraph_fin_two_of_natCard_eq_two`).

---

### 2. Opposite-Block Distance Identity in the Proof of Theorem 4.1 (line 285)

- **Source location**: `gsemd15arXiv.tex` (`arXiv:2404.00771v1`),
  Section 4, proof of Theorem 4.1 (line 285).
- **Note**: In the inductive step ($k \ge 3$) showing that $R_{k+1}$ resolves vertices inside
  $V_0(S_{C_4}^{k+1})$, line 285 writes that
  $d(0 1^{k-1} 1, x) + 2 = d(0 1^{k-1} 3, x)$ and $d(0 3^{k-1} 1, x) = d(0 3^{k-1} 3, x) + 2$
  hold "for every $x \in V_2(S_{C_4}^{k+1})$". At the corner vertex $x = 2 3^k \in
  V_2(S_{C_4}^{k+1})$, routing from block $0$ to block $2$ through block $3$ achieves the minimum
  in the cross-block distance formula for $0 1^{k-1} 3$ (giving $d_{S_{C_4}^k}(1^{k-1} 3, 3^k) + 0
  = 2^{k+1} - 2$), matching the route through block $1$ for $0 1^{k-1} 1$ (giving $0 +
  d_{S_{C_4}^k}(1^k, 3^k) = 2^{k+1} - 2$), so $d(0 1^{k-1} 1, 2 3^k) = 2^{k+2} - 2 =
  d(0 1^{k-1} 3, 2 3^k)$. Moreover, in the inductive step one also needs $R_{k+1}$ to separate the
  four removed-landmark twin pairs without relying on $0 R_k$ as a whole (since $R_k$ is itself
  constructed by deleting two landmarks per block at earlier steps).
- **Lean counterexamples**:
  - `Papers.arxiv_2404_00771.dist_sierpinskiGraph_cycleGraph_four_cons_all_three_eq`
    (`Papers/arxiv_2404_00771/SquareResolvingSets.lean`): proves for every $k = m + 2 \ge 2$ that
    $d(0 1^k, 2 3^k) = d(0 1^{k-1} 3, 2 3^k)$ in $S_{C_4}^{k+1}$.
  - `Papers.arxiv_2404_00771.dist_sierpinskiGraph_cycleGraph_four_four_witness_eq`
    (`Papers/arxiv_2404_00771/SquareResolvingSets.lean`): specializes to $k = 3$ ($S_{C_4}^4$),
    showing `dist ![0, 1, 1, 1] ![2, 3, 3, 3] = dist ![0, 1, 1, 3] ![2, 3, 3, 3]`.
- **Sharp amended statement**:
  - `Papers.arxiv_2404_00771.dist_cons_const_add_two_eq_of_opposite`
    (`Papers/arxiv_2404_00771/SquareResolvingSets.lean`): proves the exact $+2$ separation at any
    opposite-block vertex $x = (a + 2) w$ satisfying $d(a + 1, w) = d(a + 3, w) = 2^k - 1$ (in
    particular $x = 2 0^k \in R_{k+1} \cap V_2(S_{C_4}^{k+1})$ for $a = 0$), which together with
    the strengthened core induction `Papers.arxiv_2404_00771.eq_corner_twin_pair_of_forall_dist_eq_squareCoreResolvingSet`
    establishes `Papers.arxiv_2404_00771.isMetricGenerator_squareResolvingSet` for every $r \ge 1$.

---

### 3. Starting Index $r \ge 3$ for the Cardinality Recurrence of $R_r$ (line 287)

- **Source location**: `gsemd15arXiv.tex` (`arXiv:2404.00771v1`),
  Section 4, proof of Theorem 4.1 (line 287).
- **Note**: Line 287 states: "If $r \ge 2$, then clearly $|R_r| = 4(|R_{r-1}| - 2)$." At
  $r = 2$, the two excluded strings $0 1^0 1$ and $0 3^0 1$ in block $0$ coincide as the single
  word $01$ (and similarly in blocks $1, 2, 3$), so only one element is removed from each copy of
  $R_1 = \{0, 1\}$: $|R_1| = 2$ and $|R_2| = |\{00, 11, 20, 31\}| = 4 \ne 4(|R_1| - 2) = 0$. For
  all $r \ge 3$, the two excluded strings per block are distinct elements of $i R_{r-1}$, so the
  recurrence $|R_r| = 4(|R_{r-1}| - 2)$ holds from $r = 3$ onward and resolves with initial value
  $|R_2| = 4$ to the stated formula $|R_r| = \frac{4}{3}(2 + 4^{r-2})$ for every $r \ge 2$.
- **Lean counterexample**:
  - `Papers.arxiv_2404_00771.card_squareResolvingSet_recurrence_two_ne`
    (`Papers/arxiv_2404_00771/SquareResolvingSets.lean`): proves
    `(squareResolvingSet 2).card ≠ 4 * ((squareResolvingSet 1).card - 2)`.
- **Sharp amended statements**:
  - `Papers.arxiv_2404_00771.card_squareResolvingSet_recurrence`
    (`Papers/arxiv_2404_00771/SquareResolvingSets.lean`): proves
    `(squareResolvingSet r).card = 4 * ((squareResolvingSet (r - 1)).card - 2)` for all `3 ≤ r`.
  - `Papers.arxiv_2404_00771.card_squareResolvingSet` (`Papers/arxiv_2404_00771/SquareResolvingSets.lean`):
    proves `(squareResolvingSet r).card = 4 * (2 + 4 ^ (r - 2)) / 3` (with exact divisibility
    `Papers.arxiv_2404_00771.three_dvd_two_add_four_pow`) for all `2 ≤ r`.

## Source & Attribution

- **Title**: *Metric dimensions of generalized Sierpiński graphs over squares*
- **Author(s)**: Savari Prabhu, T. Jenifer Janany, Sandi Klavžar
- **Copyright**: Copyright © 2024 Savari Prabhu, T. Jenifer Janany, Sandi Klavžar (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2404.00771v1 (`arXiv:2404.00771v1`); DOI: https://doi.org/10.1016/j.amc.2025.129528; Appl. Math. Comput. 505 (2025) Paper 129528, 10 pp
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This directory provides a complete, `sorry`-free, unconditional formalization in Lean with standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) of all definitions, lemmas, propositions,
theorems, and structural remarks in `arXiv:2404.00771v1`. No custom axioms or unproven
conjecture hypotheses are used.

Every graph-theoretic invariant in the paper is formalized on `SimpleGraph`:

- **Generalized Sierpiński graphs** $S_G^r$ (`SimpleGraph.sierpinskiGraph G r` on `Fin r → V` in
  `PaperLib.Combinatorics.SimpleGraph.SierpinskiGraph`), including equivalence with the
  reverse-indexed tuple convention (`SimpleGraph.sierpinskiGraph_adj_iff_rev`), the base isomorphism
  $S_G^1 \simeq_g G$, universal isometricity of prefix blocks $V_a(S_G^{r+1})$, preservation of
  connectedness, bipartiteness, and clique-freeness, cross-block distance formulas on bipartite base
  graphs, and the consecutive-XOR Gray-code bijection embedding $S_{C_4}^r$ as a spanning subgraph
  of the $2r$-dimensional hypercube $Q_{2r}$.
- **Metric, edge-metric, and fault-tolerant dimensions and twin bounds**
  (`PaperLib.Combinatorics.SimpleGraph.MetricDimension` and
  `PaperLib.Combinatorics.SimpleGraph.FaultTolerantMetric`), including $\dim(G)$, $\dim'(G)$,
  $\dim_E(G)$, and $\dim'_E(G)$, metric and edge-metric bases, the Kelenc–Toshi–Škrekovski–Yero
  bipartite domination theorems, false and true twins, twin equivalence classes, swap automorphisms,
  and twin lower bounds.
- **Exact dimensions of $S_{C_4}^r$** (`Papers/arxiv_2404_00771/`): for every $r \ge 2$,
  $$\dim(S_{C_4}^r) = \dim_E(S_{C_4}^r) = \frac{4}{3}(2 + 4^{r - 2}), \qquad \dim'(S_{C_4}^r) = \dim'_E(S_{C_4}^r) = \frac{8}{3}(2 + 4^{r - 2}),$$
  proved in both exact `ℕ` form (`Papers.arxiv_2404_00771.sierpinskiGraph_cycleGraph_four_dimensions`, guarded
  by `3 ∣ 2 + 4 ^ (r - 2)`) and division-exact `ℚ` form
  (`Papers.arxiv_2404_00771.sierpinskiGraph_cycleGraph_four_dimensions_rat`), together with explicit metric,
  edge-metric, fault-tolerant metric, and fault-tolerant edge-metric bases, the boundary case
  $r = 1$, and the explicit $11$-vertex comparison graph from Section 5 with $\dim(G) = 2$ and
  $\dim'(G) = 5 > 2\dim(G)$.

Three minor statement/proof-step discrepancies in `arXiv:2404.00771v1` (the $|V(G)| \ge 3$ guard on
the edge-metric twin bounds and two intermediate claims inside the proof of Theorem 4.1 that do not
affect its conclusion) are documented with Lean counterexamples and adjusted formulations in
`## Formalization Notes`.

## Section-to-Module Mapping

| Paper section (`gsemd15arXiv.tex`, `arXiv:2404.00771v1`) | Lean modules | Key declarations |
|:--- |:--- |:--- |
| Section 1: Generalized Sierpiński graph $S_G^r$ and $S_G^1 \cong G$ | `PaperLib.Combinatorics.SimpleGraph.SierpinskiGraph`, `Papers.arxiv_2404_00771.TwinDimensions` | `SimpleGraph.sierpinskiGraph`, `SimpleGraph.sierpinskiGraph_adj_iff_rev`, `SimpleGraph.sierpinskiGraphOneIso`, `Papers.arxiv_2404_00771.sierpinskiSquareOneIso` |
| Section 2.1: Metric generators, bases, $\dim(G)$, fault-tolerant metric generators, bases, and $\dim'(G)$ | `PaperLib.Combinatorics.SimpleGraph.MetricDimension`, `PaperLib.Combinatorics.SimpleGraph.FaultTolerantMetric` | `SimpleGraph.IsMetricGenerator`, `SimpleGraph.metricDim`, `SimpleGraph.IsMetricBasis`, `SimpleGraph.IsFaultTolerantMetricGenerator`, `SimpleGraph.faultTolerantMetricDim`, `SimpleGraph.IsFaultTolerantMetricBasis`, `SimpleGraph.isFaultTolerantMetricGenerator_iff_exists_two` |
| Section 2.2: Edge metric generators, $\dim_E(G)$, fault-tolerant edge metric generators, and $\dim'_E(G)$ | `PaperLib.Combinatorics.SimpleGraph.MetricDimension`, `PaperLib.Combinatorics.SimpleGraph.FaultTolerantMetric` | `SimpleGraph.edgeEDist`, `SimpleGraph.edgeDist`, `SimpleGraph.IsEdgeMetricGenerator`, `SimpleGraph.edgeMetricDim`, `SimpleGraph.IsEdgeMetricBasis`, `SimpleGraph.IsFaultTolerantEdgeMetricGenerator`, `SimpleGraph.faultTolerantEdgeMetricDim`, `SimpleGraph.IsFaultTolerantEdgeMetricBasis`, `SimpleGraph.isFaultTolerantEdgeMetricGenerator_iff_exists_two` |
| Section 3: Twins, twin sets, Proposition 3.1, Proposition 3.2, Lemma 3.3, and Proposition 3.4 | `PaperLib.Combinatorics.SimpleGraph.FaultTolerantMetric`, `Papers.arxiv_2404_00771.TwinDimensions` | `SimpleGraph.IsFalseTwin`, `SimpleGraph.IsTrueTwin`, `SimpleGraph.IsTwin`, `SimpleGraph.twinSets`, `Papers.arxiv_2404_00771.metricDim_and_faultTolerantMetricDim_twin_bounds`, `Papers.arxiv_2404_00771.bipartite_edgeMetric_of_metric`, `Papers.arxiv_2404_00771.Connected.isEdgeMetricBasis_twin_inter_and_swap_of_three_le_natCard`, `Papers.arxiv_2404_00771.Connected.edgeMetric_twin_bounds_of_three_le_natCard`, `Papers.arxiv_2404_00771.Connected.edgeMetric_twin_bound_fails_iff_natCard_eq_two` |
| Section 4: Prefix partition $V_i(S_{C_4}^r)$, isometric copies, resolving set family $R_r$, twin characterization, and Theorem 4.1 | `Papers.arxiv_2404_00771.TwinDimensions`, `Papers.arxiv_2404_00771.SquareResolvingSets`, `Papers.arxiv_2404_00771.SquareTwins`, `Papers.arxiv_2404_00771.MainTheorem` | `Papers.arxiv_2404_00771.sierpinskiGraph_cycleGraph_four_prefix_block`, `Papers.arxiv_2404_00771.squareResolvingSet`, `Papers.arxiv_2404_00771.isMetricGenerator_squareResolvingSet`, `Papers.arxiv_2404_00771.isTwinVertex_sierpinskiGraph_cycleGraph_four_iff_degree_two_and_fourCycle`, `Papers.arxiv_2404_00771.ncard_twinSets_sierpinskiGraph_cycleGraph_four`, `Papers.arxiv_2404_00771.sierpinskiGraph_cycleGraph_four_dimensions`, `Papers.arxiv_2404_00771.sierpinskiGraph_cycleGraph_four_dimensions_rat` |
| Section 5: Comparison between $\dim'(G)$ and $2\dim(G)$ (Figure 9) | `Papers.arxiv_2404_00771.MainTheorem` | `Papers.arxiv_2404_00771.faultTolerantMetricDim_sierpinskiSquare_eq_two_mul_metricDim`, `Papers.arxiv_2404_00771.ftComparisonGraph`, `Papers.arxiv_2404_00771.metricDim_ftComparisonGraph`, `Papers.arxiv_2404_00771.faultTolerantMetricDim_ftComparisonGraph`, `Papers.arxiv_2404_00771.two_mul_metricDim_lt_faultTolerantMetricDim_ftComparisonGraph` |
| Section 6: $S_{C_4}^r$ as a spanning subgraph of the $2r$-dimensional hypercube $Q_{2r}$ | `PaperLib.Combinatorics.SimpleGraph.SierpinskiGraph`, `Papers.arxiv_2404_00771.TwinDimensions` | `SimpleGraph.sierpinskiSquareHypercubeEquiv`, `SimpleGraph.sierpinskiSquareToHypercubeHom`, `Papers.arxiv_2404_00771.sierpinskiGraph_cycleGraph_four_spanning_subgraph_hypercube` |
