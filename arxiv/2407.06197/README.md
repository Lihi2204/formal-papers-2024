# On the Relation between Graph Ricci Curvature and Community Structure

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

### 1. Community-Size Ordering ($m \ge n$) in Theorem 1.1 and Corollary 1.3

- **Location in `arXiv:2407.06197v1`**:
  - Section 1, Theorem 1.1 (`main.tex:89–97`) and Corollary 1.3 (`main.tex:107–115`).
  - Section 4, Proof of Theorem 1.1 (`main.tex:424–443`).
- **Note**:
  Theorem 1.1 and Corollary 1.3 state:
  > Let $C_i, C_j$ be distinguished communities in $G$ whose sizes are $m$ and $n$. Let $k$ be the
  > total number of edges that are either intercommunity edges between $C_i$ and $C_j$, or from any
  > other community to $C_i$ or $C_j$. Then, if
  > $$k \le \frac{-m + \sqrt{m^2 + 4(m - 1)(2n - 1)}}{2},$$
  > we have $\kappa(e) \le 0$ for every intercommunity edge $e$ between $C_i$ and $C_j$.

  The formula $\frac{-m + \sqrt{m^2 + 4(m - 1)(2n - 1)}}{2}$ is not symmetric in $m$ and $n$, and
  the theorem statements in Section 1 do not specify the ordering $m \ge n$. In the proof of
  Theorem 1.1 in Section 4 (`main.tex:434–439`), the reduction divides both sides of
  $$(m - n) d_x \ge (k - n + 1)(d_x + d_y)$$
  by $(m - n)(d_x + d_y)$ to obtain
  $$\frac{d_x}{d_x + d_y} \ge \frac{k - n + 1}{m - n},$$
  and then uses $d_x \ge n$ and $d_x + d_y \le n + m + k - 1$ to conclude that
  $$\frac{n}{n + m + k - 1} \ge \frac{k - n + 1}{m - n} \iff k^2 + m k - (m - 1)(2n - 1) \le 0$$
  is a sufficient condition. This division and inequality direction rely on $m \ge n$
  (where $m = |C_2| \ge |C_1| = n$).

  When $m < n$, the formula $\frac{-m + \sqrt{m^2 + 4(m - 1)(2n - 1)}}{2}$ can exceed the true
  non-positivity threshold, and the conclusion $\kappa(e) \le 0$ need not hold.
- **Formal Counterexample (`unorderedCounterexampleGraph`, `errata_unordered_sizes_counterexample`
  in [`Sharpness.lean`](Papers/arxiv_2407_06197/Sharpness.lean))**:
  Consider the two-community graph `unorderedCounterexampleGraph` on `Fin 2 ⊕ Fin 8` consisting of
  two disjoint cliques $C_1 \cong K_2$ of size $m = 2$ and $C_2 \cong K_8$ of size $n = 8$,
  connected by $k = 3$ intercommunity edges:
  $$e_{00} = (\mathrm{inl}\,0, \mathrm{inr}\,0), \quad
    e_{01} = (\mathrm{inl}\,0, \mathrm{inr}\,1), \quad
    e_{10} = (\mathrm{inl}\,1, \mathrm{inr}\,0).$$
  Substituting $m = |C_1| = 2$ and $n = |C_2| = 8$ into the formula gives
  $$\frac{-m + \sqrt{m^2 + 4(m - 1)(2n - 1)}}{2}
    = \frac{-2 + \sqrt{4 + 4 \cdot 1 \cdot 15}}{2} = \frac{-2 + 8}{2} = 3 = k,$$
  so the unordered hypothesis $k \le 3$ holds with equality. However, the intercommunity edge
  $e_{00} = (\mathrm{inl}\,0, \mathrm{inr}\,0)$ has endpoints of degrees $d(\mathrm{inl}\,0) = 3$
  and $d(\mathrm{inr}\,0) = 9$ sharing two common neighbors (`inl 1` and `inr 1`), and the explicit
  transference plan `unorderedCounterexampleCoupling` achieves transport cost at most $\frac{8}{9}$,
  proving
  $$\kappa^0(\mathrm{inl}\,0, \mathrm{inr}\,0) \ge \frac{1}{9} > 0.$$
- **Amended Statements (`thm_main_thm`, `thm_main_thm_partition`, `cor_two_communities`,
  `thm_main_thm_min_card`, `thm_main_thm_min_card_partition` in
  [`MainTheorem.lean`](Papers/arxiv_2407_06197/MainTheorem.lean))**:
  With the ordering $n = |C_1| \le |C_2| = m$ made explicit (`hnm : C₁.card ≤ C₂.card`), Theorem
  1.1 (`thm_main_thm`, `thm_main_thm_quadratic`, `thm_main_thm_ollivierRicci`,
  `thm_main_thm_strict`, `thm_main_thm_partition`) and Corollary 1.3 (`cor_two_communities`) hold
  in full generality for all $\alpha \in [0, 1]$ (avoiding division by $m - n$ in
  `section4_fraction_bound` so $m = n$ and $m > n$ are handled uniformly). The second clause of
  Theorem 1.1 (`thm_main_thm_min_card`, `thm_main_thm_min_card_partition`,
  $k \le \min_l |C_l| - 1$) is symmetric in community sizes and holds without any size ordering
  hypothesis.

### 2. Small-$\alpha$ and $\alpha = 1$ Regime in the Subsection 2.3 Example (b) on $K_n$

- **Location in `arXiv:2407.06197v1`**:
  - Subsection 2.3, unnumbered Example, item (b) (`main.tex:214`).
- **Note**:
  Example (b) states without restriction on $\alpha \in [0, 1]$ or $n \ge 2$:
  > An edge of the complete graph $K_n$ has curvature $\kappa = \frac{n(1-\alpha)}{n-1} > 0$.

  On $K_n$ ($n \ge 2$), the two $\alpha$-lazy distributions $m_u^\alpha$ and $m_v^\alpha$ agree on
  all $n - 2$ common neighbors and differ only on $\{u, v\}$ by $|\alpha - \frac{1-\alpha}{n-1}|$,
  giving the exact formula
  $$\kappa^\alpha(u, v) = 1 - \left|\alpha - \frac{1-\alpha}{n-1}\right|.$$
  1. When $0 \le \alpha < \frac{1}{n}$, we have $\alpha < \frac{1-\alpha}{n-1}$, so
     $$\kappa^\alpha(u, v) = \frac{n - 2 + n\alpha}{n - 1} < \frac{n(1-\alpha)}{n - 1}.$$
     In particular, at $\alpha = 0$ (non-lazy Ollivier–Ricci curvature),
     $\kappa^0(u, v) = \frac{n - 2}{n - 1} \neq \frac{n}{n - 1}$, and on $K_2$ at $\alpha = 0$ we
     have $\kappa^0(u, v) = 0$, not $> 0$.
  2. At $\alpha = 1$, $m_x^1 = \delta_x$ on every graph, so $\kappa^1(u, v) = 0$, not $> 0$.
- **Formal Counterexamples (`errata_completeGraph_small_alpha`, `errata_completeGraph_alpha_zero`,
  `errata_completeGraph_two_alpha_zero`, `errata_completeGraph_alpha_one` in
  [`Curvature.lean`](Papers/arxiv_2407_06197/Curvature.lean))**:
  - `errata_completeGraph_small_alpha` proves
    $\kappa^\alpha(u, v) < \frac{n(1-\alpha)}{n-1}$ on $K_n$ for every $n \ge 2$ and
    $0 \le \alpha < \frac{1}{n}$.
  - `errata_completeGraph_alpha_zero` proves $\kappa^0(u, v) = \frac{n-2}{n-1} \neq \frac{n}{n-1}$
    for $n \ge 2$, and `errata_completeGraph_two_alpha_zero` proves $\kappa^0(u, v) = 0$ on $K_2$.
  - `errata_completeGraph_alpha_one` proves $\kappa^1(u, v) = 0$ on $K_n$ ($n \ge 2$).
- **Amended Statements (`completeGraph_lazyOllivierRicci`,
  `example_completeGraph_lazyOllivierRicci`, `completeGraph_lazyOllivierRicci_small_alpha`,
  `completeGraph_lazyOllivierRicci_pos_of_three_le`,
  `completeGraph_lazyOllivierRicci_pos_of_alpha_pos` in [`Curvature.lean`](Papers/arxiv_2407_06197/Curvature.lean))**:
  - `completeGraph_lazyOllivierRicci` establishes the exact formula
    $\kappa^\alpha(u, v) = 1 - |\alpha - \frac{1-\alpha}{n-1}|$ for all $n \ge 2$ and
    $\alpha \in [0, 1]$, reducing to $\frac{n(1-\alpha)}{n-1}$ on $[\frac{1}{n}, 1]$
    (`example_completeGraph_lazyOllivierRicci`) and to $\frac{n - 2 + n\alpha}{n - 1}$ on
    $[0, \frac{1}{n}]$ (`completeGraph_lazyOllivierRicci_small_alpha`).
  - Strict positivity $\kappa^\alpha(u, v) > 0$ holds for all $\alpha \in [0, 1)$ whenever $n \ge 3$
    (`completeGraph_lazyOllivierRicci_pos_of_three_le`), and for all $\alpha \in (0, 1)$ whenever
    $n \ge 2$ (`completeGraph_lazyOllivierRicci_pos_of_alpha_pos`).

### 3. Small-$\alpha$ and $\alpha = 0$ Breakdown of the $K_n \square K_2$ Proof in Proposition 5.1

- **Location in `arXiv:2407.06197v1`**:
  - Section 5, Proposition 5.1 (`main.tex:643–683`), Equation (12) (`main.tex:671–682`).
- **Note**:
  To prove Proposition 5.1 ("For communities of size $(n, n)$, there is a configuration of $n$
  edges between the communities such that each intercommunity edge has positive curvature"), the
  paper uses the prism graph $K_n \square K_2$ (`posCurvGraph n`) and defines the transference
  plan $\pi_{a_0 b_0} = \alpha - \frac{1-\alpha}{n}$, $\pi_{a_i b_i} = \frac{1-\alpha}{n}$
  ($i \neq 0$) to claim
  $$\kappa^\alpha(a_0 b_0) \ge \frac{2(1-\alpha)}{n} > 0.$$
  1. The entry $\pi_{a_0 b_0} = \alpha - \frac{1-\alpha}{n}$ is nonnegative only when
     $\alpha \ge \frac{1}{n+1}$.
  2. Computing the exact curvature of $K_n \square K_2$ (`posCurvGraph_lazyOllivierRicci_eq`)
     yields
     $$\kappa^\alpha(a_i, b_i) = 2 \min\!\left(\alpha, \frac{1-\alpha}{n}\right)
       \quad \text{for all } \alpha \in [0, 1].$$
     Hence for every $0 \le \alpha < \frac{1}{n+1}$, the claimed lower bound
     $\frac{2(1-\alpha)}{n}$ fails strictly ($\kappa^\alpha(a_i, b_i) = 2\alpha <
     \frac{2(1-\alpha)}{n}$). In particular, at $\alpha = 0$ (the standard non-lazy
     Ollivier–Ricci curvature), every intercommunity edge of $K_n \square K_2$ has
     $\kappa^0(a_i, b_i) = 0$, not $> 0$.
- **Formal Counterexamples (`posCurvGraph_lazyOllivierRicci_eq`, `errata_posCurvGraph_alpha_zero`,
  `errata_posCurvGraph_bound_counterexample` in [`Sharpness.lean`](Papers/arxiv_2407_06197/Sharpness.lean))**:
  - `posCurvGraph_lazyOllivierRicci_eq` proves
    $\kappa^\alpha(\mathrm{inl}\,i, \mathrm{inr}\,i) = 2 \min(\alpha, \frac{1-\alpha}{n})$ for all
    $\alpha \in [0, 1]$.
  - `errata_posCurvGraph_alpha_zero` proves `(posCurvGraph n).ollivierRicci (Sum.inl i) (Sum.inr i) = 0`.
  - `errata_posCurvGraph_bound_counterexample` proves
    $\kappa^\alpha(\mathrm{inl}\,i, \mathrm{inr}\,i) < \frac{2(1-\alpha)}{n}$ for all
    $0 \le \alpha < \frac{1}{n+1}$.
- **Amended Statements (`prop_pos_curv`, `prop_pos_curv_pos`, `posCurvStarGraph`,
  `prop_pos_curv_star_pos`, `prop_pos_curv_all_alpha` in [`Sharpness.lean`](Papers/arxiv_2407_06197/Sharpness.lean))**:
  - For $K_n \square K_2$, the paper's bound $\kappa^\alpha \ge \frac{2(1-\alpha)}{n} > 0$ holds
    precisely for $\alpha \in [\frac{1}{n+1}, 1)$ (`prop_pos_curv`), and strict positivity
    $\kappa^\alpha > 0$ holds for all $\alpha \in (0, 1)$ (`prop_pos_curv_pos`).
  - Moreover, the **statement** of Proposition 5.1 holds for **all** $n \ge 2$ and **all**
    $\alpha \in [0, 1)$, including $\alpha = 0$: the full-star configuration `posCurvStarGraph n`
    (joining `Sum.inl 0` to every `Sum.inr j`) has $k = n$ intercommunity edges, each with
    $\kappa^\alpha \ge \frac{(1-\alpha)(n-1)}{n^2} > 0$ (`prop_pos_curv_star_pos`,
    `prop_pos_curv_all_alpha`).

## Source & Attribution

- **Title**: *On the Relation between Graph Ricci Curvature and Community Structure*
- **Author(s)**: Sathyanarayanan Rengaswami, Theodora Bourni, Vasileios Maroulas
- **Copyright**: Copyright © 2024 Sathyanarayanan Rengaswami, Theodora Bourni, Vasileios Maroulas (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2407.06197 (`arXiv:2407.06197v1`); arXiv cs.SI (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This directory contains a Lean 4 formalization of the mathematical definitions, examples,
propositions, theorems, and corollaries of `arXiv:2407.06197v1` under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`). All declarations reside in
`namespace Papers.arxiv_2407_06197` and are stated on canonical `Mathlib`, `TauCeti`, and
`PaperLib` carriers (`SimpleGraph`, `SimpleGraph.boxProd`, `SimpleGraph.cycleGraph`,
`SimpleGraph.intLatticeGraph`, `SimpleGraph.WithGraphMetric`, `SimpleGraph.ollivierRicci`,
`TauCeti.wassersteinEDist`, `MeasureTheory.IsWeightVec`, `MeasureTheory.finiteProbMeasure`, and
`MeasureTheory.IsDiscreteCoupling`).

The paper investigates quantitative conditions under which intercommunity edges between communities
$C_1$ and $C_2$ in a graph have non-positive or strictly negative $\alpha$-Ollivier–Ricci curvature
$\kappa^\alpha(e)$, establishes that $k = n - 1$ is the sharp threshold for equal-size communities
$|C_1| = |C_2| = n$ via zero-curvature configurations at $k = n - 1$ (Section 3) and positively
curved configurations at $k = n$ (Section 5, Proposition 5.1), and proves the general
multi-community cutoff in Section 4 via a 15-subset partition and explicit 1-Lipschitz Kantorovich
potential. Three minor repairable discrepancies in the source preprint (the $m \ge n$ size ordering
in Theorem 1.1 and Corollary 1.3, the $\alpha < 1/n$ and $\alpha = 1$ regime of the unnumbered
Subsection 2.3 Example (b) on $K_n$, and the $\alpha < 1/(n+1)$ / $\alpha = 0$ behavior of the
$K_n \square K_2$ construction in Proposition 5.1) are formally documented with counterexamples and
adjusted formulations in `## Formalization Notes`. The Monte Carlo simulation plots in the second
half of Section 5 (Figures 5–6) and the open-question discussion in Section 6 are
empirical/expository remarks and are not mathematical theorems.

## Section-to-Module Mapping

| Paper Section | Content | Lean 4 Module | Key Declarations |
|:--- |:--- |:--- |:--- |
| **Section 1 & Section 4** | Main Theorem 1.1, Corollary 1.2, Corollary 1.3, and `CommunityPartition` formulations | [`MainTheorem.lean`](Papers/arxiv_2407_06197/MainTheorem.lean) | `thm_main_thm`, `thm_main_thm_quadratic`, `thm_main_thm_ollivierRicci`, `thm_main_thm_strict`, `thm_main_thm_min_card`, `thm_main_thm_partition`, `thm_main_thm_min_card_partition`, `cor_equal_community_sizes`, `cor_equal_community_sizes_strict`, `cor_equal_community_sizes_partition`, `cor_two_communities`, `cor_two_communities_equal` |
| **Subsection 2.1** | Communities (cliques), community partitions, intracommunity and intercommunity edges | [`Defs.lean`](Papers/arxiv_2407_06197/Defs.lean) | `IsCommunity`, `CommunityPartition`, `IsIntracommunityEdge`, `IsIntercommunityEdge`, `intercommunityEdgesBetween`, `intercommunityEdgesOutside`, `incidentIntercommunityEdges`, `card_incidentIntercommunityEdges_eq_add` |
| **Subsection 2.2** | Optimal transport on graphs, Equation (1), Proposition 2.1 (metric space), Proposition 2.2 (Kantorovich–Rubinstein duality, Equation (2)) | [`Defs.lean`](Papers/arxiv_2407_06197/Defs.lean) | `graphMeasure`, `graphWasserstein`, `planCost`, `graphWasserstein_eq_sInf_planCost`, `ProbDist`, `metricSpaceProbDist`, `IsKantorovichPotential`, `exists_isKantorovichPotential`, `prop_kantorovich_rubinstein_duality` |
| **Subsection 2.3** | $\alpha$-lazy random walk, $\alpha$-Ollivier–Ricci curvature (Equations (3)–(4)), unnumbered Remark (sandwich strategy), unnumbered Example (b) complete graph $K_n$ (exact formula, sharp positivity, and formalization notes counterexamples) | [`Curvature.lean`](Papers/arxiv_2407_06197/Curvature.lean) | `lazyNeighborWeight`, `lazyNeighborMeasure`, `lazyOllivierRicci`, `lazyOllivierRicci_zero`, `lazyOllivierRicci_of_adj`, `lazyOllivierRicci_le_of_lipschitz`, `le_lazyOllivierRicci_of_isDiscreteCoupling`, `lazyOllivierRicci_eq_of_lipschitz_and_coupling`, `completeGraph_lazyOllivierRicci`, `example_completeGraph_lazyOllivierRicci`, `completeGraph_lazyOllivierRicci_pos_of_three_le`, `errata_completeGraph_small_alpha`, `errata_completeGraph_alpha_zero`, `errata_completeGraph_two_alpha_zero`, `errata_completeGraph_alpha_one` |
| **Subsection 2.3 (unnumbered Example, item a: $\mathbb{Z}^d$)** | Unnumbered Example (a) $d$-dimensional integer lattice $\mathbb{Z}^d$ ($\kappa^\alpha = 0$) via locally finite optimal-transport bounds | [`LatticeExample.lean`](Papers/arxiv_2407_06197/LatticeExample.lean) | `lazyNeighborMeasure_eq_finiteProbMeasure`, `lazyOllivierRicci_le_of_lipschitz_locallyFinite`, `zero_le_lazyOllivierRicci_of_iso`, `example_intLatticeGraph_lazyOllivierRicci_eq_zero`, `example_intLatticeGraph_ollivierRicci_eq_zero` |
| **Subsection 2.3 (unnumbered Example, items a, c)** | Unnumbered Example (a) cycle graph $C_n$ ($n \ge 6$, $\kappa^\alpha = 0$) and unnumbered Example (c) dumbbell graph ($K_m$ and $K_n$ joined by one bridge) | [`Examples.lean`](Papers/arxiv_2407_06197/Examples.lean) | `lazyOllivierRicci_eq_zero_of_equiv_step`, `example_cycleGraph_lazyOllivierRicci_eq_zero`, `dumbbellGraph`, `example_dumbbellGraph_lazyOllivierRicci`, `example_dumbbellGraph_lazyOllivierRicci_neg` |
| **Section 3 (Theorem 3.1)** | Theorem 3.1 matching configuration of $n - 1$ intercommunity edges with $\kappa^\alpha = 0$ (Figure 1, Table 1) | [`ZeroCurvature.lean`](Papers/arxiv_2407_06197/ZeroCurvature.lean) | `zeroCurvGraph`, `isCommunity_left_zeroCurvGraph`, `isCommunity_right_zeroCurvGraph`, `card_intercommunityEdgesBetween_zeroCurvGraph`, `thm_zero_curv_matching`, `thm_zero_curv` |
| **Section 3 (unnumbered Remark)** | Unnumbered Remark star configuration of $n - 1$ intercommunity edges with $\kappa^\alpha = 0$ and non-isomorphism with `zeroCurvGraph n` for $n \ge 3$ (Figure 2) | [`ZeroCurvatureStar.lean`](Papers/arxiv_2407_06197/ZeroCurvatureStar.lean) | `zeroCurvStarGraph`, `isCommunity_left_zeroCurvStarGraph`, `isCommunity_right_zeroCurvStarGraph`, `card_intercommunityEdgesBetween_zeroCurvStarGraph`, `remark_zero_curv_star`, `not_iso_zeroCurvGraph_zeroCurvStarGraph`, `remark_zero_curv_nonunique` |
| **Section 4** | 15-subset partition (`{x}, A, B, C, J ⊆ C₁`, `{y}, D, E, F, K ⊆ C₂`, `G, H, I, L, M ⊆ C₃`), Table 2 Kantorovich potential, Constraint Equations (6), Wasserstein Estimate (7), and Edge-Count Bounds (8)–(11) | [`PartitionPotential.lean`](Papers/arxiv_2407_06197/PartitionPotential.lean) | `setA`–`setM`, `threeCommPotential`, `lipschitz_threeCommPotential`, `card_C1_decomp`, `card_C2_decomp`, `degree_x_eq`, `degree_y_eq`, `graphWasserstein_threeComm_ge`, `card_intercommunityEdgesBetween_ge`, `card_intercommunityEdgesOutside_ge`, `card_incidentIntercommunityEdges_ge`, `degree_x_le_card_add_A`, `degree_y_le_card_add_F` |
| **Section 5, Formalization notes & Non-Vacuity** | Proposition 5.1 prism configuration $K_n \square K_2$ (Figure 4, Equation (12)), exact curvature and $\alpha < 1/(n+1)$ / $\alpha = 0$ counterexamples, full-star sharpness repair for all $\alpha \in [0, 1)$, unordered $m < n$ counterexample, and joint non-vacuity witnesses | [`Sharpness.lean`](Papers/arxiv_2407_06197/Sharpness.lean) | `posCurvGraph`, `posCurvGraphIsoBoxProd`, `prop_pos_curv_general`, `prop_pos_curv`, `prop_pos_curv_pos`, `posCurvGraph_lazyOllivierRicci_eq`, `errata_posCurvGraph_alpha_zero`, `errata_posCurvGraph_bound_counterexample`, `posCurvStarGraph`, `prop_pos_curv_star_pos`, `prop_pos_curv_all_alpha`, `unorderedCounterexampleGraph`, `errata_unordered_sizes_counterexample`, `nonvacuity_main_thm_witness`, `nonvacuity_main_thm_partition_witness` |
