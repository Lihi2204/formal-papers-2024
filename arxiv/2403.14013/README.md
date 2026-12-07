# Towards a Connection Between the Capacitated Vehicle Routing Problem and Constrained Centroid-Based Clustering

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical formulations, definitions, theorems, and structural
properties from `arXiv:2403.14013v1`, verified under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Formalization Notes

The notes below record mathematical statement, convention, or proof-step adjustments
encountered while formalizing Abdelhakim Abdellaoui, Loubna Benabbou, and Issmail El Hallaoui,
*Towards a connection between the capacitated vehicle routing problem and the constrained
centroid-based clustering*, `arXiv:2403.14013v1` (`paper.tex`,
dated 2024-03-20), together with their Lean counterexamples and amended formulations in
`namespace Papers.arxiv_2403_14013`.

### 1. Linear vs. Squared Distance Objective in Unconstrained Centroid-Based Clustering

- **Source location**: `arXiv:2403.14013v1`, Section 3.3 (`paper.tex`, lines 560–578,
  Eq. (12)).
- **Note**: The prose defines centroid-based clustering as minimizing the within-cluster
  sum of squared Euclidean distances (*withinss*) and specifies each cluster center by the
  arithmetic mean $\mu_k = (\sum_{j \in S_k} x_j / \lvert S_k \rvert, \sum_{j \in S_k} y_j /
  \lvert S_k \rvert)$, whereas the displayed objective in Eq. (12) (and the preceding inline
  `argmin`) writes the unsquared Euclidean distance sum $\sum_{k=1}^K \sum_{c_i \in S_k}
  d(c_i, \mu_k)$ (Section 5.2 later writes the squared sum $\sum_{k=1}^K \sum_{c_i \in S_k}
  d(c_i, \mu_k^c)^2$). For the unsquared Euclidean distance sum, the arithmetic mean is not the
  minimizer in general.
- **Counterexample**: `Papers.arxiv_2403_14013.exists_collinear_geometricMedian_ne_centroid`
  (`Papers/arxiv-2403.14013/Clustering.lean`) exhibits three collinear customer locations
  $(0, 0), (1, 0), (8, 0) \in \mathbb{R}^2$ whose arithmetic centroid is $(3, 0)$ with linear
  distance sum $10$, whereas $(1, 0)$ achieves strictly smaller linear distance sum $8 < 10$
  (while $(3, 0)$ achieves strictly smaller squared *withinss* $38 < 50$).
- **Formalized statement**: Both objectives are formalized (`clusteringLinearObj` for the linear
  sum and `clusteringWCSS` / `clusterFamilyWithinss` via `ProbabilityTheory.partitionWCSS` for the
  squared *withinss* objective), and `clusterFamilyWithinss_le` proves global optimality of the
  arithmetic centroid for `clusteringWCSS`.

### 2. Coordinate Typo in Eq. (21) and Depot-Inclusive vs. Customer-Only Centroids on $I^*$

- **Source location**: `arXiv:2403.14013v1`, Section 4.1 (`paper.tex`, lines 644 and 691–733,
  Table 5, exploration rectangles $\mathcal{RC}_0, \mathcal{RC}_1$, and Eqs. (21)–(25)).
- **Note**: In the nearest-centroid quadratic objective Eq. (21),
  the vertical squared deviations are written as $(\mathscr{y}_{\mu_1} - \mathscr{x}_{\mu_1^c})^2 +
  (\mathscr{y}_{\mu_2} - \mathscr{x}_{\mu_2^c})^2$ using the horizontal reference coordinates
  $\mathscr{x}_{\mu_1^c}, \mathscr{x}_{\mu_2^c}$ instead of $\mathscr{y}_{\mu_1^c},
  \mathscr{y}_{\mu_2^c}$ (corrected in the general formulation Eq. (26)). In addition,
  Section 4.1 (`paper.tex`, line 644) specifies *"Every cluster must contain the depot"*, whereas
  Section 3.3 (`paper.tex`, lines 575–578) defines $\mu_k$ over customer subsets $S_k \subseteq
  \mathcal{C}$ without depot $0$: on Table 5's instance $I^*$ ($P_0 = (1, 1), c_1 = (2, 3),
  c_2 = (3, 3), c_3 = (2, 5), c_4 = (1, 7)$), including depot $P_0$ yields $\tilde{\mu}_0^c =
  (2, 7/3), \tilde{\mu}_1^c = (4/3, 13/3)$, $\tilde{\mu}_0^v = (3/2, 2), \tilde{\mu}_1^v =
  (7/4, 4)$, and non-degenerate rectangles $\widetilde{\mathcal{RC}}_0 = [3/2, 2] \times [2, 7/3]$,
  $\widetilde{\mathcal{RC}}_1 = [4/3, 7/4] \times [4, 13/3]$ containing strict CVRP-optimal
  centroid pairs, whereas under customer-only centroids $\mathcal{RC}_0 = [2, 5/2] \times \{3\}$
  and $\mathcal{RC}_1 = [3/2, 2] \times [5, 6]$ satisfy $d(c_2, \mu_0) \le 1 < \sqrt{5} \le
  d(c_2, \mu_1)$, violating Eq. (23).
- **Formalization & contrast**:
  `Papers.arxiv_2403_14013.iStar_depotExplorationRect_contains_strict_optimal`
  (`Papers/arxiv-2403.14013/StrictCentroidExamples.lean`) proves that under Section 4.1's
  depot-inclusive centroids (`iStarDepotCVRPCentroids`, `iStarDepotCCBCCentroids`),
  $\widetilde{\mathcal{RC}}_0 \times \widetilde{\mathcal{RC}}_1$ contains strict nonnegative
  CVRP-optimal centroid pairs (such as `((151/100, 233/100), (174/100, 401/100))`), while
  `Papers.arxiv_2403_14013.iStar_explorationRect_violates_customer2` proves that no pair in the
  customer-only product $\mathcal{RC}_0 \times \mathcal{RC}_1$ satisfies
  `IsCentroidAssignmentFeasible` for `iStarCVRPClusters`.
- **Formalized statement**: `nearestCentroidObj` formalizes the squared Euclidean deviation
  $\sum_k d(\mu_k, \mu_k^c)^2$ of Eq. (26), and `iStar_shifted_centroids_strict` and
  `iStar_nearestCentroid_closer_than_shifted` exhibit explicit strict nonnegative-quadrant
  centroid pairs satisfying all nearest-centroid assignment inequalities for `iStarCVRPClusters`.

### 3. Squared-Distance Margin $\beta$ vs. Linear Triangle Inequality in the Proof of Theorem 1

- **Source location**: `arXiv:2403.14013v1`, Section 4.2 (`paper.tex`, lines 817–924, proof of
  Theorem 1).
- **Note**: Theorem 1 itself holds, and its Eq. (30) convexity step holds as
  written (`convexOn_dist_sq`, `convex_comb_step_eq32`). However, to establish Eq. (31),
  the proof defines $\beta = \min_{k \ne k^*, c_j \in S_k} (F_j(\mu_{k^*}) - F_j(\mu_k))$ using
  *squared* distances $F_j(p) = d(c_j, p)^2$, chooses $\mu_{k^*}^\alpha = \alpha \mu_{k^*} +
  (1 - \alpha) \mu_e$ with Euclidean distance $\tilde{a} = d(\mu_{k^*}^\alpha, \mu_{k^*}) <
  \beta$, and deduces $\tilde{b} - \beta \le \tilde{c} \implies F_f(\mu_e) \le
  F_f(\mu_{k^*}^\alpha)$ by subtracting the squared gap $\beta$ from the unsquared Euclidean
  distance $\tilde{b} = d(c_f, \mu_{k^*})$. Also, Definition 1 (Eq. (29)) prevents
  equidistance between $\mu_{k^*}$ and each customer's owning centroid, whereas for $K \ge 3$ an
  external customer $c_j \in S_1$ can still satisfy $d(c_j, \mu_0) = d(c_j, \mu_2) >
  d(c_j, \mu_1)$ (`exists_strictCentroid_equidistant_third`).
- **Counterexample**: `Papers.arxiv_2403_14013.exists_squared_beta_counterexample`
  (`Papers/arxiv-2403.14013/StrictCentroidExamples.lean`) constructs a well-posed 2-customer
  planar CVRP instance with capacity-feasible clusters and strict centroid $\mu_0 = (0, 0)$,
  $\mu_1 = (10, 0)$, $c_2 = (8, 0) \in S_1$, where $\beta_{\mathrm{sq}} = 64 - 4 = 60$ and
  $\alpha = 1/4 \in (0, 1)$ gives $\mu_0^\alpha = (15/2, 0)$ satisfying
  $d(\mu_0^\alpha, \mu_0) = 15/2 < 60 = \beta_{\mathrm{sq}}$ while reversing customer $c_2$'s
  assignment ($d(c_2, \mu_0^\alpha)^2 = 1/4 < 4 = d(c_2, \mu_1)^2$).
- **Formalized statement**: Replacing the squared margin with the positive linear Euclidean
  distance margin $\rho \le \min (d(c_j, \mu_{k^*}) - d(c_j, \mu_k))$ repairs the triangle-
  inequality and $\min(\psi_{\alpha_0}, \rho)$ segment steps
  (`ball_subset_strictCentroidRegion_of_linear_margin`,
  `segment_mem_strictCentroidRegion_of_lt_min_psiAlpha0`, `strictCentroid_ball_subset_region`),
  establishing Theorem 1 unconditionally in both $\mathbb{R}^2$
  (`theorem1_infinite_optimal_centroids`) and $\mathbb{R}_{\ge 0}^2$
  (`theorem1_infinite_nonneg_optimal_centroids`).

### 4. Biconditional Cannot-Link Characterization for $K \ge 3$ Clusters

- **Source location**: `arXiv:2403.14013v1`, Section 5.2 (`paper.tex`, line 1103).
- **Note**: In the general discussion of constrained clustering, a pairwise cannot-link
  constraint on $(m, p)$ is stated as "$m$ is in $S_i$ if and only if $p$ is not in $S_i$". While
  equivalent to $\neg(m \in S_i \land p \in S_i)$ when $K = 2$
  (`cannotLinked_iff_mem_iff_notMem`), for any partition into $K \ge 3$ clusters at least one
  cluster contains neither $m$ nor $p$, making the biconditional unsatisfiable.
- **Counterexample**: `Papers.arxiv_2403_14013.not_exists_mem_iff_notMem_of_three_le`
  (`Papers/arxiv-2403.14013/RuinRecreate.lean`) proves that no pair $(m, p)$ satisfies
  $\forall k : \mathrm{Fin}\, K,\; m \in S_k \leftrightarrow p \notin S_k$ on any `K`-cluster
  partition with $3 \le K$.
- **Formalized statement**: `CannotLinked` is defined by $\forall k, \neg(m \in S_k \land p \in
  S_k)$, and `cannotLinked_of_isCCBCFeasible` proves that capacity-exceeding customer pairs are
  cannot-linked in every `IsCCBCFeasible` partition.

### 5. Integrality, Visit Multiplicity, and Fleet-Size Hypotheses in the Ruin-and-Recreate MILP

- **Source location**: `arXiv:2403.14013v1`, Section 5.3 (`paper.tex`, lines 1128–1136 and
  1226–1251, Eqs. (35)–(40) and preprocessing rules).
- **Note**: Three hypotheses used by the three arc-elimination rules in Section 5.3 are
  omitted or relaxed in Eqs. (35)–(40):
  1. **Integrality of $z_{ot}$ and Rule 2**: Table 2 defines $z_{ot}$ as
     binary, whereas Eq. (40) writes $z_{ot} \ge 0$ with $u_o, w_t \in \{0, 1\}$. Under
     $z_{ot} \ge 0$ alone, fractional solutions with $z_{ot} = 1/2$ and integer $u_o = w_t = 1$
     satisfy Eqs. (36)–(40) even when $\tau_o + \tau_t > Q$.
  2. **Boolean OR incidence vs. Rule 1**: Table 2 defines $\gamma_{iot} =
     1$ if customer $i$ belongs to $prl_o$ or $prr_t$. Under Boolean disjunction, joining two
     pieces that share customer $i$ still contributes $\gamma_{iot} z_{ot} = 1$ to Eq. (36).
  3. **Route-count bound vs. Rule 3**: The global capacity-gap rule $\mathcal{CG}_{ot} >
     \mathcal{CG}_{\mathrm{glob}} \implies z_{ot} = 0$ compares single-arc slack $Q - (\tau_o +
     \tau_t)$ against $K Q - \sum_{i=1}^N q_i$, which requires bounding the number of selected
     routes by $\sum_{o, t} z_{ot} \le K$ (not present in Eqs. (36)–(40)).
- **Counterexamples** (`Papers/arxiv-2403.14013/RuinRecreate.lean`):
  - `exists_strictly_fractional_z_half_feasible` and `elimRule2_fails_without_binary` construct a
    well-posed 4-customer instance where $z_{ot} = 1/2$ and $u_o = w_t = 1$ satisfy all
    constraints of Eqs. (36)–(40) on disjoint cut pieces with $\tau_{o_0 t_0} =
    3 > 2 = Q$.
  - `elimRule1_fails_for_or_incidence` constructs a well-posed 2-customer instance where
    overlapping cut pieces ($o_0 \cap t_0 \ne \emptyset$) satisfy all binary constraints of
    Eqs. (36)–(40) with $z_{o_0 t_0} = 1$.
  - `elimRule3_fails_without_count_bound` constructs a well-posed 4-customer instance where a
    binary solution on disjoint nonempty pieces satisfies Eqs. (36)–(40) while
    activating an arc with $\mathcal{CG}_{o_0 t_0} = 2 > 0 = \mathcal{CG}_{\mathrm{glob}}$.
- **Amended formulations**: `IsRuinRecreateBinaryFeasible` enforces $z_{ot} \in \{0, 1\}$, and
  `elimRule1_common_client_of_additive`, `elimRule2_capacity_of_binary`, and
  `elimRule3_capGap_of_count_le` prove all three preprocessing rules under their exact repaired
  hypotheses.

### 6. Implicit Domain and Formulation Conventions

- **Eq. (7) depot arc variables (`Formulations.lean`)**: Eq. (7) writes $x_{ij}^v \in \{0, 1\}$
  for $i, j \in \mathcal{C}$, whereas Eqs. (1)–(5) include depot arcs $x_{0j}^v$ and $x_{i0}^v$.
  `IsFlowFeasible` quantifies the binary condition over all nodes `i, j : Fin (n + 1)`
  (including depot `0`).
- **Eq. (10) vehicle reassignment (`FlowEquiv.lean`)**: Because the set-partitioning CVRP
  formulation (Eqs. (8)–(11)) bounds total selected routes by $\sum_{v,r} \theta_r^v \le
  \lvert \mathcal{V} \rvert$ (Eq. (10)) without a per-vehicle $\le 1$ constraint,
  `exists_isFlowFeasible_of_isSPPFeasible` reassigns selected routes to distinct vehicle indices
  so that the constructed flow `x` satisfies Eq. (3) ($\sum_{i=1}^N x_{0i}^v \le 1$) with equal
  objective value.
- **Eqs. (16)–(19) nonempty cluster hypothesis (`Clustering.lean`)**:
  `exists_isSPPClusteringFeasible_of_isClusteringFeasible` includes `hS_ne : ∀ k : Fin K,
  (S k).Nonempty`, ensuring distinctness of the `K` clusters in the finite set `C` so that
  Eq. (18) ($\sum_{T \in C} y_T = K$) holds.
- **Eq. (34) nonzero-distance guard (`Clustering.lean`)**: In `assignmentMetric_pos`,
  `assignmentMetric_lt_of_dist_lt`, and `assignmentMetric_lt_of_demand_lt`, the explicit guard
  `c ≠ μ` (respectively `c₂ ≠ μ`, `c₁ ≠ μ`) guarantees a strictly positive denominator `dist c μ`
  in Eq. (34) ($\mathcal{AM}(\mathscr{c}_i, S_k) = q_i / d(\mathscr{c}_i, \mu_k^c)$).

## Source & Attribution

- **Title**: *Towards a connection between the capacitated vehicle routing problem and the constrained centroid-based clustering*
- **Author(s)**: Abdelhakim Abdellaoui, Loubna Benabbou, Issmail El Hallaoui
- **Copyright**: Copyright © 2024 Abdelhakim Abdellaoui, Loubna Benabbou, Issmail El Hallaoui (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2403.14013 (`arXiv:2403.14013v1`); arXiv math.OC (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All declarations in this directory are isolated in `namespace Papers.arxiv_2403_14013` and
proved under standard Lean axioms without any external axioms or unproven hypotheses. Points in the
Euclidean plane are represented on `EuclideanSpace ℝ (Fin 2)` from `Mathlib`; cluster partitions
and within-cluster sums of squares reuse `ProbabilityTheory.IsClusterPartition` and
`ProbabilityTheory.partitionWCSS` from `PaperLib.Statistics.Clustering.KMeans`; and nearest-
centroid and strict-centroid regions connect directly to `Metric.voronoiCell`,
`Metric.openVoronoiCell`, and `Metric.openBisectorHalfSpace` from
`PaperLib.Probability.StochasticGeometry.VoronoiTessellation`.

The formalization covers all mathematical optimization models, definitions, theorems, proof
arguments, preprocessing rules, and worked analytical examples in Sections 3–5 of
`arXiv:2403.14013v1`. Purely empirical benchmark tables and runtime plots (the 500-instance
random sampling summary in Section 4.1 and the CPLEX computational study in Section 6) contain no
mathematical theorem statements and are outside the scope of formalization. Statement and
proof-step discrepancies repaired during formalization (together with their Lean counterexamples)
are documented in `## Formalization Notes`.

## Section-to-Module Mapping

| Paper Section | Content | Lean Module(s) | Key Declarations |
|:--- |:--- |:--- |:--- |
| Sections 3.1–3.2, 3.3 (Eq. (15)) | Planar coordinates, Euclidean distance, vehicle-flow CVRP MILP (Eqs. (1)–(7)), and set-partitioning CVRP MILP (Eqs. (8)–(11)) | `Formulations.lean`, `RouteIndicators.lean`, `FlowEquiv.lean` | `CVRPInstance`, `IsWellPosed`, `flowObjective`, `IsFlowFeasible`, `Route`, `sppObjective`, `IsSPPFeasible`, `exists_isFlowFeasible_of_isSPPFeasible`, `exists_isSPPFeasible_of_isFlowFeasible` |
| Sections 3.3, 4, 4.1 (Table 5), 5.2 | Centroid-based clustering (Eqs. (12)–(14)), set-partitioning clustering equivalence (Eqs. (16)–(19)), squared `withinss`, cluster-count lower bound $K_0$, assignment metric $\mathcal{AM}$, and benchmark instance $I^*$ | `Clustering.lean` | `clusterCentroid`, `clusteringLinearObj`, `clusteringWCSS`, `IsClusteringFeasible`, `IsCCBCFeasible`, `IsSPPClusteringFeasible`, `exists_isSPPClusteringFeasible_of_isClusteringFeasible`, `exists_isClusteringFeasible_of_isSPPClusteringFeasible`, `minVehicleBound_le_of_isCCBCFeasible`, `assignmentMetric`, `iStarInstance` |
| Sections 4.1–4.2 | Exploration rectangles $\mathcal{RC}_k$, nearest-centroid quadratic model (Eqs. (21)–(28)), Definition 1 (`IsStrictCentroid`, Eq. (29)), Theorem 1, openness/ball-margin stability, squared-distance convexity, and critical ray parameter $\alpha_0$ | `StrictCentroid.lean` | `explorationRect`, `nearestCentroidObj`, `IsCentroidAssignmentFeasible`, `IsStrictCentroid`, `strictCentroidRegion`, `isOpen_strictCentroidRegion`, `strictCentroid_ball_subset_region`, `theorem1_infinite_optimal_centroids`, `theorem1_infinite_nonneg_optimal_centroids`, `convexOn_dist_sq`, `criticalAlpha0_properties`, `segment_mem_strictCentroidRegion_of_lt_min_psiAlpha0` |
| Sections 4.1–4.2 (Examples & Optimality) | $K = 3$ equidistance and squared-$\beta$ counterexamples, depot-inclusive vs. customer-only $I^*$ exploration rectangles, strict nearest-centroid pairs on $I^*$, and global SPP optimality of `iStarCVRPClusters` | `StrictCentroidExamples.lean` | `exists_strictCentroid_equidistant_third`, `exists_squared_beta_counterexample`, `iStar_depotExplorationRect_contains_strict_optimal`, `iStar_explorationRect_violates_customer2`, `iStar_shifted_centroids_strict`, `iStar_nearestCentroid_closer_than_shifted`, `iStarCVRPClusters_isOptimalCVRPClusters`, `iStar_theorem1_witness` |
| Sections 5.2–5.3 | Must-link and cannot-link relations, route cutting and relinking, relinking MILP (Eqs. (35)–(40)), preprocessing arc-elimination Rules 1–3 with sharpness counterexamples, and $I^*$ re-optimization | `RuinRecreate.lean` | `MustLinked`, `CannotLinked`, `cannotLinked_of_isCCBCFeasible`, `cutRouteAt`, `relinkRoute`, `relinkCost_eq_add`, `IsRuinRecreateFeasible`, `IsRuinRecreateBinaryFeasible`, `exists_isSPPFeasible_of_isRuinRecreateBinaryFeasible`, `elimRule1_common_client_of_additive`, `elimRule2_capacity_of_binary`, `elimRule3_capGap_of_count_le`, `iStar_ruinRecreate_improves_ccbc` |
