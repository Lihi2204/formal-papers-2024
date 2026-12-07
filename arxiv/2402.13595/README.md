# A Cutting Plane Algorithm for Globally Solving Low Dimensional k-Means Clustering Problems

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of `arXiv:2402.13595v1` (`arXiv:2402.13595v1`).

## Formalization Notes

The notes below record two mathematical statement discrepancies encountered when formalizing the compiled
preprint `k-means.tex` (`arXiv:2402.13595v1`, submitted 2024-02-21),
together with their Lean counterexamples on a non-degenerate clustering instance ($d = 1$, $n = 3$,
$k = 2$ with distinct data points $x_1 = 0$, $x_2 = 1$, $x_3 = 3$) and the corresponding repaired
statements.

---

### 1. Cutting-Plane Inequality Orientation Between Eqs. (8b)/(11) and Eq. (12)

- **Compiled source location (`arXiv:2402.13595v1`)**: Section 2.2, Eq. (8b) (`k-means.tex`, line
  253), Eq. (11) and surrounding text (`k-means.tex`, lines 284–288), Algorithm 1 (`k-means.tex`,
  line 319), and Section 3 (`k-means.tex`, line 363), compared with Section 2.2 (`k-means.tex`,
  line 292) and Section 3, Eq. (12) (`k-means.tex`, line 338).
- **Note**: Eq. (8b) writes the outer-approximation constraints in upper-bound half-space
  form $\langle A_r, Z \rangle \le b_r$, while lines 284–288 set $A_{N+1} := \mathcal{D}_N$ and
  $$b_{N+1} := \min_{\Gamma \in \overline{\mathcal{A}}} \langle \mathcal{D}_N, \mathcal{X}\Gamma \rangle,$$
  and line 363 writes $\langle A_{N+1}, Z \rangle \le b_{N+1}$. Because $b_{N+1}$ is the minimum of
  $\langle \mathcal{D}_N, Z \rangle$ over $Z \in \mathcal{F}$, every feasible point $Z \in \mathcal{F}$
  satisfies $\langle \mathcal{D}_N, Z \rangle \ge b_{N+1}$ (as written on line 292 and in Eq. (12),
  $\langle \nabla F_{Z_N}, Z - \hat{Z} \rangle \ge 0$), whereas any outer-approximation minimizer
  $Z_N$ with positive optimality gap $F(\hat{Z}_N) - F(Z_N) > 0$ satisfies
  $\langle \mathcal{D}_N, Z_N \rangle < b_{N+1}$ by concavity of $F$. Substituting un-negated
  $(A_{N+1}, b_{N+1}) = (\mathcal{D}_N, b_{N+1})$ directly into $\langle A_{N+1}, Z \rangle \le b_{N+1}$
  therefore keeps $Z_N \notin \mathcal{F}$ feasible while excluding points of $\mathcal{F}$ with
  $\langle \mathcal{D}_N, Z \rangle > b_{N+1}$. In the $\le$-convention of Eq. (8b), the normal and
  right-hand side correspond to $(-\mathcal{D}_N, -b_{N+1})$ (matching the negated cost vector in
  Section 4.6, line 411).
- **Lean counterexample**: `Papers.arxiv_2402_13595.erratum_unnegated_cut_sign_counterexample` in
  `Papers/arxiv_2402_13595/CuttingPlane.lean` proves on `benchmarkData` ($d = 1$, $n = 3$, $k = 2$,
  data points $0, 1, 3$ with optimal $2$-means value $1/2$) that for every initial relaxed minimizer
  $Z_0 \in B$ and every binary LP minimizer $\Gamma_0 \in \mathcal{A}$, $Z_0 \notin \mathcal{F}$
  strictly satisfies the un-negated inequality $\langle \mathcal{D}_0, Z_0 \rangle < b_1$ while
  there exists $Z_{\mathrm{feas}} \in \mathcal{F}$ with $b_1 < \langle \mathcal{D}_0, Z_{\mathrm{feas}} \rangle$.
- **Formalized statement**: `Papers.arxiv_2402_13595.SatisfiesGradientCut` adopts Eq. (12),
  $\langle \mathcal{D}_N, Z - \mathcal{X}\Gamma_N \rangle \ge 0$ (equivalently
  $\langle -\mathcal{D}_N, Z \rangle \le -\langle \mathcal{D}_N, \mathcal{X}\Gamma_N \rangle$ via
  `satisfiesGradientCut_iff_neg_frobInner_le`), under which outer containment
  (`satisfiesGradientCut_of_mem_projectedFeasibleSet`), strict separation
  (`not_satisfiesGradientCut_of_lt`), and global zero-gap convergence (`tendsto_algGap_zero`) hold.

---

### 2. Omitted Assignment Marginal Constraints in the Section 5 MINLP Display

- **Compiled source location (`arXiv:2402.13595v1`)**: Section 5.1.1, displayed MINLP formulation
  (`k-means.tex`, lines 501–508).
- **Note**: The displayed MINLP restatement minimizes $\langle \alpha, \Gamma \rangle$
  subject to $\|x_i - y_j\|^2 \le \alpha_{i,j}$, $\Gamma \in \{0, 1\}^{n \times k}$,
  $\alpha \in [0, \max_{i,j} \|x_i - x_j\|^2]^{n \times k}$, and coordinate box bounds on $y$,
  without writing the assignment marginal constraints $\Gamma \mathbf{1} = \mathbf{1}$ and
  $\Gamma^T \mathbf{1} \ge \mathbf{1}$ ($\Gamma \in \mathcal{A}$). Over bare
  $\Gamma \in \{0, 1\}^{n \times k}$, the zero matrix $\Gamma = 0$ is feasible and yields objective
  value $0$ even when the $k$-means optimum is strictly positive.
- **Lean counterexample**: `Papers.arxiv_2402_13595.erratum_minlp_omitted_assignment_counterexample`
  in `Papers/arxiv_2402_13595/AcceleratingCuts.lean` (`IsMinlpDisplayFeasible`) shows on the
  $3$-point dataset $x = (0, 1, 3)$ in $\mathbb{R}^1$ with $k = 2$ that the true $2$-means optimal
  value is $1/2 > 0$, whereas the displayed constraint set admits $\Gamma = 0$ and has infimum $0$.
- **Formalized statement**: Restoring $\Gamma \in \mathcal{A}$ (`Papers.arxiv_2402_13595.IsMinlpFeasible`)
  yields exact attainment and optimal-value agreement with the $k$-means problem for all
  $1 \le k \le n$ (`exists_minlp_min_eq_kMeansOptVal`, `sInf_minlp_eq_kMeansOptVal`), with both the
  centroid coordinate box and the $\max_{p,q} \|x_p - x_q\|^2$ upper bound on $\alpha_{i,j}$ verified
  via convex-hull containment of optimal centroids (`convexHull_dataPoints_bounds`).

---

### Minor Typographical Notes (Non-Substantive)

- Section 3, line 340 writes $F(Z) = c_0 - \sum_j \|C z_j\| / D^T z_j$ as a shorthand reminder for
  the squared-norm objective $c_0 - \sum_{j=1}^k \|C z_j\|^2 / (D z_j)$ of Eqs. (7a) and (8a).
- Section 4.1, line 380 writes $A_j - e_j \mathbf{1}^T$ in inline prose for the definition
  $A_j = e_j \mathbf{1}^T$ (`marginalCutMatrix`).
- Section 4.6, lines 411 and 425–428 mix the negated-normal sign $c = -(\mathrm{vec}(\mathcal{X}^T A_N); 0_k)$
  with $s_{B'} = V \mathrm{vec}(A_N)$ and write $0_{(m+1)k,k}$ for the $k \times (d+1)k$ zero block
  in $\binom{I_k \otimes \mathcal{X}^T}{0}$; `stdLpCost` and `stdLpCost_neg` bridge both sign
  conventions cleanly.

## Source & Attribution

- **Title**: *A cutting plane algorithm for globally solving low dimensional k-means clustering problems*
- **Author(s)**: Martin Ryner, Jan Kronqvist, Johan Karlsson
- **Copyright**: Copyright © 2024 Martin Ryner, Jan Kronqvist, Johan Karlsson (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2402.13595 (`arXiv:2402.13595v1`, submitted 2024-02-21); arXiv math.OC (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

Every formalizable mathematical definition, reformulation, algorithm step, proposition, remark,
convergence theorem, acceleration cut, linear-programming sensitivity construction, local-search
property, least-squares projection scheme, and mixed-integer nonlinear programming (MINLP)
restatement in `arXiv:2402.13595v1` is formalized and proved under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`), without custom axioms or external pillar assumptions.
All paper-specific declarations reside inside `namespace Papers.arxiv_2402_13595`.

In Section 5 (*Numerical Results*), the mathematical MINLP restatement is formalized in full
(`IsMinlpFeasible`, `exists_minlp_min_eq_kMeansOptVal`, `sInf_minlp_eq_kMeansOptVal`), whereas the
Matlab/OpenCL/Gurobi timing tables and simulated Gaussian and MNIST scatter plots are empirical
computational benchmarks outside formal theorem scope. Two notation/constraint discrepancies in the
compiled preprint are documented with concrete counterexamples and amended statements in
`## Formalization Notes`.

## Section-to-Module Mapping

| Paper Section (`k-means.tex`) | Lean Module | Key Formalized Results |
|:--- |:--- |:--- |
| §1.1 Background, Eq. (1); §2.1 Concave problem, Eqs. (2)–(5), Proposition 2.1, Remark 2.2 | `Papers/arxiv_2402_13595/Formulation.lean` | Euclidean data clouds (`dataPoint`, `dataNormSqSum`); binary and relaxed assignment polytopes (`assignmentSet`, `relaxedAssignmentSet`, `minSizeAssignmentSet`, `relaxedMinSizeAssignmentSet`); total-unimodularity convex-hull and extreme-point exactness (`convexHull_minSizeAssignmentSet`, `extremePoints_relaxedMinSizeAssignmentSet`); completion of squares (`kMeansJointObj_eq_completed_sq`), perspective concavity (`concaveOn_concaveAssignObj`), and equivalence of Eqs. (1), (2), (4), and (5) (`exists_binary_min_kMeans_and_relaxed`, `exists_binary_min_minSize_and_relaxed`). |
| §2.2 Lifted space & local gradient, Eqs. (6)–(7), Eq. (10); §3 Eq. (13) | `Papers/arxiv_2402_13595/Formulation.lean` | Lifted $(d+1)\times k$ space (`liftedData`, `projCoord`, `projCountMat`, `projectedFeasibleSet`, `liftedObjective`), Fréchet derivative (`hasFDerivAt_liftedObjective`, `localGradient`), Euler degree-1 homogeneity, Bregman divergence identity (`liftedObjective_bregman_eq`), and global first-order concave overestimator (`liftedObjective_le_add_frobInner_localGradient`). |
| §2.2 Outer-approximation simplex, LP cuts & Algorithm 1, Eqs. (8)–(9), Eq. (11); §3 Convergence, Theorem 3.1, Eqs. (12)–(14) | `Papers/arxiv_2402_13595/CuttingPlane.lean` | Outer polyhedra (`outerPolytope`) and initial bounding simplex (`boundingSimplex`, `isCompact_boundingSimplex`, `one_le_countPart_of_mem_boundingSimplex`, `exists_localGradient_norm_bound_on_boundingSimplex`); LP cut subproblem (`lpCutVal`, `exists_binary_isLpCutMinimizer`, `SatisfiesGradientCut`); cut separation and global-optimality criteria (`not_satisfiesGradientCut_of_lt`, `isGlobalOpt_of_mem_projectedFeasibleSet`); general smooth concave convergence (`tendsto_smoothConcave_gap_zero`); Algorithm 1 trajectory and Theorem 3.1 (`tendsto_algGap_zero`, `eventually_algBestAssign_optimal`, `exists_algTermination_of_pos`). |
| §4.1–§4.5 Accelerating cuts & branching; §5 MINLP restatement | `Papers/arxiv_2402_13595/AcceleratingCuts.lean` | Fixed marginal affine flat and dimension reduction by $d + 1$ (`marginalAffineFlat`, `finrank_marginalZeroSubspace`); cluster-ordering symmetry breaking (`symmetryBrokenSet`, `adjacentSymmetryBrokenSet_eq_symmetryBrokenSet`, `sInf_symmetryBroken_eq_kMeansOptVal`); spatial hyperplane branching with overlap (`branchLeft`, `branchRight`, `sInf_eq_min_sInf_branch`); centroid convex-hull and box cuts (`optimalCentroid_mem_convexHull_dataPoints`, `centroidBoxSet`); integer cardinality bounds and rounded extreme-point cuts (`exists_nat_clusterCard_bounds_of_mem_assignmentSet`, `roundedCountBoxSet`); MINLP equivalence (`IsMinlpFeasible`, `exists_minlp_min_eq_kMeansOptVal`, `sInf_minlp_eq_kMeansOptVal`). |
| §4.6 Tight LP sensitivity cuts; §4.7 Local optimum & search; §4.8 Least-squares projection | `Papers/arxiv_2402_13595/SensitivityAndLeastSquares.lean` | Kronecker standard-form LP representation (`stdLpMatrix`, `isPrimalFeasible_stdLp_iff`), basis reduced-cost sensitivity operator $V$ (`reducedCostSensitivityOp`), canonical assignment basis (`assignmentBasis`), and tight-cut perturbations (`IsTightCutPerturbation`, `isMinOn_perturbed_of_nonneg_nonbasisReducedCost`); first-order necessary stationarity (`isStationaryAssignment_of_isLocalMinOn`) and monotone local search (`concaveAssignObj_le_of_isLocalSearchStep`, `exists_isStationaryAssignment_of_binary_localSearch`); Frobenius projection onto $\mathcal{F}$ (`existsUnique_isLeastSquaresProj`, `SatisfiesLeastSquaresCut`) and sequential-compactness convergence (`tendsto_leastSquares_projDist_zero`, `tendsto_leastSquares_gap_zero`). |
| Canonical carrier bridges (`TauCeti.Analysis.Matrix.Frobenius` & `PaperLib.Statistics.Clustering.KMeans`) | `Papers/arxiv_2402_13595/CanonicalBridges.lean` | Frobenius inner-product/norm/trace/isometry/Fréchet bridges (`frobInner_eq_inner`, `inner_eq_trace_transpose_mul`, `frobNorm_eq_norm`, `toEuclideanMatIsometry`, `frobInnerCLM_apply_eq_innerSL`, `hasFDerivAt_liftedObjective_euclidean_innerSL`, `satisfiesGradientCut_iff_inner`, `isLeastSquaresProj_iff_inner_le_zero`, `satisfiesLeastSquaresCut_iff_inner`); assignment-matrix/partition round-trips (`labelToAssignMat`, `assignClusters`, `partitionToAssignMat`, `isClusterPartition_assignClusters`), `Finset.centroid` and `partitionWCSS` equalities (`optimalCentroid_eq_centroid_assignClusters`, `concaveAssignObj_eq_partitionWCSS_assignClusters`), `kMeansOptVal_eq_sInf_partitionWCSS`, and Algorithm 1 `partitionWCSS` optimality (`eventually_algBestAssign_partitionWCSS_optimal`). |
