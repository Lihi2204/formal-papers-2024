# Sum-of-norms regularized Nonnegative Matrix Factorization

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical theory, proximal-average operator formulas, block
coordinate descent updates, and rank-one spectral properties from *Sum-of-norms regularized
Nonnegative Matrix Factorization* (`arXiv:2407.00706v2`).

## Formalization Notes

1. **Cluster Upper Bound on $\mathrm{SON}_{2,1}(\mathbf{X})$ (`main.tex`, Section 2.1, lines 426–439, `arXiv:2407.00706v2`)**
   - **Note**: In Section 2.1, the display bounding $\mathrm{SON}_{2,1}(\mathbf{X})$ for an
     $r$-column matrix partitioned into $r^*$ clusters $C_1, \dots, C_{r^*}$ with centroids
     $\mathbf{c}_1, \dots, \mathbf{c}_{r^*}$ writes
     $$\sum_{(i,j) \in K_r} |C_i| |C_j| \|\mathbf{c}_i - \mathbf{c}_j\|_2
       \le \Big(\max_{i \in [r]} |C_i|\Big)\Big(\max_{i,j} \|\mathbf{c}_i - \mathbf{c}_j\|_2\Big)
         \sum_{(i,j) \in K_r} |C_j|
       \le \Big(\max_{i \in [r]} |C_i|\Big)\Big(\max_{i,j} \|\mathbf{c}_i - \mathbf{c}_j\|_2\Big) r.$$
     While $\sum_{j=1}^{r^*} |C_j| = r$, the double sum over unordered cluster pairs
     $1 \le i < j \le r^*$ sums each $|C_j|$ up to $r^* - 1$ times (and over ordered pairs
     $i \ne j$, $r^* - 1$ times), so the factor $r$ omits $(r^* - 1)$ whenever $r^* \ge 4$.
   - **Counterexample**: Take $r = r^* = 4$ singleton clusters ($|C_1| = |C_2| = |C_3| = |C_4| = 1$)
     with pairwise Euclidean distances $\|\mathbf{c}_i - \mathbf{c}_j\|_2 = 1$ for $i \ne j$
     (for instance $\mathbf{c}_k = \frac{1}{\sqrt{2}}\mathbf{e}_k \in \mathbb{R}^4$). Then
     $\sum_{1 \le i < j \le 4} |C_i||C_j|\|\mathbf{c}_i - \mathbf{c}_j\|_2 = \binom{4}{2} = 6$,
     whereas $(\max_i |C_i|)(\max_{i,j}\|\mathbf{c}_i - \mathbf{c}_j\|_2) r = 1 \cdot 1 \cdot 4 = 4 < 6$.
     Formalized in [`son21_cluster_upper_bound_counterexample`](Papers/arxiv_2407_00706/ClusterTheory.lean).
   - **Formalized statement**: Including the missing factor $r^* - 1$ (written $K - 1$ for $K$
     clusters) restores the inequality for all $K \ge 1$:
     $$\sum_{1 \le i < j \le K} |C_i| |C_j| \|\mathbf{c}_i - \mathbf{c}_j\|_2
       \le \frac{1}{2}\Big(\max_{1 \le i \le K} |C_i|\Big)
         \Big(\max_{1 \le i,j \le K} \|\mathbf{c}_i - \mathbf{c}_j\|_2\Big) r (K - 1),$$
     and twice this bound for the ordered pairwise sum `son21`. Formalized in
     [`son21_le_max_card_mul_max_dist_mul`](Papers/arxiv_2407_00706/ClusterTheory.lean) and
     [`son21Graph_le_max_card_mul_max_dist_mul`](Papers/arxiv_2407_00706/ClusterTheory.lean).
2. **Balanced-Cluster Recovery Predicate in Theorem 1 (`main.tex`, Section 2.2, lines 518–556, `arXiv:2407.00706v2`)**
   - **Note**: In the proof of Theorem 1, the paper states that every vertex $v$ has fewer than
     $r / r^*$ vertices disconnected from $v$ (so $|S(v)| \le \lceil r / r^* \rceil - 1$ when
     $r^* \mid r$), yielding minimum degree $r - \lceil r / r^* \rceil$ and edge count at least
     $\frac{r}{2}(r - \lceil r / r^* \rceil)$, while the accompanying prose refers to subsets of
     size at least $r / r^*$. Requiring connectivity for every subset $C$ of size
     $|C| \ge \lceil r / r^* \rceil$ (`RecoversBalancedClusters`) forces $|S(v)| \le \lceil r / r^* \rceil - 2$
     and degree $\ge r - \lceil r / r^* \rceil + 1$ whenever $\lceil r / r^* \rceil \ge 2$ (and
     is violated by the complete $r^*$-partite Turán graph, whose independent parts of size
     $r / r^*$ are disconnected).
   - **Formalized statement**: Theorem 1 (`card_edges_ge_irreducible`,
     `card_edges_ge_irreducible_real`) is formalized for all $1 \le r^* \le r$ (including $r = r^*$)
     under `RecoversBalancedClustersStrict` ($|C| \ge \lceil r / r^* \rceil + 1$), matching both
     the $\{v\} \cup T$ disconnection argument in the proof and the Turán sharpness witness
     `exists_turan_graph_sharp`. The non-neighbor and degree bounds under the stronger
     `RecoversBalancedClusters` condition are also proved via `RecoversBalancedClusters.toStrict`.

## Source & Attribution

- **Title**: *Sum-of-norms regularized Nonnegative Matrix Factorization*
- **Author(s)**: Andersen Ang, Waqas Bin Hamed, Hans De Sterck
- **Copyright**: Copyright © 2025 Andersen Ang, Waqas Bin Hamed, Hans De Sterck (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2407.00706 (`arXiv:2407.00706v2`); arXiv cs.LG (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All formalized definitions, lemmas, propositions, and theorems are proved under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`) inside `namespace Papers.arxiv_2407_00706`.
Empirical runtime and visualization benchmarks on synthetic, Swimmer, Jasper Ridge, and Urban
datasets in Section 5 are outside the formalization scope, while the
analytical results in Section 5 (Proposition 1 and the algebraic vs.
nonnegative rank separation $\mathrm{rank}(\mathbf{Z}) = 3 < 4 = \mathrm{rank}_+(\mathbf{Z})$ for
the synthetic matrix $\mathbf{Z}$) are formalized completely.

## Section-to-Module Mapping

- **Section 1 (Problem Formulation & Regularizers)** —
  [`Papers/arxiv_2407_00706/Defs.lean`](Papers/arxiv_2407_00706/Defs.lean):
  - Exact NMF (`IsExactNMF`), nonnegative rank (`nonnegRank`), and rank-one outer-product expansion
    `mul_eq_sum_colVec_mul_rowVec` (Eq. (NMF($\mathbf{M}, r$))).
  - Frobenius norm (`frobeniusNormSq`, `frobeniusNorm`), column-wise $\ell_{p,q}$ norm
    (`matrixLpqNorm`, `matrixL21Norm`, `matrixL20Norm`), and sum-of-norms regularizers (`son21`,
    `son21Graph`, `son20`, `son20Unordered`, `son22Sq`) with `son21_eq_two_mul_son21Graph`.
  - Unit sub-simplex $\Delta^r$ (`subSimplex`), Euclidean metric projection (`projSubSimplex`),
    equality-simplex scaling rigidity (`eq_one_of_eqSimplex_diag_mul`), and the $\mathrm{SON}$-NMF
    objectives (`sonNmfObj`, `sonNmfObjEReal`, Eq. (SON-NMF)).
- **Section 2.1 (Cluster Decomposition & Lemma 1)** —
  [`Papers/arxiv_2407_00706/ClusterTheory.lean`](Papers/arxiv_2407_00706/ClusterTheory.lean):
  - Cluster decomposition identities `son21_eq_sum_clusterCard`, `son20_eq_sum_clusterCard`, and
    `son20_eq_sq_sub_sum_sq`.
  - Repaired cluster upper bound `son21_le_max_card_mul_max_dist_mul` and counterexample
    `son21_cluster_upper_bound_counterexample` to `main.tex:439` (see `## Formalization Notes`).
  - Lemma 1: maximal cluster imbalance $(n - K + 1, 1, \dots, 1)$
    minimizes $\mathrm{SON}_{2,0}$ (`son20_ge_maximal_imbalance`,
    `exists_matrix_son20_eq_maximal_imbalance` for all $m, n, K \ge 1$ with $K \le n$).
- **Section 2.2 (Graph Irreducibility of SON Complexity)** —
  [`Papers/arxiv_2407_00706/GraphIrreducibility.lean`](Papers/arxiv_2407_00706/GraphIrreducibility.lean):
  - Lemma 2: cluster-cut perturbation impossibility for disconnected
    induced subgraphs (`not_cluster_recovery_of_disconnected_part`).
  - Lemma 3: complete-graph characterization `allPartitionsConnected_iff_eq_top` for
    $2 \le r^* \le r - 1$, together with boundary cases $r^* = 1$ and $r^* = r$.
  - Theorem 1: irreducible minimum edge count
    $\frac{r}{2}(r - \lceil r / r^* \rceil)$ for all $1 \le r^* \le r$
    (`card_edges_ge_irreducible`, `card_edges_ge_irreducible_real` under
    `RecoversBalancedClustersStrict`) and sharpness on complete $r^*$-partite Turán graphs
    (`exists_turan_graph_sharp`).
  - Lemma 4: asymptotic reduction factor `tendsto_reductionFactor`
    ($\lim_{r \to \infty} R(r; r^*) = 1 / r^*$) and evaluation at $(1000, 25)$.
- **Section 4.1 & Section 4.2 Lemmas (Proximal Average)** —
  [`Papers/arxiv_2407_00706/ProximalAverage.lean`](Papers/arxiv_2407_00706/ProximalAverage.lean):
  - Moreau–Yosida envelope and proximal operator characterization for extended-real closed proper
    convex functions $f \in \Gamma_0(\mathbb{R}^m)$ (`moreauEnv`, `proxOp`,
    `coe_moreauEnv_eq_iInf`, `moreauEnv_eq_sInf`, `eq_proxOp_iff`, Eq. (8)).
  - Extended-real proximal average envelope and proximal operator identities
    (`moreauEnv_proximalAverage`, `proxOp_proximalAverage`), finite proximal average
    (`finiteProxAvg`), bridge to `VariationalAnalysis.proximalAverage`
    (`coe_finiteProxAvg_eq_proximalAverage`), Moreau envelope additivity
    (`moreauEnv_finiteProxAvg`), Algorithm 2 proximal operator step identity
    (`proxOp_finiteProxAvg`), approximation sandwich
    $0 \le \psi(\mathbf{x}) - A(\mathbf{x}) \le \frac{\mu}{2}\sum_i \alpha_i M_i^2$
    (`finiteProxAvg_le_weightedSumFn`, `weightedSumFn_sub_finiteProxAvg_le`), and
    $2\varepsilon$-suboptimality transfer (`two_eps_minimizer_of_eps_minimizer_proxAvg`,
    Eq. (#)).
  - Closed-form proximal operators: positive scaling on $\Gamma_0(\mathbb{R}^m)$ (`proxOp_smul`,
    `proxOp_coe_smul`, Lemma 5), shifted Euclidean norm (`proxOp_norm_sub`, Lemma 6), and
    coordinatewise median for the negative-part $\ell_1$ penalty (`proxOp_negPartL1`,
    `proxOp_negPartL1_eq_median`, Lemma 7).
- **Sections 3, 4.2 & 5** —
  [`Papers/arxiv_2407_00706/AlgorithmAndRankOne.lean`](Papers/arxiv_2407_00706/AlgorithmAndRankOne.lean):
  - $\mathbf{H}$-subproblem quadratic expansion (`half_norm_sq_mulVec_sub_eq`), gradient
    (`hasGradientAt_half_norm_sq_mulVec_sub`), projected gradient matrix step onto $\Delta^r$
    (`hSubproblemStep_colVec_eq`, `hasSimplexCols_hSubproblemStep`), and singularity of
    $\mathbf{W}^\top\mathbf{W}$ under duplicate/multicollinear columns
    (`not_isUnit_transpose_mul_self_of_col_eq`).
  - Column-wise $\mathbf{W}$-subproblem decomposition (`half_frobeniusNormSq_sub_eq_col`),
    gradient-step simplification (`wSubproblem_grad_step_eq`), and proximal-average update
    (`proxAvgWColUpdate_eq_weighted_proxOp`, `bcdSonNmfStep`, Algorithms 1 and 3).
  - Proposition 1: leading nonnegative eigenvector characterization of
    $\mathbf{M}\mathbf{M}^\top$ for rank-one NMF (`mul_transpose_mulVec_leading_eigenvector`,
    `rayleigh_mul_transpose_le_frobeniusNormSq`, `leading_eigenvector_mul_transpose_eq_smul`).
  - Synthetic $4 \times 4$ benchmark matrix $\mathbf{Z}$ (`syntheticZ_rank_eq_three`,
    `syntheticZ_nonnegRank_eq_four`).
