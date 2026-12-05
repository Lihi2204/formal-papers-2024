# Decentralized Neural Networks for Robust and Scalable Eigenvalue Computation (`arXiv:2409.06746v1`)

## Formalization Notes

The notes below record mathematical discrepancies identified in
Ronald Katende, *"Decentralized Neural Networks for Robust and Scalable Eigenvalue Computation"*
(`arXiv:2409.06746v1`, `Distributed_NN_Eigen_Paper.tex`), together
with their standard-Lean-axioms formal refutations and external algorithmic modifications.

### 1. Neighbor-Difference Update vs. Matrix Recurrence & Theorem 1 (§2.2.2, §4.1)

- **Source location (`arXiv:2409.06746v1`)**:
  - `Distributed_NN_Eigen_Paper.tex:108–111` (§2.2.2), `147–149` (§3.2), `168–170` (§3.3
    Algorithm 1), and `192–225` (§4.1 Assumptions (i)–(iii) & Theorem 1).
- **Description**:
  1. The componentwise update (`lines 110, 148, 169, 218`)
     $$\lambda_j^{(i, k+1)} =
       f_{\theta_i}(\mathbf{A}^{(i)})_j +
       \sum_{l \in \mathcal{N}_i} \alpha_{il}\left(\lambda_j^{(l, k)} - \lambda_j^{(i, k)}\right)$$
     under $\sum_{l \in \mathcal{N}_i} \alpha_{il} = 1$ (`line 194`) expands to
     $\boldsymbol{\lambda}_j^{(k+1)} = (\mathbf{W} - \mathbf{I})\boldsymbol{\lambda}_j^{(k)} + \mathbf{f}_j$
     (`Papers.arxiv_2409_06746.localDiffUpdateStep_eq_matrixConsensusStep_sub`), whereas
     `line 221` writes $\boldsymbol{\lambda}_j^{(k+1)} = \mathbf{W}\boldsymbol{\lambda}_j^{(k)} + \mathbf{f}_j$.
  2. On any connected bipartite graph such as $C_{10}$ with literal Assumption (iii) weights
     $\alpha_{il} = 1/2$ on edges (`line 194`), $\mathbf{W} - \mathbf{I}$ has eigenvalue $-2$
     so `localDiffUpdateIterate` amplifies alternating initial errors as $2 \cdot 2^k \to \infty$,
     and `matrixConsensusIterate` keeps constant non-zero consensus error $e_{\max}^{(k)} = 2$
     because $\mathbf{W}$ has eigenvalue $-1$ ($\mathrm{SLEM} = 1$).
  3. Even when $\mathbf{W}$ is a strict spectral contraction (e.g., $\mathbf{W} = \mathbf{I} - \frac{1}{10}\mathbf{L}_{C_{10}}$),
     Assumptions (i)–(iii) do not require $f_{\theta_i}(\mathbf{A}^{(i)})_j$ to agree across agents,
     so the inhomogeneous residue $e_2(\mathbf{f}_j)/(1 - \rho)$ in `line 224` prevents
     $e^{(k)} \to 0$ and violates $e^{(k)} \le \rho^k e^{(0)}$ (`line 211`).
- **Formal refutations (`Papers/arxiv_2409_06746/Convergence.lean`, standard Lean axioms)**:
  - `Papers.arxiv_2409_06746.thm1_refuted_localDiffUpdate`
  - `Papers.arxiv_2409_06746.thm1_refuted_matrixConsensus_bipartite`
  - `Papers.arxiv_2409_06746.thm1_refuted_matrixConsensus_nonconstant_predictor`
- **Sound sub-claim & external repair**:
  - The inhomogeneous proof-line bound (`line 224`) holds and is formalized in
    `Papers.arxiv_2409_06746.l2ConsensusError_matrixConsensusIterate_le_add_const`; homogeneous
    decay under the extra constant-predictor hypothesis $e_2(\mathbf{f}) = 0$ and a strict
    spectral gap is proved in `Papers.arxiv_2409_06746.erratumRepair_consensus_of_constant_predictor_l2`.

### 2. Linear Mean Drift in Corollary 1 & Theorem 2 (§4.1–§4.2)

- **Source location (`arXiv:2409.06746v1`)**:
  - `Distributed_NN_Eigen_Paper.tex:227–270` (§4.1 Corollary 1) and `281–295` (§4.2 Theorem 2).
- **Description**:
  1. In Corollary 1's proof (`lines 244–259`), subtracting $\lambda_j^* \mathbf{1}$ from the
     matrix recurrence $\boldsymbol{\lambda}_j^{(k+1)} = \mathbf{W}_k \boldsymbol{\lambda}_j^{(k)} + \mathbf{f}_j$
     with doubly stochastic $\mathbf{W}_k$ actually gives
     $\mathbf{e}_j^{(k+1)} = \mathbf{W}_k \mathbf{e}_j^{(k)} + \lambda_j^* \mathbf{1} + \boldsymbol{\epsilon}$
     with $\boldsymbol{\epsilon} = \mathbf{f}_j - \lambda_j^* \mathbf{1}$, omitting the forcing term
     $\lambda_j^* \mathbf{1}$.
  2. Consequently, for any doubly stochastic $\mathbf{W}$ and positive eigenvalue $\lambda_j^* > 0$
     (Assumption 1), the inter-agent mean drifts linearly as
     $\bar{\lambda}_j^{(k)} = \bar{\lambda}_j^{(0)} + k \bar{f}_j \to +\infty$
     (`agentMean_matrixConsensusIterate`), even for exact zero-variance estimators
     $\mathbf{f} = \lambda_j^* \mathbf{1}$. Likewise, literal eq. 241 (`localDiffUpdateIterate`)
     diverges at rate $2^k$. Hence both Corollary 1 (`line 234`) and Theorem 2 (`line 284`)
     fail under Assumptions (i)–(iv).
- **Formal refutations (`Papers/arxiv_2409_06746/ErrorAnalysis.lean`, standard Lean axioms)**:
  - `Papers.arxiv_2409_06746.cor1_refuted_matrixConsensus_general`,
    `Papers.arxiv_2409_06746.cor1_refuted_matrixConsensus`,
    `Papers.arxiv_2409_06746.cor1_refuted_localDiffUpdate`.
  - `Papers.arxiv_2409_06746.thm2_refuted_matrixConsensus_general`,
    `Papers.arxiv_2409_06746.thm2_refuted_matrixConsensus`,
    `Papers.arxiv_2409_06746.thm2_refuted_localDiffUpdate`.
- **Sound sub-claim & external repair**:
  - The proof-line triangle decomposition (`line 291`) is proved in
    `Papers.arxiv_2409_06746.estimationError_le_l2ConsensusError_add_abs_agentMean_sub`.
  - Replacing the undamped additive forcing with an external convex-combination update
    $\boldsymbol{\lambda}_j^{(k+1)} = (1 - \gamma)\mathbf{W}\boldsymbol{\lambda}_j^{(k)} + \gamma \mathbf{f}_j$
    (`γ ∈ (0, 1)`, `dampedConsensusStep`) or pure consensus initialized at $\mathbf{f}$ restores
    convergence to $\lambda_j^*$ (`erratumRepair_dampedConsensus_exact_convergence`,
    `erratumRepair_dampedConsensus_asymptotic_consistency`,
    `erratumRepair_dampedConsensus_estimation_error_bound`, `erratumRepair_pureConsensus_init_f`).

### 3. Random Link Failures, Union-Graph Cesàro Limit & Theorem 4 (§4.4)

- **Source location (`arXiv:2409.06746v1`)**:
  - `Distributed_NN_Eigen_Paper.tex:319–369` (§4.4 Theorem 4).
- **Description**:
  1. Under the matrix recurrence (`line 358`) and genuine infinite-product Bernoulli link failures
     on `linkFailureMeasure` (`BernoulliFailures.lean`), the exact expected dynamics (`eq. 364`)
     suffer the same unbounded linear drift $\mathbb{E}[\boldsymbol{\lambda}^{(k)}] = 3k\mathbf{1} \to +\infty$,
     even when $p_{\mathrm{fail}} = 1/2 < 1$ and $\overline{\mathbf{W}}_k$ is a strict mean-zero
     contraction. Literal eq. 355 (`localDiffUpdateIterate`) diverges at rate $2^k$ even with zero
     link failures.
  2. Additionally, union-graph connectivity $\mathcal{G}^\infty = \bigcup_{t=0}^\infty \mathcal{G}_t$
     (`line 350`) with adapted doubly stochastic matrices $\mathbf{W}_t$ (`line 352`) does not
     preclude graphs disconnecting after step $0$ (e.g., $\mathcal{G}_0 = C_{10}$,
     $\mathcal{G}_{t+1} = \bot$, $\mathbf{W}_{t+1} = \mathbf{I}$), in which case the Cesàro limit
     $\overline{\mathbf{W}}^\infty = \mathbf{I}$ has eigenvalue $1$ with full multiplicity $10$
     (counterexample to `line 365`) and pure consensus freezes at consensus error $6/5 > 0$.
- **Formal refutations (`Papers/arxiv_2409_06746/Robustness.lean`, standard Lean axioms)**:
  - `Papers.arxiv_2409_06746.thm4_refuted_expected_mean_drift_general`
  - `Papers.arxiv_2409_06746.thm4_refuted_expected_mean_drift`
  - `Papers.arxiv_2409_06746.thm4_refuted_localDiffUpdate_failures`
  - `Papers.arxiv_2409_06746.thm4_refuted_unionGraph_cesaro_freeze`
- **External repair**:
  - Anchored time-varying expected dynamics (`timeVaryingDampedIterate`) converge exponentially in
    expectation when each $\overline{\mathbf{W}}_k$ contracts (`erratumRepair_dampedConsensus_robust_expectation`).

### 4. Submatrix Dimension & Estimator Index Notation (§2.1.1, §4.1, §4.3)

- **Source location (`arXiv:2409.06746v1`)**:
  - `Distributed_NN_Eigen_Paper.tex:77` (§2.1.1), `199` (§4.1 Assumption 4), `309` (§4.3).
- **Description**:
  - Section 2.1.1 writes row-partitioned blocks as $\mathbf{A}^{(i)} \in \mathbb{R}^{k_i \times n}$,
    while Section 4.3 refers to neural network inputs of square size $n_i \times n_i$. Both
    `RowPartition.rowSubmatrix` ($k_i \times n$) and `RowPartition.principalSubmatrix` ($k_i \times k_i$)
    are formalized in `Defs.lean`.
  - Assumption 4 (`line 199`) writes $\mathbb{E}[f_{\theta_i}(\mathbf{A}^{(i)})] = \lambda_i^*$
    whereas Corollary 1 (`line 230`) and Theorem 2 (`line 278`) index the target eigenvalue by $j$
    as $\lambda_j^*$.

## Source & Attribution

- **Title**: *Decentralized Neural Networks for Robust and Scalable Eigenvalue Computation*
- **Author(s)**: Ronald Katende
- **Copyright**: Copyright © 2024 Ronald Katende (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2409.06746 (`arXiv:2409.06746v1`); arXiv cs.LG (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This directory contains a formalization of the mathematical definitions, constructions,
sound propositions and theorems, and formal refutations of `arXiv:2409.06746v1` inside
`namespace Papers.arxiv_2409_06746`, verified under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

All sound definitions, §§2–3 neural-network training constructions, the Theorem 1 proof-line
inhomogeneous bound (`line 224`), the §4.2 proof-line error decomposition (`line 291`), Theorem 3
(`§4.3` per-iteration FLOP and communication complexity), §4.5 centralized comparisons, the §4.4
infinite-product Bernoulli link-failure probability model (`eq. 361`, `eq. 364`), Remark 1
adaptive reliability weights, and a concrete 10-agent joint non-vacuity verification are proved
under standard Lean axioms. Four headline convergence claims in the preprint (**Theorem 1**,
**Corollary 1**, **Theorem 2**, and **Theorem 4**) do not hold under the paper's stated update
rules and assumptions and are therefore disproved in Lean under standard Lean axioms; external
damped/anchored algorithmic modifications are separated strictly under the `erratumRepair_*`
prefix (see `## Formalization Notes`).

All declarations are stated on canonical `Mathlib` and `PaperLib` carriers:
- `Matrix n n ℝ`, `Matrix.IsHermitian`, `Matrix.PosDef`, `Module.End.HasEigenvalue`, and
  `Matrix.IsHermitian.eigenvalues` for real/complex eigenvalues of symmetric positive definite
  matrices and their partitioned submatrices;
- `NeuralNetwork.AffineLayer`, `NeuralNetwork.ANNChain`, `NeuralNetwork.ANN`,
  `NeuralNetwork.sqErrorLoss`, and `Real.softplus` (`PaperLib.NumericalAnalysis.NeuralNetwork`)
  for differentiable two-layer eigenvalue approximations, Fréchet gradient descent, and arithmetic
  FLOP counts;
- `Asymptotics.IsBigO` and `Asymptotics.IsLittleO` (`Mathlib`) for $O(n_i^2)$, $O(1)$, and
  $o(n^3)$ complexity comparisons;
- `doublyStochastic ℝ V`, `SimpleGraph V`, `SimpleGraph.Connected`, `SimpleGraph.lapMatrix`,
  `SimpleGraph.algebraicConnectivity`, `SimpleGraph.maxLapEigenvalue`, and
  `Matrix.centeringProj V` for inter-agent communication graphs and Laplacian spectral contraction;
- `ProbabilityTheory.bernoulliProdMeasure` / `Measure.infinitePi`, `MeasureTheory.Filtration`,
  `MeasureTheory.StronglyAdapted`, and `MeasureTheory.condExp` for random Bernoulli link failures.

The numerical figures (`communication_graph.png`, `convergence.png`) and printed eigenvalues
(`lines 401–407`) in §§5–6 are empirical simulation outputs whose underlying test matrix is not
explicitly constructed in the preprint; `Verification.lean` provides a concrete verified
`20 × 20` non-diagonal SPD matrix, `10`-agent `2 × 2` row partition, differentiable `Real.softplus`
network, and `C₁₀` communication system satisfying all framework conditions jointly.

## Refuted Key Results

- **Theorem 1 (Convergence to Consensus)** (`Distributed_NN_Eigen_Paper.tex:208–225`,
  `arXiv:2409.06746v1`): refuted under standard Lean axioms by
  `Papers.arxiv_2409_06746.thm1_refuted_localDiffUpdate`,
  `Papers.arxiv_2409_06746.thm1_refuted_matrixConsensus_bipartite`, and
  `Papers.arxiv_2409_06746.thm1_refuted_matrixConsensus_nonconstant_predictor` (see
  `## Formalization Notes`). The sound proof-line inhomogeneous bound (`line 224`) is
  proved in `Papers.arxiv_2409_06746.l2ConsensusError_matrixConsensusIterate_le_add_const`.
- **Corollary 1 (Consistent Estimators and Convergence to True Eigenvalue)**
  (`Distributed_NN_Eigen_Paper.tex:227–270`, `arXiv:2409.06746v1`): refuted under standard Lean
  axioms by `Papers.arxiv_2409_06746.cor1_refuted_matrixConsensus_general`,
  `Papers.arxiv_2409_06746.cor1_refuted_matrixConsensus`, and
  `Papers.arxiv_2409_06746.cor1_refuted_localDiffUpdate` (see
  `## Formalization Notes`).
- **Theorem 2 (Error Bound)** (`Distributed_NN_Eigen_Paper.tex:281–295`, `arXiv:2409.06746v1`):
  refuted under standard Lean axioms by
  `Papers.arxiv_2409_06746.thm2_refuted_matrixConsensus_general`,
  `Papers.arxiv_2409_06746.thm2_refuted_matrixConsensus`, and
  `Papers.arxiv_2409_06746.thm2_refuted_localDiffUpdate` (see
  `## Formalization Notes`). The sound proof-line triangle decomposition (`line 291`)
  is proved in `Papers.arxiv_2409_06746.estimationError_le_l2ConsensusError_add_abs_agentMean_sub`.
- **Theorem 4 (Robust Convergence)** (`Distributed_NN_Eigen_Paper.tex:319–369`,
  `arXiv:2409.06746v1`): refuted under standard Lean axioms by
  `Papers.arxiv_2409_06746.thm4_refuted_expected_mean_drift_general`,
  `Papers.arxiv_2409_06746.thm4_refuted_expected_mean_drift`,
  `Papers.arxiv_2409_06746.thm4_refuted_localDiffUpdate_failures`, and
  `Papers.arxiv_2409_06746.thm4_refuted_unionGraph_cesaro_freeze` (see
  `## Formalization Notes`). The sound stochastic probability model, conditional
  expectation identity (`eq. 361`), expected state recurrence (`eq. 364`), and Remark 1
  adaptive reliability weights are proved in `BernoulliFailures.lean` and
  `ReliabilityWeights.lean`.
**Downstream results not formalized (depend on refuted Theorem 1 / Corollary 1)**: positive
convergence assertions of Theorem 1, Corollary 1, Theorem 2, and Theorem 4 (each is refuted
directly by the standard-Lean-axioms disproofs above; external anchored/damped algorithmic
modifications are separated cleanly under `erratumRepair_*`).

## Section-to-Module Mapping

| Paper Section (`arXiv:2409.06746v1`) | Lean Module | Main Declarations |
|:--- |:--- |:--- |
| §2.1 Eigenvalues & Matrix Partitioning | `Papers/arxiv_2409_06746/Defs.lean` | `hasEigenvalue_toLin'_iff`, `posDef_eigenvalues_pos`, `posDef_complex_eigenvalues_real_pos`, `RowPartition`, `RowPartition.rowSubmatrix`, `RowPartition.principalSubmatrix`, `RowPartition.posDef_principalSubmatrix` |
| §2.2.2 & §§3.2–3.3 Update Rules & §4 Defs 1–8 | `Papers/arxiv_2409_06746/Defs.lean` | `localDiffUpdateStep`, `localDiffUpdateIterate`, `matrixConsensusStep`, `matrixConsensusIterate`, `localDiffUpdateStep_eq_matrixConsensusStep_sub`, `dampedConsensusStep`, `globalEigenEstimate`, `agentMean`, `l2ConsensusError`, `pairwiseConsensusError`, `estimationError`, `TimeVaryingGraph`, `unionGraph`, `IsConsensusVector` |
| §2.2.1 & §3.1 NN Loss, Gradient Descent & `ANN` | `Papers/arxiv_2409_06746/NeuralNetTraining.lean` | `submatrixEigenLoss`, `lossGradient`, `hasFDerivAt_submatrixEigenLoss_comp`, `gradDescentStep`, `gradDescentIterate`, `gradDescentStep_strictDecrease`, `twoLayerEigenANN`, `submatrixANNPred`, `differentiable_submatrixANNLoss_twoLayer` |
| §4.1 Assumptions (i)–(iii), Proof-Line Bound & Theorem 1 Refutations | `Papers/arxiv_2409_06746/Convergence.lean` | `neighborWeightMatrix_mem_doublyStochastic`, `IsMeanZeroContraction`, `laplacianWeightMatrix`, `isMeanZeroContraction_laplacianWeightMatrix`, `l2ConsensusError_matrixConsensusIterate_le_add_const`, `thm1_refuted_localDiffUpdate`, `thm1_refuted_matrixConsensus_bipartite`, `thm1_refuted_matrixConsensus_nonconstant_predictor`, `erratumRepair_consensus_of_constant_predictor_l2` |
| §4.1 Corollary 1 & §4.2 Theorem 2 Decomposition, Refutations & External Repairs | `Papers/arxiv_2409_06746/ErrorAnalysis.lean` | `agentMean_matrixConsensusIterate`, `estimationError_le_l2ConsensusError_add_abs_agentMean_sub`, `cor1_refuted_matrixConsensus_general`, `cor1_refuted_matrixConsensus`, `cor1_refuted_localDiffUpdate`, `thm2_refuted_matrixConsensus_general`, `thm2_refuted_matrixConsensus`, `thm2_refuted_localDiffUpdate`, `erratumRepair_dampedConsensus_*`, `erratumRepair_pureConsensus_init_f` |
| §4.3 Theorem 3 Complexity & §4.5 Centralized Comparison | `Papers/arxiv_2409_06746/Complexity.lean` | `affineLayerFlops`, `annChainFlops`, `annFlops`, `annFlops_twoLayerEigenANN`, `neighborBroadcastScalars`, `neighborExchangeOps`, `thm3_per_iteration_complexity`, `centralizedEigenFlops`, `comparison_distributed_vs_centralized` |
| §4.4 Infinite-Product Bernoulli Failures & Eqs. (361), (364) | `Papers/arxiv_2409_06746/BernoulliFailures.lean` | `EdgeFailureSpace`, `linkFailureMeasure`, `pastFiltration`, `stepSigma`, `indep_stepSigma_pastFiltration`, `randomActiveGraph`, `randomLaplacianWeightMatrix`, `randomConsensusProcess`, `stronglyAdapted_randomConsensusProcess`, `expectedStepWeightMatrix`, `condExp_randomConsensusProcess_succ`, `timeVaryingConsensusIterate`, `integral_randomConsensusProcess_eq_timeVarying` |
| §4.4 Expected Matrices, Cesàro Averaging & Remark 1 Reliability Weights | `Papers/arxiv_2409_06746/ReliabilityWeights.lean` | `expectedWeightMatrix`, `expected_matrixConsensusStep_eq`, `cesaroWeightMatrix`, `cesaroWeightMatrix_mem_doublyStochastic`, `expectedLaplacianWeightMatrix_under_failures`, `reliabilityWeightedLaplacian`, `expectedStepWeightMatrix_randomLaplacianWeightMatrix`, `isMeanZeroContraction_reliabilityWeightedLaplacian` |
| §4.4 Theorem 4 Refutations & Robust External Repair | `Papers/arxiv_2409_06746/Robustness.lean` | `thm4_refuted_expected_mean_drift_general`, `thm4_refuted_expected_mean_drift`, `thm4_refuted_localDiffUpdate_failures`, `thm4_refuted_unionGraph_cesaro_freeze`, `timeVaryingDampedIterate`, `erratumRepair_timeVarying_consensus_error_decay`, `erratumRepair_dampedConsensus_robust_expectation` |
| §§5–6 Concrete 10-Agent Verification & Joint Non-Vacuity | `Papers/arxiv_2409_06746/Verification.lean` | `tenAgentGlobalMatrix`, `tenAgentGlobalMatrix_min_eigenvalue`, `tenAgentPartition`, `tenAgentPartition_principalSubmatrix_props`, `tenAgent_annPred_zero_gt`, `tenAgent_ann_gradDescent_strictDecrease`, `tenAgentCycleGraph`, `tenAgentWeightMatrix`, `tenAgent_bernoulliFailure_contraction`, `tenAgent_system_joint_nonvacuity` |
