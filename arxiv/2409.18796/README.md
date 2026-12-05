# Hierarchical Federated ADMM (`arXiv:2409.18796v1`)

This directory contains the Lean 4 formalization of:

* **Authors**: Seyed Mohammad Azimi-Abarghouyi, Nicola Bastianello, Karl H. Johansson, and Viktoria Fodor
* **Title**: *Hierarchical Federated ADMM*
* **Version**: `arXiv:2409.18796v1` (2024)
* **Namespace**: `Papers.arxiv_2409_18796`
* **Entrypoint**: `Papers/arxiv_2409_18796.lean`

## Scope and Foundations

Every mathematical definition, objective decomposition, algorithm update rule, variational
characterization, convergence theorem, and experimental logistic regression objective in
Sections II–VII of `arXiv:2409.18796v1` is formalized over a general real inner product / Hilbert
space $E$ (`[NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]`).

Section VI, Proposition 1 (`HierFADMM_NetworkingLetters.tex`, line 473) is **false as literally
stated** without a step-size stability bound on $\mu$ and local-step restriction $L = 1$: we prove
formal disproofs (`Papers.arxiv_2409_18796.proposition_1_hierFADMM_counterexample_stepsize`,
`Papers.arxiv_2409_18796.proposition_1_hierF2ADMM_counterexample_stepsize`,
`Papers.arxiv_2409_18796.proposition_1_hierFADMM_counterexample_clientDrift`, and
`Papers.arxiv_2409_18796.proposition_1_hierFADMM_counterexample_clientDrift_table1Mu`) alongside
an end-to-end repaired convergence theorem for `HierFADMM` with $L = 1$
(`Papers.arxiv_2409_18796.proposition_1_hierFADMM_repaired_convergence`), its specialization to
Section VII $\ell_2$-regularized logistic regression (Equation (25)) and Table I hyperparameters
(`Papers.arxiv_2409_18796.proposition_1_hierFADMM_logisticRegression_table1_convergence`), and an
unconditional joint non-vacuity witness
(`Papers.arxiv_2409_18796.table1_logisticRegression_nonvacuity_witness`). See
`## Formalization Notes` below.

The empirical simulation plots on the UCI Adult Census Income dataset in Section VII (Figures 2–5)
are numerical benchmarks; Figure 1 (`modular.jpg`) illustrates the modular 2-layer architecture
formalized across Sections III–V, and Equation (25) together with Table I hyperparameters are
formalized in `LogisticRegression.lean` and `HierFADMMConvergence.lean`.

## Formalization Notes

Section VI, Proposition 1 (`HierFADMM_NetworkingLetters.tex`, lines 473–478, `arXiv:2409.18796v1`)
claims that for any closed, proper, and convex client objectives $f_{kc}$ in Equation (3), both
`HierFADMM` and `HierF2ADMM` with $\lim_{t \to \infty} \tau^t = \infty$ converge to a solution of
the top-layer consensus reformulation (Equation (8)). As formalized in
`Papers/arxiv_2409_18796/Proposition1Counterexamples.lean`, this literal statement does not hold
without additional step-size and local-step conditions for three distinct mathematical reasons:

1. **Step-size stability condition for `HierFADMM` ($\mu > 0$):**
   In `HierFADMM` with $L = 1$ local gradient step, each intra-set iteration at cluster $c$ is a
   gradient descent step on $\mathbf{w}_c \mapsto \mathcal{L}_c(\mathbf{w}^{t+1}, \mathbf{w}_c,
   \boldsymbol{\pi}_c^t)$ with effective step size $\mu \frac{D}{D_c}$
   (`Papers.arxiv_2409_18796.hierFADMMIntraSetStep_one_eq_sub_gradient_intraSetAugLagrangian`).
   For $1$-strongly convex quadratic client loss $f_{11}(w) = \frac{1}{2}w^2$ on $\mathbb{R}$
   ($C = 1, N_1 = 1, D_{11} = 1, \sigma_1 = 1$), the exact contraction identity
   `Papers.arxiv_2409_18796.hierFADMMIntraSetRollout_quadratic_sub_exactMin` gives error
   $(1 - \eta_1)^{\tau^t}(w^{t+1} - \hat{w}_1^{t+1})$ with $\eta_1 = \mu(1 + \sigma_1 D / D_1)$.
   When $\mu = 1 > 0$ ($\eta_1 = 2$) and $\tau(t) = 2(t + 1) \to \infty$, initializing at
   $(W^0, \Pi^0) = (1, 0)$ leaves $w^t = w_1^t = 1$ with constant subproblem error $e_1^t = 1/2$,
   failing to converge to the unique optimum $w^* = 0$
   (`Papers.arxiv_2409_18796.proposition_1_hierFADMM_counterexample_stepsize`).
2. **Step-size stability condition for `HierF2ADMM` ($\mu > 0$):**
   In `HierF2ADMM` with $L = 1$ on the same $1$-strongly convex quadratic instance with
   $\sigma_1 = \sigma_{11} = 1$ and $\mu = 1/2 > 0$, each inner iteration maps $w_1 \mapsto 1 - w_1$
   independently of $\pi_{11}$ (`Papers.arxiv_2409_18796.prop1F2_intraSetStep_fst`), so
   $\tau(t) = 2(t + 1) \to \infty$ leaves $(w^t, w_1^t, \pi_1^t) = (1, 1, 0)$ stationary and
   divergent from $w^* = 0$
   (`Papers.arxiv_2409_18796.proposition_1_hierF2ADMM_counterexample_stepsize`).
3. **Multi-local-step client drift for `HierFADMM` ($L \ge 2$):**
   When $L = 2$ and clients in the same cluster have heterogeneous strongly convex quadratic losses
   $f_{11}(w) = \frac{1}{2}(w - 1)^2$ and $f_{21}(w) = \frac{3}{2}(w + 1)^2$ ($C = 1, N_1 = 2,
   D_{11} = D_{21} = 1, \sigma_1 = 1$, unique optimum $w^* = -1/2$), for **every** learning rate
   $\mu \in (0, 1/4)$ (including the Section VII Table I value $\mu = 0.01$), **every** schedule
   $\tau(t) \to \infty$, and **every** initial state, multi-step local gradient descent contracts
   toward a drifted fixed point $> -1/2$ (`Papers.arxiv_2409_18796.driftFixedPt_at_opt_gt`),
   preventing convergence to $w^* = -1/2$
   (`Papers.arxiv_2409_18796.proposition_1_hierFADMM_counterexample_clientDrift`,
   `Papers.arxiv_2409_18796.proposition_1_hierFADMM_counterexample_clientDrift_table1Mu`, and
   joint standing-hypothesis trajectory witness
   `Papers.arxiv_2409_18796.proposition_1_hierFADMM_counterexample_clientDrift_witness`).
4. **Repaired $L = 1$ `HierFADMM` convergence theorem:**
   Under $L = 1$ local gradient step, $\alpha$-strongly convex and $M$-smooth client objectives
   ($0 < \alpha \le M$), step sizes satisfying $0 < \mu$ and $\mu(M + \sigma_c D / D_c) < 2$, and
   summable contraction schedules $\sum_{t=0}^\infty q^{\tau(t)} < \infty$ (in particular any
   at-least-linear schedule $\tau(t) \ge t$),
   `Papers.arxiv_2409_18796.proposition_1_hierFADMM_repaired_convergence` and
   `Papers.arxiv_2409_18796.proposition_1_hierFADMM_repaired_convergence_of_linear_schedule`
   prove end-to-end convergence to the unique consensus solution of Equation (8), instantiated on
   Equation (25) and Table I in
   `Papers.arxiv_2409_18796.proposition_1_hierFADMM_logisticRegression_table1_convergence` and
   witnessed jointly in `Papers.arxiv_2409_18796.table1_logisticRegression_nonvacuity_witness`.
   Proposition 1 is the final theoretical statement in Section VI, so no downstream claims depend on
   its literal statement.

## Section-to-Module Mapping

| Paper Section & Equations | Lean Module | Key Declarations |
| :--- | :--- | :--- |
| Section II: Network Model and Learning Problem, Equations (1)–(4) | `Papers/arxiv_2409_18796/NetworkAndHierFed.lean` | `clusterSize`, `totalSize`, `datasetCard`, `clientSampleLoss`, `clientIndexedLoss`, `intraSetObj`, `globalObj`, `globalObj_eq_weighted_sum_clients`, `globalObj_eq_sum_samples`, `IsGlobalMinimizer`, `hasGradientAt_globalObj_zero_of_isGlobalMinimizer`, `gradient_globalObj_eq_zero_of_isGlobalMinimizer` |
| Section III: Conventional Hierarchical Federated Learning (`HierFed`), Equations (5)–(7) | `Papers/arxiv_2409_18796/NetworkAndHierFed.lean` | `hierFedCloudAgg`, `isMin_hierFedCloudObj_iff_eq_hierFedCloudAgg`, `hierFedLocalStep`, `hierFedLocalRollout`, `hierFedEdgeAgg`, `hierFedIntraSetStep`, `hierFedIntraSetRollout`, `hierFedGlobalStep`, `hierFedIntraSetStep_one_eq_sub_gradient_intraSetObj`, `hierFedCloudAgg_after_one_intraSet_eq_sub_gradient_globalObj` |
| Section IV: Hierarchical Federated ADMM (`HierFADMM`), Equations (8)–(17) & Algorithm 1 | `Papers/arxiv_2409_18796/HierFADMM.lean` | `topConsensusObj`, `IsTopConsensusFeasible`, `IsTopConsensusSolution`, `isTopConsensusSolution_iff_isGlobalMinimizer`, `tildeF`, `intraSetAugLagrangian`, `intraSetAugLagrangian_eq_sum_tildeF`, `globalAugLagrangian`, `hierFADMMCloudAgg`, `isMin_globalAugLagrangian_iff_eq_hierFADMMCloudAgg`, `gradient_globalAugLagrangian_w_eq_zero_iff`, `lowerConsensusObj`, `hierFADMMLocalStep`, `hierFADMMLocalRollout`, `hierFADMMIntraSetStep`, `hierFADMMIntraSetRollout`, `hierFADMMIntraSetStep_one_eq_sub_gradient_intraSetAugLagrangian`, `hierFADMMDualUpdate`, `hierFADMMGlobalStep`, `hierFADMMAlg1Step` |
| Section V: Hierarchical Federated Double ADMM (`HierF2ADMM`), Equations (18)–(23) & Algorithm 2 | `Papers/arxiv_2409_18796/HierF2ADMM.lean` | `tildeLagrangianClient`, `tildeLagrangianClient_eq_factored`, `tildeLagrangianCluster`, `hierF2ADMMEdgeAgg`, `isMin_tildeLagrangianCluster_iff_eq_hierF2ADMMEdgeAgg`, `gradient_tildeLagrangianCluster_wc_eq_zero_iff`, `hierF2ADMMLocalStep`, `hierF2ADMMLocalStep_eq_sub_scaled_gradient_tildeLagrangianClient`, `hierF2ADMMLocalRollout`, `hierF2ADMMLocalStep_zero_pi_zero_sigma`, `hierF2ADMMClientDualUpdate`, `hierF2ADMMIntraSetStep`, `hierF2ADMMIntraSetRollout`, `hierF2ADMMGlobalStep`, `hierF2ADMMAlg2Step` |
| Section VI: Inexact ADMM Decomposition & Lyapunov Theory, Equation (24) | `Papers/arxiv_2409_18796/ConvergenceAnalysis.lean` | `inexactADMMError`, `inexactADMMGlobalStep`, `hierFADMMGlobalStep_eq_inexactADMMGlobalStep`, `hierF2ADMMGlobalStep_eq_inexactADMMGlobalStep`, `IsTopLayerKKT`, `isTopConsensusSolution_of_isTopLayerKKT`, `admmLyapunov`, `admmLyapunov_exact_step_sub`, `admmLyapunov_exact_step_le_of_strongMonotone`, `inexactADMM_convergence_of_summable_error` |
| Section VI & VII: Repaired `HierFADMM` ($L = 1$) Convergence & Non-Vacuity Witness | `Papers/arxiv_2409_18796/HierFADMMConvergence.lean` | `norm_gradStep_sub_le_max_of_strongConvexOn_of_hasLipschitzGrad`, `exists_isTopLayerKKT_of_strongConvexOn_of_hasLipschitzGrad`, `hierFADMMContractionRate`, `hierFADMMIntraSetRollout_dist_le`, `proposition_1_hierFADMM_repaired_convergence`, `proposition_1_hierFADMM_repaired_convergence_of_linear_schedule`, `proposition_1_hierFADMM_logisticRegression_convergence`, `proposition_1_hierFADMM_logisticRegression_table1_convergence`, `table1_logisticRegression_nonvacuity_witness` |
| Section VI: Exact Quadratic Contraction & Table I Step-Size Verification | `Papers/arxiv_2409_18796/QuadraticAnalysis.lean` | `quadraticClientObj`, `quadraticIntraSetExactMin`, `hierFADMMIntraSetRollout_quadratic_sub_exactMin`, `tendsto_hierFADMMIntraSetRollout_quadraticIntraSetExactMin`, `tendsto_quadraticExactADMM_wStar`, `tendsto_quadraticHierFADMM_zeroDual_wStar`, `table1LearningRate_quadratic_contraction` |
| Section VI, Proposition 1: Formal Disproofs | `Papers/arxiv_2409_18796/Proposition1Counterexamples.lean` | `proposition_1_hierFADMM_counterexample_stepsize`, `proposition_1_hierF2ADMM_counterexample_stepsize`, `proposition_1_hierFADMM_counterexample_clientDrift`, `proposition_1_hierFADMM_counterexample_clientDrift_table1Mu`, `proposition_1_hierFADMM_counterexample_clientDrift_witness` |
| Section VII: $\ell_2$-Regularized Logistic Regression & Table I Parameters, Equation (25) | `Papers/arxiv_2409_18796/LogisticRegression.lean` | `logOneAddExp`, `logisticSigmoid`, `logisticSampleLoss`, `logisticClientObj`, `isClosed_epigraph_logisticClientObj`, `convexOn_logisticClientObj`, `strongConvexOn_logisticClientObj`, `hasGradientAt_logisticClientObj`, `gradient_logisticClientObj`, `inner_gradient_logisticClientObj_sub_ge_lam_norm_sq`, `hasLipschitzGrad_logisticClientObj`, `hasLipschitzGrad_logisticClientObj_of_norm_le`, `table1Parameters_pos` |

## Source & Attribution

- **Title**: *Hierarchical Federated ADMM*
- **Author(s)**: Seyed Mohammad Azimi-Abarghouyi, Nicola Bastianello, Karl H. Johansson, Viktoria Fodor
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/2409.18796 (`arXiv:2409.18796v1`); arXiv cs.LG (2024)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.
