# Blending Data-Driven Priors in Dynamic Games (`arXiv:2402.14174v1`)

## Source & Attribution

- **Title**: *Blending Data-Driven Priors in Dynamic Games*
- **Author(s)**: Justin Lidard, Haimin Hu, Asher Hancock, Zixu Zhang, Albert Gimó Contreras, Vikash Modi, Jonathan DeCastro, Deepak Gopinath, Guy Rosman, Naomi Ehrich Leonard, María Santos, Jaime Fernández Fisac
- **Copyright**: Copyright © 2024 Justin Lidard, Haimin Hu, Asher Hancock, Zixu Zhang, Albert Gimó Contreras, Vikash Modi, Jonathan DeCastro, Deepak Gopinath, Guy Rosman, Naomi Ehrich Leonard, María Santos, Jaime Fernández Fisac (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2402.14174 (`arXiv:2402.14174v1`); arXiv cs.RO (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

This directory formalizes the mathematical framework, theorems, corollaries, approximations, and multi-modal scenario-tree planning algorithm of Lidard et al., *Blending Data-Driven Priors in Dynamic Games* (`arXiv:2402.14174v1`), inside `namespace Papers.arxiv_2402_14174` and exported via `Papers/arxiv_2402_14174.lean`.

Every definition, lemma, proposition, theorem, corollary, approximation property, and algorithmic invariant is proved under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero external `megatheorem` axioms. Sections IV–V of the preprint report robotics and autonomous-driving empirical experiments, runtime benchmarks, and qualitative discussion without additional mathematical theorems.

Minor statement and sign discrepancies found in the compiled preprint (`arXiv:2402.14174v1`)—specifically in Lemma 1, Theorem 1 (Eqs. `(11)` and `(12)`), and Proposition 1 (Eqs. `(14)` and `(15)`)—as well as explicit unique-solvability hypotheses for Corollaries 1 and 3, are documented in [Formalization Notes](#formalization-notes) together with compiling counterexamples and sharp repairs.

## Module Map

| Module | Contents |
| --- | --- |
| `Papers.arxiv_2402_14174.Defs` | General discrete-time `KLGame`, extended-real KL penalty (`klPenalty`), backward dynamic programming (`stagePolicyStep`, `policyValue`, `totalCost`), Feedback Nash Equilibrium (`IsFeedbackNashEquilibrium`), bridge to `GameTheory.IsNashEquilibriumOn`, and `bellmanActionValue`. |
| `Papers.arxiv_2402_14174.LQGDefs` | Affine-Gaussian (`affineGaussianKernel`), constant-Gaussian (`constGaussianKernel`), and deterministic affine-Dirac (`affineDiracKernel`) Markov feedback kernels, second-moment admissible policy class (`IsAdmissibleLQGPolicy`), and closed-loop / open-loop KL-LQG game carriers (`ClosedLoopKLLQGGame`, `KLLQGGame`). |
| `Papers.arxiv_2402_14174.Variational` | Temperature-scaled KL variational duality (`scaledGibbsPosterior`, `scaledGibbsFreeEnergy`, `isLeast_scaledGibbsFreeEnergy`, `existsUnique_scaledGibbsPosterior_minimizer`, `dupuis_variational_kernel`), Bellman Fubini step, closed-form Gaussian quadratic-tilt posteriors, and Lemma 1 boundary counterexamples. |
| `Papers.arxiv_2402_14174.Riccati` | Stagewise coupled KL-regularized Riccati linear operators (`coupledRiccatiLin`, `IsStageRiccatiSolution`), backward recursions (`riccatiZ`, `riccatiz`, `riccatiEta`, `riccatiGain`, `riccatiOffset`, `riccatiCov`, `riccatiPolicy`), PSD/PD/admissibility invariants, and stage Bellman expectation identities. |
| `Papers.arxiv_2402_14174.GlobalNash` | Global Feedback Nash Equilibrium existence, uniqueness, equilibrium value formulas, static `GameTheory.IsNashEquilibriumOn` bridge, and coupled Riccati equations for closed-loop (Proposition 1) and open-loop (Theorem 1) KL-LQG games. |
| `Papers.arxiv_2402_14174.GlobalNashExamples` | Non-degenerate two-player, two-state coupled witness game (`coupledWitnessGame`) and compiling counterexamples for the omitted Riccati uniqueness condition and printed sign errors in Eqs. `(12)` and `(15)`. |
| `Papers.arxiv_2402_14174.OperatorLimits` | Matrix inversion continuity (`tendsto_matrix_inv_of_det_ne_zero`), finite-dimensional block-operator eventual bijectivity and solution convergence (`tendsto_blockOp_eventually_bijective`, `tendsto_blockOp_solve`), singular-value inverse decay (`inv_tendsto_zero_of_tendsto_minSingularValue`), and Gaussian weak convergence (`tendsto_probMeasure_gaussian`). |
| `Papers.arxiv_2402_14174.MaxEntReduction` | KL-to-differential-entropy bridge (`klDiv_gaussian_eq_neg_multivariateDiffEntropy_add`), MaxEnt / ECE Riccati recursion (`maxEntRiccatiZ`, `maxEntRiccatiPolicy`), and infinite-covariance singular-value limits (`closedLoop_tendsto_maxEnt_of_tendsto_minSingularValue`, `openLoop_tendsto_maxEnt_of_tendsto_minSingularValue`). |
| `Papers.arxiv_2402_14174.Reductions` | MaxEnt / ECE equilibrium equivalence (Corollary 1), infinite-regularization reference-policy limits (Corollary 2), zero-regularization deterministic LQ equilibrium and weak-convergence limits (Corollary 3), and joint witness (`reductionsWitnessGame`). |
| `Papers.arxiv_2402_14174.LaplaceLQL` | Nominal trajectories (`NominalTrajectory`), dynamics linearization (`linearizedA`, `linearizedB`), Laplace Gaussian approximation (`laplacePrecision`, `laplaceCov`, `laplaceGaussian`) with exact Gaussian recovery, stochastic line-search kernels and rollout proximity (`lineSearchKernel`, `forwardPassRollout`, `exists_halving_step_close`), and multi-modal `mixtureKernel`. |
| `Papers.arxiv_2402_14174.LQLApprox` | First-order gradients and second-order cost quadraticization (`quadraticizedCostGradX`, `quadraticizedCostGradU`, `quadraticizedCostQ`, `quadraticizedCostR`, `lqlSecondOrderCostApprox`), local KL-LQG game assembly (`lqlOpenLoopGame`, `lqlClosedLoopGame`) with KL-LQG exactness, social cost, rollout sensitivity, strict backtracking descent (`exists_halving_step_strict_descent`), and witness (`lqlWitnessGame`). |
| `Papers.arxiv_2402_14174.ScenarioTree` | Multi-modal GMM Laplace reference (`gmmLaplaceReference`), depth-indexed scenario-tree backward pass (`ScenarioTree`, `nodeZ`, `nodez`, `nodeGMMPolicy`, `recedingHorizonRootPolicy`), linear-chain equivalence to single-trajectory Riccati, modified tree forward pass (`treeForwardPass`), Algorithm 1 (`mmKLGameStep`, `mmKLGameLoop`), receding-horizon execution, and 2-mode witness (`twoModeWitnessTree`). |

## Paper-to-Lean Correspondence

| Paper Item (`arXiv:2402.14174v1`) | Source Location | Primary Lean Declarations (`Papers.arxiv_2402_14174.*`) |
| --- | --- | --- |
| KLGame & Cost Formulation, Eqs. `(1)–(4)` | `subtex/formulation.tex:15–42` | `KLGame`, `KLGame.ofDeterministic`, `klPenalty`, `policyValue`, `totalCost` |
| Definition 1 (Feedback Nash Equilibrium) | `subtex/formulation.tex:51–56` | `IsFeedbackNashEquilibrium`, `IsFeedbackNashEquilibrium.isNashEquilibriumOn_totalCost` |
| Bellman Equation, Eq. `(5)` | `subtex/formulation.tex:200–208` | `bellmanActionValue`, `stagePolicyStep_eq_integral_bellmanActionValue` |
| Lemma 1, Eqs. `(6)–(7)` (repaired) | `subtex/formulation.tex:225–240` | `scaledGibbsPosterior`, `scaledGibbsFreeEnergy`, `isLeast_scaledGibbsFreeEnergy`, `existsUnique_scaledGibbsPosterior_minimizer`, `dupuis_variational_kernel`, `dupuis_unrepaired_omitted_div_counterexample`, `dupuis_zero_reg_counterexample` |
| Theorem 1, Eqs. `(10)–(12)` (repaired) | `subtex/formulation.tex:442–497` | `KLLQGGame`, `openLoop_riccatiPolicy_isFeedbackNashEquilibrium`, `openLoop_existsUnique_feedbackNashEquilibrium`, `openLoop_isNashEquilibriumOn_totalCost`, `openLoop_riccatiEquations`, `not_exists_fbne_omittedUniquenessCounterexample`, `eqUpdateSignCounterexample_z_ne` |
| Corollary 1 (Reduction to MaxEnt / ECE Game) | `subtex/formulation.tex:522–530` | `klDiv_gaussian_eq_neg_multivariateDiffEntropy_add`, `closedLoop_tendsto_maxEnt_of_tendsto_minSingularValue`, `openLoop_tendsto_maxEnt_of_tendsto_minSingularValue`, `IsMaxEntFeedbackEquilibrium`, `closedLoop_existsUnique_maxEntFeedbackEquilibrium`, `openLoop_existsUnique_maxEntFeedbackEquilibrium` |
| Corollary 2 (Reduction to Reference Policy, $\lambda^i \to \infty$) | `subtex/formulation.tex:533–535` | `closedLoop_tendsto_refPolicy_of_tendsto_reg`, `openLoop_tendsto_refPolicy_of_tendsto_reg` |
| Corollary 3 (Reduction to Deterministic LQ Game, $\lambda^i \to 0^+$) | `subtex/formulation.tex:538–540` | `detRiccatiPolicy`, `detRiccatiPolicy_existsUnique_feedbackNashEquilibrium`, `closedLoop_tendsto_detLQ_of_tendsto_reg_zero`, `openLoop_tendsto_detLQ_of_tendsto_reg_zero` |
| Proposition 1, Eqs. `(13)–(15)` (repaired) | `subtex/formulation.tex:556–588` | `ClosedLoopKLLQGGame`, `closedLoop_riccatiPolicy_isFeedbackNashEquilibrium`, `closedLoop_existsUnique_feedbackNashEquilibrium`, `closedLoop_isNashEquilibriumOn_totalCost`, `closedLoop_riccatiEquations`, `coupledWitnessGame_hasUniqueRiccatiSolution_and_fbne`, `eqClUpdateSignCounterexample_Z_z_ne` |
| Section III-C-1 (LQL Approximation, Eqs. `(16)–(18)`, Forward Pass & Line Search) | `subtex/formulation.tex:611–675` | `NominalTrajectory`, `linearizedA`, `linearizedB`, `laplacePrecision`, `laplaceCov`, `laplaceGaussian`, `quadraticizedCostQ`, `quadraticizedCostR`, `lqlOpenLoopGame`, `lqlClosedLoopGame`, `lineSearchKernel`, `forwardPassRollout`, `exists_halving_step_close`, `exists_halving_step_strict_descent` |
| Section III-C-2 (Multi-Modal KLGame, Eq. `(19)`) & Algorithm 1 | `subtex/formulation.tex:704–789` | `mixtureKernel`, `gmmLaplaceReference`, `ScenarioTree`, `nodeZ`, `nodez`, `nodeGMMPolicy`, `recedingHorizonRootPolicy`, `nodeZ_ofClosedLoopGame`, `recedingHorizonRootPolicy_ofClosedLoopGame_zero`, `TreeNominalTrajectory`, `treeForwardPass`, `mmKLGameStep`, `mmKLGameLoop`, `mmKLGameLoop_invariants` |

## Scope & Non-Vacuity

- **Canonical Upstream Carriers**: Policies are formalized as `ProbabilityTheory.Kernel` Markov kernels, Gaussian distributions via `ProbabilityTheory.multivariateGaussian`, KL divergence via `InformationTheory.klDiv`, differential entropy via `InformationTheory.multivariateDiffEntropy`, Gibbs posteriors via `ProbabilityTheory.gibbsPosterior`, minimum singular values via `Matrix.minSingularValue`, and Nash equilibrium via `GameTheory.IsNashEquilibriumOn`.
- **Non-Vacuity**: Joint satisfaction of all hypotheses is witnessed on non-degenerate coupled multi-player examples in `coupledWitnessGame_hasUniqueRiccatiSolution_and_fbne`, `reductionsWitnessGame_reductions_witness`, `lqlWitnessGame_wellPosed`, `lqlWitnessRollout_strict_descent`, and `twoModeWitness_mmKLGameLoop_invariants`.

## Formalization Notes

Source: Justin Lidard, Haimin Hu, Asher Hancock, Zixu Zhang, Albert Gimó Contreras, Vikash Modi, Jonathan DeCastro, Deepak Gopinath, Guy Rosman, Naomi Ehrich Leonard, María Santos, and Jaime Fernández Fisac, *Blending Data-Driven Priors in Dynamic Games* (`arXiv:2402.14174v1`).

The items below document repairable discrepancies and implicit unique-solvability assumptions in the compiled statements of `arXiv:2402.14174v1`; every repaired theorem and all downstream consequences are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

### 1. Lemma 1 (`subtex/formulation.tex:225–240`)

1. **Omitted division by $\lambda$ in the free-energy exponent (`subtex/formulation.tex:232`)**: The left-hand side of Eq. `(6)` is printed as
   $$-\lambda \log \int_{\mathcal{U}} e^{-\mathcal{Q}(x, u)} \tilde{\pi}(u \mid x)\,du,$$
   omitting division of the exponent by $\lambda$, whereas both the closed-form minimizer Eq. `(7)` (`subtex/formulation.tex:238`) and the proof in Appendix A (`subtex/appendix.tex:24–25`) use $e^{-\mathcal{Q}(x, u)/\lambda}$.
   - **Counterexample**: `Papers.arxiv_2402_14174.dupuis_unrepaired_omitted_div_counterexample` (`Papers/arxiv_2402_14174/Variational.lean`) constructs a bounded measurable potential `dupuisCounterexampleQ` on `EuclideanSpace ℝ (Fin 1)` with standard Gaussian reference $\gamma = \mathcal{N}(0, 1)$ and $\lambda = 3 > 0$ for which $-\lambda \log \int e^{-\mathcal{Q}(u)}\,d\gamma(u)$ strictly exceeds $\int \mathcal{Q}(u)\,d\gamma(u) + \lambda D_{\mathrm{KL}}(\gamma \,\|\, \gamma)$ (and hence strictly exceeds the infimum).
2. **Boundary case $\lambda = 0$ (`subtex/formulation.tex:229`)**: Lemma 1 quantifies over nonnegative scalars $\lambda \ge 0$, whereas at $\lambda = 0$ the left-hand side vanishes identically ($-0 \cdot \log \cdots = 0$) while the right-hand side equals $\inf_{\pi} \mathbb{E}^{\pi}[\mathcal{Q}(x, u)]$, and the density expression $\mathcal{Q}(x,u)/\lambda$ is undefined.
   - **Counterexample**: `Papers.arxiv_2402_14174.dupuis_zero_reg_counterexample` (`Papers/arxiv_2402_14174/Variational.lean`) shows that for `dupuisCounterexampleQ` and $\lambda = 0$, the printed left-hand side equals $0$ while the right-hand side is bounded below by $1$ for every probability measure $\pi$.
3. **Repair**: Restrict to $\lambda > 0$ (`0 < reg`) and use the temperature-scaled exponent $-\mathcal{Q}(x, u)/\lambda$ in `Papers.arxiv_2402_14174.scaledGibbsFreeEnergy`, `Papers.arxiv_2402_14174.isLeast_scaledGibbsFreeEnergy`, `Papers.arxiv_2402_14174.existsUnique_scaledGibbsPosterior_minimizer`, and `Papers.arxiv_2402_14174.dupuis_variational_kernel`.

### 2. Theorem 1 (`subtex/formulation.tex:442–497`) — Omitted Coupled Riccati Unique-Solvability Hypothesis

Theorem 1 asserts existence and uniqueness of a global Feedback Nash Equilibrium under linear Gaussian dynamics, $Q_t^i \succeq 0$, $R_t^{ij} \succeq 0$ ($j \neq i$), $R_t^{ii} \succ 0$, and Gaussian reference policies, without stating unique solvability of the stagewise coupled Riccati linear system in the theorem hypotheses. Appendix B (`subtex/appendix.tex:257`) explicitly notes that unique solvability of the coupled Riccati equations is assumed in the proof.

- **Counterexample**: `Papers.arxiv_2402_14174.omittedUniquenessCounterexample`, `Papers.arxiv_2402_14174.omittedUniquenessCounterexample_wellPosed`, and `Papers.arxiv_2402_14174.not_exists_fbne_omittedUniquenessCounterexample` (`Papers/arxiv_2402_14174/GlobalNashExamples.lean`) construct a two-player, two-state, two-stage ($N = 2, n_x = 2, m_i = 1, T = 1$) open-loop KL-LQG game satisfying all printed hypotheses (`KLLQGGame.WellPosed`) whose stage-0 coupled Riccati linear operator is singular and that admits **no** Feedback Nash Equilibrium over `admissibleLQGPolicies`.
- **Repair**: Make stagewise bijectivity of the coupled Riccati operator explicit via `KLLQGGame.HasUniqueRiccatiSolution` and `ClosedLoopKLLQGGame.HasUniqueRiccatiSolution` (`Papers/arxiv_2402_14174/Riccati.lean`), proved in `Papers.arxiv_2402_14174.openLoop_existsUnique_feedbackNashEquilibrium` and `Papers.arxiv_2402_14174.closedLoop_existsUnique_feedbackNashEquilibrium` (`Papers/arxiv_2402_14174/GlobalNash.lean`).

### 3. Eq. `(12)` in Theorem 1 (`subtex/formulation.tex:492`; also `subtex/appendix.tex:132, 244, 252`) — Sign of $\tilde{\mu}_t^i$ in $z_t^i$

Eq. `(12)` prints the reference-policy linear value update as
$$+\lambda^i K_t^{i\top} (\tilde{\Sigma}_t^i)^{-1} (\kappa_t^i - \tilde{\mu}_t^i).$$
Substituting $\mu_t^{i*} = -K_t^i x_t - \kappa_t^i$ into the KL quadratic term $\frac{\lambda^i}{2} (\mu_t^{i*} - \tilde{\mu}_t^i)^\top (\tilde{\Sigma}_t^i)^{-1} (\mu_t^{i*} - \tilde{\mu}_t^i)$ yields $\mu_t^{i*} - \tilde{\mu}_t^i = -K_t^i x_t - (\kappa_t^i + \tilde{\mu}_t^i)$, whose cross term with $x_t$ is $+\lambda^i K_t^{i\top} (\tilde{\Sigma}_t^i)^{-1} (\kappa_t^i + \tilde{\mu}_t^i)$.

- **Counterexample**: `Papers.arxiv_2402_14174.eqUpdateSignCounterexample` and `Papers.arxiv_2402_14174.eqUpdateSignCounterexample_z_ne` (`Papers/arxiv_2402_14174/GlobalNashExamples.lean`) construct a one-player, one-state, two-stage well-posed open-loop KL-LQG game in which the true linear value parameter at stage $0$ is $z_0 = 1/3$, whereas the printed $(\kappa_0 - \tilde{\mu}_0)$ formula evaluates to $-1/3 \neq 1/3$.
- **Repair**: Use $+\lambda^i K_t^{i\top} (\tilde{\Sigma}_t^i)^{-1} (\kappa_t^i + \tilde{\mu}_t^i)$ in `Papers.arxiv_2402_14174.stepz_toClosedLoop` (`Papers/arxiv_2402_14174/Riccati.lean`) and `Papers.arxiv_2402_14174.openLoop_riccatiEquations` (`Papers/arxiv_2402_14174/GlobalNash.lean`).

### 4. Eq. `(15)` in Proposition 1 (`subtex/formulation.tex:580, 582–583`) — Signs of $\tilde{K}_t^i$ and $\tilde{\kappa}_t^i$ in $(Z_t^i, z_t^i)$

Eq. `(15)` prints the closed-loop reference-policy contributions to $Z_t^i$ and $z_t^i$ with plus signs:
$$+\lambda^i (K_t^i + \tilde{K}_t^i)^\top (\tilde{\Sigma}_t^i)^{-1} (K_t^i + \tilde{K}_t^i), \qquad +\lambda^i (K_t^i + \tilde{K}_t^i)^\top (\tilde{\Sigma}_t^i)^{-1} (\kappa_t^i + \tilde{\kappa}_t^i).$$
Because $\mu_t^{i*} = -K_t^i x_t - \kappa_t^i$ and $\tilde{\mu}_t^i(x_t) = -\tilde{K}_t^i x_t - \tilde{\kappa}_t^i$, their difference is $\mu_t^{i*} - \tilde{\mu}_t^i(x_t) = -(K_t^i - \tilde{K}_t^i) x_t - (\kappa_t^i - \tilde{\kappa}_t^i)$, so both factors carry minus signs: $(K_t^i - \tilde{K}_t^i)$ and $(\kappa_t^i - \tilde{\kappa}_t^i)$ (which also specializes consistently to the repaired Theorem 1 upon setting $\tilde{K}_t^i = 0$ and $\tilde{\kappa}_t^i = -\tilde{\mu}_t^i$).

- **Counterexample**: `Papers.arxiv_2402_14174.eqClUpdateSignCounterexample` and `Papers.arxiv_2402_14174.eqClUpdateSignCounterexample_Z_z_ne` (`Papers/arxiv_2402_14174/GlobalNashExamples.lean`) construct a one-player, one-state, two-stage well-posed closed-loop KL-LQG game whose true value parameters at stage $0$ are $Z_0 = 5/3$ and $z_0 = 1/3$, whereas the printed $(K_0 + \tilde{K}_0)$ and $(\kappa_0 + \tilde{\kappa}_0)$ formulas evaluate to $13/3 \neq 5/3$ and $7/3 \neq 1/3$.
- **Repair**: Use $(K_t^i - \tilde{K}_t^i)$ and $(\kappa_t^i - \tilde{\kappa}_t^i)$ in `Papers.arxiv_2402_14174.stepZ`, `Papers.arxiv_2402_14174.stepz` (`Papers/arxiv_2402_14174/Riccati.lean`), and `Papers.arxiv_2402_14174.closedLoop_riccatiEquations` (`Papers/arxiv_2402_14174/GlobalNash.lean`).

### 5. Typographical Matrix Transposes in Eqs. `(11)` and `(14)` (`subtex/formulation.tex:482–483, 571–572`; also `subtex/appendix.tex:124–125, 346–347`)

In the coupled Riccati displays of Theorem 1 and Proposition 1, the diagonal Hessian block is printed as $B_t^{i\top} Z_{t+1}^i B_t^{i\top}$ rather than $B_t^{i\top} Z_{t+1}^i B_t^i$. Because $B_t^i \in \mathbb{R}^{n_x \times m_i}$ and $Z_{t+1}^i \in \mathbb{R}^{n_x \times n_x}$, the product $Z_{t+1}^i B_t^{i\top}$ is dimensionally ill-typed whenever $n_x \neq m_i$. The derivation in Appendix B (`subtex/appendix.tex:204–205, 211, 215`) uses the correct product $B_t^{i\top} Z_{t+1}^i B_t^i$.

- **Repair**: Use `(G.B i t)ᵀ * Znext i * G.B i t` in `Papers.arxiv_2402_14174.playerControlHessian`, `Papers.arxiv_2402_14174.coupledRiccatiLin`, and `Papers.arxiv_2402_14174.IsStageRiccatiSolution` (`Papers/arxiv_2402_14174/Riccati.lean`). (In addition, two minor typographical slips inside Appendix B's intermediate algebra—$z_{t+1}^{i\top} x_t$ for $z_{t+1}^{i\top} x_{t+1}$ at `subtex/appendix.tex:141` and $B_t^{j\top} \Sigma_t^j B_t^j$ for $B_t^j \Sigma_t^j B_t^{j\top}$ at `subtex/appendix.tex:182, 192`—do not affect the main statements and are handled with the exact transpose order in `Papers/arxiv_2402_14174/Riccati.lean`.)

### 6. Corollaries 1 and 3 (`subtex/formulation.tex:522–530, 538–540`) — Explicit `HasUniqueMaxEntRiccatiSolution` Hypothesis

Just as Theorem 1 and Proposition 1 require stagewise bijectivity of the KL-regularized coupled Riccati operator (`HasUniqueRiccatiSolution`), the limiting unregularized coupled Riccati systems for the MaxEnt / ECE game (Corollary 1) and the deterministic LQ game at $\lambda^i = 0$ (Corollary 3) require stagewise unique solvability of the unregularized coupled Riccati linear operator.

- **Clarification**: The formalization makes this hypothesis explicit via `HasUniqueMaxEntRiccatiSolution` (`Papers/arxiv_2402_14174/MaxEntReduction.lean`) in `Papers.arxiv_2402_14174.closedLoop_existsUnique_maxEntFeedbackEquilibrium`, `Papers.arxiv_2402_14174.openLoop_existsUnique_maxEntFeedbackEquilibrium`, `Papers.arxiv_2402_14174.detRiccatiPolicy_existsUnique_feedbackNashEquilibrium`, and the weak-convergence limits (`closedLoop_tendsto_maxEnt_of_tendsto_minSingularValue`, `openLoop_tendsto_maxEnt_of_tendsto_minSingularValue`, `closedLoop_tendsto_detLQ_of_tendsto_reg_zero`, `openLoop_tendsto_detLQ_of_tendsto_reg_zero` in `Papers/arxiv_2402_14174/Reductions.lean`). Along sequences $\sigma_{\min}(\tilde{\Sigma}_t^i) \to \infty$ (with fixed reference means so $(\tilde{\Sigma}_t^i)^{-1} \tilde{\mu}_t^i \to 0$) or $\lambda^i \to 0^+$ (`0 < regSeq`), `HasUniqueMaxEntRiccatiSolution` implies eventual `HasUniqueRiccatiSolution` and weak convergence of the equilibrium policies in `ProbabilityMeasure`.
