# Multi-Prior CMDPs for Response-Adaptive Procedures in Clinical Trials (`arXiv:2401.15694v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Stef Baas, Aleida Braaksma, and Richard J. Boucherie, *"Constrained
Markov decision processes for response-adaptive procedures in clinical trials with binary
outcomes"* (`arXiv:2401.15694v1`), proved under **standard Lean axioms** (`propext`,
`Classical.choice`, `Quot.sound`) with zero `sorry`s. All formalization declarations live inside
`namespace Papers.arxiv_2401_15694`.

## Source & Attribution

- **Title**: *Constrained Markov decision processes for response-adaptive procedures in clinical
  trials with binary outcomes*
- **Author(s)**: Stef Baas, Aleida Braaksma, Richard J. Boucherie
- **Copyright**: Copyright © 2024 Stef Baas, Aleida Braaksma, Richard J. Boucherie (retained
  under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2401.15694 (`arXiv:2401.15694v1`); arXiv stat.ME (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0)
  (https://creativecommons.org/licenses/by/4.0/, legal code:
  https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY
  4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an
  AI-generated mathematical formalization adapted from the source preprint. No endorsement by or
  affiliation with the original authors or copyright holders is implied.

## Scope & Mathematical Fidelity

Every mathematical definition, formulation, numbered lemma, proposition, theorem, example model,
algorithm specification, and proof argument in `CMDP_for_RA_binary_arxiv.tex`
(up to `\end{document}`) is formalized under **standard Lean axioms**, building on canonical
upstream carriers (`TauCeti.Probability.Distributions.Hypergeometric.Basic`,
`Mathlib.Probability.Distributions.Beta`, `TauCeti.Analysis.SpecialFunctions.Beta`,
`TauCeti.Probability.Distributions.Beta.Basic`, `PaperLib.Optimization.LinearProgramming.StrongDuality`,
`TauCeti.Analysis.Convex.Subdifferential`, and `PaperLib.Optimization.Benders.IntegerLShaped`).

Section 4 of the preprint also reports numerical Julia simulation experiments (computation timings,
point-estimate tables across parameter grids, and Figures 1–18 comparing empirical operating
characteristic curves for ER, DP, CRDP, CMDP-T, CMDP-E1/E2, and CMDP-R). Those numerical outputs
are not mathematical theorems and are excluded from formalization, while all mathematical
models, baseline policy definitions (`ER`, `DP`, `CRDP`), optimality guarantees, the `0.85`
patient-benefit bound under the `15%` minimum arm-allocation rule, and the mixture-prior Lagrangian
equivalence in Section 4 are formalized. Eight verified source-text discrepancies in the compiled
preprint are documented with compiling Lean counterexamples and repaired statements under
`## Formalization Notes` below.

## Formalization Notes

All notes below concern compiled mathematical expressions in
`CMDP_for_RA_binary_arxiv.tex` (`arXiv:2401.15694v1`). Each item pairs
the literal display with a compiling Lean 4 counterexample satisfying all standing assumptions and
documents the corresponding repaired Lean definition or theorem in
`namespace Papers.arxiv_2401_15694`:

1. **Section 2.2 (`CMDP_for_RA_binary_arxiv.tex:266`): Unconditioned Fisher rejection set $\mathcal{T}$**
   - **Discrepancy**: The displayed definition of $\mathcal{T}(\boldsymbol{x}_n)$ sums $P(\boldsymbol{x}'_n)$ over all terminal states $\boldsymbol{x}'_n \in \mathcal{X}_n$ satisfying $P(\boldsymbol{x}'_n) \le P(\boldsymbol{x}_n)$ without conditioning on fixed marginal totals $(n_{\mathrm{C}}(\boldsymbol{x}'_n), s_{\mathrm{C}}(\boldsymbol{x}'_n) + s_{\mathrm{D}}(\boldsymbol{x}'_n)) = (n_{\mathrm{C}}(\boldsymbol{x}_n), s_{\mathrm{C}}(\boldsymbol{x}_n) + s_{\mathrm{D}}(\boldsymbol{x}_n))$ as required by Fisher's exact test. Without this conditioning, the unconditioned sum need not be bounded by $1$ and fails to define a conditional $p$-value on the hypergeometric slice.
   - **Counterexample & Repair** ([`OperatingCharacteristics.lean`](Papers/arxiv_2401_15694/OperatingCharacteristics.lean)): `Papers.arxiv_2401_15694.fisherStatisticLiteral` captures the literal unconditioned sum; `Papers.arxiv_2401_15694.fisherStatisticLiteral_one_deltaSuccess_C` proves that at $n = 1$ and $\boldsymbol{x}_1 = \partial\boldsymbol{s}_{\mathrm{C}}$, `fisherStatisticLiteral 1 (deltaSuccess .C) = 4 > 1`, whereas the literal rejection rate under equal randomization and $H_0$ drops below the exact Fisher test (`Papers.arxiv_2401_15694.rejectionRateLiteral_le_rejectionRate` and `Papers.arxiv_2401_15694.rejectionRateLiteral_equalRandomizationPolicy_le_of_eq`). The repaired `Papers.arxiv_2401_15694.fisherStatistic` restricts the summation to fixed marginals, and `Papers.arxiv_2401_15694.rejectionRate_equalRandomizationPolicy_le_of_eq` proves exact Type I error control ($\le \alpha$) under equal randomization and $\theta_{\mathrm{C}} = \theta_{\mathrm{D}}$.

2. **Section 2.2 (`CMDP_for_RA_binary_arxiv.tex:277`): Missing parentheses in treatment-effect bias**
   - **Discrepancy**: The displayed bias formula writes $\mathbb{E}^\pi_{\boldsymbol{\theta}}[\hat{\theta}_{\mathrm{D}}(\boldsymbol{X}_n) - \hat{\theta}_{\mathrm{C}}(\boldsymbol{X}_n)] - \theta_{\mathrm{D}} - \theta_{\mathrm{C}}$ without parentheses around $(\theta_{\mathrm{D}} - \theta_{\mathrm{C}})$ (contrast lines 282 and 284).
   - **Counterexample & Repair** ([`OperatingCharacteristics.lean`](Papers/arxiv_2401_15694/OperatingCharacteristics.lean)): `Papers.arxiv_2401_15694.biasLiteral` captures the unparenthesized formula while `Papers.arxiv_2401_15694.bias` subtracts $(\theta_{\mathrm{D}} - \theta_{\mathrm{C}})$. At $n = 1$, $\theta_{\mathrm{C}} = \theta_{\mathrm{D}} = 1/2$, under equal randomization, `Papers.arxiv_2401_15694.biasLiteral_one_half_equalRandomizationPolicy` proves `biasLiteral = -1 ≠ 0`, whereas `Papers.arxiv_2401_15694.bias_one_half_equalRandomizationPolicy` proves `bias = 0`.

3. **Section 3.1, Example 3 (`CMDP_for_RA_binary_arxiv.tex:419`): Sign of the control term in $r_{\mathrm{LI}}$**
   - **Discrepancy**: The displayed formula for `CMDP-R` writes $r_{\mathrm{LI}}(\boldsymbol{x}_t, \delta_t) = -\delta_t \mathbb{E}_{\mathrm{LI}}[\theta_{\mathrm{C}} \mid \boldsymbol{X}_t = \boldsymbol{x}_t] + (1 - \delta_t) \mathbb{E}_{\mathrm{LI}}[\theta_{\mathrm{D}} \mid \boldsymbol{X}_t = \boldsymbol{x}_t]$ with a minus sign on the control term, inconsistent with lines 421, 430, and 818 where it represents expected successes under the less-informative prior.
   - **Counterexample & Repair** ([`Baselines.lean`](Papers/arxiv_2401_15694/Baselines.lean)): `Papers.arxiv_2401_15694.robustnessRewardLiteral` formalizes the literal formula, and `Papers.arxiv_2401_15694.robustnessRewardLiteral_lt_zero_counterexample` exhibits $n = 1, p = 1$, uniform Beta prior, and $\pi \equiv 1$ where the expected literal reward is $-1/2 < 0$ whereas the intended `Papers.arxiv_2401_15694.robustnessSuccessReward` equals $+1/2 > 0$.

4. **Section 3.2 (`CMDP_for_RA_binary_arxiv.tex:521`): Terminal-state index collision in LP reward vector**
   - **Discrepancy**: The displayed formula for $\boldsymbol{r}$ sets $r_j = \sum_{\boldsymbol{x} \in \mathcal{X}} \dots$ over all $\boldsymbol{x} \in \mathcal{X}$ rather than non-terminal states $\boldsymbol{x} \in \mathcal{X}_{<n}$. In 1-based indexing (TeX line 520, $i : \mathcal{X} \mapsto \{1, \dots, d_{\le n}\}$), terminal indices $\{d_{<n} + 1, \dots, d_{\le n}\}$ collide with non-terminal block-2 columns $i(\boldsymbol{x}') + d_{<n}$ (equivalently $\{d_{<n}, \dots, d_{\le n} - 1\}$ in 0-based `Fin` indexing), so nonzero terminal rewards corrupt non-terminal action columns when $r(\boldsymbol{x}, \delta)$ is nonzero at $t = n$.
   - **Counterexample & Repair** ([`LPMatrices.lean`](Papers/arxiv_2401_15694/LPMatrices.lean), [`LinearProgram.lean`](Papers/arxiv_2401_15694/LinearProgram.lean)): `Papers.arxiv_2401_15694.lpRewardVecLiteral` formalizes the literal display and `Papers.arxiv_2401_15694.lpRewardVecLiteral_eq_lpRewardVec_of_terminal_zero` proves agreement when terminal rewards vanish; `Papers.arxiv_2401_15694.lpRewardVecLiteral_not_optimal_counterexample` constructs a genuine $n = 1, p = 1$ CMDP where no `Papers.arxiv_2401_15694.IsFeasibleCMDP_LPLiteral` occupancy vector extracts an optimal policy. The repaired `Papers.arxiv_2401_15694.lpRewardVec` restricts the indicator sum to $\boldsymbol{x} \in \mathcal{X}_{<n}$.

5. **Section 3.3 (`CMDP_for_RA_binary_arxiv.tex:561`, `563`): Epoch normalization $V_c / n$ vs $V_c / (n + 1)$**
   - **Discrepancy**: In Theorem 8 (Eqs. (14)–(15)), the Lagrangian sum over epochs $t = 0, \dots, n$ ($n + 1$ epochs) normalizes $V_c$ by $n$ rather than $n + 1$. Since $\sum_{t=0}^n \mathbb{E}^\pi[V_c / n] = \frac{n + 1}{n} V_c \ne V_c$, strong duality and KKT complementarity fail.
   - **Counterexample & Repair** ([`MinimaxSolution.lean`](Papers/arxiv_2401_15694/MinimaxSolution.lean)): `Papers.arxiv_2401_15694.cmdpLagrangianLiteral` formalizes the literal $V_c / n$ dual, and `Papers.arxiv_2401_15694.cmdpLagrangianLiteral_ne_optimalValue_counterexample` exhibits a feasible $n = 1, p = 1$ CMDP whose literal dual infimum is $1 \ne 1/2 = V$. The repaired `Papers.arxiv_2401_15694.cmdpLagrangian` normalizes $V_c$ by $n + 1$, recovering strong duality in `Papers.arxiv_2401_15694.cmdpDualMin_eq_cmdpOptimalValue`.

6. **Section 3.3 (`CMDP_for_RA_binary_arxiv.tex:563`–`564`): Missing primal feasibility in KKT sufficiency**
   - **Discrepancy**: Theorem 8 states that any optimizer $(\hat{\boldsymbol{\lambda}}, \hat{\pi})$ of the minimax problem satisfying the KKT complementarity condition (Eq. (15)) yields an optimal CMDP policy $\hat{\pi}$, without explicitly requiring $\hat{\pi}$ to be primal CMDP-feasible.
   - **Counterexample & Repair** ([`MinimaxSolution.lean`](Papers/arxiv_2401_15694/MinimaxSolution.lean)): `Papers.arxiv_2401_15694.kkt_without_feasibility_not_optimal_counterexample` exhibits a feasible $n = 1, p = 1$ CMDP together with $\hat{\lambda} = 0$ and $\hat{\pi} \equiv 1$ that minimizes $L$, maximizes the Lagrangian at $\hat{\lambda}$, and satisfies complementary slackness $0 = 0$, yet violates the primal constraint and is not CMDP-optimal. `Papers.arxiv_2401_15694.isOptimalCMDP_of_kkt` supplies the repaired theorem with explicit `IsFeasibleCMDP`.

7. **Section 3.3 (`CMDP_for_RA_binary_arxiv.tex:610`): Non-uniqueness from extremal values $\hat{\pi}(\boldsymbol{x}) \in \{1 - p, p\}$ alone**
   - **Discrepancy**: The remark following Algorithm 1 claims that if KKT holds and $\hat{\pi}(\boldsymbol{x}) \in \{1 - p, p\}$ for all $\boldsymbol{x} \in \mathcal{X}$, then $\hat{\pi}$ is the unique optimal policy, overlooking tie cases where $Q(\boldsymbol{x}, p) = Q(\boldsymbol{x}, 1 - p)$.
   - **Counterexample & Repair** ([`CuttingPlane.lean`](Papers/arxiv_2401_15694/CuttingPlane.lean)): `Papers.arxiv_2401_15694.kkt_extremal_values_not_unique_counterexample` uses $n = 1, p = 1$ with the uniform Beta prior and $\lambda = 0$, where $\hat{\pi} \equiv 1$ satisfies KKT, feasibility, and $\hat{\pi}(\boldsymbol{x}) \in \{0, 1\}$ everywhere, yet $\pi' \equiv 0$ is also optimal and differs at the positive-occupancy initial state. `Papers.arxiv_2401_15694.unique_optimal_of_kkt_strictBellman` proves uniqueness under strict nonzero `bellmanQDiff` on non-terminal states.

8. **Section 3.3 (`CMDP_for_RA_binary_arxiv.tex:623`, `627`, `629`–`631`): Algorithm 1 $x_1 \ge 0$ and stopping rule $L(\boldsymbol{\lambda}^*) \le 0$**
   - **Discrepancy**: Algorithm 1 assumes $V > 0$, enforcing $x_1 \ge 0$ in the master LP (line 623) and aborting with $f^* = -\infty$ whenever $L(\boldsymbol{\lambda}^*) \le 0$ (lines 627, 629–631). On feasible CMDPs with optimal value $V \le 0$ (e.g. negative-offset rewards or penalties), this prematurely returns $-\infty$ instead of converging to $V$.
   - **Counterexample & Repair** ([`CuttingPlane.lean`](Papers/arxiv_2401_15694/CuttingPlane.lean)): `Papers.arxiv_2401_15694.cuttingPlane_nonpositive_optimalValue_erratum_counterexample` constructs a feasible $n = 1, p = 1$ CMDP with $V = -1/2 < 0$, $L(0) = 1/2 > 0$, $L(1/2) = 0 \le 0$, and $L(\boldsymbol{\lambda}^*) \le 0$ for every dual minimizer $\boldsymbol{\lambda}^*$.

## Module Map

| Module | Contents & Key Theorems |
| :--- | :--- |
| [`Defs.lean`](Papers/arxiv_2401_15694/Defs.lean) | Core carriers (`Arm`, `Param`, `IsArmProb`, `TrialStep`, `History`, `ArmCounts`), state spaces (`stateSpaceAt`, `stateSpace`, `nonTerminalStateSpace`), RA policy classes (`IsRARProcedure`, `IsDRAProcedure`, `IsNonAdaptiveProcedure`), `MarkovPolicy`, `pathWeight`, `bernoulliLikelihood`, `expectedTotalReward`, `IsActionAffine`, `IsFeasibleCMDP`, `IsOptimalCMDP`, `cmdpOptimalValue`, `transformedReward`, `IsMarginalLikelihood`, `marginalPredictiveTransition`. |
| [`OperatingCharacteristics.lean`](Papers/arxiv_2401_15694/OperatingCharacteristics.lean) | Predecessor recursion for `pathWeight`, history-level `historyProb` projection onto `stateProb`, Fisher's exact test bridged to `TauCeti.Probability.hypergeometricWeight`, exactness (`≤ α`) under equal randomization and $H_0$, patient benefit, rejection rate, bias (`bias` vs `biasLiteral`), and MSE. |
| [`BayesianLikelihood.lean`](Papers/arxiv_2401_15694/BayesianLikelihood.lean) | Conjugate `BetaPrior` product measures (`betaPriorMeasure`), closed-form `betaBinomialMarginalLikelihood` bridge (Lemma 4), measure-level `IsFeasibleMeasureCMDP`/`IsOptimalMeasureCMDP`, change-of-measure CMDP reformulation (Theorem 5), and automatic domination under positive Beta priors. |
| [`LPMatrices.lean`](Papers/arxiv_2401_15694/LPMatrices.lean) | State-space dimensions (`numNonTerminalStates`, `numTerminalStates`, `numStates`, `numLPCols`), bijective `StorageMap`, block occupancy matrix `lpConservationMatrix`, `lpInitialVec`, and repaired vs literal LP reward vectors (`lpRewardVec`, `lpRewardVecLiteral`). |
| [`OccupancyLP.lean`](Papers/arxiv_2401_15694/OccupancyLP.lean) | Occupancy LP feasibility/optimality (`IsFeasibleCMDP_LP`, `IsOptimalCMDP_LP`), forward/backward maps (`policyOccupancy`, `occupancyToPolicy`), normalization $\sum_j \mu_j = n + 1$, and CMDP-LP equivalence. |
| [`LinearProgram.lean`](Papers/arxiv_2401_15694/LinearProgram.lean) | Standard-form LP reduction (`cmdpStdMatrix`) via `PaperLib.Optimization.LinearProgramming.StrongDuality`, Theorem 7 existence of optimal Markov policies, Lagrangian saddle multipliers, `lpRewardVecLiteral` counterexample, and sharpness examples. |
| [`MarkovDominance.lean`](Papers/arxiv_2401_15694/MarkovDominance.lean) | Theorem 6 Part 1 (history-to-Markov dominance by state marginalization), Theorem 6 Part 2 (optimal Markov policy with at most $|\mathcal{C}|$ strictly randomized states; deterministic when $\mathcal{C} = \emptyset$), and strictly randomized $p = 1$ Beta-prior witness. |
| [`Examples.lean`](Papers/arxiv_2401_15694/Examples.lean) | Example 1 (`CMDP-T` null-diagonal Beta prior and optimal policy existence), Example 2 (`CMDP-E` truncated Beta rectangle priors, posterior MSE total expectation, `cmdpE1Grid`, `cmdpE2Grid`, and optimal policy existence). |
| [`Baselines.lean`](Papers/arxiv_2401_15694/Baselines.lean) | Example 3 (`CMDP-R` prior-misspecification robustness, literal sign witness, mixture-prior identity), unconstrained backward-induction optimality, `DP` and `CRDP` baseline policies, `CMDP-E1` unit-square equivalence, and the `17/20 = 0.85` patient-benefit bound. |
| [`MinimaxSolution.lean`](Papers/arxiv_2401_15694/MinimaxSolution.lean) | Section 3.3 Theorem 8 minimax Lagrangian duality (`cmdpLagrangian`, `cmdpDualMin_eq_cmdpOptimalValue`), KKT sufficiency repaired with primal feasibility (`isOptimalCMDP_of_kkt`), $n = 1$ counterexamples for $V_c / n$ and missing feasibility, and backward recursion over $\{1 - p, 1/2, p\}$ (`bellmanValue_eq_sSup_expectedTotalReward`). |
| [`CuttingPlane.lean`](Papers/arxiv_2401_15694/CuttingPlane.lean) | Discrete policy envelope (`DiscreteCandidatePolicy`), convexity of `cmdpLagrangian`, `TauCeti.subdifferential` membership, Algorithm 1 finite termination via `Optimization.cuttingPlane_finite_termination`, relative optimality gap bounds, tie-free uniqueness, Section 3.3 counterexamples, and the $n = 2, p = 3/4$ joint non-vacuity witness. |
| [`CuttingPlaneGuarantees.lean`](Papers/arxiv_2401_15694/CuttingPlaneGuarantees.lean) | Algorithm 1 master-LP lower bounds, $\varepsilon_{\mathrm{tol}}$-optimality and exact dual-minimizer certificates upon termination, positivity of $L$ when $V > 0$, Farkas dual-ray unboundedness below of $L$ on infeasible CMDPs, and finite-step infeasibility detection ($L(\boldsymbol{\lambda}^*) \le 0$ in $\le 3^{|\mathcal{X}|}$ iterations). |

## Verification

Every declaration in `Papers.arxiv_2401_15694` is machine-checked in Lean 4 with zero
`sorry`s and depends solely on the standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).
