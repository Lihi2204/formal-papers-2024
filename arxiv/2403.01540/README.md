# Formalization of `arXiv:2403.01540v2` (`QHetFed` & `Hier-Local-QSGD`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete Lean 4 formalization of Seyed Mohammad Azimi-Abarghouyi and Viktoria Fodor, *"A Hierarchical Federated Learning Approach for the Internet of Things"*, `arXiv:2403.01540v2`, verified completely under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero custom axioms and zero `sorry`s.

## Source & Attribution

- **Title**: *A Hierarchical Federated Learning Approach for the Internet of Things*
- **Author(s)**: Seyed Mohammad Azimi-Abarghouyi, Viktoria Fodor
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/2403.01540 (`arXiv:2403.01540v2`); arXiv cs.LG (2025)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All mathematical definitions, algorithms, lemmas, theorems, corollaries, analytical remarks, and runtime optimization results in Sections II–IV and the Appendix of `IEEEIoTJournal_QHetFed.tex` are formalized faithfully on canonical `EuclideanSpace ℝ (Fin d)`, `TauCeti.HasLipschitzGrad`, `TauCeti.IsPolyakLojasiewicz`, `ProbabilityTheory.miniBatchAvg`, and `MeasureTheory` product probability spaces (`Measure.pi`, `Measure.prod`, `Measure.infinitePi`), inside `namespace Papers.arxiv_2403_01540`, using only standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

Because several printed inequalities in `arXiv:2403.01540v2` are mathematically false as stated under their printed constants or unrestricted parameters (see [Formalization Notes](#formalization-notes)), the main convergence, error-comparison, and optimization theorems are proved in their **sharp repaired forms** alongside explicit Lean formalizations of the printed expressions and concrete Lean counterexamples disproving each erroneous printed statement. Section V reports empirical CIFAR-10 CNN training benchmarks (`Figures 2–9`, `Table I`), which fall outside mathematical proof formalization; every analytical model and optimization formula used in Section IV is formalized and proved.

## Module Map

| Module | Contents & Main Declarations |
| :--- | :--- |
| [`Papers.arxiv_2403_01540`](Papers/arxiv_2403_01540/) | Root umbrella re-exporting all 25 modules. |
| [`ProbabilityTools`](Papers/arxiv_2403_01540/ProbabilityTools.lean) | Finite-product Markov kernel $L^2$ propagation (`memLp_two_comp_kernel`), orthogonal conditional increments, and step-wise martingale difference Pythagorean identities. |
| [`SystemAndAlgorithms`](Papers/arxiv_2403_01540/SystemAndAlgorithms.lean) | System model (`totalDevices`, `totalSamples`, `localLoss`, `localGrad`, `globalLoss`, `globalGrad`, `hasLipschitzGrad_localLoss`, `hasLipschitzGrad_globalLoss`), `IsUnbiasedQuantizer`, concrete $s$-level QSGD (`qsgdMeasure`, `qsgdQuantizer`, `qsgdCoord_of_coord_zero`, `qsgdVarianceBound`, `isUnbiasedQuantizer_qsgd`), `IsUnbiasedStochGrad`, `miniBatchMeasure`/`miniBatchGrad` (`isUnbiasedStochGrad_miniBatchGrad`), `dataHeterogeneity`/`HasHeterogeneityBound`, `pl_const_le_smoothness`, `QHetFed` (`qhetFedIntraTraj`, `qhetFedLocalTraj`, `qhetFedClusterModel`, `qhetFedRound`, `qhetFedIter`), and `Hier-Local-QSGD` (`hierLocalClusterTraj`, `hierLocalRound`, `hierLocalIter`). |
| [`QHetFedProbability`](Papers/arxiv_2403_01540/QHetFedProbability.lean) | Repaired `QHetFed` step conditions and error (`qhetFedStepCond1Repaired`, `qhetFedStepCond2Repaired`, `qhetFedErrorRepaired`), canonical spaces (`QHetFedRoundSpace`, `QHetFedSeqSpace`), evaluators (`qhetFedRoundAt`, `qhetFedIterFin`), and nested quantizer variance bounds. |
| [`ConvergenceQHetFedOneRound`](Papers/arxiv_2403_01540/ConvergenceQHetFedOneRound.lean) | Strong measurability and `MemLp 2` regularity for `qhetFedIntraTraj`, `qhetFedLocalTraj`, and `qhetFedRoundAt`. |
| [`QHetFedRoundExpectation`](Papers/arxiv_2403_01540/QHetFedRoundExpectation.lean) | Exact telescoping trajectory formulas and one-round expected update `integral_qhetFedRoundAt_sub`. |
| [`QHetFedMartingale`](Papers/arxiv_2403_01540/QHetFedMartingale.lean) | Step-wise conditional variance and Cauchy–Schwarz bounds for `QHetFed`. |
| [`QHetFedStageMartingale`](Papers/arxiv_2403_01540/QHetFedStageMartingale.lean) | Intra-set and local-batch stage martingale $L^2$ bounds (`integral_intra_martingale_sq`, `integral_batch_martingale_sq`). |
| [`QHetFedStageVariance`](Papers/arxiv_2403_01540/QHetFedStageVariance.lean) | Unified two-stage martingale-plus-drift $L^2$ bound (`integral_weighted_stage_update_sq`). |
| [`QHetFedDescent`](Papers/arxiv_2403_01540/QHetFedDescent.lean) | Trajectory drift $L^2$ bounds and nested quantizer orthogonality (`integral_nested_quantizer_weighted_sum_sq`). |
| [`QHetFedDriftSum`](Papers/arxiv_2403_01540/QHetFedDriftSum.lean) | Tight summed device-step trajectory drift bound (`sum_integral_qhetFedTraj_sub_sq`). |
| [`QHetFedRoundVariance`](Papers/arxiv_2403_01540/QHetFedRoundVariance.lean) | One-round expected squared update bound (`integral_qhetFedRoundAt_sub_sq`). |
| [`QHetFedOneRoundDescent`](Papers/arxiv_2403_01540/QHetFedOneRoundDescent.lean) | One-round descent (`qhetFed_oneRound_descent_general`, `qhetFed_oneRound_descent`) and PL contraction (`qhetFed_oneRound_pl_descent`). |
| [`QHetFedSeqGrowth`](Papers/arxiv_2403_01540/QHetFedSeqGrowth.lean) | Joint strong measurability (`qhetFedRoundAt_joint_sm`) and affine-in-`‖w₀‖^2` trajectory growth bounds. |
| [`QHetFedSeqRegularity`](Papers/arxiv_2403_01540/QHetFedSeqRegularity.lean) | Quadratic round growth (`qhetFedRoundAt_sq_norm_growth`), prefix independence, finite-horizon `MemLp 2` regularity, and loss integrability (`integrable_loss_sub_of_memLp_two`). |
| [`QHetFedConvergence`](Papers/arxiv_2403_01540/QHetFedConvergence.lean) | **Theorem 1**: `qhetFed_convergence_sum`, `qhetFed_convergence`, `qhetFed_convergence_of_isMin`, `qhetFed_convergence_randomInit`, and infinite-horizon `qhetFed_convergence_iter`. |
| [`QHetFedCorollaries`](Papers/arxiv_2403_01540/QHetFedCorollaries.lean) | **Remarks 1–4** and **Corollaries 1–3**: contraction monotonicity, equal cluster-size optimality, error separability/monotonicity, fixed-sum $(\tau,\gamma)$ threshold trade-off at $N/C - 1$ (`qhetFed_gap_tradeoff_le_of_lt`, `qhetFed_gap_tradeoff_lt_of_lt`, `qhetFed_gap_tradeoff_le_of_gt`, `qhetFed_gap_tradeoff_lt_of_gt`), $\gamma = 1$ single-local-step specialization (`qhetFed_convergence_singleLocal`), and $C = 1, q_2 = 0$ specialization (`qhetFed_convergence_singleCluster`). |
| [`QHetFedOptimization`](Papers/arxiv_2403_01540/QHetFedOptimization.lean) | **Lemma 2** (`qhetFedRateErrorRepaired`, `qhetFedRateErrorPrinted`, `qhetFed_convergence_rate`, `qhetFed_convergence_rate_of_isMin`, `qhetFed_convergence_rate_iter`) and **Section IV** delay-constrained optimization (`compTime`, `commTimeDE`, `qhetFedIterDelay`, `qhetFedTotalRuntime`, `hierLocalIterDelay`, `hierLocalTotalRuntime`, `delayConstrainedSum_eq`, `delayConstrainedGamma_eq`, `optObjective_eq_optJ`, `hasDerivAt_optJ`, `deriv_optJ_eq_zero_iff`, `optJ_min_attained_at_candidate`, `optObjective_delayConstrained_min`). |
| [`HierLocalProbability`](Papers/arxiv_2403_01540/HierLocalProbability.lean) | Repaired `Hier-Local-QSGD` step condition (`hierLocalStepCondRepaired`) and error (`hierLocalErrorRepaired`), canonical stage/round/sequence probability spaces, `MemLp 2` regularity, and loss integrability. |
| [`HierLocalExpectation`](Papers/arxiv_2403_01540/HierLocalExpectation.lean) | Stage-level residual martingales and exact one-round expected update `integral_hierLocalRoundAt_sub`. |
| [`HierLocalMartingale`](Papers/arxiv_2403_01540/HierLocalMartingale.lean) | Stage residual orthogonality and weighted stage update $L^2$ bounds for `Hier-Local-QSGD`. |
| [`HierLocalDriftSum`](Papers/arxiv_2403_01540/HierLocalDriftSum.lean) | Local trajectory drift (`integral_hierLocalLocalTraj_sub_sq`) and summed drift bound (`sum_integral_hierLocalDrift_sq`). |
| [`HierLocalRoundVariance`](Papers/arxiv_2403_01540/HierLocalRoundVariance.lean) | One-round squared update bound (`integral_hierLocalRoundAt_sub_sq`) for `Hier-Local-QSGD`. |
| [`HierLocalConvergence`](Papers/arxiv_2403_01540/HierLocalConvergence.lean) | **Lemma 1** (`hierLocal_oneRound_descent_general`, `hierLocal_oneRound_descent`, `hierLocal_oneRound_pl_descent`, `hierLocal_convergence_sum`, `hierLocal_convergence`, `hierLocal_convergence_of_isMin`, `hierLocal_convergence_randomInit`, `hierLocal_convergence_iter`). |
| [`QHetFedComparison`](Papers/arxiv_2403_01540/QHetFedComparison.lean) | **Section III** comparison (`qhetFedErrorPrinted`, `hierLocalStepCondPrinted`, `hierLocalErrorPrinted`), four-part decompositions of $\Delta = \bar{e} - e$, sharp positivity in the regime `(3 ≤ τ ∧ 2 ≤ γ) ∨ (2 ≤ τ ∧ 3 ≤ γ)`, and **Remarks 5–7**. |
| [`QHetFedExamplesAndErrata`](Papers/arxiv_2403_01540/QHetFedExamplesAndErrata.lean) | Joint non-degenerate domain witness (`witness_joint_bounds`) and explicit Lean counterexamples disproving all compiled errata in `arXiv:2403.01540v2`. |

## Formalization Notes

This section records mathematical inaccuracies identified in the compiled LaTeX source of Seyed Mohammad Azimi-Abarghouyi and Viktoria Fodor, *"A Hierarchical Federated Learning Approach for the Internet of Things"*, `arXiv:2403.01540v2` (`IEEEIoTJournal_QHetFed.tex`), together with Lean 4 counterexamples verified under standard Lean axioms in [`QHetFedExamplesAndErrata.lean`](Papers/arxiv_2403_01540/QHetFedExamplesAndErrata.lean) and repaired formalizations in the corresponding modules.

### 1. Assumption 4 (Eq. (19)): Boundary Case $\delta = 0$

- **Printed claim**: Assumption 4 (Eq. (19)) assumes $\delta \geq 0$ in $\|\nabla F(\mathbf{w})\|^2 \geq 2\delta(F(\mathbf{w}) - F^*)$, while Theorem 1 (Eq. (22)) and Lemma 1 (Eq. (32)) divide by $1 - c = \mu(\tau + \gamma)\delta$ and $1 - \bar{c} = \mu\tau\gamma\delta$ in $\frac{1 - c^T}{1 - c}$.
- **Issue**: When $\delta = 0$ (which holds, for example, on the constant zero objective $F \equiv 0$), $c = 1 - \mu(\tau + \gamma)\cdot 0 = 1$, causing division by zero in $\frac{1 - c^T}{1 - c}$.
- **Lean disproof & repair**: Proved in `erratum_assumption4_zero_delta` (`QHetFedExamplesAndErrata.lean`). Requiring `0 < δ` (as enforced by `TauCeti.IsPolyakLojasiewicz`) and `c < 1` justifies the closed-form division, while the finite-sum recurrences `qhetFed_convergence_sum` (`QHetFedConvergence.lean`) and `hierLocal_convergence_sum` (`HierLocalConvergence.lean`) hold for all `0 ≤ δ ≤ L` without dividing by `1 - c`.

### 2. Theorem 1 (Eqs. (20)–(24)), Corollaries 2–3 (Eqs. (26)–(30)), and Appendix Proof

- **Printed claim**: Theorem 1 uses step-size conditions Eqs. (20) and (21) and steady-state error Eq. (24) in the optimality gap Eq. (22), derived via Appendix inequalities starting at Eq. (57) and continuing through the local-update drift and cross-stage variance bounds; Corollary 2 ($\gamma = 1$, Eqs. (26)–(27)) and Corollary 3 ($C = 1, q_2 = 0$, Eqs. (28)–(30)) specialize those formulas.
- **Issues**:
  1. Appendix Eq. (57) and the analogous local-update drift bound in the Appendix drop the factor of $2$ in Young's inequality $\|a + b\|^2 \leq 2\|a\|^2 + 2\|b\|^2$, writing $\|a + b\|^2 \leq \|a\|^2 + \|b\|^2$ (similarly, the subsequent Appendix step separating intra-set and local gradient sums drops the factor of $2$).
  2. The Appendix variance expansion of $\bigl\|\sum_i \mathbf{g}_{i,t}^l + \sum_j \nabla F_n^l(\mathbf{w}_{n,\tau,j,t}^l, \boldsymbol\xi_{n,\tau,j,t}^l)\bigr\|^2$ treats the two sums as orthogonal; however, $\mathbf{w}_{n,\tau,j,t}^l$ depends on $\mathbf{g}_{i,t}^l$, so exact gradients across the two stages have nonzero cross inner products.
  3. Printed condition Eq. (20) omits $\gamma$ from the $L\mu$ linear term, omits $\frac{\gamma(\gamma-1)}{2}$ from the $L^2\mu^2$ term, and lacks factors of $2$ from Young's inequality and inner-product splitting; similarly, printed condition Eq. (21) omits $\tau$ from its linear $L\mu$ term and $2\tau\gamma$ from its $L^2\mu^2$ term. Printed $e$ in Eq. (24) is strictly smaller than the bound justified by valid inequalities (`erratum_error_strictly_larger`).
  4. The deterministic one-device, one-cluster instance $d = 1, C = 1, N = [1], \tau = 1, \gamma = 1, T = 1, \mu = \frac{1}{2}, F(w) = \frac{1}{2}\|w\|^2, w_0 = e_0, q_1 = q_2 = \sigma^2 = G^2 = 0$ satisfies all standing assumptions as well as printed Eq. (20) ($\frac{1}{4} \geq 0$), printed Eq. (21) ($\frac{1}{2} \geq 0$), printed Corollary 2 condition Eq. (26) ($\frac{1}{4} \geq 0$), and printed Corollary 3 conditions Eqs. (28)–(29) ($\frac{1}{4} \geq 0, \frac{1}{2} \geq 0$) with $c = 0$, yet $\mathbb{E}[F(w_1)] - F^* = \frac{1}{32} > 0 = c^1 (F(w_0) - F^*) + e_{\text{printed}}$.
- **Lean disproofs & repairs**:
  - Appendix disproofs: `erratum_appendix_sq_norm_add` (Eq. (57): $4 > 2$) and `erratum_appendix_orthogonality_false` (cross-stage orthogonality in the Appendix: $\frac{81}{625} \neq \frac{41}{625}$).
  - Printed theorem/corollary counterexamples: `erratum_thm1_printed_counterexample`, `erratum_cor2_printed_counterexample` (using explicit `qhetFedCor2ErrorPrinted` and `qhetFedCor2StepCondPrinted`), `erratum_cor3_printed_counterexample`, and `erratum_error_strictly_larger` (`QHetFedExamplesAndErrata.lean`).
  - Repaired bounds: `qhetFedStepCond1Repaired`, `qhetFedStepCond2Repaired`, `qhetFedErrorRepaired` (`QHetFedProbability.lean`), `qhetFed_convergence` (`QHetFedConvergence.lean`), `qhetFed_convergence_singleLocal`, and `qhetFed_convergence_singleCluster` (`QHetFedCorollaries.lean`).

### 3. Lemma 1 for `Hier-Local-QSGD` (Eqs. (31)–(34))

- **Printed claim**: Lemma 1 states convergence of `Hier-Local-QSGD` under Eq. (31) with optimality gap Eq. (32), contraction factor Eq. (33), and steady-state error Eq. (34).
- **Issues**: Printed condition Eq. (31) omits the cluster-size factors $\max_l N_l$ and $\max_l \frac{1}{N_l}$, omits a factor of $\gamma$ in the $q_1$ quadratic drift coefficient ($q_1 \tau$ instead of $4 q_1 \tau \gamma^2 \max_l \frac{1}{N_l}$), and lacks the factors of $2$ from Young's inequality and martingale splitting; printed $\bar{e}$ (Eq. (34)) similarly undercounts constants by factors of $2$ and $(1 + 2 q_1)$ vs. $(1 + q_1)$ (`erratum_error_strictly_larger`). Even for $C = 1, N = [1], \tau = 2, \gamma = 5$, printed Eq. (31) holds at $\mu = \frac{1}{12}, q_1 = q_2 = 0$ ($\frac{1}{36} \geq 0$, $\bar{c} = \frac{1}{6}$) while the optimality gap bound fails ($\frac{1}{2}(11/12)^{20} > \frac{1}{12}$), and similarly at $\mu = \frac{5}{252}$ ($\frac{1}{15876} \geq 0$) under two-point unbiased quantization with $q_2 = 4$.
- **Lean disproofs & repairs**: Proved in `erratum_lemma1_printed_counterexample` and `erratum_lemma1_quantized_printed_counterexample` (`QHetFedExamplesAndErrata.lean`); repaired in `hierLocalStepCondRepaired`, `hierLocalErrorRepaired` (`HierLocalProbability.lean`), and `hierLocal_convergence` (`HierLocalConvergence.lean`).

### 4. Section III Error Comparison (Eqs. (35)–(39)): Unconditional Positivity of $\Delta$

- **Printed claim**: Following Eq. (35), Section III describes $\Delta = \bar{e} - e = \Delta^{Q_1} + \Delta^{Q_2} + \Delta^{\text{local-comp}} + \Delta^{\text{het}}$ (Eqs. (35)–(39)) as unconditionally positive ("which is positive").
- **Issue**: Without restricting $(\tau, \gamma)$, the combinatorial coefficients $\tau\gamma - \tau - \gamma$ and $\frac{(\gamma^2 - 1)\tau(\tau - 1)}{2} - \tau\gamma$ can be zero or strictly negative. Specifically, at $\tau = 1, \gamma = 1$, all of $\Delta^{Q_1}, \Delta^{Q_2}, \Delta^{\text{het}}, \Delta$ are strictly negative; even at $\tau = 2, \gamma = 2$, both $\Delta^{Q_1}$ (`deltaQ1Printed`, and `deltaQ1Repaired` for $q_1 = 1$) and printed $\Delta$ (for $C = 2, N = 2, L = \mu = \sigma^2 = B = q_1 = 1, q_2 = G^2 = 0$) are strictly negative (`-1/2 < 0`, `-2 < 0`).
- **Lean disproof & repair**: Proved in `erratum_section3_unconditional_pos_false` (`QHetFedExamplesAndErrata.lean`). Positivity holds precisely in the sharp regime `(3 ≤ τ ∧ 2 ≤ γ) ∨ (2 ≤ τ ∧ 3 ≤ γ)`, established for every printed and repaired component in `QHetFedComparison.lean` (`errorIncreasePrinted_pos`, `errorIncreaseRepaired_pos`, and companion lemmas).

### 5. Algorithm 2 Cloud Aggregation Typo

- **Printed claim**: The final line of Algorithm 2 prints $\mathbf{w}_{t+1} = \mathbf{w}_t + \frac{1}{N_l} \sum_l N_l Q_2(\mathbf{w}_{t+1}^l - \mathbf{w}_t)$, using $\frac{1}{N_l}$ outside the sum over $l$ instead of the total device count $\frac{1}{N}$.
- **Issue**: On heterogeneous cluster sizes (e.g., $N = [2, 3]$) with uniform inputs $z_l = e_0$, the weights sum to $\frac{5}{2} \neq 1$ for $l = 0$ instead of normalizing by $N = 5$.
- **Lean disproof & repair**: Proved in `erratum_alg2_cloud_update` (`QHetFedExamplesAndErrata.lean`); repaired using `(totalDevices N : ℝ)⁻¹` in `hierLocalRound` (`SystemAndAlgorithms.lean`).

### 6. Lemma 2 (Eq. (40)): Convergence-Rate Error Constant

- **Printed claim**: Eq. (40) prints steady-state rate error `qhetFedRateErrorPrinted` with leading coefficients $\frac{L^2\mu^2}{2}$, $L\mu$, and $G^2$ under conditions Eqs. (20) and (21).
- **Issue**: Dividing one-round descent by $\frac{\mu(\tau+\gamma)}{2}$ doubles the error coefficients to $2L^2\mu^2$, $2L\mu$, and $2G^2$ (`qhetFedRateErrorRepaired`). In addition, under printed Eqs. (20) and (21), the same deterministic parameters ($d = 1, C = 1, N = [1], \tau = 1, \gamma = 1, \mu = \frac{1}{2}, w_0 = e_0$) at $T = 2$ give $\frac{1}{2}\sum_{t=0}^1 \|\nabla F(w_t)\|^2 = \frac{17}{32} > \frac{16}{32} = \frac{2(F(w_0)-F^*)}{\mu(\tau+\gamma)T} + \text{printed error}$.
- **Lean disproof & repair**: Proved in `erratum_lemma2_printed_counterexample` and `erratum_error_strictly_larger` (`QHetFedExamplesAndErrata.lean`); repaired in `qhetFedRateErrorRepaired` and `qhetFed_convergence_rate` (`QHetFedOptimization.lean`).

### 7. Section IV Parameter Optimization Candidate Set

- **Printed claim**: Following Eqs. (47)–(49), Section IV states $\tau_{\text{opt}} = \arg\min_{\{1, (-b_0 \pm \sqrt{b_0^2 - 4 a_0 c_0}) / (2 a_0)\}} J(\tau)$.
- **Issues**:
  1. When $a_0 = 0$ (e.g., $K = \frac{4}{3}, r = 1, A = 5$, where $a_0 = b_0 = 0$ and $c_0 = -10$), the quadratic root formula divides by zero (evaluating in Lean to $0 \notin [1, 2]$), while $J(2) = \frac{8}{3} < \frac{7}{2} = J(1)$ attains its unique minimum at the right endpoint $2 = \frac{A - 1}{1 + r}$.
  2. Even when $a_0 \neq 0$ and $b_0^2 - 4 a_0 c_0 \geq 0$ (e.g., $K = \frac{1}{2}, r = 1, A = 5$, where $a_0 = -\frac{5}{2}$ and discriminant is $150$), both quadratic roots $5 \pm \sqrt{6}$ can lie strictly outside the feasible interval $[1, \frac{A-1}{1+r}] = [1, 2]$, so the unique constrained minimizer is the omitted right endpoint $\tau = 2$ ($J(2) = 1 < \frac{9}{4} = J(1)$).
- **Lean disproofs & repair**: Proved in `erratum_section4_candidate_degenerate` and `erratum_section4_candidate_missing_endpoint` (`QHetFedExamplesAndErrata.lean`); complete case-covered closed-form attainment (`1`, `(A - 1)/(1 + r)`, quadratic roots when `a₀ ≠ 0`, or linear root `-c₀/b₀` when `a₀ = 0 ∧ b₀ ≠ 0`) proved in `optJ_min_attained_at_candidate` (`QHetFedOptimization.lean`).
