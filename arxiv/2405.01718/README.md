# Robust Risk-Sensitive Reinforcement Learning with Conditional Value-at-Risk

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Xinyi Ni and Lifeng Lai, *Robust Risk-Sensitive Reinforcement Learning with
Conditional Value-at-Risk* (`arXiv:2405.01718v1`).

## Formalization Notes

The notes below record four mathematical discrepancies identified in the compiled source of Xinyi Ni
and Lifeng Lai, *Robust Risk-Sensitive Reinforcement Learning with Conditional Value-at-Risk*,
`arXiv:2405.01718v1` (`paper_v1.tex`), together with the corresponding
Lean 4 counterexamples and amended statements.

---

### 1. Trajectory-Level vs. One-Step Kernel Likelihood-Ratio Dual in Equation (3)

- **Source location**: Section 3, Equation (3) (lines 130–134 of `paper_v1.tex`).
- **Source statement**: After introducing the trajectory-level robust $\mathrm{CVaR}_\alpha$
  objective in Equation (2),
  $$\min_{\pi \in \Pi_H} \max_{\tilde{P} \in \mathcal{P}} \mathrm{CVaR}_\alpha\!\left[\lim_{T \to \infty} \sum_{t=0}^T \gamma^t C(x_t, a_t) \,\middle|\, x_0, \pi\right],$$
  Equation (3) writes the inner dual maximization over
  $$\mathcal{U}_{\mathrm{CVaR}} = \left\{Q \ll \tilde{P} : 0 \le \frac{Q(x' \mid x, a)}{\tilde{P}(x' \mid x, a)} \le \frac{1}{\alpha}\right\}.$$
- **Note**: The dual representation of $\mathrm{CVaR}_\alpha(Z)$ for the
  trajectory return $Z = \sum_{t=0}^\infty \gamma^t C(x_t, a_t)$ under the trajectory law
  $P_{\tilde{P}, \pi, x_0}$ constrains the **trajectory** Radon–Nikodym derivative
  $(dQ_{\mathrm{traj}} / dP_{\tilde{P}, \pi, x_0})(\omega) \in [0, 1/\alpha]$. If instead one
  constrains the **one-step transition kernel** ratio
  $Q(x' \mid x, a) / \tilde{P}(x' \mid x, a) \in [0, 1/\alpha]$ independently at every step $t$,
  then the $T$-step trajectory likelihood ratio can grow as large as $(1/\alpha)^T$, allowing the
  adversary to concentrate probability mass on events of nominal trajectory probability smaller than
  $\alpha$.
- **Lean counterexample and amended statements**:
  - **Counterexample**:
    `Papers.arxiv_2405_01718.robustCVaRPolicyVal_lt_kernelRobustCVaRPolicyVal_bool`,
    `Papers.arxiv_2405_01718.exists_kernelRobustCVaRPolicyVal_gt_robustCVaRPolicyVal_bool`, and
    `Papers.arxiv_2405_01718.robustCVaROptVal_lt_kernelRobustCVaROptVal_bool`
    (`Papers/arxiv_2405_01718/TrajectoryDiscrepancy.lean`) exhibit a two-state Markov decision
    process (`S = Bool`, `A = Bool`) with uniform transition kernel $P(x' \mid x, a) = 1/2$, stage
    cost $C(\mathrm{true}, a) = 1$, $C(\mathrm{false}, a) = 0$, discount factor $\gamma = 1/2 \in [0, 1)$,
    singleton ambiguity set $\mathcal{P} = \{P\}$, and confidence level $\alpha = 1/2 \in (0, 1]$ for
    which the trajectory-level robust $\mathrm{CVaR}_{1/2}$ value is at most $7/8$ while the
    kernel-level dual objective (`Papers.arxiv_2405_01718.kernelRobustCVaRPolicyVal`) is at least $1$.
  - **Amended statements**:
    - Trajectory-level dual equivalence (`Papers.arxiv_2405_01718.dualTrajRobustCVaRPolicyVal_eq_robustCVaRPolicyVal`
      and `Papers.arxiv_2405_01718.dualTrajRobustCVaROptVal_eq_robustCVaROptVal` in
      `Papers/arxiv_2405_01718/Defs.lean`; trajectory Radon–Nikodym reduction
      `Papers.arxiv_2405_01718.sSup_rnRiskBudget_discountedReturn_eq_cvarPolicyVal` and
      `Papers.arxiv_2405_01718.sInf_sSup_rnRiskBudget_eq_cvarOptVal` in
      `Papers/arxiv_2405_01718/PredeterminedAmbiguity.lean`).
    - Kernel-level envelope composition (`Papers.arxiv_2405_01718.biUnion_rnKernelAmbiguitySet_eq`,
      `Papers.arxiv_2405_01718.kernelRobustCVaRPolicyVal_rnKernelAmbiguitySet_eq_envelopePolicyVal`, and
      `Papers.arxiv_2405_01718.kernelRobustCVaROptVal_rnKernelAmbiguitySet_eq_envelopeOptVal` in
      `Papers/arxiv_2405_01718/PredeterminedAmbiguity.lean`).

---

### 2. Kullback–Leibler Chain Inequality and $\mathrm{EVaR}$ Relaxation in Section 3.B

- **Source location**: Section 3.B (*KL Divergence*, lines 165–179 of `paper_v1.tex`, Equation (6)
  and the subsequent unnumbered $\mathrm{EVaR}_{\alpha'}$ problem).
- **Source statement**: For $\tilde{P}$ satisfying the forward Kullback–Leibler constraint
  $$D_{\mathrm{KL}}(\tilde{P}, P) = \sum_{x' \in \mathcal{X}} \tilde{P}(x' \mid x, a) \log\!\left(\frac{\tilde{P}(x' \mid x, a)}{P(x' \mid x, a)}\right) \le K = \ln \kappa \quad (\kappa \ge 1)$$
  and $Q \in \mathcal{U}_{\mathrm{CVaR}}(\tilde{P})$ satisfying
  $0 \le Q(x' \mid x, a) / \tilde{P}(x' \mid x, a) \le 1/\alpha$, Section 3.B claims that
  $$D_{\mathrm{KL}}(Q, P) \le -\ln \alpha + \frac{1}{\alpha} \ln \kappa = -\ln\!\left(\frac{\alpha}{\kappa^{1/\alpha}}\right)$$
  and states that the original robust $\mathrm{CVaR}_\alpha$ optimization problem is equivalent to
  minimizing $\mathrm{EVaR}_{\alpha'}$ with $\alpha' = \alpha / \kappa^{1/\alpha}$.
- **Note**:
  1. In the identity
     $$\sum_{x'} Q(x') \log \frac{Q(x')}{P(x')} = \sum_{x'} Q(x') \log \frac{Q(x')}{\tilde{P}(x')} + \sum_{x'} Q(x') \log \frac{\tilde{P}(x')}{P(x')},$$
     the first sum is at most $-\ln \alpha$, while in the second sum individual summands have the
     sign of $\tilde{P}(x') - P(x')$. When $Q$ places weight $1/\alpha$ on states where
     $\tilde{P}(x') > P(x')$ and weight $0$ on states where $\tilde{P}(x') < P(x')$, the negative
     contributions to $D_{\mathrm{KL}}(\tilde{P} \parallel P)$ are omitted while the positive
     contributions are amplified by $1/\alpha$. Consequently, $D_{\mathrm{KL}}(Q \parallel P)$ can
     strictly exceed $-\ln \alpha + \alpha^{-1} \ln \kappa$ under the forward-KL constraint
     $D_{\mathrm{KL}}(\tilde{P} \parallel P) \le \ln \kappa$.
  2. Even when $D_{\mathrm{KL}}(Q \parallel P) \le -\ln \alpha'$ holds (for instance when $K = 0$,
     i.e., $\kappa = 1$, where $\tilde{P} = P$ and $\alpha' = \alpha$), the Radon–Nikodym density
     ball $\{Q \ll P : dQ/dP \le 1/\alpha\}$ is a proper subset of the Kullback–Leibler ball
     $\{Q \ll P : D_{\mathrm{KL}}(Q \parallel P) \le -\ln \alpha\}$, so replacing robust
     $\mathrm{CVaR}$ by $\mathrm{EVaR}_{\alpha'}$ yields an upper-bound relaxation rather than an
     equality ($\mathrm{CVaR}_\alpha(Z) < \mathrm{EVaR}_\alpha(Z)$ in general).
- **Lean counterexamples and amended statements**:
  - **Counterexamples**:
    - `Papers.arxiv_2405_01718.exists_forwardKl_rn_exceeds_kl_bound_fin2`
      (`Papers/arxiv_2405_01718/KlAmbiguity.lean`, building on
      `ProbabilityTheory.exists_finKlDiv_gt_neg_log_add_inv_mul` in
      `PaperLib/Probability/Decision/EntropicRisk.lean`) constructs probability distributions
      $p = (99/100, 1/100)$, $\tilde{p} = (4/5, 1/5)$, $q = (0, 1)$ on `Fin 2` with $\alpha = 1/5$
      and $\kappa = \exp(D_{\mathrm{KL}}(\tilde{p} \parallel p)) \ge 1$ such that
      $D_{\mathrm{KL}}(\tilde{p} \parallel p) \le \ln \kappa$ and
      $q \in \mathrm{finRnAmbiguitySet}\,\tilde{p}\,\alpha^{-1}$, yet
      $D_{\mathrm{KL}}(q \parallel p) > -\ln(\alpha / \kappa^{1/\alpha})$.
    - `Papers.arxiv_2405_01718.finCVaR_lt_finEVaR_at_unit_budget_fin2`
      (`Papers/arxiv_2405_01718/KlAmbiguity.lean`) proves that at unit budget $\kappa = 1$
      ($K = \ln 1 = 0$) and $\alpha = 3/4$, for the uniform distribution $p = (1/2, 1/2)$ and cost
      $Z = (0, 1)$ on `Fin 2`, the robust $\mathrm{CVaR}$ value over
      $\tilde{p} \in \mathrm{finKlAmbiguitySet}\,p\,(\ln 1)$ equals $2/3$ and is strictly smaller
      than the transformed $\mathrm{EVaR}_{\alpha / 1^{1/\alpha}}$ value.
  - **Amended statements**:
    - Universal forward-KL chain bound with the sharp elementary lower bound $u \ln u \ge -e^{-1}$:
      `ProbabilityTheory.finKlDiv_le_of_rn_le` (`PaperLib/Probability/Decision/EntropicRisk.lean`)
      and `Papers.arxiv_2405_01718.mem_klKernelAmbiguitySet_of_kl_of_rn`,
      `Papers.arxiv_2405_01718.kernelRobustCVaRPolicyVal_kl_le_envelopePolicyVal_kl`,
      `Papers.arxiv_2405_01718.kernelRobustCVaROptVal_kl_le_envelopeOptVal_kl`
      (`Papers/arxiv_2405_01718/KlAmbiguity.lean`) prove that
      $D_{\mathrm{KL}}(Q \parallel P) \le -\ln(\alpha / \kappa^{1/\alpha}) + \alpha^{-1} e^{-1}$
      holds for all $\tilde{P} \in \mathrm{klKernelAmbiguitySet}\,P\,(\ln \kappa)$ and
      $Q \in \mathrm{rnKernelAmbiguitySet}\,\tilde{P}\,\alpha^{-1}$.
    - Unshifted $-\ln(\alpha / \kappa^{1/\alpha})$ bound under positive-part KL budget:
      `Papers.arxiv_2405_01718.mem_klKernelAmbiguitySet_of_posKl_of_rn`,
      `Papers.arxiv_2405_01718.kernelRobustCVaRPolicyVal_posKl_le_envelopePolicyVal_kl`, and
      `Papers.arxiv_2405_01718.kernelRobustCVaROptVal_posKl_le_envelopeOptVal_kl`
      (`Papers/arxiv_2405_01718/KlAmbiguity.lean`).
    - Exact trajectory and finite-state dual equivalence between the KL envelope problem in
      Equation (6) and the subsequent unnumbered $\mathrm{EVaR}_{\alpha / \kappa^{1/\alpha}}$
      problem:
      `Papers.arxiv_2405_01718.sSup_klRiskBudget_discountedReturn_eq_evarPolicyVal`,
      `Papers.arxiv_2405_01718.sInf_sSup_klRiskBudget_eq_evarOptVal`, and
      `Papers.arxiv_2405_01718.sSup_finKlAmbiguitySet_eq_finEVaR_div_rpow`
      (`Papers/arxiv_2405_01718/KlAmbiguity.lean`).

---

### 3. Next-Step Confidence Domain Scaling and Varying-Budget Feasibility in Section 4

- **Source location**: Section 4, Theorem 1 (lines 216–236 of `paper_v1.tex`), the unnumbered
  Bellman operator definition (lines 245–252), and the interpolated Bellman operator definition
  (Equation (10), lines 329–335).
- **Source statement**: In Theorem 1 and the Bellman operator definition, the perturbation density
  $\xi$ ranges over
  $$\mathcal{U}_{\mathrm{NCVaR}}(y, \vec{\kappa}(x, a), P(\cdot \mid x, a)) = \left\{\xi : \xi(x') \in \left[0, \frac{\vec{\kappa}(x, a)}{y}\right], \ \sum_{x' \in \mathcal{X}} \xi(x') P(x' \mid x, a) = 1\right\},$$
  the value function $V(x', \cdot)$ is defined on the confidence-level domain $\mathcal{Y} = (0, 1]$
  (with interpolation grid $0 = y_1 < \dots < y_{N(x)} = 1$ in `[0, 1]`), and the Bellman recursion
  evaluates $V(x', y \xi(x'))$ and $\mathcal{I}_{x'}[V](y \xi(x'))$ at the unnormalized next-step
  argument $y' = y \xi(x')$. (In addition, Equation (10) omits the argument $\vec{\kappa}(x, a)$ in
  $\mathcal{U}_{\mathrm{NCVaR}}(y, P(\cdot \mid x, a))$.)
- **Note**: Under Assumption 1, the uncertainty budget
  satisfies $1 \le \vec{\kappa}(x, a) \le K_{\max}$.
  1. When $\vec{\kappa}(x, a) > 1$ and $y \in (0, 1]$, a feasible density
     $\xi \in \mathcal{U}_{\mathrm{NCVaR}}(y, \vec{\kappa}(x, a), P(\cdot \mid x, a))$ has upper
     bound $\xi(x') \le \vec{\kappa}(x, a) / y$, so the unnormalized product $y \xi(x')$ takes
     values in $[0, \vec{\kappa}(x, a)] \subseteq [0, K_{\max}]$ and can strictly exceed $1$,
     leaving $\mathcal{Y} = (0, 1]$ and the $[0, 1]$ interpolation grid.
  2. When $\vec{\kappa}$ varies across state-action pairs (e.g., $\kappa_0 = 2$ at the first step
     and $\kappa_1 = 1$ at the second step), an unnormalized next-step confidence $y \xi_0(x') > \kappa_1$
     makes the second-stage perturbation set
     $\mathcal{U}_{\mathrm{NCVaR}}(y \xi_0(x'), \kappa_1, P(\cdot \mid x', a'))$ empty, violating
     the two-stage identity with unnormalized confidence and unscaled second-stage budget.
- **Lean counterexamples and amended statements**:
  - **Counterexamples**:
    - `Papers.arxiv_2405_01718.exists_ncvarXiSet_mul_gt_one_fin2`
      (`Papers/arxiv_2405_01718/NCVaRDecomp.lean`) exhibits a uniform distribution $p = (1/2, 1/2)$
      on `Fin 2`, confidence level $y = 3/4 \in (0, 1]$, and decision-dependent budget
      $\kappa_{x,a} = 2 \in [1, 2]$ satisfying Assumption 1, together with a feasible perturbation
      $\xi \in \mathrm{ncvarXiSet}\,(3/4)\,2\,p$ such that $y \cdot \xi(0) = 3/2 > 1$.
    - `Papers.arxiv_2405_01718.exists_varying_budget_empty_ncvarXiSet_fin2`
      (`Papers/arxiv_2405_01718/NCVaRDecomp.lean`) exhibits $\kappa_0 = 2$, $\kappa_1 = 1$,
      $y = 3/4$, and $\xi_0 = (2, 0) \in \mathrm{ncvarXiSet}\,(3/4)\,2\,p$ for which
      $\mathrm{ncvarXiSet}\,((3/4)\,\xi_0(0))\,1\,p = \emptyset$.
  - **Amended statements**:
    - Extended-domain formulation on $[0, B]$ with $B \ge \kappa(x, a)$ (e.g., $B = K_{\max}$):
      `Papers.arxiv_2405_01718.mul_mem_Icc_of_mem_ncvarXiSet`
      (`Papers/arxiv_2405_01718/NCVaRDecomp.lean`),
      `Papers.arxiv_2405_01718.ncvarBellmanOp_mono`,
      `Papers.arxiv_2405_01718.ncvarBellmanOp_add_const`,
      `Papers.arxiv_2405_01718.abs_ncvarBellmanOp_sub_le`, and
      `Papers.arxiv_2405_01718.concaveOn_mul_ncvarBellmanOp`
      (`Papers/arxiv_2405_01718/BellmanProperties.lean`), together with
      `Papers.arxiv_2405_01718.interpNCVaRBellmanOp_mono`,
      `Papers.arxiv_2405_01718.interpNCVaRBellmanOp_add_const`
      (`Papers/arxiv_2405_01718/InterpSlice.lean`),
      `Papers.arxiv_2405_01718.abs_interpNCVaRBellmanOp_sub_le`,
      `Papers.arxiv_2405_01718.concaveOn_mul_interpNCVaRBellmanOp`
      (`Papers/arxiv_2405_01718/InterpProperties.lean`), and
      `Papers.arxiv_2405_01718.abs_interpNCVaRBellmanOp_sub_ncvarBellmanOp_le`
      (`Papers/arxiv_2405_01718/InterpolatedBellman.lean`).
    - Normalized-confidence formulation on $\mathcal{Y} = (0, 1]$ updating
      $y' = y \xi(x') / \vec{\kappa}(x, a) \in [0, 1]$:
      `Papers.arxiv_2405_01718.div_mem_Icc_zero_one_of_mem_ncvarXiSet` and
      `Papers.arxiv_2405_01718.finNCVaR_twoStage_prod_decomp`
      (`Papers/arxiv_2405_01718/NCVaRDecomp.lean`, showing the second stage evaluates at
      normalized confidence $y \xi(x') / \kappa_1$ under $\kappa_2$, or unnormalized $y \xi(x')$
      under product budget $\kappa_1 \cdot \kappa_2$), together with
      `Papers.arxiv_2405_01718.normNCVaRBellmanOp_mono`,
      `Papers.arxiv_2405_01718.normNCVaRBellmanOp_add_const`,
      `Papers.arxiv_2405_01718.abs_normNCVaRBellmanOp_sub_le`, and
      `Papers.arxiv_2405_01718.concaveOn_mul_normNCVaRBellmanOp`
      (`Papers/arxiv_2405_01718/BellmanProperties.lean`),
      `Papers.arxiv_2405_01718.continuousOn_normNCVaRBellmanOp` and
      `Papers.arxiv_2405_01718.isNCVaRInitValue_normNCVaRBellmanOp`
      (`Papers/arxiv_2405_01718/BellmanContinuity.lean`),
      `Papers.arxiv_2405_01718.exists_fixedPoint_normNCVaRBellmanOp`,
      `Papers.arxiv_2405_01718.unique_fixedPoint_normNCVaRBellmanOp`, and
      `Papers.arxiv_2405_01718.abs_iterate_normNCVaRBellmanOp_sub_fixedPoint_le`
      (`Papers/arxiv_2405_01718/BellmanOptimality.lean`), and the normalized interpolated Bellman
      operator `Papers.arxiv_2405_01718.normInterpNCVaRBellmanOp` (`Operators.lean`) with
      Algorithm 2 convergence and mesh-error theorems in `InterpSlice.lean`, `InterpProperties.lean`,
      and `InterpolatedBellman.lean`.

---

### 4. Policy-Class Adaptivity and Budget-Compounding Gap in Theorem 2

- **Source location**: Section 4, Theorem 2 (lines 261–270 of `paper_v1.tex`, unnumbered optimality
  equation).
- **Source statement**: Theorem 2 asserts that the unique fixed point $V^*(x, y)$ of the Bellman
  equation $\mathbf{T}[V](x, y) = V(x, y)$ equals the optimal value of Equation (8) over
  history-dependent policies $\pi \in \Pi_H$:
  $$V^*(x, y) = \min_{\pi \in \Pi_H} \mathrm{NCVaR}_{y, \vec{\kappa}}\!\left(\lim_{T \to \infty} \sum_{t=0}^T \gamma^t C(x_t, a_t) \,\middle|\, x_0 = x, \pi\right).$$
- **Note**: Even under all standing assumptions ($\gamma \in [0, 1)$,
  Assumption 1), the nested Bellman fixed point $V^*$ differs from the trajectory-level optimum over
  $\Pi_H$ in two independent respects:
  1. **Policy adaptivity to adversarial tail weights even at unit budget ($\vec{\kappa} \equiv 1$)**:
     In the nested Bellman equation (Section 4), the minimization over $a \in \mathcal{A}$ at
     step $t + 1$ depends on the augmented confidence coordinate $y_{t+1} = y_t \xi_t(x_{t+1})$
     chosen by the previous-step worst-case density $\xi_t$, i.e., optimization is over
     $(x, y)$-augmented policies $\Pi_{\mathrm{aug}}$. In Equation (8), by contrast, a
     history-dependent policy $\pi \in \Pi_H$ depends only on $(x_0, a_0, \dots, x_t)$ and is fixed
     before the adversary selects trajectory weights. At unit budget $\vec{\kappa} \equiv 1$,
     $V^*(x_0, y) \le \mathrm{cvarOptVal}\,P\,C\,\gamma\,y\,x_0$ always holds, and the inequality
     can be strict.
  2. **Multiplicative budget compounding across horizons ($K > 1$)**: When $\vec{\kappa} \equiv K > 1$,
     even in a single-action MDP where policy adaptivity plays no role, the nested Bellman recursion
     applies the one-step budget $K$ at every transition (compounding to $K^t$ over $t$ steps),
     whereas Equation (8) constrains the trajectory-level Radon–Nikodym derivative by
     $K / y$. Thus the nested Bellman fixed point can strictly exceed Equation (8).
- **Lean counterexamples and amended statements**:
  - **Counterexamples**:
    - Unit-budget adaptivity separation (`Papers/arxiv_2405_01718/BellmanCounterexamples.lean`): on
      the $5$-state, $2$-action MDP (`sep1Kernel`, `sep1Cost`) with $\kappa \equiv 1$,
      $\gamma = 1/2$, and $y = 1/2$,
      `Papers.arxiv_2405_01718.sep1_fixedPoint_lt_cvarOptVal` and
      `Papers.arxiv_2405_01718.forall_fixedPoint_sep1_lt_cvarOptVal` prove that every bounded fixed
      point $V^*$ satisfies $V^*(0, 1/2) = 2/3 < 3/4 \le \mathrm{cvarOptVal}\,\mathrm{sep1Kernel}\,\mathrm{sep1Cost}\,(1/2)\,(1/2)\,0$.
    - Constant-budget compounding separation (`Papers/arxiv_2405_01718/BellmanPolicyComparison.lean`):
      on the single-action $2$-state MDP (`sep2Kernel`, `sep2Cost` on `Bool × Unit`) with constant
      budget $K = 2$, $\alpha = 1$, and $\gamma = 1/2$,
      `Papers.arxiv_2405_01718.sep2_ncvarTrajectoryOptVal_lt_augDynamicNormNCVaROptVal` proves that
      $\mathrm{ncvarTrajectoryOptVal} \le 7/8 < 1 \le V^*(\mathrm{false}, 1) = \mathrm{augDynamicNormNCVaROptVal}$.
  - **Amended statements**:
    - Exact dynamic-programming equality over augmented-state policies `AugPolicy`:
      `Papers.arxiv_2405_01718.fixedPoint_eq_augDynamicNormNCVaROptVal` and greedy attainment
      `Papers.arxiv_2405_01718.exists_greedyPolicy_normNCVaRBellmanOp`
      (`Papers/arxiv_2405_01718/BellmanOptimality.lean`).
    - Universal unit-budget comparison inequality $V^*(x_0, y) \le \mathrm{cvarOptVal}\,P\,C\,\gamma\,y\,x_0$:
      `Papers.arxiv_2405_01718.fixedPoint_const_one_le_cvarOptVal` and
      `Papers.arxiv_2405_01718.dynamicNCVaRFinite_const_one_le_cvarHistDynamicFinite`
      (`Papers/arxiv_2405_01718/BellmanPolicyComparison.lean`), and the exact policy-fixed
      multi-stage identity `Papers.arxiv_2405_01718.cvarHistDynamicInf_eq_cvarPolicyVal` /
      `Papers.arxiv_2405_01718.sInf_cvarHistDynamicInf_eq_cvarOptVal`
      (`Papers/arxiv_2405_01718/MultiStageDecomp.lean`, where the policy $\pi \in \Pi_H$ is held
      fixed before the nested $\xi$-suprema).

## Source & Attribution

- **Title**: *Robust Risk-Sensitive Reinforcement Learning with Conditional Value-at-Risk*
- **Authors**: Xinyi Ni and Lifeng Lai (Department of Electrical and Computer Engineering,
  University of California, Davis)
- **Copyright**: Copyright © 2024 Xinyi Ni and Lifeng Lai (retained under CC BY 4.0)
- **Source**: https://arxiv.org/abs/2405.01718 (`arXiv:2405.01718v1`, submitted 2024-05-02)
- **Source Paper License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`), canonical
  URL https://creativecommons.org/licenses/by/4.0/, full legal code
  https://creativecommons.org/licenses/by/4.0/legalcode
- **Disclaimer of Warranties**: The original work is licensed under CC BY 4.0 without warranties of
  any kind, as set forth in Section 5 of the CC BY 4.0 Legal Code
  (https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: The Lean 4 modules under `Papers/arxiv_2405_01718/`,
  `Papers/arxiv_2405_01718.lean`, `README.md`, and
  `## Formalization Notes` constitute an AI-generated formalization adapted from the
  source preprint `arXiv:2405.01718v1`. Mathematical definitions, theorem statements, and proofs
  have been translated into Lean 4 and organized into modular formal theories. No endorsement by or
  affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

Every mathematical definition, theorem, lemma, and algorithm convergence claim in Sections 2–5 of
`arXiv:2405.01718v1` is formalized inside `namespace Papers.arxiv_2405_01718` under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`), with no `megatheorem`s or open-conjecture
hypotheses:

- **Markov decision processes and ambiguity sets (Section 2.A)**: finite-horizon histories
  (`ProbabilityTheory.MDP.History`), history-dependent, Markovian, and stationary randomized
  policies (`ProbabilityTheory.MDP.HistoryPolicy`, `ProbabilityTheory.MDP.MarkovPolicy`,
  `ProbabilityTheory.MDP.StationaryPolicy`), Ionescu–Tulcea infinite-horizon trajectory probability
  measures (`ProbabilityTheory.MDP.trajMeasure`), infinite-horizon $\gamma$-discounted returns
  (`ProbabilityTheory.MDP.discountedReturn`), and rectangular $\varphi$-divergence,
  Radon–Nikodym, and Kullback–Leibler transition-kernel ambiguity sets.
- **Coherent risk measures and dual representations (Section 2.B)**: Conditional Value-at-Risk /
  Expected Shortfall (`ProbabilityTheory.rvExpectedShortfall`, `ProbabilityTheory.finCVaR`) and its
  Radon–Nikodym density dual representation across all $\alpha \in (0, 1]$, and Entropic
  Value-at-Risk (`ProbabilityTheory.entropicValueAtRisk`, `ProbabilityTheory.finEVaR`) and its
  Ahmadi–Javid / Donsker–Varadhan relative-entropy dual representation and coherence.
- **Robust $\mathrm{CVaR}$ optimization under predetermined ambiguity sets (Section 3)**:
  uniform boundedness and `IsGreatest` inner dual attainment, compactness of ambiguity sets and
  admissible policy spaces (`CompactSpaces`), continuity and Weierstrass minimax attainment
  (`Attainment`), trajectory-level dual reformulation
  (`Papers.arxiv_2405_01718.dualTrajRobustCVaRPolicyVal_eq_robustCVaRPolicyVal`), general
  single-supremum envelope reduction, exact Radon–Nikodym ambiguity reduction to
  $\mathrm{CVaR}_{\alpha / K}$ (Section 3.A, `PredeterminedAmbiguity`), and Kullback–Leibler chain
  bounds and $\mathrm{EVaR}_{\alpha / \kappa^{1/\alpha}}$ upper-bound relaxation (Section 3.B,
  `KlAmbiguity`).
- **Decision-dependent uncertainty, $\mathrm{NCVaR}$, and dynamic programming (Section 4)**:
  decision-dependent budgets $\vec{\kappa}(x, a) \in [1, K_{\max}]$ (Assumption 1), the Nested
  Conditional Value-at-Risk functional (`Papers.arxiv_2405_01718.ncvar`,
  `Papers.arxiv_2405_01718.finNCVaR`) with coherence and finite/measure-theoretic equivalence,
  two-stage and multi-stage $\mathrm{NCVaR}$ decomposition theorems (Theorem 1, `NCVaRDecomp` and
  `MultiStageDecomp`), monotonicity, translation invariance, $\gamma$-contraction, perspective and
  inner-$\xi$ concavity preservation, continuity on $(0, 1]$, and `IsNCVaRInitValue 1` preservation
  for both the exact $\mathrm{NCVaR}$ Bellman operator (Lemma 1, `BellmanProperties` and
  `BellmanContinuity`) and the piecewise-linear interpolated Bellman operator
  $\mathbf{T}_{\mathcal{I}}$ over state-dependent confidence grids $Y(x)$ of size $N(x)$
  (`InterpSlice` and `InterpProperties`), unique fixed-point existence, geometric $O(\gamma^t)$
  value-iteration convergence, and greedy stationary augmented-state policy optimality (`AugPolicy`,
  `fixedPoint_eq_augDynamicNormNCVaROptVal`) for Algorithms 1 and 2 (Theorem 2, `BellmanOptimality`),
  unit-budget policy-comparison lower bounds and strict separations against history-dependent
  trajectory optimization (`BellmanPolicyComparison` and `BellmanCounterexamples`), and explicit
  one-step, fixed-point, and $t$-step mesh approximation error bounds (`InterpolatedBellman`).
- **Experimental parameters and geometric confidence grid (Section 5)**: verification of the
  fixed-budget parameter scaling ($\alpha = 0.48$, $K = 2 \implies \alpha'_{\mathrm{CVaR}} = 0.24$,
  $\alpha'_{\mathrm{EVaR}} = 0.48 / 2^{1/0.48} < 0.24$), risk-aversion monotonicity as effective
  confidence levels decrease (`KlAmbiguity`), and the $21$-point geometric sample grid
  $y_{i+1} = \theta y_i$ with joint Section 5 and state-dependent $N(x)$ Algorithm 2 convergence
  witnesses (`InterpolatedBellman`). Empirical $64 \times 53$ grid-world training runs and
  simulation trajectories plotted in Figure 1 contain no mathematical theorem claims and are
  outside the formal scope.

Four mathematical discrepancies in `arXiv:2405.01718v1`—trajectory-level vs. one-step kernel-level
likelihood ratios in Equation (3), the forward Kullback–Leibler chain bound and $\mathrm{EVaR}$
relaxation in Section 3.B, next-step confidence scaling and varying-budget feasibility when
$\kappa(x, a) > 1$ in Section 4, and the policy-class adaptivity and budget-compounding gap between
the nested Bellman fixed point and history-dependent trajectory $\mathrm{NCVaR}$ in Theorem 2—are
documented with compiling counterexamples and amended theorems in `## Formalization Notes`.

## Section-to-Module Mapping

| Paper Section | Topic | Lean Module |
|:--- |:--- |:--- |
| Section 2.A | Histories, policies, Ionescu–Tulcea trajectory measures, and rectangular $\varphi$-divergence ambiguity sets | `PaperLib/Probability/Decision/MarkovDecisionProcess/HistoryPolicy.lean` |
| Section 2.B | $\mathrm{CVaR}$ Radon–Nikodym duality, $\mathrm{EVaR}$ relative-entropy duality, and KL chain inequalities | `PaperLib/Probability/Decision/RiskMeasure.lean`, `PaperLib/Probability/Decision/TotalVariationAmbiguity.lean`, `PaperLib/Probability/Decision/EntropicRisk.lean` |
| Section 3–4 (Definitions) | Robust $\mathrm{CVaR}$ objectives, dual equivalence, decision-dependent budgets, and measure-theoretic $\mathrm{NCVaR}$ coherence | `Papers/arxiv_2405_01718/Defs.lean` |
| Section 4 (Finite $\mathrm{NCVaR}$) | Finite-state `finNCVaR`, perturbation sets `ncvarXiSet`, and `Fin 2 × Bool` budget witnesses | `Papers/arxiv_2405_01718/FiniteNCVaR.lean` |
| Section 4 (Operators) | Exact, normalized, and state-dependent interpolated Bellman operators, `AugPolicy`, `IsNCVaRInitValue`, and joint witnesses | `Papers/arxiv_2405_01718/Operators.lean` |
| Section 3 & Section 3.A | Boundedness, inner dual attainment, single-supremum envelope reduction, and Radon–Nikodym reduction to $\mathrm{CVaR}_{\alpha/K}$ | `Papers/arxiv_2405_01718/PredeterminedAmbiguity.lean` |
| Section 3 (Eq. (3)) | Trajectory-level vs. one-step kernel-level likelihood-ratio separation on `Bool` | `Papers/arxiv_2405_01718/TrajectoryDiscrepancy.lean` |
| Section 3.B & Section 5 | Forward KL chain bounds, positive-part KL, $\mathrm{EVaR}$ duality, `Fin 2` discrepancies, and fixed-budget ordering | `Papers/arxiv_2405_01718/KlAmbiguity.lean` |
| Section 3 (Compactness) | Real-coordinate embeddings `kernelToReal` / `policyToReal` and Tychonoff compactness of feasible sets | `Papers/arxiv_2405_01718/CompactSpaces.lean` |
| Section 3 (Attainment) | Joint continuity on compact product spaces and Weierstrass minimax attainment for Section 3 objectives | `Papers/arxiv_2405_01718/Attainment.lean` |
| Section 4 (Theorem 1) | Decision-dependent reduction to $\mathrm{NCVaR}$, two-stage decomposition, confidence scaling, and varying-budget counterexample | `Papers/arxiv_2405_01718/NCVaRDecomp.lean` |
| Section 4 (Multi-stage Theorem 1) | Multi-stage induction on finite horizon $T$ and infinite-horizon equivalence `cvarHistDynamicInf_eq_cvarPolicyVal` | `Papers/arxiv_2405_01718/MultiStageDecomp.lean` |
| Section 4 (Lemma 1, P1–P4) | Monotonicity, translation invariance, contraction, and perspective/inner-$\xi$ concavity for `ncvarBellmanOp` and `normNCVaRBellmanOp` | `Papers/arxiv_2405_01718/BellmanProperties.lean` |
| Section 4 (Lemma 1 & Theorem 2 regularity) | $L^1$-retraction, continuity on $(0, 1]$, `IsNCVaRInitValue 1` preservation, and uniform-limit theorems | `Papers/arxiv_2405_01718/BellmanContinuity.lean` |
| Section 4 (Theorem 2 & Algorithm 1) | Fixed-point existence/uniqueness, geometric convergence, greedy policies, and `AugPolicy` optimality equality | `Papers/arxiv_2405_01718/BellmanOptimality.lean` |
| Section 4 (Policy Comparison) | Unit-budget lower bound $V^* \le \mathrm{cvarOptVal}$ and strict separation under $K = 2 > 1$ on `Bool × Unit` | `Papers/arxiv_2405_01718/BellmanPolicyComparison.lean` |
| Section 4 (Unit-Budget Counterexample) | $5$-state, $2$-action MDP exhibiting strict separation $V^*(0, 1/2) < \mathrm{cvarOptVal}$ at $\kappa \equiv 1$ | `Papers/arxiv_2405_01718/BellmanCounterexamples.lean` |
| Section 4 (Eq. (9) & Eq. (10), P1–P2) | Perspective box-supremum interpolation library; Equation (9) slice lemmas, rescaling, and monotonicity/translation invariance | `PaperLib/Probability/Control/PiecewiseLinear.lean`, `Papers/arxiv_2405_01718/InterpSlice.lean` |
| Section 4 (Eq. (10), P3–P4 & Continuity) | Contraction (P3), perspective/inner-$\xi$ concavity (P4), continuity on $(0, 1]$, and `IsNCVaRInitValue 1` preservation for $\mathbf{T}_{\mathcal{I}}$ | `Papers/arxiv_2405_01718/InterpProperties.lean` |
| Section 4 (Algorithm 2) & Section 5 | Algorithm 2 convergence, one-step/fixed-point/$t$-step mesh error bounds, and $21$-point geometric grid with joint and state-dependent witnesses | `Papers/arxiv_2405_01718/InterpolatedBellman.lean` |
| Umbrella | Top-level re-export of all paper modules | `Papers/arxiv_2405_01718.lean` |
