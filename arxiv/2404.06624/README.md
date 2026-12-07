# Smooth Actual EIRP Control for EMF Compliance with Minimum Traffic Guarantees

> This formalization is of v5 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **Lorenzo Maggi, Aloïs Herzog, Azra Zejnilagic, and Christophe Grangeat**,
*Smooth Actual EIRP Control for EMF Compliance with Minimum Traffic Guarantees*,
`arXiv:2404.06624v5` (`https://arxiv.org/abs/2404.06624`).

## Formalization Notes

### 1. Section IV-B, Equation (20) and Algorithm 4 (`EIRP_control_arxiv.tex:368-371, 404`)

- **Source location**: `EIRP_control_arxiv.tex`, lines 368--371
  (Equation (20)) and line 404 (Algorithm 4), in
  version `arXiv:2404.06624v5`.
- **Source statement**: After replacing $c_t(\gamma)$ with its upper bound $\gamma$ in Equation (18),
  the text states that minimizing $\overline{Q}_t \gamma - V f^{(\alpha)}(\gamma)$ over
  $\gamma \in [\rho \overline{C}, \Gamma_t]$ leads to the closed-form expression
  $$\gamma_t^* = \min\left(\max\left(V / \overline{Q}_t^{1/\alpha}, \, \rho \overline{C}\right), \, \Gamma_t\right).$$
- **Mathematical note**:
  1. For $\alpha > 0$, by Equation (7) (`EIRP_control_arxiv.tex:135-141`), the derivative of the
     $\alpha$-fair utility function $f^{(\alpha)}(\gamma)$ on $\gamma > 0$ is
     $(f^{(\alpha)})'(\gamma) = \gamma^{-\alpha}$. Consequently, the derivative of the surrogate
     objective $\phi(\gamma) = \overline{Q}_t \gamma - V f^{(\alpha)}(\gamma)$ is
     $\phi'(\gamma) = \overline{Q}_t - V \gamma^{-\alpha}$. For $\overline{Q}_t > 0$, $V > 0$, and
     $\alpha > 0$, the unique stationary point solving $\phi'(\gamma) = 0$ is
     $$\gamma_0 = \left(\frac{V}{\overline{Q}_t}\right)^{1/\alpha} = \frac{V^{1/\alpha}}{\overline{Q}_t^{1/\alpha}},$$
     rather than $V / \overline{Q}_t^{1/\alpha}$. When $\alpha = 1$ (proportional fairness, which is
     the setting used in all numerical evaluations in Section IV-C) or $V = 1$, the two expressions
     coincide; for general $\alpha > 0$, $V / \overline{Q}_t^{1/\alpha}$ corresponds to the stationary
     point under the rescaled penalty weight $V_{\mathrm{eff}} = V^\alpha$.
  2. At the boundary case $\alpha = 0$ included in Equation (7) (`EIRP_control_arxiv.tex:138`, where
     $f^{(0)}(\gamma) = \gamma$), the exponent $1/\alpha$ in Equation (20) is undefined ($1/0$), and
     the affine surrogate objective $\phi(\gamma) = (\overline{Q}_t - V) \gamma$ on
     $[\rho \overline{C}, \Gamma_t]$ is minimized at $\Gamma_t$ when $\overline{Q}_t < V$ and at
     $\rho \overline{C}$ when $\overline{Q}_t \ge V$.
- **Lean formalization**:
  - Paper formula: `Papers.arxiv_2404_06624.dppControlPaper`
  - Exact surrogate minimizer ($\alpha > 0$): `Papers.arxiv_2404_06624.dppControlExact`
  - Coincidence at $\alpha = 1$ and under $V \mapsto V^\alpha$:
    `Papers.arxiv_2404_06624.dppControlPaper_eq_dppControlExact_of_alpha_eq_one` and
    `Papers.arxiv_2404_06624.dppControlPaper_eq_dppControlExact_rpow`
  - Repaired global minimization theorems on $[\rho \overline{C}, \Gamma_t]$ (in
    `Papers/arxiv-2404.06624/DPP.lean`):
    `Papers.arxiv_2404_06624.dppSurrogateObj_dppControlExact_le`,
    `Papers.arxiv_2404_06624.dppSurrogateObj_dppControlExact_le_of_zero_minService`, and
    `Papers.arxiv_2404_06624.dppSurrogateObj_zero_alpha_min`
  - Concrete counterexample for $\alpha \ne 1$ satisfying all standing assumptions
    ($\alpha = 2$, $V = 4$, $\overline{Q}_t = 1$, $\rho = 1/2$, $\overline{C} = 2$, $\Gamma_t = 10$):
    `Papers.arxiv_2404_06624.errata_eq20_counterexample` (in `Papers/arxiv-2404.06624/DPP.lean`),
    showing that `dppControlExact` attains the minimum objective value $4$ at $\gamma = 2$, whereas
    `dppControlPaper` evaluates to $\gamma = 4$ with objective value $5 > 4$, together with the
    explicit feasible trajectory realization
    `Papers.arxiv_2404_06624.errata_eq20_trajectory_witness` (with $W = 11$, $\overline{C} = 2$,
    $\rho = 1/2$, achieving $\overline{Q}_1 = 1$ and $\Gamma_1 = 10$).

### 2. Section III-C, Equation (13) and Appendix F (`EIRP_control_arxiv.tex:294, 533`)

- **Source location**: `EIRP_control_arxiv.tex`, line 294 (Equation (13)) and line 533 (Appendix F),
  in version `arXiv:2404.06624v5`.
- **Mathematical note**: In display Equation (13) and Appendix F, the summand subscript is
  printed as $c_{t-1}$ and $c_t$ respectively for the sliding-window sum
  $\sum_{i=1}^{\min(t,W-1)} [c_{t-i} - \rho \overline{C}]^+$ described in the surrounding prose
  and updated incrementally in Algorithm 3 (`EIRP_control_arxiv.tex:316`).
- **Lean formalization**: `Papers.arxiv_2404_06624.conservativeOmega` and
  `Papers.arxiv_2404_06624.alg3Omega_eq_conservativeOmega` (in
  `Papers/arxiv-2404.06624/BudgetAlgorithms.lean`) use the index $c_{t-i}$ matching Algorithm 3
  and Proposition 3.

## Source & Attribution

- **Title**: *Smooth Actual EIRP Control for EMF Compliance with Minimum Traffic Guarantees*
- **Author(s)**: Lorenzo Maggi, Alois Herzog, Azra Zejnilagic, Christophe Grangeat
- **Copyright**: Copyright © 2024 Lorenzo Maggi, Alois Herzog, Azra Zejnilagic, Christophe Grangeat (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2404.06624 (`arXiv:2404.06624v5`); arXiv cs.IT (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

This formalization covers the mathematical definitions, propositions, properties, algorithms, and
Appendix proofs of `arXiv:2404.06624v5` under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`), reusing canonical shared carriers from `Mathlib` and
`PaperLib`:

- **Section II (Problem Formulation)**:
  - Directional Equivalent Isotropic Radiated Power $\mathrm{EIRP}(\phi, \theta) = P \, G(\phi, \theta)$
    (Eq. (1)) and free-space power density $S(\phi, \theta) = \mathrm{EIRP}(\phi, \theta) / (4 \pi R^2)$
    (Eq. (2)).
  - Period-averaged directional EIRP (`slotAvgEirp`) and segment EIRP consumption
    $c_t = \max_{(\phi, \theta) \in \mathcal{A}} \langle \mathrm{EIRP}(\phi, \theta) \rangle_t$
    over a nonempty finite angular segment $\mathcal{A}$ (Eq. (3)).
  - Sliding-window actual EIRP compliance constraint
    $\frac{1}{W} \sum_{i = t - \min(t, W-1)}^t c_i \le \overline{C}$ (Eq. (4)), control capping
    constraint $0 \le c_t \le \gamma_t$ (Eq. (5)), and minimum guaranteed service level
    $\gamma_t \ge \rho \overline{C}$ (Eq. (6)), including feasibility of the cautious policy
    $\gamma_t = \overline{C}$ for $\rho \le 1$ and an explicit trajectory non-vacuity witness.
  - The $\alpha$-fairness utility function $f^{(\alpha)}(x)$ (Eq. (7)) via the shared
    `Optimization.alphaUtilityReal` carrier from `PaperLib.Optimization.AlphaFairness`,
    deterministic and expected time-averaged $\alpha$-fairness objectives (`avgAlphaFair`,
    `expectedAvgAlphaFair`, Eq. (8)), derivative $x^{-\alpha}$, strict monotonicity, and concavity
    on $(0, \infty)$.
- **Section III (EIRP Budget & Appendices A--F)**:
  - Sliding-window maximum excess $\Omega_t$ (Eq. (9)), exact EIRP budget
    $\Gamma_t = \rho \overline{C} + \overline{C}(1 - \rho) W - \Omega_t$ (Eq. (10)), exact
    window-slack infimum identity, fixed-history and closed-loop $\rho \to 1$ continuity limits,
    and **Proposition 1** characterizing the feasible control set $[\rho \overline{C}, \Gamma_t]$
    (both local window sufficiency/tightness and full trajectory extension equivalence).
  - Auxiliary lookback excess $\Omega_t^n$ (Eq. (11)), **Proposition 2** establishing the
    recursion $\Omega_{t+1}^{n+1} = [\Omega_t^n + c_t - \rho \overline{C}]^+$ (Eq. (12)) using
    Mathlib's positive part `PosPart.posPart` (`x⁺`), closed-loop invariance
    $\rho \overline{C} \le \Gamma_t$, and **Algorithm 1** computing the exact budget $\Gamma_t$
    from scratch in $O(W)$ steps.
  - Maximizing lookback index $\ell_t^n$ and $\ell_t$, **Properties 1--3** governing constant-time
    updates of $\Omega_{t+1}$ and $\ell_{t+1}^{n+1}$, general greedy budget depletion when
    $\ell_t < W - 1$, and **Algorithm 2** maintaining the exact budget $\Gamma_t$ iteratively
    (`BudgetAlgorithms.lean`).
  - Conservative window excess $\widetilde{\Omega}_t$ (Eq. (13)), conservative budget
    $\widetilde{\Gamma}_t$ (Eq. (14)), **Proposition 3** ($\widetilde{\Gamma}_t \le \Gamma_t$),
    **Algorithm 3** updating $\widetilde{\Gamma}_t$ in $O(1)$ operations per period, exactness
    in the low-consumption ($c \le \rho \overline{C}$) and high-consumption ($c \ge \rho \overline{C}$)
    regimes, and a strict separation witness ($\widetilde{\Gamma}_t < \Gamma_t$) in the
    intermediate-load regime (`BudgetAlgorithms.lean`).
- **Section IV (Smooth EIRP Control & Appendix G)**:
  - General Drift-Plus-Penalty virtual queue $Q_{t+1} = [Q_t + Y_t]^+$, deterministic and
    stochastic mean-rate stability limits ($\lim_{t \to \infty} \mathbb{E}[Q_t]/t = 0$),
    quadratic Lyapunov drift-plus-penalty upper bounds, and per-slot argmin optimality
    (Eqs. (15)--(17)), formalized in the reusable `PaperLib.Probability.Control.DriftPlusPenalty`
    module and recalled in `DPP.lean`.
  - EIRP virtual queue $\overline{Q}_{t+1} = [\overline{Q}_t + c_t - \overline{C}]^+$ (Eq. (19)),
    ideal and upper-bound surrogate DPP objectives (Eq. (18)), closed-form DPP control rule
    (Eq. (20)), exact surrogate minimization on $[\rho \overline{C}, \Gamma_t]$ (including the
    $\rho = 0$, $\alpha = 0$, and $Q \to 0^+$ boundary cases; see also `## Formalization Notes` for the exponent
    $1/\alpha$ on $V$ when $\alpha \ne 1$), and counterexample + feasible trajectory witness.
  - **Proposition 4** proving that under the sliding-window EMF compliance constraint, the
    uninflated virtual queue $\overline{Q}_t$ reaches $0$ at least once in every window of $W$
    consecutive periods, causing the uninflated DPP control to peak at $\Gamma_t$ at least once
    every $W$ periods (`DPP.lean`).
  - The $\beta$-inflated virtual queue
    $\overline{Q}^\beta_{t+1} = [\overline{Q}^\beta_t + c_t - \beta \overline{C}]^+$ ($0 \le \beta < 1$,
    Eq. (21)), antitonicity in $\beta$, strict positivity under sustained load $c_t \ge \overline{C}$,
    monotonicity in $V$ and $\beta$, sequence-level and causal response-driven closed-loop EMF
    compliance of **Algorithm 4** under the paper's standing assumptions, and non-vacuity witnesses
    (`Control.lean`).

Note: Section IV-C ("Numerical evaluations") reports empirical simulation plots over synthetic
Zipf traffic demands; the analytical exactness, separation, and monotonicity claims discussed in
Section IV-C (`EIRP_control_arxiv.tex:420, 440-443`) are formalized as theorems in
`BudgetAlgorithms.lean` and `Control.lean`.

## Section-to-Module Mapping

| Paper Section | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| Section II (`EIRP_control_arxiv.tex:90-153`) | `Papers/arxiv-2404.06624/Formulation.lean` | `eirp`, `powerDensity`, `slotAvgEirp`, `segmentConsumption`, `windowSum`, `actualEirp`, `SatisfiesEmfAt`, `SatisfiesEmf`, `SatisfiesCap`, `SatisfiesMinService`, `IsFeasibleTrajectory`, `cautiousControl_isFeasibleTrajectory`, `avgAlphaFair`, `expectedAvgAlphaFair`, `strictMonoOn_alphaUtilityReal`, `concaveOn_alphaUtilityReal`, `isFeasibleTrajectory_nonvacuous` |
| Section III (intro & III-A) & Appendices A--B (`EIRP_control_arxiv.tex:155-232, 459-482`) | `Papers/arxiv-2404.06624/Budget.lean` | `excessSum`, `omegaN`, `omega`, `budget`, `budget_eq_inf_windowSlack`, `prop1_feasible_sufficiency`, `prop1_budget_tightness`, `prop1_mem_feasibleSet_iff`, `prop1_exists_feasibleTrajectory_iff`, `tendsto_budget_of_rho_nhds_one`, `tendsto_budget_nhdsWithin_one_of_le_budget`, `prop2_omegaN_succ_succ`, `budget_ge_minService_of_le_budget`, `omegaFromScratch`, `alg1_budgetFromScratch_eq_budget` |
| Sections III-B--III-C, IV-C (analytical) & Appendices C--F (`EIRP_control_arxiv.tex:233-320, 440-442, 486-537`) | `Papers/arxiv-2404.06624/BudgetAlgorithms.lean` | `ellN`, `ell`, `property1_omega_succ_of_ell_lt`, `property2_ellN_succ_succ`, `property3_omega_succ_of_ge`, `greedy_budget_depletion_of_ell_lt`, `alg2State`, `alg2Budget_eq_budget`, `conservativeOmega`, `conservativeBudget`, `prop3_conservativeBudget_le_budget`, `alg3Budget_eq_conservativeBudget`, `conservativeBudget_eq_budget_of_le`, `conservativeBudget_eq_budget_of_ge`, `exists_conservativeBudget_lt_budget` |
| Sections IV-A--IV-B & Appendix G (`EIRP_control_arxiv.tex:336-389, 541-551`) | `Papers/arxiv-2404.06624/DPP.lean` | `virtualQueue`, `stochasticVirtualQueue`, `lim_avg_nonpos_of_meanRateStable`, `lim_expected_avg_nonpos_of_meanRateStable`, `lyapunovDrift`, `half_lyapunovDrift_add_penalty_le`, `expected_half_lyapunovDrift_add_penalty_le`, `eirpQueue`, `dppIdealObj_le_dppSurrogateObj`, `dppControlPaper`, `dppControlExact`, `dppSurrogateObj_dppControlExact_le`, `dppSurrogateObj_zero_alpha_min`, `errata_eq20_counterexample`, `errata_eq20_trajectory_witness`, `prop4_exists_eirpQueue_eq_zero`, `prop4_dppControl_peaks_at_budget` |
| Sections IV-B--IV-C (`EIRP_control_arxiv.tex:390-420`) | `Papers/arxiv-2404.06624/Control.lean` | `eirpQueueBeta`, `eirpQueueBeta_anti_beta`, `eirpQueueBeta_pos_of_ge_threshold`, `alg4Control`, `alg4ControlExact`, `alg4Control_mono_beta`, `alg4Control_mono_V`, `alg4_isFeasibleTrajectory`, `alg4Exact_isFeasibleTrajectory`, `alg4ClosedLoop_isFeasibleTrajectory`, `alg4ExactClosedLoop_isFeasibleTrajectory`, `alg4_closedLoop_nonvacuous`, `alg4ClosedLoop_demand_witness` |
| Root Umbrella | `Papers/arxiv-2404.06624.lean` | Re-exports `Formulation`, `Budget`, `BudgetAlgorithms`, `DPP`, and `Control` |
