# Dynamic Coalition Portfolio Selection with Recursive Utility (`arXiv:2402.04895v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

- **Authors**: Hanxiao Wang, Chao Zhou
- **E-print**: [arXiv:2402.04895v1](https://arxiv.org/abs/2402.04895) (`math.OC`, `math.PR`, 2024-02-07)
- **Modules**: `Papers.arxiv_2402_04895` (`Papers/arxiv_2402_04895/*.lean`)
- **Axioms**: Proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Scope

This Lean 4 formalization covers the mathematical results of Sections 2–5 and Appendices A–C of `arXiv:2402.04895v1` (`ES-SP-arxiv.tex`):

- **Section 2 & Appendix A (`Model.lean`, `WealthSDE.lean`, `ValueODE.lean`, `RecursiveUtility.lean`)**: Continuous-time Black–Scholes coalition market, admissible essentially bounded nonnegative measurable strategies $(L_+^\infty(0, T))^{2N}$ (`isAdmissibleControl_iff_memLp_top`), geometric Brownian motion wealth process satisfying the controlled forward SDE (`wealthProcess_satisfies_sde`), Epstein–Zin recursive utility aggregator and terminal utility, Pareto optimality and equal-weight scalarization (`isParetoOptimal_of_isMaxOn_equalWeightObj`), global Carathéodory well-posedness and uniform positive bounds for the single-strategy backward value ODE (`exists_unique_isValueOdeSol`, Proposition 2.1), Markovian BSDE verification (`recursiveUtility_bsde_condExp`, Proposition 2.1), and discounted CRRA specialization (`recursiveUtility_crra_reduction`).
- **Section 3 (`TimeInconsistency.lean`)**: CRRA auxiliary dynamic optimization problem, closed-form solution and uniqueness for the auxiliary Bernoulli ODE (`crraBernoulliSol_isSol`, `crraBernoulliSol_unique`), dynamic programming optimality of the pre-committed strategy (`preCommitted_maximizes_crraAuxiliaryObj`), and time-inconsistency under heterogeneous discount rates (`preCommitted_time_inconsistent`).
- **Section 4 & Appendices B–C (`EquilibriumODE.lean`, `Verification.lean`, `HamiltonianVerification.lean`)**: Spike perturbations (`spikeStrategy`), Equilibrium Pareto Investment-Consumption Strategy (`IsEPICS`, Definition 4.1), monotonicity of value functions in discount rates (`equilibriumOde_antitone_rho`), uniform positive a priori bounds (`equilibriumOde_apriori_bounds`), global well-posedness of the coupled nonlinear equilibrium HJB ODE (`equilibrium_ode_well_posedness`, Theorem 4.5), global concavity maximization of the reduced Hamiltonian (`reducedHamiltonian_le_at_equilibrium`), Verification Theorem (`verification_theorem`, Theorem 4.4), and existence of an EPICS under assumption `(A1)` (`exists_epics_of_assumptionA1`, Corollary 4.6).
- **Section 5 (`QualitativeAnalysis.lean`)**: Monotonicity and regime reversal of equilibrium consumption with respect to discount rates across $\gamma \in (0, 1 - \alpha]$ and $\gamma \in [1 - \alpha, 1)$ (`equilibrium_consumption_monotone_of_assumptionA1`, Proposition 5.1), comparison with the one-agent model (`oneAgentOde_iff_equilibriumOde`, `exists_unique_isOneAgentOdeSol`, `oneAgent_consumption_monotone`, `oneAgent_consumption_monotone_of_params`), comparison with the CRRA model and marginal benefit calculus (`crra_equilibrium_consumption_homogeneous`, `recursive_equilibrium_consumption_heterogeneous`, `reducedHamiltonian_hasDerivAt_c`), and intended-domain witnesses for the parameter regimes of Section 5.4 (`section5Regime1_witness`, `section5Regime2_witness`).

## Module Map

| Source Section | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| Section 2 | `Papers/arxiv_2402_04895/Model.lean` | `MarketParams`, `CoalitionParams`, `IsAdmissibleControl`, `IsAdmissibleStrategy`, `epsteinZinAggregator`, `IsParetoOptimal`, `wealthProcess` |
| Section 2 (eq. `(2.1)`) | `Papers/arxiv_2402_04895/WealthSDE.lean` | `wealthProcess_satisfies_sde` |
| Section 2 (`Proposition 2.1`), Appendix A | `Papers/arxiv_2402_04895/ValueODE.lean` | `IsValueOdeSol`, `exists_unique_isValueOdeSol` |
| Section 2 (`Proposition 2.1`, eq. `(2.3)`) | `Papers/arxiv_2402_04895/RecursiveUtility.lean` | `recursiveUtilityProcess`, `recursiveUtility_bsde_condExp`, `recursiveUtility_crra_reduction` |
| Section 3 | `Papers/arxiv_2402_04895/TimeInconsistency.lean` | `crraAuxiliaryObj`, `crraBernoulliSol_isSol`, `preCommitted_maximizes_crraAuxiliaryObj`, `preCommitted_time_inconsistent` |
| Section 4.2 (`Theorem 4.5`), Appendix C | `Papers/arxiv_2402_04895/EquilibriumODE.lean` | `IsEquilibriumOdeSol`, `SatisfiesAssumptionA1`, `equilibriumOde_antitone_rho`, `equilibrium_ode_well_posedness` |
| Section 4.1–4.2 (`Definition 4.1`, eqs. `(4.9)`–`(4.10)`), Appendix B | `Papers/arxiv_2402_04895/Verification.lean` | `spikeStrategy`, `equilibriumPi`, `equilibriumC`, `IsEquilibriumOdeSol.isValueOdeSol`, `IsEPICS` |
| Section 4.2 (`Theorem 4.4`, `Corollary 4.6`), Appendix B | `Papers/arxiv_2402_04895/HamiltonianVerification.lean` | `reducedGenerator`, `reducedHamiltonian`, `reducedHamiltonian_le_at_equilibrium`, `verification_theorem`, `exists_epics_of_assumptionA1` |
| Section 5 (`Proposition 5.1`, Sections 5.2–5.4) | `Papers/arxiv_2402_04895/QualitativeAnalysis.lean` | `equilibrium_consumption_monotone_of_assumptionA1`, `oneAgentOde_iff_equilibriumOde`, `exists_unique_isOneAgentOdeSol`, `oneAgent_consumption_monotone_of_params`, `crra_equilibrium_consumption_homogeneous`, `section5Regime1_witness`, `section5Regime2_witness` |

## Formalization Notes

1. **Discount rate exponent in the Section 2 CRRA specialization (`Section 2`, eq. `(2.5)`, `ES-SP-arxiv.tex`, line 481)**:
   - **Note**: When $\alpha = 1 - \gamma$, the additively separable aggregator eq. `(2.4)` (line 476) is $g_i(q, y) = \alpha^{-1}[q^\alpha - \rho_i(1-\gamma)y] = \alpha^{-1} q^\alpha - \rho_i y$, so solving the linear BSDE eq. `(2.3)` with terminal value $Y_i(T) = \frac{X(T)^{1-\gamma}}{1-\gamma} = \alpha^{-1} X(T)^\alpha$ yields the discount factor $e^{-\rho_i(r-s)}$ and $e^{-\rho_i(T-s)}$, whereas eq. `(2.5)` (line 481) prints $e^{-\alpha\rho_i(r-s)}$ and $e^{-\alpha\rho_i(T-s)}$.
   - **Counterexample**: For $N = 1$, $T = 1$, $\nu = 0$, $\mu = 1$, $\sigma = 1$, $\gamma = 1/2$, $\alpha = 1/2$, $\rho_1 = 2$, $x_0 = 1$, and $(\pi, c) = (0, 0)$ (so $X(s) \equiv 1$), the true CRRA BSDE solution satisfies $Y_1(0) = \alpha^{-1} e^{-\rho_1 T} X(T)^\alpha = 2 e^{-2}$, whereas the literal formula with exponent $-\alpha\rho_1 T$ evaluates to $\alpha^{-1} e^{-\alpha\rho_1 T} = 2 e^{-1} \ne 2 e^{-2}$ (`Papers.arxiv_2402_04895.errata_section2_asau_crra_exponent_counterexample` in `Papers/arxiv_2402_04895/QualitativeAnalysis.lean`).
   - **Resolution**: `recursiveUtility_crra_bsde` and `recursiveUtility_crra_reduction` in `Papers/arxiv_2402_04895/RecursiveUtility.lean` formalize the exact discounted CRRA BSDE and expectation representation with discount rate $\rho_i$.

2. **Omitted risk-free rate term in the Section 3 auxiliary Bernoulli ODE (`Section 3`, `ES-SP-arxiv.tex`, line 613)**:
   - **Note**: In the auxiliary CRRA problem on $[t, T]$ (with $\alpha = 1 - \gamma$), the linear coefficient of the backward Bernoulli ODE for $\theta^t(s)$ is written $\frac{\alpha(\mu-\nu)^2}{2(1-\alpha)\sigma^2}\theta^t(s)$, omitting the risk-free drift contribution $\alpha\nu\theta^t(s)$ that appears in the general value ODE (eq. `(2.6)`, line 497) and equilibrium ODE (eq. `(4.11)`, line 803).
   - **Counterexample**: For $N = 1$, $T = 1$, $\nu = 1$, $\mu = 2$, $\sigma = 1$, $\gamma = 1/2$, $\alpha = 1/2$, and $\rho_1 = 0$, the literal ODE solution $\theta^0_{\mathrm{lit}}(0)$ differs from the true CRRA value factor $\theta^0_{\mathrm{HJB}}(0)$ (`Papers.arxiv_2402_04895.errata_section3_bernoulli_drift_counterexample` in `Papers/arxiv_2402_04895/QualitativeAnalysis.lean`).
   - **Resolution**: Both the literal drift (`crraBernoulliLitDrift`) and the general-$\nu$ HJB drift (`crraBernoulliHjbDrift`) are formalized in `Papers/arxiv_2402_04895/TimeInconsistency.lean` (`crraBernoulliSol_isSol`, `crraBernoulliSol_unique`), and the time-inconsistency result (`preCommitted_time_inconsistent`) holds unconditionally for all $\nu \in \mathbb{R}$.

3. **Parameter threshold in condition `(A1)` and lower bound $\theta_i \ge 1$ (`Section 4.2`, eq. `(4.12)` line 833, and `Appendix C` line 1607)**:
   - **Note**: Condition `(A1)` (eq. `(4.12)`) is printed as $\max_{i=1,\dots,N} \rho_i \le \alpha\nu + \frac{(\mu-\nu)^2}{2\gamma\sigma}$ (omitting a factor of $\alpha$ on the Sharpe-ratio term and writing $\sigma$ instead of $\sigma^2$), and Appendix C (line 1607) asserts that this inequality implies $\theta_i(t) \ge 1$ on $[0, T]$.
   - **Counterexample**: For $N = 1$, $T = 1$, $\nu = 0$, $\mu = 2$, $\sigma = 2$, $\gamma = 1/2$, $\alpha = 1/2$, and $\rho_1 = 3/2$, the printed inequality $\rho_1 = 3/2 \le 0 + \frac{(2-0)^2}{2(1/2)(2)} = 2$ holds, yet at $t = 1$ where $\theta_1(1) = 1$, the equilibrium ODE yields $\dot{\theta}_1(1) = 1/2 > 0$, so $\theta_1(t) < 1$ for $t \in [0, 1)$ sufficiently close to $1$ (`Papers.arxiv_2402_04895.errata_section4_assumptionA1_lower_bound_counterexample` in `Papers/arxiv_2402_04895/QualitativeAnalysis.lean`).
   - **Resolution**: The sharp condition $\max_{i=1,\dots,N} \rho_i \le \alpha\nu + \frac{\alpha(\mu-\nu)^2}{2\gamma\sigma^2}$ (or $\gamma \in [1 - \alpha, 1)$) is formalized as `SatisfiesSharpA1` and proved to imply $\theta_i(t) \ge 1$ in `equilibriumOde_ge_one_of_sharp_bound`, while global existence and uniqueness of positive solutions to eq. `(4.11)` holds unconditionally for all $\rho \in \mathbb{R}^N$ (`equilibrium_ode_well_posedness_general` and `equilibrium_ode_well_posedness` in `Papers/arxiv_2402_04895/EquilibriumODE.lean`).

4. **Exponent in the Section 5.2 one-agent HJB ODE (`Section 5.2`, eq. `(5.2)`, `ES-SP-arxiv.tex`, line 958)**:
   - **Note**: Substituting $N = 1$ into eq. `(4.11)` (line 803) with one-agent consumption policy eq. `(5.1)` ($c^*(t) = \theta(t)^{-\alpha / ((1-\gamma)(1-\alpha))}$, line 949) yields the nonlinear term $(\alpha^{-1} - 1)(1 - \gamma)\theta(t)^{1 - \alpha / ((1-\gamma)(1-\alpha))}$, whereas eq. `(5.2)` (line 958) prints the exponent as $-\alpha / ((1-\gamma)(1-\alpha))$.
   - **Counterexample**: For $T = 1$, $\nu = 0$, $\mu = 1$, $\sigma = 1$, $\gamma = 1/2$, $\alpha = 1/2$, $\rho = 0$, and $y = 2$, the literal printed ODE right-hand side evaluates to $-9/8$, whereas the exact $N = 1$ reduction of eq. `(4.11)` evaluates to $-5/4 \ne -9/8$ (`Papers.arxiv_2402_04895.errata_section5_one_agent_ode_exponent_counterexample` in `Papers/arxiv_2402_04895/QualitativeAnalysis.lean`).
   - **Resolution**: `oneAgentOdeRhs` and `IsOneAgentOdeSol` formalize the exact $N = 1$ reduction of `equilibriumOdeRhs` (`oneAgentOdeRhs_eq_equilibriumOdeRhs`, `oneAgentOde_iff_equilibriumOde`, `exists_unique_isOneAgentOdeSol`), while `oneAgentLitOdeRhs` retains the literal printed right-hand side for comparison; the one-agent monotonicity theorems (`oneAgent_consumption_monotone`, `oneAgent_consumption_monotone_of_params`) hold for the exact $N = 1$ ODE.

## Source & Attribution

- **Title**: Dynamic Coalition Portfolio Selection with Recursive Utility
- **Authors**: Hanxiao Wang, Chao Zhou
- **Source**: [https://arxiv.org/abs/2402.04895](https://arxiv.org/abs/2402.04895) (`arXiv:2402.04895v1`)
- **License**: CC0 1.0 Universal (`CC0-1.0`), [https://creativecommons.org/publicdomain/zero/1.0/](https://creativecommons.org/publicdomain/zero/1.0/) ([legal code](https://creativecommons.org/publicdomain/zero/1.0/legalcode)).
- **Attribution**: Adapted into Lean 4 from `ES-SP-arxiv.tex`, provided without warranties; no endorsement by the original authors is implied.
