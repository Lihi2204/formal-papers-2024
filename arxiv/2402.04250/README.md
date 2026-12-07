# Computing Approximate Nash Equilibria for Integer Programming Games

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Aloïs Duguet, Margarida Carvalho, Gabriele Dragotto, and Sandra Ulrich Ngueveu, *Computing Approximate Nash Equilibria for Integer Programming Games* (`arXiv:2402.04250v1`, DOI: `10.1007/s11590-025-02221-5`).

## Source & Attribution

- **Title**: *Computing Approximate Nash Equilibria for Integer Programming Games*
- **Author(s)**: Aloïs Duguet, Margarida Carvalho, Gabriele Dragotto, Sandra Ulrich Ngueveu
- **Copyright**: Copyright © 2024 Aloïs Duguet, Margarida Carvalho, Gabriele Dragotto, Sandra Ulrich Ngueveu (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2402.04250v1 (`arXiv:2402.04250v1`); DOI: https://doi.org/10.1007/s11590-025-02221-5; Optimization Letters, 2025
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

This formalization covers the mathematical framework, equilibrium approximation theorems, piecewise-linear approximation guarantees, conic reformulations, and Cybersecurity Investment Game (CIG) model from `main.tex` (`arXiv:2402.04250v1`). All theorems are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

### Mathematical Scope Boundary

- **Formalized**: All definitions (`Definition 1`–`Definition 3`), equilibrium transfer results (`Proposition 1(i)`–`(ii)`), SGM inner-approximation and solver-gap stopping characterizations, uniform separable piecewise-linear approximation theorems and tangent-envelope geometry (`Figures 1a`–`1b`), the direct approximation procedure and $2$-level approximation procedure (`Algorithm 1`), the Cybersecurity Investment Game (`Eq. (3)`), nonlinear budget-cap equivalences, rotated second-order cone and exponential cone reformulations, three-phase curvature analysis of the nonconvex cost function, Table 1 instance parameter domain bounds, and Dolan–Moré performance profile and geometric mean properties.
- **Outside scope**: Empirical solver runtime measurements, wall-clock benchmark tables (`Table 2`, `Figures 2`–`4`), and proprietary solver behavior (`Gurobi`, `MOSEK`, `SCIP`) reported in Section 4.2 and the Appendix are computational experiments rather than mathematical theorems and are not formalized.

## Module Map

### Paper Formalization (`Papers/arxiv_2402_04250/`)

All declarations in the paper modules reside in `namespace Papers.arxiv_2402_04250` and are re-exported by `Papers/arxiv_2402_04250.lean`:

- [`Papers/arxiv_2402_04250/Basic.lean`](Papers/arxiv_2402_04250/Basic.lean): `MixedIntLinearGame`, `IntegerProgrammingGame`, continuous-integer coordinate equivalence `contIntEquiv`, strategy and profile sets, rationality and compactness (`Definition 1`), strict uniform absolute approximations `HasStrictAbsApproxOn` (`Definition 2`), mixed $\delta$-Nash and exact Nash equilibria `IsMixedEpsNashEquilibrium` / `IsMixedNashEquilibrium` with pure-deviation characterizations (`Definition 3`), and a concrete two-player mixed-integer IPG witness (`twoPlayerMixedIntGame_witness`).
- [`Papers/arxiv_2402_04250/ApproximationEquilibrium.lean`](Papers/arxiv_2402_04250/ApproximationEquilibrium.lean): Game payoff replacement `withPayoff`, separable payoff decomposition `hasStrictAbsApproxOn_decomp_payoff`, mixed and pure equilibrium transfer (`Proposition 1(i)`–`(ii)`), SGM inner-approximation monotonicity and solver-gap stopping criteria, separable PWL existence on compact boxes, discontinuous piecewise sandwich bounds and cubic tangent-envelope witness (`Figures 1a`–`1b`), direct and $2$-level approximation guarantees (`Algorithm 1`), and the unscaled stopping-tolerance counterexample (`sgm_unscaled_stopping_exceeds_target_counterexample`).
- [`Papers/arxiv_2402_04250/CybersecurityCosts.lean`](Papers/arxiv_2402_04250/CybersecurityCosts.lean): Inverse-square-root (`invSqrtSecCost`), logarithmic (`logSecCost`), and nonconvex (`nonconvexSecCost`) cybersecurity cost functions, unique budget-cap bijections (`existsUnique_budgetCap_of_strictMonoOn`), closed-form caps (`invSqrtSecCap`, `logSecCap`), strict convexity and exact rotated second-order cone (`isGreatest_invSqrtSecCost_rsocp_opt`) and exponential cone (`isGreatest_logSecCost_expCone_opt`) reformulations, and three-phase second-derivative curvature analysis (`not_exists_convex_then_concave_nonconvexSecCost`).
- [`Papers/arxiv_2402_04250/CybersecurityGame.lean`](Papers/arxiv_2402_04250/CybersecurityGame.lean): `CybersecurityInvestmentGame` structure, average cybersecurity level `avgSec`, market inverse demand `marketPrice`, cyberattack probability `damageProb`, natural payoff `cigPayoff` and separable decomposition `cigPayoff_eq_decomp`, packed mixed-integer coordinate embeddings (`toMixedIntLinearGame`, `toIntegerProgrammingGame`), compact box containment, and nonlinear-to-linear budget-constraint equivalences.
- [`Papers/arxiv_2402_04250/CybersecurityGameAnalysis.lean`](Papers/arxiv_2402_04250/CybersecurityGameAnalysis.lean): Continuity and global Borel measurability of CIG payoffs, univariate PWL approximation and `Proposition 1` / `Algorithm 1` equilibrium transfer instantiated on `CybersecurityInvestmentGame`, `Table 1` parameter domain `IsTable1CigParams` and uniform security-cap bounds, Dolan–Moré performance profile ratios (`perfRatio`) and geometric mean (`geomMean`) bounds, and a concrete two-player, two-market CIG witness (`twoPlayerTwoMarketCig_witness`).

### Reusable Library Foundations (`PaperLib/Optimization/`)

- `PaperLib/Optimization/GameTheory/MixedExtension.lean`: Product mixed-strategy measures (`prodMixedMeasure`) and expected payoffs (`expectedPayoff`) over `ProbabilityMeasure.SupportedOn` (extending `MixedDominance.lean` and `IsMixedNashEquilibriumOn`), Fubini unilateral disintegration (`expectedPayoff_update_eq_integral`), constrained mixed $\varepsilon$-Nash equilibria (`IsMixedEpsNashEquilibriumOn`), and uniform payoff-approximation stability (`isMixedEpsNashEquilibriumOn_of_approx`).
- `PaperLib/Optimization/PiecewiseLinear/Approximation.lean`: Uniform absolute approximation `Optimization.IsAbsApproxOn` and its algebraic calculus, uniform piecewise-linear approximation on compact intervals (`exists_pwl_isAbsApproxOn_Icc`) and product boxes (`exists_separable_pwl_isAbsApproxOn_box`), and exact tightness witnesses.
- Reused upstream `PaperLib` modules: `PaperLib/Optimization/Conic/ExponentialCone.lean` (`ProperCone.exponentialCone`, `ProperCone.expTriple`, `ProperCone.le_log_iff_expTriple_mem_exponentialCone`), `PaperLib/Optimization/Conic/SecondOrderCone.lean` (`ProperCone.rotatedSecondOrderCone`), `PaperLib/Optimization/GameTheory/MixedDominance.lean` (`GameTheory.IsMixedNashEquilibriumOn`), `PaperLib/MeasureTheory/Integral/WeakSemicontinuity.lean` (`MeasureTheory.ProbabilityMeasure.SupportedOn`), `PaperLib/Optimization/MixedIntegerQuadratic/Defs.lean`, and `PaperLib/Analysis/BoundedVariation/Polygonal/{Basic,Contraction}.lean`.

## Source Correspondence

| Source Reference (`main.tex`) | Lean Declaration(s) | Module |
| :--- | :--- | :--- |
| Definition 1 (Section 1, Eq. (1), lines 129–141) | `MixedIntLinearGame`, `IntegerProgrammingGame`, `strategySet`, `isRationalPolyhedron_halfspace_ipg` | `Basic.lean` |
| Definition 2 (Section 2, lines 173–176) | `HasStrictAbsApproxOn`, `hasStrictAbsApproxOn_iff` | `Basic.lean` |
| Definition 3 (Section 2, Eq. (2), lines 191–199) | `IsMixedEpsNashEquilibrium`, `IsMixedNashEquilibrium`, `isMixedEpsNashEquilibrium_iff_eq_equilibrium` | `Basic.lean` |
| Payoff decomposition (Section 3, lines 211–215) | `MixedIntLinearGame.withPayoff`, `hasStrictAbsApproxOn_decomp_payoff` | `ApproximationEquilibrium.lean` |
| Proposition 1 (Section 3.1, lines 221–239) | `isMixedEpsNashEquilibrium_of_approx`, `isMixedEpsNashEquilibrium_two_mul_of_nash`, `isEpsNashEquilibriumOn_of_approx_pure` | `ApproximationEquilibrium.lean` |
| SGM & PWL approximations (Section 3.2, Figures 1a–1b, lines 243–274) | `mixedStrategySet_mono_of_subset`, `isMixedEpsNashEquilibrium_iff_sgm_stopping`, `exists_separable_pwl_approx_of_subset_box`, `hasStrictAbsApproxOn_piecewise_of_sandwiched`, `cube_first_piece_tangent_witness` | `ApproximationEquilibrium.lean` |
| Direct & $2$-level procedures (Section 3.3, Algorithm 1, lines 281–311) | `directApprox_isMixedEpsNashEquilibrium`, `directApprox_of_sgm_absGap`, `twoLevelApprox_stage1_guarantee`, `twoLevelApprox_isMixedEpsNashEquilibrium` | `ApproximationEquilibrium.lean` |
| Section 4.1.1 cost functions & budget caps (lines 349–365) | `invSqrtSecCost`, `invSqrtSecCap`, `logSecCost`, `logSecCap`, `nonconvexSecCost`, `existsUnique_budgetCap_of_strictMonoOn`, `invSqrtSecCost_le_iff`, `logSecCost_le_iff`, `nonconvexSecCost_le_iff_of_eq` | `CybersecurityCosts.lean` |
| Section 4.1.1 conic reformulations (lines 355–361) | `mem_rotatedSecondOrderCone_invSqrt_iff`, `isGreatest_invSqrtSecCost_rsocp_opt`, `isGreatest_logSecCost_expCone_opt` | `CybersecurityCosts.lean` |
| Appendix curvature claim (Implementation Details, line 572) | `strictConvexOn_nonconvexSecCost_low`, `strictConcaveOn_nonconvexSecCost_mid`, `strictConvexOn_nonconvexSecCost_high`, `not_exists_convex_then_concave_nonconvexSecCost` | `CybersecurityCosts.lean` |
| Section 4.1 CIG model (Eq. (3), lines 325–354) | `CybersecurityInvestmentGame`, `cigPayoff`, `cigPayoff_eq_decomp`, `toMixedIntLinearGame`, `toIntegerProgrammingGame`, `mem_strategySet_with_budget_iff_of_strictMonoOn` | `CybersecurityGame.lean` |
| Section 4.2 Table 1 & metrics (lines 383–405, 482) | `CybersecurityInvestmentGame.exists_pwl_approx`, `IsTable1CigParams`, `perfRatio`, `geomMean`, `twoPlayerTwoMarketCig_witness` | `CybersecurityGameAnalysis.lean` |

See [Formalization Notes](#formalization-notes) for verified statement discrepancies in the source preprint.

## Formalization Notes

This note records mathematical discrepancies identified in the compiled LaTeX source (`main.tex`, `arXiv:2402.04250v1`) during formalization, together with their verified formal counterexamples and corrected statements in `Papers/arxiv_2402_04250/`.

### 1. Player Index in the Mixed $\delta$-Nash Equilibrium Inequality (`Eq. (2)`, `main.tex` line 194)

- **Compiled source statement**: In Definition 3 (Section 2, Eq. (2)), for any player $p \in M$, the equilibrium condition is printed as
  $$\Pi^p(\hat{\sigma}^i; \hat{\sigma}^{-i}) + \delta \geq \Pi^p(\bar{x}^p; \hat{\sigma}^{-p}), \qquad \forall \bar{x}^p \in X^p,$$
  where the left-hand side carries superscript $i$ instead of the quantified player index $p$.
- **Formalization resolution**: In `Papers/arxiv_2402_04250/Basic.lean` (`MixedIntLinearGame.IsMixedEpsNashEquilibrium`, `MixedIntLinearGame.isMixedEpsNashEquilibrium_iff_eq_equilibrium`, and the corresponding `IntegerProgrammingGame` declarations), the left-hand side is indexed by the quantified player $p \in M$, matching the surrounding text ("for any player $p \in M$") and the proof of Proposition 1 (`main.tex` line 233).

### 2. SGM Stopping Threshold with Solver Absolute Gap (`Section 4.2`, `main.tex` line 418)

- **Compiled source statement**: In Section 4.2 (Numerical Experiments, line 418), the modified stopping criterion for `SGM` when computing a $\delta_f$-approximate equilibrium of $G$ via an approximated game $\hat{G}$ is written as
  $$\max_{x^p \in \hat{X}^p} \hat{\Pi}^p(x; \sigma^{-p}) - \hat{\Pi}^p(\sigma^p; \sigma^{-p}) < \delta_f - \delta_{\mathrm{gap}}, \qquad \forall p \in M,$$
  using $\delta_f - \delta_{\mathrm{gap}}$ and $\hat{X}^p$ rather than the approximated-game tolerance $(1 - \mu)\delta_f - \delta_{\mathrm{gap}}$ over the feasible strategy set $X^p$.
- **Mathematical discrepancy and counterexample**: When $\hat{f}^p$ is a $\mu(\delta_f / 2)$-absolute approximation of $f^p$, Proposition 1(ii) (`main.tex` line 226) guarantees a $\delta_f$-equilibrium of $G$ only when $\sigma$ is a $(1 - \mu)\delta_f$-equilibrium of $\hat{G}$, which requires the solver-adjusted stopping bound $(1 - \mu)\delta_f - \delta_{\mathrm{gap}}$ over $x^p \in X^p$. Using the unscaled bound $\delta_f - \delta_{\mathrm{gap}}$ allows $\sigma$ to be merely a $(\delta_f + \mu\delta_f)$-equilibrium of $G$, violating the target $\delta_f$-equilibrium guarantee.
- **Formal verification**:
  - Counterexample: `Papers.arxiv_2402_04250.sgm_unscaled_stopping_exceeds_target_counterexample` (`Papers/arxiv_2402_04250/ApproximationEquilibrium.lean`) constructs a two-player continuous interval game `unscaledGapGame` on $[0, 1]$ with $\delta_f = 1/2$, $\mu = 1/2$, and the Appendix solver gap $\delta_{\mathrm{gap}} = (1 - \mu)\frac{4\delta_f}{5} = 1/5$, exhibiting a feasible profile $\sigma_{\mathrm{bad}}$ and exact best responses $\bar{x}$ on the $\mu(\delta_f/2)$-approximated game $\hat{G}$ that satisfy the strict unscaled inequality $\hat{\Pi}^p(\bar{x}^p; \sigma_{\mathrm{bad}}^{-p}) - \hat{\Pi}^p(\sigma_{\mathrm{bad}}^p; \sigma_{\mathrm{bad}}^{-p}) < \delta_f - \delta_{\mathrm{gap}}$ for every player while failing to be a $\delta_f$-Nash equilibrium of $G$.
  - Corrected criterion: `MixedIntLinearGame.isMixedEpsNashEquilibrium_of_sgm_stopping` and `MixedIntLinearGame.directApprox_of_sgm_absGap` (`Papers/arxiv_2402_04250/ApproximationEquilibrium.lean`) establish that replacing $\delta_f - \delta_{\mathrm{gap}}$ by $(1 - \mu)\delta_f - \delta_{\mathrm{gap}}$ over $X^p$ restores the exact $\delta_f$-Nash equilibrium guarantee for $G$.

### 3. Curvature of the Nonconvex Cybersecurity Cost Function (`Appendix`, `main.tex` line 572)

- **Compiled source statement**: In the Appendix (Implementation Details, line 572), the paper states that the nonconvex cybersecurity cost function
  $$h^p_{\mathrm{NCF}}(s) = \alpha^p \left(\frac{1}{\sqrt{1 - s}} + \frac{2}{1 + e^{-20s}} - 2\right)$$
  is "convex and then concave on $[0, 1]$".
- **Mathematical discrepancy and counterexample**: Differentiating twice for $\alpha^p > 0$ and $s \in [0, 1)$ gives
  $$(h^p_{\mathrm{NCF}})''(s) = \alpha^p \left(\frac{3}{4(1 - s)^{5/2}} + \frac{800 e^{-20s}(e^{-20s} - 1)}{(1 + e^{-20s})^3}\right).$$
  While $(h^p_{\mathrm{NCF}})''(s) > 0$ near $0$ (for instance on $[0, 1/4000]$) and $(h^p_{\mathrm{NCF}})''(s) < 0$ on an intermediate interval (for instance on $[1/50, 1/10]$), the logistic second derivative decays exponentially as $s$ increases while $(1 - s)^{-5/2}$ grows without bound, so $(h^p_{\mathrm{NCF}})''(s) > 0$ again for all $s \in [2/5, 1)$. Consequently, $h^p_{\mathrm{NCF}}$ is convex, then concave, and then strictly convex again on $[0, 1)$, so there is no split point $c \in [0, 1]$ with $h^p_{\mathrm{NCF}}$ convex on $[0, c] \cap [0, 1)$ and concave on $[c, 1)$.
- **Formal verification**:
  - Three-phase curvature theorems: `strictConvexOn_nonconvexSecCost_low`, `strictConcaveOn_nonconvexSecCost_mid`, and `strictConvexOn_nonconvexSecCost_high` in `Papers/arxiv_2402_04250/CybersecurityCosts.lean`.
  - Refutation: `Papers.arxiv_2402_04250.not_exists_convex_then_concave_nonconvexSecCost` (`Papers/arxiv_2402_04250/CybersecurityCosts.lean`) proves that for every $\alpha > 0$, no $c \in [0, 1]$ makes `nonconvexSecCost α` convex on $[0, c] \cap [0, 1)$ and concave on $[c, 1)$.
