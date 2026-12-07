# Hedging in Jump Diffusion Model with Transaction Costs

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **Hedging in Jump Diffusion Model with Transaction Costs** by Hamidreza Maleki Almani, Foad Shokrollahi, and Tommi Sottinen (`arXiv:2408.10785v1`).

## Formalization Notes

Reference: Hamidreza Maleki Almani, Foad Shokrollahi, and Tommi Sottinen, *Hedging in Jump Diffusion Model with Transaction Costs*, `arXiv:2408.10785v1` (`HedgingWJ.tex`).

### 1. Minimum Value in Lemma 4.1(ii) (`lmm: opt`, `HedgingWJ.tex` lines 428 and 453)

- **Compiled statement**: For the minimization problem
  $$\min_{x \in \mathbb{R}} f(x) = a(x - x_0)^2 + b|x - x_0| + c$$
  with $a > 0$, $b, x_0 \in \mathbb{R}$, and $c \ge 0$, Lemma 4.1(ii) (`HedgingWJ.tex`, line 428, and again in the proof on line 453) states:
  > ii) If $b < 0$, it has the two solutions $x^* = x_0 \pm b/2a$ with $f(x^*) = 0$.
- **Note**: Completing the square on each branch $x \ge x_0$ and $x \le x_0$ gives
  $$f(x) = a\!\left(|x - x_0| + \frac{b}{2a}\right)^2 + \left(c - \frac{b^2}{4a}\right).$$
  Thus, for $a > 0$ and $b < 0$, the two global minimizers are indeed $x^* = x_0 \pm b/(2a)$, but the global minimum value is
  $$f(x^*) = c - \frac{b^2}{4a},$$
  which equals $0$ only when $c = b^2/(4a)$.
- **Counterexample (`Papers.arxiv_2408_10785.erratum_lmm_opt_counterexample`)**: Taking $a = 1 > 0$, $b = -2 < 0$, $x_0 = 0$, and $c = 2 \ge 0$ satisfies all standing hypotheses of Lemma 4.1. The global minimizers on $\mathbb{R}$ are $x^* = \pm 1$, where
  $$f(\pm 1) = 1 \cdot (\pm 1)^2 + (-2) \cdot |\pm 1| + 2 = 1 \ne 0.$$
- **Resolution in formalization**:
  - `Papers.arxiv_2408_10785.quadAbsObj_min_val_right`, `quadAbsObj_min_val_left`, `quadAbsObj_ge_of_neg`, and `isMinOn_quadAbsObj_of_neg_iff` (in [`QuadraticAbsOptimization.lean`](Papers/arxiv_2408_10785/QuadraticAbsOptimization.lean)) establish the sharp minimum value $c - b^2/(4a)$ and characterize the global minimizers $x^* = x_0 \pm b/(2a)$.
  - `Papers.arxiv_2408_10785.erratum_lmm_opt_counterexample` proves the concrete refutation above under standard Lean axioms.
  - Because Theorem 4.1 (`thm: CLH`) uses only the minimizing arguments $x^* = x_0 \pm b/(2a)$ and not the minimum value, `thm: CLH` (`Papers.arxiv_2408_10785.thm_CLH`) and Corollary 5.1 (`cor: EU_Call`, `Papers.arxiv_2408_10785.cor_EU_Call_strategy`) hold without modification.

## Source & Attribution

- **Title**: *Hedging in Jump Diffusion Model with Transaction Costs*
- **Author(s)**: Hamidreza Maleki Almani, Foad Shokrollahi, Tommi Sottinen
- **Copyright**: Copyright © 2024 Hamidreza Maleki Almani, Foad Shokrollahi, Tommi Sottinen (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2408.10785 (`arXiv:2408.10785v1`); arXiv q-fin.MF (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All definitions, intermediate lemmas, propositions, theorems, and corollaries in `arXiv:2408.10785v1` are formalized inside `namespace Papers.arxiv_2408_10785` and proved under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) on canonical `Mathlib` and `TauCeti` probability, stochastic-process, and Black–Scholes carriers:

- **Sections 2–5**: All mathematical statements and proofs are formalized completely, including the Riemann–Stieltjes transaction-cost mesh limit (`lmm: Gains`), Conditional Mean Hedging (`thm: CMH`), Conditional Least-Squares Hedging (`thm: CLH`), the exponential-Gaussian CDF integral (`lmm: Eint`, including the cited Ng–Geller `erf` Gaussian integral identity), and the European vanilla call closed forms (`cor: EU_Call`).
- **Statement discrepancy in Lemma 4.1 (`lmm: opt`)**: Part (ii) of Lemma 4.1 in `arXiv:2408.10785v1` states that for $b < 0$ the optimal value is $f(x^*) = 0$. As documented in `## Formalization Notes` and proved in [`QuadraticAbsOptimization.lean`](Papers/arxiv_2408_10785/QuadraticAbsOptimization.lean), the true minimum value is $c - b^2/(4a)$ (which equals $0$ only when $c = b^2/(4a)$), while the minimizing arguments $x^* = x_0 \pm b/(2a)$ used in `thm: CLH` are unaffected.
- **Section 6 (Simulations)**: The parameter specifications ($\mu = 0.15$, $\sigma = 0.25$, $\lambda = 0.3$, $\kappa = 0.1$, $T = 12$, 5 steps, $\xi \equiv -0.5$ and $\xi \equiv 0.5$), Remark 6.1 (`rem: reason`, $1/\kappa$ jump-amplification scaling), and a concrete probability space realizing `IsJumpDiffusion` and jointly satisfying all hypotheses of `thm_CLH` and `cor_EU_Call_strategy` are formalized in [`ConcreteModel.lean`](Papers/arxiv_2408_10785/ConcreteModel.lean) and [`ConditionalLeastSquares.lean`](Papers/arxiv_2408_10785/ConditionalLeastSquares.lean). Monte Carlo sample-path plots (Figures 1–2) are numerical illustrations rather than mathematical theorems.

## Module Map

| Module | Paper Section | Key Formalized Results |
|:--- |:--- |:--- |
| [`Papers/arxiv-2408.10785.lean`](Papers/arxiv_2408_10785/) | All | Umbrella export module for `Papers.arxiv_2408_10785` |
| [`JumpDiffusion.lean`](Papers/arxiv_2408_10785/JumpDiffusion.lean) | Section 2 | `IsPoissonProcess`, `IsJumpDiffusion`, `jumpDiffusionFiltration`, `bsPrice`, `jdPrice`, `hasLaw_futureTriple`, `indep_futureTriple` |
| [`ConditionalPrediction.lean`](Papers/arxiv_2408_10785/ConditionalPrediction.lean) | Section 2 | Lemma 2.1 (`condExp_bsPrice_pow`, `condExp_jdPrice_pow`, `condExp_jdPrice_one`, `condExp_jdPrice_two`), Lemma 2.2 (`condExp_comp_bsPrice`, `condExp_comp_bsPrice_pdf`, `condExp_jdPrice_mul_comp_bsPrice`, `condExp_jdPrice_mul_comp_bsPrice_pdf`) |
| [`ConditionalMeanHedging.lean`](Papers/arxiv_2408_10785/ConditionalMeanHedging.lean) | Sections 2–4 | `TradingGrid`, `DiscreteStrategy`, `tendsto_riemannStieltjesCostSum`, `ae_leftContinuousAt_jdPrice`, `portfolioValue`, `condExp_portfolioValue_succ` (`lmm: Gains`), `IsCMHStrategy`, `cmh_iff` (`thm: CMH`), `cmh_long_of_gt`, `cmh_short_of_lt`, `not_cmh_of_theta_lt` (Remark 4.1) |
| [`QuadraticAbsOptimization.lean`](Papers/arxiv_2408_10785/QuadraticAbsOptimization.lean) | Section 4 | `quadAbsObj`, `isMinOn_quadAbsObj_of_nonneg_iff` (Lemma 4.1(i)), `isMinOn_quadAbsObj_of_neg_iff` (Lemma 4.1(ii) adjusted formulation), `erratum_lmm_opt_counterexample` |
| [`ConditionalLeastSquares.lean`](Papers/arxiv_2408_10785/ConditionalLeastSquares.lean) | Sections 4, 6 | `IsCLHStrategy`, `clhTestU`, `clhCondObjective_eq_quadAbsObj`, `thm_CLH` (`thm: CLH`), `clh_long_expanded`, `clh_short_expanded`, `clh_no_trade_of_ell_le`, `clh_trade_of_ell_gt` (`rem: CLH_test`), `clh_step_jump_scaling` (`rem: reason`) |
| [`GaussianIntegrals.lean`](Papers/arxiv_2408_10785/GaussianIntegrals.lean) | Section 5 | `integral_cdf_gaussianReal`, `integral_erf_gaussianReal`, `integral_erf_mul_gaussianPDFReal`, `integral_exp_mul_cdf_gaussianReal`, `integral_exp_mul_cdf_mul_gaussianPDFReal` (`lmm: Eint`) |
| [`EuropeanCall.lean`](Papers/arxiv_2408_10785/EuropeanCall.lean) | Section 5 | `bsCallZeroRate`, `callTheoreticalEllFormula`, `bsCall_gaussian_expectation`, `cor_EU_Call_ell`, `cor_EU_Call_no_trade`, `cor_EU_Call_trade`, `cor_EU_Call_strategy` (`cor: EU_Call`) |
| [`ConcreteModel.lean`](Papers/arxiv_2408_10785/ConcreteModel.lean) | Sections 2, 6 | `ConcreteSpace`, `concreteMeasure`, `isJumpDiffusion_concrete`, `isJumpDiffusion_section6Neg`, `isJumpDiffusion_section6Pos`, `cor_EU_Call_strategy_section6Neg_joint` |
