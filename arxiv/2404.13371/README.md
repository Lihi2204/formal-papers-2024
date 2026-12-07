# On Risk-Sensitive Decision Making Under Uncertainty (`arXiv:2404.13371v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

1. **First-order stationarity formula in Subsection IV-A (`main.tex`, lines 398–401 of `arXiv:2404.13371v1`)**:
   - **Source statement**: For the two-alternative Bernoulli betting example ($n = 1$, $X_1(k) = 0$ a.s., $X_2(k) \in \{-1/2, 1/2\}$ with $\mathbb{P}(X_2(k) = 1/2) = p \in (1/2, 3/4)$, and $K = (1 - K_2, K_2)$), lines 398–401 display the stationarity equation $f(p, K_2, \rho) = 0$ with
     $$f(p, K_2, \rho) = -1 + \frac{2p}{1 + K_2^*} - \frac{2p\rho\log(1 + K_2^*)}{1 + K_2^*} + \frac{2p\rho\big(p\log(1 + K_2^*) + (1 - p)\log(1 - K_2^*)\big)}{1 + K_2^*}.$$
   - **Note**: The displayed expression substitutes the terms corresponding to payoffs $X_2(k) \in \{-1, 1\}$ (where $1 + K_2 X_2 \in \{1 - K_2, 1 + K_2\}$) rather than the specified payoffs $X_2(k) \in \{-1/2, 1/2\}$ (where $1 + K_2 X_2 \in \{1 - K_2/2, 1 + K_2/2\}$). At $p = 3/5 = 0.6$ and $\rho = 0$, the optimal Kelly allocation is $K_2^* = 2(2p - 1) = 2/5 = 0.4$ (line 404), at which the displayed expression evaluates to $-1/7 \ne 0$.
   - **Counterexample & amended statement**: `Papers.arxiv_2404_13371.displayedBettingFormula_ne_zero_at_kelly` proves `displayedBettingFormula (3 / 5) (2 / 5) 0 = -1 / 7 ≠ 0`. Using the specified model $X_2(k) \in \{-1/2, 1/2\}$, `Papers.arxiv_2404_13371.riskSensitiveKKTLhs_bernoulliBet_sub_one` derives the exact stationarity residual
     $$\Psi_2((1 - K_2, K_2)) - 1 = \frac{3p}{2 + K_2} + \frac{1 - p}{2 - K_2} - 1 + \frac{4p(1 - p)\rho(K_2 - 1)}{4 - K_2^2}\log\frac{2 + K_2}{2 - K_2},$$
     and `Papers.arxiv_2404_13371.kellyBetOptimalGain_optimal` verifies that it vanishes at $K_2^* = 2(2p - 1)$ when $\rho = 0$ and yields global optimality on the simplex.

2. **Upper-tail cumulative distribution function display in Appendix Proposition A.1 (`main.tex`, lines 587–591 of `arXiv:2404.13371v1`)**:
   - **Source statement**: In the proof of Proposition A.1, the piecewise formula for the cumulative distribution function $F_{\mathcal{X}_n}(z)$ of $\mathcal{X}_n = \prod_{k=0}^{n-1}(1 + X(k)) - 1$ gives the Erlang sum expression for $-1 < z < (1 + X_{\max})^n - 1$ and states "otherwise, $F_{\mathcal{X}_n}(z) = 0$."
   - **Note**: While $F_{\mathcal{X}_n}(z) = 0$ holds on the lower tail $z \le -1$, for $z \ge (1 + X_{\max})^n - 1$ the random variable $\mathcal{X}_n$ lies in $[-1, (1 + X_{\max})^n - 1]$ almost surely, so $F_{\mathcal{X}_n}(z) = \mathbb{P}(\mathcal{X}_n \le z) = 1$. Since a constant cumulative distribution function has derivative $0$ on $((1 + X_{\max})^n - 1, \infty)$, the probability density function formula in Proposition A.1 itself holds unchanged.
   - **Counterexample & amended statement**: `Papers.arxiv_2404_13371.cdf_inducedCompoundPayoff_eq` proves the complete three-branch cumulative distribution function ($0$ for $z \le -1$, the Erlang sum on $(-1, (1 + X_{\max})^n - 1)$, and $1$ for $z \ge (1 + X_{\max})^n - 1$), and `Papers.arxiv_2404_13371.cdf_inducedCompoundPayoff_at_upper_eq_one_ne_zero` constructs a concrete product probability space with $n = 1$, $X_{\max} = 1$, and $z = (1 + X_{\max})^n - 1 = 1$ where $F_{\mathcal{X}_1}(1) = 1 \ne 0$.

## Source & Attribution

- **Title**: *On Risk-Sensitive Decision Making Under Uncertainty*
- **Author(s)**: Chung-Han Hsieh, Yi-Shan Wong
- **Copyright**: Copyright © 2024 Chung-Han Hsieh, Yi-Shan Wong (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2404.13371 (`arXiv:2404.13371v1`); DOI: https://doi.org/10.23919/ACC63710.2025.11108105; *Proceedings of the American Control Conference* (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This formalization covers all mathematical definitions, lemmas, propositions, and analytical examples in `arXiv:2404.13371v1` (`main.tex`) unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). Numerical root-finding plots (`Figures 1–4`) are outside the formal scope, while the exact analytical derivatives, convexity/concavity proofs, optimality equations, and closed-form Kelly/corner solutions in Section IV are proved formally.

## Module Structure

| Paper Section | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| Section II (Problem Formulation) & Lemma 3.1 | [`Papers/arxiv_2404_13371/Formulation.lean`](Papers/arxiv_2404_13371/Formulation.lean) | `feedbackControl`, `compoundedReturn`, `accountValue`, `riskSensitiveObjective`, `riskSensitiveObjective_zero`, `concaveOn_riskSensitiveObjective_zero`, `riskSensitiveObjective_eq_integral_sub_sq`, `IsRiskSensitiveOptimal`, `exists_nontrivial_riskSensitiveProblem_witness` |
| Section III (Main Results: Lemma 3.2 & Remark 3.3) | [`Papers/arxiv_2404_13371/Optimality.lean`](Papers/arxiv_2404_13371/Optimality.lean) | `riskSensitiveKKTLhs`, `sum_mul_riskSensitiveKKTLhs_eq_one`, `sum_lagrangeMultiplierIneq_mul_eq_zero`, `hasDerivAt_riskSensitiveObjective_line`, `necessary_optimality_conditions_of_isLocalMaxOn`, `necessary_optimality_conditions`, `sufficient_optimality_of_concaveOn` |
| Section IV (Illustrations: Subsections IV-A & IV-B) | [`Papers/arxiv_2404_13371/Illustrations.lean`](Papers/arxiv_2404_13371/Illustrations.lean) | `bernoulliBetLogVariance`, `variance_bernoulliBet_eq`, `bernoulliBetLogVarianceSecondDeriv_nonneg`, `convexOn_bernoulliBetLogVariance`, `concaveOn_riskSensitiveObjective_bernoulliBet`, `bernoulliBetOptimalityLhs`, `kellyBetOptimalGain_optimal`, `kellyBetOptimalGain_at_three_fourths`, `variance_inventory_eq_intervalIntegral`, `inventory_corner_kkt_optimal_at_symmetric_uniform` |
| Appendix (PDF for Induced Payoffs: Lemma A.2 & Proposition A.1) | [`Papers/arxiv_2404_13371/Appendix.lean`](Papers/arxiv_2404_13371/Appendix.lean) | `isUniform_Icc_iff_hasLaw_uniformMeasure`, `cdf_neg_log_uniform_eq`, `hasLaw_neg_log_uniform_expMeasure`, `hasLaw_sum_neg_log_uniform_gammaMeasure`, `inducedCompoundPayoff`, `erlangCompoundReturnPdf`, `hasLaw_inducedCompoundPayoff_withDensity`, `pdf_inducedCompoundPayoff_ae_eq`, `integral_comp_inducedCompoundPayoff_eq_intervalIntegral`, `cdf_inducedCompoundPayoff_eq` |
| Umbrella Export | [`Papers/arxiv_2404_13371.lean`](Papers/arxiv_2404_13371/) | Re-exports `Formulation`, `Optimality`, `Illustrations`, and `Appendix` |
