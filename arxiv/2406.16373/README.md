# Formalization of `arXiv:2406.16373v1`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

The notes below record verified typographical discrepancies found in the compiled source `main.tex` (`arXiv:2406.16373v1`) during formalization, together with machine-checked counterexamples on the canonical 4-factor jump-mixed-fBM probability space and the corresponding amended statements.

1. **Section 3 (`arXiv:2406.16373v1`, `main.tex` line 338) — Omitted inner minus sign in intermediate European call ask expression**:
   - **Source text**: Line 337 introduces the European call ask price via $a_\gamma(C) = -e^{-rT} E_{f_\gamma}[-(S_T - K)^+]$, and lines 339–342 write the corresponding nonnegative Lebesgue–Stieltjes integrals; compare also the European put ask derivation on lines 356–357, where the inner minus sign is retained. On the intermediate line 338, the inner minus sign is omitted, printing $-e^{-rT} E_{f_\gamma}[(\tilde{S}(T)J(T) - K)^+]$.
   - **Counterexample**: [`sourceErrata_callAsk_missing_inner_neg`](Papers/arxiv_2406_16373/LogNormalJumps.lean) on the canonical 4-factor log-normal jump-mixed-fBM probability space (`jumpMixedFBMLaw`) with $H = 4/5 \in (3/4, 1)$, $S_0 = 1$, $K = 1$, $r = 0$, $T = 1$, $\lambda = 1$, $\sigma = \varepsilon = 2$, $\mu_1 = 0$, $\sigma_1 = 1$, and any $\gamma \ge 0$: the unnegated expression $-e^{-rT} E_{f_\gamma}[(S_T - K)^+]$ is strictly negative, whereas the call ask price is strictly positive.
   - **Amended formalization**: [`sdeJumpCallAsk_eq_stieltjes_chain`](Papers/arxiv_2406_16373/BidAskPricing.lean) formalizes the full Stieltjes transformation chain starting from $-e^{-rT} E_{f_\gamma}[-(S_T - K)^+]$.

2. **Section 4 (`arXiv:2406.16373v1`, `main.tex` lines 393 and 408) — Omitted volatility coefficients $\sigma^2$ and $\varepsilon^2$ in the mixture CDF and $f_\gamma(G_n(x))$ displays**:
   - **Source text**: Line 390 computes the variance of $R_T + \sum_{i=1}^n X_i$ as $\sigma^2 T + \varepsilon^2 T^{2H} + n\sigma_1^2$, and both lines 398 and 403 ($G_n(x)$) retain the full standard deviation $\sqrt{\sigma^2 T + \varepsilon^2 T^{2H} + n\sigma_1^2}$. However, the intermediate mixture-CDF display (line 393) and the Wang-transform display $f_\gamma(G_n(x))$ (line 408) omit $\sigma^2$ and $\varepsilon^2$ under the radical, printing $\sqrt{T + T^{2H} + n\sigma_1^2}$.
   - **Counterexamples**: On the canonical 4-factor model with $H = 4/5 \in (3/4, 1)$, $S_0 = 1$, $r = 0$, $\sigma = \varepsilon = 2$, $\mu_1 = 0$, $\sigma_1 = 1$, and $T = 1$:
     - [`sourceErrata_cdf_missing_vol_coeffs`](Papers/arxiv_2406_16373/LogNormalJumps.lean) (line 393): at $x = e$ and for every Poisson intensity $\lambda \ge 0$, the true distribution function $F_{S_T}(e)$ is strictly less than the unscaled series with denominator $\sqrt{T + T^{2H} + n\sigma_1^2}$.
     - [`sourceErrata_wang_logNormalJumpGn_missing_vol_coeffs`](Papers/arxiv_2406_16373/LogNormalJumps.lean) (line 408): at $x = e^4$ and for every $n \in \mathbb{N}$ and $\gamma \in \mathbb{R}$, `wangTransform γ (logNormalJumpGn ...)` is strictly less than the unscaled expression using $\sqrt{T + T^{2H} + n\sigma_1^2}$.
   - **Amended formalization**: [`logNormalJumpGn`](Papers/arxiv_2406_16373/LogNormalJumps.lean), [`cdf_sdeJumpStock_logNormal_eq_tsum`](Papers/arxiv_2406_16373/LogNormalJumps.lean), and [`wangTransform_logNormalJumpGn_eq`](Papers/arxiv_2406_16373/LogNormalJumps.lean) use the full standard deviation $\sqrt{\sigma^2 T + \varepsilon^2 T^{2H} + n\sigma_1^2}$ from line 390 and line 403.

## Source & Attribution

- **Title**: *Estimation of bid and ask pricing for European option under mixed fractional Brownian motion environment with superimposed jumps* (manuscript header title: *Evaluation of Bid and Ask Pricing for European Option Under Mixed Fractional Brownian Motion Environment with Superimposed Jumps*)
- **Author(s)**: B. L. S. Prakasa Rao
- **Copyright**: Copyright © 2024 B. L. S. Prakasa Rao (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2406.16373 (`arXiv:2406.16373v1`, submitted 2024-06-24); arXiv math.PR (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This directory formalizes the mathematical definitions, derivations, and closed-form pricing formulas of B. L. S. Prakasa Rao (`arXiv:2406.16373v1`) under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

- **Constructive & probabilistic coverage**: All formal results across Sections 2–4 — monotone and Wang distortions, Choquet distorted expectations and Lebesgue–Stieltjes representations, geometric and fractional Brownian motion, mixed fractional Brownian motion and the Yu–Yan (2008) call formula, Poisson counting processes and compound jump multipliers, jump-mixed-fBM risk-neutral option valuation, European call and put bid/ask Stieltjes pricing formulas under the jump-mixed-fBM SDE, and the closed-form log-normal jump Poisson–Gaussian mixture — are proved under standard Lean axioms.
- **Concrete intended-domain realization**: `JumpMixedFBMSpace` and `jumpMixedFBMLaw` explicitly construct a 4-factor probability space realizing independent fractional Brownian motion ($H \in (0, 1]$, including the arbitrage-free regime $H \in (3/4, 1)$), Brownian motion, a Poisson counting process, and i.i.d. log-normal jumps, proving joint satisfiability of the main CDF and conic-pricing theorems (`intendedDomain_witness`).
- **Scope notes**: Historical background citations in Sections 1–2 (such as Cheridito's semimartingale classification outside this paper's derivations) are left as motivational context rather than standalone results of this paper. Minor typographical discrepancies verified in the compiled LaTeX source (lines 338, 393, and 408) are documented with formal counterexamples and amended statements in `## Formalization Notes`.

## Module Overview

| Module | Topic | Key Declarations |
|:--- |:--- |:--- |
| [`Distortion.lean`](Papers/arxiv_2406_16373/Distortion.lean) | Distortion operators, Choquet expectation, BV Stieltjes equivalence | `IsMonotoneDistortion`, `distortedProb`, `distortedExpectation`, `IsDistortedIntegrable`, `distortedExpectation_eq_stieltjes_of_isDistortionFun`, `distortedExpectation_id_eq_integral`, `neg_distortedExpectation_neg_eq_dualDistortion` |
| [`Pricing.lean`](Papers/arxiv_2406_16373/Pricing.lean) | Payoff Stieltjes chains, Wang transform, $L^2$ tail integrability, bid/ask prices | `wangTransform`, `isDistortedIntegrable_wangTransform_of_memLp_two`, `IsAcceptableByMeasures`, `IsWangAcceptable`, `bidPrice_eq`, `askPrice_eq`, `bidPrice_le_askPrice`, `bidPrice_callPayoff_eq_stieltjes`, `askPrice_putPayoff_eq_stieltjes` |
| [`GaussianModels.lean`](Papers/arxiv_2406_16373/GaussianModels.lean) | GBM, fBM covariance, geometric mixed fBM, Yu–Yan formula | `IsGeometricBrownianMotion`, `fbm_covariance_eq`, `fbm_half_iff_isBrownianReal`, `geomMixedFBM`, `hasLaw_mixedFBM_linear`, `yuYanCallPrice_eq_discounted_call_integral` |
| [`Processes.lean`](Papers/arxiv_2406_16373/Processes.lean) | Poisson counting process, compound jumps, jump-mixed-fBM & SDE stock laws | `IsPoissonCountingProcess`, `jumpMultiplier`, `integral_jumpMultiplier`, `variance_jumpMultiplier`, `jumpMixedFBMStock`, `riskNeutralDrift_iff_noArbitrage`, `jumpEuropeanCallPrice_eq_integral_yuYanCallPrice`, `sdeJumpStock`, `memLp_two_sdeJumpStock`, `nullSingletonClass_map_sdeJumpStock` |
| [`BidAskPricing.lean`](Papers/arxiv_2406_16373/BidAskPricing.lean) | Acceptability monotonicity, discounted call/put bid & ask Stieltjes chains | `isAcceptableByMeasures_antitone`, `discountedBidPrice_eq`, `discountedAskPrice_eq`, `cdf_sdeJumpStock_eq`, `sdeJumpCallBid_eq_stieltjes_chain`, `sdeJumpCallAsk_eq_stieltjes_chain`, `sdeJumpPutBid_eq_stieltjes_chain`, `sdeJumpPutAsk_eq_stieltjes_chain`, `sdeJumpCall_zero_eq_onePrice` |
| [`LogNormalJumps.lean`](Papers/arxiv_2406_16373/LogNormalJumps.lean) | Log-normal jump mixture CDF, canonical 4-factor space, formalization notes witnesses | `logNormalJumpGn`, `cdf_sdeJumpStock_logNormal_eq_tsum`, `wangTransform_logNormalJumpGn_eq`, `JumpMixedFBMSpace`, `jumpMixedFBMLaw`, `intendedDomain_witness`, `sourceErrata_callAsk_missing_inner_neg`, `sourceErrata_cdf_missing_vol_coeffs`, `sourceErrata_wang_logNormalJumpGn_missing_vol_coeffs` |

## Source-to-Module Correspondence (`arXiv:2406.16373v1`)

- **Section 2 (Preliminaries — Conic Finance & Distortion Expectations, lines 226–250)**: [`Distortion.lean`](Papers/arxiv_2406_16373/Distortion.lean), [`Pricing.lean`](Papers/arxiv_2406_16373/Pricing.lean), and [`BidAskPricing.lean`](Papers/arxiv_2406_16373/BidAskPricing.lean) (`IsMonotoneDistortion`, `distortedProb`, `distortedExpectation`, `wangTransform`, `IsAcceptableByMeasures`, `IsWangAcceptable`, `discountedBidPrice_eq`, `discountedAskPrice_eq`).
- **Section 2 (Preliminaries — GBM, fBM, Mixed fBM, and Yu–Yan 2008 Formula, lines 252–270)**: [`GaussianModels.lean`](Papers/arxiv_2406_16373/GaussianModels.lean) (`IsGeometricBrownianMotion`, `fbm_covariance_eq`, `fbm_half_iff_isBrownianReal`, `geomMixedFBM`, `yuYanCallPrice_eq_discounted_call_integral`).
- **Section 3 (Adding Jumps to Geometric Mixed fBM, lines 281–318)**: [`Processes.lean`](Papers/arxiv_2406_16373/Processes.lean) (`IsPoissonCountingProcess`, `jumpMultiplier`, `jumpMixedFBMStock`, `riskNeutralDrift_iff_noArbitrage`, `jumpEuropeanCallPrice_eq_integral_yuYanCallPrice`).
- **Section 3 (Bid and Ask Pricing for Call and Put Options under Jump Mixed fBM, lines 319–364)**: [`Processes.lean`](Papers/arxiv_2406_16373/Processes.lean) and [`BidAskPricing.lean`](Papers/arxiv_2406_16373/BidAskPricing.lean) (`sdeJumpStock`, `cdf_sdeJumpStock_eq`, `sdeJumpCallBid_eq_stieltjes_chain`, `sdeJumpCallAsk_eq_stieltjes_chain`, `sdeJumpPutBid_eq_stieltjes_chain`, `sdeJumpPutAsk_eq_stieltjes_chain`, `sdeJumpCallBid_le_callAsk`, `sdeJumpPutBid_le_putAsk`, `sdeJumpCall_zero_eq_onePrice`, `sdeJumpPut_zero_eq_onePrice`).
- **Section 4 (Special Case — Log-Normal Jumps, lines 365–409)**: [`LogNormalJumps.lean`](Papers/arxiv_2406_16373/LogNormalJumps.lean) (`integral_eq_of_hasLaw_logNormalMeasure`, `hasLaw_logReturnMixedFBM_add_sum_log`, `logNormalJumpGn`, `cdf_sdeJumpStock_logNormal_eq_tsum`, `wangTransform_logNormalJumpGn_eq`, `intendedDomain_witness`).
