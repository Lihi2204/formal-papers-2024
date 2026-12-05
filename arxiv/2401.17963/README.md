# A Non-Asymptotic Error Analysis for Parallel Monte Carlo Estimation from Many Short Markov Chains

Lean 4 formalization of Austin Brown, *A non-asymptotic error analysis for parallel Monte Carlo estimation from many short Markov chains* (`arXiv:2401.17963v1`), built under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) on canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers.

## Formalization Notes

The notes below record mathematical slips in Austin Brown, *A non-asymptotic error analysis for parallel Monte Carlo estimation from many short Markov chains* (`arXiv:2401.17963v1`), discovered during formalization and resolved in `Papers/arxiv_2401_17963/`.

### 1. Proposition 2 and Downstream Constants in Theorem 1

- **Compiled location (`arXiv:2401.17963v1`, `main.tex`)**: Section 3, Proposition 2, Theorem 1, and Section 3 simplified ratio bound; Appendix A, proof of Proposition 2.
- **Statement in source**: In Appendix A, after bounding
  $$\mathbb{E}\left[S^m_{\tau_C}(\phi)^2 \mid X_0, Y\right] \le [V(X_0) + K] \sum_{k=1}^n \sum_{\ell=1}^n \gamma_R^{k/2} \gamma_R^{\ell/2},$$
  the proof bounds the geometric series $\sum_{k=1}^n \gamma_R^{k/2}$ by $\frac{\gamma_R/2}{1 - \gamma_R/2}$, conflating $\gamma_R^{1/2} = \sqrt{\gamma_R}$ with $\gamma_R / 2$. Because $\gamma_R \in (0, 1)$, we have $\sqrt{\gamma_R} > \gamma_R / 2$ and hence $\frac{\sqrt{\gamma_R}}{1 - \sqrt{\gamma_R}} > \frac{\gamma_R / 2}{1 - \gamma_R / 2}$.
- **Counterexample**: Formalized and proved in `Papers.arxiv_2401_17963.printed_proposition_variance_false` (`Papers/arxiv_2401_17963/MeanSquaredError.lean`). On the 3-state Markov chain $0 \to 1 \to 2 \to 0$ with transition probabilities $P(0, \{0\}) = 989/990$, $P(0, \{1\}) = 1/990$, $P(1, \{2\}) = 1$, and $P(2, \{0\}) = 1$, drift function $V = (1, 100, 10)$ with $\gamma = 1/10$, $K = 1$, $R = 20$ ($C = \{0, 2\}$), $N = M = 1$, $Q = \delta_0$, $w \equiv 1$, and $\varphi = (0, 10, \sqrt{10})$, all hypotheses of Proposition 2 hold, while the printed upper bound evaluates to $189 / 1369 \approx 0.1381$ and the true variance is at least $8 / 55 \approx 0.1455 > 189 / 1369$.
- **Formalization**: Summing $\sum_{k=1}^n (\sqrt{\gamma_R})^k \le \frac{\sqrt{\gamma_R}}{1 - \sqrt{\gamma_R}}$ yields the valid conditional variance bound $\frac{\gamma_R (R + K)}{M (1 - \sqrt{\gamma_R})^2}$ (`Papers.arxiv_2401_17963.msc_variance_bound`). Propagating this factor replaces the first term in Theorem 1 by $\frac{\sqrt{\gamma_R (R + K)}}{\sqrt{M}(1 - \sqrt{\gamma_R})}$ (`msc_mse_bound`, `msc_mse_bound_geom`) and replaces the constant $6.25$ in the simplified ratio bound by $16$, giving $\frac{16 (\gamma_R R + 2K)}{M (1 - \gamma_R)^2}$ (`msc_mse_ratio_bound`).

### 2. Proposition 6 Drift Constant and Proposal Factor

- **Compiled location (`arXiv:2401.17963v1`, `main.tex`)**: Section 6, Proposition 6 vs. Appendix C, proof of Proposition 6.
- **Statement in source**: Appendix C derives the one-step Foster–Lyapunov drift bound for $V(\beta) = \|\beta\|_2^2 + 1$ under the Pólya–Gamma Gibbs transition kernel as
  $$\mathbb{E}\left(\|\beta_1\|_2^2 + 1 \mid \beta\right) \le 1 + \|\Sigma\|_2^2 \|X^T(Y - \tfrac{1}{2} 1_n)\|_2^2 + \operatorname{tr}(\Sigma) = 1 + L + \operatorname{tr}(\Sigma).$$
  In the statement of Proposition 6, the $+\operatorname{tr}(\Sigma)$ term is omitted from the drift constant $K = 1 + L + \operatorname{tr}(\Sigma)$ (writing $\gamma_r = (1 + L)/(1 + rL)$ and numerator constants $\sqrt{(r+1)L + 2}$ and $2L + 1$), the factor of $2$ and the $\gamma(rL + 1)$ drift contribution from Theorem 1 are omitted from the bias numerator, the importance-sampling proposal factor is written $W_d$ rather than $\sqrt{W_d}$, the variance denominator inherits Theorem 1's $(2 - \gamma_r)/\gamma_r$ slip, and the vector of ones in $X^T(Y - \tfrac{1}{2} 1_n)$ is written $1_d$ rather than $1_n$.
- **Formalization**: Formalized in `Papers.arxiv_2401_17963.pgGibbsKernel_driftCondition` (`Papers/arxiv_2401_17963/LogConcaveProposal.lean`) and `Papers.arxiv_2401_17963.pg_msc_mse_bound` (`Papers/arxiv_2401_17963/Applications.lean`) with $K = 1 + L + \operatorname{tr}(\Sigma)$, $\gamma \in (0, 1)$ satisfying $(1 + L + \operatorname{tr}(\Sigma)) / (1 - \gamma) < rL + 1$, $\gamma_r = \gamma + \frac{1 + L + \operatorname{tr}(\Sigma)}{rL + 1}$, variance numerator $\sqrt{\gamma_r((r+1)L + 2 + \operatorname{tr}(\Sigma))}$, variance denominator $\sqrt{M}(1 - \sqrt{\gamma_r})$, bias numerator $2(\gamma(rL + 1) + 2L + 1 + 2\operatorname{tr}(\Sigma)) \sqrt{W_d}$, and bias denominator $\sqrt{N}(1 - \gamma_r)$.

### 3. Proposition 3 and Theorem 2 Hoeffding Interval Width

- **Compiled location (`arXiv:2401.17963v1`, `main.tex`)**: Section 4, Proposition 3 and Theorem 2; Appendix B, proof of Proposition 3.
- **Statement in source**: In Appendix B, Hoeffding's inequality is applied to the i.i.d. bounded random variables $Z_i = w(Y_i)(\mathcal{K}_C \varphi)(Y_i)$ with $|\varphi| \le f$. Since $\varphi$ is signed, $Z_i$ takes values in $[-M_g w_*, M_g w_*]$, whose interval width is $b - a = 2 M_g w_*$ rather than $M_g w_*$. Substituting $(b - a)^2 = 4 M_g^2 w_*^2$ into Hoeffding's bound $2 \exp(-2 N (\varepsilon/2)^2 / (b - a)^2)$ yields denominator $8 \exp(2 B_R) w_*^2$ rather than $2 \exp(2 B_R) w_*^2$ in Proposition 3, and consequently $N / (4 w_*^2)$ rather than $N / w_*^2$ inside $\min\{2M/9, N/(4 w_*^2)\}$ in Theorem 2.
- **Formalization**: Formalized in `Papers.arxiv_2401_17963.msc_bias_concentration` and `Papers.arxiv_2401_17963.msc_mult_concentration` (`Papers/arxiv_2401_17963/Concentration.lean`) with the exact Hoeffding constants $8 \exp(2 B_R) w_*^2$ and $N / (4 w_*^2)$.

## Source & Attribution

- **Title**: *A non-asymptotic error analysis for parallel Monte Carlo estimation from many short Markov chains*
- **Author(s)**: Austin Brown
- **Copyright**: Copyright © 2024 Austin Brown (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2401.17963 (`arXiv:2401.17963v1`); arXiv math.ST (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All mathematical definitions, algorithms, assumptions, lemmas, propositions, theorems, and proofs in `main.tex` are formalized under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with amended constants where the preprint contains algebraic slips (documented with a formal counterexample in `## Formalization Notes`). Empirical numerical simulations and Monte Carlo simulation plots (Figures 1–3 of `main.tex`) are outside the scope of theorem formalization.

## Module Map

### Reusable `PaperLib` Library Module

- [`PaperLib/Probability/Distributions/PolyaGamma.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Probability/Distributions/PolyaGamma.lean): unit-shape Pólya–Gamma distribution family $\mathrm{PG}(1, b)$ (`ProbabilityTheory.polyaGammaZeroMeasure`, `ProbabilityTheory.polyaGammaMeasure`, `ProbabilityTheory.polyaGammaKernel`), Basel odd-square sum (`Real.hasSum_one_div_two_mul_add_one_sq`), Euler's infinite product for $\cosh$ (`Complex.tendsto_cosh_prod`, `Real.tendsto_cosh_prod`), Laplace transform (`ProbabilityTheory.integral_exp_neg_mul_polyaGammaZeroMeasure`), moment bound (`ProbabilityTheory.integral_id_polyaGammaMeasure_le`), and the Polson–Scott–Windle logistic Gaussian-mixture identity (`ProbabilityTheory.polyaGamma_logistic_identity`).

### Paper Modules (`namespace Papers.arxiv_2401_17963`)

- [`Papers/arxiv_2401_17963.lean`](Papers/arxiv_2401_17963/): public root module importing all six leaf modules below.
- [`Papers/arxiv_2401_17963/Defs.lean`](Papers/arxiv_2401_17963/Defs.lean): Section 2 MSC estimator (Algorithm 1), self-normalized importance sampling initial kernel (`selfNormInitMeasure`, `selfNormInitKernel`), joint product law (`mscChainsKernel`, `mscJointMeasure`), first return time (`firstReturnTime`), path return sum (`pathReturnSum`), conditional return kernel operator $\mathcal{K}_C$ (`returnKernelOp`), and additive/multiplicative Foster–Lyapunov drift conditions (`DriftCondition`, `MultDriftCondition`, Assumptions 1 and 2).
- [`Papers/arxiv_2401_17963/InvariantRep.lean`](Papers/arxiv_2401_17963/InvariantRep.lean): Appendices A and B — invariant-measure integrability (`integrable_of_driftCondition`, `integral_le_of_driftCondition`, Lemma 1), return-time supermartingale bounds (`returnKernelOp_le_driftBiasConst`, Lemma 2; `returnKernelOp_le_multDriftConst`, Lemma 3), and invariant-measure return representations (`integral_returnKernelOp_eq`, Theorem 3; `integral_returnKernelOp_eq_of_multDrift`, Theorem 4).
- [`Papers/arxiv_2401_17963/LogConcaveProposal.lean`](Papers/arxiv_2401_17963/LogConcaveProposal.lean): Section 5 AR(1) kernel (`arTransitionKernel`, `arTransitionKernel_invariant`, `ar_proposal_weight_integral`, `ar_driftCondition`), Section 6 log-concave quadratic proposal bound (`logConcave_proposal_weight_bound`, Proposition 5), and Bayesian logistic regression Pólya–Gamma Gibbs sampler (`pgOmegaKernel`, `pgBetaKernel`, `pgGibbsKernel`, `pgGibbsKernel_driftCondition`).
- [`Papers/arxiv_2401_17963/Concentration.lean`](Papers/arxiv_2401_17963/Concentration.lean): Section 4 and Appendix B — Hoeffding concentration for self-normalized importance bias (`msc_bias_concentration`, Proposition 3), Chernoff sub-Gaussian concentration for conditional return sums (`msc_variance_concentration`, Proposition 4), and combined high-probability error bound (`msc_mult_concentration`, Theorem 2).
- [`Papers/arxiv_2401_17963/MeanSquaredError.lean`](Papers/arxiv_2401_17963/MeanSquaredError.lean): Section 3 and Appendix A — mean squared bias bound (`msc_bias_mse_bound`, Proposition 1), conditional variance bound (`msc_variance_bound`, Proposition 2), formal counterexample to the printed geometric-series constant (`printed_proposition_variance_false`), and combined MSE and ratio bounds (`msc_mse_bound`, `msc_mse_bound_geom`, `msc_mse_ratio_bound`, Theorem 1).
- [`Papers/arxiv_2401_17963/Applications.lean`](Papers/arxiv_2401_17963/Applications.lean): Section 5 AR(1) MSE and sample complexity bounds (`ar_msc_mse_bound`, `ar_msc_prob_bound`, Equation (4)) and Section 6 Pólya–Gamma Gibbs sampler MSE bound (`pg_msc_mse_bound`, Proposition 6).
