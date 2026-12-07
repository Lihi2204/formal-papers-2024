# Decision Making under the Exponential Family: Distributionally Robust Optimisation with Bayesian Ambiguity Sets

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **Charita Dellaporta, Patrick O'Hara, and Theodoros Damoulas**, *Decision Making under the Exponential Family: Distributionally Robust Optimisation with Bayesian Ambiguity Sets* (`arXiv:2411.16829v2`).

## Source & Attribution

- **Title**: *Decision Making under the Exponential Family: Distributionally Robust Optimisation with Bayesian Ambiguity Sets*
- **Author(s)**: Charita Dellaporta, Patrick O'Hara, Theodoros Damoulas
- **Copyright**: Copyright © 2025 Charita Dellaporta, Patrick O'Hara, Theodoros Damoulas (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2411.16829 (`arXiv:2411.16829v2`); arXiv cs.LG (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All theoretical definitions, properties, lemmas, propositions, theorems, and corollaries across the main text and appendices of `arXiv:2411.16829v2` (Sections 2, 3.1–3.6, and Appendices A–D) are formalized and proved in Lean, with zero imported megatheorems or conditional open-conjecture assumptions. Empirical simulation experiments and solver timing benchmarks (Section 4 and Appendix E) are numerical studies rather than mathematical theorems and lie outside the formal theorem scope.

Five minor statement discrepancies in Appendices A and C of `arXiv:2411.16829v2` are documented in [Formalization Notes](#formalization-notes), each accompanied by both the repaired statement following from the mathematical proof and a compiling Lean counterexample on canonical carriers.

## Section-to-Module Mapping

| Paper Section / Appendix | Content | Lean Module |
| :--- | :--- | :--- |
| Sections 2, 3.1, 3.2, 3.4, 3.6 & Appendix D | KL balls (`klBall`), posterior predictive (`posteriorPredictive`), `bayesianRisk`, `bdroRisk`, $\mathrm{BAS}_{\mathrm{PP}}$ (`basPP`), $\mathrm{BAS}_{\mathrm{PE}}$ (`basPE`), Property 3.1 (`HasFiniteMGF`) & Orlicz–KL integrability, Lemma D.1 (`basPE_subset_basPP`, `epsStarPP_le_epsStarPE`, `trueDGP_risk_le_basPERisk_le_basPPRisk`) | `Papers/arxiv_2411_16829/Defs.lean` |
| Appendix C (Eqs. 23–28, Lemma C.1) | Log-Sum-Exp perspective limits (`tendsto_mul_logSumExp_div_nhdsGT_zero`, `tendsto_mul_logSumExp_div_nhdsLT_zero`, two-sided counterexample), two-stage SAA epigraphical reformulation (`sInf_saaFirstStage_eq_epigraph_sInf`), and Gaussian MGF dual optimization | `Papers/arxiv_2411_16829/LogSumExp.lean` |
| Sections 3.1, 3.2, 3.6 & Appendix B.1–B.2 | Lemma B.2 (`klConjugate_eq_log_integral_exp`, `integral_tilted_sub_toReal_klDiv_eq`), unconditional KL-DRO & Proposition 3.2 $\mathrm{BAS}_{\mathrm{PP}}$ strong duality (`worstCaseRisk_klBall_eq_sInf_klDualObj`, `basPPRisk_eq_sInf_klDualObj`), Proposition 3.3 dual upper bound (`basPERisk_le_sInf_basPEDualUpperObj`), BDRO strong duality (`bdroRisk_eq_integral_sInf_klDualObj`), and worst-case tilted attainment (`worstCaseRisk_klBall_eq_integral_worstCaseTilted`) | `Papers/arxiv_2411_16829/KLDuality.lean` |
| Sections 3.3, 3.4, 3.6 & Appendix B.3, D | Definition 3.4 (`expFamilyMeasure`, `expFamilyKernel`, `conjugateNormalizer`, `conjugateMeasure`, posterior hyperparameter updates), Lemma 3.5 (`expectedNatParam`, `expectedLogPartitionGap`, Leibniz normalizer derivatives, `integral_toReal_klDiv_expFamilyMeasure`), Corollary 3.7 (`basPE_eq_klBall_of_expFamily`, `basPE_expFamilyKernel_eq_klBall`), well-specified tolerance (`epsStarPE_expFamilyKernel_wellSpecified`), and tilting closure (`tilted_expFamilyMeasure_eq`) | `Papers/arxiv_2411_16829/ExponentialFamily.lean` |
| Sections 3.3, 3.5, 3.6 & Appendix B.4, C | Theorem 3.6 (`basPERisk_eq_sInf_klDualObj_of_expFamily`, `basPERisk_expFamilyKernel_eq_sInf_klDualObj`), Section 3.6 attainment (`worstCaseTilted_mem_basPE_and_eq_basPERisk`, `expFamilyMeasure_tiltedNatParam_mem_basPE_and_eq_basPERisk`), and closed-form Gaussian linear-objective dual (`worstCaseRisk_klBall_multivariateGaussian_linear`, `basPERisk_multivariateGaussian_linear_eq`, `bdroRisk_multivariateGaussian_linear_eq`) | `Papers/arxiv_2411_16829/ExactReformulation.lean` |
| Appendix A (Preliminaries) | Real Gamma/digamma derivatives (`hasDerivAt_log_gamma_of_pos`, `digamma_le_log_of_pos`) and logarithmic Gamma expectation (`integral_log_gammaMeasure`) | `Papers/arxiv_2411_16829/GammaDigamma.lean` |
| Appendix A.2 (Corollary A.3) | Exponential likelihood with conjugate Gamma prior/posterior: gap (`expGamma_gap_eq`), tolerance & sign counterexample (`expGamma_tolerance_eq`, `exp_tolerance_display_sign_counterexample`), `basPE_expGamma_eq_klBall`, strong duality, and Lomax posterior predictive (`posteriorPredictive_expGamma_eq_lomax`) | `Papers/arxiv_2411_16829/ExponentialGamma.lean` |
| Appendix A.1 (Corollary A.2) | Univariate Gaussian (unknown mean and variance) with Normal-Gamma prior/posterior: gap (`gaussUnknownVar_gap_eq`), tolerance (`gaussUnknownVar_tolerance_eq`), Student-$t$ posterior predictive (`gaussUnknownVar_posteriorPredictive_studentT`), `basPE_normalGamma_eq_klBall`, and strong duality | `Papers/arxiv_2411_16829/NormalGamma.lean` |
| Appendix A (Def. A.1) & Appendix A.3 | Multivariate digamma (`multivariateDigamma`, `hasDerivAt_log_multivariateGamma`), Jacobi log-determinant derivative (`hasFDerivAt_log_det`), and rank-one determinant gradient (`hasGradientAt_log_det_sub_outerVec`, `hasGradientAt_log_det_sub_outerVec_of_isSymm`, `exists_nonsymm_grad_log_det_sub_outerVec_ne`) | `Papers/arxiv_2411_16829/MatrixLogDet.lean` |
| Appendix A.3 (Corollary A.4 Calculus) | Multivariate Normal symmetric exponential-family representation, NIW log-normalizer derivatives, excess gap (`mvnNIW_gap_eq`, `mvnNIWGap_pos`), Corollary A.4 display counterexample (`mvn_displayed_gap_eq_logPartition_and_can_be_neg`), and tolerance formula (`mvnNIW_tolerance_eq`) | `Papers/arxiv_2411_16829/MvnNIWCalculus.lean` |
| Appendix A.3 (NIW Measure & Moments) | Bartlett decomposition (`bartlettLaw`, `bartlettLower`), NIW posterior measure (`normalInverseWishartMeasure`), marginal Inverse-Wishart law (`map_snd_normalInverseWishartMeasure_eq_map_inverseWishartMeasure`), Bartlett Gram pushforward (`map_bartlettLowerGram_bartlettLaw`), and NIW posterior expectations | `Papers/arxiv_2411_16829/NormalInverseWishart.lean` |
| Appendix A.3 (Corollary A.4 & Predictive) | `mvnLikelihoodKernel`, Corollary A.4 KL-ball reduction (`basPE_mvnNIW_eq_klBall`), strong duality (`basPERisk_mvnNIW_eq_sInf_klDualObj`), tolerance (`epsStarPE_mvnNIW_eq`), Student-$t$ posterior predictive (`posteriorPredictive_mvnNIW_eq_multivariateT`, `posteriorPredictive_mvnNIW_eq_multivariateT_of_kappa`), and degrees-of-freedom counterexample (`mvn_posteriorPredictive_df_counterexample`) | `Papers/arxiv_2411_16829/MultivariateNormal.lean` |
| Umbrella Re-export | Top-level entry point importing all 12 modules for `arXiv:2411.16829v2` | `Papers/arxiv_2411_16829.lean` |

## Formalization Notes

This document records five minor statement discrepancies encountered while formalizing Appendices A and C of Charita Dellaporta, Patrick O'Hara, and Theodoros Damoulas, *Decision Making under the Exponential Family: Distributionally Robust Optimisation with Bayesian Ambiguity Sets* (`arXiv:2411.16829v2`). In each case, both the intended statement following from the mathematical proof and a self-contained counterexample to the literal printed display are formalized in Lean under standard Lean axioms.

---

### 1. Appendix A.2, Unnumbered Tolerance Display (`dro_bas.tex`, lines 1180–1181)

- **Compiled source location**: Appendix A.2, unnumbered display following the proof of Corollary A.3 (`dro_bas.tex`, lines 1180–1181 in `arXiv:2411.16829v2`).
- **Description**: In Corollary A.3 (`line 1117`) and its proof (`line 1165`), the excess log-partition gap for the Exponential likelihood with a $\mathrm{Gamma}(\alpha, \beta)$ posterior ($\alpha > 1$, $\beta > 0$) is derived as
  $$G(\tau, \nu) = \ln \alpha - \psi(\alpha) \ge 0.$$
  By Equation (19), the well-specified tolerance level is $\epsilon_{\mathrm{PE}}^\star(n) = d_{\mathrm{KL}}(\mathbb{P}_{\eta^\star} \Vert \mathbb{P}_{\hat{\eta}}) + G(\tau, \nu)$. In the unnumbered display at `lines 1180–1181`, the sign of $G(\tau, \nu)$ is reversed, writing $+\psi(\alpha) - \ln \alpha$ instead of $+\ln \alpha - \psi(\alpha)$:
  $$\epsilon_{\mathrm{PE}}^\star(n) = \ln \theta^\star - \ln\left(\frac{\alpha}{\beta}\right) + \frac{\alpha}{\beta \theta^\star} - 1 + \psi(\alpha) - \ln(\alpha).$$
  Because $\psi(\alpha) < \ln \alpha$ for all $\alpha > 0$, when the true parameter coincides with the posterior mean ($\theta^\star = \alpha / \beta$, where $d_{\mathrm{KL}}(\mathbb{P}_{\eta^\star} \Vert \mathbb{P}_{\hat{\eta}}) = 0$), the displayed expression evaluates to $\psi(\alpha) - \ln \alpha < 0$, whereas $\epsilon_{\mathrm{PE}}^\star(n) \ge 0$.
- **Lean counterexample and repaired statement**:
  - Counterexample at $\alpha = 2 > 1$, $\beta = 1 > 0$, $\theta^\star = 2$: `Papers.arxiv_2411_16829.exp_tolerance_display_sign_counterexample` in `Papers/arxiv_2411_16829/ExponentialGamma.lean`.
  - Repaired tolerance identities on `ProbabilityTheory.expMeasure`: `Papers.arxiv_2411_16829.expGamma_tolerance_eq` and `Papers.arxiv_2411_16829.epsStarPE_expGamma_eq` in `Papers/arxiv_2411_16829/ExponentialGamma.lean`.

---

### 2. Appendix A.3, Unnumbered Rank-One Determinant Gradient Lemma (`dro_bas.tex`, lines 1306–1308)

- **Compiled source location**: Appendix A.3, unnumbered Lemma inside the proof of Corollary A.4 (`dro_bas.tex`, lines 1306–1327 in `arXiv:2411.16829v2`).
- **Description**: The lemma states that for $x \in \mathbb{R}^D$ and an invertible matrix $A \in \mathbb{R}^{D \times D}$ such that $A - x x^\top$ is invertible and $\det(A - x x^\top) > 0$,
  $$\frac{\partial}{\partial x} \ln |A - x x^\top| = -2(A - x x^\top)^{-1} x.$$
  In step (iv) of the proof (`line 1318`), the cyclic trace identity is combined with symmetry to equate $\mathrm{tr}(-(A - x x^\top)^{-1} (\partial x) x^\top)$ and $\mathrm{tr}(-(A - x x^\top)^{-1} x (\partial x)^\top)$. This equality holds whenever $A$ is symmetric ($A^\top = A$), which is satisfied in the paper's application at `line 1331` where $A = \tau_2 = \kappa \mu \mu^\top + \Psi$ is symmetric positive-definite. For a non-symmetric invertible matrix $A$, the gradient is instead
  $$\nabla_x \ln \det(A - x x^\top) = -\bigl((A - x x^\top)^{-1} + (A - x x^\top)^{-\top}\bigr)x.$$
- **Lean counterexample and repaired statements**:
  - Non-symmetric $2 \times 2$ counterexample (`A = !![1, 1; 0, 1]`, `x = ![1/2, 0]`): `Papers.arxiv_2411_16829.exists_nonsymm_grad_log_det_sub_outerVec_ne` in `Papers/arxiv_2411_16829/MatrixLogDet.lean`.
  - Symmetric gradient theorem (`A.IsSymm`): `Papers.arxiv_2411_16829.hasGradientAt_log_det_sub_outerVec_of_isSymm` in `Papers/arxiv_2411_16829/MatrixLogDet.lean`.
  - General invertible gradient theorem: `Papers.arxiv_2411_16829.hasGradientAt_log_det_sub_outerVec` in `Papers/arxiv_2411_16829/MatrixLogDet.lean`.

---

### 3. Appendix A.3, Corollary A.4 Statement Display vs. Proof (`dro_bas.tex`, line 1225 vs. line 1369)

- **Compiled source location**: Appendix A.3, Corollary A.4 statement (`dro_bas.tex`, line 1225) vs. proof (`dro_bas.tex`, lines 1361, 1369, and 1390 in `arXiv:2411.16829v2`).
- **Description**: In the proof of Corollary A.4 (`lines 1360–1370`), the authors evaluate the log-partition function at the expected natural parameter (`line 1361`) as
  $$A(\hat{\eta}) = -\frac{D}{2}\ln(\kappa - D - 2) - \frac{1}{2}\ln|\Psi^{-1}| + \frac{1}{2}(\kappa - D - 2)\mu^\top \Psi^{-1} \mu,$$
  and then subtract $A(\hat{\eta})$ from $\frac{\partial}{\partial \nu}(-\ln Z(\tau, \nu))$ (`lines 1353–1356`) so that the terms involving $\ln|\Psi|$ and $\mu^\top \Psi^{-1} \mu$ cancel, obtaining (`line 1369`, and used in the tolerance display at `line 1390`)
  $$G(\tau, \nu) = -\frac{D}{2}\ln 2 - \frac{1}{2}\psi_D\left(\frac{\kappa - D - 2}{2}\right) + \frac{D}{2\kappa} + \frac{D}{2}\ln(\kappa - D - 2) = \frac{D}{2}\ln\left(\frac{\kappa - D - 2}{2}\right) - \frac{1}{2}\psi_D\left(\frac{\kappa - D - 2}{2}\right) + \frac{D}{2\kappa} > 0.$$
  In the statement of Corollary A.4 (`line 1225`), however, the intermediate expression for $A(\hat{\eta})$ from `line 1361` is printed on the right-hand side of $G(\tau, \nu) = \dots$ instead of the expression from `line 1369`. Unlike the true gap $G(\tau, \nu) \ge 0$, the expression $A(\hat{\eta})$ depends on $\mu$ and $\Psi$ and can be negative (for instance, in dimension $D = 1$ with $\kappa = 5 > D + 2$, $\mu = 0$, and $\Psi = I_1$, where $A(\hat{\eta}) = -\frac{1}{2}\ln 2 < 0$).
- **Lean counterexample and repaired statements**:
  - Counterexample and identification of the line-1225 expression with $A(\hat{\eta})$: `Papers.arxiv_2411_16829.mvn_displayed_gap_eq_logPartition_and_can_be_neg` in `Papers/arxiv_2411_16829/MvnNIWCalculus.lean`.
  - Repaired Corollary A.4 gap identity, strict positivity, and KL-ball/tolerance theorems: `Papers.arxiv_2411_16829.mvnNIW_gap_eq` and `Papers.arxiv_2411_16829.mvnNIWGap_pos` in `Papers/arxiv_2411_16829/MvnNIWCalculus.lean`, together with `Papers.arxiv_2411_16829.basPE_mvnNIW_eq_klBall` and `Papers.arxiv_2411_16829.epsStarPE_mvnNIW_eq` in `Papers/arxiv_2411_16829/MultivariateNormal.lean`.

---

### 4. Appendix A.3, Posterior Predictive Degrees of Freedom (`dro_bas.tex`, line 1400 vs. line 1246)

- **Compiled source location**: Appendix A.3, posterior predictive paragraph following the proof of Corollary A.4 (`dro_bas.tex`, lines 1397–1401) vs. NIW conjugate parameterization (`dro_bas.tex`, line 1246 in `arXiv:2411.16829v2`).
- **Description**: At `line 1246`, the Normal-Inverse-Wishart natural parameter $\nu = \kappa$ is identified with $\iota + D + 2$, so that the Inverse-Wishart degrees-of-freedom parameter is $\iota = \kappa - D - 2$ (satisfying $\iota > D - 1$, i.e., $\kappa > 2D + 1$). Marginalizing $\mathcal{N}(\xi \mid \mu, \Sigma)$ over $(\mu, \Sigma) \sim \mathrm{NIW}(\mu_0, \kappa, \iota, \Psi)$ yields a multivariate Student-$t$ posterior predictive distribution with degrees of freedom $\iota - D + 1$ and scale $\frac{\kappa + 1}{\kappa(\iota - D + 1)}\Psi$. Substituting $\iota = \kappa - D - 2$ gives
  $$\mathbb{P}_n = \mathcal{T}_{\kappa - 2D - 1}\!\left(\mu_0,\; \frac{\kappa + 1}{\kappa(\kappa - 2D - 1)}\Psi\right),$$
  whereas `line 1400` prints degrees of freedom $\kappa - D + 1$ and scale $\frac{\kappa + 1}{\kappa(\kappa - D + 1)}\Psi$ (treating $\kappa$ as $\iota + D$ rather than $\iota + D + 2$ from `line 1246`). For example, in dimension $D = 1$ with $\mu_0 = 0$, $\kappa = 5 > 2D + 1$, and $\Psi = I_1$, the true posterior predictive is $\mathcal{T}_2(0, \frac{3}{5}I_1)$ rather than $\mathcal{T}_5(0, \frac{6}{25}I_1)$, which have strictly distinct densities at $\xi = 0$ and define distinct probability measures.
- **Lean counterexample and repaired statements**:
  - Counterexample at $D = 1$, $\mu_0 = 0$, $\kappa = 5$, $\Psi = I_1$ (proving both strict inequality of densities at $\xi = 0$ and inequality of probability measures): `Papers.arxiv_2411_16829.mvn_posteriorPredictive_df_counterexample` in `Papers/arxiv_2411_16829/MultivariateNormal.lean`.
  - Repaired Student-$t$ posterior predictive theorems (general $\iota_0 > D - 1$ and $\iota_0 = \kappa - D - 2$): `Papers.arxiv_2411_16829.posteriorPredictive_mvnNIW_eq_multivariateT` and `Papers.arxiv_2411_16829.posteriorPredictive_mvnNIW_eq_multivariateT_of_kappa` in `Papers/arxiv_2411_16829/MultivariateNormal.lean`.

---

### 5. Appendix C, Lemma C.1 Log-Sum-Exp Perspective Limit Direction (`dro_bas.tex`, line 1628)

- **Compiled source location**: Appendix C, Lemma C.1 (`dro_bas.tex`, lines 1624–1647 in `arXiv:2411.16829v2`).
- **Description**: Lemma C.1 writes the perspective limit of the Log-Sum-Exp function $\mathrm{LSE}(y_1, \dots, y_n) = \ln \sum_{i=1}^n \exp(y_i)$ as an unrestricted limit
  $$\lim_{\tau \to 0} \tau\,\mathrm{LSE}\left(\frac{y_1}{\tau}, \dots, \frac{y_n}{\tau}\right) = \max(y_1, \dots, y_n).$$
  In its application to the epigraphical reformulation (`lines 1616–1621`), the multiplier satisfies $\tau = \lambda_i > 0$, and the proof step (`lines 1641–1645`) uses $(y_i - y^\star)/\tau \to -\infty$ for $y_i - y^\star < 0$, which requires $\tau \to 0^+$. As $\tau \to 0^-$, $\tau\,\mathrm{LSE}(y/\tau)$ converges instead to $\min(y_1, \dots, y_n)$, so the two-sided punctured limit $\tau \to 0$ ($\tau \ne 0$) exists if and only if $y_1 = \dots = y_n$.
- **Lean counterexample and repaired statements**:
  - Two-sided punctured limit counterexample whenever $\max_i y_i \ne \min_i y_i$ (and concrete `Fin 2` counterexample $y = (0, 1)$): `Papers.arxiv_2411_16829.not_tendsto_mul_logSumExp_div_nhdsNE_zero_of_ne` and `Papers.arxiv_2411_16829.not_tendsto_mul_logSumExp_div_nhdsNE_zero_fin_two` in `Papers/arxiv_2411_16829/LogSumExp.lean`.
  - Right-hand limit ($\tau \to 0^+$) to $\max_i y_i$ and left-hand limit ($\tau \to 0^-$) to $\min_i y_i$: `Papers.arxiv_2411_16829.tendsto_mul_logSumExp_div_nhdsGT_zero` and `Papers.arxiv_2411_16829.tendsto_mul_logSumExp_div_nhdsLT_zero` in `Papers/arxiv_2411_16829/LogSumExp.lean`.
