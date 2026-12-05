# BBScoreV2: Learning Time-Evolution and Latent Alignment from Stochastic Representation (`arXiv:2405.17764v4`)

Lean 4 formalization of the mathematical definitions, propositions, derivations, and evaluation metrics in *BBScoreV2: Learning Time-Evolution and Latent Alignment from Stochastic Representation* (`arXiv:2405.17764v4`, EMNLP 2025). Empirical NLP experiments, pretrained GPT-2/LLaMA-3/Qwen-3 neural network training runs, and dataset benchmarks (Sections 4–5 and Appendix B/D–F) are outside the mathematical scope of this formalization.

## Formalization Notes

The notes below record statement discrepancies and version-specific conventions noted in the compiled LaTeX source (`acl_latex.tex`, `arXiv:2405.17764v4`) of *BBScoreV2: Learning Time-Evolution and Latent Alignment from Stochastic Representation* by Tianhao Zhang, Zhecheng Sheng, Zhexiao Lin, Chen Jiang, and Dongyeop Kang, together with their amended statements and compiling Lean 4 counterexamples.

---

### 1. Leading Sign on $\log(2\pi)$ in Multi-Sequence Log-Likelihood (Section 3.2 Eq. (3) / Section 3.3, Proposition 1)

- **Source location**: `arXiv:2405.17764v4`, Section 3.2, Eq. (3) and Section 3.3, Proposition 1 in `acl_latex.tex`.
- **Note**: For $n$ independent sequences $\bar{\mathbf{s}}_1, \ldots, \bar{\mathbf{s}}_n$ of lengths $T_1 + 1, \ldots, T_n + 1$, the displayed formula in Eq. (3) prints a positive leading term:
  $$
  \ell(\Sigma \mid \{\bar{\mathbf{s}}_i\}_{i=1}^n) = \frac{d\sum_{i=1}^n (T_i - 1)}{2}\log(2\pi) - \frac{d}{2}\sum_{i=1}^n \log(\lvert \Sigma_{T_i}\rvert) - \frac{\sum_{i=1}^n (T_i - 1)}{2}\log(\lvert \Sigma\rvert) - \frac{1}{2}\sum_{i=1}^n \mathrm{tr}\bigl(\Sigma^{-1}(\mathbf{s}_i - \boldsymbol{\mu}_i)\Sigma_{T_i}^{-1}(\mathbf{s}_i - \boldsymbol{\mu}_i)^\top\bigr).
  $$
  This differs by a sign from both the single-sequence log-density in Eq. (4) (which has $-\frac{d(T - 1)}{2}\log(2\pi)$) and the multi-sequence derivation in Appendix C.1 (which derives $\ell(\Sigma \mid \{\mathbf{s}_i\}_{i=1}^n) = \sum_{i=1}^n \ell(\Sigma \mid \mathbf{s}_i)$ with $-\frac{d\sum_{i=1}^n (T_i - 1)}{2}\log(2\pi)$).
- **Lean counterexample & amended theorem** ([`Papers/arxiv_2405_17764/Likelihood.lean`](Papers/arxiv_2405_17764/Likelihood.lean)):
  - `paperPrintedMultiSeqLogLik` defines the formula printed in Eq. (3), and `erratum_thm1_sign_counterexample` constructs a non-degenerate trajectory ($n = 1, d = 1, T_1 = 2$, $\bar{\mathbf{s}}_1 = (0, 1, 0)$, $\Sigma = (1)$) where `paperPrintedMultiSeqLogLik` exceeds both $\sum_{i=1}^n \ell(\Sigma \mid \bar{\mathbf{s}}_i)$ and $\log L(\Sigma \mid \{\bar{\mathbf{s}}_i\}_{i=1}^n)$ by $\log(2\pi) > 0$.
  - `multiSeqLogLik` formalizes the corrected expression with $-\frac{d\sum_{i=1}^n (T_i - 1)}{2}\log(2\pi)$, and `multiSeqLogLik_eq_sum_seqLogLik` and `log_multiSeqLikelihood` prove exact agreement with $\sum_{i=1}^n \ell(\Sigma \mid \bar{\mathbf{s}}_i)$ and $\log L(\Sigma \mid \{\bar{\mathbf{s}}_i\}_{i=1}^n)$.

---

### 2. Positive-Definiteness Condition on the Pooled Scatter Matrix (Section 3.3, Proposition 2)

- **Source location**: `arXiv:2405.17764v4`, Section 3.3, Proposition 2 of `acl_latex.tex` (and Appendix C.2).
- **Note**: Proposition 2 states without rank or sample-size conditions that
  $$
  \widehat{\Sigma} = \Bigl(\sum_{i=1}^n (T_i - 1)\Bigr)^{-1}\Bigl(\sum_{i=1}^n (\mathbf{s}_i - \boldsymbol{\mu}_i)\Sigma_{T_i}^{-1}(\mathbf{s}_i - \boldsymbol{\mu}_i)^\top\Bigr)
  $$
  is the maximum likelihood estimator of $\Sigma \succ 0$. In the Brownian bridge sequence model, $\Sigma = \mathbf{W}\mathbf{W}^\top \succ 0$ ranges over symmetric positive-definite $d \times d$ matrices (so $\Sigma^{-1}$ and $\log\lvert\Sigma\rvert$ are defined). Whenever the pooled scatter matrix $S = \sum_{i=1}^n (\mathbf{s}_i - \boldsymbol{\mu}_i)\Sigma_{T_i}^{-1}(\mathbf{s}_i - \boldsymbol{\mu}_i)^\top$ fails to be strictly positive definite—which occurs whenever $\sum_{i=1}^n (T_i - 1) < d$ (in particular, for any single sequence with $T - 1 < d$) or whenever the centered columns $(\mathbf{s}_i - \boldsymbol{\mu}_i)$ do not span $\mathbb{R}^d$—we have $\det S = 0$ and $\det \widehat{\Sigma} = 0$. Consequently, $\widehat{\Sigma} \notin \{\Sigma \succ 0\}$, no positive-definite MLE exists, and the log-likelihood $\ell(\Sigma \mid \{\bar{\mathbf{s}}_i\}_{i=1}^n)$ is unbounded above on $\{\Sigma \succ 0\}$. (In Appendix A.1, the authors regularize singular empirical estimates algorithmically via linear shrinkage toward $\widehat{\sigma}_j^2 I_d$.)
- **Lean counterexample & amended theorem** ([`Papers/arxiv_2405_17764/CovarianceMLE.lean`](Papers/arxiv_2405_17764/CovarianceMLE.lean)):
  - `erratum_thm2_missing_posDef_counterexample` constructs a non-degenerate trajectory in $\mathbb{R}^2$ ($n = 1, d = 2, T_1 = 2$, $\bar{\mathbf{s}}_1 = ((0,0)^\top, (2,0)^\top, (0,2)^\top)$) with $T_1 \ge 2$ and $d \ge 1$, proving that $\det S = 0$, $\widehat{\Sigma}$ is not positive definite, $\widehat{\Sigma}$ fails to maximize the log-likelihood over $\{\Sigma \succ 0\}$, and the log-likelihood is unbounded above on $\{\Sigma \succ 0\}$.
  - `posDef_multiSeqScatter_iff`, `isGlobalMaxOn_multiSeqLogLik`, and `eq_multiSeqCovMLE_of_isMaxOn` (together with single-sequence counterparts `posDef_seqScatter_iff`, `isGlobalMaxOn_seqLogLik`, and `eq_seqCovMLE_of_isMaxOn`) establish global maximality and uniqueness of $\widehat{\Sigma} \succ 0$ over $\{\Sigma \succ 0\}$ under the sharp hypothesis $S \succ 0$.

---

### 3. `bbPlugInLogDensity`, `bbScore`, and `BBScoreV2` (Section 3.3)

- **Source location**: `arXiv:2405.17764v4`, Section 3.3 (`Alignment in latent space`, Eq. (4), and `Definition [BBScoreV2]`) of `acl_latex.tex`.
- **Note**: In `v4` (`acl_latex.tex`, Section 3.3), `Definition [BBScoreV2]` defines $\mathcal{B}^+(\bar{\mathbf{s}} \mid \widehat{\Sigma}) = \log p(\bar{\mathbf{s}} \mid \Sigma) / [d(T - 1)]$ (corresponding to `bbPlugInLogDensity SigmaHat barS / ((T - 1) * d)`), while the `v1` quadratic-form derivation $B(\bar{\mathbf{s}} \mid \widehat{\Sigma}) = \mathrm{tr}\bigl(\widehat{\Sigma}^{-1}(\mathbf{s} - \boldsymbol{\mu})\Sigma_T^{-1}(\mathbf{s} - \boldsymbol{\mu})^\top\bigr) / [(T - 1)d]$ and the remark *"The BBScoreV2 is always positive."* (`%The BBScoreV2 is always positive.`) are commented out in `acl_latex.tex`. Our formalization includes both `bbPlugInLogDensity` (Eq. (4)) and `bbScore` (the normalized Kronecker quadratic form), and proves their exact affine relation (`bbPlugInLogDensity_eq_sub_bbScore`). For an arbitrary deterministic sequence $\bar{\mathbf{s}}$ and positive-definite $\widehat{\Sigma}$, `bbScore` satisfies nonnegativity $B(\bar{\mathbf{s}} \mid \widehat{\Sigma}) \ge 0$, vanishing if and only if $\mathbf{s} = \boldsymbol{\mu}$ (all interior vectors lie on the linear interpolant between $s_0$ and $s_T$). Strict positivity $B(\bar{\mathbf{s}} \mid \widehat{\Sigma}) > 0$ holds deterministically if and only if $\mathbf{s} \neq \boldsymbol{\mu}$, and holds $P$-almost surely when $\bar{\mathbf{s}}$ is sampled from the non-degenerate Brownian bridge generative model.
- **Lean counterexample & amended theorem** ([`Papers/arxiv_2405_17764/BBScore.lean`](Papers/arxiv_2405_17764/BBScore.lean)):
  - `erratum_sec33_bbScore_zero_at_mean` constructs a non-constant deterministic trajectory in $\mathbb{R}^2$ ($T = 3, d = 2, \widehat{\Sigma} = I_2$, $s_0 = (0,0)^\top \neq (3,0)^\top = s_3$, $\bar{\mathbf{s}}_t = s_0 + \frac{t}{3}(s_3 - s_0)$) satisfying $T \ge 2$, $d \ge 1$, and $\widehat{\Sigma} \succ 0$ for which $B(\bar{\mathbf{s}} \mid \widehat{\Sigma}) = 0$.
  - `bbScore_nonneg`, `bbScore_eq_zero_iff`, `bbScore_pos_iff`, and `ae_bbScore_pos` prove $B(\bar{\mathbf{s}} \mid \widehat{\Sigma}) \ge 0$, $B(\bar{\mathbf{s}} \mid \widehat{\Sigma}) > 0 \iff \mathbf{s} \neq \boldsymbol{\mu}$, and almost-sure strict positivity under the stochastic bridge process.

## Source & Attribution

- **Title**: *BBScoreV2: Learning Time-Evolution and Latent Alignment from Stochastic Representation*
- **Author(s)**: Tianhao Zhang, Zhecheng Sheng, Zhexiao Lin, Chen Jiang, Dongyeop Kang
- **Copyright**: Copyright © 2025 Tianhao Zhang, Zhecheng Sheng, Zhexiao Lin, Chen Jiang, Dongyeop Kang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2405.17764 (`arXiv:2405.17764v4`); The 2025 Conference on Empirical Methods in Natural Language Processing
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source paper. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope & Verification

- **Axiom profile**: Verified in Lean 4 (`v4.36.0`) under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s.
- **Formalized mathematical content**:
  - **Sections 3.1 & 3.3 (Setup, Proposition 1, Proposition 2) & Appendix C.1–C.2**: General univariate Brownian bridge law and covariance; vector sequence linear interpolants and interior matrices; multivariate Brownian bridge generative model $s_t = \mu_t + \mathbf{W}(B_1(t), \ldots, B_d(t))^\top$, its interior mean and covariance moments, its matrix-normal / Kronecker-Gaussian laws, and its Radon–Nikodym Lebesgue densities (`HasPDF`) for single and independent multi-sequence trajectories; discrete Brownian bridge covariance $\Sigma_T$ and tridiagonal precision $\Sigma_T^{-1}$ with $\det \Sigma_T = 1/T$; single- and multi-sequence likelihood and log-likelihood functions; matrix Fréchet derivative stationarity; global maximum likelihood optimality and uniqueness of $\widehat{\Sigma}$ on $\{\Sigma \succ 0\}$ when the pooled scatter matrix is positive definite; and boundary unboundedness when the scatter matrix is singular.
  - **Section 3.2 (CL Encoder) & Appendix A (SP Encoder)**: Contrastive learning triplet score $d(x_0, x_t, x_T; f_\theta)$, isotropic Gaussian log-density ratio identity, InfoNCE-style finite-batch and time-indexed losses, and population expectation losses $L_{\mathrm{CL}} = \mathbb{E}[-\log(\dots)]$; Brownian-bridge / SP encoder raw-to-latent trajectory map $\bar{\mathbf{s}}_{ji}^\theta = f_\theta(\mathbf{x}_{ji})$, multi-domain negative log-likelihood $L_{\mathrm{NLL}}$, within-batch trace loss, strictly increasing triplet sub-matrix loss ($1 \le t_1 < t_2 < t_3 \le T_i - 1$), and linear covariance shrinkage $\widehat{\Sigma}_j = (1 - \epsilon)\widehat{\Sigma}_j^{\mathrm{MLE}} + \epsilon \widehat{\sigma}_j^2 I_d$ guaranteeing strict positive definiteness for $\epsilon \in (0, 1]$ even on rank-deficient empirical scatter.
  - **Section 3.3 (BBScoreV2) & Section 5.2 (Relative Accuracy; cf. `v1` Section 4.3)**: Plug-in log-density $\log p(\bar{\mathbf{s}} \mid \widehat{\Sigma})$, Kronecker trace identity, whitening $[\Sigma_T \otimes \Sigma]^{-1/2}\mathrm{vec}(\mathbf{s} - \boldsymbol{\mu}) \sim \mathcal{N}(0, I_{(T-1)d})$, $\chi^2_{(T-1)d}$ quadratic form calibration, normalized quadratic form `bbScore` $B(\bar{\mathbf{s}} \mid \widehat{\Sigma}) = \mathrm{tr}(\widehat{\Sigma}^{-1}(\mathbf{s}-\boldsymbol{\mu})\Sigma_T^{-1}(\mathbf{s}-\boldsymbol{\mu})^\top)/[(T-1)d]$ with nonnegativity, exact zero/positivity characterization, almost-sure positivity under the bridge model, unit expectation $\mathbb{E}[B(\bar{\mathbf{s}} \mid \Sigma)] = 1$, variance $\mathrm{Var}[B(\bar{\mathbf{s}} \mid \Sigma)] = \frac{2}{(T-1)d}$, self-MLE calibration $B(\bar{\mathbf{s}} \mid \widehat{\Sigma}(\bar{\mathbf{s}})) = 1$, and corpus-level relative coherence accuracy bounds.
- **Empirical boundary**: Pretrained GPT-2/LLaMA-3/Qwen-3 neural network training runs and dataset benchmarks on WikiSection, WikiText-103, and HC3 (Sections 4–5 and Appendix B/D–F) are empirical evaluations rather than mathematical theorems and are not formalized.

## Module Map

| Module | Source Section | Summary |
|:--- |:--- |:--- |
| [`Papers.arxiv_2405_17764.Model`](Papers/arxiv_2405_17764/Model.lean) | Sections 3.1 & 3.3 (Setup) | Univariate `generalBridgeProcess`, sequence matrices (`seqInteriorMatrix`, `seqMeanMatrix`, `seqCenteredMatrix`), and `bridgeSeqProcess` matrix-normal and Kronecker-Gaussian laws. |
| [`Papers.arxiv_2405_17764.Likelihood`](Papers/arxiv_2405_17764/Likelihood.lean) | Section 3.2 Eq. (3), Section 3.3 (Proposition 1), Appendix C.1 | Interior moments, `seqLikelihood`, `seqLogLik`, `multiSeqLikelihood`, `multiSeqLogLik`, single- and multi-sequence `HasPDF` Lebesgue densities, and the leading-sign discrepancy counterexample. |
| [`Papers.arxiv_2405_17764.CovarianceMLE`](Papers/arxiv_2405_17764/CovarianceMLE.lean) | Section 3.3 (Proposition 2), Appendix C.2 | `seqScatter`, `seqCovMLE`, `multiSeqScatter`, `multiSeqCovMLE`, Fréchet stationarity, global MLE optimality/uniqueness, singularity unboundedness, and the singular-scatter counterexample. |
| [`Papers.arxiv_2405_17764.ContrastiveEncoder`](Papers/arxiv_2405_17764/ContrastiveEncoder.lean) | Section 3.2 (CL Encoder) | `clTripletScore`, Gaussian log-density ratio, isotropic slice law, `clSampleLoss`, `clTimedSampleLoss`, `clBatchContrastiveLoss`, and `clExpectedLoss`. |
| [`Papers.arxiv_2405_17764.BridgeEncoder`](Papers/arxiv_2405_17764/BridgeEncoder.lean) | Section 5.4 & Appendix A (SP Encoder) | `encodeSeq`, `bbDomainNLL`, `bbBatchLoss`, `bbTripletLoss`, `bbShrinkageCov`, `bbTotalNLL`, and `bbEncodedTotalNLL`. |
| [`Papers.arxiv_2405_17764.BBScore`](Papers/arxiv_2405_17764/BBScore.lean) | Section 3.3 (Alignment in latent space / BBScoreV2) | `bbPlugInLogDensity`, Kronecker whitening, and `bbScore` ($\chi^2$ law, mean $1$, variance $\frac{2}{(T-1)d}$, self-MLE $1$). |
| [`Papers.arxiv_2405_17764.RelativeAccuracy`](Papers/arxiv_2405_17764/RelativeAccuracy.lean) | Section 5.2 (Relative Accuracy; cf. `v1` Section 4.3) | `relativeAccuracy`, `bbRelativeAccuracy`, `bbRelativeAccuracyVarLen`, and the 2D Wiener-space joint witness `intended_domain_joint_witness`. |
| [`Papers.arxiv_2405_17764`](Papers/arxiv_2405_17764/) | Umbrella | Re-exports all paper modules under `Papers.arxiv_2405_17764`. |

Reusable probability and multivariate statistics prerequisites developed for this formalization reside in `PaperLib.Probability.BrownianMotion.DiscreteBridge` and `PaperLib.Statistics.Multivariate.MatrixNormalMLE`.
