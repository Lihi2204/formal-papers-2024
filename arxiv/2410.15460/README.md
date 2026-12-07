# Formalization of `arXiv:2410.15460v5`

> This formalization is of v5 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Hallucination Detox: Sensitivity Dropout (SenD) for Large Language Model Training*
- **Author(s)**: Shahrad Mohammadzadeh, Juan David Guerra, Marco Bonizzato, Reihaneh Rabbany, Golnoosh Farnadi
- **Copyright**: Copyright © 2025 Shahrad Mohammadzadeh, Juan David Guerra, Marco Bonizzato, Reihaneh Rabbany, Golnoosh Farnadi (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2410.15460 (`arXiv:2410.15460v5`); DOI: https://doi.org/10.18653/v1/2025.acl-long.276; Proceedings of the 63rd Annual Meeting of the Association for Computational Linguistics (Volume 1: Long Papers), pages 5538-5554, 2025
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` (`## Formalization Notes`) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

This package formalizes the mathematical definitions, lemmas, propositions, algorithms, and
Appendix B derivations of Mohammadzadeh et al. (`arXiv:2410.15460v5`, compiled source
`main.tex`):

- **Section 3.1**: Sentence Embedding Vector (Definition 3.1), Inter-Checkpoint Net Change
  (Definition 3.2), Sensitive Embedding Indices (Definition 3.3), and EigenScore (Definition 3.4).
- **Section 3.2**: Efficient EigenScore (Algorithm 1), matrix trace-logarithm identity (Lemma 1),
  and Density of States (DOS) integral characterization of EigenScore (Proposition 1).
- **Section 4**: Sensitivity Dropout (Algorithm 2), deterministic coordinate masking, and
  variability suppression on masked indices.
- **Appendix B**: Chebyshev polynomials of the first kind (orthogonality on `[-1, 1]`, three-term
  recurrence, expansion coefficients), Kernel Polynomial Method (KPM) spectral moment expansion,
  matrix-vector Chebyshev recurrence, Gaussian Hutchinson stochastic trace estimation (exact
  unbiasedness and finite-sample Hanson-Wright tail concentration), `L²` Chebyshev expansion of
  `log` supported on `(0, 1]`, and end-to-end EES error bounds.

Empirical LLM training experiments, benchmark plots, and tables (Pythia/Llama evaluations on
HELM, LegalBench, MedHalt, CodeSearchNet, HaluEval, XSum) are empirical measurements outside the
mathematical claims formalized here. Eight minor repairable notation/normalization discrepancies
in the source text were identified during formalization, documented via explicit counterexamples,
and proved in sharp repaired form (see `## Formalization Notes` below).

## Modules

| Module | Contents |
| --- | --- |
| [`Papers/arxiv_2410_15460/Defs.lean`](Papers/arxiv_2410_15460/Defs.lean) | Definitions 3.1–3.4, Lemma 1 (`lemma:mu_trace`), repaired Proposition 1 (`proposition:eigenscore`) under both normalized and unnormalized spectral measures, and Section 3 counterexamples. |
| [`Papers/arxiv_2410_15460/ChebyshevKPM.lean`](Papers/arxiv_2410_15460/ChebyshevKPM.lean) | Appendix B.1, B.2, and B.4: Chebyshev orthogonality and recurrence, KPM moments, exact polynomial reconstruction, uniform KPM truncation error bounds, `L²(measureT)` expansion of `logUnit`, and Appendix B counterexamples. |
| [`Papers/arxiv_2410_15460/StochasticAndSenD.lean`](Papers/arxiv_2410_15460/StochasticAndSenD.lean) | Algorithm 1 standardization and spectral scaling into `[0, 1]`, singularity counterexample for unregularized standardized Gram matrices, Appendix B.3 matrix-vector Chebyshev recurrence, Gaussian Hutchinson stochastic DOS estimator (unbiasedness and uniform-in-degree Hanson-Wright concentration), Algorithm 2 (SenD) masking, variability suppression, off-by-one counterexample, and joint non-vacuity witness. |
| [`Papers/arxiv_2410_15460/EfficientEigenScore.lean`](Papers/arxiv_2410_15460/EfficientEigenScore.lean) | Assembled end-to-end EES estimators (`kpmApprox`, `eesEstimator`, `eesLogEstimator`, `eesFromEmbedding`, `regularizedScaledGramMatrix`), exact unbiasedness, combined deterministic-truncation and stochastic-trace Hanson-Wright concentration around `eigenScore`, and joint non-vacuity witness on standardized embeddings. |
| [`Papers/arxiv_2410_15460.lean`](Papers/arxiv_2410_15460/) | Root umbrella re-exporting all submodules. |

## Source-to-Lean Correspondence

| Paper Item | Source Location | Lean Declaration(s) |
| --- | --- | --- |
| Def. 3.1 (Sentence Embedding Vector) | `main.tex:157-165` | `Papers.arxiv_2410_15460.sentenceEmbeddingVector`, `penultimateSentenceEmbedding` |
| Def. 3.2 (Net Change Formula) | `main.tex:168-174` | `Papers.arxiv_2410_15460.netChange` |
| Def. 3.3 (SEIs, Eqs. 3–4) | `main.tex:179-192` | `Papers.arxiv_2410_15460.variabilityScore`, `empiricalPercentile`, `sensitiveIndices`, `argmaxSensitiveIndices` |
| Def. 3.4 (EigenScore, Eq. 5) | `main.tex:197-206` | `Papers.arxiv_2410_15460.empiricalCovariance`, `regularizedCovariance`, `eigenScore` |
| Lemma 1 (`lemma:mu_trace`) | `main.tex:317-324` | `Papers.arxiv_2410_15460.trace_cfc_log_eq_sum_eigenvalues`, `trace_cfc_log_eq_log_det` |
| Prop. 1 (`proposition:eigenscore`) | `main.tex:326-334` | `Papers.arxiv_2410_15460.integral_spectralMeasure_log_eq_eigenScore`, `integral_unnormalizedSpectralMeasure_log_eq_log_prod` |
| Alg. 1 (`alg:ees`) | `main.tex:272-307` | `Papers.arxiv_2410_15460.standardizeRows`, `scaledGramMatrix`, `regularizedScaledGramMatrix`, `eesEstimator`, `eesLogEstimator`, `eesFromEmbedding`, `measureReal_abs_eesEstimator_regularizedScaledGram_sub_eigenScore_ge_le_gaussian` |
| Alg. 2 (`alg:send`) | `main.tex:423-444` | `Papers.arxiv_2410_15460.avgVariability`, `sendDropSet`, `dropoutMask`, `applyDropout`, `variabilityScore_applyDropout_eq_zero_of_mem` |
| App. B.1 (Chebyshev) | `main.tex:650-678` | `Papers.arxiv_2410_15460.integral_chebyshevStarIntegrand_mul_T`, `chebyshev_recurrence_eval`, `chebyshevCoeff`, `eval_poly_eq_sum_chebyshevCoeff_mul_T` |
| App. B.2 (DOS & KPM) | `main.tex:680-704` | `Papers.arxiv_2410_15460.kpmMoment`, `integral_spectralMeasure_poly_eq_sum_chebyshevCoeff_mul_kpmMoment`, `abs_eigenScore_sub_kpmSum_le` |
| App. B.3 (Stochastic Trace) | `main.tex:706-724` | `Papers.arxiv_2410_15460.chebyshevMatVec`, `chebyshevMatVec_eq_aeval_mulVec`, `stochasticDosCoeff`, `integral_stochasticDosCoeff_eq_inv_card_trace_gaussian`, `measureReal_abs_stochasticDosCoeff_sub_ge_le_uniform_gaussian` |
| App. B.4 (EES Integral) | `main.tex:725-790` | `Papers.arxiv_2410_15460.logUnit`, `memLp_logUnit_measureT`, `chebyshevCoeff_logUnit_eq_integral_Ioc_zero_one`, `hasSum_chebyshevCoeff_smul_chebyshevTLp_logUnit`, `integral_eesLogEstimator_eq_kpmApprox_gaussian`, `measureReal_abs_eesLogEstimator_sub_eigenScore_ge_le_gaussian` |

## Formalization Notes

All eight items below are minor repairable source discrepancies in `main.tex` (`arXiv:2410.15460v5`). For each item, the sharp repaired formulation (and a formal counterexample theorem where applicable) is proved in `namespace Papers.arxiv_2410_15460`.

1. **Literal `\arg\max` vs. top-`k%` set in Definition 3.3 (`equation:4`, `main.tex:188`)**:
   Equation (4) writes $\mathbf{s} = \arg\max_{1 \le i \le N} \{V_i \mid V_i \ge \mathrm{percentile}(V, 100 - k)\}$, whereas the surrounding prose (`main.tex:177, 181, 440`) uses the full top-$k\%$ subset $\{i \mid V_i \ge \mathrm{percentile}(V, 100 - k)\}$. For $V = (1, 2, 3, 4)$ and $k = 50$, `Papers.arxiv_2410_15460.eq4_argmax_strict_subset_topK` shows that `sensitiveIndices V 50` has cardinality $\ge 2$ while `argmaxSensitiveIndices V 50` has cardinality $1$. Both sets are formalized (`sensitiveIndices` and `argmaxSensitiveIndices`), with `argmaxSensitiveIndices_subset_sensitiveIndices` and `sensitiveIndices_nonempty` (`Papers/arxiv_2410_15460/Defs.lean`).

2. **Missing `1 / N` normalization factor in `equation:f_integral` (`main.tex:692`) and Proposition 1 (`proposition:eigenscore`, `main.tex:331`)**:
   Appendix B.2 (`main.tex:685`) defines the normalized spectral density $\mu(\lambda) = \frac{1}{N} \sum_{i=1}^N \delta(\lambda - \lambda_i)$, yet `main.tex:692` writes $\int f(\lambda)\,\mu(\lambda)\,d\lambda = \mathrm{trace}(f(H))$ and `main.tex:331` writes $\int \log(\lambda)\,\mu(\lambda)\,d\lambda = \log(\prod_{i=1}^N \lambda_i)$ without the factor $1 / N$ (corresponding instead to the unnormalized counting spectral measure $\tilde{\mu} = \sum_{i=1}^N \delta(\lambda - \lambda_i)$). On $H = 2 I_2$ ($N = 2$), `f_integral_normalized_dos_counterexample` and `proposition_eigenscore_normalized_dos_counterexample` witness the discrepancy under the normalized spectral measure. Both conventions are proved in sharp form (`integral_spectralMeasure_eq_inv_card_mul_trace_cfc`, `integral_spectralMeasure_log_eq_eigenScore`, `integral_unnormalizedSpectralMeasure_eq_trace_cfc`, `integral_unnormalizedSpectralMeasure_log_eq_log_prod` in `Papers/arxiv_2410_15460/Defs.lean`).

3. **Singularity of the unregularized standardized Gram matrix in Algorithm 1 (`alg:ees`, `main.tex:281-286`, `main.tex:714`, `main.tex:776`)**:
   Algorithm 1 standardizes each row of $E \in \mathbb{R}^{d \times K}$ across its $K$ columns (`main.tex:281-283`) and forms the scaled Gram matrix $C = (E_{\mathrm{normalized}} / \sigma_{\max})^\top (E_{\mathrm{normalized}} / \sigma_{\max})$ (`main.tex:285-286, 714`) without adding the $+ \alpha I$ regularization term from Definition 3.4 (`main.tex:205`), while asserting that $\log(\lambda)$ is integrated over the spectrum $[0, 1]$ (`main.tex:776`). Because every row of `standardizeRows E` sums to zero (`columnMean_standardizeRows`), the all-ones vector lies in $\ker(C)$, so `scaledGramMatrix (standardizeRows E) σ` is never positive definite (`scaledGramMatrix_standardizeRows_not_posDef`), has determinant $0$ (`scaledGramMatrix_standardizeRows_det_eq_zero`), and always has $0$ as an eigenvalue (`exists_eigenvalue_eq_zero_scaledGramMatrix_standardizeRows` in `Papers/arxiv_2410_15460/StochasticAndSenD.lean`). Adding $+ \alpha I$ ($\alpha > 0$) and rescaling by $(1 + \alpha)^{-1}$ (`regularizedScaledGramMatrix`) yields a strictly positive definite matrix with spectrum in $(0, 1]$ (`eigenvalues_regularizedScaledGramMatrix_mem_Ioc`), on which the full EES concentration bound around `eigenScore` holds (`measureReal_abs_eesEstimator_regularizedScaledGram_sub_eigenScore_ge_le_gaussian` and `exists_end_to_end_ees_witness` in `Papers/arxiv_2410_15460/EfficientEigenScore.lean`).

4. **Off-by-one summation limit in Algorithm 2 (`alg:send`, `main.tex:439`)**:
   Line 9 of Algorithm 2 (`main.tex:439`) writes $V_{\mathrm{avg}} = \frac{1}{N_s} \sum_{i=0}^{N_s} V_i$, which sums $N_s + 1$ terms ($i = 0, \dots, N_s$) while dividing by $N_s$. For $N_s = 1$ and $V_i \equiv 1$, `avgVariability_off_by_one_counterexample` (`Papers/arxiv_2410_15460/StochasticAndSenD.lean`) shows $\frac{1}{1}\sum_{i=0}^1 V_i = 2 \neq 1$. Indexing over the $N_s$ tracking windows `Fin N_s` (`avgVariability` for `[NeZero N_s]`) gives the normalized average.

5. **Omission of the `m = 0` mode in the KPM expansion (`main.tex:698`)**:
   Appendix B.2 (`main.tex:698`) writes $\mu^{\approx}(\lambda) = \sum_{m=1}^{\infty} d_m T_m^*(\lambda)$, starting at $m = 1$ rather than $m = 0$ (whereas `main.tex:675, 740, 789` start at $m = 0$). For $p(\lambda) = 1$ and $H = I_2$, `kpm_omitting_zero_term_counterexample` (`Papers/arxiv_2410_15460/ChebyshevKPM.lean`) shows $\sum_{m=1}^M d_m c_m = 0 \neq 1 = \int p(\lambda)\,d\mu(\lambda)$ for every $M \ge 0$. Including $m = 0$ recovers exact polynomial reconstruction (`integral_spectralMeasure_poly_eq_sum_chebyshevCoeff_mul_kpmMoment`) and uniform truncation error bounds (`abs_eigenScore_sub_kpmSum_le`).

6. **Infinite summation index and equality sign in Appendix B.3 (`main.tex:711`)**:
   Appendix B.3 (`main.tex:711`) writes $d_m = \frac{1}{K}\frac{1}{N_z}\sum_{j=0}^{\infty} z_j^\top T_m(E^\top E) z_j$ with an upper limit of $\infty$ and an equality sign, whereas `main.tex:277, 292, 700` specify $N_z$ finite Gaussian probe samples $z_1, \dots, z_{N_z} \sim \mathcal{N}(0, I)$ approximating $d_m$. `stochasticDosCoeff` (`Papers/arxiv_2410_15460/StochasticAndSenD.lean`) formalizes the $N_z$-sample estimator `K⁻¹ * N_z⁻¹ * ∑ j : Fin N_z, ...`, proved unbiased (`integral_stochasticDosCoeff_eq_inv_card_trace_gaussian`) and concentrated via Hanson-Wright (`measureReal_abs_stochasticDosCoeff_sub_ge_le_uniform_gaussian`).

7. **Chebyshev orthogonality invoked on `[0, 1]` instead of `[-1, 1]` (`main.tex:772`)**:
   Appendix B.4 (`main.tex:772`) invokes Chebyshev orthogonality on $[0, 1]$ (and drops the $*$ weight on the right-hand side), whereas first-kind Chebyshev polynomials are orthogonal on $[-1, 1]$ with respect to $(1 - x^2)^{-1/2}\,dx$. On $[0, 1]$, `integral_T_zero_mul_chebyshevStarIntegrand_one_Ioc_zero_one` and `chebyshev_not_orthogonal_on_zero_one` (`Papers/arxiv_2410_15460/ChebyshevKPM.lean`) prove $\int_0^1 T_0(x)\,T_1^*(x)\,dx = 2/\pi \neq 0$. Extending $\log$ by $0$ on $[-1, 0]$ (`logUnit`) yields an element of $L^2(\mathrm{measureT})$ (`memLp_logUnit_measureT`) whose full $[-1, 1]$ Chebyshev expansion (`hasSum_chebyshevCoeff_smul_chebyshevTLp_logUnit`) has coefficients `chebyshevCoeff logUnit m = ∫ x in 0..1, log x * T_m^*(x)` (`chebyshevCoeff_logUnit_eq_integral_Ioc_zero_one`), establishing `equation:ees_main` rigorously.

8. **Double `1 / K` normalization in Algorithm 1 (`main.tex:303`) and `equation:final_ees` (`main.tex:789`)**:
   Algorithm 1 (`main.tex:303`), Section 3.2 (`main.tex:339`), and `equation:final_ees` (`main.tex:789`) write $\mathrm{EES} = \frac{1}{K}\sum_{m=0}^M d_m c_m$, even though $d_m = \frac{1}{K}\,\mathrm{trace}(T_m(H))$ (`main.tex:699, 711`) already carries the $1 / K$ normalization. For $p = 1$ and $H = I_2$ ($K = 2$), `ees_extra_inv_card_counterexample` (`Papers/arxiv_2410_15460/ChebyshevKPM.lean`) shows $\frac{1}{2}\sum_{m=0}^M d_m c_m = \frac{1}{2} \neq 1$. Removing the outer $1 / K$ yields `kpmApprox`, `eesEstimator`, and `eesLogEstimator` (`Papers/arxiv_2410_15460/EfficientEigenScore.lean`), proved unbiased (`integral_eesEstimator_eq_kpmApprox_gaussian`, `integral_eesLogEstimator_eq_kpmApprox_gaussian`) and concentrated around `eigenScore` (`measureReal_abs_eesEstimator_sub_eigenScore_ge_le_gaussian`, `measureReal_abs_eesLogEstimator_sub_eigenScore_ge_le_gaussian`).
