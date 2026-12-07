# Semi-Supervised Learning via Cross-Prediction-Powered Inference for Wireless Systems

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Houssem Sifaou and Osvaldo Simeone, *Semi-Supervised Learning via Cross-Prediction-Powered Inference for Wireless Systems* ([arXiv:2405.15415v2](https://arxiv.org/abs/2405.15415)).

## Source & Attribution

- **Title**: *Semi-Supervised Learning via Cross-Prediction-Powered Inference for Wireless Systems*
- **Author(s)**: Houssem Sifaou, Osvaldo Simeone
- **Copyright**: Copyright © 2024 Houssem Sifaou, Osvaldo Simeone (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2405.15415 (`arXiv:2405.15415v2`); arXiv cs.IT (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` file are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalization Notes

None.

## Scope and Regularity Notes

- **Compiled Scope**: Formalizes all mathematical definitions, objectives, estimators, algorithms, and theorems from Sections I–VIII and Appendices A–B of `arxiv_version.tex` (`arXiv:2405.15415v2`, lines 1–2180 up to `\end{document}`), alongside the architectural setups depicted in `ppi.pdf`, `cppi.pdf`, `localization.pdf`, and `beam.pdf`. Empirical training curves and numerical simulation plots (TikZ experiment figures) are out of formal theorem scope.
- **Explicit Regularity and Generalization Notes**:
  - **Theorem 1** (`tendstoInDistribution_tunedCppi_multivariateGaussian` in `Asymptotics.lean`) strictly generalizes the paper's constant ratio `n / N = r` to `Tendsto (fun m ↦ (n m : ℝ) / (N m : ℝ)) atTop (𝓝 r)` (`0 < r`), and makes explicit the standard M-estimator regularity conditions left tacit in Section IV-B (local differentiability and quadratic Taylor remainder bound around `θstar`, symmetric nonsingular population Hessian `H_star`, `L^2` moment bounds on gradients/Hessians, Assumption 1 `IsVanishingFoldGradVar`, and plug-in consistency of `lam_hat` and `θ_hat`).
  - **Convexity Remark (Section IV-B)**: `Losses.lean` proves `ConvexOn` and `StrictConvexOn` for generalized linear losses (`tunedPpiLoss_convexOn_of_glm`, `tunedCppiLoss_convexOn_of_glm`, `tunedCppiLoss_strictConvexOn_of_glm`) and constructs an explicit counterexample (`not_convexOn_tunedCppiLoss_of_general_convex_witness`) showing `tunedCppiLoss` need not be convex for arbitrary convex sample losses when `lam > 0`.
  - **Minor Source Notation Conventions**: All mathematical statements in `arXiv:2405.15415v2` are true; minor typographical slips in the source LaTeX (such as placing $\mathbb{E}[\cdot]$ inside the per-sample loss in eq. (42) of Section VII, writing $1/b$ for $1/B$ in Appendix A, writing $f(X)$ for $f(\tilde X)$ in eq. (30), or omitting $1/K$ normalization in eqs. (31) and (36)) are faithfully resolved and documented in the corresponding module headers.
  - **Non-vacuity Witnesses**: Concrete intended-domain witness theorems verify joint satisfiability of hypotheses across `Losses.lean`, `Covariance.lean`, `Asymptotics.lean`, `Estimation.lean`, `MetaCPPI.lean`, `Synthetic.lean`, `Localization.lean`, and `BeamAlignment.lean`.

## Module Overview

- [`Papers/arxiv_2405_15415.lean`](Papers/arxiv_2405_15415/): umbrella module publicly importing all 11 submodules in `namespace Papers.arxiv_2405_15415`.
- [`Defs.lean`](Papers/arxiv_2405_15415/Defs.lean) (Sections I–IV-A, VIII): shared core loss functionals (`populationLoss`, `ermLoss`, `ssLoss`, `ppRectifier`, `ppiLoss`, `tunedPpiLoss`, `cpRectifier`, `cppiLoss`, `tunedCppiLoss`), equal-sized fold partitions (`IsEqualSizeFold`, `finProdFold`), and multipath channel data structures (`MultipathComponent`, `MultipathInfo`).
- [`Losses.lean`](Papers/arxiv_2405_15415/Losses.lean) (Sections I–IV-A, IV-B): algebraic reductions, expectation/unbiasedness guarantees for deterministic and independent random predictors, GLM convexity, and non-GLM counterexample.
- [`Covariance.lean`](Papers/arxiv_2405_15415/Covariance.lean) (Sections II–IV): global minimizer predicates, MSE bias–variance decomposition, average predictor `avgPredictor`, sandwich covariance `sigmaCppi`, closed-form optimal tuning `lambdaOpt` (general and scalar mean specialization `lambdaOptMean`), and `[0, 1]` clipping optimality (`clipUnit`).
- [`CrossFitting.lean`](Papers/arxiv_2405_15415/CrossFitting.lean) (Section IV-B): Assumption 1 (`IsVanishingFoldGradVar`), entrywise square-root covariance convergence equivalence, unlabeled and held-out fold cross-fitting swap lemmas, and triangular-array Gaussian CLT / Slutsky helpers.
- [`AsymptoticsPrep.lean`](Papers/arxiv_2405_15415/AsymptoticsPrep.lean) (Section IV-B): Fermat optimality (`score_integral_eq_zero_of_isPopulationMinimizer`), empirical and cross-fitted Hessian consistency, Taylor remainder control, and stochastic equicontinuity.
- [`Asymptotics.lean`](Papers/arxiv_2405_15415/Asymptotics.lean) (Section IV-B, Theorem 1): Huber sandwich linearization, asymptotic multivariate Gaussian limit `tendstoInDistribution_tunedCppi_multivariateGaussian`, and concrete non-vacuity witness `exists_tunedCppi_asymptotic_normality_witness`.
- [`Estimation.lean`](Papers/arxiv_2405_15415/Estimation.lean) (Section IV-C, Appendix A): empirical Hessian, empirical covariance and cross-covariance matrices, bootstrap unlabeled gradient covariance and out-of-bag cross-covariance (`bootstrapUnlabeledGradCov`, `bootstrapCrossGradCov`), out-of-bag sample independence, plug-in tuning estimators (`lambdaHat`, `bootstrapLambdaHat`, `clippedBootstrapLambdaHat`), two-stage Algorithm 1 (`IsAlgorithm1TunedCppi`), and consistency in probability.
- [`MetaCPPI.lean`](Papers/arxiv_2405_15415/MetaCPPI.lean) (Section V, Appendix B): SGD-adapted neural PPI/CPPI losses (`nnPpiLoss`, `nnTunedCppiLoss`), MPL and Meta-CPPI objectives, cross-entropy REINFORCE feedback gradient identity (`gradient_mcppiBatchFeedbackObj_eq_expected_reinforce`), and Algorithm 2 (`mcppiStep`).
- [`Synthetic.lean`](Papers/arxiv_2405_15415/Synthetic.lean) (Section VI): Gaussian synthetic data-generating model `syntheticDataLaw`, independence at `R = 0` (`lambdaOptMean = 0`), determinism at `R = 1`, scalar mean estimation, and reduced-feature linear regression (`redFeatures`).
- [`Localization.lean`](Papers/arxiv_2405_15415/Localization.lean) (Section VII): regularized single-hidden-layer ELM feature map (`elmHidden`), ridge sample and population objectives, strict convexity, positive-definite ridge normal equations (`elmRidgeMatrix_posDef`), and unique closed-form ERM solution (`elmRidgeSolution`).
- [`BeamAlignment.lean`](Papers/arxiv_2405_15415/BeamAlignment.lean) (Section VIII): analog codebook beam gain/selection/SNR/capacity, RBF kernel and Nyström feature map (`rbfKernel`, `nystromFeatureMap`), regularized softmax regression (`beamSoftmaxLoss`) with convexity and unique minimizers, UPA Kronecker steering vectors and uniform DFT grid codebook (`upaSteeringVec`, `upaGridCodebook`), and CKM beam prediction (`ckmBeamPredictor`).
