# Posterior Covariance Structures in Gaussian Processes (`arXiv:2408.07379v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

All citations below refer to the compiled LaTeX source `main.tex` of
Difeng Cai, Edmond Chow, and Yuanzhe Xi, *Posterior Covariance Structures in Gaussian Processes*
(`arXiv:2408.07379v2`).

### 1. Theorem `\label{thm:error1}`, Eq. `\eqref{eq:RxyCase1far}` (Section 3.1, lines 526–552)

- **Compiled statement**: Assuming $\operatorname{dist}(x, S) \ge \sqrt{2}\hat{\omega}\rho$ or
  $\operatorname{dist}(y, S) \ge \sqrt{2}\hat{\omega}\rho$ for some $\hat{\omega} > 0$, together
  with $\operatorname{dist}(x, y) \ge \sqrt{2}\omega\rho$ for some $\omega > 0$, the theorem
  states
  $$|R_{S,\rho}(x, y)| \le e^{-\omega^2} + e^{-\hat{\omega}^2}\sqrt{r}\,\|K_{SS}^{-1} K_{Sy}\|_2$$
  and then deduces the $\Gamma_2$ estimate `\eqref{eq:RxyCase1Gamma}`:
  $$|R_{S,\rho}(x, y)| \le e^{-\omega^2} + e^{-\hat{\omega}^2}\sqrt{r}\,\Gamma_2.$$
- **Note**: The proof assumes $\operatorname{dist}(x, S) \ge \sqrt{2}\hat{\omega}\rho$ and
  notes that the case $\operatorname{dist}(y, S) \ge \sqrt{2}\hat{\omega}\rho$ is similar. While
  $R_{S,\rho}(x, y) = R_{S,\rho}(y, x)$ is symmetric in $(x, y)$, the factor
  $\|K_{SS}^{-1} K_{Sy}\|_2$ on the right-hand side of `\eqref{eq:RxyCase1far}` is asymmetric: when
  only $\operatorname{dist}(y, S) \ge \sqrt{2}\hat{\omega}\rho$ holds, bounding $\|K_{Sy}\|_2$
  instead of $\|K_{xS}\|_2$ yields $\|K_{SS}^{-1} K_{Sx}\|_2$ rather than
  $\|K_{SS}^{-1} K_{Sy}\|_2$. In particular, `\eqref{eq:RxyCase1far}` does not hold in general
  under the $\operatorname{dist}(y, S)$ branch alone.
- **Counterexample**: Take $d = 1$, $S = \{0\}$ ($r = 1$), $\rho = 1$, $x = -1$, $y = 2$,
  $\omega = 3/\sqrt{2} > 0$, and $\hat{\omega} = \sqrt{2} > 0$. Then
  $\operatorname{dist}(y, S) = 2 = \sqrt{2}\hat{\omega}\rho$ and
  $\|x - y\| = 3 = \sqrt{2}\omega\rho$, while
  $|R_{S,1}(-1, 2)| = e^{-5/2} - e^{-9/2} > e^{-9/2} + e^{-4} = e^{-\omega^2} + e^{-\hat{\omega}^2}\sqrt{1}\,\|K_{SS}^{-1} K_{Sy}\|_2$.
  Verified in [`Errata.lean`](Papers/arxiv_2408_07379/Errata.lean) (`counterexample_thm_error1_dist_right` and
  `not_thm_error1_literal`).
- **Amended statements**: In [`SmallBandwidth.lean`](Papers/arxiv_2408_07379/SmallBandwidth.lean), we prove the exact
  bound `\eqref{eq:RxyCase1far}` under $\operatorname{dist}(x, S) \ge \sqrt{2}\hat{\omega}\rho$
  (`abs_posteriorCov_le_of_dist_left`), its symmetric counterpart with $\|K_{SS}^{-1} K_{Sx}\|_2$
  under $\operatorname{dist}(y, S) \ge \sqrt{2}\hat{\omega}\rho$
  (`abs_posteriorCov_le_of_dist_right`), and the combined disjunctive estimate with
  $\max(\|K_{SS}^{-1} K_{Sy}\|_2, \|K_{SS}^{-1} K_{Sx}\|_2)$ (`abs_posteriorCov_le_max`). Because
  $\Gamma_2$ bounds both norms, the $\Gamma_2$ estimate `\eqref{eq:RxyCase1Gamma}` holds verbatim
  under the full disjunction (`abs_posteriorCov_le_gammaConst`).

### 2. Theorem `\label{thm:lowerbound}`, Eq. `\eqref{eq:RxyCase1near}` (Section 3.1, lines 653–666)

- **Compiled statement**: Assuming $\operatorname{dist}(x, S) \ge \sqrt{2}\hat{\omega}\rho$ or
  $\operatorname{dist}(y, S) \ge \sqrt{2}\hat{\omega}\rho$ for some $\hat{\omega} > 0$, the theorem
  states
  $$|R_{S,\rho}(x, y)| \ge \kappa_\rho(x, y) - \sqrt{r}\,e^{-\hat{\omega}^2}\,\|K_{SS}^{-1} K_{Sy}\|_2$$
  and then deduces `\eqref{eq:RxyLower}` using $\Gamma_2$.
- **Note**: For the same symmetry reason as in Item 1, the bound `\eqref{eq:RxyCase1near}`
  with $\|K_{SS}^{-1} K_{Sy}\|_2$ holds in the $\operatorname{dist}(x, S) \ge \sqrt{2}\hat{\omega}\rho$
  branch, whereas the $\operatorname{dist}(y, S) \ge \sqrt{2}\hat{\omega}\rho$ branch produces
  $\|K_{SS}^{-1} K_{Sx}\|_2$.
- **Counterexample**: Take $d = 1$, $S = \{0\}$ ($r = 1$), $\rho = 1$, $x = 1$, $y = 2$, and
  $\hat{\omega} = \sqrt{2} > 0$. Then $\operatorname{dist}(y, S) = 2 = \sqrt{2}\hat{\omega}\rho$,
  while
  $|R_{S,1}(1, 2)| = e^{-1/2} - e^{-5/2} < e^{-1/2} - e^{-4} = \kappa_1(1, 2) - \sqrt{1}\,e^{-\hat{\omega}^2}\,\|K_{SS}^{-1} K_{Sy}\|_2$.
  Verified in [`Errata.lean`](Papers/arxiv_2408_07379/Errata.lean) (`counterexample_thm_lowerbound_dist_right` and
  `not_thm_lowerbound_literal`).
- **Amended statements**: In [`SmallBandwidth.lean`](Papers/arxiv_2408_07379/SmallBandwidth.lean), we prove
  `\eqref{eq:RxyCase1near}` under $\operatorname{dist}(x, S) \ge \sqrt{2}\hat{\omega}\rho$
  (`lower_bound_abs_posteriorCov_of_dist_left`), the symmetric $\|K_{SS}^{-1} K_{Sx}\|_2$ version
  under $\operatorname{dist}(y, S) \ge \sqrt{2}\hat{\omega}\rho$
  (`lower_bound_abs_posteriorCov_of_dist_right`), and the combined disjunctive estimate with
  $\max(\|K_{SS}^{-1} K_{Sy}\|_2, \|K_{SS}^{-1} K_{Sx}\|_2)$
  (`lower_bound_abs_posteriorCov_max`). Both the $\Gamma_2$ lower bound `\eqref{eq:RxyLower}`
  (`lower_bound_abs_posteriorCov_gammaConst`) and Corollary `\label{cor:variance}`
  (`posteriorVar_ge_of_dist`) hold verbatim as stated.

## Source & Attribution

- **Title**: *Posterior Covariance Structures in Gaussian Processes*
- **Author(s)**: Difeng Cai, Edmond Chow, Yuanzhe Xi
- **Copyright**: Copyright © 2025 Difeng Cai, Edmond Chow, Yuanzhe Xi (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2408.07379 (`arXiv:2408.07379v2`); arXiv stat.ML (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This directory contains a Lean 4 formalization of the mathematical definitions, theorems, lemmas,
propositions, corollaries, geometric posterior covariance/variance indicators, and algebraic
identities in Difeng Cai, Edmond Chow, and Yuanzhe Xi, *Posterior Covariance Structures in Gaussian
Processes* (`arXiv:2408.07379v2`), verified entirely under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`) with zero `sorry`s and zero external axiom pillars.

All statements are formulated on canonical Euclidean (`EuclideanSpace ℝ (Fin d)`), $l_p$ (`PiLp`),
radial-basis Gaussian and exponential kernel (`RadialBasis.gaussianKernel`,
`RadialBasis.maternC0Kernel`), matrix Schur-complement/Cholesky/Woodbury, and conditional
multivariate Gaussian distribution carriers. Two asymmetric-branch statement discrepancies in
Theorems `thm:error1` (`\eqref{eq:RxyCase1far}`) and `thm:lowerbound` (`\eqref{eq:RxyCase1near}`)
are documented with compiling counterexamples and amended statements in
`## Formalization Notes`. The empirical MATLAB heat maps and benchmark timing tables in Sections 2
and 4 are computational illustrations outside the scope of formal proof.

## Section-to-Module Map

| Paper section / items (`main.tex`, `arXiv:2408.07379v2`) | Lean module | Key declarations |
|:--- |:--- |:--- |
| Sec. 1: prior/posterior GP (`\eqref{eq:GPprior}`, `\eqref{eq:cov}`, `\eqref{eq:GPpost}`, `\eqref{eq:R}`, `\eqref{eq:Var}`, `\eqref{eq:MLE}`); Sec. 3: Theorem `\label{thm:vanish}`, Lemma `\label{prop:Lip}` (`\eqref{eq:Lip}`); Sec. 3.4 noisy covariance | [`Defs.lean`](Papers/arxiv_2408_07379/Defs.lean) | `gaussianCov`, `scaledGaussianCov`, `kernelMatrix`, `noisyKernelMatrix`, `krigingWeights`, `posteriorCov`, `posteriorVar`, `noisyPosteriorCov`, `noisyPosteriorVar`, `logMarginalLikelihood`, `condDistrib_gaussianProcess`, `posSemidef_posteriorCov_matrix`, `noisyPosteriorVar_mono`, `posteriorCov_eq_zero_left`, `posteriorCov_eq_zero_right`, `norm_gradient_gaussianCov_le`, `iSup_div_norm_le_iSup_norm_gradient`, `iSup_norm_gradient_gaussianCov_le` |
| Sec. 3.1: $\Gamma_p$ (`\eqref{eq:Gamma}`), Theorem `\label{thm:error1}` (`\eqref{eq:RxyCase1far}`, `\eqref{eq:RxyCase1Gamma}`), Proposition `\label{prop:limitCase1}`, Theorem `\label{thm:lowerbound}` (`\eqref{eq:RxyCase1near}`, `\eqref{eq:RxyLower}`), Corollary `\label{cor:variance}` | [`SmallBandwidth.lean`](Papers/arxiv_2408_07379/SmallBandwidth.lean) | `gammaConst`, `exists_isMaxOn_norm_krigingWeights`, `abs_posteriorCov_le_of_dist_left`, `abs_posteriorCov_le_of_dist_right`, `abs_posteriorCov_le_max`, `abs_posteriorCov_le_gammaConst`, `tendsto_gammaConst_one`, `tendsto_posteriorCov_zero`, `lower_bound_abs_posteriorCov_of_dist_left`, `lower_bound_abs_posteriorCov_of_dist_right`, `lower_bound_abs_posteriorCov_max`, `lower_bound_abs_posteriorCov_gammaConst`, `posteriorVar_ge_of_dist`, `witness_joint_nonvacuity` |
| Sec. 3.2: Theorem `\label{thm:error2}` (`\eqref{eq:case2err1}`, `\eqref{eq:kxyerror}`), boundary-effect cumulative metrics (`\eqref{eq:2metrics}`) and weighted gradient bound (`\eqref{eq:case2errWeights}`), bound asymptotics | [`LargeBandwidth.lean`](Papers/arxiv_2408_07379/LargeBandwidth.lean) | `hasFDerivAt_posteriorCov_left`, `norm_gradient_posteriorCov_le`, `abs_posteriorCov_le_iSup_gradient_mul_dist`, `abs_posteriorCov_le_largeBandwidth`, `posteriorVar_le_largeBandwidth`, `sumSqDist`, `weightedDist`, `abs_posteriorCov_le_weighted_gradient`, `weighted_gradient_recovers_nearest`, `tendsto_largeBandwidthBound_atTop_single`, `tendsto_largeBandwidthBound_blowup_zero`, `nonvacuity_largeBandwidth_2d` |
| Sec. 3.3, Sec. 3.4 spectral conditioning & Woodbury, Sec. 3.5 geometric indicators (`\eqref{eq:gsmall}`, `\eqref{eq:glarge}`, `\eqref{eq:VarEst}`, `\eqref{eq:GP-var}`, `\eqref{eq:GP-var2}`), Sec. 4.5--4.7 (`\eqref{eq:rankmap}`, AFN block Cholesky, exponential kernel) | [`Indicators.lean`](Papers/arxiv_2408_07379/Indicators.lean) | `caseIEstimateUpper`, `caseIEstimateLower`, `caseIIEstimate`, `exists_caseIEstimateLower_neg`, `eigenvalue_noisyKernelMatrix_gt`, `woodbury_lowRank_add_noise`, `scaledInfDist`, `scaledL2Dist`, `smallBandwidthIndicator`, `largeBandwidthIndicator`, `absIndicator`, `smallBandwidthVarIndicator`, `scaledSmallBandwidthVarIndicator`, `tendsto_scaledSmallBandwidthVarIndicator_cocompact`, `largeBandwidthVarIndicator`, `costEquivRank`, `afnPreconditioner`, `afnPreconditioner_exact`, `cholesky_kernelMatrix_gaussianCov`, `expCov`, `not_differentiableAt_expCov_diag` |
| Compiling counterexamples for asymmetric-branch discrepancies in Theorems `\label{thm:error1}` and `\label{thm:lowerbound}` | [`Errata.lean`](Papers/arxiv_2408_07379/Errata.lean) | `counterexample_thm_error1_dist_right`, `not_thm_error1_literal`, `counterexample_thm_lowerbound_dist_right`, `not_thm_lowerbound_literal` |
| Umbrella export module | [`../arxiv-2408.07379.lean`](Papers/arxiv_2408_07379/) | Re-exports all modules above |
