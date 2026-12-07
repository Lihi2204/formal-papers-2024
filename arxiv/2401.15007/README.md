# Design Guidelines for Noise-Tolerant Optimization with Applications in Robust Design

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

The notes below record statement and intermediate-step adjustments observed while formalizing the
compiled manuscript of Yuchen Lou, Shigeng Sun, and Jorge Nocedal, *Design Guidelines for
Noise-Tolerant Optimization with Applications in Robust Design* (`arXiv:2401.15007v2`,
`siam_arxiv.tex`). Each item cites the exact compiled location, explains the mathematical point,
references a compiling Lean counterexample satisfying all standing assumptions of the paper, and
points to the amended theorem proved under standard Lean axioms in
`namespace Papers.arxiv_2401_15007`.

---

### 1. Pointwise Finiteness vs. Uniform Lower Boundedness in Assumption 6.1 and Theorem 6.6 (and Unit-Step Cap in `(6.26)`)

- **Compiled source location (`arXiv:2401.15007v2`, `siam_arxiv.tex`)**:
  - Section 6, Assumption 6.1 and Theorem 6.6 (contradiction step at the end of the proof).
  - Section 6, intermediate step-size lower bound `(6.26)` in Case 1 of the proof of Theorem 6.6,
    and Section 4, Algorithm 1 (`GP-LS`).
- **Mathematical note**:
  1. Assumption 6.1 requires $\Omega$ to be nonempty, closed, and convex and states pointwise
     finiteness $f(x) > -\infty$ for every $x \in \Omega$. At the end of the proof of Theorem 6.6,
     constant per-iteration decrease implies $f(x_k) \to -\infty$ as $k \to \infty$, which
     contradicts uniform lower boundedness $\inf_{x \in \Omega} f(x) > -\infty$ rather than
     pointwise finiteness $f(x) > -\infty$ on an unbounded domain $\Omega$. On the nonempty closed
     convex nonnegative orthant $\Omega = \mathbb{R}_+^6$ with linear objective $f(x) = -x_0$,
     exact evaluations $\tilde f = f$, $\tilde g = \nabla f$, $L = 1$, $\epsilon_b = 10^{-3}$,
     $\epsilon_g = 10^{-2}$, $\epsilon_A = 2 \times 10^{-3}$, $\rho = 1/2$, $c = 1/4$,
     $\alpha_0 = 1/4$, and $x_0 = 0$, every literal assumption holds with $f(x) \in \mathbb{R}$ for
     all $x \in \Omega$, yet $|p_k^T g_k| = 1/4$ for all $k \in \mathbb{N}$ while
     $\bar{\epsilon} = 403 / 10000 < 1/4$.
  2. In Case 1 of the proof of Theorem 6.6, relaxed Armijo holds for all
     $\beta \in (0, 1/(\alpha_0 L)]$. Because Algorithm 1 (`GP-LS`, Section 4) initializes
     $\beta_k \leftarrow 1$ before backtracking, when $\alpha_0 L < \rho$ the initial trial step
     $\beta_k = 1$ is accepted immediately and satisfies $\beta_k = 1 < \rho / (\alpha_0 L)$. The
     sharp universal Case-1 lower bound in `(6.26)` is therefore
     $\beta_k \ge \min\{1, \rho / (\alpha_0 L)\}$. Theorem 6.6 itself remains valid for every
     $L > 0$ without restricting $\alpha_0 L$: when $\alpha_0 L \le 1$, unit-step acceptance
     $\beta_k = 1$ yields the direct noiseless smooth decrease
     $f(x_{k+1}) \le f(x_k) - c\,\mathrm{stationaryScale}(\alpha_0, c)\,(-p_k^T g_k)$ on any step
     exceeding $\bar{\epsilon}$.
- **Lean counterexamples**:
  - `Papers.arxiv_2401_15007.exists_unbounded_counterexample_pointwise_finite`
    (`Papers/arxiv_2401_15007/Convergence.lean`)
  - `Papers.arxiv_2401_15007.exists_case1_gpLSStepSize_lt_div`
    (`Papers/arxiv_2401_15007/Convergence.lean`)
- **Amended Lean theorems**:
  - `Papers.arxiv_2401_15007.gpLS_liminf_stationary_le`,
    `Papers.arxiv_2401_15007.gpLS_liminf_ennreal_stationary_le`,
    `Papers.arxiv_2401_15007.gpLS_frequently_stationary_lt`, and
    `Papers.arxiv_2401_15007.gpLS_inconsistent_liminf_stationary_le` (adding
    `BddBelow (f '' Ω)`, proved for all $L > 0$ in `Papers/arxiv_2401_15007/Convergence.lean`).
  - `Papers.arxiv_2401_15007.gpLS_euclideanBox_liminf_stationary_le` (deducing `BddBelow`
    automatically from polytopality and compactness on bounded boxes `Convex.euclideanBox bL bU`,
    requiring no extra hypothesis).
  - `Papers.arxiv_2401_15007.min_one_le_gpLSStepSize_of_case1` and
    `Papers.arxiv_2401_15007.min_one_le_gpLSStepSize_of_noiseSignalRatio_le` (sharp
    $\min\{1, \rho / (\alpha_0 L)\}$ lower bound in `Papers/arxiv_2401_15007/Convergence.lean`).

---

### 2. Inlet Sign Indicator Threshold in Appendix A Equation `(A.4)`

- **Compiled source location (`arXiv:2401.15007v2`, `siam_arxiv.tex`)**: Appendix A, Equation
  `(A.4)`, referencing the inlet acoustic efficiency functional in Section 3.1, Equation `(3.2)`:
  $$s(b, \xi_i) = \left|\int_{\Gamma_{\mathrm{inlet}}} u\,d\Gamma - 1\right|.$$
- **Mathematical note**: Equation `(A.4)` writes
  $\nabla s(b, \xi_i) = (2\mathds{1} - 1)\int_{\Gamma_{\mathrm{inlet}}} \nabla u\,d\Gamma$ with
  $\mathds{1}$ defined as the indicator of $\int_{\Gamma_{\mathrm{inlet}}} u\,d\Gamma \ge 0$.
  Because the absolute value in $s(b, \xi_i)$ is centered at $1$ rather than $0$, $s(b, \xi_i)$ has
  a nondifferentiable crease at $\int_{\Gamma_{\mathrm{inlet}}} u\,d\Gamma = 1$, and away from
  $\int_{\Gamma_{\mathrm{inlet}}} u\,d\Gamma = 1$ its derivative has sign $+1$ when
  $\int_{\Gamma_{\mathrm{inlet}}} u\,d\Gamma > 1$ and $-1$ when
  $\int_{\Gamma_{\mathrm{inlet}}} u\,d\Gamma < 1$. Whenever
  $0 \le \int_{\Gamma_{\mathrm{inlet}}} u\,d\Gamma < 1$ and
  $\int_{\Gamma_{\mathrm{inlet}}} \nabla u\,d\Gamma \ne 0$, the threshold $\ge 0$ yields the
  opposite sign.
- **Lean counterexample**:
  `Papers.arxiv_2401_15007.hornEfficiency_gradient_ne_paperInletSign_counterexample`
  (`Papers/arxiv_2401_15007/AcousticHorn.lean`), exhibiting a smooth field on the 6-parameter
  design space `EuclideanSpace ℝ (Fin 6)` and unit inlet `Set.Icc 0 1` with
  $\int_{\Gamma_{\mathrm{inlet}}} u\,d\Gamma = 1/2 \in [0, 1)$ where $\nabla s(b) \ne
  (2\mathds{1}_{\{\int u \ge 0\}} - 1)\int_{\Gamma_{\mathrm{inlet}}} \nabla u\,d\Gamma$.
- **Amended Lean theorems**:
  `Papers.arxiv_2401_15007.hasGradientAt_hornEfficiency` and
  `Papers.arxiv_2401_15007.hasGradientAt_hornEfficiency_of_dominated_loc_of_lip`
  (`Papers/arxiv_2401_15007/AcousticHorn.lean`), using `repairedInletSign` under the
  differentiability guard $\int_{\Gamma_{\mathrm{inlet}}} u\,d\Gamma \ne 1$.

## Source & Attribution

- **Title**: *Design Guidelines for Noise-Tolerant Optimization with Applications in Robust Design*
- **Author(s)**: Yuchen Lou, Shigeng Sun, Jorge Nocedal
- **Copyright**: Copyright © 2025 Yuchen Lou, Shigeng Sun, Jorge Nocedal (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2401.15007v2 (`arXiv:2401.15007v2`); DOI: https://doi.org/10.1137/24m1632279; SIAM Journal on Scientific Computing
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This directory formalizes the mathematical definitions, statistical and deterministic noise-level
estimators, acoustic-horn robust design formulation, gradient projection algorithms with relaxed
line search (`GP-LS`, `GP-F`, and self-calibrated `GP-LS-cal`), analytical sample-approximation
gradients, noisy finite-difference gradient bounds, and global convergence theory of
`arXiv:2401.15007v2` in Lean 4 (`namespace Papers.arxiv_2401_15007`).

All theorems are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`),
using zero external megatheorem axioms and zero open-conjecture hypotheses. Empirical numerical
experiments, finite-element mesh/GMRES solver benchmarks, and parameter-study plots in §3.3–§3.4,
§5.1–§5.4, and §C.1 are numerical illustrations rather than formal mathematical statements.

## Module Structure & Paper Mapping

| Module | Paper Sections | Main Formalized Content |
|:--- |:--- |:--- |
| `NoiseEstimation.lean` | §2, §4.1–§4.2, §6 (FD remark), Appendix B, Appendix C | Pointwise stochastic noise level `noiseLevel`, uniform error bound `IsUniformErrorBound`, canonical `ProbabilityTheory.sampleMean`, `ProbabilityTheory.unbiasedSampleVariance`, and `ProbabilityTheory.unbiasedSampleStdDev`, unbiasedness of sample variance (`integral_unbiasedSampleVariance_eq_of_iIndepFun`), Jensen upper bound and strict downward gap of sample standard deviation (`integral_unbiasedSampleStdDev_le_of_iIndepFun`, `exists_iid_integral_unbiasedSampleStdDev_lt`), `globalNoiseMeasure`, `avgNoiseEst`, `relaxedMargin`, deterministic error-bound estimators (`chebyshevNoiseEst`, `maxAbsNoiseEst`, `rangeNoiseEst`, `rangeNoiseEst_eq_rangeNoiseEst_noiseResidual`, `rangeNoiseEst_noiseResidual_le_two_mul`), forward and two-batch finite-difference gradients (`forwardFDGrad`, `twoBatchFDGrad`), deterministic Lipschitz + noise error bound $\epsilon_g = \sqrt{n}((L/2)h + 2\epsilon_b/h)$ (`norm_forwardFDGrad_sub_gradient_le_univ`), and Moré–Wild optimal MSE finite-difference step $h^* = 8^{1/4}\sqrt{\epsilon_f / L}$ (`fdMSEBound`, `optimalFDMSEInterval`, `fdMSEBound_optimalFDMSEInterval_le`, `integral_forwardFDGrad_sub_gradient_sq_le_fdMSEBound`). |
| `AcousticHorn.lean` | §3.1–§3.2, Appendix A | 2D complex Helmholtz operator `helmholtz2DOp` (via `Laplacian.laplacian`, with coordinate-derivative formula `helmholtz2DOp_eq_coord_second_deriv`), `IsHelmholtz2DSol`, plane-wave dispersion solutions `isHelmholtz2DSol_planeWave`, bound-constrained feasible box `Convex.euclideanBox`, real and complex inlet efficiency functionals `hornEfficiency` and `hornEfficiencyComplex`, robust objective `robustDesignObj`, finite-batch sample approximations `batchSampleMean`, `batchSampleVar`, and `noisyDesignObj`, and analytical gradients (`hasGradientAt_batchSampleMean`, `hasGradientAt_unbiasedSampleStdDev_batch`, `hasGradientAt_noisyDesignObj`, `hasGradientAt_hornEfficiency`, `hasGradientAt_hornEfficiency_of_dominated_loc_of_lip`, `hasFDerivAt_hornEfficiencyComplex`). |
| `Stationarity.lean` | §4 (Algorithm 1), §5 (`GP-F`), §5.5 (`GP-LS-cal`), §6 (Lemmas 6.1–6.5, Remark 6.1), Appendix D (Lemma D.1) | Euclidean metric projection `Optimization.metricProj` (`existsUnique_metricProj_minimizer`, distance-minimizer characterization `eq_metricProj_iff_norm_sub_le`, variational characterization `Optimization.eq_metricProj_iff`, non-expansiveness `Optimization.lipschitzWith_one_metricProj`), constrained stationarity `IsFirstOrderStationary` (bridges to `IsLocalMinOn` and convex `IsMinOn`), `projStep`, `searchDir`, `noisySearchDir`, `gradNoise`, `dirNoise`, stationarity equivalences (`isFirstOrderStationary_iff_searchDir_eq_zero`, `isFirstOrderStationary_iff_inner_searchDir_grad_eq_zero`), noisy inner-product lower bounds (`neg_inner_noisySearchDir_ge_sub_norm_sq`, `noiseSignalRatio`, `neg_inner_noisySearchDir_ge`), relaxed Armijo condition `SatisfiesRelaxedArmijo`, backtracking line search `gpLSBacktracks`, `gpLSStepSize`, `gpLSStep`, `gpLSIter`, fixed-step `gpFixedIter`, and self-calibrated `gpLSCalStep` (`selfCalibrateEpsA`, `selfCalibrateAlpha0`). |
| `Convergence.lean` | §6 (Assumptions 6.1–6.4, Theorem 6.6) | Critical noise-to-signal threshold `gammaSq` ($\gamma^2$), `stationaryScale`, asymptotic stationarity radius `stationaryRadius` ($\bar{\epsilon}$), smooth noisy descent bounds (`f_add_smul_projStep_le`, `fTilde_add_smul_noisySearchDir_le`), finite backtracking termination `exists_gpLS_backtrack`, sharp Case-1 step-size bound `min_one_le_gpLSStepSize_of_case1`, sample-inconsistent and standard global convergence (`gpLS_inconsistent_liminf_stationary_le`, `gpLS_frequently_stationary_lt`, `gpLS_liminf_stationary_le`, `gpLS_liminf_ennreal_stationary_le`), exact noiseless limit `gpLS_noiseless_tendsto_stationary_zero`, compact Euclidean-box and forward-FD corollaries (`gpLS_euclideanBox_liminf_stationary_le`, `gpLS_euclideanBox_forwardFD_liminf_stationary_le`), and a 6D acoustic design-box non-vacuity witness `acousticDesignBox_nonvacuity_witness`. |
