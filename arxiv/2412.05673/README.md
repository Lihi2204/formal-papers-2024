# Generalized Bayesian Robust High-Dimensional Regression (`arXiv:2412.05673v3`)

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the scaled pseudo-Huber (SPH) generalized Bayesian regression model,
GIG scale-mixture hierarchy, MCMC full-conditional kernels, and high-dimensional consistency
theorems from *A generalized Bayesian approach for high-dimensional robust regression with serially
correlated errors and predictors*.

## Formalization Notes

The items below record statement clarifications, modeling conventions, and notational slips observed
while formalizing `paper_arxiv.tex` (`arXiv:2412.05673v3`), together with the exact resolutions and
machine-checked counterexample/witness theorems in `Papers.arxiv_2412_05673`.

---

### 1. Uniform curvature non-degeneracy for triangular error arrays (Theorems 1 and 3)

- **Source location**: Theorem 1 (`paper_arxiv.tex:457–466`), Theorem 3 (`paper_arxiv.tex:553–557`),
  and Supplement Section S.3 (`paper_arxiv.tex:1276–1284`).
- **Note**: The data-generating model in Eq. (11) (`paper_arxiv.tex:375–378`) allows the error
  sequence $\{\varepsilon_{i,n}\}_{i=1}^n$ to vary arbitrarily with $n$ as a triangular array. In
  the proof (`paper_arxiv.tex:1276–1284`), the curvature expectation
  $M_1(n) = \mathbb{E}_0[g_{\kappa_1}(\varepsilon_{1,n})]$ is treated as a strictly positive constant
  $M_1 > 0$ independent of $n$. However, Assumptions A1–A4 and B1–B4 place no uniform tightness or
  moment control on $\varepsilon_{1,n}$ across $n$, so $M_1(n)$ can decay to $0$ and violate the
  empirical curvature lower bound.
- **Counterexamples**:
  - `Papers.arxiv_2412_05673.counterexample_thm_postmean_without_uniform_curvature` constructs
    i.i.d. $\mathcal{N}(0, I_{p_n})$ predictors and deterministic triangular errors
    $\varepsilon_{i,n} = e^n$ satisfying `AssumptionA1`–`AssumptionA4` where
    $\|\hat{\beta}_{\mathrm{pm,ridge}} - \beta_{0,n}\| / (\alpha_n \sqrt{p_n / n}) \to \infty$
    in $P_0$-probability.
  - `Papers.arxiv_2412_05673.counterexample_thm_highDim_consistency_without_uniform_curvature`
    constructs i.i.d. $\mathcal{N}(0, I_{p_n})$ predictors and $\varepsilon_{i,n} = e^n$
    satisfying `AssumptionB1`–`AssumptionB4` and eventual `trueSupport ∈ realisticPatterns` where
    $P_0(\Pi_{\mathrm{SS}}(s_0 \mid Y) > 1/2)$ does not converge to $1$.
- **Resolution in Lean**: Both `ridge_posterior_mode_consistency` and
  `spikeSlab_strong_selection_consistency` include the sharp hypothesis
  `ErrorUniformNonDegenerate P₀ ε κ₁` ($\inf_{n \ge 1} \mathbb{E}_0[g_{\kappa_1}(\varepsilon_{1,n})] > 0$).
  This hypothesis holds automatically in two natural regimes proved in `MixingAndSpectral.lean`:
  1. For prefixes `prefixProcess ε₀` of any single stationary error process
     (`errorUniformNonDegenerate_of_prefixProcess`, giving
     `ridge_posterior_mode_consistency_prefixProcess` and
     `spikeSlab_strong_selection_consistency_prefixProcess`).
  2. Under `AssumptionA5` via the uniform first-moment bound $\sup_{n \ge 1} \mathbb{E}_0|\varepsilon_{1,n}| < \infty$
     (`errorUniformNonDegenerate_of_assumptionA5`), so Theorem 2 (`ridge_posterior_consistency`)
     needs no extra hypothesis.

---

### 2. Membership of the true support $s_0$ in `realisticPatterns` under Assumption B1 (Theorem 3)

- **Source location**: Theorem 3 (`paper_arxiv.tex:529, 553–557`).
- **Note**: Theorem 3 restricts the spike-and-slab posterior to `realisticPatterns`, i.e.
  $|s| \le n / (\log \max(n, p_n))^{1+\delta}$, while assuming a fixed nonzero support $s_0$ and
  Assumption B1 ($\alpha_n^{2+\delta} \log p_n = o(n)$ with $\alpha_n \to \infty$). Because
  $\alpha_n$ may diverge much more slowly than $(\log n)^{\delta/(2+\delta)}$, Assumption B1 permits
  $\log p_n \asymp n / \log n$, which drives $n / (\log \max(n, p_n))^{1+\delta} \to 0$ and
  excludes any nonempty true support $s_0$ from the restricted pattern family.
- **Counterexample**:
  `Papers.arxiv_2412_05673.counterexample_thm_highDim_consistency_realistic_cardinality` sets
  $\delta = 1$, $\alpha_n = (\log(n+16))^{1/4}$, $p_n = \lceil \exp(n / \log(n+16)) \rceil + 1$, and
  $\varepsilon_{i,n} \equiv 0$, satisfying `AssumptionB1`–`AssumptionB4` and
  `ErrorUniformNonDegenerate` while $s_0 = \{0\}$ eventually falls outside `realisticPatterns` and
  receives `realisticSpikeSlabProb ... s₀ = 0` identically.
- **Resolution in Lean**: `spikeSlab_strong_selection_consistency` takes `hs₀_real`
  (`∀ᶠ n in atTop, trueSupport ... ∈ realisticPatterns n (p n) δ`), and
  `eventually_mem_realisticPatterns_of_isLittleO` (`spikeSlab_strong_selection_consistency_of_isLittleO`)
  discharges it automatically whenever $(\log p_n)^{1+\delta} = o(n)$ and $s_0$ has bounded support.

---

### 3. Huber loss linear-branch constant (Eq. (2))

- **Source location**: Eq. (2) (`paper_arxiv.tex:170–174`).
- **Note**: The piecewise formula is written as $2\alpha^{-1}|t| - \alpha^2$ for $|t| > \alpha^{-1}$
  and $t^2$ for $|t| \le \alpha^{-1}$. The intended matching constant at $|t| = \alpha^{-1}$ is
  $-\alpha^{-2}$ rather than $-\alpha^2$; with $-\alpha^2$, the function is discontinuous at
  $|t| = \alpha^{-1}$ whenever $\alpha \neq 1$.
- **Witnesses**: `Papers.arxiv_2412_05673.huberLoss_discontinuous_witness` shows the jump at
  $\alpha = 2$, $t = 1/2$, while `Papers.arxiv_2412_05673.continuous_correctedHuberLoss` verifies
  global continuity after replacing $\alpha^2$ by $\alpha^{-2}$.

---

### 4. Quadratic limit factor of pseudo-Huber and SPH losses (Eqs. (4)–(5))

- **Source location**: Eqs. (4)–(5) (`paper_arxiv.tex:193–204`).
- **Note**: The surrounding prose describes the $\alpha \to \infty$ limit of $\ell_{\mathrm{PH},\alpha}(t)$
  and $\ell_{\mathrm{SPH},\alpha}(t)$ as $t^2$ (the unscaled $\ell_2$ loss), whereas both formulas
  converge pointwise to $t^2 / 2$ (consistent with the standard Gaussian limit exponent in Remark S.1
  at `paper_arxiv.tex:825`).
- **Witnesses**: `tendsto_pseudoHuberLoss_atTop`, `tendsto_sphLoss_atTop`,
  `pseudoHuberLoss_limit_ne_sq_witness`, and `sphLoss_limit_ne_sq_witness`.

---

### 5. Supplement Section S.2 MCMC conditional formulas

- **Algorithm 1 Step 3 (Supplement Section S.2, `paper_arxiv.tex:843, 883`)**:
  The joint density at `paper_arxiv.tex:838` carries $(1 + \alpha^2)\lambda_i$ from the prior
  $\lambda_i \mid \alpha \sim \mathrm{GIG}(1 + \alpha^2, \alpha^2, 1)$, but line 843 drops the
  $1 +$ to $\alpha^2\lambda_i$ and Step 3 at line 883 lists
  $\mathrm{GIG}(a = \alpha^2, b = \alpha^2 + (y_i - \mu - x_i^\top\beta)^2/\sigma^2, p = 1/2)$
  instead of $a = 1 + \alpha^2$. `latentScaleCondMeasure` uses $1 + \alpha^2$, verified by
  `latentScaleCondMeasure_density_eq` and contrasted against $a = \alpha^2$ by
  `latentScaleCondMeasure_first_param_witness`.
- **Algorithm 1 Step 2 (Supplement Section S.2, `paper_arxiv.tex:878`)**: Writes
  $V_\lambda = (X^\top \Lambda^{-1} X + Q)$ without the matrix inverse exponent $^{-1}$;
  `ridgeCondPrecision` represents the precision matrix $V_\lambda^{-1} = X^\top \Lambda^{-1} X + Q$.
- **Sherman–Morrison quadratic form difference (`paper_arxiv.tex:978`)**: Writes
  $r_j^\top(\Sigma_1^{-1} - \Sigma_0^{-1})r_j = -\frac{\tau^2}{\sigma^2 + \tau^2 t_j} s_j^2$,
  omitting the factor $\sigma^2$ in the denominator; the exact identity $-\frac{\tau^2}{\sigma^2(\sigma^2 + \tau^2 t_j)} s_j^2$
  is proved in `spikeSlab_quadForm_diff` and witnessed at $n=1$ by
  `spikeSlab_quadForm_diff_factor_witness`.
- **Coordinate log likelihood ratio (`paper_arxiv.tex:988, 1030`)**: Writes
  $\frac{1}{2}\frac{(s_j\tau^2)^2}{\sigma^2(\sigma^2 + \tau^2 t_j)}$ (which gives $\tau^4$ in the
  numerator) instead of $\frac{1}{2}\frac{\tau^2 s_j^2}{\sigma^2(\sigma^2 + \tau^2 t_j)}$.
  `spikeSlabCoordLogLR` and `spikeSlab_gaussianPDF_ratio` use the exact $\tau^2 s_j^2$ numerator,
  with discrepancy witness `spikeSlabCoordLogLR_power_witness`.
- **Algorithm 2 Steps 3–4 (Supplement Section S.2, `paper_arxiv.tex:1043, 1045, 1048`)**:
  Line 1043 writes $\Lambda$ instead of $\Lambda^{-1}$ in $\tilde{b}$, line 1045 writes $\Gamma_j$
  for $\Gamma_1$, and line 1048 cross-references Step 5 of Algorithm 2 instead of Algorithm 1.

---

### 6. Minor typographical notes in Section 3.1 and Supplement Section S.3

- `paper_arxiv.tex:437`: $\ell_\alpha''(x) = \sqrt{1+\alpha^{-2}}(1 + (x/\alpha))^{-3/2}$ omits the
  square on $x/\alpha$ (present in `sphLossSecondDeriv` and at `paper_arxiv.tex:1135`).
- `paper_arxiv.tex:1549, 1965`: States $0 \le \ell_{\mathrm{SPH},\alpha}''(y) \le 1$; the true
  upper bound is $\sqrt{1+\alpha^{-2}}$ (proved in `sphLossSecondDeriv_le` and used in
  `paper_arxiv.tex:1552, 1976`).
- Supplement Section S.3 (`paper_arxiv.tex:1766`, proof of Theorem 2): Writes
  $\exp(n\alpha(Q_\alpha(\beta_0) - Q_\alpha(\hat{\beta}_{\mathrm{pm}})))$ with reversed sign; the
  exact ratio factor is $\exp(n\alpha(Q_\alpha(\hat{\beta}_{\mathrm{pm}}) - Q_\alpha(\beta_0))) \le 1$
  (`ridgePosterior_real_eq_two_ref_integral_ratio`, `ridgePosterior_real_shift_le`).
- `paper_arxiv.tex:2038–2054`: Case II of Theorem 3 omits the matrix inverse on $(\Gamma_n(0))_{ss}$
  when forming the conditional regression projection (written with $(\Gamma_n(0))_{ss}^{-1}$ in Case IV
  at `paper_arxiv.tex:2231–2251`).

---

### 7. Formalization conventions for stationarity (Assumptions A3 and B3) and spike-and-slab weights (Eq. (12))

- **Error stationarity without moment assumptions (`IsFiniteStationary`)**: Assumptions A3 and B3
  describe the error sequence $\{\varepsilon_{i,n}\}_{i=1}^n$ as a "second order stationary
  sequence" while explicitly avoiding any moment assumptions on the error distribution (Section 1
  and Section 3.1). Because second-order stationarity ordinarily presupposes finite second moments,
  the formalization models this condition as strict finite-sample shift stationarity
  (`IsFiniteStationary`), which requires no moments on $\varepsilon_{i,n}$ and ensures that the
  bounded curvature transforms $g_{\kappa_1}(\varepsilon_{i,n})$ have shift-invariant expectations,
  variances, and lag covariances.
- **Spike-and-slab pattern weight normalization (Eq. (12))**: In `spikeSlabPatternWeight`, the
  formalization follows the paper's displayed posterior weight formula in Eq. (12) verbatim,
  $\left(\frac{q\tau}{(1-q)\sqrt{2\pi}}\right)^{|s|} \int \exp(-n\alpha Q_\alpha(\beta_s))\,d\beta_s$,
  where $n\alpha Q_\alpha(\beta_s) = n H_\alpha(\beta_s) + \tau^2 \|\beta_s\|^2$ carries $\tau^2$
  rather than $\tau^2/2$ in the quadratic penalty (matching Eq. (9)). This introduces a benign
  constant factor of $\sqrt{2}$ per active coordinate relative to a normalized $\mathcal{N}(0, (2\tau^2)^{-1})$
  slab prior, which is absorbed into the asymptotic rate and has no effect on Theorem 3.

## Source & Attribution

- **Title**: *A generalized Bayesian approach for high-dimensional robust regression with serially correlated errors and predictors*
- **Author(s)**: Saptarshi Chakraborty, Kshitij Khare, George Michailidis
- **Copyright**: Copyright © 2025 Saptarshi Chakraborty, Kshitij Khare, George Michailidis (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2412.05673 (`arXiv:2412.05673v3`); arXiv stat.ME (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Scope**: Formalizes all mathematical definitions, scale-mixture representations, MCMC
  full-conditional identities, and asymptotic consistency theorems in
  `paper_arxiv.tex` (`arXiv:2412.05673v3`), together with
  counterexamples and witness theorems documenting the statement discrepancies in
  [Formalization Notes](#formalization-notes). Sections 4–6 and Supplement Sections S.2.3–S.2.4 and S.4 contain
  synthetic Monte Carlo simulations, empirical US GDP forecasting evaluations, illustrative
  tables/plots, and concluding remarks.
- **Regularity clarifications (`## Formalization Notes`)**: Under general triangular error arrays $\{\varepsilon_{i,n}\}_{i=1}^n$, Theorems 1 and 3 require uniform curvature non-degeneracy (`ErrorUniformNonDegenerate`), and Theorem 3 requires eventual membership of the true support $s_0$ in `realisticPatterns`; both hypotheses are explicitly tracked, proved necessary by counterexamples, and discharged automatically for stationary single-process errors, under Assumption A5 (used in Theorem 2), or under $(\log p_n)^{1+\delta} = o(n)$. See [Formalization Notes](#formalization-notes) for details and verified witness theorems.

## Module Overview

All declarations live in `namespace Papers.arxiv_2412_05673` and are exported via `Papers/arxiv_2412_05673.lean`:

| Module | Contents |
|:--- |:--- |
| `Defs.lean` | Huber, pseudo-Huber, and SPH losses and derivatives; `sphJointNormConst`, `sphNormConst`, `sphErrorPDFReal`, `sphErrorMeasure`; `ridgeObjective`, `ridgePosteriorMode`, `ridgePosterior`; sparsity support maps and `realisticSpikeSlabProb` / `realisticSpikeSlabPosterior`; MCMC conditionals. |
| `Assumptions.lean` | `stackPredictors`, `blockToeplitzCov`, `linearModelResponse`, `sphCurvatureExpectation`, `IsFiniteStationary`, `AssumptionA1`–`AssumptionA5`, `ErrorUniformNonDegenerate`, `AssumptionB1`–`AssumptionB4`, `embedTrueCoeffs`, `prefixProcess`. |
| `ScaleMixture.lean` | $\alpha \to 0^+$ and $\alpha \to \infty$ loss limits; Proposition 1; Remark S.1; Supplement Section S.2 $\alpha^2$-conditional marginalization and rank-one Sherman–Morrison identities. |
| `ObjectiveConvexity.lean` | SPH loss derivatives, convexity, strict convexity of `ridgeObjective` and `restrictedRidgeObjective`, mode optimality, sphere-barrier lemmas, second-order Taylor bounds, and posterior integral-ratio APIs. |
| `MixingAndSpectral.lean` | Properties of `sphCurvatureExpectation`, automatic `ErrorUniformNonDegenerate` bridges (`prefixProcess` and `AssumptionA5`), `AssumptionB3 → AssumptionA3`, Chebyshev curvature concentration, and spectral bounds on `blockToeplitzCov` and `projTimeCov`. |
| `ScoreAndCovariance.lean` | Subvector and full-space score concentration, row-norm concentration, and empirical covariance `empCov` concentration. |
| `CurvatureConcentration.lean` | Uniform curvature concentration (full-space and sparse subvectors), scaled curvature lower bounds, and uniform $L^1$ design lower bound. |
| `SpikeSlabLowerBound.lean` | Deterministic weight-ratio upper bounds for `spikeSlabPatternWeight` across super-sets, subsets, and non-nested patterns, plus Hamming-disagreement sum bounds. |
| `RidgeConsistency.lean` | Theorem 1 and Theorem 2 with `prefixProcess` and `AssumptionA5` variants. |
| `SpikeSlabConsistency.lean` | Theorem 3 with `eventually_mem_realisticPatterns_of_isLittleO` and `prefixProcess` variants. |
| `GaussianProcesses.lean` | Shared infinite Gaussian product spaces, growth sequences (`pLog`, `alphaLog`), and triangular-array setup lemmas. |
| `NonVacuity.lean` | Joint non-vacuity witness (`joint_nonvacuity_witness`) with MA(1) Gaussian predictors and 1-dependent, non-independent MA(1) errors satisfying A1–A5, `ErrorUniformNonDegenerate`, and B1–B4 simultaneously. |
| `Counterexamples.lean` | Genuine-carrier counterexamples for Theorem 1 (`ErrorUniformNonDegenerate`) and Theorem 3 (`realisticPatterns` cardinality), plus formula/prose discrepancy witnesses (Eq. (2), Eqs. (4)–(5), Supplement Section S.2). |
| `SpikeSlabCounterexamples.lean` | Genuine-carrier counterexample for Theorem 3 without `ErrorUniformNonDegenerate`. |

## Source-to-Lean Correspondence

| Paper Reference (`paper_arxiv.tex`) | Lean Declaration(s) |
|:--- |:--- |
| Eq. (2) (Huber loss), Eq. (4) (pseudo-Huber loss), Eq. (5) (SPH loss) | `huberLoss`, `pseudoHuberLoss`, `sphLoss`, `tendsto_sphLoss_nhdsGT_zero`, `tendsto_pseudoHuberLoss_nhdsGT_zero`, `tendsto_sphLoss_atTop` |
| Proposition 1 | `gigMeasure_inv_eq`, `inv_gig_eq_inverseGaussian`, `sph_scale_mixture_marginal_pdf`, `sphErrorMeasure_eq_withDensity`, `isProbabilityMeasure_sphErrorMeasure`, `integral_sphErrorPDFReal` |
| Remark S.1 (Supplement Section S.1) | `tendsto_sphNormConst_nhdsGT_zero`, `tendsto_sphErrorPDFReal_nhdsGT_zero`, `tendsto_sphNormConst_atTop`, `tendsto_sphErrorPDFReal_atTop` |
| Supplement Section S.2 (Algorithm 1, conditional posterior of $\alpha^2$, Algorithm 2) | `ridgeCondPrecision`, `latentScaleCondMeasure`, `latentScaleCondMeasure_density_eq`, `alphaSqCondKernel`, `integral_prod_gaussian_gig_eq_alphaSqCondKernel`, `spikeSlab_det_ratio`, `spikeSlab_quadForm_diff`, `spikeSlab_gaussianPDF_ratio`, `spikeSlabInclusionProb_mem_Ioo`, `spikeSlabCoordVar_pos_and_eq_inv_prec` |
| Theorem 1 | `ridge_posterior_mode_consistency`, `ridge_posterior_mode_consistency_prefixProcess`, `ridge_posterior_mode_consistency_of_assumptionA5` |
| Theorem 2 | `ridge_posterior_consistency` |
| Theorem 3 | `spikeSlab_strong_selection_consistency`, `spikeSlab_strong_selection_consistency_tendsto_one`, `spikeSlab_strong_selection_consistency_posterior`, `spikeSlab_strong_selection_consistency_of_isLittleO`, `spikeSlab_strong_selection_consistency_prefixProcess`, `eventually_mem_realisticPatterns_of_isLittleO` |
