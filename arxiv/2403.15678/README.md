# Conservative Surrogate Models for Optimization with the Active Subspace Method (`arXiv:2403.15678v1`)

Lean 4 formalization of the mathematical theory, conservative calibration algorithms, and analytical
benchmark models of Philippe-André Luneau, *Conservative Surrogate Models for Optimization with the
Active Subspace Method* (`arXiv:2403.15678v1`), verified under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`) inside `namespace Papers.arxiv_2403_15678`.

## Formalization Notes

The notes below record one statement discrepancy encountered while formalizing Philippe-André Luneau,
*Conservative Surrogate Models for Optimization with the Active Subspace Method*,
`arXiv:2403.15678v1` (`draft.tex`).

### 1. Theorem 3.1 (`draft.tex:272-294` of `arXiv:2403.15678v1`): Bias-Gain Norm Factor in the Biased GPR $L^2(\mu_\rho)$ Error Bound

#### Compiled source statement and proof step

In Section 3.1 (`draft.tex:272-294` of `arXiv:2403.15678v1`), Theorem 3.1
states that under the assumptions of Theorem 2.1 (`draft.tex:195-207`,
which assumes the unbiased GPR mean-squared error bound
$\|f_{\mathrm{MC}} - f_{\mathrm{GPR}}\|_{2,\rho} \le C_2 \delta_2$), the $L^2(\mu_\rho)$ error of
the constant-bias GPR surrogate $f_{\mathrm{GPR}}^{(\beta)}$ satisfies

$$\|f - f_{\mathrm{GPR}}^{(\beta)}\|_{2,\rho} \le C_1\left(1 + \frac{1}{\sqrt{N}}\right)\left(\delta_1\sqrt{\sum_{i=1}^d \lambda_i} + \sqrt{\sum_{i=d+1}^D \lambda_i}\right) + C_2 \delta_2 + \beta.$$

In the proof (`draft.tex:287-293`), the triangle inequality is applied with
$\|f_{\mathrm{MC}}^{(\beta)} - f_{\mathrm{GPR}}^{(\beta)}\|_{2,\rho} \le C_2 \delta_2$.

#### Note

For the zero-prior-mean GPR predictor (`draft.tex:225`) shifted according to
the biased predictive mean equation (`draft.tex:268-270`), shifting the training vector by
$f_{\mathrm{tr}}^{(\beta)} = f_{\mathrm{tr}} + \beta\mathbf{1}$ shifts the predictive mean by

$$\mu^{(\beta)}(y) - \mu(y) = \beta\,V(y), \qquad V(y) := k(y, y_{\mathrm{tr}})\bigl(k(y_{\mathrm{tr}}, y_{\mathrm{tr}}) + \sigma^2 I\bigr)^{-1}\mathbf{1}$$

(`ActiveSubspace.biasedGprMean_eq_add_mul_gprBiasGain`), rather than by the constant $\beta$.
Consequently:

1. Pointwise, $(f_{\mathrm{MC}}(y) + \beta) - \mu^{(\beta)}(y) = (f_{\mathrm{MC}}(y) - \mu(y)) + \beta(1 - V(y))$,
   which differs from $f_{\mathrm{MC}}(y) - \mu(y)$ whenever $V(y) \ne 1$, so the unbiased MSE
   assumption $\|f_{\mathrm{MC}} - f_{\mathrm{GPR}}\|_{2,\rho} \le C_2\delta_2$ of Theorem 2.1 does
   not by itself imply $\|f_{\mathrm{MC}}^{(\beta)} - f_{\mathrm{GPR}}^{(\beta)}\|_{2,\rho} \le C_2\delta_2$.
2. Directly decomposing $f - f_{\mathrm{GPR}}^{(\beta)} = (f - f_{\mathrm{GPR}}) - \beta(V \circ \widehat{W}_1^\top)$
   under the exact assumptions of Theorem 2.1 yields a bias contribution proportional to
   $\beta \|V \circ \widehat{W}_1^\top\|_{2,\rho}$, where $\|V \circ \widehat{W}_1^\top\|_{2,\rho}$
   can strictly exceed $1$ for $s \ge 2$ training points even when Assumption 2.1
   (nonnegativity of precision row sums) holds.

#### Compiling counterexample on genuine carriers (`BiasGainNorm.lean`)

`Papers.arxiv_2403_15678.ActiveSubspace.exists_counterexample_biasedGpr_errbound_without_gain_norm`
(`Papers/arxiv-2403.15678/BiasGainNorm.lean`) instantiates the paper's domain $X = [-1, 1]^2$
($D = 2$, $d = 1$, $N = 1$, $s = 2$) with uniform probability density $\rho$ on $X$, exact
orthogonal eigenbasis $W = I_2$ ($\delta_1 = 0$), smooth convex function
$f(x_1, x_2) = x_1^2 + \frac{1}{4}x_2^2$ (with exact gradient covariance eigenvalues
$\lambda_1 = 4/3$ and $\lambda_2 = 1/12$), squared-exponential kernel parameter
$\theta = \log(4/3) > 0$, and distinct training inputs $y_{\mathrm{tr}} = (-1, 1)$. It proves under
standard Lean axioms that:

- all standing hypotheses of Theorem 2.1 and Assumption 2.1 (`ActiveSubspace.HasNonnegPrecisionRowSums`)
  hold simultaneously for both noiseless ($\sigma = 0$) and noisy ($\sigma = 1/16$) GPR surrogates;
- the $L^2(\mu_\rho)$ norm of the GPR bias gain satisfies
  $\|V \circ W_1^\top\|_{2,\rho} \ge \frac{512}{507} > 1$ whenever $\sigma^2 \le \frac{1}{256}$; and
- for any constants $C_1, \delta_1, C_2, \delta_2 \ge 0$ satisfying the unbiased GPR MSE bound of
  Theorem 2.1 at $\sigma \in \{0, 1/16\}$, there exists $\beta > 0$ such that for both
  $\sigma = 0$ and $\sigma = 1/16$,
  $$\mathrm{RMSE}_\rho\bigl(f - f_{\mathrm{GPR}}^{(\beta)}\bigr) > C_1\left(1 + \frac{1}{\sqrt{N}}\right)\left(\delta_1\sqrt{\lambda_1} + \sqrt{\lambda_2}\right) + C_2\delta_2 + \beta.$$

#### Amended statements (`ErrorBounds.lean` and `BiasGainNorm.lean`)

1. **Sharp gain-weighted bound under the exact assumptions of Theorem 2.1**:
   `Papers.arxiv_2403_15678.ActiveSubspace.rmseRho_sub_biasedGpr_le` (together with its
   deterministic counterpart `ActiveSubspace.normL2Rho_sub_biasedGpr_le`) proves under the
   unmodified hypotheses of Theorem 2.1 that for all $\beta \ge 0$,
   $$\mathrm{RMSE}_\rho\bigl(f - f_{\mathrm{GPR}}^{(\beta)}\bigr) \le C_1\left(1 + \frac{1}{\sqrt{N}}\right)\left(\delta_1\sqrt{\sum_{i=1}^d \lambda_i} + \sqrt{\sum_{i=d+1}^D \lambda_i}\right) + C_2\delta_2 + \beta\,\|V \circ \widehat{W}_1^\top\|_{2,\rho},$$
   preserving the paper's qualitative conclusion (`draft.tex:296`) that the approximation error
   grows at most linearly in $\beta$.
2. **Unscaled $+\,\beta$ corollaries when $\|V \circ \widehat{W}_1^\top\|_{2,\rho} \le 1$ or under biased-data MSE**:
   - `ActiveSubspace.rmseRho_sub_biasedGpr_le_of_gain_le_one` recovers the unscaled $+\,\beta$
     bound whenever $\|V \circ \widehat{W}_1^\top\|_{2,\rho} \le 1$, and
     `ActiveSubspace.normL2Rho_gprBiasGain_fin_one_le_one` proves this unit-gain condition
     unconditionally for $s = 1$ training point with any squared-exponential kernel ($\theta \ge 0$)
     and any probability density $\rho$.
   - `ActiveSubspace.rmseRho_sub_biasedGpr_le_of_biased_mse` recovers the unscaled $+\,\beta$ bound
     following the proof's decomposition when the GPR regression bound
     $\mathrm{RMSE}_\rho(f_{\mathrm{MC}}^{(\beta)} - f_{\mathrm{GPR}}^{(\beta)}) \le C_2\delta_2$
     holds directly on the shifted data (e.g., ordinary kriging with constant trend where
     $V(y) \equiv 1$).

## Source & Attribution

- **Title**: *Conservative Surrogate Models for Optimization with the Active Subspace Method*
- **Author(s)**: Philippe-André Luneau
- **Copyright**: Copyright © 2024 Philippe-André Luneau (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2403.15678 (`arXiv:2403.15678v1`); DOI: https://doi.org/10.1080/0305215X.2025.2453542; arXiv math.NA (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Formalized version**: `arXiv:2403.15678v1` (`draft.tex`).
- **Mathematical scope**:
  - **Sections 1–3 (Theory and Algorithms)**: Every optimization problem formulation, active-subspace operator, conditional density and expectation identity, Gaussian process regression (GPR) predictor, precision row-sum assumption (Assumption 2.1), error bound (Theorem 2.1 and repaired Theorem 3.1), conservativeness probability regularity result (Theorem 3.2), expectation threshold (Theorem 3.3), Chernoff concentration bound (Theorem 3.4 and centered Chernoff criterion), nonparametric bootstrap positivity estimator, sample-reuse margin scheme, and bisection calibration algorithm (CASM and sample-reused CASM) in `draft.tex` is formalized and proved under standard Lean axioms.
  - **Section 4 (Analytical Benchmarks vs. External Solver Runs)**: All mathematical definitions and analytical properties of the Section 4.1 synthetic 2D quadratic constraint $G(x) = (x_1 + 2x_2)^2 + x_1 - x_2 - 3$ on $[-1, 1]^2$, the Section 4.2 unfeasibility ratio, and the Section 4.3 Céa–Malanowski two-material variational diffusion PDE on $H_0^1(\Omega)$ and constrained volume minimization problem (instantiated on $(-1, 1)^2$ with $k_1 = 2$, $k_2 = 1$, and $f(x, y) = 56(1 - |x| - |y|)^6$) are formalized under standard Lean axioms. Empirical floating-point numbers produced by external Python libraries (ATHENA, GPy, NLopt/MMA) in Tables 1–2 and plotted meshes (`D = 512` second-order Lagrange triangular elements) are numerical experiment outputs and are not re-executed in Lean.
- **Source statement note (`## Formalization Notes`)**: In Theorem 3.1 (`draft.tex:272-294`), shifting training data by $\beta\mathbf{1}$ shifts the zero-prior-mean GPR predictor by $\beta V(y)$ where $V(y) = k(y, y_{\mathrm{tr}})(k(y_{\mathrm{tr}}, y_{\mathrm{tr}}) + \sigma^2 I)^{-1}\mathbf{1}$, yielding $+\,\beta\|V \circ \widehat{W}_1^\top\|_{2,\rho}$ under the unbiased GPR MSE hypothesis of Theorem 2.1 (`ActiveSubspace.rmseRho_sub_biasedGpr_le`). See `## Formalization Notes` for the $[-1, 1]^2$ counterexample (`ActiveSubspace.exists_counterexample_biasedGpr_errbound_without_gain_norm`) and the unit-gain ($s = 1$) and biased-MSE corollaries.

## Module Structure & Section Mapping

All declarations reside inside `namespace Papers.arxiv_2403_15678` (organized into sub-namespaces `Optimization`, `ActiveSubspace`, `Chernoff`, `Bisection`, and `ThermalDesign`) and are re-exported by [`Papers/arxiv-2403.15678.lean`](Papers/arxiv_2403_15678/):

| Module | Paper Section(s) | Mathematical Content & Key Declarations |
|:--- |:--- |:--- |
| [`Defs.lean`](Papers/arxiv_2403_15678/Defs.lean) | Sec. 1, 2.1 (NLP & ASM approximation) | Feasible sets (`Optimization.feasibleSet`), constrained minimizers (`Optimization.IsConstrainedMinimizer`), conservative surrogates (`Optimization.IsConservativeSurrogate`, `Optimization.feasibleSet_subset_of_isConservativeSurrogate`), $\rho$-weighted measure and $L^2(\mu_\rho)$ seminorm (`ActiveSubspace.rhoMeasure`, `ActiveSubspace.normL2Rho`), gradient covariance matrices $\Sigma_f$ and $C$ (`ActiveSubspace.gradCovMatrix`, `ActiveSubspace.mcGradCovMatrix`), orthogonal block split $W = [W_1, W_2]$ and volume-preserving isometry (`ActiveSubspace.reconstructEquiv`), conditional densities, conditional expectation $f_{\mathrm{AS}}$ (`ActiveSubspace.activeSubspaceFun`), law of total expectation (`ActiveSubspace.integral_activeSubspaceFun_mul_marginal`), and conditional MC estimator $f_{\mathrm{MC}}$ (`ActiveSubspace.mcEstimator`). |
| [`GaussianProcess.lean`](Papers/arxiv_2403_15678/GaussianProcess.lean) | Sec. 2.1, 2.2, 3.1, 4.2 (GPR, Assumption 2.1, Pullback) | Squared-exponential kernel (`ActiveSubspace.squaredExpKernel`), noisy GPR precision (`ActiveSubspace.ngprPrecision`), predictive mean and variance (`ActiveSubspace.gprMean`, `ActiveSubspace.gprPredVar`, bridged to `ProbabilityTheory.simpleKrigingMean` and `ProbabilityTheory.simpleKrigingVar`), Assumption 2.1 (`ActiveSubspace.HasNonnegPrecisionRowSums`, proved unconditionally for $s = 1, 2$ and disproved in general for $s = 3$), biased GPR mean and gain (`ActiveSubspace.biasedGprMean`, `ActiveSubspace.gprBiasGain`), signed margin $S^{(\beta)}$ and $\psi(\beta)$ (`ActiveSubspace.signedMargin`, `ActiveSubspace.conservativenessProb`), minimum-norm pullback (`ActiveSubspace.pullbackCompat`, `ActiveSubspace.existsUnique_minNorm_pullback`), and unfeasibility ratio (`ActiveSubspace.unfeasibilityRatio`, `ActiveSubspace.unfeasibilityRatio_le`). |
| [`PoincareSlice.lean`](Papers/arxiv_2403_15678/PoincareSlice.lean) | Sec. 2.1 (Theorem 2.1 foundation) | Uniform conditional probability on bounded measurable sets (`ActiveSubspace.isProbabilityMeasure_cond_volume`), affine-isometric slice convexity and diameter preservation (`ActiveSubspace.convex_slice_and_diam_le`), and convex-domain Poincaré variance inequality (`ActiveSubspace.variance_uniformOn_convex_le_sharp`, `ActiveSubspace.variance_uniformOn_convex_le`). |
| [`SubspaceError.lean`](Papers/arxiv_2403_15678/SubspaceError.lean) | Sec. 2.1 (ASM & Theorem 2.1) | Subspace perturbation trace and square-root bounds (`ActiveSubspace.subspacePerturb_trace_le`, `ActiveSubspace.sqrt_subspacePerturb_trace_le`), slice gradient dual-norm trace identity (`ActiveSubspace.integral_norm_fderiv_reconstruct_slice_sq_eq_trace`), conditional inactive measure (`ActiveSubspace.condInactiveMeasure`), $1/N$ conditional MC variance identity (`ActiveSubspace.integral_sq_mcEstimator_sub_activeSubspaceFun`), and randomized RMSE (`ActiveSubspace.rmseRho`). |
| [`ErrorBounds.lean`](Papers/arxiv_2403_15678/ErrorBounds.lean) | Sec. 2.1, 3.1 (Theorems 2.1, 3.1) | Theorem 2.1 active-subspace and composite ASM–MC–GPR $L^2(\mu_\rho)$ error bounds (`ActiveSubspace.normL2Rho_sub_activeSubspaceFun_le`, `ActiveSubspace.rmseRho_sub_gpr_le`, `ActiveSubspace.exists_normL2Rho_sub_gpr_le`) and Theorem 3.1 gain-weighted, unit-gain, and biased-MSE error bounds (`ActiveSubspace.rmseRho_sub_biasedGpr_le`, `ActiveSubspace.rmseRho_sub_biasedGpr_le_of_gain_le_one`, `ActiveSubspace.rmseRho_sub_biasedGpr_le_of_biased_mse`). |
| [`BiasGainNorm.lean`](Papers/arxiv_2403_15678/BiasGainNorm.lean) | Sec. 3.1 (Theorem 3.1) | Single-point unit-gain bound (`ActiveSubspace.normL2Rho_gprBiasGain_fin_one_le_one`) and two-point $[-1, 1]^2$ supercritical-gain counterexample (`ActiveSubspace.exists_counterexample_biasedGpr_errbound_without_gain_norm`, showing $\|V \circ W_1^\top\|_{2,\rho} \ge 512/507 > 1$ for $\sigma \in \{0, 1/16\}$). |
| [`Bisection.lean`](Papers/arxiv_2403_15678/Bisection.lean) | Sec. 3.2, 3.3 (CASM Bisection Algorithms) | Bisection bracket state and CASM recurrences (`Bisection.BisectionState`, `Bisection.bisectionIter`, `Bisection.casmTailIter`, `Bisection.casmTailIter_eq_bisectionIter`), $2^{-n}$ bracket halving (`Bisection.bisectionIter_upper_sub_lower`), monotone-continuous greatest-root convergence (`Bisection.isGreatest_and_tendsto_bisectionIter_of_monotoneOn_continuousOn`), unsaturated strict-monotone uniqueness (`Bisection.existsUnique_tendsto_bisectionIter_of_strictMonoOn_Ioo`), and finite-step $\delta$-stopping (`Bisection.exists_nat_abs_g_bisectionMid_sub_le`). |
| [`ChernoffBootstrap.lean`](Papers/arxiv_2403_15678/ChernoffBootstrap.lean) | Sec. 3.2–3.4 (Theorem 3.4, Chernoff & Bootstrap) | Moment-generating-function Chernoff tail bounds (`Chernoff.measureReal_gt_le_chernoffBoundReal`, `Chernoff.measureReal_gt_le_sInf_mgf_Ioi`), centered population and empirical criteria $\chi(\varepsilon)$ (`Chernoff.centeredChernoffPop`, `Chernoff.centeredChernoffEmp`, `Chernoff.one_sub_centeredChernoffPop_integral_le_measureReal_pos`, `Chernoff.tendsto_one_sub_centeredChernoffEmp_atTop`), and bootstrap positivity estimators (`Chernoff.empiricalPosProb`, `Chernoff.bootstrapPosProb`, `Chernoff.integral_bootstrapPosProb_pi_bootstrapSampleLaw`). |
| [`ConservativeCalibration.lean`](Papers/arxiv_2403_15678/ConservativeCalibration.lean) | Sec. 3.1, 3.2 (Theorems 3.2, 3.3) | Strict positivity and lower bounds for $V(y)$ under Assumption 2.1 (`ActiveSubspace.gprBiasGain_squaredExpKernel_pos`), Theorem 3.2 monotonicity, large-bias saturation, and slice/joint-density continuity of $\psi(\beta)$ (`ActiveSubspace.conservativenessProb_mono`, `ActiveSubspace.isConservativeSurrogate_and_conservativenessProb_eq_one_of_large_bias`, `ActiveSubspace.continuous_conservativenessProb_of_slice_zero`, `ActiveSubspace.conservativenessProb_eq_iterated_integral_and_continuous_of_jointDensity`), and Theorem 3.3 active-subspace expectation identity and linear bias threshold (`ActiveSubspace.integral_signedMargin_eq_activeSubspace`, `ActiveSubspace.exists_linear_bias_integral_signedMargin_ge`). |
| [`SyntheticBenchmark.lean`](Papers/arxiv_2403_15678/SyntheticBenchmark.lean) | Sec. 3.2–3.4, 4.1 | Population Chernoff conservativeness bridge (`ActiveSubspace.one_sub_centeredChernoffPop_signedMargin_le_conservativenessProb`), reused-sample margin shifts (`ActiveSubspace.reusedMarginSample`), bisection convergence for $\psi(\beta)$ (`ActiveSubspace.existsUnique_tendsto_bisectionIter_conservativenessProb`), and Section 4.1 2D quadratic benchmark $G(x) = (x_1 + 2x_2)^2 + x_1 - x_2 - 3$ on $[-1, 1]^2$ with exact covariance $\frac{1}{3}\bigl[\begin{smallmatrix}23 & 37\\37 & 83\end{smallmatrix}\bigr]$, eigenvalues $(53 \pm \sqrt{2269})/3$, slice cardinality $\le 2$, and full CASM instantiation (`ActiveSubspace.luneauSynConstraint_casm_full_instantiation`). |
| [`VariationalDiffusion.lean`](Papers/arxiv_2403_15678/VariationalDiffusion.lean) | Sec. 4.3 (Variational Diffusion PDE) | Two-material conductivity (`ThermalDesign.twoMaterialConductivity`, `ThermalDesign.twoMaterialMatrix`), finite-element design fields and material volume (`ThermalDesign.feDesignField`, `ThermalDesign.materialVolume`), variational diffusion on `TauCeti.W1p0 volume Omega 2` (`ThermalDesign.isWeakSolutionDirichlet_twoMaterialMatrix_iff`), Poincaré–Lax–Milgram coercivity and unique solvability (`ThermalDesign.existsUnique_twoMaterialWeakSol`), thermal compliance and Céa–Malanowski monotonicity (`ThermalDesign.thermalCompliance`, `ThermalDesign.thermalCompliance_anti`), and Galerkin FE subspace specialization (`ThermalDesign.thermalComplianceFE_anti`). |
| [`ThermalDesign.lean`](Papers/arxiv_2403_15678/ThermalDesign.lean) | Sec. 4.3 (Volume Minimization) | $L^\infty$-Lipschitz continuity of compliance (`ThermalDesign.exists_lipschitz_thermalCompliance`), continuity of `ThermalDesign.thermalConstraint`, global constrained volume minimizers on $[0, 1]^D$ (`ThermalDesign.exists_isConstrainedMinimizer_thermalDesign`), conservative CASM pullback satisfaction (`ThermalDesign.thermalCompliance_le_of_pullbackCompat_eq_zero`), and 2D benchmark on $(-1, 1)^2$ with $f(x, y) = 56(1 - |x| - |y|)^6$ and strict compliance positivity $0 < E(\theta)$ (`ThermalDesign.luneauThermalCompliance_pos`, `ThermalDesign.exists_luneauConstrainedMinimizer`). |
