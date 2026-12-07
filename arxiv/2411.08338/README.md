# Quantifying uncertainty in the numerical integration of evolution equations based on Bayesian isotonic regression

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

The notes below record mathematical discrepancies found in the compiled TeX source `Bayes_v1.tex` (`arXiv:2411.08338v1`) together with the corresponding Lean counterexamples and amended formulations in `namespace Papers.arxiv_2411_08338`.

1. **Joint residual likelihood printed as a sum instead of a product (`Bayes_v1.tex`, Subsection 2.1, lines 240–245, `arXiv:2411.08338v1`)**
   - **Printed formula**: The unnumbered display immediately after `(2)` writes
     `p(r; Σ) = ∑_{i=1}^N ((2π)^p det Σ_i)^{-1/2} exp(-½ r_i^T Σ_i^{-1} r_i)`
     (with a sum symbol and uppercase `N` rather than lowercase `n`).
   - **Counterexample and formalization**: Under independence across time steps `i = 1, ..., n` (`hasLaw_pi_obsResidual`), the joint Lebesgue density is the product `jointResidualLikelihood` (`pi_multivariateGaussian_eq_withDensity_jointResidualLikelihood`, integrating to `1` in `integral_jointResidualLikelihood_eq_one`). For `n = 2` and positive-definite diagonal covariances satisfying `Γ ≤ Σ_0 ≤ Σ_1` (`n = 2`, `p = 1`, `Γ = diag(1/2)`, `V_i = diag(1/2)`), the literal sum `displayedSumResidualFormula` differs strictly from `jointResidualLikelihood` at `r = 0` and fails to be Lebesgue integrable (`not_integrable_displayedSumResidualFormula_fin_two`, `displayedSumResidualFormula_ne_jointResidualLikelihood` in `ObservationModel.lean`).

2. **Gaussian likelihood factor printed with `σ_i` instead of `σ_i^2` inside the square root (`Bayes_v1.tex`, Subsection 2.3, line 370, `arXiv:2411.08338v1`)**
   - **Printed formula**: The explicit unnormalized posterior display writes
     `∏_{i=1}^n (2π σ_i)^{-1/2} exp(-r_i^2 / (2 σ_i^2))`
     instead of `(2π σ_i^2)^{-1/2} exp(-r_i^2 / (2 σ_i^2))`.
   - **Counterexample and formalization**: On genuine monotone-cone parameters (`n = 1`, `γ^2 = 1`, `σ_1 = 2`, `σ_1' = 1`, `r_1 = 0`), the factor `displayedSqrtSigmaFactor` neither matches the true centered Gaussian density `gaussianPDFReal 0 (σ_1^2).toNNReal 0` nor preserves a parameter-independent proportionality ratio across `σ_1 ∈ {1, 2}` (`displayedSqrtSigmaLikelihood_ne_gaussianPDFReal` in `ShrinkagePrior.lean`). The corrected likelihood `univariateResidualLikelihood` gives the exact factorization `exactJointPosteriorKernel_eq_const_mul_repairedDisplay`.

3. **Small-`b` Gamma limit parameters of `GIG(a, b, p)` (`Bayes_v1.tex`, Subsection 2.3.1, Remark 4 line 408 and Footnote 2 line 409, `arXiv:2411.08338v1`)**
   - **Printed formula**: Under the paper's shape–rate Gamma convention `Ga(x | α, β) ∝ x^{α-1} exp(-β x)` (line 343) and GIG density `GIG(x | a, b, p) ∝ x^{p-1} exp(-(a x + b / x)/2)` (line 399), Remark 4 (line 408) writes the small-`b` limit as `Ga(a, p)` (swapped shape and rate and missing factor `1/2`), while Footnote 2 (line 409) writes `Ga(p, a)` (missing factor `1/2`).
   - **Counterexample and formalization**: As `b → 0^+` with `p > 0` and `a > 0`, `gigPDFReal p a b x` converges pointwise and in `L^1` to `gammaPDFReal p (a / 2) x`, i.e. `Ga(p, a / 2)` (`tendsto_gigPDFReal_small_b_gammaPDFReal`, `tendsto_L1_gigPDFReal_small_b_gammaPDFReal` in `ShrinkagePrior.lean`). At `p = 1/2`, `a = 2`, `x = 1`, the limit `gammaPDFReal (1/2) 1 1` is strictly distinct from both `gammaPDFReal 2 (1/2) 1` and `gammaPDFReal (1/2) 2 1` (`gig_small_b_limit_ne_displayed_gamma`), whereas the Footnote 2 independent Metropolis–Hastings kernel with `Ga(p, a)` proposal remains reversible and stationary for `GIG(a, b, p)` (`isReversible_gigIndepMHKernel`, `invariant_gigIndepMHKernel`).

4. **Claimed prior-only uniformity of the component indicator conditional `s_i` (`Bayes_v1.tex`, Subsection 2.3.2, lines 520–521, `arXiv:2411.08338v1`)**
   - **Printed claim**: The text states that "the latent parameters `s` are independent of other parameters" and "`s_i` can be sampled using the uniform distribution with the probability mass (7)" (`w_k`).
   - **Counterexample and formalization**: In the data-augmented joint model (`augmentedMixturePosteriorKernel`), `s` and `η` are dependent whenever conditioned on the transformed residuals `z`; the true full conditional probability mass is `componentPosteriorProb η z i k ∝ w_k ϕ(z_i - ∑_{l ≤ i} η_l; m_k, v_k^2)` (`conditionalPosterior_componentIndicator` in `MixtureGibbs.lean`). At `n = 1`, `η_0 = 0`, `z_0 = m_4 = 0.02266`, `k = 0`, `componentPosteriorProb` differs strictly from both `w_0 = 0.00609` and the uniform mass `1 / 10` (`componentPosteriorProb_ne_prior_and_uniform`).

5. **Posterior mean numerator typo for `η_1` (`Bayes_v1.tex`, Subsection 2.3.2, line 535, `arXiv:2411.08338v1`)**
   - **Printed formula**: `μ_1 = (τ_1 μ̃_1 + μ̃_1^2 log γ^2) / (w̃_1^2 + τ_1)`, writing `μ̃_1^2 log γ^2` in place of `w̃_1^2 log γ^2`.
   - **Counterexample and formalization**: Combining the truncated-normal prior `N_{≥ log γ^2}(log γ^2, τ_1)` with the mixture normal likelihood `N(μ̃_1, w̃_1^2)` yields `etaZeroPostMean = (τ_0 μ̃_1 + w̃_1^2 log γ^2) / (w̃_1^2 + τ_0)` (`conditionalPosterior_eta_zero` in `MixtureGibbs.lean`). At `n = 1`, `γ^2 = exp 1`, `s_0 = 0`, `z_0 = m_1 = 1.92677`, `τ_0 = 1`, one has `μ̃_1 = 0` and `w̃_1^2 = 0.11265 > 0`, so `etaZeroPostMean` differs strictly from `displayedEtaZeroPostMean` (`etaZeroPostMean_ne_displayed`).

6. **Posterior variance numerator typo for `η_j` (`j ≥ 2`) (`Bayes_v1.tex`, Subsection 2.3.2, line 562, `arXiv:2411.08338v1`)**
   - **Printed formula**: `w_j^2 = (w̃_j^2 λ τ_1) / (w̃_j^2 + λ τ_j)`, writing `τ_1` in the numerator instead of `τ_j`.
   - **Counterexample and formalization**: Completing the square between the prior `N_{≥ 0}(0, λ τ_j)` and the suffix mixture likelihood `N(μ̃_j, w̃_j^2)` gives `etaPosPostVar = w̃_j^2 (λ τ_j) / (w̃_j^2 + λ τ_j)` (`conditionalPosterior_eta_pos` in `MixtureGibbs.lean`). At `n = 2`, `j = 1`, `s = (0, 0)`, `λ = 1`, `τ_0 = 2 ≠ τ_1 = 1`, `etaPosPostVar` differs strictly from `displayedEtaPosPostVar` (`etaPosPostVar_ne_displayed`).

7. **Target variable index and missing `λ` on Algorithm 1 line 10 (`Bayes_v1.tex`, Subsection 2.3.2, Algorithm 1 line 593, `arXiv:2411.08338v1`)**
   - **Printed instruction**: Line 10 of Algorithm 1 prints `τ_1^{(t)} ~ P(τ_j | η_j^{(t)}, ν_j^{(t)})` for `j = 2, ..., n`, placing `τ_1` on the left-hand side instead of `τ_j` (and omitting `λ` from the conditioning variables).
   - **Counterexample and formalization**: Even at matched valid parameters (`n = 2`, `γ^2 = 1`, `η = (1, 1)`, `ν = (1, 1)`, `τ = (1, 1)`, `ξ = 1`, `λ = 1`), the true `τ_1` conditional `GIG(2, 1, 1/2)` and the `τ_j` conditional `GIG(2, 1, 0)` differ strictly in their density ratios, whereas updating `τ_j` from its full conditional (`tauUpdate γSq z j`) leaves the joint augmented posterior `augmentedPosteriorMeasure γSq z` invariant (`tauZeroConditional_ne_tauPosConditional`, `invariant_gibbsSweepKernel` in `GibbsSampler.lean`).

8. **Cumulative log-variance sum and Jacobian factor in the log-`χ_1^2` residual likelihood (`Bayes_v1.tex`, Subsection 2.3.2, lines 427–440, `arXiv:2411.08338v1`)**
   - **Printed formula**: The displays introducing the transformed residuals write `r_i = ε_i exp(η_i / 2)`, `z_i = η_i + ε̃_i`, and `p(r; Σ) = ∏_{i=1}^n f(z_i - η_i)`, using the single increment `η_i` in place of the cumulative log-variance `log σ_i^2 = ∑_{l ≤ i} η_l` from Eq. (3) and equating the `r`-space density `p(r; Σ)` directly to the `z`-space log-`χ_1^2` density without the change-of-variables Jacobian factor.
   - **Formalization**: In `MixtureGibbs.lean`, `logChiSquaredLikelihood` evaluates `∏_{i=1}^n f(z_i - ∑_{l ≤ i} η_l)` (consistent with the paper's subsequent `k_i`, `k_{i,j}`, and Algorithm 1 line 13 formulas), and `logChiSquaredLikelihood_logSqResidual_eq` proves the exact change-of-variables identity relating `logChiSquaredLikelihood` at `z_i = log r_i^2` to the Gaussian residual likelihood `univariateResidualLikelihood` via the Jacobian factor `∏_{i=1}^n |r_i|`.

## Source & Attribution

- **Title**: *Quantifying uncertainty in the numerical integration of evolution equations based on Bayesian isotonic regression*
- **Author(s)**: Yuto Miyatake, Kaoru Irie, Takeru Matsuda
- **Copyright**: Copyright © 2024 Yuto Miyatake, Kaoru Irie, Takeru Matsuda (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2411.08338 (`arXiv:2411.08338v1`); arXiv math.NA (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

Lean 4 (`v4.36.0`, module system) formalization of the mathematical model, prior construction, Gibbs sampling methodology, posterior predictive quantification formulas, and ordinary differential equation benchmark systems in Yuto Miyatake, Kaoru Irie, and Takeru Matsuda, *"Quantifying uncertainty in the numerical integration of evolution equations based on Bayesian isotonic regression"* (`arXiv:2411.08338v1`, `Bayes_v1.tex`). All theorems are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Module Map

All declarations live inside `namespace Papers.arxiv_2411_08338` and are re-exported from [Papers/arxiv_2411_08338.lean](Papers/arxiv_2411_08338/):

- **[ObservationModel.lean](Papers/arxiv_2411_08338/ObservationModel.lean)** (Sections 1, 1.1, 2.1, and 2.2 preamble):
  - Autonomous ODE initial-value problem (`IsAutonomousODESolutionOn`, `IsAutonomousODESolution`), arbitrary nondecreasing observation grids (`IsObservationTimeGrid`), noisy observations (`noisyObservation`), discretization error decomposition (`obsDiscretizationError`, `obsResidual`), and independent multivariate Gaussian residual laws (`hasLaw_obsResidual`, `iIndepFun_obsResidual`, `hasLaw_pi_obsResidual`).
  - Joint multivariate Gaussian residual likelihood `jointResidualLikelihood` with `Measure.withDensity` normalization (`pi_multivariateGaussian_eq_withDensity_jointResidualLikelihood`, `integral_jointResidualLikelihood_eq_one`), improper flat-prior marginalization of the unknown mapped ODE trajectory (`integrable_improper_flat_prior_multivariateGaussian`, `integral_improper_flat_prior_multivariateGaussian`), diagonal Loewner monotonicity equivalence (`diagonal_loewner_chain_iff_monotone`, `posDef_diagonal_of_posSemidef_chain`), and non-vacuous witness (`exists_autonomousODE_observation_residual_witness`).
  - Formalizes the literal sum-vs-product likelihood discrepancy (`displayedSumResidualFormula`, `not_integrable_displayedSumResidualFormula_fin_two`, `displayedSumResidualFormula_ne_jointResidualLikelihood`).
- **[ShrinkagePrior.lean](Papers/arxiv_2411_08338/ShrinkagePrior.lean)** (Subsections 2.2 and 2.3.1):
  - Log-difference variance parameterization (`etaToVariance`, `varianceToEta`), monotone cone bijection (`monotone_etaToVariance_iff`, `monotoneVarianceEquiv`), lower-triangular Jacobian matrix and determinant `∏ σ_i^2` (`etaToVarianceJacobianMatrix`, `det_etaToVarianceJacobianMatrix`, `hasFDerivAt_etaToVariance`, `fderiv_etaToVariance_det`).
  - Hierarchical truncated-normal / Gamma shrinkage prior (`ShrinkageLatent`, `ShrinkageLatent.IsPos`, `shrinkageStepPriorPDFReal`, `shrinkagePriorPDFReal`), beta-prime marginal laws, Carvalho–Polson–Scott half-Cauchy laws for $\sqrt{\tau_j}$ and $\sqrt{\lambda}$ (`hasLaw_sqrt_local_global_halfCauchy`), origin shrinkage spike (`tendsto_localConditionalPrior_nhdsGT_zero`), and heavy polynomial tails (`not_integrable_localIncrementMarginal`).
  - Exact joint posterior factorization (`exactJointPosteriorKernel_eq_const_mul_repairedDisplay`), all six closed Gamma and generalized inverse Gaussian (GIG) full conditionals for $\Upsilon = (\nu, \tau, \xi, \lambda)$ (`conditionalPosterior_nu_zero`, `conditionalPosterior_tau_zero`, `conditionalPosterior_nu_pos`, `conditionalPosterior_tau_pos`, `conditionalPosterior_xi`, `conditionalPosterior_lam`), small-$b$ GIG-to-Gamma pointwise and $L^1$ convergence (`tendsto_gigPDFReal_small_b_gammaPDFReal`, `tendsto_L1_gigPDFReal_small_b_gammaPDFReal`), independent Metropolis–Hastings kernel reversibility and invariance (`gigIndepMHKernel`, `isReversible_gigIndepMHKernel`, `invariant_gigIndepMHKernel`), and joint non-vacuity witness (`exists_shrinkagePrior_gibbs_witness`).
  - Formalizes the `(2π σ_i)^{-1/2}` likelihood factor discrepancy (`displayedSqrtSigmaFactor`, `displayedSqrtSigmaLikelihood_ne_gaussianPDFReal`) and the Remark 4 / Footnote 2 small-$b$ Gamma parameter discrepancy (`gig_small_b_limit_ne_displayed_gamma`).
- **[MixtureGibbs.lean](Papers/arxiv_2411_08338/MixtureGibbs.lean)** (Subsection 2.3.2, Table 1, Remark 5):
  - Log-$\chi_1^2$ residual transformation (`logSqResidual`, `logChiSquaredLikelihood`, `hasLaw_logSqResidual_of_hasLaw_gaussianReal`, `logChiSquaredLikelihood_logSqResidual_eq`).
  - 10-component Gaussian mixture model of Omori et al. (2007) (`omoriWeight`, `omoriMean`, `omoriVar`, `omoriSimplex`, `omoriVarNNReal`, `omoriMixturePDFReal`, `omoriMixtureMeasure`, normalization and exact first and second moments `integral_id_omoriMixtureMeasure`, `integral_sq_omoriMixtureMeasure`).
  - Data-augmented joint posterior and exact closed-form conditionals for component indicators $s_i$ (`componentPosteriorProb`, `conditionalPosterior_componentIndicator`) and log-variance increments $\eta_1$ and $\eta_2, \dots, \eta_n$ (`conditionalPosterior_eta_zero`, `conditionalPosterior_eta_pos`, product-of-variances forms `etaZeroLikeMean_eq_prodForm`, `etaZeroLikeVar_eq_prodForm`).
  - Formalizes the $s_i$-uniformity claim (`componentPosteriorProb_ne_prior_and_uniform`), the $\mu_1$ numerator typo (`etaZeroPostMean_ne_displayed`), and the $w_j^2$ numerator typo (`etaPosPostVar_ne_displayed`).
- **[GibbsKernel.lean](Papers/arxiv_2411_08338/GibbsKernel.lean)**:
  - General normalized coordinate-fiber conditional probability measure and kernel (`exactConditionalMeasure`, `exactConditionalKernel`, `fiberGibbsKernel`), detailed balance (`isReversible_fiberGibbsKernel`), coordinate pullback invariance (`coordGibbsKernel`, `invariant_coordGibbsKernel`), product splitting (`piCoordEquiv`, `measurePreserving_piCoordEquiv`), and finite kernel composition (`composeKernelList`, `invariant_composeKernelList`).
- **[GibbsFiberBounds.lean](Papers/arxiv_2411_08338/GibbsFiberBounds.lean)**:
  - Augmented state space `GibbsState` for Algorithm 1, variance readout `gibbsVarianceReadout`, reference measure `gibbsRefMeasure`, augmented posterior measure `augmentedPosteriorMeasure`, measure-preserving coordinate splittings (`{s,η,ν,τ,ξ,lam}CoordEquiv`), and almost-everywhere finiteness of all coordinate fiber normalizing constants (`ae_lintegral_{η,ν,τ,ξ,lam}Coord_ne_top`).
- **[GibbsSampler.lean](Papers/arxiv_2411_08338/GibbsSampler.lean)** (Algorithm 1 and Remark 6):
  - $O(n^2)$ recursive updates for $k_{i,j}$ and suffix precision sums (`etaPosLikePrec_last`, `etaPosLikePrec_castSucc`, `etaPosShift_zero_eq`, `etaPosShift_succ_step`).
  - Single-coordinate Gibbs updates (`sCoordUpdate`, `etaUpdate`, `nuUpdate`, `tauUpdate`, `xiUpdate`, `lamUpdate`), full Algorithm 1 sweep kernel `gibbsSweepKernel`, Markov property and posterior stationarity (`isMarkovKernel_gibbsSweepKernel`, `invariant_gibbsSweepKernel`), Algorithm 1 line 10 target-index counterexample (`tauZeroConditional_ne_tauPosConditional`), and joint non-vacuous witness (`exists_mixtureGibbs_witness`).
- **[ODESystems.lean](Papers/arxiv_2411_08338/ODESystems.lean)** (Section 3):
  - Noise-removed discretization error variance and standard deviation (`discretizationErrorVar`, `discretizationErrorStd`), central folded-normal (half-normal) marginal laws, predictive expectations, and exact $(1 - \alpha)$ one-sided and equal-tailed credible interval coverage theorems (`hasLaw_abs_residual`, `hasLaw_abs_discretizationError`, `measureReal_abs_{residual,discretizationError}_{le,mem_Icc}_quantile`, specialized to $95\%$ and $90\%$, plus the Dirac boundary case `hasLaw_abs_discretizationError_of_eq`).
  - Section 3.1 FitzHugh–Nagumo system: smooth planar vector field (`fitzHughNagumoField`, `contDiff_fitzHughNagumoField`), coordinate linear observation operators (`fnObserveV`, `fnObserveR`), explicit Euler rollout (`explicitEulerStep`, `explicitEulerRollout`), and time-grid step alignment (`fnObsTime_eq_eulerGrid`).
  - Section 3.2 planar Kepler system: force field, Hamiltonian energy and angular momentum conservation (`hasDerivAt_keplerHamiltonian_and_angularMomentum`), pericenter initial states across $e \in [0, 1)$ (`keplerPericenterInit`, matching $(0.4, 0, 0, 2)$ at $e = 0.6$ and `TauCeti.keplerPeriapsisRadius` / `TauCeti.keplerApoapsisRadius`), symplectic Euler splitting step and Fréchet symplecticity away from collision (`keplerSymplecticEulerPQ`, `isSymplecticFDerivAt_keplerSymplecticEulerPQ`, collision sharpness `not_isSymplecticFDerivAt_keplerSymplecticEulerPQ_of_collision`), nonlinear speed observation operator (`keplerVelocityObs`, `not_exists_linearMap_keplerVelocityObs`), and step-grid alignment (`keplerObsTime_eq_symplecticEulerGrid`).

## Reusable Theory Modules

Paper-independent probability theory developed alongside this formalization resides in:

- `PaperLib.Probability.Distributions.LogChiSquared` (log-chi-squared distributions, Gaussian log-square pushforward laws, moment- and cumulant-generating functions, digamma mean, and trigamma variance)
- `PaperLib.Probability.Distributions.HalfCauchyMixture` (Gamma–Gamma rate mixtures, Carvalho–Polson–Scott half-Cauchy scale representation, truncated-normal–Gamma conjugacy to GIG, and small-$b$ GIG-to-Gamma $L^1$/weak convergence)

## Truthful Scope & Mathematical Fidelity

Every compiled mathematical definition, probabilistic model, full conditional derivation, Gibbs sweep invariance argument, predictive error quantification identity, ODE system specification, and integrator property in `arXiv:2411.08338v1` is formalized and verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). Section 3 also reports empirical Julia v1.9 / `DifferentialEquations.jl` (`Tsit5()`) MCMC simulation plots (`Figures 2–7` generated from precomputed `.dat` tables); those simulation plots and numerical timing runs are empirical experiments rather than mathematical theorems and lie outside the formal Lean claims. Where displays in `Bayes_v1.tex` contain mathematical misprints (listed in `## Formalization Notes`), the faithful amended definitions are proved and the discrepancies against the literal printed formulas are established by explicit counterexample theorems.
