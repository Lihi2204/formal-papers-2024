# Convergence Bounds for Sequential Monte Carlo on Multimodal Distributions using Soft Decomposition

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **Holden Lee and Matheau Santana-Gijzen**, *"Convergence Bounds for
Sequential Monte Carlo on Multimodal Distributions using Soft Decomposition"*, `arXiv:2405.19553v2`
(`2026-03-17`), inside `namespace Papers.arxiv_2405_19553`.

## Source & Attribution

- **Title**: *Convergence Bounds for Sequential Monte Carlo on Multimodal Distributions using Soft Decomposition*
- **Author(s)**: Holden Lee, Matheau Santana-Gijzen
- **Copyright**: Copyright © 2026 Holden Lee, Matheau Santana-Gijzen (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2405.19553 (`arXiv:2405.19553v2`); arXiv math.ST (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalization Notes

Where six minor algebraic or typographical discrepancies appear in intermediate formulas or
constants of `arXiv:2405.19553v2` (`main.tex`), the sharp
mathematically valid statements are formalized and paired with compiling counterexamples on genuine
carriers in [`Counterexamples.lean`](Papers/arxiv_2405_19553/Counterexamples.lean):

1. **Centering of $f$ in Schweizer's MSE Lemma (Lemma 16, `main.tex:1014`, `arXiv:2405.19553v2`)**:
   Because $\nu_n^N(f) = \varphi_n \eta_n^N(f)$ multiplies $f$ by the random product weight
   $\varphi_n = \nu_n^N(1)$, $\mathrm{Var}(\nu_n^N(f))$ is not shift-invariant in $f$ when
   $\mathrm{Var}(\nu_n^N(1)) > 0$; Schweizer's identity decomposes
   $\eta_n^N(f) - \mu_n(f) = \nu_n^N(f - \mu_n(f)) + (1 - \nu_n^N(1))(\eta_n^N(f) - \mu_n(f))$
   (matching the paper's downstream usage at `main.tex:1544`).
   - Counterexample: [`counterexample_lemma_2_2_uncentered`](Papers/arxiv_2405_19553/Counterexamples.lean)
   - Repaired statements: [`mse_etaN_le_centered`](Papers/arxiv_2405_19553/SmcMoments.lean), [`mse_etaN_le_of_integral_eq_zero`](Papers/arxiv_2405_19553/SmcMoments.lean)
2. **Norm Scaling Factor on $\bar v_n$ in Simplified Variance Bound (Theorem 17, simplified variance bound, `main.tex:1034`, `arXiv:2405.19553v2`)**:
   Since $\hat v_k = \sup\{\sum_{j=0}^k \mathrm{Var}_{\mu_j}(q_{j,k} h) : \lVert h\rVert_{L_p(\mu_k)} \le 1\}$
   (`main.tex:1053`) is normalized over the unit $L^p(\mu_k)$ ball while
   $\sum_{j=0}^n \mathrm{Var}_{\mu_j}(q_{j,n}(f))$ is quadratic in $f$, the leading bound carries
   $\bar v_n \lVert f\rVert_{L_p(\mu_n)}^2$ (matching `main.tex:1547–1549`).
   - Counterexample: [`counterexample_theorem_2_1_simplified_unscaled`](Papers/arxiv_2405_19553/Counterexamples.lean)
   - Repaired statement: [`variance_nuN_le_simplified`](Papers/arxiv_2405_19553/VarianceRecursion.lean)
3. **Inequality Direction in Glauber Generator Soft Decomposition (Proposition 7, `main.tex:505`, `arXiv:2405.19553v2`)**:
   The prose of Proposition 7 states that heat-bath Glauber dynamics satisfies the generator
   decomposition of Assumption 1 (item 3) with equality, whereas the displayed bound (`main.tex:506`)
   and weighted Chebyshev's inequality (`main.tex:524–531`) yield
   $\langle f, (P - I) f\rangle_p \le \sum_{k=1}^M w_k \langle f, (P_k - I) f\rangle_{p_k}$
   with strict inequality whenever component odds ratios differ across modes and $f(x) \ne f(x^{\oplus i})$.
   - Counterexample: [`counterexample_glauber_strict_inequality`](Papers/arxiv_2405_19553/Counterexamples.lean)
   - Repaired statement: [`glauber_generator_mixture_le`](Papers/arxiv_2405_19553/DecompositionExamples.lean)
4. **Square Root on Second Moment in $W_2(\delta_0, \mu_n)$ (Section 3.3, `main.tex:938`, `arXiv:2405.19553v2`)**:
   Evaluating the single coupling $\delta_0 \otimes \mu_n$ gives
   $W_2(\delta_0, \mu_n) = (\mathbb{E}_{X \sim \mu_n}[\lVert X\rVert^2])^{1/2}$ rather than
   $\mathbb{E}_{X \sim \mu_n}[\lVert X\rVert^2]$ (whereas $W_2(\delta_0, \mu_n)^2 = \mathbb{E}_{X \sim \mu_n}[\lVert X\rVert^2]$).
   - Counterexample: [`counterexample_wasserstein_second_moment_no_sqrt`](Papers/arxiv_2405_19553/Counterexamples.lean)
   - Exact identity: [`wassersteinEDist_two_dirac_zero_eq_sqrt_second_moment`](Papers/arxiv_2405_19553/ConvolutionBounds.lean)
5. **Non-Strict Monotonicity on Generator Fixed Points in Lemma 23 (`main.tex:1208`, `arXiv:2405.19553v2`)**:
   Since $\frac{d}{dt}(-2\langle P_t f, \mathscr{L} P_t f\rangle_\pi) = -4\int (\mathscr{L} P_t f)^2\,d\pi \le 0$,
   $-\frac{d}{dt}\mathrm{Var}_\pi(P_t f)$ is antitone on $[0, \infty)$ for all core $f$ (and strictly
   decreasing when $\int (\mathscr{L} P_t f)^2\,d\pi > 0$, while constant at $0$ on $\ker \mathscr{L}$).
   - Counterexample: [`counterexample_lemma_markov_not_strictAnti`](Papers/arxiv_2405_19553/Counterexamples.lean)
   - Repaired statements: [`ReversibleMarkovSemigroup.antitoneOn_neg_two_mul_inner_generator`](Papers/arxiv_2405_19553/SemigroupInequalities.lean), [`ReversibleMarkovSemigroup.strictAntiOn_neg_two_mul_inner_generator`](Papers/arxiv_2405_19553/SemigroupInequalities.lean)
6. **Hypercontractive Penalty Exponent and Sample-Size Constants in Theorem 30 and Downstream Corollaries (`main.tex:1535–1536, 1562`, `arXiv:2405.19553v2`)**:
   Specializing Lemma 29 ($\theta(q, r) = (w^*)^{-(1/r - 1/q)}$) at $q = p$, $r = p/2$ gives
   $(w^*)^{-(2/p - 1/p)} = (w^*)^{-1/p}$ rather than $(w^*)^{-1/(2p)}$, yielding
   $\gamma^{(2p-1)/p} (w^*)^{-1/p}$ in the stability sample-size branch (`main.tex:1536`); combining
   Lemma 16 (outer factor $2$) with the simplified variance bound of Theorem 17 at $N \ge 2\bar c_n$
   (factor $2$) gives leading factor $4n/\varepsilon$ in Theorem 30 and $(w^*)^{-2}$,
   $\gamma^{21/4}$, factor $32$ at $p = 4$ across Theorem 3, Corollary 4 (High Probability Bound),
   and Corollary 5 (Total Variation Bound). Propagating Corollary 5 to the two concrete applications
   in Section 3.2 yields:
   - **Corollary 10** (Power-Tempered Gaussian Mixtures, equal covariance): restores the omitted
     factor $M$ and leading constant $32$ in the first sample-size branch
     ($\frac{32 M}{\varepsilon^2 \min_k \alpha_k^3}\max_i(\beta_i/\beta_{i-1})^{d/2}$), and
     propagates the exponents $21d/8$ on $\max_i(\beta_i/\beta_{i-1})$ and $37/4$ on
     $(\min_k \alpha_k)^{-1}$ in the second sample-size branch.
   - **Proposition 14** (Gaussian-Convolution TRE, `main.tex:889`): propagates the constants $32$,
     exponent $21/4$, and $(w^*)^2$ in place of $16$, $35/8$, and $(w^*)^{15/8}$.
   - Counterexample: [`counterexample_hyper_half_step_exponent`](Papers/arxiv_2405_19553/Counterexamples.lean)
   - Repaired statements: [`mixture_hypercontractivity_half_step`](Papers/arxiv_2405_19553/MixtureHypercontractivity.lean), [`mse_etaN_le_complete`](Papers/arxiv_2405_19553/MainResults.lean), [`mse_etaN_le_simplified`](Papers/arxiv_2405_19553/MainResults.lean), [`prob_abs_etaN_sub_le`](Papers/arxiv_2405_19553/MainResults.lean), [`probTvDist_smcMarginal_le`](Papers/arxiv_2405_19553/MainResults.lean), [`probTvDist_powerTempering_le`](Papers/arxiv_2405_19553/PowerTemperingTV.lean), [`probTvDist_tre_gaussian_conv_le`](Papers/arxiv_2405_19553/ConvolutionBounds.lean)

## Shared Upstream Carriers

- **Mixture distributions**: `ProbabilityTheory.mixtureMeasure`, `ProbabilityTheory.mixtureDensity`
  (`PaperLib.Probability.Kernel.Mixture`).
- **Total variation, KL divergence, and optimal transport**: `ProbabilityTheory.probTvDist`
  (`PaperLib.Probability.StatisticalMechanics.LocalSpecification`), `InformationTheory.klDiv` and
  `InformationTheory.klFun` (`PaperLib.InformationTheory.KullbackLeibler.*`), and
  `TauCeti.wassersteinEDist` (`TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Basic`).
- **Entropy and log-Sobolev inequalities**: `MeasureTheory.Measure.entropy`,
  `MeasureTheory.Measure.LogSobolevInequality`, Holley–Stroock perturbation
  `Measure.LogSobolevInequality.tilted`, product tensorization `LogSobolevInequality.piLp`, and
  multivariate Gaussian LSI `ProbabilityTheory.logSobolevInequality_multivariateGaussian`
  (`TauCeti.Probability.Concentration.Poincare.LogSobolev`,
  `PaperLib.Probability.LogSobolev.*`).
- **Markov kernels, Poisson semigroups, Langevin diffusions, and Metropolis–Hastings**:
  `ProbabilityTheory.IsMarkovSemigroup`, `ProbabilityTheory.markovStepOp`,
  `ProbabilityTheory.poissonSemigroup`, `ProbabilityTheory.markovDiffGenerator`,
  `ProbabilityTheory.Kernel.IsReversible`, `ProbabilityTheory.mhKernel`,
  `ProbabilityTheory.divFormGenerator`, `ProbabilityTheory.langevinGenerator`, and
  `Measure.conv` / `TauCeti.Probability.multivariateGaussian`
  (`Mathlib.Probability.Kernel.Invariance`, `PaperLib.Probability.MarkovProcess.*`,
  `PaperLib.Probability.MonteCarlo.MetropolisHastings`,
  `PaperLib.Probability.ReversibleDiffusion.Basic`,
  `PaperLib.Probability.Diffusion.LangevinFokkerPlanck.Basic`,
  `TauCeti.Probability.Distributions.Gaussian.*`).

## Section-to-Module Mapping

| Paper Section / Result | Module | Main Declarations |
| :--- | :--- | :--- |
| §1.2, §2 Assumption 1, Reversible Semigroup Core | [`Defs.lean`](Papers/arxiv_2405_19553/Defs.lean) | `ReversibleMarkovSemigroup`, `dirichletFormGen`, `SoftMixtureSMCAssumptions` |
| §1.1–1.2, Algorithm 1, Transfer Operators | [`SmcSystem.lean`](Papers/arxiv_2405_19553/SmcSystem.lean) | `resampleWeight`, `smcStepKernel`, `smcTrajectory`, `etaN`, `nuN`, `qOp`, `qHatOp` |
| §5 Moment Recursions & Lemma 16 | [`SmcMoments.lean`](Papers/arxiv_2405_19553/SmcMoments.lean) | `integral_nuN_eq`, `integral_nuN_sq_succ`, `mse_etaN_le_centered`, `mse_etaN_le_of_integral_eq_zero` |
| §1.2, §5 `L^p(μ)` norm tools | [`LpNormTools.lean`](Papers/arxiv_2405_19553/LpNormTools.lean) | `lpNorm`, `lpNorm_mono_exponent`, `variance_le_lpNorm_sq`, `lpNorm_markovStepOp_le` |
| §5 Schweizer Variance & Stability Constants | [`VarianceConstants.lean`](Papers/arxiv_2405_19553/VarianceConstants.lean) | `vHat`, `vBar`, `cHat`, `cBar`, `lpNorm_qHatOp_le_cHat` |
| §5 Theorem 17 | [`VarianceRecursion.lean`](Papers/arxiv_2405_19553/VarianceRecursion.lean) | `variance_nuN_le_schweizer`, `variance_nuN_le_simplified` |
| §5 Lemmas 18, 19, 20 | [`BackwardLpPropagation.lean`](Papers/arxiv_2405_19553/BackwardLpPropagation.lean) | `lpNorm_two_qHatOp_le`, `lpNorm_two_mul_qHatStep_le`, `lpNorm_two_mul_qHatOp_le` |
| §5 Lemma 21, Corollary 22 | [`ForwardStability.lean`](Papers/arxiv_2405_19553/ForwardStability.lean) | `cBound_qOp_le`, `cHat_le_and_vBar_le` |
| §1.3 Continuous-Time Markov Semigroups | [`MarkovSemigroup.lean`](Papers/arxiv_2405_19553/MarkovSemigroup.lean) | `integral_markovDiffGenerator_mul_eq_zero`, `hasDerivWithinAt_variance_semigroup` |
| §1.3 Equation (3) Poisson Continuization | [`PoissonSemigroup.lean`](Papers/arxiv_2405_19553/PoissonSemigroup.lean) | `poissonSemigroupKernel`, `dirichletForm_discrete_eq_continuous`, `reversibleMarkovSemigroup_poisson` |
| §6 Lemma 23, §8 Stroock–Varopoulos & Log-Norm Derivative Inequalities | [`SemigroupInequalities.lean`](Papers/arxiv_2405_19553/SemigroupInequalities.lean) | `ReversibleMarkovSemigroup.antitoneOn_neg_two_mul_inner_generator`, `stroock_varopoulos_power_ineq`, `hasDerivWithinAt_log_lpNorm_semigroup` |
| §6 Lemma 24, §7 Inter-/Intra-Mode Decomposition, Corollary 25, Lemmas 26 & 27, Corollary 28 | [`MixtureMixing.lean`](Papers/arxiv_2405_19553/MixtureMixing.lean) | `variance_mixtureMeasure_eq`, `entropy_mixtureMeasure_le`, `intra_mode_variance_le`, `intra_mode_variance_qHatStep_le`, `inter_mode_variance_le`, `lpNorm_two_qHatStep_sq_le_nonneg`, `local_mixing_time_qHatStep_le` |
| §8 Lemma 29 Mixture Gross Hypercontractivity | [`MixtureHypercontractivity.lean`](Papers/arxiv_2405_19553/MixtureHypercontractivity.lean) | `mixture_hypercontractivity`, `mixture_hypercontractivity_two_four`, `mixture_hypercontractivity_half_step` |
| §9 Abstract Rothaus `LSI → Poincaré` Linearization | [`AbstractRothaus.lean`](Papers/arxiv_2405_19553/AbstractRothaus.lean) | `poincare_of_generator_lsi` |
| §9 Dyadic `L^{2^m}` Norm Propagation | [`DyadicPropagation.lean`](Papers/arxiv_2405_19553/DyadicPropagation.lean) | `deltaRec`, `lpNorm_dyadic_qHatOp_le`, `deltaRec_three_le` |
| §2 Theorem 3, Corollary 4, Corollary 5, §9 Theorem 30 | [`MainResults.lean`](Papers/arxiv_2405_19553/MainResults.lean) | `mse_etaN_le_complete`, `mse_etaN_le_simplified`, `prob_abs_etaN_sub_le`, `smcMarginal`, `probTvDist_smcMarginal_le` |
| §3.1 Propositions 6, 7 | [`DecompositionExamples.lean`](Papers/arxiv_2405_19553/DecompositionExamples.lean) | `langevin_generator_mixture_eq`, `glauberKernel`, `glauber_generator_mixture_le` |
| §3.1 Proposition 8 | [`MetropolisDecomposition.lean`](Papers/arxiv_2405_19553/MetropolisDecomposition.lean) | `neg_inner_mhKernel_eq_flux`, `mhKernel_generator_mixture_le` |
| §3.2.1 Power-Tempered Gaussian Mixtures (Proposition 9 Parts 1–2) | [`PowerTempering.lean`](Papers/arxiv_2405_19553/PowerTempering.lean) | `temperedMixDensity_le_temperedDensity_and_le`, `powerTemperingMeasure`, `powerTempering_density_ratio_le`, `powerTempering_comp_lsi` |
| §3.2.1 Power-Tempered Mixture Weights & TV Bound (Proposition 9 Part 3, Corollary 10) | [`PowerTemperingTV.lean`](Papers/arxiv_2405_19553/PowerTemperingTV.lean) | `powerTempering_eq_mixtureMeasure`, `powerTempering_weight_ge`, `powerTempering_weight_ge_equal_cov`, `probTvDist_powerTempering_le` |
| §3.2.2 TRE & Gaussian Convolutions (Propositions 11, 12) | [`GaussianConvolution.lean`](Papers/arxiv_2405_19553/GaussianConvolution.lean) | `waymarkSeq`, `waymarkSeq_eq_conv`, `gaussianConvPDF_ratio_le`, `gaussianConv_rn_eq` |
| §3.2.2 (Lemma 13, Proposition 14, Remark 15) & §3.3 Initialization & Discretization | [`ConvolutionBounds.lean`](Papers/arxiv_2405_19553/ConvolutionBounds.lean) | `logSobolevInequality_conv`, `logSobolevInequality_isotropicGaussian_conv`, `probTvDist_tre_gaussian_conv_le`, `probTvDist_tre_error_separation`, `wassersteinEDist_two_dirac_zero_eq_sqrt_second_moment`, `klDiv_gaussian_conv_le_second_moment`, `probTvDist_gaussian_conv_init_le`, `probTvDist_lmc_discretization_le` |
| Multimodal Glauber SMC Non-Vacuity Witness | [`Verification.lean`](Papers/arxiv_2405_19553/Verification.lean) | `entropy_sq_le_glauber_fin_one`, `witnessSoftMixtureSMC`, `exists_multimodal_glauber_smc_witness` |
| Source Formalization-Note Counterexamples | [`Counterexamples.lean`](Papers/arxiv_2405_19553/Counterexamples.lean) | `counterexample_lemma_2_2_uncentered`, `counterexample_theorem_2_1_simplified_unscaled`, `counterexample_glauber_strict_inequality`, `counterexample_wasserstein_second_moment_no_sqrt`, `counterexample_lemma_markov_not_strictAnti`, `counterexample_hyper_half_step_exponent` |
