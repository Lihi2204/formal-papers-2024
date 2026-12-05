# Low Frequency Sampling in Model Predictive Path Integral Control

Lean 4 formalization of `arXiv:2404.03094v1` proved under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`), with zero `sorry`s and zero custom or `megatheorem` axioms.

## Source & Attribution

- **Title**: *Low Frequency Sampling in Model Predictive Path Integral Control*
- **Author(s)**: Bogdan Vlahov, Jason Gibson, David D. Fan, Patrick Spieler, Ali-akbar Agha-mohammadi, Evangelos A. Theodorou
- **Copyright**: Copyright © 2024 Bogdan Vlahov, Jason Gibson, David D. Fan, Patrick Spieler, Ali-akbar Agha-mohammadi, Evangelos A. Theodorou (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2404.03094 (`arXiv:2404.03094v1`); DOI: https://doi.org/10.1109/LRA.2024.3382530; IEEE Robotics and Automation Letters, vol. 9, no. 5, pp. 4543–4550, 2024
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` file are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Overview

This formalization covers the mathematical definitions, derivations, algorithms, and analytical
models of `arXiv:2404.03094v1` under standard Lean axioms:

- **Low-frequency colored-noise distribution (Section III-A)**: power-law frequency variance profile
  $(\max\{n/N, f_{\min}\})^{-\gamma}$ with $N = \lfloor T/2 \rfloor + 1$ and $f_{\min} = 1/N$,
  Hermitian conjugate-symmetric spectrum extension, real trigonometric inverse DFT synthesis matrix,
  pushforward Gaussian law in `EuclideanSpace ℝ (Fin T)`, positive definiteness of the resulting
  circulant spectral covariance matrix, exact marginal variance analysis across odd and even
  horizons $T$, and concrete non-zero lag-1 and lag-2 temporal covariances.
- **Stochastic-search MPPI derivation & Algorithm 1 (Section III-B)**: exponential utility shaping
  $S(y; \lambda) = \exp(y / \lambda)$, log-partition utility $l(\theta)$, Jensen free-energy bound
  $-\lambda l(\theta) \le \mathbb{E}[J]$, exact equivalence on deterministic and affine-Gaussian
  objectives, Fréchet and Hilbert-space score gradients under Gaussian measures, Fisher-preconditioned
  natural-gradient equivalence between frequency-domain and time-domain MPPI updates, diminishing
  non-summable step-size schedules, Algorithm 1 baseline-shifted Boltzmann weights (with overflow
  and underflow bounds), multi-iteration frequency-to-time commutativity, and end-to-end
  instantiation on the double-integrator benchmark.
- **Experimental system models & analytical benchmarks (Section IV)**: discrete-time Euler nonlinear
  rollouts with discrete Grönwall disturbance bounds, Algorithm 1 vs nominal rollout indexing,
  off-road vehicle control constraints, terrain risk cost, and actuator-lag accumulator variance
  scaling ($T$ under uncorrelated noise vs $T^2$ under DC low-frequency noise), 13-state simulated
  quadrotor rate-actuator contraction and stage cost, and the 2-state double-integrator quadratic cost
  convexity alongside Smooth-MPPI variance collapse vs Smooth-MPPI* variance restoration.

Empirical hardware telemetry, neural-network dynamics weights trained offline on the Polaris Razer X
platform, and Monte-Carlo trajectory plots in Section IV are experimental evaluations rather than
mathematical propositions; all analytical equations, dynamical transitions, cost functionals, and
variance formulas stated in Section IV are formalized in `Experiments.lean`.

## Module Structure

| Module | Paper Section(s) | Key Contents |
| :--- | :--- | :--- |
| `Papers/arxiv_2404_03094/ColoredNoise.lean` | Section III-A (Eqs. (1)–(5)), Section IV-A ($T = 250$) | `numFreqSamples`, `unnormColoredVar`, `paperZeta`, `exactZeta`, `coloredIFFT`, `paperColoredNoiseLaw`, `exactColoredNoiseLaw`, `posDef_coloredSpectralCovMatrix`, `variance_paperColoredNoiseLaw_of_odd`, `variance_exactColoredNoiseLaw`, `variance_paperColoredNoiseLaw_even_lt_sq`, `covariance_exactColoredNoiseLaw_four_zero_one_pos` |
| `Papers/arxiv_2404_03094/FrequencyMPPI.lean` | Section III-B (Eqs. (8)–(18), Algorithm 1), Section IV-C | `expShaping`, `mppiExpLogUtility`, `mppiFreeEnergy_le_integral`, `mppiExpLogUtility_orderEquiv_affine_multivariateGaussian`, `naturalGrad_freqLogUtility_pushforward_eq`, `naturalGrad_freqLogUtility_eq_timeDomain`, `IsMPPIStepSizeSchedule`, `algSampleWeight`, `algNumericalStability_bounds`, `algMultiIterMPPI_freq_comm`, `doubleIntegrator_coloredMPPI_wellPosed` |
| `Papers/arxiv_2404_03094/Experiments.lean` | Section III-B (Eqs. (6)–(7)), Sections IV-A, IV-B, IV-C (Eqs. (19)–(21)) | `eulerStateTrajectory`, `norm_eulerStateTrajectory_sub_nominal_le`, `trajectoryCost`, `algRolloutCost_eq_trajectoryCost_add_sub`, `offroadStageCost`, `variance_scalarAccumulator_uncorr_lt_dc`, `contractingWith_firstOrderRateEulerStep`, `quadrotorStageCost`, `doubleIntegratorHorizonCost`, `variance_smoothMPPIStar_gaussian` |
| `Papers/arxiv_2404_03094.lean` | Umbrella | Re-exports all paper modules under `Papers.arxiv_2404_03094` |

Reusable domain-general infrastructure developed for this formalization lives in
`PaperLib/Analysis/Fourier/HermitianDFT.lean` (Hermitian-symmetric finite DFT synthesis and
spectral Gaussian pushforwards) and `PaperLib/Optimization/Stochastic/StochasticSearch.lean` (differentiation
under the integral sign for Gaussian log-partition objectives, Fisher natural-gradient MPPI
preconditioning, shifted Boltzmann weights, and diminishing step-size schedules).

## Formalization Notes

Three analytical statement subtleties in `arXiv:2404.03094v1` (`ms.tex`)
are accompanied by both compiling Lean counterexamples on canonical carriers and sharp repaired
theorems:

1. **Even-horizon Nyquist weight in Eq. (1) (`ms.tex:165–171`, `arXiv:2404.03094v1`)**:
   Eq. (1) defines $\zeta = T^{-2} N^\gamma (1 + 4 \sum_{n=1}^{N-1} n^{-\gamma})$ with
   $N = \lfloor T/2 \rfloor + 1$ to keep the time-domain marginal variance equal to $\sigma^2$.
   - For every **odd** horizon $T$ (including $T = 65$ in Section IV-C), every positive mode
     $1 \le n \le N - 1$ pairs with a distinct conjugate partner $T - n \ne n$, so Eq. (1) holds
     identically (`Papers.arxiv_2404_03094.variance_paperColoredNoiseLaw_of_odd`).
   - For every **even** horizon $T \ge 2$ (such as $T = 250$ in Section IV-A or $T = 150$ in
     Section IV-B), the self-conjugate Nyquist mode $n = N - 1 = T/2$ is real-valued and contributes
     weight $1$ rather than $4$, making the marginal variance strictly smaller than $\sigma^2$ when
     $\sigma \ne 0$ (`Papers.arxiv_2404_03094.variance_paperColoredNoiseLaw_even_lt_sq`,
     `Papers.arxiv_2404_03094.variance_paperColoredNoiseLaw_two_witness` evaluating $2/5 < 1$ at
     $T = 2, \gamma = 0, \sigma = 1$, and
     `Papers.arxiv_2404_03094.counterexample_even_horizon_paperZeta_variance` at the off-road
     hardware parameters $T = 250, \gamma = 4, \sigma = 4/5$).
   - **Sharp repair**: `Papers.arxiv_2404_03094.exactZeta` and
     `Papers.arxiv_2404_03094.variance_exactColoredNoiseLaw` give weight $1$ to the Nyquist mode
     when $T$ is even and recover exact marginal variance $\sigma^2$ for every $T > 0$.

2. **Risk-seeking log-utility vs expected cost in Eq. (8) (`ms.tex:246–250`, `arXiv:2404.03094v1`)**:
   Line 250 states without restriction that maximizing $l(\theta) = \ln \mathbb{E}[\exp(-J/\lambda)]$
   is equivalent to minimizing $\mathbb{E}[J]$.
   - For general bounded nonnegative nonlinear costs under non-degenerate Gaussian sampling, the
     cumulant-generating functional $-\lambda l(\theta)$ is risk-seeking: shifting a Gaussian mean
     can simultaneously increase both $\mathbb{E}_\theta[J]$ and $l(\theta)$
     (`Papers.arxiv_2404_03094.counterexample_logUtility_not_orderEquiv_expectedCost` on
     `EuclideanSpace ℝ (Fin 1)` with $S = 1$, $\lambda = 1$).
   - **Sharp repair & exact regimes**: `Papers.arxiv_2404_03094.mppiFreeEnergy_le_integral`
     proves the general Jensen free-energy bound $-\lambda l(\theta) \le \mathbb{E}[J]$, while
     `Papers.arxiv_2404_03094.mppiExpLogUtility_orderEquiv_dirac` and
     `Papers.arxiv_2404_03094.mppiExpLogUtility_orderEquiv_affine_multivariateGaussian` establish
     exact order-equivalence for Dirac and fixed-covariance affine-Gaussian objectives.

3. **Natural-gradient covariance preconditioning in Eqs. (16)–(18) (`ms.tex:274–288`, `arXiv:2404.03094v1`)**:
   Eqs. (17)–(18) equate $\Psi(\nabla_{\mu_N} l(\mu_N^k))$ directly to the importance-weighted
   perturbation $\sum_m w_m z^m(t)$. Because $\nabla_{\mu_N} \ln \mathcal{N}(U; \mu_N, \Sigma_{\mathrm{freq}}) = \Sigma_{\mathrm{freq}}^{-1}(U - \mu_N)$,
   the raw Euclidean gradient carries $\Sigma_{\mathrm{freq}}^{-1}$ and differs from the weighted
   perturbation whenever the power-law variance profile $\Sigma_{\mathrm{freq}}$ is non-isotropic
   (`Papers.arxiv_2404_03094.counterexample_unpreconditioned_freq_gradient_ne` at $T = 4, \gamma = 2, \sigma = 1, \lambda = 1$
   under both `exactColoredNoiseLaw` and `paperColoredNoiseLaw`).
   - **Sharp repair**: preconditioning by $\Sigma_{\mathrm{freq}}$ (the Fisher natural gradient,
     matching Algorithm 1 line 21) restores exact equivalence with time-domain MPPI in
     `Papers.arxiv_2404_03094.naturalGrad_freqLogUtility_pushforward_eq`,
     `Papers.arxiv_2404_03094.naturalGrad_freqLogUtility_step_pushforward_eq`,
     `Papers.arxiv_2404_03094.naturalGrad_freqLogUtility_eq_timeDomain`, and
     `Papers.arxiv_2404_03094.naturalGrad_paperFreqLogUtility_pushforward_eq`, while
     `Papers.arxiv_2404_03094.algFreqToTime_comm` and
     `Papers.arxiv_2404_03094.algMultiIterMPPI_freq_comm` prove exact finite-sample commutativity
     of Algorithm 1.
