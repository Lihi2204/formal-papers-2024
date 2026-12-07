# Parameter Estimation for Partially Observed Second-Order Diffusion Processes (`arXiv:2406.14738v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Jan Albrecht and Sebastian Reich, *"Parameter estimation for partially observed second-order diffusion processes"* (`arXiv:2406.14738v2`).

## Formalization Notes

The notes below record typographical and algebraic discrepancies observed while formalizing Jan Albrecht and Sebastian Reich, *"Parameter estimation for partially observed second-order diffusion processes"* (`arXiv:2406.14738v2`, `draft_v1.tex`).

### Note

#### 1. Sign discrepancy in the 1D shifted Ornstein–Uhlenbeck SGD update (`draft_v1.tex`, Section 2, Eq. (23))

- **Compiled source expression**:
  $$\theta_{n+1} := \theta_n + \alpha_{t_n} \tilde U_n \left(\tilde U_{n+5/2} - \tilde U_{n+3/2} - \theta_n \tilde U_{n+2}\tau\right).$$
- **Note**: In `draft_v1.tex`, Section 3, Eq. (34) defines the general shifted SGD step as $\theta_{n+1} = \theta_n + \alpha_{t_n} F(X_{t_n}^\dagger, \tilde U_n)^{\mathrm{T}} \Delta I_{n+2}(\theta_n)$ using the innovation $\Delta I_n(\theta)$ from Eq. (6b). Specializing $d = d_\theta = 1$, $f(x,u) = 0$, and $F(x,u) = [-u]$ (matching Eq. (18a) and Eq. (31a)) gives a minus sign in front of $\alpha_{t_n}$ and a plus sign inside the parentheses:
  $$\theta_{n+1} := \theta_n - \alpha_{t_n} \tilde U_n \left(\tilde U_{n+5/2} - \tilde U_{n+3/2} + \theta_n \tilde U_{n+2}\tau\right).$$
  With the literal `+ \alpha_{t_n} \tilde U_n (\tilde U_{n+5/2} - \tilde U_{n+3/2} - \theta_n \tilde U_{n+2}\tau)`, both the martingale increment sign and the drift sign are negated, pushing $\mathbb{E}[\theta_{n+1}]$ away from $\theta_\ast$.
- **Compiling counterexample**: `Papers.arxiv_2406_14738.wiener_shiftedSGDStepOU_sign_typo_counterexample` and `Papers.arxiv_2406_14738.exists_shiftedSGDStepOU_sign_typo_counterexample` in [`InnovationsCovariance.lean`](Papers/arxiv_2406_14738/InnovationsCovariance.lean) construct an explicit linear Ornstein–Uhlenbeck process on canonical Wiener space (`stdWienerInfinitePi` driven by `gluedWienerProcess`, with $\theta_\ast = \sigma = \tau = c_1 = c_2 = 1$, $n = 1$, $u_0 = 100$) satisfying all standing assumptions, and prove that the literal Eq. (23) update at $\theta_n = \theta_\ast$ satisfies $\mathbb{E}[\theta_{n+1}^{\mathrm{literal}}] < \theta_\ast$ and $\mathbb{E}[\theta_{n+1}^{\mathrm{literal}}] \ne \mathbb{E}[\mathrm{shiftedSGDStepOU}]$.
- **Formalization repair**: `shiftedSGDStepOU` in [`Defs.lean`](Papers/arxiv_2406_14738/Defs.lean) implements the sign-corrected update, verified to coincide with the 1D OU specialization of `shiftedSGDStep` in `shiftedSGDStep_oneDim_ou` ([`ErgodicAndSGD.lean`](Papers/arxiv_2406_14738/ErgodicAndSGD.lean)) and to match the drift-plus-noise expansion Eq. (31a) in `IsLinearOU.shiftedSGDStepOU_eq_drift_add_noise` ([`BrownianLimit.lean`](Papers/arxiv_2406_14738/BrownianLimit.lean)).

#### 2. Transpose order inside the Kalman gain innovation covariance (`draft_v1.tex`, Section 4, Eq. (37))

- **Compiled source expression**:
  $$K_n := \Sigma_n F(X_{t_n}^\dagger, \tilde U_n)^{\mathrm{T}} \left(F(X_{t_n}^\dagger, \tilde U_n)^{\mathrm{T}} \Sigma_n F(X_{t_n}^\dagger, \tilde U_n) + \frac{\sigma}{\tau} I\right)^{-1}.$$
- **Note**: With $H_n = F(X_{t_n}^\dagger, \tilde U_n) \in \mathbb{R}^{d \times d_\theta}$ and $\Sigma_n \in \mathbb{R}^{d_\theta \times d_\theta}$ (Section 1), $H_n^{\mathrm{T}} \Sigma_n H_n$ is not well-typed unless $d = d_\theta$, and even when $d = d_\theta$ the inner product $\Sigma_n H_n^{\mathrm{T}} (\cdots)^{-1}$ requires the $d \times d$ innovation covariance $H_n \Sigma_n H_n^{\mathrm{T}} + \frac{\sigma}{\tau} I_d$ rather than $H_n^{\mathrm{T}} \Sigma_n H_n + \frac{\sigma}{\tau} I$.
- **Compiling counterexample**: `Papers.arxiv_2406_14738.exists_kalmanGain_transpose_typo_counterexample` in [`KalmanFilter.lean`](Papers/arxiv_2406_14738/KalmanFilter.lean) provides explicit $2 \times 2$ matrices $\Sigma \succ 0$ and $H$ with $\sigma = \tau = 1$ satisfying all standing hypotheses, proving that the literal expression $K_{\mathrm{literal}} = \Sigma H^{\mathrm{T}}(H^{\mathrm{T}} \Sigma H + \frac{\sigma}{\tau} I)^{-1}$ differs from `unbiasedKalmanGain H covMat σ τ` and violates the defining gain equation $K (H\Sigma H^{\mathrm{T}} + \frac{\sigma}{\tau} I) = \Sigma H^{\mathrm{T}}$.
- **Formalization repair**: `unbiasedKalmanGain` in [`Defs.lean`](Papers/arxiv_2406_14738/Defs.lean) uses the dimensionally consistent Kalman gain $\Sigma_n H_n^{\mathrm{T}}(H_n \Sigma_n H_n^{\mathrm{T}} + \frac{\sigma}{\tau} I_d)^{-1}$ via `ProbabilityTheory.kalmanFilterGain`, preserving positive definiteness (`posDef_unbiasedKalmanRun_snd`) and yielding the precision recursion `inv_unbiasedKalmanRun_snd_eq` in [`KalmanFilter.lean`](Papers/arxiv_2406_14738/KalmanFilter.lean).

#### 3. Integration variable notation in the weighted innovation integral (`draft_v1.tex`, Section 2, Eq. (14))

- **Compiled source expression**: Line 149 writes $\int_0^t \alpha_s U_s^\dagger (\mathrm{d}U_s^\dagger + \theta_t U_s^\dagger\,\mathrm{d}s)$ (whose drift under Eq. (9) would be $\int_0^t \alpha_s (\theta_t - \theta_\ast)(U_s^\dagger)^2\,\mathrm{d}s$).
- **Note**: Line 151 immediately characterizes the martingale property (for $t \in (0, T]$) by $\theta_s = \theta_\ast$ for all $s \in [0, T]$, confirming that the time-varying parameter inside the $s$-integral is $\theta_s$ rather than $\theta_t$. The formalization (`weightedInnovationDrift`, `weightedInnovationIntegral`, and `martingale_weightedInnovationIntegral_iff` in [`Defs.lean`](Papers/arxiv_2406_14738/Defs.lean) and [`LinearOUSolutions.lean`](Papers/arxiv_2406_14738/LinearOUSolutions.lean)) uses $\theta_s$ inside the $s$-integral consistently with line 151.

## Source & Attribution

- **Title**: *Parameter estimation for partially observed second-order diffusion processes*
- **Author(s)**: Jan Albrecht, Sebastian Reich
- **Copyright**: Copyright © 2025 Jan Albrecht, Sebastian Reich (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2406.14738 (`arXiv:2406.14738v2`); arXiv stat.ME (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

- **Canonical Upstream Carriers**: Models second-order SDEs, Skorokhod convergence, and filters directly on `ProbabilityTheory.IsBrownianReal`, `TauCeti.Probability.IsFilteredPreBrownianReal`, `TauCeti.Probability.IsFilteredPreBrownianReal.itoIntegral`, `ProbabilityTheory.integratedBrownian`, `ProbabilityTheory.ornsteinUhlenbeckPathwise`, `ProbabilityTheory.stdWienerInfinitePi`, `ProbabilityTheory.gluedWienerProcess`, `ProbabilityTheory.SkorokhodSpace ℝ`, `ProbabilityTheory.TendstoInFiniteDimDist`, `MeasureTheory.TendstoInDistribution`, `ProbabilityTheory.kalmanFilterGain`, `ProbabilityTheory.kalmanMeasUpdateCov`, `ProbabilityTheory.gaussianReal`, `EuclideanSpace ℝ (Fin d)`, and `Matrix (Fin d) (Fin d_θ) ℝ`.
- **Empirical Simulation Scope Boundary**: All theoretical definitions, equations, reductions, ergodic least-squares properties, motivating Ornstein–Uhlenbeck proofs (including continuous/discrete martingale characterizations, $L^1$ limits, Skorokhod $J_1$ weak convergence, and $O(\tau^3)$ remainder bounds), unbiased SGD properties, Kalman filter analysis, general stationary-measure cubic-damping dynamics/Fisher positivity, and modified negative log-likelihood results in Sections 1–6 of `draft_v1.tex` are formalized under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). The numerical Monte Carlo simulation runs ($\tau = 0.025$, $h = \tau/100$, $N = 10^5$, $\theta_0 = 2$, $m_{\mathrm{prior}} = 2$, $\Sigma_{\mathrm{prior}} = 6$) and plotted simulation trajectories in Section 5 / Figure 1 (`figure_SGD_Kalman.eps`) are empirical numerical experiments outside the mathematical proof scope.
- **Source Formula Discrepancies**: Two formula discrepancies in `draft_v1.tex`—the sign inside the 1D shifted OU update in Eq. (23) and the transpose order inside the Kalman gain innovation covariance in Eq. (37)—plus the $\theta_t \to \theta_s$ dummy index in Eq. (14) are amended in the formalized definitions and documented in `## Formalization Notes` (with compiling counterexamples for Eqs. (23) and (37)).

## Module Map

| Module | Source Coverage | Main Contents |
|:--- |:--- |:--- |
| [`Defs.lean`](Papers/arxiv_2406_14738/Defs.lean) | Sections 1–6 (Eqs. 1–39) | `IsSecondOrderSDE`, `IsSecondOrderRefProcess`, `ergodicLeastSquares`, `fisherInfoMatrix`, `velHalfApprox`, `velCenteredApprox`, `standardSGDStep`, `IsLinearOU`, `shiftedSGDStep`, `shiftedSGDStepAlt`, `unbiasedKalmanGain`, `unbiasedKalmanRun`, `cubicDampingDrift`, `cubicDampingBasis`, `modifiedNegLogLik` |
| [`ErgodicAndSGD.lean`](Papers/arxiv_2406_14738/ErgodicAndSGD.lean) | Sections 1 & 3 | First-order reduction, Fisher matrix symmetry / PSD / PD characterization, ergodic least-squares unique minimizers (with and without realizability), 1D OU SGD specializations, $O(\tau)$ comparison of `shiftedSGDStep` vs `shiftedSGDStepAlt` |
| [`KalmanFilter.lean`](Papers/arxiv_2406_14738/KalmanFilter.lean) | Section 4 (Eqs. 36–37) | Gain-innovation identity, precision-scaled step, PD preservation, closed-form precision sum, $1/t_k$ eigenvalue decay under empirical and ergodic Fisher bounds, $\sigma$-absorption invariance, Eq. (37) transpose counterexample |
| [`CubicDampingAndMLE.lean`](Papers/arxiv_2406_14738/CubicDampingAndMLE.lean) | Sections 5 & 6 (Eqs. 38–39) | Cubic-damping Fisher strict PD and unique ergodic minimizer for arbitrary finite non-degenerate and stationary probability measures (`posDef_fisherInfoMatrix_cubicDamping_of_stationary`, `cubicDamping_ergodicLeastSquares_unique_minimizer_of_stationary`) plus constructive `cubicDampingTestMeasure` witness, `modifiedNegLogLik` directional derivatives in $\theta$ and $\sigma$, unique global minimizers, least-squares equivalence, $\theta = 0$ link to `diffusionEstimator` |
| [`LinearOUSolutions.lean`](Papers/arxiv_2406_14738/LinearOUSolutions.lean) | Section 2 (Eqs. 9–17, 21, 25) | Zero-drift and general-drift OU solutions, continuous-time and discrete true-velocity innovation martingales, `martingale_weightedInnovationIntegral_iff`, weighted-drift uniqueness, Brownian and integrated-Brownian decompositions, filtered OU Wiener witness |
| [`TrueVelInnovationLimit.lean`](Papers/arxiv_2406_14738/TrueVelInnovationLimit.lean) | Section 2 (Eqs. 15–16) | General-$\theta_\ast$, general-$U_0$, arbitrary continuous $\theta : [0, T] \to \mathbb{R}$ discrete true-velocity martingale-plus-drift decomposition, expectation limit, $L^1(P)$ stochastic-integral convergence (`IsLinearOU.tendsto_trueVelSGDSum_L1`), full `Martingale` iff characterization (`IsLinearOU.martingale_limit_trueVelSGDSum_iff`), and Wiener witness |
| [`StandardSGDBias.lean`](Papers/arxiv_2406_14738/StandardSGDBias.lean) | Section 2 (Eqs. 18–22, 26–27) | Integrated Brownian variance $\tau^3/3$ and cross-moment $\tau^2/2$, discrete innovation $L^2$ convergence, persistent $\tau\sigma/2$ and continuum $T\sigma/2$ bias of standard SGD |
| [`InnovationsCovariance.lean`](Papers/arxiv_2406_14738/InnovationsCovariance.lean) | Section 2 (Eqs. 23–29) | $\tilde\Xi_n \sim \mathcal{N}(0, 2/3)$, lag-1 covariance $1/6$, independence for lag $> 1$ and from $\tilde U_n$, unbiasedness of shifted SGD at $\theta_\ast = 0$, Eq. (23) sign counterexample |
| [`DiffusionEstimator.lean`](Papers/arxiv_2406_14738/DiffusionEstimator.lean) | Section 2 (Eq. 33) | Unbiasedness and $O(1/N)$ MSE ($6\sigma^2/N$) of $\sigma_N$ in 1D and normalized $\sigma_N/d$ in $\mathbb{R}^d$, motivating OU and `IsSecondOrderSDE` / `IsSecondOrderRefProcess` Wiener witnesses |
| [`BrownianLimit.lean`](Papers/arxiv_2406_14738/BrownianLimit.lean) | Section 2 (Eqs. 30–32) | Skorokhod $D([0, \infty), \mathbb{R})$ locally uniform / a.s. $J_1$ / `TendstoInDistribution` / `TendstoInFiniteDimDist` / $O(\tau)$ $L^2$ limit of $Z_t$, general-drift $\mathrm{Var}(\tilde\Xi_n) \to 2/3$ carryover, Eq. (31) $O(\tau^2)$ & $O(\tau^3)$ remainder and velocity-shift bounds, nonzero-drift Wiener witness |

## Building & Checking

```bash
lake build
lake exe axioms --root Papers
```
