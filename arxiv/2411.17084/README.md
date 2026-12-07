# Upper and lower bounds on the subgeometric convergence of adaptive Markov chain Monte Carlo

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

The notes below record mathematical statement discrepancies identified in the compiled LaTeX source of Austin Brown and Jeffrey S. Rosenthal, *Upper and lower bounds on the subgeometric convergence of adaptive Markov chain Monte Carlo* (`arXiv:2411.17084`, `arXiv math.ST (2026)`, publication date `2026-06-18`, `subgeometric_adaptive_mcmc.tex`, compiled lines 62–1495).

None.

## Source & Attribution

- **Title**: *Upper and lower bounds on the subgeometric convergence of adaptive Markov chain Monte Carlo*
- **Author(s)**: Austin Brown, Jeffrey S. Rosenthal
- **Copyright**: Copyright © 2026 Austin Brown, Jeffrey S. Rosenthal (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2411.17084 (`arXiv:2411.17084v3`); arXiv math.ST (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

- **Locked LaTeX source**: `subgeometric_adaptive_mcmc.tex` (compiled lines 62–1495 ending at `\end{document}`, publication date `2026-06-18`)
- **Umbrella module**: [`Papers/arxiv_2411_17084.lean`](Papers/arxiv_2411_17084/) (`Papers.arxiv_2411_17084`)
- **Axioms**: Lean 4 under standard Lean axioms only (`propext`, `Classical.choice`, `Quot.sound`); zero `sorry`s and zero external axioms.

## Scope

This formalization covers every analytical definition, regularity assumption, intermediate lemma, proposition, theorem, corollary, and algorithm example in Sections 2–6 and the Appendix of Austin Brown and Jeffrey S. Rosenthal, *Upper and lower bounds on the subgeometric convergence of adaptive Markov chain Monte Carlo* (`arXiv:2411.17084`):

- **Adaptive MCMC trajectory framework & measurable optimal coupling selection** (Section 2 `\label{section:prelim}` and Appendix Proposition 11 `\label{prop:measurable_selection}`).
- **Subgeometric rate integral $H_{w_0, \phi}$, generalized inverses, Douc–Fort–Moulines–Soulier rate shifts, and small-set drift reductions** (Section 3 and Appendix Lemmas 12–13 `\label{lemma:H_properties}`).
- **General total variation and weak-convergence subgeometric lower bounds** across arbitrary adaptation plans, including polynomial and log-subgeometric specializations and subsequence lower bounds for non-integrable Lyapunov functions (Section 3 `\label{section:lower_bounds}`, Examples 2–3).
- **Quantitative diminishing adaptation, simultaneous subgeometric drift, simultaneous local Doeblin contraction, quantitative convergence rate upper bounds, and two-sided convergence sandwiches** (Section 4 `\label{section:upper_bounds}`, Definitions 5–7).
- **Adaptive unadjusted Langevin algorithm (ULA)** on multivariate Student's $t$ targets (Section 3 Example 5 `\label{section:ula}`).
- **Adaptive independent Metropolis–Hastings (IMH) sampler** on $[0, \infty)$ with exponential target and lighter-tailed exponential proposals, including both lower and upper subgeometric bounds and an explicit non-constant state-dependent adaptive plan witness (Section 5 `\label{section:toy_example}`).
- **Adaptive random-walk Metropolis (RWM) algorithm** on $\mathbb{R}^d$ with subexponential target potentials and bounded positive-definite covariance proposals, including sample covariance Welford recursion, uniform Frobenius total-variation Lipschitzness, local Doeblin minorization, simultaneous Lyapunov drift, stretched-exponential lower and upper bounds, and an explicit non-constant adaptive covariance witness (Section 6 `\label{section:adaptive_rwm}`, Proposition 14).

Numerical floating-point tables and the schematic illustration are not evaluated numerically; exact symbolic rate formulas, radical/exponential identities, and concrete non-constant adaptive witnesses are formally proved in their place.

## Mathematical Carriers

All constructions operate directly on canonical `Mathlib`, `TauCeti`, and `PaperLib` types:

- **State & parameter spaces**: Polish spaces (`[PolishSpace X]`, `[PolishSpace Y]`), finite-dimensional Euclidean spaces `EuclideanSpace ℝ (Fin d)`, and spectral-box symmetric positive-definite matrices (`Matrix (Fin d) (Fin d) ℝ`, `Matrix.PosDef`, Frobenius norm from `TauCeti.Analysis.Matrix.Frobenius`).
- **Markov kernels & adaptive processes**: `ProbabilityTheory.Kernel`, `ProbabilityTheory.IsMarkovKernel`, `ProbabilityTheory.Kernel.Invariant`, Ionescu–Tulcea trajectory laws (`ProbabilityTheory.Kernel.traj` and `TauCeti.Probability.Kernel.IonescuTulcea.Traj`), and `ProbabilityTheory.gaussianReal`.
- **Total variation, couplings & optimal transport**: Probability-scale total variation (`MeasureTheory.tvDist μ ν / 2` under `[MeasurableEq X]`), bounded Wasserstein distance via `TauCeti.MeasureTheory.OptimalTransport` (`wassersteinDist`, `IsCoupling`, Strassen's coupling tail inequality), Kuratowski–Ryll-Nardzewski selection (`TauCeti.MeasureTheory.MeasurableSpace.Selection`), Suslin probability space structure (`PaperLib.MeasureTheory.Constructions.SuslinProbability`), and maximal / minorization couplings (`PaperLib.Probability.Coupling.{MaximalCoupling,PseudoMinorization,DoeblinMinorization}`).

## Module Organization and Source Mapping

| Module | Source Sections & Labels | Principal Formalized Content |
|:--- |:--- |:--- |
| [`Preliminaries.lean`](Papers/arxiv_2411_17084/Preliminaries.lean) | Sec. 2, Appendix `\label{prop:measurable_selection}` | Probability TV and bounded Wasserstein distances, Strassen coupling tail inequality, `AdaptationPlan`, Ionescu–Tulcea `adaptiveLaw` and `adaptiveMarginal`, `frozenAdaptationPlan`, measurable optimal coupling selection (`prop_measurable_selection`, `exists_optimalTVCouplingKernel`) |
| [`SubgeometricRate.lean`](Papers/arxiv_2411_17084/SubgeometricRate.lean) | Sec. 3 rate integral, Appendix `\label{lemma:H_properties}`, `\label{lemma:simult_subgeo_drift}` | Rate integral `subgeomRateIntegral` $H_{w_0, \phi}$ and inverse `subgeomRateInv`, concavity monotonicity (`lemma_H_properties`), Douc–Fort–Moulines–Soulier rate derivative & shift `dfmsShift`, generalized inverse `genInv`, small-set drift reduction (`lemma_simult_subgeo_drift`), polynomial & `logSubgeomPhi` formulas |
| [`LowerBounds.lean`](Papers/arxiv_2411_17084/LowerBounds.lean) | Sec. 3 (`\label{section:lower_bounds}`, Examples 2–3) | Inductive Lyapunov moment bounds, general TV lower bound (`theorem_lb_with_target_tails`), polynomial & log-subgeometric specializations (`example_polynomial_tv_lb`, `example_subgeometric_tv_lb`), Strassen weak-convergence lower bounds (`theorem_weak_lb_with_target_tails`, `boundedWassersteinDist_sInf_ge_of_target_tails`), subsequence lower bounds (`theorem_tv_lb`, `theorem_weak_lb`) |
| [`AdaptiveULA.lean`](Papers/arxiv_2411_17084/AdaptiveULA.lean) | Sec. 3 Example 5 | Multivariate Student's $t$ target measure `studentTMeasure`, adaptive ULA Gaussian kernel `ulaKernel`, polynomial Lyapunov function `studentTLyapunov`, uniform drift bound `ula_lyapunov_drift_le`, polynomial lower bounds (`example_adaptive_ula_lower_bound`, `example_adaptive_ula_tv_lower_bound`) |
| [`AdaptiveConditions.lean`](Papers/arxiv_2411_17084/AdaptiveConditions.lean) | Sec. 4 Definitions 5–7 (`\eqref{eq:da}`, `\eqref{eq:sim_subgeo_drift}`, `\eqref{eq:local_contractive}`) | `IsQuantDiminishingAdaptive` (with Lipschitz/a.s. decay criterion), `HasSimulSubgeomDrift`, `IsSimulLocallyContracting` (with Doeblin minorization criterion), finite-horizon trajectory drift & freezing TV coupling (`probTVDist_adaptiveMarginal_frozen_le`) |
| [`PairChainMarkov.lean`](Papers/arxiv_2411_17084/PairChainMarkov.lean) | Sec. 4 proof of Theorem 8 (lines 729–768) | Homogeneous pair-chain trajectory laws `homogTraj`, strong-Markov prefix/shift disintegration, diagonal absorption, truncated first hit `truncHit`, successive visit times `visitTime`, inter-visit gap times `gapTime` |
| [`UpperBounds.lean`](Papers/arxiv_2411_17084/UpperBounds.lean) | Sec. 4 | Fixed-parameter Douc–Fort–Moulines–Soulier subgeometric coupling bound (`probTVDist_kernelAt_pow_invariant_le`), quantitative adaptive MCMC upper bound (`theorem_adapt_ub`), two-sided TV and bounded-Wasserstein convergence sandwiches (`probTVDist_sandwich_of_adapt_ub`, `boundedWassersteinDist_sandwich_of_adapt_ub`) |
| [`IMHSampler.lean`](Papers/arxiv_2411_17084/IMHSampler.lean) | Sec. 5 (`\label{section:toy_example}`, `\eqref{eq:mhi}`) | Exponential target `imhTargetMeasure`, IMH kernel `imhKernel` and stationarity, exponential-moment identity (`imh_exp_accept_integral_eq`), uniform drift bound, polynomial lower bounds (`proposition_lb_imh`, `proposition_lb_imh_tv`, `proposition_lb_imh_boundedWasserstein`) |
| [`IMHSamplerUpper.lean`](Papers/arxiv_2411_17084/IMHSamplerUpper.lean) | Sec. 5 | Global state-uniform TV Lipschitzness (`probTVDist_imhKernel_le`), simultaneous subgeometric drift and local Doeblin contraction, quantitative polynomial upper bound (`proposition_adaptive_mhi_ub`), non-constant state-dependent adaptive plan witness (`imhStateAdaptivePlan_sandwich`) |
| [`Potential.lean`](Papers/arxiv_2411_17084/Potential.lean) | Sec. 6 | Hessian Frobenius regularity and gradient-cone alignment `IsSubexponentialPotential`, normalized target measure `rwmTargetMeasure`, canonical smooth subexponential power potential witness `smoothPowerPotential` |
| [`RWMKernel.lean`](Papers/arxiv_2411_17084/RWMKernel.lean) | Sec. 6 (`\eqref{eq:rwm}`, `\eqref{assumption:gamma_eigenvalues}`, `\eqref{eq:sample_covariance}`) | Compact convex spectral-box parameter space `CovParam`, sample covariance Welford recursion `sampleCov_succ_eq`, Gaussian RWM kernel `rwmKernel`, detailed-balance stationarity `invariant_rwmKernel_rwmTargetMeasure` |
| [`RWMKernelRegularity.lean`](Papers/arxiv_2411_17084/RWMKernelRegularity.lean) | Sec. 6 (lines 1344–1377) | Centered Gaussian density $L^1$ sensitivity bound (`gaussianPDF_sub_abs_integral_le`), uniform Frobenius TV Lipschitzness (`probTVDist_rwmKernel_le`), simultaneous local Doeblin minorization (`isSmallSetDoeblinMinorized_rwmKernel_closedBall`) |
| [`RWMDriftHelpers.lean`](Papers/arxiv_2411_17084/RWMDriftHelpers.lean) | Sec. 6 proof of Lemma 13 (lines 1167–1282) | Global exponential integrability under `rwmKernel`, compact-ball uniform drift bound, local quadratic Taylor expansion of $\exp(\alpha(U(x + \gamma^{1/2}\xi) - U(x)))$ |
| [`RWMLyapunov.lean`](Papers/arxiv_2411_17084/RWMLyapunov.lean) | Sec. 6 | Subgeometric rate function `rwmPhi` $\phi_K(w) = (w + K)/\log(w + K)^{2/m - 2}$ and simultaneous Lyapunov drift lemma (`lemma_adaptive_rwm_lyap`) in both large-$\alpha$ ($\alpha > 1$) and small-$\alpha$ ($\alpha < 1$) regimes |
| [`AdaptiveRWM.lean`](Papers/arxiv_2411_17084/AdaptiveRWM.lean) | Sec. 6 (`\label{proposition:adaptive_rwm_result}`, Proposition 14) | Target tail lower bound (`rwmTargetMeasure_tail_ge`), stretched-exponential bounded-Wasserstein lower bound (`proposition_adaptive_rwm_result`), subgeometric TV and bounded-Wasserstein upper bounds (`proposition_adaptive_rwm_ub_tv`, `proposition_adaptive_rwm_ub`), non-constant adaptive covariance witness (`smoothPowerPotential_adaptive_rwm_bounds`) |

## Verification

From the repository root:

```bash
lake build
lake exe runLinter --no-build
lake exe module-system 'Papers.arxiv_2411_17084'
lake exe axioms --module 'Papers.arxiv_2411_17084'
```
