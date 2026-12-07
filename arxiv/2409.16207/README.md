# Semiparametric Bernstein–von Mises Theorem for Linear Regression with Time Series Innovations (`arXiv:2409.16207v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`, `module` system) formalization of Claudia Kirch, Alexander Meier, Renate Meyer, and Yifu Tang, *"Asymptotic considerations in a Bayesian linear model with nonparametrically modelled time series innovations"* (`arXiv:2409.16207v1`).

## Source & Attribution

- **Title**: *Asymptotic considerations in a Bayesian linear model with nonparametrically modelled time series innovations*
- **Author(s)**: Claudia Kirch, Alexander Meier, Renate Meyer, Yifu Tang
- **Copyright**: Copyright © 2024 Claudia Kirch, Alexander Meier, Renate Meyer, Yifu Tang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2409.16207 (`arXiv:2409.16207v1`); arXiv math.ST (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

---

## Scope

- **Namespace**: All paper-specific declarations live inside `namespace Papers.arxiv_2409_16207`.
- **Completeness**: All mathematical definitions, assumptions (Assumptions 1–5), examples (`§2.1`, `§2.3`, Examples 1–3), counterexample (`§2.3`, Example 4), general semiparametric BvM theorem (`§4`, Theorem 2 & Remark 3), LAN and joint/marginal/Hellinger contraction results (`§4`, Theorems 4, 6, 9 and Lemmas 5, 7, 8), and Appendix A technical lemmas (Lemmas 10–12, Corollary 13, and Lemma 14) in the compiled manuscript (`BvM.tex`) are formalized. Section 3 (Tables 1–2, Figure `AirPassFit.pdf`) contains empirical Monte Carlo simulations and an `R` MCMC AirPassengers case study with no mathematical theorems.
- **Source discrepancies**: Four minor statement- and proof-level discrepancies identified in `arXiv:2409.16207v1` (`BvM.tex:328, 382, 842, 1354-1360, 1385`) have verified Lean counterexamples and sharp repairs preserving all main results; see [Formalization Notes](#formalization-notes). In addition, [`MarginalParametric.lean`](Papers/arxiv_2409_16207/MarginalParametric.lean) proves Lemma 8 directly via Tonelli's theorem on `whittleJointPosterior` without passing through the intermediate display typos at `BvM.tex:1085, 1117`.

---

## Module Guide

### Paper Modules (`Papers/arxiv-2409.16207`)

- [`../arxiv-2409.16207.lean`](Papers/arxiv_2409_16207/) — root export module importing all 21 submodules.
- [`Defs.lean`](Papers/arxiv_2409_16207/Defs.lean) — model data (`SpecDom`, `evenExtendSpec`, `specAutocov`, `trueInnovationCov`, `trueObsLaw`), real DFT & Whittle objects (`whittleFreq`, `realDFTMatrix`, `freqDesign`, `freqObs`, `whittleDiag`, `whittleLinearPDFReal`, `whittleLinearLaw`, `whittleFreqLaw`), spectral regularity & Bernstein–Gamma truncation space (`specLipSlope`, `specLipNorm`, `IsSpecC1`, `specTruncSet`), prior & posterior measures (`bernsteinSpecCurve`, `bernsteinGammaPrior`, `truncBernsteinGammaPrior`, `jointTruncPrior`, `whittleJointPosterior`, `whittleMarginalPosterior`, `flatWhittleJointPosterior`), PMLE & concentration sets, and assumptions `IsDesignMatrixAssump`, `HasDesignGramLimit`, `IsSpectralModelAssump`, `IsThetaPriorAssump`, `IsGammaProcessAssump`, `IsDegreePriorAssump`, and `HasBvMLinearModelSetup`.
- [`SpectralSpace.lean`](Papers/arxiv_2409_16207/SpectralSpace.lean) — periodic even extension properties, Toeplitz autocovariance bounds (`posDef_trueInnovationCov`), design-matrix growth consequences (`isLittleO_opNorm_design_exp`, `HasDesignGramLimit.isDesignMatrixAssump`), Lipschitz-norm algebra, `C^1` derivative characterization (`IsSpecC1.specLipSlope_eq_norm_deriv`), Borel measurability and total boundedness of `specTruncSet`, and counterexamples `not_isClosed_specTruncSet` / `not_isCompact_specTruncSet`.
- [`DesignSpectral.lean`](Papers/arxiv_2409_16207/DesignSpectral.lean) — Fourier series representation and Hölder derivative regularity (`IsSpectralModelAssump.exists_holder_deriv`), orthogonality and determinant of `realDFTMatrix`, positive definiteness and spectrum of `whittleDiag`, and frequency-domain Gaussian factorization (`map_freqObs_whittleLinearLaw`, `whittleFreqLaw_eq_map_pi_gaussianReal`).
- [`BernsteinApprox.lean`](Papers/arxiv_2409_16207/BernsteinApprox.lean) — degree-prior properties, `C^1` regularity and Lipschitz-norm stability of `bernsteinSpecCurve`, and optimal $O(k^{-(a-1)/2})$ Lipschitz-norm Kantorovich–Bernstein approximation for spectral densities satisfying `IsSpectralModelAssump f₀ a`.
- [`GaussianKLBounds.lean`](Papers/arxiv_2409_16207/GaussianKLBounds.lean) — matrix congruence spectral bounds (`cfLike_minEigenvalue_ge`, `cfLike_maxEigenvalue_le`, `cfLike_trace_mul_le`), explicit KL divergence and log-likelihood-ratio variance bounds for multivariate Gaussians, and `whittleKLDensity_and_whittleKLVar_le`.
- [`WhittleHellinger.lean`](Papers/arxiv_2409_16207/WhittleHellinger.lean) — exact Gaussian Hellinger bounds (`densityHellingerSq_gaussianPDFReal_bounds`), cubic lower bound `whittleSemiHellingerSq_ge_cube_sup` with Lipschitz equicontinuity on `f₀`, nuisance concentration deduction, and the two `lemma:hellingerFromBelowBvm` errata counterexamples.
- [`UniformGaussianSup.lean`](Papers/arxiv_2409_16207/UniformGaussianSup.lean) — measurability, Dudley entropy-integral bound, `L¹` convergence, and convergence in probability of `nuisanceLinSup` over `nuisanceConcSet`.
- [`GhosalTesting.lean`](Papers/arxiv_2409_16207/GhosalTesting.lean) — product-density average Hellinger distance (`avgHellingerDist`), frequency-coordinate representation of `whittleJointPosterior`, point-to-ball Neyman–Pearson/Birgé Hellinger tests (`exists_point_to_ball_hellinger_test`), and finite-sieve Hellinger tests (`exists_sieve_hellinger_test`).
- [`GhosalNonIID.lean`](Papers/arxiv_2409_16207/GhosalNonIID.lean) — independent non-identically distributed posterior concentration theorem (`tendsto_densityPosterior_of_sieve_covers`, `tendsto_whittleJointPosterior_of_sieve_covers`) proved from KL-neighborhood evidence lower bounds and sieve Hellinger tests.
- [`ToeplitzWhittle.lean`](Papers/arxiv_2409_16207/ToeplitzWhittle.lean) — periodic aliasing identity for `freqTrueCov - whittleDiag`, uniform $O(1/n)$ entrywise Toeplitz approximation, bounded Frobenius norm `‖F_n D_n(f₀) F_nᵀ - Σ_n‖_F^2`, KL bounds, and mutual contiguity `isMutuallyContiguous_trueObsLaw_whittleLinearLaw`.
- [`PriorBernstein.lean`](Papers/arxiv_2409_16207/PriorBernstein.lean) — `IsProbabilityMeasure` for `bernsteinGammaPrior` and `truncBernsteinGammaPrior`, positivity `pos_bernsteinGammaPrior_specTruncSet` via Gamma-process small-ball bounds, growing sieve `bvmJointSieve`, $L^\infty$ covering-number bound `coveringNumber_bvmSpecSieve_le`, and exponential complement-prior decay.
- [`PriorKLNeighborhood.lean`](Papers/arxiv_2409_16207/PriorKLNeighborhood.lean) — KL-ball prior mass lower bounds (`eventually_prior_whittleKLBall_bvmJointSieve_ge`, `eventually_prior_whittleKLBall_ge`) and the truncation-margin erratum counterexample `exists_spectralModel_max_lt_tau_one_not_mem_specTruncSet`.
- [`GeneralBvM.lean`](Papers/arxiv_2409_16207/GeneralBvM.lean) — general semiparametric Bernstein–von Mises theorem (`tendsto_tvDistHalf_marginalThetaPosterior`, Theorem 2) and misspecified-working-likelihood extension (`tendsto_tvDistHalf_marginalThetaPosterior_misspecified`, Remark 3).
- [`SecondOrderCorrectness.lean`](Papers/arxiv_2409_16207/SecondOrderCorrectness.lean) — Gaussian TV equivalence with the Frobenius criterion `‖V_{W;n}^{-1/2} V_{0;n} V_{W;n}^{-1/2} - I_r‖_F → 0`, frequentist law of `whittlePMLE`, and 1-parameter second-order equivalence criterion (`eq_second_order_iff_eq_asym_equiv_one_param`).
- [`Examples.lean`](Papers/arxiv_2409_16207/Examples.lean) — unknown-mean (`meanDesign`), linear-trend and linear-slope (`linearTrendDesign`, `linearSlopeDesign`), and seasonal-trend (`seasonalTrendDesign`) designs, second-order correctness proofs, and the `ex_mean_model` Cesàro identity + counterexample (`exists_freqTrueCov_zero_zero_ne_natCast_mul`).
- [`AR1Counterexample.lean`](Papers/arxiv_2409_16207/AR1Counterexample.lean) — causal AR(1) and MA(1) spectral models, explicit circulant-vs-AR(1) precision corner perturbation, boundary-spike design (`spikeBoundaryDesign`), and failure of second-order correctness (`not_tendsto_tvDistHalf_spikeBoundary_ar1`).
- [`LAN.lean`](Papers/arxiv_2409_16207/LAN.lean) — spectral divergence of `whittlePrecision`, exact score `whittleLANScore ~ N_r(0, I_r)` and PMLE centering identity, uniform remainder control via `UniformGaussianSup`, and Theorem 4 (`whittle_lan_theorem`).
- [`HellingerContraction.lean`](Papers/arxiv_2409_16207/HellingerContraction.lean) — polynomial Hellinger contraction at rate `n^{-s}` (`tendsto_whittleJointPosterior_hellinger_*`, Theorem 6) and nuisance concentration on `nuisanceConcSet` under `whittleLinearLaw` and `trueObsLaw`.
- [`MarginalParametricFlat.lean`](Papers/arxiv_2409_16207/MarginalParametricFlat.lean) — exact Gaussian conditional posterior and `L^∞`-uniform projection bounds for the improper flat-`θ` Whittle posterior (`tendsto_flatWhittleJointPosterior_marginalParametric_*`, Lemma 7).
- [`MarginalParametric.lean`](Papers/arxiv_2409_16207/MarginalParametric.lean) — Tonelli completion-of-square evidence lower bound and parametric-rate marginal contraction for the proper-prior posterior (`tendsto_whittleJointPosterior_marginalParametric_*`, Lemma 8).
- [`MainBvM.lean`](Papers/arxiv_2409_16207/MainBvM.lean) — joint contraction (`th:jointContr`, Theorem 9), main semiparametric Bernstein–von Mises theorem (`eq:bvmLinearModel`, Theorem 1) under both `whittleLinearLaw` and `trueObsLaw`, second-order BvM corollaries and AR(1) counterexample, and joint non-vacuity (`hasBvMLinearModelSetup_linearTrend_ar1`, `exists_hasBvMLinearModelSetup_linearTrend_ar1`).

### Companion Shared Library Module

- [`../../PaperLib/Probability/RandomMeasure/GammaProcess.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Probability/RandomMeasure/GammaProcess.lean) — reusable heterogeneous Gamma processes $\Gamma(\alpha, \beta; \mu)$ on measurable spaces: Gamma Lévy intensity, Laplace functional characterization (`IsGammaProcess`), constructive existence via Poisson Lévy–Itô jump integrals (`gammaProcessLaw`), disjoint-partition independence, residual intensity decomposition, and heterogeneous small-ball lower bounds (`IsGammaProcess.smallBall_lower_bound`, `IsGammaProcess.smallBall_pos`).

---

## Theorem Correspondence (`BvM.tex` → Lean)

| `BvM.tex` (`arXiv:2409.16207v1`) | Section / Label | Lean Declaration(s) |
| :--- | :--- | :--- |
| Model, DFT, Whittle likelihood, truncation & priors | `§2.1–2.2` (`eq:linearModelTS`–`ass:kPrior`) | `trueObsLaw`, `realDFTMatrix`, `whittleLinearLaw`, `specTruncSet`, `truncBernsteinGammaPrior`, `whittleMarginalPosterior`, `HasBvMLinearModelSetup` ([`Defs.lean`](Papers/arxiv_2409_16207/Defs.lean)) |
| Design examples (mean, linear, seasonal) | `§2.1` (`ex_mean_model`, `ex_linear`, `example:sesonality`) | `isDesignMatrixAssump_meanDesign`, `isDesignMatrixAssump_linearTrendDesign`, `isDesignMatrixAssump_seasonalTrendDesign` ([`Examples.lean`](Papers/arxiv_2409_16207/Examples.lean)) |
| Theorem 1 (Semiparametric BvM) | `§2.3` (`eq:bvmLinearModel`) | `tendsto_tvDistHalf_whittleMarginalPosterior_whittleLaw`, `tendsto_tvDistHalf_whittleMarginalPosterior_trueObsLaw` ([`MainBvM.lean`](Papers/arxiv_2409_16207/MainBvM.lean)) |
| Remark / Second-order correctness | `§2.3` (`rem_whittle_ML`, `eq_cov_true`–`eq_asym_equiv`) | `tendsto_tvDistHalf_whittleMarginalPosterior_truePMLECov`, `eq_second_order_iff_eq_asym_equiv_one_param` ([`SecondOrderCorrectness.lean`](Papers/arxiv_2409_16207/SecondOrderCorrectness.lean), [`MainBvM.lean`](Papers/arxiv_2409_16207/MainBvM.lean)) |
| Unknown mean & linear slope (cont.) | `§2.3` (`ex_mean_model`, `ex_linear`) | `tendsto_tvDistHalf_whittleMarginalPosterior_truePMLECov_meanDesign`, `_linearSlope` ([`Examples.lean`](Papers/arxiv_2409_16207/Examples.lean), [`MainBvM.lean`](Papers/arxiv_2409_16207/MainBvM.lean)) |
| AR(1) boundary-spike counterexample | `§2.3` (Example 4, `counterexample_1`) | `not_tendsto_tvDistHalf_whittleMarginalPosterior_truePMLECov_spike_ar1` ([`AR1Counterexample.lean`](Papers/arxiv_2409_16207/AR1Counterexample.lean), [`MainBvM.lean`](Papers/arxiv_2409_16207/MainBvM.lean)) |
| Theorem 2 & Remark 3 (General & misspecified BvM) | `§4` (`th:bvmMultiGeneral`, `rem_BvM_misspecified`) | `tendsto_tvDistHalf_marginalThetaPosterior`, `tendsto_tvDistHalf_marginalThetaPosterior_misspecified` ([`GeneralBvM.lean`](Papers/arxiv_2409_16207/GeneralBvM.lean)) |
| Theorem 4 (Whittle LAN & score tightness) | `§4` (`lemma:LANresult`, `eq:logLikRat0`) | `whittle_lan_theorem`, `hasLaw_whittleLANScore`, `isTight_whittleLANScore_shift` ([`LAN.lean`](Papers/arxiv_2409_16207/LAN.lean)) |
| Lemma 5 (KL-neighborhood prior mass) | `§4.1` (`lemma:prior:neighb`, `eq:priorMassThetaF`) | `eventually_prior_whittleKLBall_bvmJointSieve_ge`, `eventually_prior_whittleKLBall_ge` ([`PriorKLNeighborhood.lean`](Papers/arxiv_2409_16207/PriorKLNeighborhood.lean)) |
| Theorem 6 (Joint Hellinger contraction) | `§4.1` (`lemma:jointHellinger`) | `tendsto_whittleJointPosterior_hellinger_whittleLaw`, `tendsto_whittleJointPosterior_hellinger_trueObsLaw` ([`HellingerContraction.lean`](Papers/arxiv_2409_16207/HellingerContraction.lean)) |
| Lemma 7 (Flat-prior parametric contraction) | `§4.2` (`lemma:marginalParametricFlat`) | `tendsto_flatWhittleJointPosterior_marginalParametric_whittleLaw`, `_trueObsLaw` ([`MarginalParametricFlat.lean`](Papers/arxiv_2409_16207/MarginalParametricFlat.lean)) |
| Lemma 8 (Proper-prior parametric contraction) | `§4.2` (`lemma:marginalParametric`) | `tendsto_whittleJointPosterior_marginalParametric_whittleLaw`, `_trueObsLaw` ([`MarginalParametric.lean`](Papers/arxiv_2409_16207/MarginalParametric.lean)) |
| Theorem 9 (Joint posterior concentration) | `§4.2` (`th:jointContr`) | `tendsto_whittleJointPosterior_thetaConcSet_nuisanceConcSet_whittleLaw`, `_trueObsLaw` ([`MainBvM.lean`](Papers/arxiv_2409_16207/MainBvM.lean)) |
| Appendix A matrix & KL bounds | `App. A` (`lemma:cfLike`, `lemma:KLhelpRealValued`) | `cfLike_*`, `klDiv_and_variance_llr_multivariateGaussian_le`, `whittleKLDensity_and_whittleKLVar_le` ([`GaussianKLBounds.lean`](Papers/arxiv_2409_16207/GaussianKLBounds.lean)) |
| Appendix A Hellinger bounds & lower bound | `App. A` (`lemma:hellingerBoundRealValuedSemiparametric`, `lemma:hellingerFromBelowBvm`) | `densityHellingerSq_gaussianPDFReal_bounds`, `whittleSemiHellingerSq_ge_cube_sup` ([`WhittleHellinger.lean`](Papers/arxiv_2409_16207/WhittleHellinger.lean)) |
| Appendix A uniform Gaussian supremum | `App. A` (`lemma:uniform_convergence`) | `tendsto_measureReal_nuisanceLinSup_ge`, `totallyBounded_specTruncSet` ([`UniformGaussianSup.lean`](Papers/arxiv_2409_16207/UniformGaussianSup.lean), [`SpectralSpace.lean`](Papers/arxiv_2409_16207/SpectralSpace.lean)) |
| Non-vacuity of Theorem 1 | `§2` (`HasBvMLinearModelSetup`) | `hasBvMLinearModelSetup_linearTrend_ar1`, `exists_hasBvMLinearModelSetup_linearTrend_ar1` ([`MainBvM.lean`](Papers/arxiv_2409_16207/MainBvM.lean)) |

## Formalization Notes

This note documents minor mathematical discrepancies encountered when formalizing Claudia Kirch, Alexander Meier, Renate Meyer, and Yifu Tang, *"Asymptotic considerations in a Bayesian linear model with nonparametrically modelled time series innovations"* (`arXiv:2409.16207v1`, `BvM.tex`) in Lean 4 under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). Each item has a verified counterexample and a sharp repair preserving all downstream results in `Papers/arxiv-2409.16207/`.

---

### 1. Truncation upper margin in Theorem 1 and Lemma 5 (`BvM.tex:328, 842`)

- **Source reference**: Theorem 1 (`BvM.tex:328`, `arXiv:2409.16207v1`) and Lemma 5 (`BvM.tex:842`).
- **Discrepancy**: The manuscript states the truncation window condition as $0 < \tau_0 < \min_\omega f_0(\omega) \le \max_\omega f_0(\omega) < \tau_1 < \infty$ (`BvM.tex:328`), and the proof of Lemma 5 (`BvM.tex:842`) asserts that every $f$ sufficiently close to $f_0$ in $\|\cdot\|_L$ lies in $\mathcal{C}_{\tau_0,\tau_1} = \{f \in C^1([0,\pi]) : \|f^{-1}\|_\infty \le \tau_0^{-1},\ \|f\|_L \le \tau_1\}$. Because $\|f\|_L = \|f\|_\infty + \sup_{\omega_1 \neq \omega_2} |f(\omega_1)-f(\omega_2)|/|\omega_1-\omega_2|$ includes the Lipschitz seminorm, $\max_\omega f_0(\omega) < \tau_1$ alone does not ensure $\|f_0\|_L \le \tau_1$ or even $\operatorname{dist}_{\|\cdot\|_L}(f_0, \mathcal{C}_{\tau_0,\tau_1}) = 0$.
- **Lean disproof**: `Papers.arxiv_2409_16207.exists_spectralModel_max_lt_tau_one_not_mem_specTruncSet` in [`PriorKLNeighborhood.lean`](Papers/arxiv_2409_16207/PriorKLNeighborhood.lean#L826) constructs $f_0(\omega) = 1 + \frac{1}{2}\cos\omega$ with $a = 2$, $\tau_0 = 1/4$, $\tau_1 = 7/4$, showing $\tau_0 < f_0(\omega) < \tau_1$ everywhere on $[0,\pi]$, yet $\|f_0\|_L \ge 2 > \tau_1$, $f_0 \notin \mathcal{C}_{\tau_0,\tau_1}$, and $\|f - f_0\|_L \ge 1/4$ for every $f \in \mathcal{C}_{\tau_0,\tau_1}$.
- **Repair**: Replaced $\max_\omega f_0(\omega) < \tau_1$ by the sharp interior condition $\|f_0\|_L < \tau_1$ (`HasBvMLinearModelSetup.lipNorm_lt_tau_one` in [`Defs.lean`](Papers/arxiv_2409_16207/Defs.lean#L1119), which implies $\max_\omega f_0(\omega) < \tau_1$). All prior-mass lower bounds (`eventually_prior_whittleKLBall_ge`), joint Hellinger contraction, joint contraction, and Theorem 1 hold unconditionally under this condition.

---

### 2. Lower bound on the semiparametric Whittle Hellinger distance (`BvM.tex:1354-1360`)

- **Source reference**: Corollary 13 (`BvM.tex:1354-1360`, `arXiv:2409.16207v1`).
- **Discrepancy**: Two issues appear in the stated inequality
  $$d_{n,H}^2((\theta, f), (\theta_0, f_0)) \gtrsim \|f - f_0\|_\infty^3 + \frac{1}{n}\sum_{j=1}^n \bigl(1 - e^{-c|(X_n(\theta-\theta_0))_j|^2}\bigr) + O\!\left(\frac{1}{n}\right):$$
  1. No Lipschitz regularity is assumed on $f_0$ in the corollary statement; without equicontinuity of $f_0$, a narrow continuous bump peaking between adjacent Whittle frequencies can have $d_{n,H}^2 = 0$ while $\|f - f_0\|_\infty = 1/2$ for every $n \ge 1$.
  2. Even when $f_0, f \in \mathcal{C}_{\tau_0,\tau_1}$ are both $C^1$-smooth with $\theta = \theta_0$, oscillating perturbations vanishing at the Whittle grid points give $d_{n,H}^2 = 0 < \|f - f_0\|_\infty^3$, so the grid-discretization remainder $O(1/n)$ on the lower-bound side must be subtracted ($- C_3 / n$), not added ($+ O(1/n)$).
- **Lean disproofs**:
  - `Papers.arxiv_2409_16207.exists_continuous_f0_whittleSemiHellingerSq_zero_of_not_lipschitz` in [`WhittleHellinger.lean`](Papers/arxiv_2409_16207/WhittleHellinger.lean#L909) (continuous $f_0 \in [1/2, 2]$ vanishing off a $1/(4n)$-interval around $\pi/(2n)$ with $f \equiv 1$, yielding $d_{n,H}^2 = 0$ and $\|f - f_0\|_\infty = 1/2$).
  - `Papers.arxiv_2409_16207.exists_specTruncSet_whittleSemiHellingerSq_zero_lt_cube` in [`WhittleHellinger.lean`](Papers/arxiv_2409_16207/WhittleHellinger.lean#L995) (taking $f_0 \equiv 1$ and $f(\omega) = 1 + (2(n+2))^{-1}(1 - \cos(n\omega))$ in $\mathcal{C}_{1/2, 4}$, yielding $d_{n,H}^2 = 0 < \|f - f_0\|_\infty^3$).
- **Repair**: Proved in [`WhittleHellinger.lean`](Papers/arxiv_2409_16207/WhittleHellinger.lean#L662) (`whittleSemiHellingerSq_ge_cube_sup` and `whittleSemiHellingerSq_ge_cube_sup_of_mem_specTruncSet`) under explicit Lipschitz equicontinuity on $f_0$ and with `- C₃ / n` subtracted, which suffices completely for the asymptotic nuisance-concentration deduction `eventually_mem_nuisanceConcSet_of_whittleSemiHellingerDist_le`.

---

### 3. Compactness claim for $(\mathcal{C}_{\tau_0,\tau_1}, \|\cdot\|_\infty)$ (`BvM.tex:1385`)

- **Source reference**: Proof of Lemma 14 (`BvM.tex:1385`, `arXiv:2409.16207v1`).
- **Discrepancy**: The proof invokes separability of a Gaussian process by stating that $(\mathcal{H}, \|\cdot\|_\infty) = (\mathcal{C}_{\tau_0,\tau_1}, \|\cdot\|_\infty)$ is compact. In fact, uniform limits of $C^1([0,\pi])$ functions with bounded Lipschitz norm need only be Lipschitz continuous rather than $C^1$, so $\mathcal{C}_{\tau_0,\tau_1}$ is neither closed nor compact in $(C([0,\pi], \mathbb{R}), \|\cdot\|_\infty)$ whenever $0 < \tau_0$ and $\tau_0 + 2 < \tau_1$.
- **Lean disproofs**: `Papers.arxiv_2409_16207.not_isClosed_specTruncSet` and `Papers.arxiv_2409_16207.not_isCompact_specTruncSet` in [`SpectralSpace.lean`](Papers/arxiv_2409_16207/SpectralSpace.lean#L1041) construct hyperbola-smoothed approximations $g_n(\omega) = \tau_0 + \frac{1}{2}\sqrt{(\omega - \pi/2)^2 + (n+1)^{-2}} \in \mathcal{C}_{\tau_0,\tau_1}$ converging uniformly to the non-differentiable limit $\tau_0 + \frac{1}{2}|\omega - \pi/2| \notin \mathcal{C}_{\tau_0,\tau_1}$.
- **Repair**: Replaced compactness with Borel measurability (`measurableSet_specTruncSet`) and total boundedness / precompactness (`totallyBounded_specTruncSet` in [`SpectralSpace.lean`](Papers/arxiv_2409_16207/SpectralSpace.lean#L1006)), carrying out finite-cover $\delta$-net reductions and dyadic chaining directly on the precompact set in [`UniformGaussianSup.lean`](Papers/arxiv_2409_16207/UniformGaussianSup.lean#L436).

---

### 4. Extraneous factor $n$ in $(\tilde{\Sigma}_n)_{0,0}$ in the unknown-mean example (`BvM.tex:382`)

- **Source reference**: Example 1 (unknown-mean model, cont., `BvM.tex:382`, `arXiv:2409.16207v1`).
- **Discrepancy**: For $\tilde{X}_n = (\sqrt{n}, 0, \ldots, 0)^T$ and the real DFT matrix $F_n$, the first row of $F_n$ has entries $1/\sqrt{n}$, so the $(0,0)$-entry of $\tilde{\Sigma}_n = F_n \Sigma_n F_n^T$ equals $\frac{1}{n}\sum_{s,t} \gamma_0(s-t) = \gamma_0(0) + 2\sum_{l=1}^{n-1}\frac{n-l}{n}\gamma_0(l) = 2\pi f_0(0) + o(1)$, without the leading factor $n$ displayed in `BvM.tex:382`. Consequently, $V_{0;n} = \frac{1}{n}(\tilde{\Sigma}_n)_{0,0}$ satisfies $n V_{0;n} = (\tilde{\Sigma}_n)_{0,0} \to 2\pi f_0(0)$.
- **Lean disproof**: `Papers.arxiv_2409_16207.exists_freqTrueCov_zero_zero_ne_natCast_mul` in [`Examples.lean`](Papers/arxiv_2409_16207/Examples.lean#L207) checks white noise $f_0(\omega) \equiv (2\pi)^{-1}$ (`IsSpectralModelAssump f₀ 2`), where $(\tilde{\Sigma}_n)_{0,0} = 1 \neq n \cdot 1$ for every $n \ge 2$.
- **Repair**: Proved the exact Cesàro identity `freqTrueCov_zero_zero_eq` and `natCast_mul_truePMLECov_meanDesign_eq` in [`Examples.lean`](Papers/arxiv_2409_16207/Examples.lean#L187), yielding the intended convergence `tendsto_n_mul_truePMLECov_meanDesign` and second-order equivalence `tendsto_secondOrder_meanDesign`.
