# Cyclicity Analysis of the Ornstein–Uhlenbeck Process (`arXiv:2409.12102v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Vivek Kaushik, *Cyclicity Analysis of the Ornstein-Uhlenbeck Process* (`arXiv:2409.12102v1`, 2024).

## Scope

- **Namespace**: All paper-specific declarations live strictly inside `namespace Papers.arxiv_2409_12102` across the modular files in `Papers/arxiv_2409_12102/`.
- **Coverage**: Formalizes all 28 numbered theorems and 5 open conjectures across Chapters 2–4, together with the mathematical definitions and derivations of Chapter 1 (cross-correlation, time reparameterization, cyclic signals, Chain of Offsets Model, iterated path integrals, oriented areas, lead matrices, and OU probability flux) and Chapter 5's mathematical discretization formulas (Euler–Maruyama recurrence, empirical shoelace lead matrix, discrete Lyapunov equation, and discrete ergodic lead limit).
  - *Conjecture 1* (Gershgorin radii upper bound) is proved unconditionally (`asymptoticBinomialGershgorinRadius_le_one` and `tendsto_asymptoticBinomialGershgorinRadius`), which in turn makes *Theorem 20* (`exists_tendsto_asymptoticBinomialMaxEig`) and the vanishing first-coordinate part of *Theorem 21* (`tendsto_first_coord_eigenvector_asymptoticBinomialHermitian`) completely unconditional.
  - *Conjectures 2, 3, 4, and 5* are formalized as explicit `Prop` predicates (`AsymptoticBinomialEigenvalueLimitConjecture`, `AsymptoticBinomialPrincipalMinorConjecture`, `AsymptoticBinomialPhaseConjecture`, `MultiSensorSecondRegimeEigenvectorConjecture`), with concrete boundary/base-case theorems (`not_asymptoticBinomialPrincipalMinorConjecture_two`, `asymptoticBinomialPrincipalMinorConjecture_three`, `norm_lt_of_eigenvector_asymptoticBinomialHermitian_three`, `asymptoticBinomialPrincipalMinorConjecture_four`, `norm_lt_of_eigenvector_asymptoticBinomialHermitian_four`, `eigenvalues₀_one_principal_minor_five_lt`).
  - *Non-theorem empirical content*: Numerical simulation figures, heatmaps, scatterplots, and eigenvalue tables in Chapter 1 (§1.1–1.4 illustrations), Chapter 4 (Tables 4.1–4.4), and Chapter 5 (§5.1–5.3 Monte Carlo plots) are empirical illustrations rather than mathematical theorems and are not formalized.
- **Formalization notes**: Ten mathematical discrepancies in the compiled source (including necessary boundary and range repairs in Conjecture 5 and Theorem 27) are documented with compiling Lean counterexamples and amended theorems in `## Formalization Notes`, together with scope notes on Theorem 5 and Conjecture 2.

## Module Map

### Paper Modules (`Papers/arxiv_2409_12102/`)

| Module | Chapter / Section | Contents |
|:--- |:--- |:--- |
| `SignalsAndCOOM.lean` | Ch. 1, §§1.2–1.4.0 | Periodic and full-line cross-correlation, time reparameterization, cyclic signals (`IsCyclicSignal`), periodic/cyclic COOM, greedy cyclic-order recovery and uniqueness up to shift |
| `IteratedIntegralsAndLead.lean` | Ch. 1, §§1.4.1–1.4.6 | Iterated path integrals, oriented areas, linear closure formula + counterexample to eq. (1.17), Gaussian oriented area, continuous/discrete lead matrices, one-harmonic COOM rank-2/eigenpair analysis and exact factor `-2` identity for eq. (1.24), subspace projection eigenpair preservation |
| `ProbFluxAndEulerMaruyama.lean` | Ch. 1 §1.5, Ch. 5 §§5.1–5.2 | OU probability flux $\mathbf{J}(\mathbf{x}) = -\mathbf{Q}\mathbf{S}^{-1}\mathbf{x} p(\mathbf{x})$ and equilibrium characterization, Euler–Maruyama recurrence, empirical shoelace lead matrix, discrete Lyapunov equation, discrete ergodic lead limit + counterexample to eq. (5.2) |
| `MatrixSpectralPrelim.lean` | Ch. 2, §2.1 | Theorems 1–3 (matrix exponential, Hermitian/skew-Hermitian spectra, circulant matrices and DFT orthonormal basis) and simple-top-eigenvector perturbation limits |
| `BirkhoffAndMartingaleSLLN.lean` | Ch. 2, §§2.2–2.3 | Theorem 4 (continuous-time Birkhoff ergodic theorem for semiflows), Kronecker's lemma, discrete and continuous-time $L^2$ martingale strong laws of large numbers |
| `SDEDefs.lean`, `SDEPicardBounds.lean`, `SDEPicardIteration.lean`, `SDEShift.lean`, `SDEMarkov.lean`, `SDEExistenceUniqueness.lean` | Ch. 2, §2.4 | Theorem 5 (strong $L^2$ SDE existence, pathwise uniqueness, Markov property, and diffusion-process conclusion via Picard iteration and Grönwall stability), plus counterexample to the literal drift-only Lipschitz condition in eq. (2.23) |
| `OUMatrixTheory.lean` | Ch. 3 §3.1, Ch. 4 §§4.0–4.1 | Theorem 6 (stationary covariance explicit integral and Lyapunov equation), Foster–Lyapunov matrix drift, Theorem 13 (circulant Hurwitz stability), Theorem 14 (cyclic OU lead matrix explicit formula), perturbed circulant friction and matrix big-O predicates |
| `OUItoWienerBridge.lean`, `OUProcessSolution.lean` | Ch. 3, §3.1 | Bridge between filtered Itô integrals of deterministic integrands and $L^2$ Wiener integrals; Theorem 7 (explicit OU representation and uniqueness) |
| `OUGaussianProcess.lean` | Ch. 3, §3.1 | Theorem 8 (joint Gaussianity of deterministic and stochastic parts and `IsGaussianProcess` for the OU process) |
| `OUMarkovErgodicity.lean`, `OUGaussianMixing.lean`, `OUStatisticsAndStationarity.lean` | Ch. 3, §3.1 | Theorems 9–11 (OU mean, autocovariance, weak and strict stationarity, unique invariant Gaussian law, Foster–Lyapunov drift, Gaussian path-space strong mixing, and Birkhoff ergodicity) |
| `LeadProcessSLLN.lean` | Ch. 3, §3.2 | Theorem 12 (Itô cross-integral, skew-symmetric OU lead process $\mathbf{A}(t)$, martingale term SLLN, and almost-sure convergence $t^{-1}\mathbf{A}(t) \to \frac{1}{2}(\mathbf{B}\mathbf{S} - \mathbf{S}\mathbf{B}^\top)$) |
| `CyclicOUSingleSensor.lean` | Ch. 4, §§4.2–4.3 | Theorems 15–19 (single-sensor explicit lead matrix, first-regime $O(\epsilon^{-2})$ rank-2 expansion and leading eigenvector limit, second-regime $O(\epsilon)$ limit, exact convergent series for $p=2, s=N$, and $N=2, 3$ counterexamples to literal Theorem 19) |
| `AsymptoticBinomialSpectrum.lean` | Ch. 4, §4.3.1 | Binomial lead matrix $\mathbf{A}_N$, Gershgorin radii telescoping formula, unconditional proof of Conjecture 1, spectral symmetry, and Theorem 20 (monotone convergence of $\lambda_1(\mathbf{A}_N)$) |
| `AsymptoticBinomialEigenvector.lean` | Ch. 4, §§4.3.1–4.3.2 | Uniform spectral gap, Conjectures 2–4, Theorem 21 (unconditional $\lim_{N \to \infty} v_{1,1}(\mathbf{A}_N) = 0$, $N=2$ counterexample, spectral-symmetry last-factor reversal, $N=5$ interior-eigenvalue reversal, sharp product equivalence for $N \ge 3$, and unconditional proofs for $N = 3, 4$) |
| `CyclicOUMultiSensors.lean`, `CyclicOUMultiSensorsRegimes.lean` | Ch. 4, §4.4 | Theorems 22–25 and Conjecture 5 (multi-sensor exact lead matrix, repaired first-regime expansion + counterexample to literal eq. (4.49), tridiagonal Toeplitz spectrum and leading eigenvector limit, repaired second-regime expansion + counterexample to literal eq. (4.54)) |
| `CyclicOUAllSensors.lean` | Ch. 4, §4.5 | Theorems 26–28 (all-sensor circulant lead matrix, second-regime leading eigenpair via $\lvert\cot(\pi q(p-1)/N)\rvert$, repaired cyclic-order permutation $\sigma(n) \equiv 1 + (n-1)(p-1) \pmod N$, conjugate-eigenvector permutation, and $N=3$ counterexample to literal Theorem 28) |

### Reusable `PaperLib` Modules

- `PaperLib/LinearAlgebra/Matrix/EigenvectorIdentity.lean` — Denton–Parke–Tao–Zhang eigenvalue–eigenvector identity for finite-dimensional Hermitian matrices, simple-eigenvalue ratio formulas, and two-sided Cauchy-interlacing spectral-gap bounds.
- `PaperLib/LinearAlgebra/Matrix/SkewOuter.lean` — Skew-symmetric outer-wedge matrices (`Matrix.skewOuter`), characteristic-free rank-(0, 2) dichotomy, Euclidean Gram parallelogram area, and Baryshnikov–Schlafly complex eigenpairs.

## Main Theorem Correspondence

| Paper Result | Lean Declaration(s) | Module |
|:--- |:--- |:--- |
| Thm 1 (Matrix Exponential Properties) | `commute_exp_self`, `isUnit_exp_real`, `inv_exp_real`, `exp_transpose_real`, `hasDerivAt_exp_smul_real` | `MatrixSpectralPrelim.lean` |
| Thm 2 (Hermitian / Skew-Hermitian Spectra) | `exists_orthonormalBasis_eigenvectors_of_isHermitian_or_skewHermitian`, `eigenvalue_im_eq_zero_of_isHermitian`, `eigenvalue_re_eq_zero_of_skewHermitian`, `isSymm_eigenvalue_im_eq_zero`, `skewSymm_eigenvalue_re_eq_zero` | `MatrixSpectralPrelim.lean` |
| Thm 3 (Circulant Matrix Properties) | `rowCirculant_mulVec_circulantMode`, `orthonormal_circulantModeEuclidean`, `circulantModeBasis`, `exp_smul_rowCirculant_eq_sum`, `exists_rowCirculant_eq_exp_smul` | `MatrixSpectralPrelim.lean` |
| Thm 4 (Birkhoff's Ergodic Theorem) | `birkhoff_ergodic_semiflow_integrable`, `birkhoff_ergodic_process_memLp`, `birkhoff_ergodic_process_outer` | `BirkhoffAndMartingaleSLLN.lean` |
| Thm 5 (SDE Existence, Uniqueness & Diffusion Property; repaired, see `## Formalization Notes`) | `sde_solution_exists_unique`, `sde_solution_indist`, `isMarkovProcess_of_isSDESolution`, `isDiffusionProcess_of_isSDESolution`, `isDiffusionProcess_natural_of_isSDESolution`, `sde_literal_lipschitz_nonunique_counterexample` | `SDEExistenceUniqueness.lean`, `SDEMarkov.lean`, `SDEShift.lean` |
| Thm 6 (OU Stationary Covariance Formula) | `ouStationaryCov_def`, `integrableOn_ouStationaryCov`, `lyapunov_ouStationaryCov`, `lyapunov_ouStationaryCov_iff` | `OUMatrixTheory.lean` |
| Thm 7 (OU Explicit Representation) | `isSDESolution_ouExplicitProcess`, `ouSDE_solution_unique`, `ouSDE_exists_unique_representation` | `OUProcessSolution.lean` |
| Thm 8 (OU Process is Gaussian) | `isGaussianProcess_ouExplicitProcess`, `isGaussianProcess_ouExplicitProcess_of_hasLaw` | `OUGaussianProcess.lean` |
| Thm 9 (OU Process Statistics) | `ouMean_eq_zero`, `ouAutocov_formula`, `ouSecondMoment_eq_ouAutocov` | `OUStatisticsAndStationarity.lean` |
| Thm 10 (OU Process Stationarity) | `ouAutocov_add_right`, `ouAutocov_add_left`, `ouAutocov_shift_invariant`, `hasLaw_ouExplicitProcess_eval`, `ouExplicitProcess_strictlyStationary` | `OUStatisticsAndStationarity.lean` |
| Thm 11 (OU Process Ergodicity) | `ouProcess_ergodic_theorem`, `ouExplicitProcess_birkhoff_outer`, `strongMixing_ouPathShift_of_stationary_gaussian`, `isErgodicSemiflow_ouPathShift_of_stationary_gaussian` | `OUStatisticsAndStationarity.lean`, `OUGaussianMixing.lean`, `OUMarkovErgodicity.lean` |
| Thm 12 (Lead Process SLLN Identity) | `ouLeadProcess_slln`, `ouLeadProcess_slln_apply`, `ouLeadProcess_slln_of_isSDESolution` | `LeadProcessSLLN.lean` |
| Thm 13 (Cyclic OU Friction Stability) | `isHurwitzStable_neg_rowCirculant_iff`, `isHurwitzStable_neg_perturbedCirculantFriction` | `OUMatrixTheory.lean` |
| Thm 14 (Cyclic OU Lead Matrix Formula) | `map_ofReal_ouStationaryCov_rowCirculant`, `map_ofReal_ouLeadMatrix_rowCirculant` | `OUMatrixTheory.lean` |
| Thm 15 (Single-Sensor Lead Matrix) | `map_ofReal_ouLeadMatrix_singleProp_singleSensor` | `CyclicOUSingleSensor.lean` |
| Thm 16 (Single-Sensor First Regime Expansion) | `isMatrixBigOAtTop_singleSensor_firstRegime` | `CyclicOUSingleSensor.lean` |
| Thm 17 (Single-Sensor First Regime Eigenvector) | `rank_singleSensorFirstRegimeApprox`, `map_ofReal_singleSensorFirstRegimeApprox_mulVec`, `tendsto_singleSensor_firstRegime_leading_eigenvector` | `CyclicOUSingleSensor.lean` |
| Thm 18 (Single-Sensor Second Regime Expansion) | `isMatrixBigOZeroRight_singleSensor_secondRegime` | `CyclicOUSingleSensor.lean` |
| Thm 19 (Special Case $p=2, s=N$; repaired, see `## Formalization Notes`) | `singleSensorSecondRegimeLimit_last_entry_eq_tsum`, `singleSensorSecondRegimeTerm_leading_eq_neg_asymptoticBinomialSkew`, `singleSensorSecondRegime_fin_two_counterexample`, `singleSensorSecondRegime_fin_three_counterexample` | `CyclicOUSingleSensor.lean` |
| Conj 1 (Gershgorin Radii Bound; proved unconditionally) | `asymptoticBinomialGershgorinRadius_le_one`, `tendsto_asymptoticBinomialGershgorinRadius` | `AsymptoticBinomialSpectrum.lean` |
| Thm 20 (Largest Eigenvalue Convergence) | `monotone_asymptoticBinomialMaxEig`, `asymptoticBinomialMaxEig_le_one`, `exists_tendsto_asymptoticBinomialMaxEig` | `AsymptoticBinomialSpectrum.lean` |
| Conj 2–4 (Spectrum & Phase Conjectures) | `AsymptoticBinomialEigenvalueLimitConjecture`, `AsymptoticBinomialPrincipalMinorConjecture`, `AsymptoticBinomialPhaseConjecture` | `AsymptoticBinomialEigenvector.lean` |
| Thm 21 (Leading Eigenvector Moduli; repaired, see `## Formalization Notes`) | `tendsto_first_coord_eigenvector_asymptoticBinomialHermitian`, `norm_lt_iff_prod_lt_of_eigenvector_asymptoticBinomialHermitian`, `not_asymptoticBinomialPrincipalMinorConjecture_two`, `sub_eigenvalues₀_last_lt_of_principalMinorConjecture`, `norm_lt_of_eigenvector_asymptoticBinomialHermitian_three`, `norm_lt_of_eigenvector_asymptoticBinomialHermitian_four`, `eigenvalues₀_one_principal_minor_five_lt` | `AsymptoticBinomialEigenvector.lean` |
| Thm 22 (Multi-Sensor Lead Matrix) | `map_ofReal_ouLeadMatrix_multiSensor` | `CyclicOUMultiSensors.lean` |
| Thm 23 (Multi-Sensor First Regime; repaired, see `## Formalization Notes`) | `isMatrixBigOAtTop_ouLeadMatrix_multiSensor`, `multiSensorFirstRegimeLiteral_counterexample` | `CyclicOUMultiSensors.lean` |
| Thm 24 (Multi-Sensor First Regime Eigenvector) | `multiSensorFirstRegimeCoeff_mulVec_tridiagMode`, `tendsto_multiSensor_firstRegime_leading_eigenvector` | `CyclicOUMultiSensorsRegimes.lean` |
| Thm 25 (Multi-Sensor Second Regime; repaired, see `## Formalization Notes`) | `isMatrixBigOZeroRight_ouLeadMatrix_multiSensor`, `multiSensorSecondRegimeLimitLiteral_counterexample` | `CyclicOUMultiSensorsRegimes.lean` |
| Conj 5 (Multi-Sensor Second Regime Eigenvector; repaired, see `## Formalization Notes`) | `MultiSensorSecondRegimeEigenvectorConjecture`, `multiSensorSecondRegimeEigenvectorConjectureLiteral_false` | `CyclicOUMultiSensorsRegimes.lean` |
| Thm 26 (All-Sensor Lead Matrix) | `map_ofReal_ouLeadMatrix_allSensor`, `exists_rowCirculant_ouLeadMatrix_allSensor` | `CyclicOUAllSensors.lean` |
| Thm 27 (All-Sensor Second Regime Eigenvector; repaired, see `## Formalization Notes`) | `tendsto_norm_allSensorLeadEig_zeroRight`, `eventually_leading_eigenpair_allSensor`, `allSensor_fin_two_counterexample` | `CyclicOUAllSensors.lean` |
| Thm 28 (All-Sensor Cyclic Order Permutation; repaired, see `## Formalization Notes`) | `strictMono_argIco_circulantMode_cyclicOrderPerm`, `strictMono_argIco_circulantMode_neg_cyclicOrderPermConj`, `cyclicOrderPermLiteral_counterexample` | `CyclicOUAllSensors.lean` |

## Formalization Notes

This section records mathematical discrepancies encountered in the compiled LaTeX source of Vivek Kaushik, *Cyclicity Analysis of the Ornstein-Uhlenbeck Process* (`arXiv:2409.12102v1`, `kaushikthesis2024.tex`), together with the exact compiled locations, Lean 4 counterexamples under the paper's standing assumptions, and amended statements formalized in `Papers/arxiv_2409_12102/`.

### 1. Chapter 1, §1.4.2, eq. (1.17) (`Chapter1/ch1-intro.tex:274–300`)

- **Compiled statement**: For a non-closed signal $\mathbf{x} : [a, b] \to \mathbb{R}^N$, the linear closure $\widetilde{\mathbf{x}}$ concatenating $\mathbf{x}$ with the straight line segment from $\mathbf{x}(b)$ to $\mathbf{x}(a)$ is claimed to satisfy
  $$A_{m,n}(\widetilde{\mathbf{x}}) = \frac{1}{2} \int_a^b \left(x_m(t) x_n'(t) - x_n(t) x_m'(t)\right)\,dt.$$
- **Note**: In the integration on $\left[\frac{a+b}{2}, b\right]$ (`ch1-intro.tex:294–297`), the cross-terms from the closing line segment do not cancel; the segment contributes $\frac{1}{2}\left(x_m(b) x_n(a) - x_n(b) x_m(a)\right)$, which vanishes only when $\mathbf{x}(a)$ and $\mathbf{x}(b)$ are collinear with the origin (in particular, when $\mathbf{x}$ is already closed).
- **Lean counterexample**: `Papers.arxiv_2409_12102.orientedArea_linearClosure_counterexample` (`Papers/arxiv_2409_12102/IteratedIntegralsAndLead.lean`): for $\mathbf{x}(t) = (1 - t, t)$ on $[0, 1]$, $A_{1,2}(\mathbf{x}) = \frac{1}{2}$, whereas $A_{1,2}(\widetilde{\mathbf{x}}) = 0 \ne \frac{1}{2}$.
- **Formalized statement**: `Papers.arxiv_2409_12102.orientedArea_linearClosure` proves the exact identity
  $$A_{m,n}(\widetilde{\mathbf{x}}) = A_{m,n}(\mathbf{x}) + \frac{1}{2}\left(x_m(b) x_n(a) - x_n(b) x_m(a)\right)$$
  for all $C^1$ signals on $[a, b]$ with $a < b$.

### 2. Chapter 1, §1.4.4, eq. (1.24) (`Chapter1/ch1-intro.tex:336–343`)

- **Compiled statement**: For a $P$-periodic real Chain of Offsets signal $x_n(t) = c_n \phi(t - \alpha_n)$ with Fourier series $\phi(t) = \sum_{k \in \mathbb{Z}} \hat{\phi}_k e^{2\pi i k t / P}$, eq. (1.24) states
  $$A_{m,n} = 2\pi c_m c_n \sum_{k \in \mathbb{N}} k \lvert \hat{\phi}_k \rvert^2 \sin\!\left(\frac{2\pi k(\alpha_m - \alpha_n)}{P}\right).$$
- **Note**: Folding the $k > 0$ and $-k < 0$ terms in the preceding line (`ch1-intro.tex:341`),
  $$-2\pi i\, c_m c_n \sum_{k \in \mathbb{Z}} k \lvert \hat{\phi}_k \rvert^2 e^{\frac{2\pi i k(\alpha_n - \alpha_m)}{P}},$$
  yields $k e^{i\theta} - k e^{-i\theta} = 2ik \sin(\theta)$ with $\theta = \frac{2\pi k(\alpha_n - \alpha_m)}{P}$, so multiplying by $-2\pi i$ produces $-4\pi c_m c_n \sum_{k \ge 1} k \lvert \hat{\phi}_k \rvert^2 \sin\!\left(\frac{2\pi k(\alpha_m - \alpha_n)}{P}\right)$, which differs from eq. (1.24) by a factor of $-2$.
- **Lean counterexample**: `Papers.arxiv_2409_12102.signalLeadMatrix_oneHarmonic_counterexample` (`Papers/arxiv_2409_12102/IteratedIntegralsAndLead.lean`): for $N = 2$, $P = 2\pi$, $k = 1$, $\lvert \hat{\phi}_1 \rvert = 1$, $\theta = 0$, $\mathbf{c} = (1, 1)$, and $\boldsymbol{\alpha} = (0, \frac{\pi}{2})$, the exact $(1, 2)$ lead-matrix entry is $4\pi$, whereas literal eq. (1.24) yields $-2\pi \ne 4\pi$.
- **Formalized statement**: `Papers.arxiv_2409_12102.signalLeadMatrix_oneHarmonic` (`Papers/arxiv_2409_12102/IteratedIntegralsAndLead.lean`) evaluates the exact lead matrix of the real single-harmonic COOM signal $x_n(t) = c_n \cdot 2\lvert \hat{\phi}_k \rvert \cos\!\left(\frac{2\pi k(t - \alpha_n)}{P} + \theta\right)$ over $[0, P]$ and proves it equals $(-2) \cdot \mathbf{A}_{\text{eq.(1.24)}}$. Because scaling a nonzero skew-symmetric matrix by $-2$ negates its eigenvalues and conjugates its leading eigenvector, the rank-2 and ellipse cyclic-order structure of §1.4.5 is preserved (up to conjugation/orientation).

### 3. Chapter 2, §2.4, Theorem 5, eq. (2.23) (`Chapter2/ch2-preliminaries.tex:232–240`)

- **Compiled statement**: In stating the existence and uniqueness theorem for the SDE $d\mathbf{x}(t) = \mathbf{b}(t, \mathbf{x}(t))\,dt + \boldsymbol{\sigma}(t, \mathbf{x}(t))\,d\mathbf{w}(t)$ (citing Øksendal, Theorem 5.2.1), eq. (2.23) writes only the drift Lipschitz bound
  $$\Vert \mathbf{b}(t, \mathbf{z}) - \mathbf{b}(t, \mathbf{y}) \Vert \le D \Vert \mathbf{z} - \mathbf{y} \Vert,$$
  omitting the diffusion Lipschitz term $+\, \Vert \boldsymbol{\sigma}(t, \mathbf{z}) - \boldsymbol{\sigma}(t, \mathbf{y}) \Vert_F$.
- **Note**: Without Lipschitz regularity in $\boldsymbol{\sigma}$, strong uniqueness fails even under joint measurability and linear growth.
- **Lean counterexample**: `Papers.arxiv_2409_12102.sde_literal_lipschitz_nonunique_counterexample` (`Papers/arxiv_2409_12102/SDEExistenceUniqueness.lean`) constructs the 1D SDE $dX_t = \mathbf{1}_{\{X_t \ne 0\}}\,dW_t$, $X_0 = 0$, on canonical Wiener space `MultiWienerSpace (Fin 1)`, verifies joint measurability, linear growth (`HasSDELinearGrowth b σ 1`), literal drift-only Lipschitz regularity (`HasSDELiteralLipschitz b σ 0`), and $X_0 \in L^2(\mathcal{F}_0, P)$, and proves that both $X^{(1)} \equiv 0$ and $X^{(2)} = W$ are strong $L^2$ solutions that are not indistinguishable.
- **Formalized statement**: `Papers.arxiv_2409_12102.sde_solution_exists_unique` and `Papers.arxiv_2409_12102.sde_solution_indist` prove strong $L^2$ existence, pathwise uniqueness (indistinguishability), strong predictability, almost-sure path continuity, and compact-horizon $L^2$ integrability under the standard joint Lipschitz condition `HasSDELipschitz b σ D`:
  $$\Vert \mathbf{b}(t, \mathbf{z}) - \mathbf{b}(t, \mathbf{y}) \Vert + \Vert \boldsymbol{\sigma}(t, \mathbf{z}) - \boldsymbol{\sigma}(t, \mathbf{y}) \Vert_F \le D \Vert \mathbf{z} - \mathbf{y} \Vert.$$
  Furthermore, `isMarkovProcess_of_isSDESolution`, `isDiffusionProcess_of_isSDESolution`, and `isDiffusionProcess_natural_of_isSDESolution` (bundled into `sde_solution_exists_unique`) prove that the unique solution is a Markov and diffusion process (`IsDiffusionProcess ℱ X P` and `IsDiffusionProcess (Filtration.natural X _) X P`, satisfying $\mathbb{E}[f(X_{s+t}) \mid \mathcal{F}_s] = \mathbb{E}[f(X_{s+t}) \mid X_s]$ a.s. for all $s, t \ge 0$ and bounded measurable $f$, with a.s. continuous paths) under the joint future-increment Brownian independence hypothesis `∀ s, Indep (multiBrownianFutureSigma W s) (ℱ s) P` (which is automatic for $M = 1$ by `indep_multiBrownianFutureSigma_fin_one` and holds unconditionally on canonical `MultiWienerSpace (Fin M)` by `indep_multiBrownianFutureSigma_multiWiener`). The OU-specific Gaussian transition kernel `ouTransitionKernel`, stationary law invariance/uniqueness, and Foster–Lyapunov drift are formalized in `OUMarkovErgodicity.lean`.

### 4. Chapter 4, §4.3, Theorem 19 (`Chapter4/ch4-cyclicouprocess.tex:308–373`)

- **Compiled statement**: For $p = 2$, $s = N$, $b_2 = -1$, and $d_N = 1$, eqs. (4.23)–(4.24) claim $\mathbf{Q}(\epsilon) = \mathbf{A} + O(\epsilon)$ as $\epsilon \to 0^+$, where
  $$A_{j,k} = \begin{cases} \left(\frac{1}{2}\right)^{2N - j - k} \frac{k - j}{2N - j - k} \binom{2N - j - k}{N - k} & j, k \ne N, \\ 0 & \text{else}. \end{cases}$$
- **Discrepancies**: Three issues occur in the statement and derivation (`ch4-cyclicouprocess.tex:316, 362–367`):
  1. *Boundary side condition*: Writing "$j, k \ne N$" zeroes out the entire last row and column, whereas the intended binomial matrix has $A_{j, N} = \left(\frac{1}{2}\right)^{N - j} > 0$ for $j < N$ (so the zero condition should be $(j, k) = (N, N)$, or $j = k$). In particular, at $N = 2$ the literal condition forces $\mathbf{A}_{\text{lit}} = \mathbf{0}$.
  2. *Sign reversal*: Moving from eq. (4.31) (`ch4-cyclicouprocess.tex:362`) to eq. (4.32) (`ch4-cyclicouprocess.tex:364`) reverses the sign of the $(u, v) = (2, 1)$ term: the $(2, 1)$ term equals $-A_{j,k}$, not $+A_{j,k}$. At $N = 2$, the exact $\epsilon \to 0^+$ limit of $Q_{1,2}(\epsilon)$ is $-\frac{1}{2}$, whereas $A_{1,2} = +\frac{1}{2}$ (and the literal formula gives $0$).
  3. *Dropped $\epsilon$-independent tail*: Replacing the $(u, v) \ne (2, 1)$ terms of the double series in eq. (4.31) by $O(\epsilon)$ is invalid because those terms are independent of $\epsilon$ and nonzero for $N \ge 3$. At $N = 3$, the exact $\epsilon \to 0^+$ limit of $Q_{2,3}(\epsilon)$ is $-\frac{4}{9}$, whereas $-A_{2,3} = -\frac{1}{2}$ (differing by $\frac{1}{18} \ne 0$).
- **Lean counterexamples**:
  - `Papers.arxiv_2409_12102.asymptoticBinomialSkewLiteral_ne_asymptoticBinomialSkew` and `asymptoticBinomialSkewLiteral_two` (`Papers/arxiv_2409_12102/AsymptoticBinomialSpectrum.lean`).
  - `Papers.arxiv_2409_12102.singleSensorSecondRegime_fin_two_counterexample` and `singleSensorSecondRegime_fin_three_counterexample` (`Papers/arxiv_2409_12102/CyclicOUSingleSensor.lean`) prove that neither $\mathbf{A}$, $-\mathbf{A}$, nor $\mathbf{A}_{\text{lit}}$ satisfies $\mathbf{Q}(\epsilon) - \mathbf{M} = O(\epsilon)$ as $\epsilon \to 0^+$.
- **Amended statements**: `Papers.arxiv_2409_12102.singleSensorSecondRegimeLimit_last_entry_eq_tsum` proves the exact convergent series representation of the $\epsilon \to 0^+$ limit matrix for every $N \ge 2$ and all $j, k$, and `singleSensorSecondRegimeTerm_leading_eq_neg_asymptoticBinomialSkew` identifies its leading ($r = 0$, i.e. $(u, v) = (2, 1)$) term as $-\mathbf{A}$ (with the corrected side condition $(j, k) \ne (N, N)$). The spectral study of $\mathbf{A}_N$ in §4.3.1–§4.3.2 (`AsymptoticBinomialSpectrum.lean` and `AsymptoticBinomialEigenvector.lean`) applies to this corrected skew-symmetric binomial matrix $\mathbf{A}_N$.

### 5. Chapter 4, §4.3.1–§4.3.2, Conjecture 2 & Theorem 21 (`Chapter4/ch4-cyclicouprocess.tex:443–448, 525–564`)

- **Compiled statement (Conjecture 2)**: Under the real-descending convention $\lambda_1(\mathbf{A}_N) \ge \dots \ge \lambda_N(\mathbf{A}_N)$ (`ch4-cyclicouprocess.tex:377`), eq. (4.46) conjectures $\lim_{N \to \infty} \lambda_{2n-1}(\mathbf{A}_N) = \frac{2}{(2n-1)\pi}$ for small $n \in \mathbb{N}$. `AsymptoticBinomialEigenvalueLimitConjecture m` formalizes this literal index `⟨2 * m, _⟩` in real-descending order, agreeing cleanly with $\lambda_1 \to \frac{2}{\pi}$ at $m = 0$ ($n = 1$), whereas for $m \ge 1$ the thesis mixes real-descending indexing with modulus-pair indexing (where the $n$-th largest positive eigenvalue is $\lambda_n(\mathbf{A}_N)$ rather than $\lambda_{2n-1}(\mathbf{A}_N)$).
- **Compiled statement (Theorem 21)**: Assuming Conjectures 1–3, Theorem 21 states that the leading unit eigenvector $\mathbf{v}_1(\mathbf{A}_N)$ satisfies $\lvert v_{1,n}(\mathbf{A}_N) \rvert < \lvert v_{1,n+1}(\mathbf{A}_N) \rvert$ for all $1 \le n < N$ and $\lim_{N \to \infty} v_{1,1}(\mathbf{A}_N) = 0$.
- **Discrepancies**:
  1. *Boundary case $N = 2$*: Both $1 \times 1$ principal minors of $i\mathbf{A}_2$ are $[0]$, so Conjecture 3 fails at $N = 2$, and every unit top eigenvector satisfies $\lvert v_{1,1}(\mathbf{A}_2) \rvert = \lvert v_{1,2}(\mathbf{A}_2) \rvert = \frac{1}{\sqrt{2}}$ (no strict inequality).
  2. *Termwise factor step in the proof (`ch4-cyclicouprocess.tex:542–550`)*: Every principal submatrix $\widetilde{\mathbf{A}}_{N,j}$ is of the form $i\boldsymbol{\Omega}$ with $\boldsymbol{\Omega}^\top = -\boldsymbol{\Omega}$, so its spectrum is symmetric about $0$ ($\lambda_{N-1}(\widetilde{\mathbf{A}}_{N,j}) = -\lambda_1(\widetilde{\mathbf{A}}_{N,j})$). Consequently, Conjecture 3 ($\lambda_1(\widetilde{\mathbf{A}}_{N,j+1}) < \lambda_1(\widetilde{\mathbf{A}}_{N,j})$) forces the *last* factor in the eigenvalue–eigenvector numerator to reverse strictly:
     $$\lambda_1(\mathbf{A}_N) - \lambda_{N-1}(\widetilde{\mathbf{A}}_{N,j+1}) < \lambda_1(\mathbf{A}_N) - \lambda_{N-1}(\widetilde{\mathbf{A}}_{N,j}).$$
     Moreover, at $N = 5$, even the interior positive eigenvalue $\lambda_2(\widetilde{\mathbf{A}}_{5,j})$ strictly increases from $j = 1$ to $j = 2$ (`λ₁(Ã_{5, 0}) < 1/30 < λ₁(Ã_{5, 1})` in 0-indexed Lean), so even pairing opposite eigenvalues $\pm \mu$ into $\lambda_1^2 - \mu^2$ does not yield termwise monotonicity for $N \ge 5$. Thus strict modulus growth does not follow from Conjectures 1–3 by the paper's proof; it is equivalent to strict monotonicity of the full numerator product, and remains open in general for $N \ge 5$.
- **Lean counterexamples and repairs** (`Papers/arxiv_2409_12102/AsymptoticBinomialEigenvector.lean`):
  - `not_asymptoticBinomialPrincipalMinorConjecture_two` and `norm_eigenvector_asymptoticBinomialHermitian_two` establish the $N = 2$ refutation.
  - `sub_eigenvalues₀_last_lt_of_principalMinorConjecture` proves the strict reversal of the last factor for all $N \ge 3$ under Conjecture 3, and `eigenvalues₀_one_principal_minor_five_lt` proves the interior positive-eigenvalue reversal at $N = 5$.
  - `norm_lt_iff_prod_lt_of_eigenvector_asymptoticBinomialHermitian` proves the sharp equivalence between strict modulus growth and strict monotonicity of the eigenvalue–eigenvector numerator product for all $N \ge 3$.
  - `asymptoticBinomialPrincipalMinorConjecture_three`, `norm_lt_of_eigenvector_asymptoticBinomialHermitian_three`, `asymptoticBinomialPrincipalMinorConjecture_four`, and `norm_lt_of_eigenvector_asymptoticBinomialHermitian_four` prove both Conjecture 3 and strict modulus growth unconditionally for $N = 3$ and $N = 4$.
  - `tendsto_first_coord_eigenvector_asymptoticBinomialHermitian` proves the second conclusion $\lim_{N \to \infty} v_{1,1}(\mathbf{A}_N) = 0$ unconditionally (without assuming any conjectures).

### 6. Chapter 4, §4.4, Theorems 23 & 25 (`Chapter4/ch4-cyclicouprocess.tex:650–666, 731–737`)

- **Compiled statements**: In §4.4, i.i.d. noise of intensity $d$ is injected into the *last* $L$ sensors $s = N - \ell + 1$ ($1 \le \ell \le L$), as correctly stated in Theorem 22 (`ch4-cyclicouprocess.tex:626–632`) and the proof of Theorem 23 (`ch4-cyclicouprocess.tex:665`). However:
  - Theorem 23, eq. (4.49) (`ch4-cyclicouprocess.tex:657–660`) places the nonzero entries at $k = \ell$ (the *first* $L$ sensors) rather than $k = N - \ell + 1$ (the *last* $L$ sensors), even though the proof of Theorem 24 (`ch4-cyclicouprocess.tex:691–696`) uses the bottom-right $(L + 1) \times (L + 1)$ block corresponding to the last $L$ sensors.
  - Theorem 25, eq. (4.54) (`ch4-cyclicouprocess.tex:734`) writes the phase factor $\omega_{m+n}^{1-\ell}$ (corresponding to $s = \ell$) instead of $\omega_{m+n}^{\ell}$ (since $\omega_{m+n}^{1 - (N - \ell + 1)} = \omega_{m+n}^{\ell - N} = \omega_{m+n}^{\ell}$).
- **Lean counterexamples**:
  - `Papers.arxiv_2409_12102.multiSensorFirstRegimeLiteral_counterexample` (`Papers/arxiv_2409_12102/CyclicOUMultiSensors.lean`): for $N = 3, L = 1, p = 2, b_2 = -1, d = 1$, the true leading $(2, 3)$-entry (0-indexed `(1, 2)`) is $-\frac{1}{2\epsilon}$, whereas literal eq. (4.49) gives $0$ and fails the $O(1/\epsilon^2)$ error bound as $\epsilon \to \infty$.
  - `Papers.arxiv_2409_12102.multiSensorSecondRegimeLimitLiteral_counterexample` (`Papers/arxiv_2409_12102/CyclicOUMultiSensorsRegimes.lean`): for $N = 3, L = 1, p = 2, b_2 = -1, d = 1$, the true $(1, 2)$-limit (0-indexed `(0, 1)`) is $-\frac{1}{9}$, whereas literal eq. (4.54) gives $+\frac{2}{9}$ and fails the $O(\epsilon)$ error bound as $\epsilon \to 0^+$.
- **Amended statements**: `isMatrixBigOAtTop_ouLeadMatrix_multiSensor` (Theorem 23 with $s = N - \ell + 1$), `tendsto_multiSensor_firstRegime_leading_eigenvector` (Theorem 24), and `isMatrixBigOZeroRight_ouLeadMatrix_multiSensor` (Theorem 25 with $\omega_{m+n}^{\ell}$).

### 7. Chapter 4, §4.4, Conjecture 5 (`Chapter4/ch4-cyclicouprocess.tex:742–748`)

- **Compiled statement**: For the second-regime limit matrix $\mathbf{A}$ of Theorem 25 (literal eq. (4.54)), Conjecture 5 states that the leading unit eigenvector $\mathbf{v}_1(\mathbf{A})$ satisfies
  $$\lvert v_{1,\ell}(\mathbf{A}) \rvert < \lvert v_{1,\ell+1}(\mathbf{A}) \rvert \quad (1 \le \ell \le N - L), \qquad \lvert v_{1,\ell}(\mathbf{A}) \rvert > \lvert v_{1,\ell+1}(\mathbf{A}) \rvert \quad (N - L \le \ell < N - 1).$$
- **Discrepancies**: Three issues occur in the literal statement (`ch4-cyclicouprocess.tex:747`):
  1. *Overlapping ranges*: Whenever $2 \le L < N$, the index $\ell = N - L$ belongs to both ranges, asserting both $\lvert v_{1,N-L}(\mathbf{A}) \rvert < \lvert v_{1,N-L+1}(\mathbf{A}) \rvert$ and $\lvert v_{1,N-L}(\mathbf{A}) \rvert > \lvert v_{1,N-L+1}(\mathbf{A}) \rvert$, which is logically contradictory for every vector $\mathbf{v}_1(\mathbf{A}) \in \mathbb{C}^N$.
  2. *Omitted final step $\ell = N - 1$*: Writing $\ell < N - 1$ omits $\lvert v_{1,N-1}(\mathbf{A}) \rvert > \lvert v_{1,N}(\mathbf{A}) \rvert$, contrary to Table 4.4 (`ch4-cyclicouprocess.tex:755–774`), where for $N = 10, L = 4$ the moduli peak at 1-indexed $\ell = 7 = N - L + 1$ and strictly decrease across $7 \le \ell < 10$.
  3. *Matrix reference*: Refers to the unrepaired literal eq. (4.54) limit matrix (Note 6).
- **Lean refutation**: `Papers.arxiv_2409_12102.multiSensorSecondRegimeEigenvectorConjectureLiteral_false` (`Papers/arxiv_2409_12102/CyclicOUMultiSensorsRegimes.lean`) proves that the literal overlapping modulus conjunction is false for every $2 \le L < N$ and every vector $\mathbf{v} \in \mathbb{C}^N$.
- **Amended statement**: `MultiSensorSecondRegimeEigenvectorConjecture` (`Papers/arxiv_2409_12102/CyclicOUMultiSensorsRegimes.lean`) evaluates against the repaired second-regime limit matrix `multiSensorSecondRegimeLimit` and places the unique peak at 0-indexed `N - L` (1-indexed $N - L + 1$), with strict increase for `j < N - L` and strict decrease for `N - L ≤ j` and `j + 1 < N` (1-indexed $N - L + 1 \le \ell < N$).

### 8. Chapter 4, §4.5, Theorem 27 (`Chapter4/ch4-cyclicouprocess.tex:800, 888–890`)

- **Compiled statement**: Assuming $1 < p \le N$, $\gcd(p - 1, N) = 1$, $b_p < 0$, and $d_n = 1$, Theorem 27 claims that for sufficiently small $\epsilon > 0$, $\mathbf{Q}(\epsilon)$ has a unique largest positive-imaginary eigenvalue $-i \lambda_{\max}$ (equivalently a unique largest positive eigenvalue of $i\mathbf{Q}(\epsilon)$) with unique unit leading eigenvector $\mathbf{w}_q$, where $q(p - 1) \equiv 1 \pmod N$.
- **Note**: The compiled hypotheses permit $N = 2, p = 2$ (0-indexed $p = 1$, with $\gcd(1, 2) = 1$), at which the $2 \times 2$ circulant skew-symmetric lead matrix vanishes identically ($\mathbf{Q}(\epsilon) = \mathbf{0}$ for every $\epsilon > 0$). Thus $i\mathbf{Q}(\epsilon) = \mathbf{0}$ has neither a strictly positive leading eigenvalue nor a one-dimensional leading eigenspace at $N = 2$.
- **Lean counterexample**: `Papers.arxiv_2409_12102.allSensor_fin_two_counterexample` (`Papers/arxiv_2409_12102/CyclicOUAllSensors.lean`) verifies `Nat.Coprime 1 2` and `(1 : Fin 2) * 1 = 1`, proves `allSensorLeadCoeff 2 1 b_p ε' r = 0` for all `r : Fin 2` and `ε' : ℝ`, proves $\mathbf{Q}(\epsilon) = \mathbf{0}$, and shows that `circulantModeEuclidean 2 0` is a second orthogonal unit $0$-eigenvector.
- **Amended statement**: `eventually_leading_eigenpair_allSensor` includes the necessary boundary hypothesis `3 ≤ N`.

### 9. Chapter 4, §4.5.1, Theorem 28 (`Chapter4/ch4-cyclicouprocess.tex:921–959`)

- **Compiled statement**: For the leading eigenvector $\mathbf{w}_q$ ($q(p - 1) \equiv 1 \pmod N$), Theorem 28 states that the cyclic-order permutation sorting the component phases of $\mathbf{w}_q$ in increasing order is $\sigma(n) \equiv N - (n - 1)(p - 1) \pmod N$.
- **Note**: The proof (`ch4-cyclicouprocess.tex:930–958`) actually solves $q(\sigma(n) - 1) \equiv n - 1 \pmod N$, which gives $\sigma(n) \equiv 1 + (n - 1)(p - 1) \pmod N$ (matching $\sigma(n + 1) - \sigma(n) \equiv p - 1 \pmod N$ in line 945), whereas $\sigma_{\text{lit}}(n) \equiv N - (n - 1)(p - 1) \pmod N$ has step $-(p - 1)$ and sorts the phases of $\mathbf{w}_q$ in *strictly decreasing* order (equivalently, it sorts the conjugate leading eigenvector $\mathbf{w}_{N - q} = \overline{\mathbf{w}_q}$ in increasing order).
- **Lean counterexample**: `Papers.arxiv_2409_12102.cyclicOrderPermLiteral_counterexample` (`Papers/arxiv_2409_12102/CyclicOUAllSensors.lean`): at $N = 3, p = 2$ (0-indexed $p = 1$), $q = 1$, the literal permutation sends $(0, 1, 2) \mapsto (2, 1, 0)$, producing strictly decreasing phases $\left(\frac{4\pi}{3}, \frac{2\pi}{3}, 0\right)$ for $\mathbf{w}_1$ and is not a cyclic shift of the increasing permutation.
- **Amended statements**: `strictMono_argIco_circulantMode_cyclicOrderPerm` proves that $\sigma(n) \equiv 1 + (n - 1)(p - 1) \pmod N$ sorts the component phases of $\mathbf{w}_q$ in strictly increasing order, while `strictMono_argIco_circulantMode_neg_cyclicOrderPermConj` proves that the reversed permutation sorts the phases of the conjugate leading eigenvector $\mathbf{w}_{N-q}$ in strictly increasing order.

### 10. Chapter 5, §5.2, eq. (5.2) (`Chapter5/ch5-experimentalresults.tex:36–40`)

- **Compiled statement**: For the Euler–Maruyama discretization $\mathbf{x}_{k+1} = (\mathbf{I} - \Delta \mathbf{B})\mathbf{x}_k + \boldsymbol{\Sigma}\boldsymbol{\xi}_k$ at any *fixed* step size $\Delta > 0$, eq. (5.2) states that the time-averaged empirical shoelace lead matrix satisfies
  $$\lim_{K \to \infty} \frac{\mathbf{A}(K, \Delta)}{(K - 1)\Delta} = \mathbf{Q}$$
  almost surely, where $\mathbf{Q} = \frac{1}{2}(\mathbf{B}\mathbf{S} - \mathbf{S}\mathbf{B}^\top)$ is the continuous-time lead matrix.
- **Note**: For a fixed step size $\Delta > 0$, the stationary covariance $\mathbf{S}_\Delta$ of the discrete Markov chain satisfies the discrete Lyapunov equation $\mathbf{B}\mathbf{S}_\Delta + \mathbf{S}_\Delta \mathbf{B}^\top - \Delta \mathbf{B}\mathbf{S}_\Delta \mathbf{B}^\top = 2\mathbf{D}$ rather than $\mathbf{B}\mathbf{S} + \mathbf{S}\mathbf{B}^\top = 2\mathbf{D}$, and the discrete ergodic lead limit is $\mathbf{Q}_\Delta = \frac{1}{2}(\mathbf{B}\mathbf{S}_\Delta - \mathbf{S}_\Delta \mathbf{B}^\top)$, which generally differs from $\mathbf{Q}$ at fixed $\Delta > 0$ (converging to $\mathbf{Q}$ only in the joint limit $\Delta \to 0^+$).
- **Lean counterexample and exact discrete identities** (`Papers/arxiv_2409_12102/ProbFluxAndEulerMaruyama.lean`): `discreteLyapunov_eq` and `discreteLeadLimit_eq` establish the exact discrete Lyapunov equation and discrete ergodic lead limit $\mathbf{Q}_\Delta$, and `eulerMaruyama_leadMatrix_ne_continuous_counterexample` constructs an explicit $2 \times 2$ Hurwitz-stable OU system with $\mathbf{B} = \begin{bmatrix} 1 & 1 \\ 0 & 1 \end{bmatrix}$, $\boldsymbol{\Sigma} = \mathbf{I}_2$, and $\Delta = \frac{1}{2}$ where $\mathbf{Q}_\Delta \ne \mathbf{Q}$.

## Source & Attribution

- **Title**: *Cyclicity Analysis of the Ornstein-Uhlenbeck Process*
- **Author(s)**: Vivek Kaushik
- **Copyright**: Copyright © 2024 Vivek Kaushik (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2409.12102 (`arXiv:2409.12102v1`); arXiv math.ST (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.
