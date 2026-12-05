# Emergence of a Poisson Process in Weakly Interacting Particle Systems

Lean 4 formalization of David Padilla-Garza, Luke Peilen, and Eric Thoma, *Emergence of a Poisson process in weakly interacting particle systems* (`arXiv:2405.02625`), proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

The following discrepancies and formalization adjustments were identified while formalizing the compiled source `main.tex` (`arXiv:2405.02625`, compiled 2025-06-17):

### 1. Misplaced Parenthesis in the Thermal Splitting Formula (Lemma 3.3)

- **Source location**: `main.tex` (`arXiv:2405.02625`, Section 3, Lemma 3.3, eq. `(3.9)`).
- **Source statement**:
  $$\mathcal{H}_N(X_N) = N^2 \left( \mathcal{E}_\theta(\mu_\theta) + \mathrm{F}_N(X_N, \mu_\theta) + N \sum_{i=1}^N \zeta_\theta(x_i) \right).$$
- **Note**: Placing $N \sum_{i=1}^N \zeta_\theta(x_i)$ inside the $N^2(\cdots)$ parentheses multiplies that sum by $N^2$, yielding $N^3 \sum_{i=1}^N \zeta_\theta(x_i)$ rather than $N \sum_{i=1}^N \zeta_\theta(x_i)$. The correct identity is
  $$\mathcal{H}_N(X_N) = N^2 \left( \mathcal{E}_\theta(\mu_\theta) + \mathrm{F}_N(X_N, \mu_\theta) \right) + N \sum_{i=1}^N \zeta_\theta(x_i),$$
  which is used in the proof of Proposition 2.3 / Proposition 4.1 (eq. `(4.2)`).
- **Counterexample & Formalization**: `erratum_lemma_3_3_counterexample` in `Papers/arxiv-2405.02625/ErrataExamples.lean` verifies that for $d = 1$, $N = 2$, $\theta = 1/4$, $g(x) = e^{-\|x\|^2}$, $V(x) = \|x\|^2$, and $X_2 = (0, 0)$, the printed right-hand side differs from $\mathcal{H}_2(X_2)$ because $\zeta_{1/4}(0) > 0$. The corrected identity is proved in `hamiltonian_splitting` (`Papers/arxiv-2405.02625/ThermalEquilibrium.lean`).

### 2. Sign Discrepancy in the Next-Order Partition Function (Corollary 3.4)

- **Source location**: `main.tex` (`arXiv:2405.02625`, Section 3, Corollary 3.4, eq. `(3.12)`).
- **Source statement**:
  $$K_{N,\beta}^\theta = \frac{Z_{N,\beta}^V}{\exp\left(N^2 \beta \mathcal{E}_\theta(\mu_\theta)\right)}.$$
- **Note**: Since $\mathcal{H}_N(X_N) = N^2 \mathcal{E}_\theta(\mu_\theta) + N^2 \mathrm{F}_N(X_N, \mu_\theta) + N \sum_{i=1}^N \zeta_\theta(x_i)$ and $\prod_{i=1}^N \mu_\theta(x_i) = \exp(-N\beta \sum_{i=1}^N \zeta_\theta(x_i))$ when $\theta = N\beta$, integrating $\exp(-\beta \mathcal{H}_N(X_N))$ factors out $\exp(-N^2 \beta \mathcal{E}_\theta(\mu_\theta))$, so the denominator has a minus sign:
  $$K_{N,\beta}^\theta = \frac{Z_{N,\beta}^V}{\exp\left(-N^2 \beta \mathcal{E}_\theta(\mu_\theta)\right)} = Z_{N,\beta}^V \exp\left(N^2 \beta \mathcal{E}_\theta(\mu_\theta)\right).$$
- **Counterexample & Formalization**: `erratum_corollary_3_4_counterexample` in `Papers/arxiv-2405.02625/ErrataExamples.lean` shows that for $d = 1$, $N = 1$, $\beta = \theta = 10$, $g(x) = e^{-\|x\|^2}$, and $V(x) = \|x\|^2$, one has $\mathcal{E}_{10}(\mu_{10}) \ge 0$ and $Z_{1,10}^V = \sqrt{\pi/10} < 1$, so the printed quotient is $< 1$, whereas $K_{1,10}^{10} > 1$ (`nextOrderPartitionFunction_gt_one`). The corrected definition and properties are formalized in `nextOrderPartitionFunction` and `gibbsMeasure_eq_splitting` (`Papers/arxiv-2405.02625/ThermalEquilibrium.lean`).

### 3. Omitted Finite-Entropy Assumption in Remark 3.7

- **Source location**: `main.tex` (`arXiv:2405.02625`, Section 3, Remark 3.7, eq. `(3.38)`).
- **Source statement**: Remark 3.7 asserts $\lim_{\theta \to \infty} -\frac{1}{\theta} \log L_\theta = 2 c_\infty$ under the standing hypotheses of Section 3 (`g` weakly interacting, `V` admissible), citing Lemma 3.6 in its proof.
- **Note**: Lemma 3.6 requires $\mathrm{ent}[\mu_V] < \infty$, which is omitted from Remark 3.7. When $\mu_V = \delta_0$ (which has $\mathrm{ent}[\delta_0] = +\infty$), $-\frac{1}{\theta}\log L_\theta$ is sensitive to values of $V$ outside the Lebesgue-null set $\{0\}$ and need not converge to $2 c_\infty$.
- **Counterexample & Formalization**: `erratum_remark_3_7_counterexample` in `Papers/arxiv-2405.02625/ErrataExamples.lean` constructs $d = 1$, $g(x) = e^{-\|x\|^2}$, and the admissible potential $V(0) = 0$, $V(x) = \|x\|^2 + 20$ for $x \ne 0$. Here $\mu_V = \delta_0$ gives $2 c_\infty = 2$, whereas $L_\theta \le e^{-20\theta}\sqrt{\pi/\theta} \le e^{-19\theta}$ for all $\theta > 1$, so $\liminf_{\theta \to \infty} -\theta^{-1}\log L_\theta \ge 19 > 2$. The amended results under `hent : boltzmannEntropy (equilibriumMeasure hg hV) < ⊤` are proved in `tendsto_neg_log_thermalNormalization` and `thermalDensity_le_exp_bound` (`Papers/arxiv-2405.02625/ThermalMicroscopic.lean`).

### 4. Missing Factor of $\beta$ in Proposition 2.4

- **Source location**: `main.tex` (`arXiv:2405.02625`, Section 2, Proposition 2.4, eqs. `(2.2)`–`(2.3)`, and Section 5, Proposition 5.1, eqs. `(5.1)`–`(5.2)`).
- **Source statement**:
  $$|\log M_N| \le \sqrt{2N} g(0) k, \qquad |A_N| \le \exp(-N\beta g(0))\left(1 + e^{\sqrt{2N} g(0) k}\right).$$
- **Note**: In Section 5, the proof sets $\epsilon = \frac{\sqrt{2} g(0) k}{\sqrt{N}}$ and bounds $|\log M_N| \le N\beta\epsilon = \sqrt{2N} \beta g(0) k$, omitting the factor $\beta$ when transcribing the bound into `(2.3)` and `(5.2)`.
- **Formalization**: The exact bound with the $\beta$ factor, $|\log M_N| \le \sqrt{2N} \beta g(0) k$ and $|A_N| \le \exp(-N\beta g(0))(1 + \exp(\sqrt{2N}\beta g(0) k))$, is proved in `laplace_potentialField_asymptotic` (`Papers/arxiv-2405.02625/Concentration.lean`).

### 5. Missing $L_\theta^k$ Factor in the Partition-Function Remainder Bound (Section 6, Step 2)

- **Source location**: `main.tex` (`arXiv:2405.02625`, Section 6, Step 2, eqs. `(6.3)`–`(6.6)`).
- **Source statement**: $\frac{Z_{N,\beta}}{Z_{N-k,\beta}} = M'_N L_\theta^k + A'_N$ and $\frac{Z_{N-k,\beta}}{Z_{N,\beta}} = M'_N L_\theta^{-k} + A'_N$ with $|A'_N| \le C \exp(-\frac{1}{2} N\beta g(0))$ independent of $L_\theta^k$.
- **Note**: In `(6.3)`–`(6.4)`, bounding $\exp(-N\beta \sum_{i=1}^k V(x_i))$ above by $\exp(-\beta \sum_{i=1}^k V(x_i))$ loses the factor $L_\theta^k \asymp \exp(-2 k c_\infty N\beta)$. Whenever $2 k c_\infty > \frac{1}{2} g(0)$, an additive error $O(\exp(-\frac{1}{2} N\beta g(0)))$ is exponentially larger than $L_\theta^k$, preventing inversion of $M'_N L_\theta^k + A'_N$ without a matching $L_\theta^k$ factor in $A'_N$.
- **Formalization**: Applying Proposition 2.3 at threshold $\epsilon = 2\sqrt{k+1}\,g(0)k / \sqrt{M}$ (`laplace_double_potentialField_asymptotic`) and comparing against the tilted thermal equilibrium density $\mu_{(N-k)\beta}^{\tilde{V}_{N,k}}$ preserves the exact $L_{(N-k)\beta}^k$ scaling unconditionally (`partitionFunction_ratio_asymptotic` in `Papers/arxiv-2405.02625/PartitionAsymptotics.lean`).

### 6. Missing Factor of $\frac{1}{2}$ on $V(x)$ and Tilted-Density Adjustment in Corollary 2.5

- **Source location**: `main.tex` (`arXiv:2405.02625`, Section 2, Corollary 2.5, eqs. `(2.6)`–`(2.8)`).
- **Source statement**: Corollary 2.5 assumes that $K \subset \mathbf{R}^d$ is a compact set outside which $V(x) + h^{\mu_V}(x) - c_\infty$ is bounded below by a positive constant $\delta > 0$.
- **Note**: By Lemma 3.1 (eq. `(3.2)`), the Euler–Lagrange quantity that is nonnegative on $\mathbf{R}^d$ and vanishes $\mu_V$-a.e. on $\mathrm{supp}(\mu_V)$ is $h^{\mu_V}(x) + \frac{V(x)}{2} - c_\infty$, not $V(x) + h^{\mu_V}(x) - c_\infty$. Without the factor $\frac{1}{2}$, whenever $V(x) \ge 1$ one has $V(x) + h^{\mu_V}(x) - c_\infty = (h^{\mu_V}(x) + \frac{V(x)}{2} - c_\infty) + \frac{V(x)}{2} \ge \frac{1}{2} > 0$ everywhere on $\mathbf{R}^d$, allowing $K = \emptyset$.
- **Counterexample & Formalization**: `erratum_corollary_2_6_counterexample` in `Papers/arxiv-2405.02625/ErrataExamples.lean` verifies that for $d = 1$, $g(x) = e^{-\|x\|^2}$, $V(x) = \|x\|^2 + 1$, and $K = \emptyset$, $V(x) + h^{\mu_V}(x) - c_\infty \ge 1/2 > 0$ on $\mathbb{R}^1 \setminus \emptyset$, yet $\mathbb{P}_{N,\beta}(\mathrm{emp}_N(\mathbb{R}^1 \setminus \emptyset) \ge 1/N) = 1$ for every $N \ge 1$. Theorem `confinement_outside_compact` (`Papers/arxiv-2405.02625/MainTheorems.lean`) establishes the confinement bound under the exact condition $h^{\mu_V}(x) + V(x)/2 - c_\infty \ge \delta > 0$ on $K^c$. In addition, `firstMarginalDensity_asymptotic` (`Papers/arxiv-2405.02625/FirstMarginal.lean`) expresses the first marginal asymptotic in terms of the tilted thermal equilibrium density $\tilde{\mu}_\theta$ associated with $\tilde{V}_{N,1} = \frac{N+1}{N} V$ (and bounds $|\log M''_N(x)| \le |\log R_{\mathrm{ratio}}| + 4\sqrt{2N}\beta g(0)$ with $R_{\mathrm{ratio}} \le 16$ proved in `partitionFunction_one_step_ratio_le`), rather than the untilted density $\mu_\theta$.

### 7. Omitted Local Uniform Integrability in Lemma 6.1 / Lemma 7.7

- **Source location**: `main.tex` (`arXiv:2405.02625`, Section 6, Lemma 6.1, eq. `(6.1)`, and Section 7, Lemma 7.7).
- **Source statement**: $\mathfrak{P}_N \to \mathfrak{P}$ weakly if (1) $R_k^N \to R_k$ pointwise a.e. as $N \to \infty$ (printed as $R_k^N$ for $R_k$ in the second occurrence), and (2) for every compact set $\Omega \subset \mathbf{R}^d$, $\sup_{N \in \mathbf{N}} \sum_{k=1}^\infty \frac{1}{k!} \int_{\Omega^k} R_k^N \, \mathrm{d}y_1 \cdots \mathrm{d}y_k < \infty$ (printed with $\int_K$).
- **Note**: Pointwise a.e. convergence $R_k^N \to R_k$ together with uniform $L^1(\Omega^k)$ boundedness does not imply $\int_{\Omega^k} |R_k^N - R_k| \to 0$ unless $\{R_k^N\}_{N \ge 1}$ is locally uniformly integrable on $\Omega^k$ (for instance, in Substep 3.1 of Section 6, where $R_k^N \to (\mu_V(x^*))^k$ in $L^1(\Omega^k)$).
- **Counterexample & Formalization**: `erratum_lemma_7_7_counterexample` in `Papers/arxiv-2405.02625/ErrataExamples.lean` constructs single-particle point processes $\mathfrak{P}_N$ on $\mathbb{R}^1$ with $R_1^N(x) = (N + 1)\mathbf{1}_{[0, 1/(N+1)]}(x)$ and $R_k^N = 0$ ($k \ge 2$). Both conditions (1) and (2) hold with limiting correlation functions $R_k \equiv 0$, yet $\mathfrak{P}_N$ does not converge weakly to the empty point process $\delta_0$. Theorem `tendstoPointProcessWeakly_of_correlationFunctions` (`Papers/arxiv-2405.02625/PointProcessAppendix.lean`) formalizes the amended criterion with local $L^1(\Omega^k)$ convergence.

### 8. Threshold $\theta > \alpha_0$ in Lemma 3.2

- **Source location**: `main.tex` (`arXiv:2405.02625`, Section 3, Lemma 3.2, eqs. `(3.4)`–`(3.7)`).
- **Note**: Lemma 3.2 states $\theta > 0$, whereas Section 2 imposes the standing assumption $\theta \ge \alpha_0$ (for the exponential integrability $\int e^{-\alpha_0 V(x)}\,\mathrm{d}x < \infty$ of Definition 2.1) and the proof of Lemma 3.2 uses $\int_{|x|\ge 1} e^{-(\theta/2)V(x)}\,\mathrm{d}x < \infty$ (eq. `(3.7)`). The Lean formalization (`existsUnique_thermalEquilibriumMeasure`, `thermalEquilibriumMeasure`, `thermalDensity`) makes the threshold $\alpha_0 < \theta$ explicit so that $e^{-\theta V}$ and $V e^{-\theta V}$ are integrable.

### 9. Convergence Mode in Lemma 3.6 (eq. `(3.18)`) and Theorem 1

- **Source location**: `main.tex` (`arXiv:2405.02625`, Section 3, Lemma 3.6, eq. `(3.18)`, and Section 2 / Section 6, Theorem 1).
- **Note**: Lemma 3.6 (eq. `(3.18)`) and Theorem 1 assert full-sequence almost-everywhere convergence as $\theta \to \infty$ (respectively, $N \to \infty$). However, the Hardy–Littlewood maximal inequality in Step 3 of Lemma 3.6 only establishes convergence in Lebesgue measure (`tendsto_measure_ball_average_gt`), while almost-everywhere convergence requires $L^1$-summability (`ae_tendsto_ball_average_of_summable`, `ae_tendsto_ball_average_of_summable_densities`). Likewise, in Section 6, Substep 3.1 extracts a subsequence along which $\mu_\theta(x_i)$ converges a.e. Accordingly, Theorem 1 is formalized in Lean under `[NeZero d]` via three complementary results in `Papers/arxiv-2405.02625/PoissonConvergence.lean`:
  1. `convergence_to_poisson_process_of_summable`: almost-everywhere weak convergence along any subsequence with $L^1$-summable tilted thermal densities;
  2. `convergence_to_poisson_process_subseq`: subsequence extraction for an arbitrary sequence with $N^{-1} \ll \beta_N \ll N^{-1/2}$;
  3. `tendstoInMeasure_pointProcessLaplace`: full-sequence convergence in Lebesgue measure of the local point process Laplace functional on compact sets.

## Source & Attribution

- **Title**: *Emergence of a Poisson process in weakly interacting particle systems*
- **Author(s)**: David Padilla-Garza, Luke Peilen, Eric Thoma
- **Copyright**: Copyright © 2024 David Padilla-Garza, Luke Peilen, Eric Thoma (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2405.02625 (`arXiv:2405.02625`); arXiv math.PR (2024; compiled 2025-06-17)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Mathematical Overview

All definitions, propositions, lemmas, theorems, corollaries, and remarks of `arXiv:2405.02625` are formalized in Lean 4 inside `namespace Papers.arxiv_2405_02625` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

- **Weakly interacting kernels and admissible potentials** (`Defs.lean`): symmetric, continuous, nonnegative kernels $g : \mathbb{R}^d \to \mathbb{R}$ with $g(0) > 0$, $\widehat{g} \in L^1(\mathbb{R}^d)$, and $\widehat{g} > 0$ a.e., together with lower semicontinuous, coercive, nonnegative potentials $V : \mathbb{R}^d \to \mathbb{R}$ satisfying $\int e^{-\alpha_0 V(x)}\,\mathrm{d}x < \infty$. Non-vacuity (`exists_weaklyInteracting_and_admissiblePotential`) is established on Gaussian kernels and quadratic potentials.
- **Equilibrium and thermal equilibrium measures** (`Equilibrium.lean`, `ThermalEquilibrium.lean`): strict convexity of $\mathcal{E}_V$ via Fourier representation, existence and uniqueness of $\mu_V$ and $\mu_\theta$, compact support of $\mu_V$, Euler–Lagrange equations for $\mu_V$ and $\mu_\theta$, the thermal splitting formula for $\mathcal{H}_N$, the next-order partition function $K_{N,\beta}^\theta$, and positivity $\log K_{N,\beta}^\theta > 0$.
- **High-temperature convergence $\theta \to \infty$** (`ThermalConvergence.lean`, `ThermalDensityConvergence.lean`, `ThermalMicroscopic.lean`): weak convergence $\mu_\theta \to \mu_V$, convergence of Boltzmann–Gibbs entropy $\mathrm{ent}[\mu_\theta] \to \mathrm{ent}[\mu_V]$ under $\mathrm{ent}[\mu_V] < \infty$, strong $L^1(\mathbb{R}^d)$ convergence of densities $\mu_\theta \to \mu_V$, uniform convergence of potential fields $h^{\mu_\theta} \to h^{\mu_V}$, almost-everywhere microscopic ball-average convergence along $L^1$-summable sequences via maximal inequalities and Lebesgue differentiation, and the logarithmic normalization limit $-\theta_n^{-1} \log L_{\theta_n} \to 2 c_\infty$ with exponential tail bounds.
- **Concentration and Laplace transform of field fluctuations** (`Concentration.lean`): coercivity of the interaction energy $\Phi_{y_1,\dots,y_k}(\varepsilon) \ge \varepsilon^2 / (g(0) k^2)$ via Fourier transform and Cauchy–Schwarz, concentration inequality $\mathbb{P}_{N,\beta}(|\sum_{i=1}^k h^{\mathrm{emp}_N - \mu_\theta}(y_i)| > \varepsilon) \le \exp(N\beta g(0) - N^2 \beta \varepsilon^2 / (g(0) k^2))$, and Laplace-transform asymptotics.
- **Emergence of a Poisson point process and confinement** (`PointProcessAppendix.lean`, `SymmetricCorrelation.lean`, `TiltedThermal.lean`, `PartitionAsymptotics.lean`, `CorrelationConvergence.lean`, `PoissonConvergence.lean`, `MainTheorems.lean`):
  - For $N^{-1} \ll \beta_N \ll N^{-1/2}$ and $\mathrm{ent}[\mu_V] < \infty$, `convergence_to_poisson_process_of_summable` establishes almost-sure weak convergence (in Laplace functionals on continuous compactly supported test functions) of the rescaled local point process $\Xi_N = \sum_{i=1}^N \delta_{N^{1/d}(x_i - x^*)}$ to a homogeneous Poisson point process of intensity $\mu_V(x^*)$ along any sequence with $L^1$-summable tilted thermal densities.
  - For an arbitrary sequence $\psi(n) \to \infty$ with $N^{-1} \ll \beta_N \ll N^{-1/2}$, `convergence_to_poisson_process_subseq` extracts a strictly increasing subsequence $\psi(\chi(n))$ along which $\Xi_{\psi(\chi(n))}$ converges weakly to the Poisson process for Lebesgue-a.e. $x^* \in \mathbb{R}^d$, and `tendstoInMeasure_pointProcessLaplace` establishes convergence in Lebesgue measure along the full sequence $N \to \infty$ (the exact convergence mode obtained via subsequence extraction in Section 6, Substep 3.1).
  - `firstMarginalDensity_asymptotic` and `confinement_outside_compact` establish the first-marginal density asymptotic $\rho(x) = M''_N(x) \mu_\theta(x) + A''_N(x)$ and exponential particle confinement $\mathbb{P}_{N,\beta}(\mathrm{emp}_N(\mathbb{R}^d \setminus K) \ge 1/N) \le \exp(-c N^\gamma)$ outside any compact set $K$ where $h^{\mu_V}(x) + V(x)/2 - c_\infty \ge \delta > 0$.

## Module & Theorem Index

| Paper Reference (`arXiv:2405.02625`) | Lean Module | Main Declarations |
| --- | --- | --- |
| Section 1–2, Defs. 2.1–2.2 | `Papers/arxiv-2405.02625/Defs.lean` | `Space`, `IsWeaklyInteracting`, `IsAdmissiblePotential`, `hamiltonian`, `partitionFunction`, `gibbsMeasure`, `empiricalMeasure`, `localPointProcess`, `interactionEnergy`, `meanFieldEnergy`, `boltzmannEntropy`, `thermalEnergy`, `potentialField`, `firstMarginalDensity`, `exists_weaklyInteracting_and_admissiblePotential` |
| Section 7, Defs. 7.1–7.6, Rem. 7.5, Lem. 7.7 | `Papers/arxiv-2405.02625/PointProcessAppendix.lean` | `pointProcessLaplace`, `HasCorrelationFunctions`, `constIntensityMeasure`, `poissonLaw_laplaceFunctional_real`, `poissonLaw_hasCorrelationFunctions`, `TendstoPointProcessWeakly`, `tendstoPointProcessWeakly_of_correlationFunctions` |
| Section 7, Rem. 7.4 (eq. `(7.4)`) | `Papers/arxiv-2405.02625/SymmetricCorrelation.lean` | `splitConfig`, `symmetricCorrelation`, `localPointProcessCorrelation`, `symmetric_density_hasCorrelationFunctions`, `localPointProcess_hasCorrelationFunctions` |
| Section 3, Lem. 3.1 (eqs. `(3.1)`–`(3.3)`) | `Papers/arxiv-2405.02625/Equilibrium.lean` | `interactionEnergy_eq_integral_fourier`, `strictConvex_meanFieldEnergy`, `existsUnique_equilibriumMeasure`, `equilibriumMeasure`, `equilibriumConstant`, `equilibrium_euler_lagrange_ge`, `equilibrium_euler_lagrange_ae_eq`, `isCompact_tsupport_equilibriumMeasure` |
| Section 3, Lems. 3.2, 3.3, 3.5 & Cor. 3.4 | `Papers/arxiv-2405.02625/ThermalEquilibrium.lean` | `existsUnique_thermalEquilibriumMeasure`, `thermalEquilibriumMeasure`, `thermalNormalization`, `thermalDensity`, `thermal_euler_lagrange`, `thermalPotential`, `remainderFunctional`, `nextOrderPartitionFunction`, `hamiltonian_splitting`, `gibbsMeasure_eq_splitting`, `nextOrderPartitionFunction_gt_one`, `log_nextOrderPartitionFunction_pos` |
| Section 2 & 4, Prop. 2.3; Section 2 & 5, Prop. 2.4 | `Papers/arxiv-2405.02625/Concentration.lean` | `remainderFunctional_add_diag_eq_fourier`, `concentration_potentialField`, `laplace_potentialField_asymptotic` |
| Section 3, Lem. 3.6 Steps 1 & 2a | `Papers/arxiv-2405.02625/ThermalConvergence.lean` | `equilibriumDensity`, `boltzmannEntropy_lt_top_iff`, `boltzmannEntropy_eq_integral_of_lt_top`, `l1_diff_le_two_mul_etvDist`, `meanFieldEnergy_le_liminf_thermalEnergy`, `tendsto_thermalEquilibriumMeasure`, `tendsto_boltzmannEntropy_thermal` |
| Section 3, Lem. 3.6 Steps 2b & 3 | `Papers/arxiv-2405.02625/ThermalDensityConvergence.lean` | `tendsto_thermalDensity_L1`, `tendsto_potentialField_thermal_uniform` |
| Section 3, Lem. 3.6 Step 4 (eq. `(3.18)`) & Rem. 3.7 (eq. `(3.38)`) | `Papers/arxiv-2405.02625/ThermalMicroscopic.lean` | `tendsto_measure_ball_average_gt`, `ae_tendsto_ball_average_of_summable_densities`, `ae_tendsto_ball_average_of_summable`, `tendsto_neg_log_thermalNormalization`, `thermalDensity_le_exp_bound` |
| Section 6, Step 1 (eq. `(6.2)`) & tilted thermal stability | `Papers/arxiv-2405.02625/TiltedThermal.lean` | `elemSymm`, `altPartialSum`, `abs_prod_one_sub_sub_altPartialSum_le`, `tiltedPotential`, `isAdmissiblePotential_tiltedPotential`, `hamiltonian_split_prefix`, `localPointProcessCorrelation_eq_gibbsExpectation`, `thermalDensity_tilted_L1_sub_le` |
| Section 6, Step 2 (eqs. `(6.3)`–`(6.6)`) | `Papers/arxiv-2405.02625/PartitionAsymptotics.lean` | `laplace_double_potentialField_asymptotic`, `integral_pi_prod`, `setIntegral_pi_univ_pi_prod`, `partitionFunction_ratio_asymptotic` |
| Section 6, Substep 3.1 (`L^1_{loc}` correlation convergence) | `Papers/arxiv-2405.02625/CorrelationConvergence.lean` | `localPointProcessCorrelation_tendsto_L1_ae_of_summable` |
| Section 2 & 6, Thm. 1 | `Papers/arxiv-2405.02625/PoissonConvergence.lean` | `convergence_to_poisson_process_of_summable`, `convergence_to_poisson_process_subseq`, `tendstoInMeasure_pointProcessLaplace` |
| Section 2 & 6, Cor. 2.5 (eqs. `(2.6)`–`(2.7)`, Part 1) | `Papers/arxiv-2405.02625/FirstMarginal.lean` | `firstMarginalDensity_asymptotic`, `partitionFunction_one_step_ratio_le` |
| Section 2 & 6, Cor. 2.5 (eqs. `(2.7)`–`(2.8)`, Part 2) | `Papers/arxiv-2405.02625/MainTheorems.lean` | `integral_firstMarginalDensity_compl_le`, `confinement_outside_compact` |
| Formalization notes counterexamples | `Papers/arxiv-2405.02625/ErrataExamples.lean` | `erratum_lemma_3_3_counterexample`, `erratum_corollary_3_4_counterexample`, `erratum_remark_3_7_counterexample`, `erratum_corollary_2_6_counterexample`, `erratum_lemma_7_7_counterexample` |
