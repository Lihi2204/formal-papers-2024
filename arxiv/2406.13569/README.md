# Bayes' Capacity as a Measure for Reconstruction Attacks in Federated Learning (`arXiv:2406.13569v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical definitions, lemmas, and theorems in:

- **Title**: *Bayes' capacity as a measure for reconstruction attacks in federated learning*
- **Authors**: Sayan Biswas, Mark Dras, Pedro Faustini, Natasha Fernandes, Annabelle McIver, Catuscia Palamidessi, and Parastoo Sadeghi
- **Preprint**: [`arXiv:2406.13569v1`](https://arxiv.org/abs/2406.13569) (submitted 19 June 2024; `v1` is the latest version)

## Scope

All formalizable mathematical results in `arXiv:2406.13569v1` are formalized in Lean 4 (`v4.36.0`) using only the standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero external axioms:

1. **Discrete QIF & Reconstruction Threat Model (Section 2, Section 3 intro, Appendix B)**:
   - Formalization of discrete Markov channels, column nondegeneracy (`NoZeroCols`, excluding all-zero columns per Appendix B), deterministic channels (`IsDeterministicChannel`), and sequential channel composition.
   - Prior vulnerability $V_g(\pi)$, posterior vulnerability $V_g(\pi, M)$, multiplicative QIF leakage $\mathcal{L}_g(\pi, M)$, exact-guess reconstruction gain $g(w, x) = \mathbf{1}_{x = w}$, uniform prior $\upsilon$, and discrete Bayes' capacity $\mathcal{C}_{\mathrm{Bayes}}(M) = \sum_{y \in \mathcal{Y}} \max_{x \in \mathcal{X}} M_{x, y}$.
   - General data-processing inequality $\mathcal{C}_{\mathrm{Bayes}}(C \cdot D) \le \mathcal{C}_{\mathrm{Bayes}}(D)$, **Lemma 2.1** ($\mathcal{C}_{\mathrm{Bayes}}(C \cdot D) = \mathcal{C}_{\mathrm{Bayes}}(D)$ when $C$ is deterministic with no all-zero columns), and a counterexample on `Bool` showing that dropping the no-zero-columns condition breaks equality.
   - Universal QIF upper bound $\mathcal{L}_g(\pi, M) \le \mathcal{C}_{\mathrm{Bayes}}(M)$ for all priors $\pi$ and nonnegative gain functions $g$, with tightness attained at $(\upsilon, g_{\mathrm{rec}})$.
   - Measure-theoretic bridge proving $I_\infty(\mu, \kappa) = \log \mathcal{C}_{\mathrm{Bayes}}(M)$ for Sibson mutual information of order $\infty$.
   - Explicit counterexamples on `Fin 3` confirming the Section 5 remark that $\mathcal{C}_{\mathrm{Bayes}}(M_1) < \mathcal{C}_{\mathrm{Bayes}}(M_2)$ does not imply smaller expected reconstruction MSE or smaller MSE-gain leakage.

2. **Continuous Bayes' Capacity & Gaussian Mechanism (Section 3.1, Appendix B)**:
   - Continuous Bayes' capacity $\mathcal{C}_{\mathrm{Bayes}}(f) = \int_{\mathcal{Y}} \sup_{x \in \mathcal{X}} f(x)(y)\,d\nu(y)$ on measurable spaces.
   - Euclidean ball clipping onto $\mathbb{B}_R^p \subset \mathbb{R}^p$ (`EuclideanSpace ℝ (Fin p)`), the ball-clipped isotropic Gaussian mechanism $G_{p, \sigma}$, and its batch-averaged DP-SGD variant with noise scale $\sigma / L$.
   - Closed-form **Theorem 3.1** proved with its verified prefactor $1$ on the radial-tail sum $Z$, together with a per-layer norm-$1$ clipping upper bound ($\|x_C\|_2 \le \sqrt{R} \le R$ for $R \ge 1$) and compiling Lean counterexamples refuting the printed prefactor $2$ at $(p, R, \sigma) = (1, 1, 1)$ and $(1, 0, 1)$ (see `## Formalization Notes`).

3. **Von Mises–Fisher Mechanism & Spherical Integration (Section 4, Appendix A–B)**:
   - Poisson integral representation for `Real.besselI` and exponential-inner-product integration over the unit sphere $\mathbb{S}^{p-1} \subset \mathbb{R}^p$ for all dimensions $p \ge 1$.
   - Verification that $C_{p, \kappa} = \frac{(2\pi)^{p/2} I_{p/2 - 1}(\kappa)}{\kappa^{p/2 - 1}}$ is the exact normalizing constant of the VMF density $f_{p, \kappa}^V(x)(y) = \frac{1}{C_{p, \kappa}} e^{\kappa \langle x, y \rangle}$ with respect to spherical surface measure on $\mathbb{S}^{p-1}$.
   - Closed-form **Theorem 4.1** for both the spherical VMF family and the unit-sphere-scaled ambient VMF mechanism $V_{p, \kappa}$ on $\mathbb{R}^p$:
     $$\mathcal{C}_{\mathrm{Bayes}}(V_{p, \kappa}) = 2 \Gamma^{-1}\!\left(\frac{p}{2}\right) \frac{\kappa^{\frac{p}{2} - 1}}{2^{\frac{p}{2}} I_{\frac{p}{2} - 1}(\kappa)} e^\kappa,$$
     along with explicit closed forms for $p = 1$ ($e^\kappa / \cosh \kappa < 2$), $p = 2$ ($e^\kappa / I_0(\kappa)$), and $p = 3$ ($\kappa e^\kappa / \sinh \kappa$).

4. **Non-formalized Empirical Content**:
   - The empirical MNIST and Fashion-MNIST neural-network training experiments and plots in Section 4.1 (Figures 1–2) are experimental evaluations rather than formal mathematical theorems and are not formalized.

## Formalization Notes

The notes below record verified mathematical statement clarifications and discrepancies identified while formalizing Biswas, Dras, Faustini, Fernandes, McIver, Palamidessi, and Sadeghi, *"Bayes' capacity as a measure for reconstruction attacks in federated learning"* ([`arXiv:2406.13569v1`](https://arxiv.org/abs/2406.13569)).

### 1. Prefactor in Theorem 3.1 (Bayes' Capacity for the Gaussian Mechanism)

#### Compiled Source Location
- `protectit.tex` (`arXiv:2406.13569v1`):
  - **Theorem 3.1 (Bayes' Capacity for Gaussian)**, Section 3.1, line 330;
  - **Theorem (Bayes' Capacity for Gaussian)**, Appendix B ("Proofs"), line 477.

#### Printed Statement
For a $p$-dimensional vector $x$ clipped onto the Euclidean ball $\mathbb{B}_R^p$ of radius $R$ and perturbed by isotropic Gaussian noise with per-coordinate standard deviation $\sigma$, Theorem 3.1 states:
$$\mathcal{C}_{\mathrm{Bayes}}(G_{p, \sigma}) = \frac{2}{\Gamma\left(\frac{p}{2}\right) 2^{\frac{p}{2}} \sigma^p} Z + \frac{R^p}{\Gamma\left(\frac{p}{2} + 1\right) 2^{\frac{p}{2}} \sigma^p}, \qquad Z = \sum_{i=0}^{p-1} \Gamma\left(\frac{p-i}{2}\right) (\sqrt{2}\sigma)^{p-i} \binom{p-1}{i} R^i.$$

#### Note
The coefficient on the radial-tail sum $Z$ in the first term is $\frac{1}{\Gamma\left(\frac{p}{2}\right) 2^{\frac{p}{2}} \sigma^p}$, not $\frac{2}{\Gamma\left(\frac{p}{2}\right) 2^{\frac{p}{2}} \sigma^p}$.

In the paper's own derivation in Appendix B (lines 503–512):
1. Integrating over $\mathbb{R}^p \setminus \mathbb{B}_R^p$ in spherical coordinates gives the prefactor
   $$\frac{1}{\sqrt{2\pi\sigma^2}^p} A(\mathbb{S}^{p-1}) = \frac{1}{(2\pi)^{p/2}\sigma^p} \cdot \frac{2\pi^{p/2}}{\Gamma\left(\frac{p}{2}\right)} = \frac{2}{\Gamma\left(\frac{p}{2}\right) 2^{\frac{p}{2}} \sigma^p}$$
   multiplying the radial integral $\int_0^\infty (s + R)^{p-1} e^{-s^2/(2\sigma^2)}\,ds$.
2. Expanding $(s + R)^{p-1}$ and evaluating termwise via $\int_0^\infty s^{k-1} e^{-s^2/(2\sigma^2)}\,ds = \frac{\Gamma(k/2)}{2} (2\sigma^2)^{k/2}$ yields
   $$\int_0^\infty (s + R)^{p-1} e^{-s^2/(2\sigma^2)}\,ds = \frac{1}{2} Z.$$
3. Multiplying these two expressions cancels the $2$ and $\frac{1}{2}$ to $1$:
   $$\frac{2}{\Gamma\left(\frac{p}{2}\right) 2^{\frac{p}{2}} \sigma^p} \cdot \frac{1}{2} Z = \frac{1}{\Gamma\left(\frac{p}{2}\right) 2^{\frac{p}{2}} \sigma^p} Z.$$

#### Formalized Counterexamples
In [Papers/arxiv_2406_13569/ContinuousCapacity.lean](Papers/arxiv_2406_13569/ContinuousCapacity.lean), the printed expression (`printedGaussianBayesCapacity`) is compared directly against the Lebesgue integral $\int_{\mathbb{R}^p} \sup_x G_{p, \sigma}(x)(y)\,dy$ (`continuousBayesCapacity volume (clippedGaussianMechanism p R σ)`):
- At $(p, R, \sigma) = (1, 1, 1)$ (`continuousBayesCapacity_clippedGaussianMechanism_one_one_one` and `printedGaussianBayesCapacity_one_one_one`):
  $$\mathcal{C}_{\mathrm{Bayes}}(G_{1, 1}) = 1 + \sqrt{\frac{2}{\pi}} < 2 < 2 + \sqrt{\frac{2}{\pi}} = \text{printed formula}.$$
- At $(p, R, \sigma) = (1, 0, 1)$ (`continuousBayesCapacity_clippedGaussianMechanism_one_zero_one` and `printedGaussianBayesCapacity_one_zero_one`), where clipping to radius $0$ collapses the mechanism to a single standard normal density on $\mathbb{R}$:
  $$\mathcal{C}_{\mathrm{Bayes}}(G_{1, 0}) = 1 \ne 2 = \text{printed formula}.$$
Both inequalities are bundled and proved in `not_printedGaussianBayesCapacity`.

#### Amended Statement
For every integer $p \ge 1$, clipping radius $R \ge 0$, and noise scale $\sigma > 0$, the exact Bayes' capacity of the ball-clipped Gaussian mechanism on $\mathbb{R}^p$ is proved in `continuousBayesCapacity_clippedGaussianMechanism` as:
$$\mathcal{C}_{\mathrm{Bayes}}(G_{p, \sigma}) = \frac{1}{\Gamma\left(\frac{p}{2}\right) 2^{\frac{p}{2}} \sigma^p} Z + \frac{R^p}{\Gamma\left(\frac{p}{2} + 1\right) 2^{\frac{p}{2}} \sigma^p},$$
with the batch-size-$L$ DP-SGD variant ($\sigma \mapsto \sigma / L$ from Algorithm 1) proved in `continuousBayesCapacity_dpSgdGaussianMechanism`. In addition, when a network has $R \ge 1$ layers each individually clipped to Euclidean norm at most $1$ rather than globally clipped onto $\mathbb{B}_R^p$, the total norm satisfies $\|x_C\|_2 \le \sqrt{R} \le R$, so the closed-form formula provides an upper bound (`continuousBayesCapacity_layerClipped_le`).

### 2. Channel Nondegeneracy Convention in Lemma 2.1

In Section 2.3 (Lemma 2.1) and Appendix B of `protectit.tex`, the statement $\mathcal{C}_{\mathrm{Bayes}}(C \cdot D) = \mathcal{C}_{\mathrm{Bayes}}(D)$ for a deterministic channel $C$ relies on the paper's channel convention noted in the Appendix B proof—namely, that channels exclude all-zero columns (equivalently, a deterministic channel corresponds to a surjective map so that $C$ cannot drop rows from $D$). In [Papers/arxiv_2406_13569/DiscreteQIF.lean](Papers/arxiv_2406_13569/DiscreteQIF.lean), this convention is made explicit as the hypothesis `NoZeroCols C` in `discreteBayesCapacity_compKernel_of_deterministic`, and `exists_deterministic_zeroCol_compKernel_capacity_lt` gives an explicit counterexample on `Bool` showing that strict inequality $\mathcal{C}_{\mathrm{Bayes}}(C \cdot D) < \mathcal{C}_{\mathrm{Bayes}}(D)$ can occur if all-zero columns are permitted.

## Source & Attribution

- **Title**: *Bayes' capacity as a measure for reconstruction attacks in federated learning*
- **Author(s)**: Sayan Biswas, Mark Dras, Pedro Faustini, Natasha Fernandes, Annabelle McIver, Catuscia Palamidessi, Parastoo Sadeghi
- **Copyright**: Copyright © 2024 Sayan Biswas, Mark Dras, Pedro Faustini, Natasha Fernandes, Annabelle McIver, Catuscia Palamidessi, Parastoo Sadeghi (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2406.13569 (`arXiv:2406.13569v1`); arXiv cs.LG (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Section-to-Module Mapping

| Paper Section / Result | Lean Module | Key Declarations (`Papers.arxiv_2406_13569.*`) |
| --- | --- | --- |
| Sec. 1 (Sibson $I_\infty$ bridge) | [Papers/arxiv_2406_13569/DiscreteQIF.lean](Papers/arxiv_2406_13569/DiscreteQIF.lean) | `sibsonMutualInfo_top_eq_log_discreteBayesCapacity` |
| Sec. 2.1 & App. B (Channels & composition) | [Papers/arxiv_2406_13569/DiscreteQIF.lean](Papers/arxiv_2406_13569/DiscreteQIF.lean) | `NoZeroCols`, `IsDeterministicChannel`, `isDiscreteMarkovKernel_compKernel`, `noZeroCols_compKernel` |
| Sec. 2.2 (Bayesian attacker & QIF leakage) | [Papers/arxiv_2406_13569/DiscreteQIF.lean](Papers/arxiv_2406_13569/DiscreteQIF.lean) | `priorVulnerability`, `posteriorVulnerability`, `multLeakage` |
| Sec. 2.3 & Sec. 3 (Reconstruction attack & $\mathcal{C}_{\mathrm{Bayes}}$) | [Papers/arxiv_2406_13569/DiscreteQIF.lean](Papers/arxiv_2406_13569/DiscreteQIF.lean) | `reconstructionGain`, `uniformPrior`, `discreteBayesCapacity`, `multLeakage_uniformPrior_reconstructionGain` |
| Sec. 2.3 Lemma 2.1 | [Papers/arxiv_2406_13569/DiscreteQIF.lean](Papers/arxiv_2406_13569/DiscreteQIF.lean) | `discreteBayesCapacity_compKernel_le`, `discreteBayesCapacity_compKernel_of_deterministic`, `exists_deterministic_zeroCol_compKernel_capacity_lt` |
| Sec. 3 (Universal QIF bound & tightness) | [Papers/arxiv_2406_13569/DiscreteQIF.lean](Papers/arxiv_2406_13569/DiscreteQIF.lean) | `posteriorVulnerability_le_discreteBayesCapacity_mul`, `multLeakage_le_discreteBayesCapacity`, `discreteBayesCapacity_tightness`, `discreteBayesCapacity_compKernel_lt_iff` |
| Sec. 3.1 (Continuous Bayes' capacity) | [Papers/arxiv_2406_13569/ContinuousCapacity.lean](Papers/arxiv_2406_13569/ContinuousCapacity.lean) | `continuousBayesCapacity` |
| Sec. 3.1 & App. B Theorem 3.1 (Gaussian mechanism) | [Papers/arxiv_2406_13569/ContinuousCapacity.lean](Papers/arxiv_2406_13569/ContinuousCapacity.lean) | `clipBall`, `gaussianDensity`, `clippedGaussianMechanism`, `dpSgdGaussianMechanism`, `continuousBayesCapacity_clippedGaussianMechanism`, `continuousBayesCapacity_dpSgdGaussianMechanism`, `continuousBayesCapacity_layerClipped_le` |
| Sec. 3.1 Theorem 3.1 discrepancy check | [Papers/arxiv_2406_13569/ContinuousCapacity.lean](Papers/arxiv_2406_13569/ContinuousCapacity.lean) | `not_printedGaussianBayesCapacity`, `continuousBayesCapacity_clippedGaussianMechanism_one_one_one`, `printedGaussianBayesCapacity_one_one_one` |
| Sec. 4 & App. A–B Theorem 4.1 (VMF mechanism) | [Papers/arxiv_2406_13569/VonMisesFisher.lean](Papers/arxiv_2406_13569/VonMisesFisher.lean) | `besselI_eq_poisson_integral`, `vmfNormConst`, `vmfDensity`, `integral_vmfDensity_eq_one`, `vmfMechanism`, `vmfBayesCapacity`, `bayesCapacity_vmfDensity`, `bayesCapacity_vmfMechanism`, `vmfBayesCapacity_one`, `vmfBayesCapacity_two`, `vmfBayesCapacity_three` |
| Sec. 5 (MSE vs. Bayes' capacity comparison) | [Papers/arxiv_2406_13569/DiscreteQIF.lean](Papers/arxiv_2406_13569/DiscreteQIF.lean) | `posteriorMSE`, `mseError`, `mseGain`, `exists_bayesCapacity_lt_and_mseError_lt`, `exists_bayesCapacity_lt_and_mseLeakage_gt` |
