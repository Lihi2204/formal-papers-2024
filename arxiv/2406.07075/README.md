# Generating-Functional Density Representations for Gibbs Point Processes (`arXiv:2406.07075v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization of Ottmar Cronie, *New density/likelihood representations for Gibbs models based on generating functionals of point processes* (`arXiv:2406.07075v1`, `main.tex` lines 1–1831) in Lean 4 (`v4.36.0`), verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) and zero `sorry`s. All paper-specific declarations live inside `namespace Papers.arxiv_2406_07075` in [Papers/arxiv_2406_07075/](Papers/arxiv_2406_07075/).

## Formalization Notes

The notes below record mathematical discrepancies between compiled statements in `main.tex` (`arXiv:2406.07075v1`, lines 1–1831; ignoring uncompiled comments and post-`\end{document}` fragments after line 1831) and the verified Lean 4 theorems on canonical point-process, Gibbs, and Ising models.

### 1. Poisson-Reference Density and Papangelou Ratio (`§2.1.3`, Eq. (2.2), Eq. (2.3), lines 376–400)

- **Source statement (`arXiv:2406.07075v1`)**: Eq. (2.2) (lines 376–378) states $f(\mathbf{x} \mid B) = j(\mathbf{x} \mid B)\exp\{\int_B \pi(u)\,\mathrm{d}u\}$ for a Poisson reference law $\Pi$ with integrable intensity $\pi(u)$ on $B$, and the first line of Eq. (2.3) (lines 395–399) equates $f_\theta((\mathbf{x}\setminus\{u\})\cup\{u\}\mid B) / f_\theta(\mathbf{x}\setminus\{u\}\mid B)$ with $j_\theta((\mathbf{x}\setminus\{u\})\cup\{u\}\mid B) / j_\theta(\mathbf{x}\setminus\{u\}\mid B)$.
- **Note**: On a bounded Borel window $B$ with $\pi(u) > 0$ finite on $B$, the Radon–Nikodym derivative between $\nu$-factorial Lebesgue integration and $\Pi_\pi$ carries the pointwise factor $\prod_{x\in\mathbf{x}} \pi(x)^{-1}$, so $f(\mathbf{x} \mid B) = j(\mathbf{x} \mid B)\exp\{\int_B \pi(u)\,\mathrm{d}u\}\prod_{x\in\mathbf{x}}\pi(x)^{-1}$ and $f(\mathbf{x}\cup\{u\}\mid B)/f(\mathbf{x}\setminus\{u\}\mid B) = \lambda(u;\mathbf{x}\setminus\{u\}\mid B)/\pi(u)$. Both formulas hold verbatim in the paper's subsequent special case $\pi \equiv 1$ (line 381).
- **Lean counterexamples & amended theorems** ([PapangelouAndJanossy.lean](Papers/arxiv_2406_07075/PapangelouAndJanossy.lean)):
  - Counterexamples on unit-rate Poisson $P$ on $B = [0,1] \subseteq \mathbb{R}$ with $\pi \equiv 2$: `poissonDensity_unweighted_counterexample_real` (the unweighted density integrates to $e \neq 1$) and `papangelouFinite_unweighted_pi_counterexample_real` ($f(\{0\}\mid B)/f(\emptyset\mid B) = 1/2 \neq 1$).
  - Amended statements: `map_window_eq_withDensity_windowPoisson_of_isBounded_lt_top` / `map_window_eq_withDensity_windowPoisson` ($\pi \equiv 1$) and `map_window_eq_withDensity_windowPoisson_withDensity_of_isBounded_lt_top` / `map_window_eq_withDensity_windowPoisson_withDensity` (general positive $\pi$).

### 2. Energy Difference in Localized Conditional Intensity (`§2.1.3`, Eq. (2.3), lines 399–403)

- **Source statement (`arXiv:2406.07075v1`)**: Eq. (2.3) (line 403) writes $\lambda_\theta(u;\mathbf{x}\mid B) = \exp\{-E_\theta(\mathbf{x}\cup\{u\}\mid B) + E_\theta(\mathbf{x}\mid B)\}$ without removing $u$ from $\mathbf{x}$ in the second term.
- **Note**: Whenever $u \in \mathbf{x}$, $\mathbf{x} \cup \{u\} = \mathbf{x}$, so $\exp\{-E_\theta(\mathbf{x}\cup\{u\}\mid B) + E_\theta(\mathbf{x}\mid B)\} = 1$, matching lines 395–399 only when $\mathbf{x}$ is replaced by $\mathbf{x}\setminus\{u\}$ (or when $u \notin \mathbf{x}$).
- **Lean counterexample & amended theorems** ([PapangelouAndJanossy.lean](Papers/arxiv_2406_07075/PapangelouAndJanossy.lean)):
  - Counterexample `papangelouFinite_without_erase_counterexample_real`: for the rate-$1/2$ Poisson process on $[0,1]$ at $\mathbf{x} = \{0\}$ and $u = 0$, $\exp(-E(\{0\} \cup \{0\}))/\exp(-E(\{0\})) = 1 \neq 1/2$.
  - Amended theorems: `papangelouRatio_energy` and `papangelouRatio_energy_real` (with $\mathbf{x}\setminus\{u\}$).

### 3. Generating-Functional Formula for Dependent Thinnings (`§3`, Theorem 1, lines 1038–1120)

- **Source statement (`arXiv:2406.07075v1`)**: Theorem 1 (lines 1038–1069) asserts that any locally stable point process $X$ with conditional intensity $\lambda(\cdot;\cdot) \le \alpha$ and marginal retention probability $p_{\lambda,\alpha}(u)$ satisfies $G(1 - g) = \exp\{-\int_{\mathcal{S}} g(u)\alpha p_{\lambda,\alpha}(u)\,\mathrm{d}u\}$ for all $f = 1 - g \in \mathcal{V}(\mathcal{S})$, and in particular $\mathcal{V}(B) = \exp\{-\int_B \alpha p_{\lambda,\alpha}(u)\,\mathrm{d}u\}$.
- **Note**: In lines 1088–1115, the proof moves $\mathbb{E}[\cdot \mid Y]$ inside the product $\prod_{x\in Y}$ and replaces $\mathbb{P}(M(x) = 1 \mid Y)$ by the unconditional marginal $p_{\lambda,\alpha}(x)$, which requires conditional independence across distinct sites given $Y$. Conversely, any point process whose generating functional satisfies $G(1 - g) = \exp\{-\int_{\mathcal{S}} g(u)\,\mathrm{d}\Lambda(u)\}$ for all $f \in \mathcal{V}(\mathcal{S})$ is necessarily a Poisson point process of intensity $\Lambda$.
- **Lean counterexample & positive characterization** ([BetschJanossyAndThinning.lean](Papers/arxiv_2406_07075/BetschJanossyAndThinning.lean)):
  - Counterexample `hardCoreGibbsMeasure_Icc_counterexample_thmGF`: the locally stable ($\alpha = 1$), repulsive hard-core Gibbs measure on $[0,1] \subseteq \mathbb{R}$ (radius $R = 2$) satisfies `SatisfiesGeneralGNZ` yet has $\mathcal{V}([0,1]) = 1/2$ and $G(1 - \frac{1}{2}\mathbf{1}_{[0,1]}) = 3/4$ (`hardCoreGibbsMeasure_Icc_generatingFunctional`, `hardCoreGibbsMeasure_Icc_voidProb`), so $(3/4)^2 = 9/16 \neq 1/2$ refutes $G(1-g) = \exp\{-\int g q\,\mathrm{d}u\}$ for every density $q$.
  - Positive theorem & converse: `generatingFunctional_independentThinning_poisson_of_isBounded_lt_top` / `generatingFunctional_independentThinning_poisson` (holds for independent $p$-thinning) and `isPoissonRandomMeasure_of_generatingFunctional` (Poisson converse).

### 4. Empty-Configuration Conjecture (`§3.1`, Conjecture 1, lines 1241–1255)

- **Source statement (`arXiv:2406.07075v1`)**: Conjecture 1 (lines 1241–1255) conjectures that $p_{\lambda,\alpha}(u) = \lambda(u;\emptyset)/\alpha$, giving $G(1 - g) = \exp\{-\int_{\mathcal{S}} g(u)\lambda(u;\emptyset)\,\mathrm{d}u\}$ and $\mathcal{V}(B) = \exp\{-\int_B \lambda(u;\emptyset)\,\mathrm{d}u\}$.
- **Note**: By the Poisson converse noted in Item 3, this formula holds if and only if $X$ is a Poisson process with intensity $\lambda(\cdot;\emptyset)\,\mathrm{d}\nu$. It fails for locally stable non-Poisson Gibbs models, including both continuum hard-core Gibbs processes and `1`-site Ising models.
- **Lean counterexamples & equivalence** ([ConjectureAndIntensityBounds.lean](Papers/arxiv_2406_07075/ConjectureAndIntensityBounds.lean), [DiscreteRandomFields.lean](Papers/arxiv_2406_07075/DiscreteRandomFields.lean)):
  - Equivalence `isEmptyIntensityGenFun_iff_isPoissonRandomMeasure`.
  - Refutations: `hardCore_not_isEmptyIntensityGenFun_real` ($1/2 \neq e^{-1}$ on $[0,1]$) and `ising_section4_counterexamples` ($1/4 \neq e^{-3}$ on the `1`-site Ising model).

### 5. Missing Logarithm in Energy-Form Score Equation (`§3.1`, line 1337)

- **Source statement (`arXiv:2406.07075v1`)**: Line 1337 equates the score function $s(\theta,\mathbf{x}) = \nabla_\theta \ell(\theta;\mathbf{x}) = \nabla_\theta \log j_\theta(\mathbf{x})$ with $\bigl(-\nabla_\theta E_\theta(\mathbf{x}) + \nabla_\theta E_\theta(\emptyset) - \int_{\mathcal{S}} \nabla_\theta(\alpha p_{\lambda,\alpha}(u;\theta))\,\mathrm{d}u\bigr) j_\theta(\mathbf{x})$.
- **Note**: Multiplying by $j_\theta(\mathbf{x})$ computes $\nabla_\theta j_\theta(\mathbf{x}) = j_\theta(\mathbf{x}) \nabla_\theta \log j_\theta(\mathbf{x})$ rather than the score $\nabla_\theta \log j_\theta(\mathbf{x})$.
- **Lean counterexample & amended theorem** ([ConjectureAndIntensityBounds.lean](Papers/arxiv_2406_07075/ConjectureAndIntensityBounds.lean)):
  - Counterexample `score_mul_janossy_counterexample`: for a rate-$\theta$ Poisson process on $[0,1]$ at $\theta = 1$ and $\mathbf{x} = \emptyset$, the score equals $-1$ whereas $(-1) j_1(\emptyset) = -e^{-1} \neq -1$.
  - Amended theorems: `hasFDerivAt_logLikelihood_energy_of_voidExp` (arbitrary real normed space $\Theta$) and `hasDerivAt_logLikelihood_energy_of_voidExp` (1D specialization), each proving both the unmultiplied score and the $j_\theta(\mathbf{x})$-multiplied derivative of $j_\theta$.

### 6. Hard-Core Radius Estimator Bound (`§3.1`, line 1386)

- **Source statement (`arXiv:2406.07075v1`)**: Following the hard-core likelihood display $j_\theta(\mathbf{x}) = \beta^{\#\mathbf{x}}\mathbf{1}\{d(x_i,x_j) > R \text{ for all } x_i,x_j \in \mathbf{x}, x_i \neq x_j\} e^{-\beta|\mathcal{S}|}$ (lines 1375–1384), line 1386 states that "the estimate of the hard-core distance $R$ must be at least as large as the smallest distance between any two points of $\mathbf{x}$."
- **Note**: The strict indicator $\mathbf{1}\{d(x_i,x_j) > R \text{ for all } i \neq j\}$ vanishes whenever $R \ge \min_{i \neq j} d(x_i,x_j)$, so positive (maximum-likelihood) estimates require $0 \le R < \min_{i \neq j} d(x_i,x_j)$ (at most the minimum interpoint distance, strictly when $> R$ is enforced).
- **Lean counterexample & repaired MLE theorem** ([ConjectureAndIntensityBounds.lean](Papers/arxiv_2406_07075/ConjectureAndIntensityBounds.lean)):
  - Counterexample `hardCore_mle_radius_counterexample`: for two points $\{0, 1\} \subseteq [0,2]$, $R = 1$ gives zero likelihood for all $\beta \ge 0$, whereas $R = 1/2$ at $\beta = 1$ gives $e^{-2} > 0$.
  - Exact abundance MLE under the amended condition $R < d(x_i,x_j)$: `hardCore_mle_beta`.

### 7. Discrete Ising Local Characteristics, Odds Ratio, and Sequential Log-Likelihood (`§4`, lines 1731–1768)

- **Source statement (`arXiv:2406.07075v1`)**:
  1. Lines 1731–1740 write the Ising local characteristic $\tilde{\pi}_i(x_i \mid \vec{\mathbf{x}}_{-i};\theta) = \sigma\bigl(\theta_1 + \theta_2 \sum_{y \in \vec{\mathbf{x}}_{-i} : x_i \sim y}(\mathbf{1}\{y=1\}-\mathbf{1}\{y=0\})\bigr)$ independently of $x_i$ and without a factor of $2$.
  2. Line 1742 states $\tilde{\pi}_i(1 \mid \vec{\mathbf{x}}_{-i};\theta) = \lambda_\theta(s_i;\{s_j : x_j = 1\})$ and $\tilde{\pi}_i(0 \mid \vec{\mathbf{x}}_{-i};\theta) = 1 - \lambda_\theta(s_i;\{s_j : x_j = 1\})$.
  3. Lines 1743–1766 write $\ell(\theta;\vec{\mathbf{x}}) = \sum_{i=1}^k \mathbf{1}\{x_i=1\} \log \tilde{\pi}_i(1 \mid (x_j : 1 \le j \le i, x_j = 1);\theta) - \tilde{\pi}_i(1 \mid (0,\dots,0);\theta)$ under Conjecture 1.
- **Discrepancies**:
  1. Flipping a spin $s(x_i) \in \{-1, +1\}$ changes $s(x_i)$ by $2$, so $\lambda(s_i; \vec{\mathbf{x}}_{-i}) = \exp\{2\beta (h_i + \sum_{y \neq i} J_{iy} s(\omega_y))\}$ and $\tilde{\pi}_i(1 \mid \vec{\mathbf{x}}_{-i}) = \sigma\bigl(2\beta(h_i + \sum_{y \neq i} J_{iy} s(\omega_y))\bigr)$ (while $\tilde{\pi}_i(0 \mid \vec{\mathbf{x}}_{-i}) = 1 - \tilde{\pi}_i(1 \mid \vec{\mathbf{x}}_{-i})$).
  2. By `discretePapangelou_eq_localCharacteristic_div` and `localCharacteristic_true_eq_div_one_add`, the Papangelou intensity is the conditional *odds ratio* $\lambda = \tilde{\pi}_i(1 \mid \vec{\mathbf{x}}_{-i}) / \tilde{\pi}_i(0 \mid \vec{\mathbf{x}}_{-i})$, whence $\tilde{\pi}_i(1 \mid \vec{\mathbf{x}}_{-i}) = \lambda / (1 + \lambda)$ and $\tilde{\pi}_i(0 \mid \vec{\mathbf{x}}_{-i}) = (1 + \lambda)^{-1}$ (and $\lambda$ can exceed $1$).
  3. In the discrete sequential log-likelihood, each factor is $\log \lambda(s_i; \{s_j : j < i, x_j = 1\})$ strictly preceding $i$ (since $j \le i$ puts $s_i$ in the conditioning configuration, forcing $\lambda(s_i; \cdot \cup \{s_i\}) = 0$) plus $\log P(\{\emptyset\})$ rather than subtracting $\tilde{\pi}_i(1 \mid \vec{0})$ (and Conjecture 1 does not hold for the Ising model).
- **Lean counterexample & amended theorems** ([DiscreteRandomFields.lean](Papers/arxiv_2406_07075/DiscreteRandomFields.lean)):
  - Combined counterexample `ising_section4_counterexamples`: on a `1`-site Ising model ($\beta = 1$, $J = 0$, $h = \frac{1}{2}\log 3$), $\tilde{\pi}_1(1) = 3/4 \neq \sqrt{3}/(1+\sqrt{3})$, $\lambda(\emptyset) = 3 \neq 3/4$, $1 - \lambda(\emptyset) = -2 \neq 1/4$, Conjecture 1 fails ($1/4 \neq e^{-3}$), $\log P(\{s_0\}) = \log(3/4) \neq \log(3/4) - 3/4$, and $\lambda(s_0; \{s_0\}) = 0$.
  - Amended theorems: `ising_discretePapangelou_real`, `ising_localCharacteristicReal_true`, `ising_localCharacteristicReal_true_symm`, `discretePapangelou_eq_localCharacteristic_div`, `localCharacteristic_true_eq_div_one_add`, and `sequential_likelihood_discretePapangelou`.

## Source & Attribution

- **Title**: *New density/likelihood representations for Gibbs models based on generating functionals of point processes*
- **Author(s)**: Ottmar Cronie
- **Copyright**: Copyright © 2024 Ottmar Cronie (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2406.07075 (`arXiv:2406.07075v1`); arXiv math.PR (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Target source**: `main.tex` (`arXiv:2406.07075v1`), strictly compiled Sections 1–4 before `\end{document}` (line 1831). Uncompiled comments and trailing post-`\end{document}` draft material (lines 1835–2285) are ignored; Sections 5–6 (Discussion and Acknowledgements) contain no formal mathematical claims.
- **Axioms**: Standard Lean axioms only (`propext`, `Classical.choice`, `Quot.sound`), with zero imported `megatheorem` axioms and zero open-conjecture `Prop` hypotheses outside the paper's own conditional Section 3.1 results under Conjecture 1 (`IsEmptyIntensityGenFun`).
- **Scope & statement discrepancies**: Every theorem, density identity, score/posterior derivation, intensity inequality, discrete random field reduction, and Ising local-characteristic formula in Sections 2–4 is formalized on canonical point-configuration (`PointConfig`), Poisson/Gibbs specification measure, GNZ, and finite Ising Gibbs carriers—covering arbitrary Polish metric Borel spaces (`[MetricSpace S] [PolishSpace S] [BorelSpace S]` with boundedly finite reference measure) and separable metric Borel spaces (`[MetricSpace S] [SecondCountableTopology S] [BorelSpace S]`), alongside specialized `[ProperSpace S] [IsLocallyFiniteMeasure ν]` corollaries. Where compiled preprint statements fail as stated—most notably Theorem 1 for dependent thinnings and Conjecture 1, both proved equivalent to the underlying process being Poisson and refuted on the unit-interval hard-core Gibbs measure and `1`-site Ising model—both the exact hypotheses under which the formulas hold and compiled counterexamples on genuine Gibbs/Poisson/Ising models are provided; see `## Formalization Notes`.

## Section-to-Module Mapping

| Source section (`main.tex` lines) | Lean module | Main formalized content |
|:--- |:--- |:--- |
| §2 (`274`–`287`) | [PolishPointConfig.lean](Papers/arxiv_2406_07075/PolishPointConfig.lean) | Separable-metric configuration measurability, Polish `ofMeasure` Giry retraction, and boundedly finite Poisson / Slivnyak–Mecke identities |
| §2.1.1 (`292`–`307`) | [GeneratingFunctionals.lean](Papers/arxiv_2406_07075/GeneratingFunctionals.lean) | Generating-functional test space `V(S)` (`IsGenFunTest`), `generatingFunctional`, `voidProbConfig`, and Poisson evaluations |
| §2.1.2–§2.2 (`309`–`460`) | [PapangelouAndJanossy.lean](Papers/arxiv_2406_07075/PapangelouAndJanossy.lean) | `SatisfiesGeneralGNZ`, `higherPapangelou`, `productDensity`, `IsLocallyStable`, `IsAttractive`, `IsRepulsive`, `HasLocalJanossyDensity`, Poisson-reference densities (`*_of_isBounded_lt_top` on Polish spaces), `energyJanossy`, `logLikelihood`, `logPseudolikelihood`, and §2.1.3 formalization notes counterexamples |
| §3 (`496`–`650`, `1003`–`1221`) | [BetschJanossyAndThinning.lean](Papers/arxiv_2406_07075/BetschJanossyAndThinning.lean) | Multivariate GNZ, Betsch local Janossy representation (`betschJanossy`, `betschJanossy_cond_void`, `betschJanossy_univ_eq`) on separable metric Borel spaces, independent-thinning generating functional on Polish spaces (`generatingFunctional_independentThinning_poisson_of_isBounded_lt_top`), Poisson characterization converse (`isPoissonRandomMeasure_of_generatingFunctional`), and hard-core refutation of Theorem 1 |
| §3.1 (`1225`–`1488`) | [ConjectureAndIntensityBounds.lean](Papers/arxiv_2406_07075/ConjectureAndIntensityBounds.lean) | Conjecture 1 (`IsEmptyIntensityGenFun`), Poisson equivalence & hard-core refutation, conditional log-likelihood/score/posterior/ratio identities (`hasFDerivAt_logLikelihood_of_voidExp`, `hasFDerivAt_logLikelihood_energy_of_voidExp`, `posteriorMeasure`), hard-core MLE (`hardCore_mle_beta`), intensity bounds, and §3.1 formalization notes counterexamples |
| §4 (`1674`–`1777`) | [DiscreteRandomFields.lean](Papers/arxiv_2406_07075/DiscreteRandomFields.lean) | Measurable equivalence `PointConfig V ≃ᵐ (V → Bool)` (`pointConfigBoolEquiv`), discrete `hasLocalJanossyDensity_count`, `discretePapangelou` & GNZ/Betsch reconstruction, repaired sequential log-likelihood, `localCharacteristic`, finite Ising formulas, and `ising_section4_counterexamples` |
