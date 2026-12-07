# Random Circuit Sampling: Fourier Expansion and Statistics (`arXiv:2404.00935v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of the mathematical definitions, Fourier–Walsh identities, noise models, statistical estimators, Porter–Thomas moment calculations, parameter-fitting identities, and source statement discrepancies in Gil Kalai, Yosef Rinott, and Tomer Shoham, *Random Circuit Sampling: Fourier Expansion and Statistics* (`arXiv:2404.00935v1`).

## Formalization Notes

The notes below record the four mathematical statement discrepancies observed in `main.tex` (`arXiv:2404.00935v1`) under the paper's standing definitions and conventions, together with compiling Lean 4 counterexamples in [ErrataCounterexamples.lean](Papers/arxiv_2404_00935/ErrataCounterexamples.lean) and the sharp amended statements proved across [NoiseModels.lean](Papers/arxiv_2404_00935/NoiseModels.lean), [FourierEstimators.lean](Papers/arxiv_2404_00935/FourierEstimators.lean), and [FidelityEstimators.lean](Papers/arxiv_2404_00935/FidelityEstimators.lean).

### 1. Secondary Readout Signal Normalization (`main.tex:482` vs. `main.tex:959`)

- **Compiled source**: Equation (7) (`main.tex:482`) writes
  $$\mathcal{N}_C^{\mathrm{ro}}(x) = T_{1-2q}(\mathcal{P}_C(x)) - (1 - 2q)^n \mathcal{P}_C(x),$$
  while Section 4.4 (Equation (18), `main.tex:959`) uses $\mathcal{N}_C^{\mathrm{ro}}$ as the conditional distribution of outcomes experiencing zero gate errors and at least one readout error:
  $$\phi \mathcal{P}_C + (\phi_g - \phi)\mathcal{N}_C^{\mathrm{ro}} + (1 - \phi_g)/M = \phi_g T_{1-2q}(\mathcal{P}_C) + (1 - \phi_g)/M, \qquad \phi = \phi_g (1 - q)^n.$$
- **Note**: Under independent per-qubit bit-flip rate $q$, the zero-readout-error probability is $(1 - q)^n$ (`main.tex:1267`), not $(1 - 2q)^n$. Moreover, subtracting $(1 - q)^n \mathcal{P}_C(x)$ leaves total mass $1 - (1 - q)^n$ rather than $1$, so conditional normalization requires dividing by $1 - (1 - q)^n$.
- **Counterexamples**: On the 1-qubit Born-rule simplex `oneQubitBornSimplex` ($P(0) = 16/25$, $P(1) = 9/25$) at $q = 1/4$ and $\phi_g = 1/2$, `erratum_paperSecondarySignal_sum_ne_one` proves $\sum_x \mathrm{paperSecondarySignal}\,(1/4)\,P\,x = 1/2 \ne 1$, and `erratum_paperSecondarySignal_fails_symmReadout` proves that substituting `paperSecondarySignal` into the mixture identity at $x = (0)$ violates Equation (18). `erratum_unnormReadoutSignal_sum_ne_one` likewise checks $\sum_x \mathrm{unnormReadoutSignal}\,(1/4)\,P\,x = 1/4 \ne 1$.
- **Formalization**: `condReadoutDist q P x = (T_{1-2q} P x - (1 - q)^n P x) / (1 - (1 - q)^n)` (`NoiseModels.lean`) sums to $1$ for $n \ge 1, q \in (0, 1]$ (`sum_condReadoutDist`, `repair_condReadoutDist_oneQubit_sum`) and satisfies Equation (18) with exact equality (`symmReadout_primary_secondary_decomp`, `repair_symmReadout_oneQubit`).

### 2. Omitted Degree-0 Term $U_0 = N / 2^n$ in Positive-Degree Sum (`main.tex:808`)

- **Compiled source**: Section 4.2 (`main.tex:808`) states
  $$U_1 + U_2 + \dots + U_n = \sum_{i=1}^N P(z_i),$$
  and immediately deduces $\mathcal{F}_{\mathrm{XEB}} = \frac{M}{N}(U_1 + \dots + U_n)$ (Equation (13), `main.tex:810`).
- **Note**: Since $P = P_0 + P_1 + \dots + P_n$ with $P_0(x) = 2^{-n}$, the full sum is $U_0 + U_1 + \dots + U_n = \sum_{i=1}^N P(z_i)$ where $U_0 = N / 2^n > 0$. Thus $\sum_{k=1}^n U_k = \sum_{i=1}^N P(z_i) - N / 2^n$, which makes Equation (13) (`main.tex:810`) exact (as the $-1$ offset in $\mathcal{F}_{\mathrm{XEB}}$ cancels $\frac{2^n}{N} U_0 = 1$) while rendering `main.tex:808` false for every $N \ge 1$.
- **Counterexamples**: `erratum_sum_levelStatU_Icc_ne` proves $\sum_{k=1}^n U_k \ne \sum_{j=1}^N P(z_j)$ for all $n \in \mathbb{N}$, $N \ge 1$, probability distributions $P$, and samples $z$; `erratum_sum_levelStatU_Icc_witness` instantiates this on `oneQubitP` and `oneQubitSample`.
- **Formalization**: `sum_levelStatU_Icc` ($\sum_{k=1}^n U_k = \sum_{j=1}^N P(z_j) - N/2^n$) and `fxebSample_eq_sum_levelStatU` (`FourierEstimators.lean`, `repair_fxebSample_oneQubit`).

### 3. Normalization Factors $2^n$ and $N$ in Fourier Formulas (`main.tex:825, 879, 881, 894, 963–966`)

- **Compiled source**: Under $\langle f, g \rangle = 2^{-n}\sum_x f(x)g(x)$ (`main.tex:275`), $\widehat{f}(S) = \langle f, W_S \rangle$ (`main.tex:295`), and empirical counts $A(x)$ summing to $N$ (`main.tex:878`), the text states:
  1. $\Lambda_k = U_k / \gamma_k$ (Equation (14), `main.tex:825`),
  2. $U = \frac{M}{N} \langle A, P \rangle$ (`main.tex:879`) and $M U_k = \frac{M}{N}\sum_{|S|=k} \widehat{A}(S)\widehat{P}(S)$ (`main.tex:881`),
  3. $\widehat{A}([n])$ equals the count difference $N_{\mathrm{even}} - N_{\mathrm{odd}}$ (`main.tex:894`), and
  4. $\frac{1}{N}\sum_{i=1}^N \mathcal{N}_C^{\mathrm{ro}}(x_i) = \langle A, \mathcal{N}_C^{\mathrm{ro}} \rangle = \langle A, T_{1-2q}\mathcal{P}_C - (1-q)^n \mathcal{P}_C \rangle$ (Equation (19), `main.tex:963–966`).
- **Note**: Because $\sum_x A(x) f(x) = 2^n \langle A, f \rangle$, these identities omit factors of $2^n$ and $N$ (and item 4 also omits the $(1 - (1-q)^n)^{-1}$ normalization of $\mathcal{N}_C^{\mathrm{ro}}$):
  - $U_k = 2^n \sum_{|S|=k} \widehat{A}(S)\widehat{P}(S)$, so the unbiased estimator of the relative degree-$k$ attenuation $\alpha_k$ in `twoParamNoiseDist` (and matching Equation (15) at $k=n$, $\Lambda_n = \frac{1}{N}\frac{\widehat{A}([n])}{\widehat{P}([n])}$, `main.tex:892`) is $U_k / (2^n N \gamma_k)$, not $U_k / \gamma_k$.
  - $\mathcal{F}_{\mathrm{XEB}} = \frac{2^{2n}}{N}\langle A, P \rangle - 1$, $\widehat{A}([n]) = 2^{-n}(N_{\mathrm{even}} - N_{\mathrm{odd}})$, and $\frac{1}{N}\sum_{i=1}^N \mathcal{N}_C^{\mathrm{ro}}(x_i) = \frac{2^n}{N} \langle A, \mathcal{N}_C^{\mathrm{ro}} \rangle$.
- **Counterexamples**: On `oneQubitBornSimplex` ($n = 1$) with `oneQubitSample` ($N = 2$) and `oneQubitTripleSample` ($N = 3$):
  - `erratum_paperLambdaEstimator_expect_ne` ($\mathbb{E}[U_1/\gamma_1] = 2 \ne 1/2$ under $\phi = 1/2$),
  - `erratum_paperLambdaEstimator_top_ne_formula` ($U_1/\gamma_1 = 100/7 \ne 25/7$),
  - `erratum_levelStatU_mul_ne` (`main.tex:881`: $14/25 \ne 7/50$),
  - `erratum_fxebSample_cubeInner_ne` (`main.tex:879`: $7/25 \ne 16/25$),
  - `erratum_fourierCoeff_sampleCounts_top_ne` (`main.tex:894`: $1 \ne 2$),
  - `erratum_sampleMean_secondary_ne` and `erratum_sampleMean_secondary_oneQubitSample_ne` (`main.tex:963–966`: $9/25 \ne 27/50$ and $27/50 \ne 27/200$ at $N = 3$, and $9/25 \ne 9/100$ at $N = 2$).
- **Adjusted formulations**: `normLambdaEstimator` (`integral_normLambdaEstimator_eq`, `normLambdaEstimator_top`, `repair_normLambdaEstimator_oneQubit_expect`, `repair_normLambdaEstimator_top_oneQubit`), `levelStatU_eq_sum_fourierCoeff`, `fxebSample_eq_cubeInner_sub_one`, `fourierCoeff_sampleCountsReal_univ`, and `sampleMean_condReadoutDist_eq_sum_fourierCoeff`.

### 4. Finite-$n$ Porter–Thomas Bias of $U$ (`main.tex:2703`)

- **Compiled source**: Appendix B (`main.tex:2703`) states: "Recall that the estimator $U$ is unbiased over all random circuits but it is biased over an individual random circuit."
- **Note**: For a fixed circuit $w$ under Google's noise model $\phi w + (1 - \phi) 2^{-n}$, $\mathbb{E}[U] = \phi(2^n w^{(2)} - 1)$ (`integral_estimatorU_googleNoise`). Under the Porter–Thomas law $\mathrm{Dir}(1, \dots, 1)$ on $\Omega_n$ (`porterThomasMeasure n`), $\mathbb{E}_{w \sim \mathrm{PT}}[w^{(2)}] = \frac{2}{2^n + 1}$ (`integral_probPowerSum_two_porterThomasMeasure`), yielding
  $$\mathbb{E}_{w \sim \mathrm{PT}}\bigl[\mathbb{E}_{n \sim \mathrm{Mult}(N, \mathbf{N}_w)}[U(w, n)]\bigr] = \frac{2^n - 1}{2^n + 1}\,\phi.$$
  Hence $U$ is strictly biased downward by $(2^n - 1)/(2^n + 1) < 1$ for every finite qubit count $n \ge 1$ when $\phi > 0$ (the bias vanishes exponentially as $n \to \infty$, whereas $T^2$ is strictly unbiased for $\phi^2$ at every $n \ge 1$).
- **Counterexamples**: `erratum_estimatorU_porterThomas_ne_general` (all $n \ge 1$, $N \ge 1$, $\phi \in (0, 1]$) and `erratum_estimatorU_porterThomas_witness` ($n = 1, N = 2, \phi = 1/2$, giving $1/6 \ne 1/2$).
- **Adjusted formulations**: `integral_porterThomas_integral_rescaled_estimatorU` (rescaling $U$ by $(2^n + 1)/(2^n - 1)$), `integral_estimatorV_googleNoise` (exact single-circuit unbiasedness of $V$), and `integral_porterThomas_integral_estimatorTSq` / `repair_estimatorTSq_porterThomas_witness` (exact Porter–Thomas unbiasedness of $T^2$).

## Source & Attribution

- **Title**: *Random Circuit Sampling: Fourier Expansion and Statistics*
- **Author(s)**: Gil Kalai, Yosef Rinott, Tomer Shoham
- **Copyright**: Copyright © 2024 Gil Kalai, Yosef Rinott, Tomer Shoham (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2404.00935 (`arXiv:2404.00935v1`); arXiv quant-ph (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All results in `Papers.arxiv_2404_00935` and its supporting `PaperLib.Analysis.BooleanFunction.Convolution` library module are proved **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero external axioms.

This formalization covers every mathematical definition, proposition, model identity, estimator formula, moment calculation, and numerical parameter identity in Sections 1–5 and Appendices A–B of `arXiv:2404.00935v1`. Empirical simulation logs, device data tables, and experimental figures from Google Sycamore, Weber QVM, IBM devices/Fake Guadalupe, and neutral-atom arrays in Sections 5–6 and Appendices A/C are non-theorem experimental data and are not part of the formalized mathematical claims. Four normalization and expectation discrepancies found in the preprint text are documented with compiling counterexamples and amended formulations in `## Formalization Notes`.

## Module Map

| Module | Contents |
|:--- |:--- |
| `PaperLib.Analysis.BooleanFunction.Convolution` | Coordinatewise XOR, hypercube convolution, product–convolution duality, Hamming-distance noise kernel, and bit-flip channel identity $T_{1-2q} f = f * (2^{\lvert \iota \rvert} B_q)$. |
| `Papers/arxiv_2404_00935.lean` | Root export module importing all paper formalization files. |
| `Papers/arxiv_2404_00935/NoiseModels.lean` | Fourier–Walsh characters, Proposition 2.1 ($\widehat{T_\rho f}(S) = \rho^{\lvert S \rvert}\widehat{f}(S)$), Born-rule distributions, Formula (77), Google's basic noise model, symmetric readout noise, two-parameter noise model $s T_{1-2q}(P) + (1-s)2^{-n}$, and primary/secondary readout signal decomposition. |
| `Papers/arxiv_2404_00935/FourierEstimators.lean` | Homogeneous degree-$k$ projections $P_k$, level-attenuated models, level energy $\gamma_k = \lVert P_k \rVert_2^2$, empirical counts $A(x)$, $\mathcal{F}_{\mathrm{XEB}}$ and $U_k$, spectral evaluation of $\Lambda_k$ and top-degree parity ratio, three-component noise mixtures, fast Fourier readout correlation, and multinomial unbiasedness of `normLambdaEstimator`. |
| `Papers/arxiv_2404_00935/FidelityEstimators.lean` | Power sums $w^{(k)}$ and Parseval variance, fidelity estimators $U$, $V$, MLE (log-likelihood concavity, score uniqueness, zero-mean population score), collision estimators $T^2$, $T$, and $S^2$, and exact Porter–Thomas Dirichlet moments (`porterThomasMeasure`), proving random-circuit unbiasedness of $T^2$ and identifying the $(2^n - 1)/(2^n + 1)$ finite-qubit bias factor of $U$. |
| `Papers/arxiv_2404_00935/ReadoutAndFitting.lean` | Explicit paper-level Walsh–Fourier and convolution identities, asymmetric bit-flip readout channel $N_{q_1, q_2}$ and its exact subset-mixing Fourier expansion, multinomial score cancellation, secondary-signal expectation, two-parameter $(s, q)$ MLE concavity in $s$, level-weighted $L^2$ fitting decomposition, numerical parameter checks, and joint 2-qubit Born-rule non-vacuity. |
| `Papers/arxiv_2404_00935/ErrataCounterexamples.lean` | Compiling Born-rule and Porter–Thomas counterexamples and adjusted formulations for the four statement discrepancies in `arXiv:2404.00935v1`. |

## Verification

- Build: `lake build PaperLib.Analysis.BooleanFunction.Convolution`
- Linter: `lake exe runLinter --no-build PaperLib.Analysis.BooleanFunction.Convolution`
- Module system: `lake exe module-system Papers.arxiv_2404_00935 PaperLib.Analysis.BooleanFunction.Convolution`
- Axiom audit: `lake exe axioms --module Papers.arxiv_2404_00935 PaperLib.Analysis.BooleanFunction.Convolution`
