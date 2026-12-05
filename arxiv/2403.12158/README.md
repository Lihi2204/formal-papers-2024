# Formalization of *Variational Approach for Efficient KL Divergence Estimation in Dirichlet Mixture Models* (`arXiv:2403.12158v1`)

Formalization in Lean 4 (`namespace Papers.arxiv_2403_12158`) of Samyajoy Pal and Christian
Heumann, *"Variational Approach for Efficient KL Divergence Estimation in Dirichlet Mixture Models"*
(`arXiv:2403.12158v1`, `main.tex`). All sound definitions,
derivations, and results in Sections 1–2.3 are proved under standard Lean axioms, while the
post-Proposition 1 self-identification remark for $D_{\mathrm{variational}}(f \Vert g)$ at
`main.tex:218` is formally refuted (see `## Refuted Key Results` and `## Formalization Notes`).

## Formalization Notes

Source: Samyajoy Pal and Christian Heumann, *"Variational Approach for Efficient KL Divergence
Estimation in Dirichlet Mixture Models"*, `arXiv:2403.12158v1`
(`main.tex`).

### 1. Self-identification claim for the variational KL approximation (`main.tex:218`)

* **Source claim (`main.tex:218`, `arXiv:2403.12158v1`)**:
  Section 2.3 states:
  > "$D_{{\rm va}{\rm ri}{\rm at}{\rm io}{\rm nal}}(f\Vert g)$ satisfies the self similarity and self
  > identification property. However, it may not always satisfy the positivity property."
* **Note**: While self-similarity holds (`Papers.arxiv_2403_12158.variationalKLDMM_self`)
  and positivity fails as noted (`Papers.arxiv_2403_12158.variationalKLDMM_not_nonneg`), the
  claimed self-identification property ($D_{\mathrm{variational}}(f \Vert g) = 0 \iff f = g$) does
  not hold in general, even when restricting to positive-parameter Dirichlet mixture models with
  all component weights strictly in $(0, 1)$, distinct component concentration vectors, and
  distinct mixture probability measures $f \neq g$.
* **Mechanism and counterexample**: Because $D_{\mathrm{variational}}(f \Vert g)$ can attain both
  strictly negative and strictly positive values across continuous one-parameter families of
  distinct Dirichlet mixture models, the intermediate value theorem produces distinct mixture
  distributions at which $D_{\mathrm{variational}}(f \Vert g) = 0$. Specifically, fixing
  $f = \frac{1}{2}\mathrm{Dir}(3, 1) + \frac{1}{2}\mathrm{Dir}(1, 3)$ and varying
  $g_s = \frac{1}{2}\mathrm{Dir}(s, s+1) + \frac{1}{2}\mathrm{Dir}(s+1, s)$ over $s \in [1, 3]$
  gives $D_{\mathrm{variational}}(f \Vert g_1) < 0$ and
  $D_{\mathrm{variational}}(f \Vert g_3) > 0$, yielding $s_0 \in [1, 3]$ with
  $D_{\mathrm{variational}}(f \Vert g_{s_0}) = 0$, whereas the second coordinate moment
  $\int p_0^2\,\mathrm{d}f = 7/20 > 1/3 \ge (s_0 + 1)/(4s_0 + 2) = \int p_0^2\,\mathrm{d}g_{s_0}$
  separates $f$ from $g_{s_0}$ as probability measures.
* **Formalization**:
  * Refutation theorem (under standard Lean axioms):
    `Papers.arxiv_2403_12158.variationalKLDMM_not_self_identifying`
  * Companion non-vacuity witness under the same standing hypotheses:
    `Papers.arxiv_2403_12158.variationalKLDMM_non_vacuity`
  * Downstream results not formalized (depend on refuted `main.tex:218`): `None` (no subsequent
    proposition or theorem in the paper relies on variational self-identification).

### 2. Normalizing denominator weights in optimal variational parameters (`main.tex:199`)

* **Source statement (`main.tex:199`, `arXiv:2403.12158v1`)**:
  In the proof of Proposition 1, the displayed formula for the optimal variational parameter writes
  $$
    \hat{\phi}_{b\vert a}
    = \frac{\omega_b e^{-D(f_a \Vert g_b)}}{\sum_{b}^{\prime} \pi_{b}^{\prime} e^{-D(f_a \Vert g_{b'})}},
  $$
  placing the mixture weights $\pi_{b'}$ of $f$ in the denominator instead of the mixture weights
  $\omega_{b'}$ of $g$ (moreover, in general $f$ and $g$ may have different numbers of components).
* **Note**: Using $\pi_{b'}$ in the denominator causes $\sum_b \hat{\phi}_{b|a}$ to fail to
  equal $1$ when $\pi \neq \omega$, violating the simplex constraint $\sum_b \phi_{b|a} = 1$ at
  `main.tex:187` and the cancellation step at `main.tex:212-215`.
* **Counterexample and formalization**:
  * Counterexample theorem (under standard Lean axioms):
    `Papers.arxiv_2403_12158.optimalPhi_pi_denom_not_normalized`
  * Amended definition and downstream Proposition 1 proofs: `Papers.arxiv_2403_12158.optimalPhi`
    normalizes by $\sum_{b'} \omega_{b'} \exp(-D(f_a \Vert g_{b'}))$, which is verified to satisfy
    unique maximization (`Papers.arxiv_2403_12158.variationalLowerBound_le_optimalPhi`,
    `Papers.arxiv_2403_12158.variationalLowerBound_eq_optimalPhi_iff`) and yield the closed-form
    variational approximation (`Papers.arxiv_2403_12158.variationalKLDMM_eq_optimal_diff`).

## Source & Attribution

- **Title**: *Variational Approach for Efficient KL Divergence Estimation in Dirichlet Mixture Models*
- **Author(s)**: Samyajoy Pal, Christian Heumann
- **Copyright**: Copyright © 2024 Samyajoy Pal, Christian Heumann (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2403.12158 (`arXiv:2403.12158v1`); arXiv stat.ML (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All declarations are proved strictly under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`), with no `sorry`s and no additional axioms.

* **Formalized mathematical scope**: Covers all definitions, derivations, and mathematical claims in
  Sections 1, 2.1, 2.2, and 2.3 of `main.tex` (`arXiv:2403.12158v1`),
  building on canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers (including the reusable
  closed-form Dirichlet KL library module `PaperLib.InformationTheory.KullbackLeibler.Dirichlet`).
* **Refuted and repaired source claims**: The self-identification claim for the variational KL
  approximation at `main.tex:218` is refuted under all standing DMM hypotheses in
  `Papers.arxiv_2403_12158.variationalKLDMM_not_self_identifying` (see `## Refuted Key Results`
  and `## Formalization Notes`). Additionally, the denominator typo $\pi_{b'}$ in Eq. (13) (`main.tex:199`) is
  documented (`Papers.arxiv_2403_12158.optimalPhi_pi_denom_not_normalized`) and repaired using the
  target weights $\omega_{b'}$ in `Papers.arxiv_2403_12158.optimalPhi`, so Proposition 1 holds as
  intended.
* **Empirical sections**: Sections 3 and 4 (Tables 1 and 2) report empirical runtime
  and KL comparison experiments on simulated and `Modencodefly` gene-expression datasets and contain
  no mathematical theorems.

## Refuted Key Results

- **Proposition 1 post-proof remark (main.tex:218)** (`arXiv:2403.12158v1`, Section 2.3): Proposition 1 itself (`main.tex:168-217`) is proved in `Papers.arxiv_2403_12158.variationalKLDMM_eq_optimal_diff`, whereas the immediately following remark at `main.tex:218` claiming self-identification ($D_{\mathrm{variational}}(f \Vert g) = 0 \iff f = g$) is formally refuted under standard Lean axioms and all standing DMM hypotheses by `Papers.arxiv_2403_12158.variationalKLDMM_not_self_identifying` (paired with joint non-vacuity witness `Papers.arxiv_2403_12158.variationalKLDMM_non_vacuity`); see `## Formalization Notes`.

Downstream results not formalized (depend on refuted Proposition 1 post-proof remark at `main.tex:218`): None (all other mathematical claims in §§1–2.3 are proved).

## Notation Conventions

* **Second mixture parameter vector (`main.tex:109`, `main.tex:172`)**: The source paper writes
  $\mathrm{Dir}(\mathbf{x}; \boldsymbol{\alpha}_b)$ for the components of $g$ despite also writing
  $\mathrm{Dir}(\mathbf{x}; \boldsymbol{\alpha}_a)$ for $f$. The formalization distinguishes the
  two concentration families as `α : A → ι → ℝ` and `β : B → ι → ℝ` (allowing distinct component
  index types `A` and `B`).
* **Componentwise variational bound (`main.tex:192-194`)**: In the derivation of Proposition 1, the
  source formula introduces variational weights $\phi_{b|a}$ inside $\langle \cdot \rangle_{f(\mathbf{x})}$,
  implicitly decomposing the outer expectation as $\sum_a \pi_a \langle \cdot \rangle_{f_a(\mathbf{x})}$
  (as in Hershey and Olsen, 2007). `Papers.arxiv_2403_12158.variationalLowerBound` follows this
  exact componentwise decomposition.

## Module Structure

* `PaperLib.InformationTheory.KullbackLeibler.Dirichlet` (`PaperLib/InformationTheory/KullbackLeibler/Dirichlet.lean`):
  Closed-form Dirichlet KL divergence `InformationTheory.dirichletKL`, chart invariance
  (`klDiv_map_dirichletChart`), exact measure-theoretic identity (`klDiv_dirichletMeasure`,
  `toReal_klDiv_dirichletMeasure`), Gibbs positivity (`dirichletKL_nonneg`), parameter
  identifiability for $|\iota| \ge 2$ (`dirichletKL_eq_zero_iff`), and chart cross-entropy
  (`integral_dirichletChartPDFReal_mul_log_other`).
* `Papers/arxiv_2403_12158/Defs.lean` (`Papers.arxiv_2403_12158.Defs`):
  Dirichlet mixture measure `dirichletMixtureMeasure` via `TauCeti.Probability.finiteMixtureMeasure`,
  chart densities `dmmChartPDFReal` and `dmmChartPDF`, Hard EM definitions (`dmmLogLikelihood`,
  `dmmResponsibility`, `hardEMWeightEstimate`, `dirichletLogDensity`, `dirichletLogDensityGrad`),
  Monte Carlo estimator (`dmmLogDensityRatio`, `monteCarloKL`), and variational definitions
  (`dmmCrossLogLikelihood`, `variationalLowerBound`, `optimalPhi`, `variationalKLDMM`).
* `Papers/arxiv_2403_12158/MixtureEstimation.lean` (`Papers.arxiv_2403_12158.MixtureEstimation`):
  - **Section 1 (Exact DMM KL properties)**: mutual absolute continuity, chart reduction, finite KL,
    self-similarity (`dmmKL_self`), self-identification (`dmmKL_eq_zero_iff`), and positivity
    (`dmmKL_nonneg`).
  - **Section 2.1 (Hard EM and MLE)**: probability axioms for responsibilities, classification vs.
    mixture log-likelihood bound (`classificationLogLikelihood_le_dmmLogLikelihood`), unique
    optimality of `hardEMWeightEstimate` (`hardEMWeightEstimate_maximizes_logLikelihood`), and the
    digamma fixed-point stationarity condition (`dirichletClusterLogLikelihood_stationarity_iff`).
  - **Section 2.2 (Monte Carlo KL)**: unbiasedness (`integral_monteCarloKL`), strong-law
    convergence (`monteCarloKL_tendsto_ae`, `monteCarloKL_tendsto_ae_infinitePi`), $L^2$ integrability
    and exact variance formula (`variance_monteCarloKL`), two-stage sampling
    (`twoStageChartSampling_eq_withDensity`), self-similarity (`monteCarloKL_self`), and failure of
    positivity and finite-sample self-identification (`monteCarloKL_not_nonneg`,
    `monteCarloKL_not_self_identifying_finite`).
* `Papers/arxiv_2403_12158/VariationalKL.lean` (`Papers.arxiv_2403_12158.VariationalKL`):
  - **Theorem 1 (`main.tex:127-165`)**: single-component DMM specialization
    (`klDiv_dirichletMixture_single`, `toReal_klDiv_dirichletMixture_single`).
  - **Proposition 1 (`main.tex:168-217`)**: log-likelihood identity
    (`toReal_klDiv_dmm_eq_sub_crossLogLikelihood`), Jensen lower bound
    (`variationalLowerBound_le_crossLogLikelihood`), variational gap formula
    (`variationalLowerBound_eq_sum_sub_kl`), unique maximization at `optimalPhi`
    (`variationalLowerBound_le_optimalPhi`, `variationalLowerBound_eq_optimalPhi_iff`), and the
    closed-form variational KL difference (`variationalKLDMM_eq_optimal_diff`).
  - **Section 2.3 remarks & formalization notes (`main.tex:199, 218`)**: self-similarity (`variationalKLDMM_self`),
    denominator-typo counterexample (`optimalPhi_pi_denom_not_normalized`), non-positivity and
    positivity witnesses (`variationalKLDMM_not_nonneg`, `variationalKLDMM_pos_witness`),
    self-identification refutation (`variationalKLDMM_not_self_identifying`), and joint non-vacuity
    witness (`variationalKLDMM_non_vacuity`).
* `Papers/arxiv_2403_12158.lean` (`Papers.arxiv_2403_12158`):
  Umbrella export module importing all three paper modules.
