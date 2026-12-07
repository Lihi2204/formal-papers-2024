# Deconstructing the Goldilocks Zone of Neural Network Initialization (`arXiv:2402.03579v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical definitions, identities, spectral bounds, and asymptotic
limits in Artem Vysogorets, Anna Dawid, and Julia Kempe, *Deconstructing the Goldilocks Zone of
Neural Network Initialization* (`arXiv:2402.03579v2`, ICML 2024 / PMLR 235:49717–49732),
verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Module Map

- [`Papers/arxiv_2402_03579.lean`](Papers/arxiv_2402_03579/): root export module re-exporting all
  formalized components in `namespace Papers.arxiv_2402_03579`.
- [`Papers/arxiv_2402_03579/NotationAndCurvature.lean`](Papers/arxiv_2402_03579/NotationAndCurvature.lean) (Section 2,
  Section 4, Appendix C): temperature-scaled softmax $\sigma_T(z)$ and cross-entropy loss
  (Equation (1)), positive $L$-homogeneity, positive curvature $\mathrm{Tr}(H)/\|H\|_F$
  (Equation (2)), spectral and effective-rank bounds $1 \le \Gamma_p \le \sqrt{K-1}$
  for $\mathrm{diag}(p) - pp^\top$, uniform attainment $\Gamma_p = \sqrt{K-1}$, and the rational
  expression Equation (10).
- [`Papers/arxiv_2402_03579/GaussNewtonScaling.lean`](Papers/arxiv_2402_03579/GaussNewtonScaling.lean) (Section 3):
  first and second derivatives of cross-entropy, chain-rule gradient (Equation (3)) and
  Gauss–Newton Hessian decomposition (Equation (4)) for single samples and finite batches,
  $L$-homogeneous parameter scaling (Equation (5)), temperature-scaling invariance
  $T = \alpha^L \implies H' = \alpha^{-2} H$, one-hot G-term collapse, asymptotic decay rates
  $\mathcal{O}(\alpha^{2L-2})$ vs. $\mathcal{O}(\alpha^{L-2})$ at $T = 1$, and a concrete
  `2`-homogeneous quadratic witness.
- [`Papers/arxiv_2402_03579/RandomLogitModel.lean`](Papers/arxiv_2402_03579/RandomLogitModel.lean) (Section 4):
  expected Gauss–Newton G-term $\mathbb{E}_e G_*$ (Equation (7)) over general uncorrelated
  zero-mean residual spaces and product isotropic Gaussian residuals, orthogonal canonical block
  reduction, closed-form positive curvature (Equation (8)), monotonicity and
  strict monotonicity in the subspace dimension $d$, expected batch cross-entropy gradient and
  corrected Euclidean norm identity, and Jensen/Gibbs cross-entropy loss lower bounds.
- [`Papers/arxiv_2402_03579/SpectralLimits.lean`](Papers/arxiv_2402_03579/SpectralLimits.lean) (Appendices B and C):
  bi-level decreasing eigenspectrum of $\mathbb{E}_e G_*$, Bunch–Nielsen–Sorensen rank-1
  eigenvalue interlacing between $\mathrm{diag}(p) - pp^\top$ and $\mathrm{diag}(p)$, exact
  uniform spectrum, and cold-softmax asymptotics
  $\lim_{\epsilon \to 0^+} \Gamma^2_{p(S,\epsilon)} = 4(S-1)/(S+2)$ (`S = 2` and `S = 10`
  specializations) together with the rank-1 representation of $\mathrm{diag}(p) - pp^\top$ for
  $p(2, \epsilon)$.
- `## Formalization Notes`: two minor mathematical discrepancies in
  `arXiv:2402.03579v2` (Section 4, `main.tex:281`; Appendix B, `main.tex:395`) together with
  compiling counterexamples.

## Scope & Notes

- Every mathematical identity, inequality, spectral theorem, and limit in Sections 2–4 and
  Appendices B–C of `arXiv:2402.03579v2` is formalized and proved under standard Lean axioms.
  Section 5 and Appendices A, D, and E report empirical optimization experiments and literature
  surveys rather than formal mathematical theorems.
- Two minor slips in the source prose (a missing square root in the batch gradient norm at
  `main.tex:281` and referring to the outlying eigenvalues of $\mathbb{E}_e G_*$ rather than
  $\mathrm{diag}(p) - pp^\top$ as $1/K$ at `main.tex:395`) are amended in the formalized
  theorems and documented with compiling counterexamples in `## Formalization Notes`.

## Formalization Notes

The items below record mathematical discrepancies between statements in the compiled LaTeX source
(`main.tex`, `arXiv:2402.03579v2`) and the corresponding verified
identities, together with compiling counterexamples in `Papers/arxiv_2402_03579/`.

### 1. Missing square root on the expected batch gradient norm (Section 4, `main.tex:281`)

- **Compiled source claim**: In Section 4 (`main.tex`, lines 277–281), after
  deriving
  $$\mathbb{E}_E\left[\frac{\partial\ell}{\partial\theta}\right] = \sum_{k=1}^K c_k(\hat{Q}_k - Q_k)$$
  under pairwise orthogonal class-mean logit gradients $c_k \in \mathbb{R}^d$ with
  $\|c_k\|_2^2 = d \sigma_c^2$, the text states:
  > By the orthogonality assumption on logit gradient means $c_k$, the norm of this quantity is
  > $d\sigma_c^2\lVert \hat{Q}-Q\rVert$.
- **Correction**: By the Pythagorean identity for pairwise orthogonal vectors $c_1, \dots, c_K$,
  the **squared** Euclidean norm is
  $$\left\|\sum_{k=1}^K (\hat{Q}_k - Q_k) c_k\right\|_2^2 = d\sigma_c^2 \sum_{k=1}^K (\hat{Q}_k - Q_k)^2 = d\sigma_c^2 \|\hat{Q} - Q\|_2^2,$$
  so the Euclidean norm itself is $\sqrt{d}\,|\sigma_c|\,\|\hat{Q} - Q\|_2$ (or
  $\sqrt{d}\,\sigma_c\,\|\hat{Q} - Q\|_2$ for $\sigma_c \ge 0$), rather than $d\sigma_c^2\|\hat{Q}-Q\|_2$.
- **Formalized repair and counterexample**:
  - Corrected identities:
    `Papers.arxiv_2402_03579.norm_sq_sum_sub_smul_of_orthonormal_scaled` and
    `Papers.arxiv_2402_03579.norm_sum_sub_smul_of_orthonormal_scaled` in
    `Papers/arxiv_2402_03579/RandomLogitModel.lean`.
  - Compiling counterexample:
    `Papers.arxiv_2402_03579.exists_counterexample_batchGradNorm_paper_formula`
    (`Papers/arxiv_2402_03579/RandomLogitModel.lean`, line 968) takes $d = 2$, $K = 2$,
    $\sigma_c = 1$, $c_0 = (\sqrt{2}, 0)$, $c_1 = (0, \sqrt{2})$, $\hat{Q} = (1, 0)$, and
    $Q = (0, 1)$, giving $\|\sum_k (\hat{Q}_k - Q_k)c_k\|_2 = 2 \ne 2\sqrt{2} = d\sigma_c^2\|\hat{Q}-Q\|_2$.

### 2. Outlying eigenvalues of $\mathbb{E}_e G_*$ at uniform $p$ (Appendix B, `main.tex:395`)

- **Compiled source claim**: In Appendix B (`main.tex`, lines 388–395),
  after displaying
  $$\lambda_i(\mathbb{E}_e G_*) = (1 - \|p\|^2)\sigma_e^2 + d\sigma_c^2 \tilde{\lambda}_i \quad (i \le K - 1),$$
  where $\tilde{\lambda}_i$ is the $i$-th largest eigenvalue of $\mathrm{diag}(p) - pp^\top$, the
  text states:
  > This, for example, immediately proves that when $p$ is uniform, all $K-1$ outlying eigenvalues
  > of $\mathbb{E}_eG_{*}$ are identically $1/K$ as they get squeezed between values $p_k$.
- **Correction**: Interlacing squeezes the $K - 1$ nonzero eigenvalues $\tilde{\lambda}_i$ of
  $\mathrm{diag}(p) - pp^\top$ (not those of $\mathbb{E}_e G_*$) to $1/K$ when $p_k = 1/K$.
  Substituting $\tilde{\lambda}_i = 1/K$ and $\|p\|^2 = 1/K$ into the formula at line 391 yields
  $$\lambda_i(\mathbb{E}_e G_*) = \left(1 - \frac{1}{K}\right)\sigma_e^2 + \frac{d\sigma_c^2}{K}$$
  for $1 \le i \le K - 1$.
- **Formalized repair and counterexample**:
  - Corrected spectra:
    `Papers.arxiv_2402_03579.simplexCenteredCov_uniform_eigenvalues₀` and
    `Papers.arxiv_2402_03579.expectedG_uniform_eigenvalues₀_of_lt` in
    `Papers/arxiv_2402_03579/SpectralLimits.lean`.
  - Compiling counterexample:
    `Papers.arxiv_2402_03579.exists_counterexample_uniform_expectedG_eigenvalue`
    (`Papers/arxiv_2402_03579/SpectralLimits.lean`, line 503) takes $d = 2$, $K = 2$,
    $\sigma_c = 1$, $\sigma_e = 1$, orthogonal $c_0, c_1 \in \mathbb{R}^2$ with $\|c_k\|_2^2 = 2$,
    and $p = (1/2, 1/2)$, giving $\lambda_0(\mathbb{E}_e G_*) = 3/2 \ne 1/2 = 1/K$.

## Source & Attribution

- **Title**: *Deconstructing the Goldilocks Zone of Neural Network Initialization*
- **Author(s)**: Artem Vysogorets, Anna Dawid, Julia Kempe
- **Copyright**: Copyright © 2024 Artem Vysogorets, Anna Dawid, Julia Kempe (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2402.03579 (`arXiv:2402.03579v2`); Proceedings of the 41st International Conference on Machine Learning, PMLR (2024) 235:49717-49732
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.
