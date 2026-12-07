# Formalization of `arXiv:2410.06937`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Christian Houdré, *A Covariance Representation and an Elementary Proof of the Gaussian Concentration Inequality* (`arXiv:2410.06937v1`), proved completely under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

All formalization notes below refer to the compiled LaTeX source `main.tex` (`arXiv:2410.06937v1`). Note that the source file's internal TeX tags `eq7` (`main.tex:145`) and `eq9` (`main.tex:162`) compile as Eq. (10) and Eq. (12) respectively (not Eq. (7) and Eq. (9)).

1. **Symmetric truncation sign in Eq. (10) (`main.tex:145`, source tag `eq7`)**:
   In the truncation step removing boundedness of $f$, Eq. (10) writes
   $$f_n = f\,\mathbbm{1}_{|f| < n} + |n|\,\mathbbm{1}_{|f| \ge n}$$
   with $+|n|$ instead of $+n\,\mathrm{sgn}(f)$ on $\{|f| \ge n\}$, and then states $|f_n(x) - f_n(y)| \le |f(x) - f(y)|$. With $+|n|$ for negative values $f(x) \le -n$, the literal expression jumps from $-n$ to $+n$ across the threshold $f = -n$. In `Papers/arxiv_2410_06937/ErrataCounterexamples.lean`, `literalEq7Trunc_not_contraction` exhibits $n = 1$, $f(x) = x$, $x = -1$, and $y = -1/2$, for which $|f_1(-1) - f_1(-1/2)| = 3/2 > 1/2 = |f(-1) - f(-1/2)|$. The formalization uses the standard two-sided symmetric truncation $f_n(x) = \max(-n, \min(f(x), n))$ (`symmTrunc n f`), for which `repairedEq7Trunc_contraction` and `truncation_contraction` verify $|f_n(x) - f_n(y)| \le |f(x) - f(y)|$ everywhere.

2. **Centering in the weak second-moment identity in Eq. (12) (`main.tex:162`, source tag `eq9`)**:
   For $X \sim \mathcal{N}(\mu, \Sigma)$, Remark 2(i) writes
   $$\lambda^* = \sup_{\|x\| = 1} \langle \Sigma x, x \rangle = \sup_{\|x\| = 1} \mathbb{E}|\langle X, x \rangle|^2.$$
   When $\mu = 0$ (`weakSecondMoment_eq_iSup_integral_sq_of_zero_mean`), this identity holds verbatim; for general $\mu \in \mathbb{R}^d$, $\mathbb{E}|\langle X, u \rangle|^2 = \langle \Sigma u, u \rangle + \langle \mu, u \rangle^2$ includes the mean-projection term $\langle \mu, u \rangle^2$, so the exact identity for arbitrary $\mu$ is $\lambda^* = \sup_{\|u\| = 1} \mathbb{E}|\langle X - \mu, u \rangle|^2$ (`weakSecondMoment_eq_iSup_integral_centered_sq`). In `Papers/arxiv_2410_06937/ErrataCounterexamples.lean`, `uncenteredRayleighSecondMoment_gt_maxEigenvalueQuad` verifies that in dimension $1$ with $\mu = 1$ and $\Sigma = 1$, $\lambda^* = 1 < 2 = \sup_{\|u\| = 1} \mathbb{E}|\langle X, u \rangle|^2$.

## Source & Attribution

- **Title**: *A covariance representation and an elementary proof of the Gaussian concentration inequality*
- **Author(s)**: Christian Houdré
- **Copyright**: Copyright © 2024 Christian Houdré (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2410.06937 (`arXiv:2410.06937v1`); arXiv math.PR (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Overview

This formalization covers all definitions, intermediate lemmas, equations, remarks, and main theorems of `arXiv:2410.06937v1` for finite-dimensional multivariate Gaussian vectors $X \sim \mathcal{N}(\mu, \Sigma)$ on `EuclideanSpace ℝ ι` with symmetric positive-semidefinite covariance matrix $\Sigma$:

- **`Papers/arxiv_2410_06937/CovarianceRepresentation.lean`**:
  - Block-interpolated Gaussian pair law `interpolatedPairLaw μ S α` (Eq. (4)) with mean $(\mu, \mu)$ and block covariance $\bigl(\begin{smallmatrix} \Sigma & \alpha\Sigma \\ \alpha\Sigma & \Sigma \end{smallmatrix}\bigr)$ for $\alpha \in [-1, 1]$.
  - Marginal invariance (Remark 1(i)), independent copy factorization at $\alpha = 0$, and diagonal concentration at $\alpha = 1$ (Eq. (18)).
  - Joint characteristic function interpolation, differentiation $\frac{\mathrm{d}}{\mathrm{d}\alpha}\varphi_\alpha(t, s) = -\langle \Sigma t, s \rangle \varphi_\alpha(t, s)$, endpoint integral identity, character evaluation, and finite trigonometric-polynomial bilinearity (Eqs. (19)–(23)).
  - Multivariate Gaussian covariance representation (Lemma 1, Eq. (3)) for everywhere differentiable functions with uniformly bounded gradients under $\Sigma \succeq 0$ (`covariance_representation_of_differentiable`) and for general Lipschitz functions under $\Sigma \succ 0$ (`covariance_representation_of_posDef_lipschitz`).
  - Ornstein–Uhlenbeck semigroup gradient commutation $\nabla(P_t g) = e^{-t} P_t(\nabla g)$, coupling law equivalence under $\alpha = e^{-t}$, and improper-integral covariance identities on standard Gaussian space (Remark 1(ii), Eq. (5)).
- **`Papers/arxiv_2410_06937/ConcentrationInequality.lean`**:
  - Squared covariance-weighted gradient supremum `covGradWeightedNormSq S f` (Eq. (2)).
  - Intermediate proof steps (Eqs. (6)–(10)): tilted exponential covariance bound, moment-generating function differential inequality, centered sub-Gaussian MGF bound, Bienaymé–Chebyshev / Chernoff infimum, and symmetric truncation approximation.
  - Main Gaussian concentration inequality (Eq. (1)): `gaussian_concentration_inequality`, random-variable formulation `gaussian_concentration_inequality_random_variable`, two-sided tail bound `gaussian_concentration_two_sided`, and degenerate constancy `gaussian_concentration_degenerate`.
  - Spectral weak-second-moment comparison (Remark 2(i), Eqs. (11)–(12)), strong diagonal-variance concentration for the coordinate maximum $\max_{i \in \iota} X_i$ (Remark 2(ii), Eqs. (13)–(15)), and the Bobkov–Götze–Houdré $1 / x$-prefactor concentration inequalities (Remark 2(iii), Eqs. (16)–(17)).
- **`Papers/arxiv_2410_06937/ErrataCounterexamples.lean`**:
  - Formalized counterexamples documenting minor notation/sign slips in Eqs. (10) and (12) of `arXiv:2410.06937v1` (see Formalization Notes above).

## Reusable Library Modules

General theory supporting this formalization resides in `PaperLib/Probability/GaussianCovariance/`:

- `PaperLib/Probability/GaussianCovariance/Interpolation.lean`
- `PaperLib/Probability/GaussianCovariance/GradientNorm.lean`
- `PaperLib/Probability/GaussianCovariance/Concentration.lean`
- `PaperLib/Probability/GaussianCovariance/TailPrefactor.lean`
