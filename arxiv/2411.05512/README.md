# The multivariate local dependence function

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 under standard Lean axioms of Ismihan Bayramoglu and Pelin Ersin,
*The multivariate local dependence function* (`arXiv:2411.05512v1`).

## Formalization Notes

The notes below record mathematical discrepancies encountered between the literal compiled text of
Ismihan Bayramoglu and Pelin Ersin, *The multivariate local dependence function* (`arXiv:2411.05512v1`,
`The_multivariate_local_dependence_function.tex`) and the Lean 4
formalization in `Papers.arxiv_2411_05512`. For each item, the formalization proves both a
counterexample to the literal source expression under the paper's standing assumptions and the
corresponding corrected mathematical statement.

### 1. Bivariate Saddle-Point Regularity and Non-Degeneracy (`Section 2.1, Theorem 1, Property 6°`)

- **Source location**: `The_multivariate_local_dependence_function.tex`, lines 213–217
  (Theorem 1, Property $6^\circ$; compare lines 91, 99, 155, and 164).
- **Note**: Property $6^\circ$ states unconditionally that $h(t, s)$ has a saddle point at
  $(0, 0)$ and that $(x^\ast, y^\ast)$ satisfying $\phi_X(y^\ast) = \phi_Y(x^\ast) = 0$ is a
  saddle point of $H(x, y)$ with $H(x^\ast, y^\ast) = \rho$. While $H(x^\ast, y^\ast) = \rho$
  holds at any stationary point (`bivLocalDep_eq_pearsonCorr_of_stdResid_eq_zero`), the strict
  saddle-point geometry requires $|\rho_{X,Y}| < 1$ together with local sign-changing surjectivity
  (such as continuity and strict monotonicity, noted earlier on lines 99 and 164) of $\phi_X$ and
  $\phi_Y$.
- **Counterexample and formalization**:
  - When $\rho_{X,Y} = 1$, realized by $X = Y = \mathrm{id}$ under $\mathcal{N}(0, 1)$
    (`pearsonCorr_id_self_gaussianReal_zero_one`), $(0, 0)$ is a global maximum of $h(1; t, s)$
    rather than a saddle point (`isMaxOn_bivLocalDepAux_one`, `isLocalMax_bivLocalDepAux_one`).
  - When $\rho_{X,Y} = 0$ for independent standard normal variables ($|\rho_{X,Y}| < 1$, where
    $\phi_X \equiv 0$ and $\phi_Y \equiv 0$ fail strict monotonicity), $H(x, y) = 0$ identically, so
    $(0, 0)$ is simultaneously a local maximum and a local minimum
    (`isLocalMax_and_isLocalMin_bivNormalLocalDep_zero`, `bivLocalDep_bivNormal_zero_corr_ae_eq`).
  - Under $|\rho_{X,Y}| < 1$, `(0, 0)` is proved to be a strict saddle point of $h(\rho; \cdot)$
    (`saddlePoint_bivLocalDepAux_zero`), and under continuity and strict monotonicity of $\phi_X,
    \phi_Y$, $(x^\ast, y^\ast)$ is neither a local maximum nor a local minimum of $H$
    (`not_isLocalMax_bivLocalDep_of_strictMono`, `not_isLocalMin_bivLocalDep_of_strictMono`).

### 2. General-Variance Bivariate Normal Numerator (`Section 2.2, Example 1, line 232`)

- **Source location**: `The_multivariate_local_dependence_function.tex`, line 232
  (unnumbered display preceding Eq. (1)).
- **Note**: For a centered bivariate normal vector $(X, Y)$ with general variances
  $\sigma_X^2, \sigma_Y^2 > 0$ and correlation $\rho$, line 232 writes the numerator of $H(x, y)$ as
  $\rho + \rho^2 x y$ over the unnormalized denominator
  $\sqrt{\sigma_X^2 + \rho^2 (\sigma_X^2 / \sigma_Y^2) y^2}\,
  \sqrt{\sigma_Y^2 + \rho^2 (\sigma_Y^2 / \sigma_X^2) x^2}$. Because
  $\mathrm{Cov}(X, Y) = \sigma_X \sigma_Y \rho$, expanding
  $\mathbb{E}[(X - \rho \frac{\sigma_X}{\sigma_Y} y)(Y - \rho \frac{\sigma_Y}{\sigma_X} x)]$ yields
  the numerator $\sigma_X \sigma_Y \rho + \rho^2 x y$ (which reduces to Eq. (1) on line 236
  when $\sigma_X = \sigma_Y = 1$).
- **Counterexample and formalization**: For $\sigma_X = 2, \sigma_Y = 1, \rho = 1/2$, the unscaled expression
  on line 232 evaluates at $(0, 0)$ to $\frac{\rho}{\sigma_X \sigma_Y} = \frac{1}{4} \neq \frac{1}{2}$
  (`bivNormalLocalDep_counterexample_at_origin`), and disagrees almost everywhere with
  `bivLocalDep` under the bivariate normal law (`not_bivLocalDep_bivNormal_ae_eq_unscaled`). The
  corrected formula is formalized in `bivNormalLocalDep` and `bivLocalDep_bivNormal_ae_eq`.

### 3. Variable Symmetry of the Trivariate Surface $h(t, s, w)$ (`Section 3, line 410`)

- **Source location**: `The_multivariate_local_dependence_function.tex`, line 410
  (comment immediately following Eq. (10)).
- **Note**: Line 410 states that $h(t, s, w)$ in Eq. (10) is symmetric with respect to
  $(t, s, w)$. In fact, $h$ is equivariant under simultaneous permutation of $(t, s, w)$ and the
  pairwise correlations $(\rho_{X,Y}, \rho_{Y,Z}, \rho_{X,Z})$, and is symmetric in $(t, s, w)$ alone
  for fixed correlations if and only if $\rho_{X,Y} = \rho_{Y,Z} = \rho_{X,Z}$.
- **Counterexample and formalization**: `trivLocalDepAux_swap_ts`, `trivLocalDepAux_swap_sw`,
  `trivLocalDepAux_swap_tw`, and `trivLocalDepAux_symm_iff` establish the exact equivariance and
  symmetry characterization, while `trivLocalDepAux_paperCovMatrix1_not_symm` witnesses the failure
  of $(t, s, w)$-symmetry on `paperCovMatrix1` (Eq. (15), where $(\rho_{X,Y}, \rho_{Y,Z},
  \rho_{X,Z}) = (0.5, 0.4, 0.3)$).

### 4. $|H| \le 1$ in Dimensions $n \ge 3$ and Sharp Amended Bounds (`Section 3, Theorem 2, Part 2` and `Section 4.1, Theorem 3, Part 2`)

- **Source location**: `The_multivariate_local_dependence_function.tex`, line 451
  (Theorem 2, Part 2: $|H(x, y, z)| \le 1$) and line 1043 (Theorem 3, Part 2:
  $|H(x_1, \dots, x_n)| \le 1$).
- **Note**: Unlike the bivariate case ($n = 2$), where Cauchy–Schwarz in $L^2(P)$ guarantees
  $|H(x, y)| \le 1$ everywhere (`abs_bivLocalDep_le_one`), for $n \ge 3$ the numerator of $H$ is the
  expectation of a product of $n$ factors while the denominator is a product of $n$ $L^2$-norms.
  Consequently, $|H(x_1, \dots, x_n)|$ can exceed $1$ on open sets of positive Lebesgue and Gaussian
  probability in every dimension $n \ge 3$.
- **Counterexample and formalization**:
  - **Dimension $n = 3$**: For the centered trivariate Gaussian distribution with covariance
    `paperCovMatrix2` (line 757), $H(-2, 0, -3) = \frac{553/120}{\sqrt{277/81}\sqrt{2}\sqrt{185/64}} = \frac{1659}{5\sqrt{102490}} > 1$
    (`one_lt_trivGaussianLocalDep_paperCovMatrix2_neg_two_zero_neg_three`), giving a counterexample to $|H(x, y, z)|
    \le 1$ both Lebesgue-almost-everywhere (`not_ae_volume_abs_trivLocalDep_paperCovMatrix2_le_one`)
    and under the joint Gaussian measure (`not_ae_gaussian_abs_trivLocalDep_paperCovMatrix2_le_one`).
  - **Arbitrary dimension $n \ge 3$**: For the centered $n$-variate equicorrelated Gaussian
    distribution with covariance `equicorrMatrix n (3 / 4)` ($\rho = 3/4$), at the point
    $x_0 = \bigl(-\frac{n(1 + (n - 2)\rho)}{(n - 1)\rho}, \dots, -\frac{n(1 + (n - 2)\rho)}{(n - 1)\rho}\bigr)$,
    `one_lt_equicorrGaussianLocalDep_three_fourths` proves $1 < H(x_0)$ for every $n \ge 3$, refuting
    $|H(x_1, \dots, x_n)| \le 1$ both Lebesgue-almost-everywhere
    (`not_ae_abs_multivLocalDep_le_one_volume`) and under the joint Gaussian measure
    (`not_ae_abs_multivLocalDep_le_one_gaussian`).
  - **Sharp amended bounds**:
    - Standardized moment-tensor Cauchy–Schwarz bounds:
      $|H(x, y, z)| \le \sqrt{1 + \rho_{X,Y,Z}^2 + \rho_{X,Y}^2 + \rho_{Y,Z}^2 + \rho_{X,Z}^2}$
      (`abs_trivLocalDep_le_sqrt`) and
      $|H(x_1, \dots, x_n)| \le \sqrt{1 + \sum_{|S| \ge 2} \rho_S^2}$
      (`abs_multivLocalDep_le_sqrt_one_add_sum_sq`).
    - $L^3$ and $L^n$ Hölder numerator bounds: `abs_trivLocalDepNum_le_rpow_mul` and
      `abs_multivLocalDepNum_le_prod_rpow`.

### 5. Trivariate Normal Density Exponent and Cofactor Scaling (`Section 3, Example 1, lines 474, 508–516`)

- **Source location**: `The_multivariate_local_dependence_function.tex`, line 474 and
  lines 508–516 (Example 1).
- **Note**: Line 474 prints the $n$-variate normal exponent as
  $-(\mathbf{x} - \boldsymbol{\mu})^T \Sigma^{-1} (\mathbf{x} - \boldsymbol{\mu})$, omitting the
  factor $1/2$ (which appears on lines 486 and 491), and lines 508–516 write
  $\Sigma^{-1} = [a_{ij}]$ where $a_{ij}$ are the unnormalized symmetric cofactors (adjugate entries)
  satisfying $\Sigma^{-1} = |\Sigma|^{-1}[a_{ij}]$.
- **Counterexample and formalization**: Witnessed on `paperCovMatrix1` by
  `multivariateGaussianPDFReal_paperCovMatrix1_ne_unhalved` and
  `inv_paperCovMatrix1_ne_trivCofactorMatrix`; the exact adjugate inverse and open-form trivariate
  density are proved in `inv_eq_inv_det_smul_trivCofactorMatrix`, `trivOpenFormPDFReal`, and
  `multivariateGaussianPDFReal_eq_trivOpenFormPDFReal`.

### 6. Sign in Table 1 at $(0, -1, -20)$ (`Section 3.1, Table 1, line 849`)

- **Source location**: `The_multivariate_local_dependence_function.tex`, line 849
  (Table 1, row `0 & -1 & -20 & -0.4601`).
- **Note**: For any centered trivariate normal distribution, `trivGaussianLocalDep_zero_neg`
  establishes oddness $H(-x, -y, -z) = -H(x, y, z)$. At $(0, 1, 20)$, Table 1 lists
  $H(0, 1, 20) \approx -0.4601$, so $H(0, -1, -20) = -H(0, 1, 20) \approx +0.4601$ rather than
  `-0.4601`.
- **Verification**: `trivGaussianLocalDep_paperCovMatrix1_0_neg1_neg20` proves oddness
  $H(0, -1, -20) = -H(0, 1, 20)$ and strict positivity $0 < H(0, -1, -20)$.

### 7. Four-Variate Argument Index and Subtuple-Independence Normalization (`Section 4, lines 1014, 1054`)

- **Source location**: `The_multivariate_local_dependence_function.tex`, line 1014 (and
  missing `+` on line 1011) and line 1054 (Theorem 3, Part 3).
- **Discrepancies**:
  1. On line 1014, the $\rho_{X_1, X_3}$ summand in the $12$-term expansion of $H(x_1, x_2, x_3, x_4)$
     prints $\varphi_{X_2}(x_1, x_2, x_4)$ instead of $\varphi_{X_2}(x_1, x_3, x_4)$ (omitting $x_3$
     rather than $x_2$). On a four-variate equicorrelated Gaussian ($\rho = 1/2$),
     `equicorrGaussianLocalDep_four_half_ne_arg_slip` and
     `not_multivLocalDep_four_half_ae_eq_arg_slip` refute the line-1014 expression pointwise at
     $(0, 0, 3, 0)$ and Lebesgue-almost-everywhere, while `multivLocalDep_four_eq` proves the
     exact $12$-term identity.
  2. On line 1054, Theorem 3, Part 3 omits the normalizing denominator $\sigma_1 \cdots \sigma_n$
     in $\rho_{X_1, \dots, X_n}$ (whereas line 1026 includes $\sigma_1 \sigma_2 \sigma_3 \sigma_4$).
     For every $n \ge 3$, the $(n - 1)$-wise independent Rademacher parity tuple
     `scaledParityTuple n 2` ($\sigma_i = 2$) refutes the unnormalized formula
     (`multivLocalDep_scaledParityTuple_two_ne_unnormalized`, `multivParityAtom_pos`), while
     `multivLocalDep_eq_of_subtuple_iIndepFun` proves the normalized formula.

## Source & Attribution

- **Title**: *The multivariate local dependence function*
- **Author(s)**: Ismihan Bayramoglu, Pelin Ersin
- **Copyright**: Copyright © 2024 Ismihan Bayramoglu, Pelin Ersin (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2411.05512 (`arXiv:2411.05512v1`); arXiv math.ST (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0)
  (https://creativecommons.org/licenses/by/4.0/, legal code:
  https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY
  4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md`
  files are an AI-generated mathematical formalization adapted from the source preprint. No
  endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Scope**: Formalizes all definitions, equations, theorems, examples, and numerical table
  benchmarks in `The_multivariate_local_dependence_function.tex`
  (`arXiv:2411.05512v1`). Where a source claim requires regularity/boundary hypotheses or contains
  a misstated formula or bound (notably the unguarded $|H| \le 1$ claim in dimensions $n \ge 3$),
  the formalization proves both a compiling counterexample to the literal statement and the sharp
  amended theorem (documented in `## Formalization Notes`). The 13 `.jpg` surface plots referenced
  in the TeX source are not included in the arXiv source archive; their underlying analytic
  formulas and tabulated grid values are formalized directly.

## Module Map

| Module | Source Section (`arXiv:2411.05512v1`) | Main Contents |
|:--- |:--- |:--- |
| `Papers.arxiv_2411_05512.Predictor` | Sections 1–3 (preliminaries) | Pointwise regular conditional expectation `condExpAt` via `ProbabilityTheory.condDistrib`, $L^2$ best-predictor optimality, variance/covariance bias identities, and spatial constancy of Holland–Wang–Jones local dependence `hollandWangJones` on bivariate normal densities. |
| `Papers.arxiv_2411_05512.Bivariate` | Section 2 (Theorem 1, Section 2.2) | Bairamov–Kotz bivariate local dependence `bivLocalDep`, all six structural properties (Theorem 1, $1^\circ$–$6^\circ$), strict saddle-point geometry for $\lvert \rho \rvert < 1$, degenerate boundary counterexamples ($\lvert \rho \rvert = 1$ and $\rho = 0$), and centered bivariate normal formulas. |
| `Papers.arxiv_2411_05512.Gaussian` | Section 3 (Example 1), Section 4 | Open-form trivariate Gaussian PDF (Sarrus determinant and symmetric cofactors), $1 \times 2$ Schur conditional regressions, positive definiteness of `paperCovMatrix1` and `paperCovMatrix2`, and $n \times n$ equicorrelated Gaussian conditional means and subset moments. |
| `Papers.arxiv_2411_05512.Trivariate` | Section 3 (Definition 1, Theorem 2, Tables 1–4) | Three-variate total local dependence `trivLocalDep`, moment and standardized expansions, Theorem 2 (Parts 1–4), counterexamples to $\lvert H(x,y,z) \rvert \le 1$ on `paperCovMatrix2`, sharp Cauchy–Schwarz and $L^3$ Hölder bounds, Rademacher parity witness, and Table 1–4 benchmarks. |
| `Papers.arxiv_2411_05512.Multivariate` | Section 4 (lines 975–1042) | $n$-variate local dependence `multivLocalDep`, $n = 2$ consistency bridge to `bivLocalDep`, master $2^n$ subset expansion, explicit $12$-term $n = 4$ formula, and Theorem 3 (Part 1) product-copula vanishing under mutual independence. |
| `Papers.arxiv_2411_05512.MultivariateProperties` | Section 4 (lines 1014, 1043–1072) | Theorem 3 (Parts 2–4), sharp Cauchy–Schwarz and $L^n$ Hölder bounds, all-dimension $n \ge 3$ equicorrelated Gaussian counterexamples to $\lvert H \rvert \le 1$, four-variate argument-slip refutation, $(n - 1)$-wise independent Rademacher parity tuple witnesses, and stationary-point recovery. |
