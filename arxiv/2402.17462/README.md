# On the Upper and Lower Covariances under Multiple Probabilities (`arXiv:2402.17462`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **Xinpeng Li, Jingxu Niu, and Ke Zhou**, *"On the upper and lower covariances under multiple probabilities"* (`arXiv:2402.17462v1`, `main.tex`), under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Scope & Status

- **Target source**: `arXiv:2402.17462v1` (`main.tex`, Sections 2–5).
- **Axioms**: Standard Lean axioms only (`propext`, `Classical.choice`, `Quot.sound`).
- **Coverage**: Formalizes all definitions, lemmas, propositions, theorems, corollaries, remarks, and concrete univariate/multivariate Gaussian examples across Sections 2–5, together with compiling Lean counterexamples and sharp amended theorems for six minor discrepancies in the source preprint (see `## Formalization Notes`).

## Module Map

| Module | Paper Section & Labels | Summary of Formalized Content |
|:--- |:--- |:--- |
| `Papers.arxiv_2402_17462.PiecewiseQuadratic` | Lemma 4.1, Prop. 4.2 | Exact univariate and 2D saddle minimax reduction of finitely many quadratics to pairwise clamped optima (`pairQuadEval`, `pairQuadClamp`, `isLeast_range_sup'_quad`, `sSup_sInf_sup'_saddleQuad_eq_sup'_pairs`). |
| `Papers.arxiv_2402_17462.PairwiseCovariancePoly` | Theorem 4.4 (Eqs. (11)–(12)), Theorem 5.3 (Eqs. (15)–(16)) | Pairwise rational-quadratic functions `pairCovQuad`/`qpPairQuad` and clamped maximizers `pairCovClamp`/`qpPairClamp` on compact intervals. |
| `Papers.arxiv_2402_17462.SimplexQuadratic` | Section 5, Example 5.2, Theorem 5.3 | Exact maximization of $\ell^\top \kappa - \ell^\top \mu \nu^\top \ell$ over the standard simplex $\Delta^K$, indefinite symmetric matrix witness, and 1-sparse / 2-sparse optimal simplex weights (`qpEdgeOpt`). |
| `Papers.arxiv_2402_17462.SublinearVariance` | Section 2, Eq. (2), Def. 2.1, Theorem 2.2 | Credal convex hull $\mathrm{co}(\mathcal{P})$, finite upper second moments, mean uncertainty intervals $M_X$, strict convexity and unique attainment of $\overline{V}(X)$, and the Variance Envelope Theorem. |
| `Papers.arxiv_2402_17462.UpperLowerCovariance` | Section 3, Eqs. (3)–(4), Def. 3.1, Theorem 3.5 | Classical bilinear covariance shift and `EReal` saddle identities, definitions and slice attainment of $\overline{C}(X,Y)$ and $\underline{C}(X,Y)$, and the Covariance Envelope Theorem over $\mathrm{co}(\mathcal{P})$. |
| `Papers.arxiv_2402_17462.CovarianceProperties` | Prop. 3.7, Prop. 3.8, Remark 3.9 | Symmetry, translation invariance, sub-/super-additivity, positive homogeneity, conjugate negation, variance-covariance inequalities (sum, polarization, Cauchy-Schwarz), and location-scale standardization. |
| `Papers.arxiv_2402_17462.CovarianceBilinearSaddle` | Prop. 3.10 (Eqs. (5)–(6)), Remark 3.11, Eq. (7) | Unbounded `EReal` and compact-interval `Set.Icc` saddle representations for $\overline{C}(X,Y)$ and $\underline{C}(X,Y)$, and the variance-difference shift identity. |
| `Papers.arxiv_2402_17462.CovarianceRepresentations` | Prop. 3.12, Lemma 3.13, Lemma 3.14 | Polarization saddle representations in terms of $U = \frac{X+Y}{2}$ and $V = \frac{X-Y}{2}$, saddle-point attainment $(\alpha^*, \beta^*) \in M_U \times M_V$, and $\overline{C}(X,X) = \overline{V}(X)$, $\underline{C}(X,X) = \underline{V}(X)$. |
| `Papers.arxiv_2402_17462.CovarianceBounds` | Prop. 3.16, Cor. 3.17, Remark 3.18 | Walley-type corner, product, midpoint, and duality-gap bounds, zero-uncertainty simplification, and upper/lower correlation coefficients $\overline{\rho}_{XY}, \underline{\rho}_{XY}$. |
| `Papers.arxiv_2402_17462.FiniteProbabilityCov` | Section 4, Prop. 2.5, Prop. 4.2, Cor. 4.3, Theorem 4.4, Remark 4.5, Eq. (13), Def. 4.7, Prop. 4.8, Prop. 5.1 | Finite probability family simplex reduction, pairwise reduction for $\overline{C}(X,Y)$ and $\overline{V}(X)$, closed-form pairwise algorithm, upper/lower covariance matrices $\overline{\Sigma}, \underline{\Sigma}$, $2 \times 2$ PSD of $\overline{\Sigma}$, and the credal covariance matrix uncertainty set $\mathcal{S}$. |
| `Papers.arxiv_2402_17462.GaussianExamples` | Examples 2.4, 3.2, 3.3, 4.6; Remarks 3.4, 3.9, 3.11, 3.15, 5.4 | Univariate and multivariate Gaussian witnesses (`gaussianReal`, `multivariateGaussian`), non-commutativity of $\max\min$ and $\min\max$, non-uniqueness of maximizers, $3 \times 3$ non-PSD covariance matrices, and compiling formalization notes counterexamples. |
| `Papers.arxiv_2402_17462` | Complete paper | Umbrella module publicly exporting all 11 modules above. |

## Formalization Notes

All line numbers and theorem/remark numbers below refer to the compiled LaTeX source `main.tex` (`arXiv:2402.17462v1`).

### 1. Inverse Scaling Factor in Standardization (Remark 3.9, lines 430–431)

- **Source statement**: For $\tilde{X} = (X - \underline{\mu}_X) / \Delta_X$ and $\tilde{Y} = (Y - \underline{\mu}_Y) / \Delta_Y$ with $\Delta_X = \overline{\mu}_X - \underline{\mu}_X > 0$ and $\Delta_Y = \overline{\mu}_Y - \underline{\mu}_Y > 0$, lines 430–431 state
  $$\overline{C}(X, Y) = \frac{1}{\Delta_X \Delta_Y} \overline{C}(\tilde{X}, \tilde{Y}), \qquad \underline{C}(X, Y) = \frac{1}{\Delta_X \Delta_Y} \underline{C}(\tilde{X}, \tilde{Y}).$$
- **Note**: Because $X = \Delta_X \tilde{X} + \underline{\mu}_X$ and $Y = \Delta_Y \tilde{Y} + \underline{\mu}_Y$, joint positive homogeneity and translation invariance (Proposition 3.7) imply that $\overline{C}(X, Y)$ scales by $\Delta_X \Delta_Y$ rather than $1 / (\Delta_X \Delta_Y)$.
- **Lean counterexample**: `Papers.arxiv_2402_17462.erratum1_remark38_counterexample` in `Papers/arxiv-2402.17462/GaussianExamples.lean` exhibits $\mathcal{P} = \{N(0, 1), N(2, 1)\}$ with $X = Y = \mathrm{id}$, where $\Delta_X = \Delta_Y = 2$, $\overline{C}(X, Y) = 2$, and $\overline{C}(\tilde{X}, \tilde{Y}) = 1/2$, so $\overline{C}(X, Y) = (\Delta_X \Delta_Y)\overline{C}(\tilde{X}, \tilde{Y}) = 2 \neq 1/8 = \overline{C}(\tilde{X}, \tilde{Y}) / (\Delta_X \Delta_Y)$.
- **Amended formalization**: `Papers.arxiv_2402_17462.upperCovariance_eq_mul_standardized` and `Papers.arxiv_2402_17462.lowerCovariance_eq_mul_standardized` in `Papers/arxiv-2402.17462/CovarianceProperties.lean`.

### 2. Variable Order and Compactness Hypothesis in Interval Saddle Formulas (Remark 3.11, lines 479–481)

- **Source statement**: For any intervals $T_X \supseteq M_X$ and $T_Y \supseteq M_Y$, lines 480–481 write
  $$\overline{C}(X, Y) = \max_{\mu_1 \in T_X} \min_{\mu_2 \in T_Y} \hat{\mathbb{E}}[(X - \mu_1)(Y - \mu_2)], \qquad \underline{C}(X, Y) = \min_{\mu_1 \in T_X} \max_{\mu_2 \in T_Y} \left(-\hat{\mathbb{E}}[-(X - \mu_1)(Y - \mu_2)]\right).$$
- **Note**: Two issues appear in this display:
  1. The optimization order places $\mu_1 \in T_X$ outside and $\mu_2 \in T_Y$ inside, whereas Definition 3.1 and Proposition 3.10 take outer optimization over $\mu_2 \in T_Y$ and inner optimization over $\mu_1 \in T_X$; as shown in Example 3.2, $\min_{\mu_1 \in M_X} \max_{\mu_2 \in M_Y} f(\mu_1, \mu_2) = 3/2 \neq 5/4 = \overline{C}(X, Y)$.
  2. Attainment ($\max$ / $\min$) over $T_X \supseteq M_X$ and $T_Y \supseteq M_Y$ requires $T_X$ and $T_Y$ to be closed and bounded (compact intervals $[a_X, b_X]$ and $[a_Y, b_Y]$). When $T_X = T_Y = \mathbb{R}$, the inner supremum $\sup_{\mu_2 \in \mathbb{R}} f(\mu_1, \mu_2)$ is $+\infty$ for every $\mu_1 \in \mathbb{R}$ and is not attained.
- **Lean counterexamples**: `Papers.arxiv_2402_17462.minimax_example32` and `Papers.arxiv_2402_17462.sInf_sSup_range_upperExpectation_example32_eq_top` in `Papers/arxiv-2402.17462/GaussianExamples.lean` (using the bivariate normal family of Example 3.2).
- **Amended formalization**: `Papers.arxiv_2402_17462.exists_isGreatest_Icc_upperCovariance`, `Papers.arxiv_2402_17462.sSup_sInf_Icc_upperExpectation_eq_upperCovariance`, `Papers.arxiv_2402_17462.exists_isLeast_Icc_lowerCovariance`, and `Papers.arxiv_2402_17462.sInf_sSup_Icc_lowerExpectation_eq_lowerCovariance` on compact intervals `Set.Icc aX bX` and `Set.Icc aY bY` in `Papers/arxiv-2402.17462/CovarianceBilinearSaddle.lean`.

### 3. Signs of Squared-Bias Terms in the Variance-Difference Identity (Equation (7), lines 503–504)

- **Source statement**: For $U = \frac{X+Y}{2}$, $V = \frac{X-Y}{2}$, and $\alpha, \beta \in \mathbb{R}$, lines 503–504 write
  $$C_P(X, Y) = E_P[(U - \alpha)^2 - (V - \beta)^2] + (E_P[U] - \alpha)^2 - (E_P[V] - \beta)^2.$$
- **Note**: By the variance shift identity $E_P[(Z - c)^2] = V_P(Z) + (E_P[Z] - c)^2$, subtracting $V_P(U) - V_P(V)$ reverses the signs on the squared-bias terms:
  $$C_P(X, Y) = E_P[(U - \alpha)^2 - (V - \beta)^2] - (E_P[U] - \alpha)^2 + (E_P[V] - \beta)^2.$$
  Note that the saddle identities in lines 513–514 ($\min_\alpha \max_\beta$ and $\max_\beta \min_\alpha$) hold precisely because the signs are $-(E_P[U]-\alpha)^2 + (E_P[V]-\beta)^2$.
- **Amended formalization**: `Papers.arxiv_2402_17462.covariance_eq_integral_sub_sq_sub_add` in `Papers/arxiv-2402.17462/CovarianceBilinearSaddle.lean`.

### 4. Piecewise Formula in the Polarization Example (Remark 3.15, lines 588–602)

- **Source statement**: For $U = (X+Y)/2$ and $V = (X-Y)/2$ in Example 3.3, lines 591–595 write
  $$h(\alpha, \beta) = \hat{\mathbb{E}}[(U - \alpha)^2 - (V - \beta)^2] = \begin{cases} 1 + (\alpha + \frac{1}{2})^2 - (\beta + \frac{1}{2})^2, & \alpha - \beta \ge 0, \\ 1 + (\alpha - \frac{1}{2})^2 - (\beta - \frac{1}{2})^2, & \alpha - \beta < 0. \end{cases}$$
- **Note**: Under $P_1$ we have $E_{P_1}[U] = -1/2, E_{P_1}[V] = -1/2$ and under $P_2$ we have $E_{P_2}[U] = -1/2, E_{P_2}[V] = 1/2$. Thus both distributions share the same $U$-term $1 + (\alpha + 1/2)^2$, and the active branch is determined by $\beta \le 0$ versus $\beta > 0$:
  $$h(\alpha, \beta) = \begin{cases} 1 + (\alpha + \frac{1}{2})^2 - (\beta + \frac{1}{2})^2, & \beta \le 0, \\ 1 + (\alpha + \frac{1}{2})^2 - (\beta - \frac{1}{2})^2, & \beta > 0. \end{cases}$$
  At $(\alpha, \beta) = (-1/2, 0) \in M_U \times M_V$, the printed formula evaluates to $7/4$ whereas the true polarization upper expectation is $3/4$ (the maximin value over $M_U \times M_V$ remains $1$).
- **Lean witness**: `Papers.arxiv_2402_17462.remark316PaperH` and `Papers.arxiv_2402_17462.remark316PaperH_neg_half_zero` in `Papers/arxiv-2402.17462/GaussianExamples.lean` (the `316` in the Lean identifier reflects an earlier numbering; it corresponds to Remark 3.15 in `main.tex`), alongside the exact formula `Papers.arxiv_2402_17462.upperExpectation_polarization_example33`.

### 5. Non-PSD Input Matrix $\Sigma_2$ and $(1,2)$-Entry of $\underline{\Sigma}$ (Example 4.6, lines 892–897 and 908–913)

- **Source statement**: Example 4.6 specifies two trivariate normal distributions $P_1 = N(\mu_1, \Sigma_1)$ and $P_2 = N(\mu_2, \Sigma_2)$ with
  $$\Sigma_2 = \begin{pmatrix} 2.00 & 0.40 & 2.83 \\ 0.40 & 2.00 & -1.98 \\ 2.83 & -1.98 & 4.00 \end{pmatrix}, \qquad \underline{\Sigma} = \begin{pmatrix} 2.00 & -3.46 & -2.42 \\ -3.46 & 2.00 & -2.40 \\ -2.42 & -2.40 & 4.00 \end{pmatrix}.$$
- **Note**:
  1. The principal $2 \times 2$ minor of $\Sigma_2$ on indices $\{1, 3\}$ satisfies $2.00 \times 4.00 - 2.83^2 = -0.0089 < 0$, so $\Sigma_2$ is not positive semi-definite and therefore cannot be the covariance matrix of a trivariate normal distribution (for instance, $\sqrt{8} \approx 2.8284$ is rounded up to $2.83$).
  2. Even if $\Sigma_2$ is treated purely as a symmetric parameter matrix with $(1,2)$-covariant parameter $c_2 = 0.40$, $c_1 = -1.20$, and means $a_1 = -1, a_2 = -2, b_1 = 1, b_2 = 1$, the lower covariance $\underline{C}(X_1, X_2)$ under $\{P_1, P_2\}$ equals $-1.20$ rather than $-3.46$ (since $b_1 = b_2 = 1$ gives zero mean difference in the second coordinate, so $\underline{C}(X_1, X_2) = \min\{-1.20, 0.40\} = -1.20$; the corrected matrix $\underline{\Sigma}_{\mathrm{true}}$ with $-1.20$ in positions $(1,2)$ and $(2,1)$ still fails positive semi-definiteness, as stated in line 915).
- **Lean counterexamples**: `Papers.arxiv_2402_17462.not_posSemidef_sigma2Example47`, `Papers.arxiv_2402_17462.not_posSemidef_sigmaLowerPaperExample47`, and `Papers.arxiv_2402_17462.not_posSemidef_sigmaLowerTrueExample47` in `Papers/arxiv-2402.17462/GaussianExamples.lean`.

### 6. Covariance vs. Uncentered Second Moment in Gaussian Realization (Remark 5.4, lines 1036–1038)

- **Source statement**: To realize given parameters $(\mu_i, \nu_i, \kappa_i)$ as $E_{P_i}[X] = \mu_i$, $E_{P_i}[Y] = \nu_i$, and $E_{P_i}[XY] = \kappa_i$ in Theorem 5.3, line 1037 proposes taking
  $$(X, Y) \sim N\left(\mu_i, \nu_i, 1, 1 + |\kappa_i|, \frac{\kappa_i}{\sqrt{1 + |\kappa_i|}}\right) =: P_i.$$
- **Note**: In this parameterization, the covariance $\mathrm{Cov}_{P_i}(X, Y) = \rho \sigma_X \sigma_Y$ equals $\kappa_i$, so the uncentered second moment is $E_{P_i}[XY] = \kappa_i + \mu_i \nu_i \neq \kappa_i$ whenever $\mu_i \nu_i \neq 0$; moreover, for $|\kappa_i| \ge 2$ the correlation $\kappa_i / \sqrt{1 + |\kappa_i|}$ exceeds $1$ in magnitude, so the covariance matrix fails positive semi-definiteness.
- **Lean counterexample**: `Papers.arxiv_2402_17462.erratum4_remark54_counterexamples` in `Papers/arxiv-2402.17462/GaussianExamples.lean` verifies both $E_{P_i}[XY] = 1 \neq 0 = \kappa_i$ at $(\mu_i, \nu_i, \kappa_i) = (1, 1, 0)$ and $\neg \mathrm{PosSemidef}$ of $\begin{pmatrix} 1 & 2 \\ 2 & 3 \end{pmatrix}$ at $\kappa_i = 2$.
- **Amended formalization**: `Papers.arxiv_2402_17462.remark54CovMatrix`, `Papers.arxiv_2402_17462.posSemidef_remark54CovMatrix`, and `Papers.arxiv_2402_17462.integral_mul_remark54CovMatrix` in `Papers/arxiv-2402.17462/GaussianExamples.lean`, using the positive definite covariance matrix $\begin{pmatrix} 1 & \kappa_i - \mu_i \nu_i \\ \kappa_i - \mu_i \nu_i & 1 + |\kappa_i| + (\kappa_i - \mu_i \nu_i)^2 \end{pmatrix}$ so that $E_{P_i}[XY] = \kappa_i$ for all $\mu_i, \nu_i, \kappa_i \in \mathbb{R}$.

## Source & Attribution

- **Title**: *On the upper and lower covariances under multiple probabilities*
- **Author(s)**: Xinpeng Li, Jingxu Niu, Ke Zhou
- **Copyright**: Copyright © 2024 Xinpeng Li, Jingxu Niu, Ke Zhou (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2402.17462 (`arXiv:2402.17462`); arXiv math.PR (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.
