# Formalization of *A universal robust bound for the intrinsic Bayes factor* (`arXiv:2402.06112`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

This directory contains a Lean 4 formalization of Richard Clare, *A universal robust bound for the intrinsic Bayes factor*, `arXiv:2402.06112` (2024-02-08, `math.ST`), inside `namespace Papers.arxiv_2402_06112` and exported via `Papers/arxiv_2402_06112.lean`.

## Formalization Notes

The notes below record mathematical statement discrepancies identified in the compiled LaTeX source `Paper_2024.tex` of Richard Clare, *A universal robust bound for the intrinsic Bayes factor* (`arXiv:2402.06112`, 2024-02-08). All line numbers refer strictly to compiled text preceding `\end{document}` (line 2109). Every entry below is backed by a compiling Lean 4 counterexample on genuine statistical carriers satisfying the paper's standing assumptions, together with a repaired Lean 4 theorem in `namespace Papers.arxiv_2402_06112`.

---

### 1. Chapter 4, Theorem 4.3.2 (lines 566–589, especially lines 573–578): limit of $B^{SP^*}_{01}$ vs. $B^{SP}_{01}$, $\sup$/$\inf$ orientation, and maximizer uniqueness

- **Source statement**: Theorem 4.3.2 states that the empirical SP prior and SP Bayes factor converge to the theoretical SP prior and SP Bayes factor, writing $\lim_{n \to \infty} B^{SP^*}_{01}(\mathbf{y}) = B^N_{01}[\mathbf{y}] \sup_D B_{10}[\mathbf{y}(\ell)] = B^{SP}_{01}(\mathbf{y})$ (lines 573–575) and $\mathbf{y}^*(\ell) = \arg\sup_D B_{10}(\mathbf{y}(\ell))$ (line 578) without assuming uniqueness of the maximizer.
- **Note**:
  1. By Theorem 4.3.1, $B^{SP^*}_{10}(\mathbf{y}) = \overline{B}^{I^*}_{10}(\mathbf{y})$, so as $n \to \infty$ the empirical SP Bayes factor converges in ratio almost surely to the theoretical IBF upper bound $\overline{B}^I_{10}(\mathbf{y})$, whereas $B^{SP}_{10}(\mathbf{y})$ integrates the full-sample likelihood against the posterior given the imaginary sample $y_T^*$ (effectively appending $y_T^*$ to the sample). In the exponential rate test (Chapter 6, Section 6.2), $B^{SP}_{10}(\mathbf{y}) \neq \overline{B}^I_{10}(\mathbf{y})$ at finite $n$, and under $H_1$ ($\lambda \neq \lambda_0$) their ratio converges to $e (\lambda / \lambda_0) e^{-\lambda / \lambda_0} < 1$ rather than $1$.
  2. Lines 573 and 578 write $\sup_D B_{10}$ (and $\arg\sup_D B_{10}$) where the lower-bound orientation $B^{SP^*}_{01} = \underline{B}^{I^*}_{01}$ takes $\inf_D B_{10}$ (equivalently $\sup_D B_{01}$); using $\sup_D B_{10}$ diverges to $+\infty$ even in the Normal scale model (`normalScale_bf10_unbounded`).
  3. Convergence of empirical SP priors $\pi^{SP*}(\theta) = \pi(\theta \mid \mathbf{y}_E^*)$ to a single theoretical SP prior $\pi^{SP}(\theta)$ requires a unique (and in the continuous case well-separated) maximizer of $B^N_{01}$ on $D$. Without uniqueness, distinct global maximizers yield distinct posteriors; for example, in the Chapter 5 Normal scale model, both $D = +\sqrt{2 / h_0}$ and $D = -\sqrt{2 / h_0}$ attain $\sup B^N_{01}$ with strictly distinct sample pairs.
- **Lean counterexamples**: `expSPBF10_ne_ibfUpperBound_counterexample`, `expSPBF10_div_ibfUpperBound_H1_lt_one` (`Papers/arxiv_2402_06112/ExponentialModel.lean`), `normalScale_bf10_unbounded`, and `normalScale_mts_bimodal_maximizers` (`Papers/arxiv_2402_06112/NormalModels.lean`).
- **Amended theorems**: `ae_eventually_empiricalSPPrior_eq_theoreticalSPPrior`, `ae_eventually_empIbfUpperBound_eq_ibfUpperBound`, `ae_tendsto_empiricalMaximizer_of_wellSeparated`, `ae_tendsto_empiricalSPPrior_of_wellSeparated`, `ae_tendsto_empIbfUpperBound_of_continuousAt`, and `ae_tendsto_empIbfUpperBound_div_ibfUpperBound` (`Papers/arxiv_2402_06112/SPAndAsymptotics.lean`), together with `tendsto_expSPBF10_div_ibfUpperBound` and `tendsto_expSPBF10_div_ibfUpperBound_H0` (`Papers/arxiv_2402_06112/ExponentialModel.lean`).

---

### 2. Chapter 5, Section 5.1 (line 644): Gamma exponent for the dependent Jeffreys prior ($r = 1/2$)

- **Source statement**: For the Normal scale test under $\pi^J(\mu, h) = C_1 h^{-r}$ ($r \in \{1/2, 1\}$), line 644 writes the denominator of $B^N_{01}(\mathbf{y})$ with exponent $(n - r)/2$ in both $(2/S^2)^{(n-r)/2}$ and $\Gamma((n - r)/2)$.
- **Note**: Integrating out $\mu$ contributes $h^{-1/2}$, yielding an integrand proportional to $h^{(n - 1)/2 - r} \exp(-h S^2 / 2) = h^{((n + 1 - 2r)/2) - 1} \exp(-h S^2 / 2)$. Hence the exact shape parameter is $(n + 1 - 2r)/2$. This agrees with $(n - r)/2$ for the independent Jeffreys prior ($r = 1$, giving $(n - 1)/2$), which the remainder of Section 5.1 adopts, but differs at the dependent Jeffreys prior ($r = 1/2$), where $(n + 1 - 2r)/2 = n/2 \neq (n - 1/2)/2$.
- **Lean counterexample**: `normalScale_bf01_dependent_erratum` (`Papers/arxiv_2402_06112/NormalModels.lean`).
- **Amended theorems**: `normalScaleMarginal₁_eq`, `normalScale_bf01_eq`, and `normalScale_bf01_indep_eq` (`Papers/arxiv_2402_06112/NormalModels.lean`).

---

### 3. Chapter 5, Section 5.1.1 & 5.1.2 (lines 657, 664, 671, 673, 680): missing factor $1/2$ in the $n = 2$ Normal scale Bayes factor

- **Source statement**: For $n = 2$ and $r = 1$ with $D(\ell) = y(\ell_1) - y(\ell_2)$ and $S^2 = D(\ell)^2 / 2$, line 657 writes $B^N_{01}(y(\ell_1), y(\ell_2)) = (C_0 / C_1) \sqrt{h_0 / \pi}\, |D(\ell)| \exp(-h_0 D(\ell)^2 / 4)$, leading to a maximum of $\sqrt{2 / (\pi e)} \approx 0.484$ (lines 664, 680) and an EIBF integral of $2\sqrt{h} / (\pi (h + 1))$ with maximum $1/\pi \approx 0.318$ (lines 671, 673, 680).
- **Note**: Since $(2 / S^2)^{1/2} = (4 / D^2)^{1/2} = 2 / |D|$, dividing by $(2 / S^2)^{1/2} \Gamma(1/2) = 2\sqrt{\pi} / |D|$ produces an extra factor of $1/2$:
  $$B^N_{01}(y_1, y_2) = \frac{C_0}{C_1} \frac{\sqrt{h_0}\, |D|}{2\sqrt{\pi}} \exp\!\left(-\frac{h_0 D^2}{4}\right).$$
  At the maximizer $|D| = \sqrt{2 / h_0}$ (with $C_0 = C_1 = 1$), the supremum is $(2\pi e)^{-1/2} \approx 0.242$ rather than $0.484$, and the corresponding EIBF expectation under $D \sim N(0, 2/h)$ at $h_0 = 1$ is $\sqrt{h} / (\pi (h + 1))$ with maximum $1 / (2\pi) \approx 0.159$ (their ratio $\sqrt{e / (2\pi)} \approx 0.658$ is unchanged).
- **Lean counterexample**: `normalScale_mts_bf01_erratum` (`Papers/arxiv_2402_06112/NormalModels.lean`).
- **Amended theorems**: `normalScale_mts_bf01_eq`, `normalScale_mts_sSup_bf01`, `normalScale_ibfLowerBound_eq`, `normalScale_eibf_integral`, and `normalScale_eibf_true_integral` (`Papers/arxiv_2402_06112/NormalModels.lean`).

---

### 4. Chapter 5, Sections 5.1.1 & 5.1.3 (lines 662, 664, 667, 697): $\sup B^N_{10}$ vs. $\inf B^N_{10}$

- **Source statement**: Lines 662, 664, 667, and 697 write $\sup_{\mathbf{y}(\ell) \in D} B^N_{10}(\mathbf{y}(\ell))$ and identify its maximizer as $|\hat{D}| = \sqrt{2 / h_0}$.
- **Note**: Because $B^N_{10}(y_1, y_2) \propto |D|^{-1} \exp(h_0 D^2 / 4) \to +\infty$ as $|D| \to 0^+$ (and as $|D| \to \infty$), $B^N_{10}$ is unbounded above on $\{y \in \mathbb{R}^2 \mid y_0 \neq y_1\}$. The stationary point $|\hat{D}| = \sqrt{2 / h_0}$ attains $\inf B^N_{10}$ (equivalently $\sup B^N_{01}$), which yields the lower bound $\underline{B}^I_{01}(\mathbf{y}) = B^N_{01}(\mathbf{y}) \inf B^N_{10}(\mathbf{y}(\ell))$.
- **Lean counterexample**: `normalScale_bf10_unbounded` (`Papers/arxiv_2402_06112/NormalModels.lean`).
- **Amended theorems**: `normalScale_bf10_sInf`, `normalScale_mts_sSup_bf01`, and `normalScale_ibfLowerBound_eq` (`Papers/arxiv_2402_06112/NormalModels.lean`).

---

### 5. Chapter 5, Section 5.1.3 (lines 737–742): Cauchy scale parameter of the marginal SP prior $\pi^{SP}(\mu)$

- **Source statement**: Integrating the joint Normal scale SP density $\pi^{SP}(\mu, h \mid \hat{D})$ over $h > 0$ at $\hat{D} = \sqrt{2 / h_0}$, lines 739–742 state that $\pi^{SP}(\mu)$ is a $\mathrm{Cauchy}(\bar{y}, \gamma)$ distribution with scale $\gamma = \sqrt{2 h_0}$.
- **Note**: Evaluating $\int_0^\infty \frac{|\hat{D}|}{2\pi} \exp(-((2h_0)^{-1} + (\mu - \bar{y})^2) h)\,dh$ yields
  $$\frac{1}{\pi (1 / \sqrt{2 h_0}) \bigl(1 + ((\mu - \bar{y}) / (1 / \sqrt{2 h_0}))^2\bigr)},$$
  which is $\mathrm{Cauchy}(\bar{y}, \gamma)$ with scale $\gamma = 1 / \sqrt{2 h_0}$ (not $\sqrt{2 h_0}$).
- **Lean counterexample**: `normalScaleJointSP_cauchy_scale_erratum` (`Papers/arxiv_2402_06112/NormalModels.lean`).
- **Formalized statement**: `normalScaleJointSP_marginal_μ` (`Papers/arxiv_2402_06112/NormalModels.lean`).

---

### 6. Chapter 5, Section 5.1.3 (line 748): missing $1/b$ normalizing factor in the Scale Beta2 density

- **Source statement**: Line 748 writes the Scale Beta2 (`SBeta2`) density as
  $$f(y \mid p, q, b) = \frac{\Gamma(p + q)}{\Gamma(p)\Gamma(q)} \frac{(y / b)^{p - 1}}{(y / b + 1)^{p + q}}, \quad y, p, q, b > 0.$$
- **Note**: Substituting $u = y / b$ ($dy = b\,du$) shows that this expression integrates to $b$ rather than $1$. The normalized Scale Beta2 (generalized beta prime) density carries an additional $1 / b$ Jacobian factor (which is present in line 745's formula for $\pi^I(h)$). At $p = q = 1/2$, $b = 2$, and $y = 2$, the normalized density equals $1 / (4\pi)$, whereas line 748 evaluates to $1 / (2\pi)$.
- **Lean counterexample**: `normalScale_sbeta2_density_erratum` (`Papers/arxiv_2402_06112/NormalModels.lean`).
- **Amended theorems**: `normalScaleIntrinsicPrior_eq_integral`, `normalScaleIntrinsicPrior_eq_generalizedBetaPrimePDFReal`, and `integral_normalScaleIntrinsicPrior_eq_one` (`Papers/arxiv_2402_06112/NormalModels.lean`).

---

### 7. Chapter 6 (lines 1082, 1087) & Section 9.2 (lines 2069, 2072, 2077): inverted exponential Jeffreys marginal and posterior constant

- **Source statement**: Lines 1082, 2069, and 2072 write the exponential Jeffreys marginal $\int_0^\infty \lambda^{n - 1} e^{-\lambda S}\,d\lambda$ as $S^n / \Gamma(n)$ (and line 1087 writes the Gamma posterior normalizing constant as $\Gamma(n) / S^n$). Line 2077 then evaluates $B_{01}(y_0) = \lambda_0 e^{-\lambda_0 y_0} / y_0 \to \infty$ as $y_0 \to 0^+$.
- **Note**: The Laplace integral equals $\Gamma(n) / S^n$, not $S^n / \Gamma(n)$ (indeed line 1097 uses the correct value $\Gamma(n) / S^n$ in $B^N_{01}(\mathbf{y})$), and the Gamma posterior normalizing constant is $S^n / \Gamma(n)$. Consequently $B^N_{01}(y) = \lambda_0 y e^{-\lambda_0 y} \to 0$ (not $\infty$) as $y \to 0^+$. The Section 9.2 conclusion that the Ghosh–Samanta Bayes factor does not exist remains valid because $y_0 = 0$ is not a proper training sample ($\int_0^\infty \lambda^{-1}\,d\lambda = \infty$).
- **Lean counterexample**: `expMarginal1_erratum_counterexample` (`Papers/arxiv_2402_06112/ExponentialModel.lean`).
- **Amended theorems**: `expMarginal1_eq`, `expPosterior_eq_gammaPDFReal`, `integral_expPosterior_eq_one`, `not_integrableOn_expMarginal1_zero`, `not_isProperTrainingSample_exp_zero`, and `tendsto_expSingleBF01_zero` (`Papers/arxiv_2402_06112/ExponentialModel.lean`).

---

### 8. Chapter 6, Section 6.1 (line 1100): $\arg\min$ instead of $\arg\max$ in the empirical IBF lower bound

- **Source statement**: Line 1100 writes the empirical IBF lower bound $\underline{B}^{I^*}_{01}(\mathbf{y})$ using $y^*(\ell) = \arg\min_{y_i} \{ y_i \lambda_0 e^{-\lambda_0 y_i} \}$.
- **Note**: Since $\underline{B}^{I^*}_{01}(\mathbf{y}) = B^N_{01}(\mathbf{y}) \min_i B^N_{10}(y_i) = B^N_{01}(\mathbf{y}) / \max_i B^N_{01}(y_i)$, minimizing $B^N_{10}(y_i) = (y_i \lambda_0 e^{-\lambda_0 y_i})^{-1}$ requires maximizing $B^N_{01}(y_i) = y_i \lambda_0 e^{-\lambda_0 y_i}$, i.e., $\arg\max_{y_i}$ rather than $\arg\min_{y_i}$. Using $\arg\min$ yields a value strictly greater than the AIBF on samples with distinct $B^N_{01}(y_i)$.
- **Lean counterexample**: `expEmpIbf_argmin_erratum_counterexample` (`Papers/arxiv_2402_06112/ExponentialModel.lean`).
- **Formalized statement**: `expEmpIbfLowerBound_eq` (`Papers/arxiv_2402_06112/ExponentialModel.lean`).

---

### 9. Chapter 7, Section 7.2 (lines 1436, 1439, 1442): Gamma argument in the normal-linear model marginal

- **Source statement**: After substituting $\eta = R_i(\mathbf{y}) / (2\sigma^2)$ with $d\sigma \propto \eta^{-3/2}\,d\eta$ on lines 1433–1435, lines 1436, 1439, and 1442 write the resulting integral as $\int_0^\infty e^{-\eta} \eta^{(n + q_i - p_i + 3)/2 - 1}\,d\eta = \Gamma((n - p_i + q_i + 3)/2)$.
- **Note**: Combining $\eta^{(n + q_i - p_i + 1)/2}$ with the Jacobian $\eta^{-3/2}$ gives exponent $(n + q_i - p_i + 1)/2 - 3/2 = (n - p_i + q_i)/2 - 1$, so the integral evaluates to $\Gamma((n - p_i + q_i)/2)$ rather than $\Gamma((n - p_i + q_i + 3)/2)$ (and the resulting constants simplify to $(c_i / 2)\pi^{-(n - p_i)/2} 2^{q_i / 2}$).
- **Lean counterexample**: `linearModelMarginal_gamma_erratum` (`Papers/arxiv_2402_06112/LinearModelsANOVA.lean`).
- **Amended theorems**: `linearModelMarginal_eq`, `linearModel_bf01_eq`, and `linearModel_trained_bf_matched` (`Papers/arxiv_2402_06112/LinearModelsANOVA.lean`).

---

### 10. Chapter 7, Section 7.2 (lines 1447, 1451, 1455, 1458–1464): $[4\pi]^{p_0 - p_1}$ constant and omitted Gamma ratio in $B^N_{01}(\mathbf{y})$

- **Source statement**: Lines 1447 and 1451 state
  $$B^N_{01}(\mathbf{y}) = \frac{c_0}{c_1}\sqrt{[4\pi]^{p_0 - p_1} \frac{|\mathbf{A}_1^T \mathbf{A}_1|}{|\mathbf{A}_0^T \mathbf{A}_0|} \frac{R_1(\mathbf{y})^{n + q_1 - p_1}}{R_0(\mathbf{y})^{n + q_0 - p_0}}}$$
  (and the reciprocal for $B^N_{10}(\mathbf{y}(\ell))$), omitting the Gamma ratio $\Gamma((n - p_0 + q_0)/2) / \Gamma((n - p_1 + q_1)/2)$, which is also omitted in lines 1455 and 1458–1464 for general unmatched $(q_0, q_1)$ (and line 1455 prints $R_0(\mathbf{y})^{n + q_0 + p_0}$ instead of $n + q_0 - p_0$).
- **Note**: From the exact marginal `linearModelMarginal_eq`, the Bayes factor carries the constant $\pi^{(p_0 - p_1)/2} 2^{(q_0 - q_1)/2}$ multiplied by $\Gamma((n - p_0 + q_0)/2) / \Gamma((n - p_1 + q_1)/2)$. Even under matched Full Jeffreys exponents ($q_i = p_i$), the constant is $(2\pi)^{(p_0 - p_1)/2}$ rather than $(4\pi)^{(p_0 - p_1)/2}$; under unmatched Reference exponents ($q_0 = q_1 = 0$), both the power of $2$ and the Gamma ratio disagree. On the 2-group ANOVA example ($n = 4, m = 2$, $\mathbf{y} = (0, 2, 1, 3)$), the exact $B^N_{01}$ equals $(16 / 25) / \sqrt{2\pi}$ under Full Jeffreys and $2 / (5\sqrt{5})$ under Reference, strictly disagreeing with line 1447 in both cases. (In trained Bayes factors under matched exponents $q_0 - p_0 = q_1 - p_1$, all $c_i$, $\pi$, $2$, and $\Gamma$ factors cancel identically.)
- **Lean counterexample**: `linearModel_bf01_fourPi_erratum` (`Papers/arxiv_2402_06112/LinearModelsANOVA.lean`).
- **Amended theorems**: `linearModel_bf01_eq`, `linearModel_bf01_conjugateLimit_eq`, and `linearModel_trained_bf_matched` (`Papers/arxiv_2402_06112/LinearModelsANOVA.lean`).

---

### 11. Chapter 7, Section 7.3.1 (line 1562): $\max_\ell$ instead of $\min_\ell$ in the $F$-statistic form of $B^{GESSA_{FJP}}_{01}$

- **Source statement**: After writing $B^{GESSA_{FJP}}_{01}$ with $\min_{\ell = 1, \dots, L} (R_0(\mathbf{y}(\ell)) / R_1(\mathbf{y}(\ell)))^{m + 1}$ on line 1558, line 1562 rewrites the ratio in $F$-statistic form but replaces $\min_{\ell = 1, \dots, L}$ with $\max_{\ell = 1, \dots, L}$.
- **Note**: Because $R_0(\mathbf{y}(\ell)) / R_1(\mathbf{y}(\ell)) = 1 + \frac{m - 1}{(m + 1) - m} F_{\mathbf{y}(\ell)}$ is strictly increasing in $F_{\mathbf{y}(\ell)}$, transforming line 1558 into $F$-statistic form preserves $\min_{\ell = 1, \dots, L}$. Replacing $\min$ by $\max$ yields a strictly larger value whenever training samples have distinct $F$-statistics (witnessed on two 2-group ANOVA training samples with $F = 0 < 3 = F'$).
- **Lean counterexample**: `anovaGESSA01_fullJeffreys_max_erratum` (`Papers/arxiv_2402_06112/LinearModelsANOVA.lean`).
- **Amended theorems**: `anovaGESSA01_fullJeffreys_eq_rss` and `anovaGESSA01_fullJeffreys_eq_fStatistic` (`Papers/arxiv_2402_06112/LinearModelsANOVA.lean`).

---

### 12. Chapter 7, Section 7.3.2 (line 1580): exponents and missing $R_1(\mathbf{y}(\ell))$ and Gamma factors in the boxed Reference-prior ANOVA formula

- **Source statement**: Under the Reference prior ($q_0 = q_1 = 0$, $p_0 = 1$, $p_1 = m$, $n_{01} = m + 1$), line 1580 writes the boxed formula for $B^{GSSA_{RP}}_{10}$ with full-sample RSS ratio $R_0(\mathbf{y})^{n + 1} / R_1(\mathbf{y})^{n - (m + 1)}$, training-sample factor $(1 / R_0(\mathbf{y}(\ell)))^m$, and no Gamma ratio.
- **Note**: Substituting $q_0 = q_1 = 0$, $p_0 = 1$, $p_1 = m$, and $n_{01} = m + 1$ into the exact linear-model Bayes factor yields full-sample RSS exponents $n - 1$ on $R_0(\mathbf{y})$ and $n - m$ on $R_1(\mathbf{y})$ (not $n + 1$ and $n - (m + 1)$), training-sample factor $R_1(\mathbf{y}(\ell)) / R_0(\mathbf{y}(\ell))^m$ (retaining $R_1(\mathbf{y}(\ell))^{1/2}$ outside the square root), and the non-canceling Gamma ratio $\frac{\Gamma((n - m)/2)\Gamma(m / 2)}{\Gamma((n - 1)/2)\Gamma(1 / 2)}$. On the 2-group ANOVA example ($n = 4, m = 2$, $\mathbf{y} = (0, 2, 1, 3)$, $\mathbf{y}(\ell) = (1, -1, 0)$), the exact trained Bayes factor equals $5\sqrt{5} / (2\pi\sqrt{3})$, strictly disagreeing with line 1580's $\sqrt{3125 / 24}$. The Section 7.3.2 conclusion that the theoretical Reference-prior SS/IBF bound fails to exist for $m \ge 2$ remains valid.
- **Lean counterexample**: `anova_referencePrior_trained_bf10_erratum` (`Papers/arxiv_2402_06112/LinearModelsANOVA.lean`).
- **Amended theorems**: `anova_referencePrior_bf10_eq`, `anovaMTS_referencePrior_bf01_eq`, `anova_referencePrior_unbounded`, and `anova_referencePrior_not_bddAbove` (`Papers/arxiv_2402_06112/LinearModelsANOVA.lean`).

---

### 13. Chapter 8, Section 8.1 (lines 1625–1637): single-observation Poisson vs. Geometric Bayes factor

- **Source statement**: From the exact marginals $m_0(y) = c_0 \Gamma(y + 1/2) / y!$ and $m_1(y) = c_1 \Gamma(1)\Gamma(y + 1/2) / \Gamma(y + 3/2)$ (line 1623), line 1625 writes $B^N_{01}(y) = (c_0 / c_1) / \Gamma(y + 3/2)$, claims it is decreasing with supremum $(c_0 / c_1)(2 / \sqrt{\pi})$ at $y = 0$, and derives boxed theoretical and empirical IBF bounds on lines 1631–1637.
- **Note**: Taking the ratio $m_0(y) / m_1(y)$ places $\Gamma(y + 3/2)$ in the numerator and retains $y!$ in the denominator:
  $$B^N_{01}((y)) = \frac{c_0}{c_1} \frac{\Gamma(y + 3/2)}{y!}.$$
  This ratio is strictly increasing in $y$ and diverges to $+\infty$ as $y \to \infty$, so $\sup_{y \in \mathbb{N}} B^N_{01}((y)) = +\infty$ and $\inf_{y \in \mathbb{N}} B^N_{10}((y)) = 0$ in the stated orientation ($M_0 = \mathrm{Poisson}$ vs. $M_1 = \mathrm{Geometric}$). In the reversed orientation ($M_0 = \mathrm{Geometric}$ vs. $M_1 = \mathrm{Poisson}$), the single-observation Bayes factor $B^N_{10}((y)) = (c_1 / c_0) y! / \Gamma(y + 3/2)$ is strictly decreasing with exact supremum $(c_1 / c_0)(2 / \sqrt{\pi})$ at $y = 0$, yielding finite exact empirical and theoretical IBF bounds.
- **Lean counterexamples**: `poissonGeom_mts_erratum_counterexample`, `not_bddAbove_poissonGeomBF01_single`, and `sInf_poissonGeomBF10_single` (`Papers/arxiv_2402_06112/SeparatedModels.lean`).
- **Amended theorems**: `poissonGeomBF01_single_eq`, `poissonGeomBF10_single_eq`, `poissonGeomEmpIbfUpperBound_eq`, `sSup_poissonGeomBF10_single`, `poissonGeomRevIbfUpperBound_eq`, `poissonGeomRevIbfLowerBound_eq`, `poissonGeomRevEmpIbfUpperBound_eq`, and `poissonGeomRevEmpIbfLowerBound_eq` (`Papers/arxiv_2402_06112/SeparatedModels.lean`).

---

### 14. Chapter 8, Section 8.2 (lines 1961–2005): Negative Binomial Fisher information, Jeffreys prior properness at $y = 0$, and empirical/theoretical IBF lower bounds

- **Source statements**:
  1. Line 1961 writes the Fisher information of $\mathrm{NB}(r, \theta)$ as $I(\theta) = r / (\theta (1 - \theta)^2)$ and takes $\pi_1(\theta) \propto r^{1/2} \theta^{-1/2} (1 - \theta)^{-1}$.
  2. Lines 1994 and 2005 treat $y = 0$ as a valid minimal training sample under this prior.
  3. Line 2002 expresses the empirical IBF lower bound $\underline{B}^{I^*}_{01}(\mathbf{y})$ using $y_{(1)} = \min_i y_i$.
  4. Line 2005 gives the theoretical IBF lower-bound factor as $\Gamma(r) / \Gamma(1/2)$.
- **Discrepancies**:
  1. Since $\mathbb{E}[Y] = r(1 - \theta)/\theta$, the exact Fisher information is $I(\theta) = -\mathbb{E}[\partial_\theta^2 \log P(Y \mid r, \theta)] = r / \theta^2 + \mathbb{E}[Y] / (1 - \theta)^2 = r / (\theta^2 (1 - \theta))$, giving the true Jeffreys prior $\pi_1^{J,\mathrm{true}}(\theta) \propto r^{1/2} \theta^{-1} (1 - \theta)^{-1/2}$ (which specializes at $r = 1$ to the Geometric Jeffreys prior of Section 8.1).
  2. Under the stated prior $\theta^{-1/2}(1 - \theta)^{-1}$, the marginal integral $\int_0^1 \theta^{r - 1/2} (1 - \theta)^{-1}\,d\theta$ diverges at $\theta = 1$, so $y = 0$ is not a proper training sample.
  3. On proper positive samples ($y_i \ge 1$), the minimal-training-sample ratio $R_r(y) = \Gamma(r + y + 1/2)\Gamma(y + 1/2) / (\Gamma(y + r)\Gamma(y))$ is strictly increasing and unbounded as $y \to \infty$. Consequently, minimizing $R_r(y_i)^{-1}$ over the sample requires $y_{(n)} = \max_i y_i$ (not $y_{(1)}$), and the theoretical infimum over $y \ge 1$ is $0$ (not $\Gamma(r) / \Gamma(1/2) > 0$).
  4. Under the true Jeffreys prior $\pi_1^{J,\mathrm{true}}(\theta)$, every sample of size $n \ge 1$ (including $y = 0$) is proper, and in the reversed orientation ($\mathrm{NB}(r, \theta)$ vs. $\mathrm{Poisson}(\lambda)$) finite exact theoretical IBF bounds exist.
- **Lean counterexamples**: `nb_fisherInfo_erratum_counterexample`, `not_integrableOn_nbStated_zero`, `not_isProperTrainingSample_nbStated_zero`, `nbStated_empLower_erratum_counterexample`, and `nbStated_theoLower_erratum_counterexample` (`Papers/arxiv_2402_06112/SeparatedModels.lean`).
- **Amended theorems**: `nb_fisherInfo_eq`, `nbStatedEmpIbfUpperBound_eq`, `nbStatedEmpIbfLowerBound_eq`, `nbTrueMarginal_eq`, `nbTrueMarginal_one_eq_geometricMarginal`, `isProperTrainingSample_nbTrue`, `nbTrueBF10_eq`, `nbTrueBF10_single_eq`, `sSup_nbTrueBF10_single`, `nbTrueRevIbfUpperBound_eq`, and `nbTrueRevIbfLowerBound_eq` (`Papers/arxiv_2402_06112/SeparatedModels.lean`).

---

### 15. Chapter 9, Section 9.1 (lines 2051, 2057, 2059): multi-sample Normal alternative marginal $m_1(\mathbf{y})$ and boxed $B^{GS}_{10}(\mathbf{y})$

- **Source statement**: For $H_0 : N(0, 1)$ vs. $H_1 : N(\mu, 1)$ with flat prior $\pi_1(\mu) = 1$, line 2051 writes $m_1(\mathbf{y}) = 1$ for general sample size $n$, which propagates to $B_{10}(\mathbf{y}) = (\sqrt{2\pi})^n \exp(\sum y_i^2 / 2)$ (line 2057) and $B^{GS}_{10}(\mathbf{y}) = (\sqrt{2\pi})^{n - 1} \exp(\sum y_i^2 / 2)$ (line 2059).
- **Note**: While $m_1(y) = 1$ holds for $n = 1$, for general $n \ge 1$ integrating $\mu$ yields $m_1(\mathbf{y}) = (2\pi)^{-n/2} \exp(-S^2 / 2) \sqrt{2\pi / n}$, giving $B^N_{10}(\mathbf{y}) = \sqrt{2\pi / n} \exp(n \bar{y}^2 / 2)$ and $B^{GS}_{10}(\mathbf{y}) = n^{-1/2} \exp(n \bar{y}^2 / 2)$. At $n = 2$ and $\mathbf{y} = (0, 0)$, $m_1(0, 0) = (2\sqrt{\pi})^{-1} \neq 1$ and $B^{GS}_{10}(0, 0) = 1 / \sqrt{2} \neq \sqrt{2\pi}$. The concluding equivalence $B^{GS}_{10}(\mathbf{y}) = \overline{B}^I_{10}(\mathbf{y})$ (line 2063) remains true for all $n \ge 1$.
- **Lean counterexamples**: `normalMean_gs_m1_erratum` and `normalMean_gs_bf10_erratum` (`Papers/arxiv_2402_06112/NormalModels.lean`).
- **Amended theorems**: `normalMeanSingleM₁_eq_one`, `normalMeanMarginal₁_eq`, `normalMean_bf10_eq`, `normalMeanIbfUpperBound_eq`, and `normalMeanGS10_eq_ibfUpperBound` (`Papers/arxiv_2402_06112/NormalModels.lean`).

## Source & Attribution

- **Title**: *A universal robust bound for the intrinsic Bayes factor*
- **Author(s)**: Richard Clare
- **Copyright**: Copyright © 2024 Richard Clare (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2402.06112 (`arXiv:2402.06112v1`); arXiv math.ST (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Coverage**: The formalization covers all compiled mathematical definitions, lemmas, theorems, and closed-form model analyses in Chapters 2–9 of `Paper_2024.tex` (`arXiv:2402.06112`). Embedded R simulation scripts, numerical plots, and illustrative simulation tables in the manuscript are non-theorem computational illustrations and are not formalized.
- **Source Discrepancies**: Fifteen statement discrepancies identified in the compiled LaTeX source are documented in `## Formalization Notes`, each accompanied by a compiling Lean counterexample on genuine statistical carriers and a amended theorem.

## Module Structure

| Module | Paper Coverage (`Paper_2024.tex`) | Key Formalized Results |
|:--- |:--- |:--- |
| `Papers/arxiv_2402_06112.lean` | Umbrella export | Re-exports all six modules of `Papers.arxiv_2402_06112`. |
| `Papers/arxiv_2402_06112/Defs.lean` | Chapter 2 (§2.1–§2.7) & Chapter 3 (§3.1–§3.3.1) | Marginals, posterior densities, Bayes factors, posterior model probabilities, minimal training samples and $D_{n,k}$ subset sums, trained Bayes factor factorization (Lemma 2.6.1), Expected Posterior (EP) priors and Bayes factors, Arithmetic IBF and empirical/theoretical IBF bounds (`aibf10_le_empIbfUpperBound`, `empIbfUpperBound_le_ibfUpperBound`, `ibfLowerBound_le_empIbfLowerBound`, `empIbfLowerBound_le_aibf01`), geometric/harmonic mean inequalities, valid p-values, and the Sellke–Bayarri–Berger $-ep\log p$ bound. |
| `Papers/arxiv_2402_06112/SPAndAsymptotics.lean` | Chapter 3 (Theorem 3.3.1; prose: Theorem 3.1), Chapter 4 (Definitions 4–7, Theorems 4.3.1–4.3.2), & Chapter 9 | Euclidean Laplace lower and upper bounds (`marginal_laplace_lower_bound`, `marginal_laplace_upper_bound`), Laplace/BIC lower bound directly on `ibfLowerBound` (`ibfLowerBound_laplace_ge`), deterministic and Wilks chi-squared asymptotic superiority of $\underline{B}^I_{01}$ over $B^L_{01}(p)$ under $H_0$ (`theorem3_1_ibfLowerBound_of_wilksLRStat`, instantiated on the Normal mean model in `nonvacuity_theorem3_1_normalMean`), Theoretical and Empirical Superior Posterior (SP) priors and Bayes factors, exact empirical equivalence $B^{SP^*}_{10} = \overline{B}^{I^*}_{10}$ and $B^{SP^*}_{01} = \underline{B}^{I^*}_{01}$ (Theorem 4.3.1), repaired almost-sure convergence of empirical SP priors (discrete atoms and continuous well-separated unique maximizers) and growing-sample empirical IBF ratios (Theorem 4.3.2), and general Ghosh–Samanta equivalence when $m_1$ is constant. |
| `Papers/arxiv_2402_06112/NormalModels.lean` | Chapter 5 (§5.1, §5.2.1–§5.2.3), Chapter 3 (unconditional Theorem 3.3.1 / Theorem 3.1), & Section 9.1 | Normal scale marginals, Bayes factors, minimal training sample maximization (including bimodality witness `normalScale_mts_bimodal_maximizers`), theoretical IBF lower bound, EIBF integral, joint SP posterior derivation (`normalScaleJointSP_eq_posteriorDensity`) and marginal SP priors ($\mathrm{Gamma}$ and $\mathrm{Cauchy}$), defining-integral derivation of the $\mathrm{GB2}$ intrinsic prior (`normalScaleIntrinsicPrior_eq_integral`); Normal mean (known variance) EIBF convolution, theoretical IBF bounds, unconditional Theorem 3.3.1 (Theorem 3.1) under i.i.d. $N(\mu_0, \sigma_0^2)$ (`normalMean_theorem3_1`), and Ghosh–Samanta equivalence (`normalMeanGS10_eq_ibfUpperBound`); Normal mean (unknown variance) marginals, MTS supremum, and boxed IBF bounds. |
| `Papers/arxiv_2402_06112/ExponentialModel.lean` | Chapter 6 (§6.1–§6.3) & Section 9.2 | Exponential rate hypothesis test: exact Gamma marginal and posterior, empirical and theoretical IBF bounds, SP prior/marginal/Bayes factor, exact ratio $B^{SP}_{10} / \overline{B}^I_{10}$ and asymptotic limits evaluated directly on `expSPBF10 / expIbfUpperBound` along sample sequences under $H_0$ and $H_1$ (also disproving $B^{SP}_{10} = \overline{B}^I_{10}$), EP prior/marginal/Bayes factor, and Ghosh–Samanta non-existence at $y_0 = 0$. |
| `Papers/arxiv_2402_06112/LinearModelsANOVA.lean` | Chapter 7 (§7.2–§7.3) | Nested normal-linear models under $\pi(\theta_i, \sigma \mid A_i) = c_i \sigma^{-(1 + q_i)}$, multivariate Gaussian and inverse-power-$\sigma$ marginals, Smith–Spiegelhalter conjugate-limit Bayes factor (`linearModel_bf01_conjugateLimit_eq`), matched-exponent trained Bayes factor, one-way ANOVA Gram matrices/determinants/RSS/$F$-statistic, Spiegelhalter–Smith Bayes factor and Fisher–Snedecor quantile p-value calibration, Full Jeffreys $B^{GESSA_{FJP}}_{01}$ and $B^{GSSA_{FJP}}_{10}$ (§7.3.1), exact Reference-prior Bayes factors and unboundedness/non-existence for $m \ge 2$ (§7.3.2), and Modified Jeffreys (§7.3.3). |
| `Papers/arxiv_2402_06112/SeparatedModels.lean` | Chapter 8 (§8.1–§8.2) | Separated discrete hypothesis tests: $\mathrm{Poisson}(\lambda)$ vs. $\mathrm{Geometric}(\theta)$ and $\mathrm{NB}(r, \theta)$ vs. $\mathrm{Poisson}(\lambda)$, exact Gamma/Beta marginals, properness of training samples, exact Fisher information of $\mathrm{NB}(r, \theta)$, counterexamples to stated formulas, and amended bounds. |

## Canonical Library Carriers Used

All statistical models and asymptotic results are stated directly on canonical upstream types:

- **Continuous distributions**: `ProbabilityTheory.gaussianPDFReal`, `ProbabilityTheory.gaussianReal`, `ProbabilityTheory.gammaPDFReal`, `ProbabilityTheory.exponentialPDFReal`, `ProbabilityTheory.cauchyPDFReal` (`Mathlib`), `TauCeti.Probability.multivariateGaussianPDFReal`, `TauCeti.Probability.multivariateGaussian`, `TauCeti.Probability.fisherSnedecorMeasure` (`TauCeti`), and `ProbabilityTheory.generalizedBetaPrimePDFReal` (`PaperLib.Probability.Distributions.GeneralizedBetaPrime`).
- **Discrete distributions**: `ProbabilityTheory.poissonMeasure`, `ProbabilityTheory.geometricMeasure` (`Mathlib`), and `TauCeti.Probability.negativeBinomialWeightReal`, `TauCeti.Probability.negativeBinomialMeasure` (`TauCeti`).
- **Sample statistics, linear models & asymptotics**: `ProbabilityTheory.sampleMean`, `ProbabilityTheory.finsetSampleMean` (`PaperLib.Statistics.Clustering.Standardization`), `ProbabilityTheory.sampleSumSqDev`, `ProbabilityTheory.hasLaw_sampleMean_of_iIndepFun` (`PaperLib.Statistics.Sufficiency.CochranSampleMean`), `gramMatrix`, `olsObjective`, `multipleOlsEstimate` (`PaperLib.Statistics.LinearModel.MultipleOLS`), `MeasureTheory.Measure.quantile` (`TauCeti.Probability.Distributions.FisherSnedecor.Quantile`), and `wilksLRStat`, `tendstoInDistribution_wilksLRStat_chiSquared` (`PaperLib.Statistics.Asymptotic.WaldWilks.Trilogy`).
