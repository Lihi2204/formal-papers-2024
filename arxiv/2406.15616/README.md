# An Optimal Selection Problem Associated with the Poisson Process

Lean 4 formalization of Zakaria Derbazi, *An Optimal Selection Problem Associated with the Poisson Process* (`arXiv:2406.15616v1`, `CZ_20240918v1.tex`).

## Formalization Notes

The following discrepancies and implicit conventions in the compiled source `CZ_20240918v1.tex` (`arXiv:2406.15616v1`) were identified and resolved during formalization. Each mathematical discrepancy is backed by a compiling counterexample and an amended theorem in `Papers.arxiv_2406_15616`.

### 1. Sign of the First-Parameter Derivative of a Quotient of Kummer Functions (Theorem 4 part (i))

- **Source location**: `CZ_20240918v1.tex` (`arXiv:2406.15616v1`), Theorem 4 part (i), line 215, and proof lines 238–256.
- **Note**: For $x > 0$, $c_1 > a > 0$, and $c_2 > a > 0$, the theorem statement writes
  $$\operatorname{sgn} D_a \left(\frac{M(a, c_1, x)}{M(a, c_2, x)}\right) = \operatorname{sgn}(c_1 - c_2),$$
  whereas the actual derivative sign is $\operatorname{sgn}(c_2 - c_1)$ (which matches both the closing sentence of the proof on line 256 and its application in Theorem 5 on line 321). In addition, in the integral proof of (12) (line 238), differentiating $u \mapsto \log(\Gamma(c_2 - u) / \Gamma(c_1 - u))$ introduces a chain-rule minus sign, yielding $\operatorname{sgn}(c_1 - c_2)$ rather than $\operatorname{sgn}(c_2 - c_1)$ (`Papers.arxiv_2406_15616.sign_deriv_gamma_affine_ratio` with $a = -1$), so the two summands in (12) have opposite signs rather than the same sign.
- **Counterexample & Repair (`Papers/arxiv_2406_15616/Hypergeometric.lean`)**:
  - `Papers.arxiv_2406_15616.erratum_kummer_signn_fst_counterexample` proves that at $(a, c_1, c_2, x) = (1, 2, 3, 1)$,
    $$\operatorname{sgn} D_a \left(\frac{M(a, 2, 1)}{M(a, 3, 1)}\right)\Big|_{a=1} = 1 \ne -1 = \operatorname{sgn}(2 - 3).$$
  - `Papers.arxiv_2406_15616.sign_deriv_kummerM_ratio_fst` proves the amended identity $\operatorname{sgn} D_a (M(a, c_1, x) / M(a, c_2, x)) = \operatorname{sgn}(c_2 - c_1)$ via monotone likelihood ratio ordering of the Pochhammer coefficients.

### 2. Non-Asymptotic Lower Bound for Karamata–Stirling Critical Roots (Theorem 8, Equation (25))

- **Source location**: `CZ_20240918v1.tex` (`arXiv:2406.15616v1`), Main Theorem 8, line 447, and proof line 673.
- **Note**: For $k \ge 2$ and $\theta > 0$, (25) states the lower bound
  $$\left(e^{\frac{1}{\theta} + \frac{1}{2(k-1)}} - 1\right)(k - 1) \le \gamma_k,$$
  which arises on line 673 from substituting the lower bound of Lemma 10 (27) in the reversed direction into $\frac{1}{\theta} \le \varphi(\gamma_k, k)$. Using the valid upper bound $\varphi(\gamma_k, k) < \log\left(\frac{\gamma_k + k}{k - 1}\right)$ from (27) instead gives $(e^{1/\theta} - 1)(k - 1) - 1 < \gamma_k$.
- **Counterexample & Repair (`Papers/arxiv_2406_15616/Asymptotics.lean`)**:
  - `Papers.arxiv_2406_15616.erratum_poisson_root_lower_bound_counterexample` proves that at $(k, \theta) = (2, 1/2)$, $\gamma_2 < 11 < e^{5/2} - 1 = \left(e^{\frac{1}{1/2} + \frac{1}{2(2-1)}} - 1\right)(2 - 1)$.
  - `Papers.arxiv_2406_15616.kummerCriticalRoot_lower_bound` proves the sharp repaired lower bound $(e^{1/\theta} - 1)(k - 1) - 1 < \gamma_k$ for all $k \ge 2$ and $\theta > 0$.

### 3. Stochastic-Order Chebyshev Inequalities (Proposition 14 parts (ii)–(iii))

- **Source location**: `CZ_20240918v1.tex` (`arXiv:2406.15616v1`), Proposition 14, lines 604–608, and proof line 629.
- **Note**: Let $X \preceq_{\mathrm{st}} Y$, $f$ be nondecreasing, and $g$ be nonincreasing:
  1. Part (ii) states $\mathbb{E}[f(X)g(X)] \le \mathbb{E}[f(Y)]\mathbb{E}[g(X)]$ without assuming $0 \le \mathbb{E}[g(X)]$; multiplying $\mathbb{E}[f(X)] \le \mathbb{E}[f(Y)]$ by $\mathbb{E}[g(X)]$ requires $0 \le \mathbb{E}[g(X)]$.
  2. Part (iii) states $\mathbb{E}[f(X)]\mathbb{E}[g(Y)] \le \mathbb{E}[f(Y)g(Y)]$. Even when $X = Y$ and $g \ge 0$, Chebyshev's covariance inequality (part (i)) goes in the opposite direction: $\mathbb{E}[f(Y)g(Y)] \le \mathbb{E}[f(Y)]\mathbb{E}[g(Y)] = \mathbb{E}[f(X)]\mathbb{E}[g(Y)]$.
- **Counterexamples & Repair (`Papers/arxiv_2406_15616/Asymptotics.lean`)**:
  - `Papers.arxiv_2406_15616.erratum_chebyshev_stochasticOrder_counterexample` exhibits $X = 0$, $Y = 1$, $f(x) = x$, and $g(x) = -1$, where $X \preceq_{\mathrm{st}} Y$ yet $\mathbb{E}[f(Y)]\mathbb{E}[g(X)] = -1 < 0 = \mathbb{E}[f(X)g(X)]$.
  - `Papers.arxiv_2406_15616.erratum_chebyshev_stochasticOrder_part_iii_counterexample` exhibits $X = Y \sim \mathrm{Bern}(1/2)$, $f(x) = x$, and $g(x) = 1 - x$, where $X \preceq_{\mathrm{st}} Y$ and $\mathbb{E}[g(Y)] = 1/2 \ge 0$, yet $\mathbb{E}[f(Y)g(Y)] = 0 < 1/4 = \mathbb{E}[f(X)]\mathbb{E}[g(Y)]$.
  - `Papers.arxiv_2406_15616.chebyshev_stochasticOrder_left` proves part (ii) under $0 \le \mathbb{E}[g(X)]$, and `Papers.arxiv_2406_15616.chebyshev_stochasticOrder_product_bound` proves the valid product bound $\mathbb{E}[f(X)]\mathbb{E}[g(Y)] \le \mathbb{E}[f(Y)]\mathbb{E}[g(Y)]$ under $0 \le \mathbb{E}[g(Y)]$.

### 4. Upper-Bound & Asymptotic Derivation in Theorem 8

- **Source location**: `CZ_20240918v1.tex` (`arXiv:2406.15616v1`), Main Theorem 8, lines 447–450, and proof lines 664–684.
- **Note**:
  1. On line 664, applying Proposition 14 part (iii) yields $\mathbb{E}[\varphi(\xi_{\gamma_k}, k)] \le 1/\theta$, whereas part (i) yields the sharp inequality $1/\theta \le \mathbb{E}[\varphi(\xi_{\gamma_k}, k)]$. On line 670, Jensen's inequality gives $\varphi(\gamma_k, k) \ge \mathbb{E}[\varphi(\xi_{\gamma_k}, k)] \ge 1/\theta$ (which implies $\gamma_k > (e^{1/\theta} - 1)(k - 1) - 1$). Moreover, the stated non-asymptotic upper bound $\gamma_k \le (e^{1/\theta + 1/((e - 1)\theta)} - 1)(k - 1)$ in (25) fails for small $k$ and large $\theta$ (for example, at $k = 2$ and $\theta = 100$, one has $\gamma_2 > 1$ whereas the upper bound in (25) is strictly less than $1$).
  2. In (30) (lines 569–574), the boundary $k = m + 2$ is omitted while $j = m + 1$ appears in both the $k \in [1, m + 1]$ and $k = 0$ branches (the prose on line 591 specifies redistributing mass outside $\{0, 1, \ldots, m + 1\}$ to $0$). On line 684, truncating at $m = \lfloor \gamma_k \rfloor$ yields $\mathbb{E}[Y_{\gamma_k}] / \gamma_k = \mathbb{P}(\mathrm{Po}(\gamma_k) \le \lfloor \gamma_k \rfloor) \to 1/2$ rather than $1$ by the central limit theorem.
- **Repair (`Papers/arxiv_2406_15616/Asymptotics.lean`)**:
  - `Papers.arxiv_2406_15616.inv_le_integral_digammaIncrement_poisson` proves $1/\theta \le \mathbb{E}[\varphi(\xi_{\gamma_k}, k)]$ from Chebyshev's covariance inequality (`chebyshev_covariance_antitone`), from which `Papers.arxiv_2406_15616.kummerCriticalRoot_lower_bound` derives $(e^{1/\theta} - 1)(k - 1) - 1 < \gamma_k$.
  - `Papers.arxiv_2406_15616.tendsto_kummerCriticalRoot_div_natCast` proves $\lim_{k \to \infty} \gamma_k / k = e^{1/\theta} - 1$ unconditionally for every $\theta > 0$ by decomposing the Poisson expectation around $(1 - \delta) c k$ and $2 c k$ and applying Chebyshev's tail bound, from which `Papers.arxiv_2406_15616.kummerCriticalRoot_upper_bound_eventually` deduces $\gamma_k \le (e^{1/\theta + 1/((e - 1)\theta)} - 1)(k - 1)$ for all sufficiently large $k$.

### 5. Minor Typographical Notes in Intermediate Displays

- In (8) (line 98), the lower summation index is printed as $j = m$ rather than $j = 0$ or $j = 1$; both agree because $s_1(k + 1, k) = 0$ (`Papers.arxiv_2406_15616.oneSuccessProb_of_lt`).
- On line 668, the coefficient in front of $\varphi(\gamma_k - 1)$ is printed as $\frac{e}{e - 1}$ instead of $1 - e^{-1} = \frac{e - 1}{e}$ (correctly written on line 561 and line 673).
- In the Appendix proof of Theorem 4 part (ii) (lines 748–771), the stated theorem sign $\operatorname{sgn}(a_2 - a_1)$ holds verbatim (`Papers.arxiv_2406_15616.sign_deriv_kummerM_ratio_snd`), while intermediate displays contain typographical index swaps (`M(a_1, c, x) / M(a_1, c, x)`, `\log D_c`, `\phi(a, c_1, x) / \phi(a, c_2, x)`, a reversed sign in `\phi_c`, and `c_1 - c_2` in place of `a_2 - a_1`).

### 6. Explicit Domain and Summability Conventions (Lemmas 1 and 9)

- **Lemma 1 (`Papers/arxiv_2406_15616/OptimalStopping.lean`)**:
  - To ensure that the posterior normalization $f_k(t)$ and the adapted rewards $\mathcal{S}_0(t, k), \mathcal{S}_1(t, k)$ are well-defined across the entire closed interval $t \in [0, 1]$ (including $t = 0$), the formalization makes explicit the finite $k$-th factorial moment summability assumption `Summable (fun j => (Nat.choose (k + j) k : ℝ) * π (k + j))`. This hypothesis holds automatically for the Poisson prior (`poissonPrior`).
  - In `Papers.arxiv_2406_15616.optimalContinuationValue_le_condZeroSuccess`, the standing Section 2 assumption $0 < p_j < 1$ for all $j \ge 1$ is retained explicitly, including $p_j < 1$ at $j = 1$.
- **Lemma 9 (`Papers/arxiv_2406_15616/Asymptotics.lean`)**:
  - While part (i) for `pochhammerRatio` ($\phi(\cdot, k, \theta)$) is proved for all $k \in \mathbb{N}$, part (ii) for `digammaIncrement` ($\varphi(x, k) = \psi(x + k) - \psi(k)$ on $[0, \infty)$) explicitly assumes $1 \le k$ to avoid the pole of `Real.digamma` at $k = 0$.

## Source & Attribution

- **Title**: *An Optimal Selection Problem Associated with the Poisson Process*
- **Author(s)**: Zakaria Derbazi
- **Copyright**: Copyright © 2024 Zakaria Derbazi (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2406.15616 (`arXiv:2406.15616v1`); arXiv math.PR (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All formalizable mathematical definitions, lemmas, propositions, theorems, and proofs in Sections 2–6 and the Appendix of `arXiv:2406.15616v1` (`CZ_20240918v1.tex`) are formalized in Lean 4 under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s, zero extra axioms, and zero open-conjecture hypotheses:

- **Monotone-case optimality (Section 2)**: `OptimalStopping` formalizes the Poisson-binomial zero- and one-success probabilities, posterior conditioning, Lemma 1, the equivalence between closure of the myopic stopping set and antitone cutoffs $a_1 \ge a_2 \ge \cdots$, and finite-horizon backward-induction optimality of the myopic stopping rule over Markovian stopping sets in the monotone case (corresponding to the reduction to Theorem 5.3 of Chow, Robbins, and Siegmund).
- **Statement discrepancies repaired (Sections 3 & 6)**: Three statements in `arXiv:2406.15616v1` require refinements to hold universally—(1) the derivative sign in the first parameter of $M(a, c_1, x) / M(a, c_2, x)$ in Theorem 4 part (i) is $\mathrm{sgn}(c_2 - c_1)$ rather than $\mathrm{sgn}(c_1 - c_2)$; (2) the non-asymptotic lower bound for $\gamma_k$ in Theorem 8 (25) is $(e^{1/\theta} - 1)(k - 1) - 1 < \gamma_k$ rather than $(e^{1/\theta + 1/(2(k-1))} - 1)(k - 1) \le \gamma_k$ (and the upper bound holds for all sufficiently large $k$); and (3) in Proposition 14, part (ii) requires $0 \le \mathbb{E}[g(X)]$ while part (iii) reverses Chebyshev's covariance inequality and is replaced by the product bound $\mathbb{E}[f(X)]\mathbb{E}[g(Y)] \le \mathbb{E}[f(Y)]\mathbb{E}[g(Y)]$ for $0 \le \mathbb{E}[g(Y)]$. Each discrepancy is documented with compiling Lean counterexamples and amended theorems in `## Formalization Notes`.
- **Numerical table omitted (Section 6.1)**: Table 1 (`CZ_20240918v1.tex`, lines 719–740) is an illustrative floating-point comparison table rather than a formal theorem statement and is omitted.

## Module Overview

| Paper Section | Lean Module | Main Formalized Content |
|:--- |:--- |:--- |
| Section 2 (Equations (4)–(8), Lemma 1) | [`Papers/arxiv_2406_15616/OptimalStopping.lean`](Papers/arxiv_2406_15616/OptimalStopping.lean) | Poisson-binomial probabilities $s_0, s_1$ and PGF; posterior conditioning; adapted rewards $\mathcal{S}_0, \mathcal{S}_1$; Lemma 1 cutoff existence and sign characterization; closure of myopic stopping sets and monotone-case optimality. |
| Section 3 (Hypergeometrics) & Appendix | [`Papers/arxiv_2406_15616/Hypergeometric.lean`](Papers/arxiv_2406_15616/Hypergeometric.lean) | Kummer series and Euler integral representations; logarithmic-derivative sign criteria (Lemma 2); Gamma-ratio derivative sign (Lemma 3); parameter-quotient derivative sign theorems (Theorem 4 parts (i) and (ii)) and counterexample to part (i). |
| Section 4 (The Poisson Prior) | [`Papers/arxiv_2406_15616/PoissonPrior.lean`](Papers/arxiv_2406_15616/PoissonPrior.lean) | Poisson prior and posterior conditioning with $x = (1 - t)\lambda$; Karamata–Stirling profile $p_k = \theta / (\theta + k - 1)$; Kummer representations of $\mathcal{S}_0, \mathcal{S}_1$; existence and uniqueness of critical roots $\gamma_k > 0$ (14). |
| Section 5 (Equations (17)–(24)) | [`Papers/arxiv_2406_15616/Inhomogeneous.lean`](Papers/arxiv_2406_15616/Inhomogeneous.lean) | Cumulative intensity $\Lambda(s)$ and time-change reduction to a homogeneous Poisson random measure; independent thinning to the Poisson process of successes; last $\ell$-th success threshold $t^\star$; Bruss optimal winning probability $e^{-\ell}\ell^\ell / \ell!$; scaling limit $p(t) = \kappa / (\kappa + t)$ with power-law intensity. |
| Sections 4–5 (Theorem 5, Theorem 7, Equation (19)) | [`Papers/arxiv_2406_15616/CriticalRoots.lean`](Papers/arxiv_2406_15616/CriticalRoots.lean) | Strict index monotonicity $\gamma_1 < \gamma_2 < \cdots$ (Theorem 5), antitonicity of cutoffs $a_k$, closure of the myopic stopping set, optimal rule $(1 - t)\lambda \le \gamma_k$, and inhomogeneous threshold equivalence $\Lambda(1) - \Lambda(t) \le \gamma_k$ (Theorem 7). |
| Section 6 (Theorem 8–Proposition 14) | [`Papers/arxiv_2406_15616/Asymptotics.lean`](Papers/arxiv_2406_15616/Asymptotics.lean) | Pochhammer ratios $\phi(n, k, \theta)$ and digamma increments $\varphi(x, k)$ (Lemmas 9 and 10); Edmundson–Madansky and Poisson Edmundson–Madansky inequalities (Theorems 12 and 13); Chebyshev stochastic-order inequalities (Proposition 14); expectation lower bound $1/\theta \le \mathbb{E}[\varphi(\xi_{\gamma_k}, k)]$; non-asymptotic bounds and $\lim_{k \to \infty} \gamma_k / k = e^{1/\theta} - 1$ (Theorem 8). |
| Umbrella export | [`Papers/arxiv_2406_15616.lean`](Papers/arxiv_2406_15616/) | Re-exports all six paper modules under `namespace Papers.arxiv_2406_15616`. |
