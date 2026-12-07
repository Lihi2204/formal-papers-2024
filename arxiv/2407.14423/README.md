# On the Convergence of the Variational Iteration Method for Klein-Gordon Problems with Variable Coefficients II

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *On the Convergence of the Variational Iteration Method for Klein-Gordon Problems with Variable Coefficients II* by Pavel Drábek, Stephen B. Robinson, and Shohreh Gholizadeh Siahmazgi (`arXiv:2407.14423`).

## Formalization Notes

Notes on statement discrepancies encountered when formalizing Pavel Drábek, Stephen B. Robinson, and Shohreh Gholizadeh Siahmazgi, *On the Convergence of the Variational Iteration Method for Klein-Gordon Problems with Variable Coefficients II* (`main.tex`, `arXiv:2407.14423`).

1. **Theorem 2 (Section 1, `main.tex:125–127`) — positivity requirement $1 \le N$ ($N \in \mathbb{N}^+$)**:
   - *Source statement*: Theorem 2 is stated for "any $N \in \mathbb{N}$ and any $R > 0$".
   - *Discrepancy*: Under the convention $0 \in \mathbb{N}$, at $N = 0$ the truncated Lagrange multiplier is $\lambda_0(r, s) = \alpha_0(r)(s - r)^0 = 0$, so every VIM iterate remains stationary at $u_n(r, t) = e^{it}$ (`Papers.arxiv_2407_14423.vimTruncIter_zero_left`). Because the exact spatial profile $\phi(r)$ satisfies $\phi(0) = 1$ and $\phi''(0) = -1 \ne 0$, $u_n(r, t)$ does not converge to $u(r, t) = e^{it}\phi(r)$ on $[-1, 1] \times \mathbb{R}$.
   - *Counterexample & resolution*: Formalized in `Papers.arxiv_2407_14423.exists_counterexample_theorem2_zero`. Theorem 2 is proved under the hypothesis $1 \le N$ (`Papers.arxiv_2407_14423.tendstoUniformlyOn_vimTruncIter`).

2. **Lemma 1 (Section 3.3, `main.tex:415–417`) — sharp prefix agreement bound $m \le 2n + 1$**:
   - *Source statement*: Lemma 1 states that if $m \le 2n + 2$, then $a_m^n$ is an Airy coefficient.
   - *Discrepancy*: For the 0-indexed Taylor coefficients $a_0, a_1, \dots$, the initial iterate $\phi_0(r) = 1$ matches the first two Airy coefficients ($a_0^0 = 1 = a_0$ and $a_1^0 = 0 = a_1$, i.e., $m \le 2 \cdot 0 + 1$), and each iteration advances the matching prefix by two indices (as described in the proof on `main.tex:419–421` and applied as $m \le 2n$ on `main.tex:502, 569`). At $m = 2n + 2$, $a_{2n+2}^n$ need not equal $a_{2n+2}$.
   - *Counterexample & resolution*: For every $N \ge 1$, $a_2^0 = 0 \ne -\frac{1}{2} = a_2$ (`Papers.arxiv_2407_14423.vimTruncCoeff_zero_two_ne_airyCoeff`) and $a_4^1 = 0 \ne \frac{1}{24} = a_4$ (`Papers.arxiv_2407_14423.vimTruncCoeff_one_four_ne_airyCoeff`, `Papers.arxiv_2407_14423.exists_counterexample_lemma1_bound`). The sharp bound $m \le 2n + 1$ is proved in `Papers.arxiv_2407_14423.vimTruncCoeff_eq_airyCoeff_of_le`.

3. **Lemma 6 (Section 4.2, `main.tex:521–540`) — trailing factor $\rho - N \le N + 2$ in the step-factorial denominator**:
   - *Source statement*: For $m = (2N + 2)d + \rho$ with $\rho \in \{1, \dots, 2N + 2\}$, Lemma 6 writes $|a_m^n| \le B \frac{C^d}{(m - N)\tilde{!}}$ directly from the $d$-fold quadratic pair product $\prod_{j=0}^{d-1} (m - j(2N + 2) - N)(m - j(2N + 2) - N - 1)$.
   - *Discrepancy*: When $N < \rho \le 2N + 2$, the recursive definition of $(m - N)\tilde{!}$ (`main.tex:514–518`) includes the terminal base factor $\rho - N \in \{1, \dots, N + 2\}$, so $(m - N)\tilde{!}$ exceeds the $d$-fold quadratic pair product by $\rho - N \le N + 2$.
   - *Counterexample & resolution*: At $N = 1, d = 1, \rho = 4, m = 8$, $(8 - 1)\tilde{!} = 126 > 42 = (8 - 1)(8 - 2)$ (`Papers.arxiv_2407_14423.stepFactorial_comp1_counterexample`). The upper bound $(m - N)\tilde{!} \le (N + 2) \prod_{j=0}^{d-1} (m - j(2N + 2) - N)(m - j(2N + 2) - N - 1)$ (`Papers.arxiv_2407_14423.stepFactorial_sub_le_mul_prod`) absorbs the factor $N + 2$ into the leading constant in `Papers.arxiv_2407_14423.abs_vimTruncCoeff_le_stepFactorial`.

4. **Lemma 7 (Section 4.2, `main.tex:557–565`) — intermediate ratio inequality**:
   - *Source statement*: In the proof of convergence of $\sum_{k=1}^{\infty} D^k / k\tilde{!}$, the displayed ratio inequality $\frac{D^{k+1}/(k+1)\tilde{!}}{D^k/k\tilde{!}} \le \frac{D}{k + 1}$ is stated.
   - *Discrepancy*: Because $(k + 1)\tilde{!}$ and $k\tilde{!}$ reduce modulo $2N + 2$ along shifted residue classes when $k > 2N + 2$, the ratio $k\tilde{!} / (k + 1)\tilde{!}$ can exceed $1 / (k + 1)$.
   - *Counterexample & resolution*: At $N = 1$ and $k = 6$, $6\tilde{!} = 60$ and $7\tilde{!} = 126$, giving $\frac{1/7\tilde{!}}{1/6\tilde{!}} = \frac{60}{126} = \frac{10}{21} > \frac{1}{7}$ (`Papers.arxiv_2407_14423.stepFactorial_comp2_ratio_counterexample`). The convergence conclusion is proved unconditionally by comparing $(q(2N + 2) + r)\tilde{!}$ below with $(q!)^2$ (`Papers.arxiv_2407_14423.factorial_sq_le_stepFactorial`, `Papers.arxiv_2407_14423.summable_trunc_comparison`).

## Source & Attribution

- **Title**: *On the Convergence of the Variational Iteration Method for Klein-Gordon Problems with Variable Coefficients II*
- **Author(s)**: Pavel Drabek, Stephen B Robinson, Shohreh Gholizadeh Siahmazgi
- **Copyright**: Copyright © 2024 Pavel Drabek, Stephen B Robinson, Shohreh Gholizadeh Siahmazgi (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2407.14423 (`arXiv:2407.14423v1`); arXiv math.NA (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Overview

The paper studies the Variational Iteration Method (VIM) applied to the variable-coefficient linear Klein-Gordon initial value problem

$$u_{rr} - u_{tt} + r u = 0, \qquad u(0, t) = e^{it}, \qquad u_r(0, t) = 0,$$

whose unique separated solution is $u(r, t) = e^{it} \sum_{k=0}^{\infty} a_k r^k$ with Airy-type coefficients $a_0 = 1$, $a_1 = 0$, $a_2 = -\frac{1}{2}$, and $a_k = -\frac{a_{k-3} + a_{k-2}}{k(k-1)}$ for $k \ge 3$.

The formalization establishes both main convergence theorems of the paper under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s:

1. **Exact Lagrange Multiplier & Theorem 1** (`ExactMultiplier.lean`):
   - Global real analyticity of the Airy spatial profile $\phi(r) = \sum_{k=0}^{\infty} a_k r^k$ and verification that $u(r, t) = e^{it}\phi(r)$ solves the Klein-Gordon initial value problem (`kleinGordonResidual_kleinGordonSol`, `kleinGordonSol_zero_left`, `deriv_kleinGordonSol_zero_left`).
   - Global joint real analyticity of the Lagrange multiplier $\lambda(r, s) = \sum_{k=0}^{\infty} \alpha_k(r)(s - r)^k$, verification of the initial value problem $\lambda_{ss}(r, s) + s\lambda(r, s) = 0$ with $\lambda(r, r) = 0$ and $\lambda_s(r, r) = 1$ (`lagrangeMultiplier_ode`, `lagrangeMultiplier_diag`, `deriv_lagrangeMultiplier_diag`), and Green's inverse identity $v(r) + \int_0^r \lambda(r, s)(v''(s) + s v(s))\,ds = 0$ (`greens_identity_lagrangeMultiplier`).
   - Volterra error recurrence, factorial decay $|\phi_n(r) - \phi(r)| \le K (M |r|)^n / n!$, and uniform convergence of the full-multiplier VIM iterates $u_n(r, t)$ to $u(r, t)$ on $[-R, R] \times \mathbb{R}$ for every $R > 0$ (`tendstoUniformlyOn_vimIter`).

2. **Truncated Lagrange Multipliers $\lambda_N(r, s)$ & Theorem 2** (`StepFactorial.lean`, `BetaRecurrence.lean`, `TruncatedConvergence.lean`):
   - Power-moment interval integrals $\int_0^r (s - r)^m s^n\,ds = (-1)^m B(m+1, n+1) r^{m+n+1}$ and discrete Beta recurrences (`integral_sub_pow_mul_pow`, `discreteBeta_succ_right`).
   - Constructive polynomial representation of the truncated spatial iterates $\phi_n(r)$ of degree at most $(2N + 2)n$ (`natDegree_vimTruncPoly_le`), exact Taylor-coefficient recurrence (`vimTruncCoeff_succ_of_gt`), and Airy-coefficient stabilization $a_m^n = a_m$ for $m \le 2n + 1$ (`vimTruncCoeff_eq_airyCoeff_of_le`).
   - Step-decay inequality for $m > 2N + 2$ (`abs_vimTruncCoeff_succ_le`), uniform boundedness of $\{|a_m^n| : n, m \in \mathbb{N}\}$ (`exists_uniform_bound_vimTruncCoeff`), step-factorial comparison bounds (`abs_vimTruncCoeff_le_stepFactorial`, `summable_trunc_comparison`), and uniform convergence of the truncated-multiplier VIM iterates $u_n(r, t)$ to $u(r, t)$ on $[-R, R] \times \mathbb{R}$ for every $N \ge 1$ and $R > 0$ (`tendstoUniformlyOn_vimTruncIter`).

## Scope & Notes

All definitions, intermediate lemmas, and main theorems from the compiled paper (`main.tex`) are formalized in namespace `Papers.arxiv_2407_14423` under standard Lean axioms. Minor index and constant discrepancies in the source statements (such as $N \ge 1$ in Theorem 2 and $m \le 2n + 1$ in Lemma 1) are documented with compiling counterexamples in `## Formalization Notes`.

## Module Map

| File | Contents |
|:--- |:--- |
| `Papers/arxiv_2407_14423.lean` | Root umbrella importing all formalized modules |
| `Papers/arxiv_2407_14423/Defs.lean` | Airy series, Klein-Gordon exact solution, Lagrange multiplier series/partial sums, VIM iteration operators, polynomial lifts, and discrete Beta function |
| `Papers/arxiv_2407_14423/StepFactorial.lean` | Recursive step factorial $k\tilde{!}$, pair-product and squared-factorial bounds, and comparison series summability |
| `Papers/arxiv_2407_14423/ExactMultiplier.lean` | Airy and Lagrange multiplier analyticity, ODE IVP, Green's identity, and Theorem 1 (`tendstoUniformlyOn_vimIter`) |
| `Papers/arxiv_2407_14423/BetaRecurrence.lean` | Discrete Beta integrals, truncated VIM monomial action, degree bound (Lemma 2), Taylor recurrence, and Airy prefix stabilization (Lemma 1) |
| `Papers/arxiv_2407_14423/TruncatedConvergence.lean` | Step-decay bound (Lemma 3), uniform coefficient bounds (Lemmas 4–5), step-factorial comparison (Lemmas 6–7), Theorem 2 (`tendstoUniformlyOn_vimTruncIter`), and counterexamples |
