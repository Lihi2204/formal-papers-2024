# Accelerating Fractional PINNs using Operational Matrices of Derivative

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Tayebeh Taheri, Alireza Afzal Aghaei, and Kourosh Parand, *"Accelerating Fractional PINNs using Operational Matrices of Derivative"* (`arXiv:2401.14081v1`).

## Formalization Notes

The following discrepancies and typographical slips appear in `main.tex` (`arXiv:2401.14081v1`, dated 2024-01-25). Where mathematically substantive, both counterexamples to the literal printed statements and proofs of the intended formulations are formalized in Lean 4 under `namespace Papers.arxiv_2401_14081`.

### 1. Fractional Order Decomposition in Property 1 and Corollary 2 (Section 2, lines 157–162 and 219–221)

- **Printed statement**: For $q = n + \alpha$ with integer part $n$ and $0 < \alpha < 1$, Property 1 (unnumbered display) and Corollary 2 state
  $$D^q[f(t)] = D^n[D^{1-\alpha}[f(t)]].$$
- **Note**: Differentiating an order-$(1 - \alpha)$ fractional derivative $n$ times yields total fractional order $n + (1 - \alpha) \ne n + \alpha$ whenever $\alpha \ne 1/2$. Moreover, for Caputo derivatives, ${}^C D_{0^+}^{n + \alpha} f = {}^C D_{0^+}^\alpha (f^{(n)})$, which differs from ${}^C D_{0^+}^{1 - \alpha} (f^{(n)})$ when $\alpha \ne 1/2$ and also differs from $\frac{\mathrm{d}^n}{\mathrm{d}x^n} ({}^C D_{0^+}^\alpha f)$ when $f^{(n)}(0) \ne 0$.
- **Formalization**:
  - Counterexamples disproving the literal statements for $q = 5/4$ ($n = 1$, $\alpha = 1/4$) are proved in `exists_counterexample_literalProperty1_rl` (on $f(t) = t$, where the two sides scale as $x^{-1/4}$ and $x^{-3/4}$) and `exists_counterexample_literalProperty1_caputo` (on $f(t) = t^2$, where the two sides scale as $x^{3/4}$ and $x^{1/4}$) in [`CaputoDiscretization.lean`](Papers/arxiv_2401_14081/CaputoDiscretization.lean).
  - The mathematically valid decompositions ${}^R D_{a^+}^{n+1, n+\alpha} f = \frac{\mathrm{d}^{n+1}}{\mathrm{d}x^{n+1}}(I_{a^+}^{1-\alpha} f) = \frac{\mathrm{d}^n}{\mathrm{d}x^n}({}^R D_{a^+}^\alpha f)$ and ${}^C D_{a^+}^{n+1, n+\alpha} f = I_{a^+}^{1-\alpha}(f^{(n+1)}) = {}^C D_{a^+}^\alpha(f^{(n)})$ are proved in `riemannLiouvilleDerivOrder_nat_add_eq_iteratedDeriv`, `riemannLiouvilleDerivOrder_nat_add_eq_iteratedDeriv_deriv`, `caputoDerivOrder_nat_add_eq_riemannLiouvilleIntegral`, and `caputoDerivOrder_nat_add_eq_caputoDeriv_iteratedDeriv`.

### 2. Sign Reversal and Exponent/Parenthesis Misprints in the Proof of Theorem 1 (Section 2, lines 171–209)

- **Printed derivation**:
  - Line 177 prints $(t_n - x)^k$ instead of $(t_n - x)^\alpha$.
  - Line 192 prints $f(t_{k+1}) - f(t_{k+1})$ instead of $f(t_{k+1}) - f(t_k)$.
  - Lines 193 and 207 print $(t_n - t_k)^{1-\alpha} - t_{n-k+1})^{1-\alpha}$ (missing opening parenthesis and subscript typo $t_{n-k+1}$ for $t_{k+1}$) instead of $(t_n - t_k)^{1-\alpha} - (t_n - t_{k+1})^{1-\alpha}$.
  - Most importantly, in lines 192–208, negating $-((t_n - t_k)^{1-\alpha} - (t_n - t_{k+1})^{1-\alpha})/(\alpha - 1) = +((t_n - t_k)^{1-\alpha} - (t_n - t_{k+1})^{1-\alpha})/(1 - \alpha)$ is accompanied by an extraneous swap from $f(t_{k+1}) - f(t_k)$ to $f(t_k) - f(t_{k+1})$, yielding $\omega_k = (\mu_k - \mu_{k-1}) / \Gamma(2 - \alpha)$ instead of $\omega_k = (\mu_{k-1} - \mu_k) / \Gamma(2 - \alpha)$.
- **Formalization**:
  - `exists_counterexample_literalL1Weight_sign` in [`CaputoDiscretization.lean`](Papers/arxiv_2401_14081/CaputoDiscretization.lean) proves that on $t = [0, 1]$ and $f(t) = t$, the literal weights $\omega_k^{\mathrm{lit}} = (\mu_k - \mu_{k-1})/\Gamma(2-\alpha)$ yield $-1/\Gamma(2-\alpha) < 0$, the exact negative of $({}^C D_{0^+}^\alpha f)(1) = 1/\Gamma(2-\alpha) > 0$.
  - The repaired weights `l1Weight` with $\omega_k = (\mu_{k-1} - \mu_k)/\Gamma(2-\alpha)$ are proved exact on all affine functions (`l1Approx_affine_eq_caputoDeriv`) and satisfy the $O(h_{\max})$ truncation error bound (`abs_caputoDeriv_sub_l1Approx_le`).

### 3. Index Misprints in the Proof of Theorem 2 (Section 2, lines 244 and 248)

- **Printed proof**: Line 244 writes ${}^C \mathbf{f}^\alpha_i = \sum_{k=0}^i \omega_k^{(i)} \mathbf{f}_i$ (evaluating $\mathbf{f}_i$ instead of $\mathbf{f}_k$), and line 248 writes the range $0 \le k < n$ instead of $0 \le k < i$ inside $\mu_k^{(i)}$ (and inherits the sign reversal of $\omega_k^{(i)}$ from Theorem 1).
- **Formalization**: `caputoOpMatrix` in [`OperationalMatrix.lean`](Papers/arxiv_2401_14081/OperationalMatrix.lean) uses the prefix grid $t_0, \dots, t_i$ (`prefixNodes t i`, so $0 \le k < i$) and sums $\sum_{k=0}^i \omega_k^{(i)} \mathbf{f}_k$ (`caputoOpMatrix_mulVec_apply`), while `exists_counterexample_literalCaputoOpMatrix_sign` records the sign reversal of the literal matrix weights.

### 4. Figure 1 Node Labels and Figure 2 Loss Summary Formula (Section 3, lines 359–382)

- **Printed figures**:
  - In Fig. 1 (`blocks.png`), the first two orthogonal activation nodes are both labeled $v_k$ instead of $v_1$ and $v_2$, whereas the unnumbered display at line 323 defines $\mathbf{y}_i = v_i(\tanh(\sum_{j=1}^k \mathbf{w}_j \mathbf{x}_j + b))$.
  - In Fig. 2 (`fPINN.png`), the summary box writes $\lambda(\mathrm{mean}(\sum_{j=1}^m (\mathcal{R}_j)^2)) + \sum_{j=1}^m (\mathcal{B}_j)^2$, whereas eq. (11) (line 316) defines the DAE loss using the $L_2$ norm $\lambda \frac{1}{m}\sum_{i=1}^m \|\mathcal{R}_i(\boldsymbol{\tau})\|_2 + \sum_{j=1}^m \mathcal{B}_j^2$.
- **Formalization**: [`LegendrePINN.lean`](Papers/arxiv_2401_14081/LegendrePINN.lean) formalizes the exact mathematical definitions from the line 323 neural-block formula (`legendreNeuralBlock`) and eq. (11) (`daeLoss`).

### 5. Delay Argument and Right-Hand-Side Misprints in Example 1 (Section 4, line 451)

- **Printed equation**: Example 1 prints
  $$y'(x) + e^x y'(y - \sin(x^2)) + \cos(x) y(x - \sin(x)) = -e^{-x} - e^{\sin(x)^2} + \cos(x) e^{\sin(x) - x},$$
  with initial condition $y(0) = 1$ and stated exact solution $y(x) = e^{-x}$.
- **Note**: There are two misprints in line 451:
  1. The argument inside $y'$ prints $y - \sin(x^2)$ instead of $x - \sin(x^2)$. Evaluating at $x = 0$ with $y(x) = e^{-x}$ gives $-1 + e^0 y'(1) + \cos(0) y(0) = -e^{-1} \ne -1$ for the literal expression $y(x) - \sin(x^2)$.
  2. The second term on the right-hand side prints $-e^{\sin(x)^2}$ instead of $-e^{\sin(x^2)}$. With $y(x) = e^{-x}$ and the intended delay $x - \sin(x^2)$, we obtain $e^x y'(x - \sin(x^2)) = -e^{\sin(x^2)}$, which matches the repaired right-hand side $-e^{-x} - e^{\sin(x^2)} + \cos(x) e^{\sin(x) - x}$ identically for all $x \in \mathbb{R}$.
- **Formalization**: Both `example1_exact_solution` (for the intended delay $x - \sin(x^2)$ and repaired right-hand-side term $-e^{\sin(x^2)}$) and `example1_literal_misprint_fails` (at $x = 0$) are proved in [`NumericalExamples.lean`](Papers/arxiv_2401_14081/NumericalExamples.lean).

### 6. Minor Typographical Items in Section 2 & Section 4

- Definition 1 (line 135) writes "Reimann-Liouville" for "Riemann–Liouville", line 137 prints $\frac{1}{\Gamma(k-\beta)}$ instead of $\frac{1}{\Gamma(k-\alpha)}$, and line 143 writes $\mathrm{Re}(z) \ge 0$ instead of $\mathrm{Re}(z) > 0$ for convergence of the Euler Gamma integral (`gammaIntegral_eq_Gamma` requires $0 < z$).
- Section 3 (line 318) refers to $n$ as the number of discrete points in eq. (11) even though the summations in eq. (11) run over $i, j \in \{1, \dots, m\}$.
- Section 4 (line 423) states that error metrics are defined for $y_i$ and $\tilde{y}_i$, while Table 1 (lines 434–438) denotes the predicted values by $\hat{y}_i$.

## Source & Attribution

- **Title**: *Accelerating Fractional PINNs using Operational Matrices of Derivative*
- **Author(s)**: Tayebeh Taheri, Alireza Afzal Aghaei, Kourosh Parand
- **Copyright**: Copyright © 2024 Tayebeh Taheri, Alireza Afzal Aghaei, Kourosh Parand (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2401.14081 (`arXiv:2401.14081v1`); arXiv cs.LG (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Canonical Carriers

- **Namespace & carriers**: All formalized declarations reside inside `namespace Papers.arxiv_2401_14081` and build directly on canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers (`Real.Gamma`, `MeasureTheory.riemannLiouvilleDerivOrder`, `MeasureTheory.caputoDerivOrder`, `MeasureTheory.caputoDeriv`, `Polynomial.legendre`, `Polynomial.Chebyshev.T`, `Matrix.PosDef`, `NumericalAnalysis.l2GridNorm`, `NumericalAnalysis.relativeL2Error`, `Optimization.bfgsInvUpdate`, `Optimization.lbfgsInvMatrix`, `Optimization.lbfgsTwoLoop`).
- **Scope**: Formalizes every mathematical definition, property, theorem, corollary, network gradient identity, collocation loss characterization, BFGS/L-BFGS convergence invariant, error norm inequality, and analytical benchmark equation across Sections 2–4 of `arXiv:2401.14081v1` (together with formal counterexamples and repairs for the printed discrepancies documented in `## Formalization Notes`).

## Module Structure & Source Correspondence

| Module | Paper Reference (`arXiv:2401.14081v1`) | Key Formalized Declarations |
|:--- |:--- |:--- |
| [`Papers/arxiv_2401_14081/CaputoDiscretization.lean`](Papers/arxiv_2401_14081/CaputoDiscretization.lean) | Section 2, Definitions 1–2 (eqs. (1)–(3)) | `gammaIntegral_eq_Gamma`, `riemannLiouvilleDerivOrder_eq_iteratedDeriv_integral`, `caputoDerivOrder_eq_integral`, `caputoDeriv_eq_integral` |
| [`Papers/arxiv_2401_14081/CaputoDiscretization.lean`](Papers/arxiv_2401_14081/CaputoDiscretization.lean) | Section 2, Property 1 & Corollary 2 | `riemannLiouvilleDerivOrder_nat_add_eq_iteratedDeriv`, `riemannLiouvilleDerivOrder_nat_add_eq_iteratedDeriv_deriv`, `caputoDerivOrder_nat_add_eq_riemannLiouvilleIntegral`, `caputoDerivOrder_nat_add_eq_caputoDeriv_iteratedDeriv`, `exists_counterexample_literalProperty1_rl`, `exists_counterexample_literalProperty1_caputo` |
| [`Papers/arxiv_2401_14081/CaputoDiscretization.lean`](Papers/arxiv_2401_14081/CaputoDiscretization.lean) | Section 2, Theorem 1 (eq. (4)) & Corollary 1 | `l1Mu`, `l1Weight`, `l1Approx`, `l1Approx_eq_integral_piecewise`, `sum_l1Weight_eq_zero`, `l1Approx_affine_eq_caputoDeriv`, `l1Mu_pos`, `l1Mu_strictMono`, `l1Weight_neg_of_lt`, `l1Weight_last_pos`, `abs_caputoDeriv_sub_l1Approx_le`, `l1Mu_equidistant`, `exists_counterexample_literalL1Weight_sign` |
| [`Papers/arxiv_2401_14081/OperationalMatrix.lean`](Papers/arxiv_2401_14081/OperationalMatrix.lean) | Section 2, Theorem 2 | `prefixNodes`, `caputoOpMatrix`, `caputoOpMatrix_eq_zero_of_lt`, `caputoOpMatrix_zero_row`, `caputoOpMatrix_diag_pos`, `caputoOpMatrix_offDiag_neg`, `caputoOpMatrix_mulVec_apply`, `caputoOpMatrix_mulVec_eval_eq_l1Approx`, `caputoOpMatrix_mulVec_const`, `caputoOpMatrix_mulVec_affine_eq_caputoDeriv`, `abs_caputoDeriv_sub_caputoOpMatrix_mulVec_le`, `exists_counterexample_literalCaputoOpMatrix_sign` |
| [`Papers/arxiv_2401_14081/OperationalMatrix.lean`](Papers/arxiv_2401_14081/OperationalMatrix.lean) | Section 3, Legendre operational matrix (eqs. (12)–(14)) | `legendreEval`, `legendreEval_recurrence`, `legendreDerivMatrix`, `legendreDerivMatrix_iff_exists_odd_step`, `legendreDerivMatrix_eq_zero_of_le`, `legendreDerivMatrix_pow_succ_eq_zero`, `legendreVec`, `hasDerivAt_legendreVec`, `deriv_legendreVec_eq_mulVec`, `iteratedDeriv_legendreVec_eq_pow_mulVec` |
| [`Papers/arxiv_2401_14081/LegendrePINN.lean`](Papers/arxiv_2401_14081/LegendrePINN.lean) | Section 3, Neural blocks & backpropagation (line 323, Fig. 1, Example 8) | `legendreNeuralBlock`, `chebyshevEval`, `chebyshevNeuralBlock`, `hasDerivAt_legendreNeuralBlock_bias`, `deriv_legendreNeuralBlock_bias`, `hasDerivAt_legendreNeuralBlock_weight`, `deriv_legendreNeuralBlock_weight` |
| [`Papers/arxiv_2401_14081/LegendrePINN.lean`](Papers/arxiv_2401_14081/LegendrePINN.lean) | Section 3, FDDE & DAE collocation residuals and losses (eqs. (5)–(11), Fig. 2) | `fddeOpResidual`, `fddeBoundaryResidual`, `NumericalAnalysis.l2GridNorm`, `l2GridNorm_le_sqrt_mul_sup`, `fddeLoss`, `fddeLoss_nonneg`, `fddeLoss_eq_zero_iff`, `fddeLoss_exact_solution_le`, `daeOpResidual`, `daeBoundaryResidual`, `daeLoss`, `daeLoss_nonneg`, `daeLoss_eq_zero_iff` |
| [`Papers/arxiv_2401_14081/LegendrePINN.lean`](Papers/arxiv_2401_14081/LegendrePINN.lean) | Section 3, Theorem 3 (L-BFGS / BFGS update) | `bfgsStep`, `Optimization.bfgsInvUpdate`, `Optimization.lbfgsInvMatrix`, `Optimization.lbfgsTwoLoop`, `bfgsInvUpdate_eq_paper_form`, `bfgsInvUpdate_secant`, `bfgsInvUpdate_symm`, `bfgsInvUpdate_posDef`, `bfgsStep_strict_descent`, `lbfgsInvMatrix_posDef`, `lbfgsTwoLoop_eq_mulVec`, `lbfgsTwoLoop_strict_descent` |
| [`Papers/arxiv_2401_14081/NumericalExamples.lean`](Papers/arxiv_2401_14081/NumericalExamples.lean) | Section 4, Table 1 & Examples 1–8 | `errorL1Norm`, `NumericalAnalysis.l2GridNorm`, `errorLinfNorm`, `NumericalAnalysis.relativeL2Error`, `errorMAE`, `relativeL2Error_eq_l2GridNorm_div`, `errorLinfNorm_le_l2GridNorm`, `l2GridNorm_le_errorL1Norm`, `errorL1Norm_eq_nat_mul_errorMAE`, `l2GridNorm_le_sqrt_nat_mul_errorLinfNorm`, `example1_exact_solution`–`example8_exact_solution`, `example1_literal_misprint_fails`, `caputoOpMatrix_mulVec_linear_fdde_exact` |
| [`Papers/arxiv_2401_14081.lean`](Papers/arxiv_2401_14081/) | Root export module | Re-exports all four submodules above |
