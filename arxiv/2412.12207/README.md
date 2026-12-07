# Spectral Representation and Simulation of Fractional Brownian Motion

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Konstantin A. Rybakov, *Spectral Representation and Simulation of
Fractional Brownian Motion* (`arXiv:2412.12207v2`, published in *Computation* 2025, 13(1), 19,
DOI `10.3390/computation13010019`), from `Rybakov_arXiv_v2.tex`.

## Scope

All definitions, propositions, theorems, remarks, stable algorithm identities, approximation error
formulas, and the Appendix covariance-norm calculation in `arXiv:2412.12207v2` are formalized
inside `namespace Papers.arxiv_2412_12207` and proved under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`), with no external megatheorems and no unproved hypotheses.

Five local formula discrepancies in the compiled source (Sections 2, 4, 5, 6, and 7) are documented
with compiling counterexamples and repaired theorems in [Formalization Notes](#formalization-notes). Illustrative
sample-path plots (Figures 1–2) and floating-point numerical error tables (Tables 1–4) in Section 8
are empirical illustrations of the exact error formulas formalized in `Approximation.lean`.

## Module Structure

The root module [`Papers/arxiv-2412.12207.lean`](Papers/arxiv_2412_12207/) exports all 11
submodules:

| Module | Sections | Contents |
| :--- | :--- | :--- |
| [`Defs.lean`](Papers/arxiv_2412_12207/Defs.lean) | §§2–8 | Time-domain measure bridges, fBm constants and Molchan–Golosov/Liouville kernels, general-basis and Legendre-basis spectral characteristics, matrix truncation, and Frobenius norm. |
| [`LegendreBasis.lean`](Papers/arxiv_2412_12207/LegendreBasis.lean) | §4 | Orthonormal shifted Legendre polynomials $\hat P(i, t)$ on $[0, T]$, completeness (`scaledLegendreBasis`), recurrences, endpoint/symmetry properties, and Erratum 2 counterexample. |
| [`FbmKernel.lean`](Papers/arxiv_2412_12207/FbmKernel.lean) | §2 | Covariance homogeneity and self-similarity, constant identities ($a_H, b_H, c_H$ and Euler reflection form), kernel bounds/$L^2$ regularity, and the four-operator factorization of $\mathcal{K}_H$. |
| [`FbmCovariance.lean`](Papers/arxiv_2412_12207/FbmCovariance.lean) | §2 | Strict kernel positivity, covariance reproducing identity $\int_0^{t \wedge \tau} k_H(t,\theta) k_H(\tau,\theta)\,d\theta = R_H(t,\tau)$, Gaussian hypergeometric representation, and Erratum 1 counterexample. |
| [`PowerSpectral.lean`](Papers/arxiv_2412_12207/PowerSpectral.lean) | §5 | **Theorem 2** (explicit and recurrence formulas for $F^\alpha$), Remarks 1–2 (integer vanishing, explicit $F^0, F^1, F^2$, exponent-shift recurrence), and Erratum 3 counterexample. |
| [`FractionalOperators.lean`](Papers/arxiv_2412_12207/FractionalOperators.lean) | §§3, 6 | Time-inversion $\mathcal{M}$, power multiplication $\mathcal{A}_{f_\alpha}$, left/right Riemann–Liouville fractional integrals $\mathcal{J}_{0+}^\beta, \mathcal{J}_{T-}^\beta$, $L^2(\mathbb{T})$ boundedness, and fractional integration by parts. |
| [`SpectralCalculus.lean`](Papers/arxiv_2412_12207/SpectralCalculus.lean) | §§3, 6, 8, App. | General-basis Hilbert-space spectral calculus, Hilbert–Schmidt integral operators, Remark 3, **Propositions 4 and 6** (arbitrary orthonormal basis), and the Appendix formula for $\|R_H\|_{L^2(\mathbb{T}^2)}^2$. |
| [`OperatorSpectral.lean`](Papers/arxiv_2412_12207/OperatorSpectral.lean) | §6 | **Propositions 1–6** and Remarks 3–6 relative to the Legendre basis ($A^\alpha, M, P^{-\beta}, D^{-\beta}, P_s^{-\beta}, P_a^{-\beta}, S^H$), mutual-inverse products, conjugation $P^{-\beta} = M D^{-\beta} M$, and Erratum 4 counterexample. |
| [`SpectralFbm.lean`](Papers/arxiv_2412_12207/SpectralFbm.lean) | §§2, 3, 6 | Finite-horizon Wiener-integral fBm, **Theorem 1** ($\mathcal{B}^H = K^H \mathcal{V}$), stochastic Fubini identification, four-matrix Legendre factorization of $K^H$, Liouville fBm spectral representation, and non-vacuity check. |
| [`StableAlgorithms.lean`](Papers/arxiv_2412_12207/StableAlgorithms.lean) | §7 | Product factorizations of $l_{ik}$, guarded stable formulas and non-integer corollaries for $A_{ij}^\alpha, P_{ij}^{-\beta}, D_{ij}^{-\beta}$, tridiagonal $P^{-1}, D^{-1}, A^1$, four-term recurrence for $A^\alpha$, and Erratum 5 counterexamples. |
| [`Approximation.lean`](Papers/arxiv_2412_12207/Approximation.lean) | §8 | Strong and weak truncated spectral approximations $\tilde B_H, \hat B_H$, truncation non-commutativity, exact $L^2(\mathbb{T}^2)$ error decomposition $\varepsilon^2 = \varepsilon_1^2 + \varepsilon_2^2$, Cholesky factorization of $\bar S^H$, and non-vacuity check. |

## Key Paper Results

- **Section 2 (fBm Kernel & Covariance)**: `fbmCov_scale`, `fbmConstA_eq_trig`,
  `fbmKernelOp_eq_comp_of_lt_half`, `fbmKernelOp_eq_comp_of_gt_half`,
  `integral_fbmKernel_mul_eq_fbmCov`, `fbmKernel_eq_hypergeometric`,
  `fbmKernel_eq_hypergeometric_constB` (`FbmKernel.lean`, `FbmCovariance.lean`).
- **Section 3, Theorem 1**: `thm_fbmSpectralChar_hasSum`,
  `thm_fbmSpectralChar_eq_tsum`, `fbmSpectralCharL2_eq_processSpectralChar_ae`,
  `fbmKernelSpectralChar_eq_four_matrix_lt_half`, `fbmKernelSpectralChar_eq_four_matrix_gt_half`,
  `thm_liouvilleSpectralChar_hasSum` (`SpectralFbm.lean`).
- **Section 4 (Legendre Basis)**: `scaledLegendreBasis`, `scaledLegendre_three_term_recurrence`,
  `scaledLegendre_deriv_recurrence`, `scaledLegendre_integral_recurrence`, `scaledLegendre_reflect`
  (`LegendreBasis.lean`).
- **Section 5, Theorem 2 (Eqs. (29)–(30))**:
  `powerSpectralChar_eq_sum`, `powerSpectralChar_succ`, `powerSpectralChar_three_term_recurrence`,
  `powerSpectralChar_eq_pochhammer`, `powerSpectralChar_nat_eq_zero_of_lt`,
  `powerSpectralChar_add_nat` (`PowerSpectral.lean`).
- **Section 6, Propositions 1–6**: `mulPowerSpectralChar_eq_sum` (Prop. 1),
  `inversionSpectralChar_eq_kronecker` (Prop. 2), `fracIntLeftSpectralChar_eq_sum` (Prop. 3),
  `prop_fracIntRight_eq_transpose` / `fracIntRightSpectralChar_eq_transpose` (Prop. 4),
  `fracIntLeftSpectralChar_eq_symm_add_skew` / `fracIntRightSpectralChar_eq_symm_sub_skew` (Prop. 5),
  `prop_fbmCovSpectralChar` / `fbmCovSpectralChar_scaledLegendreBasis` (Prop. 6)
  (`SpectralCalculus.lean`, `OperatorSpectral.lean`).
- **Section 7 (Stable Algorithms)**: `legendreCoeffL_eq_prod_div_factorial_sq`,
  `mulPowerSpectralChar_safe_piecewise`, `fracIntLeftSpectralChar_safe_piecewise`,
  `fracIntLeftSpectralChar_one`, `mulPowerSpectralChar_four_term_recurrence`
  (`StableAlgorithms.lean`).
- **Section 8 & Appendix (Approximation & Exact Error)**: `fbmCov_l2_norm_sq` (`SpectralCalculus.lean`),
  `approxProcess_isGaussianProcess`, `approxProcess_covariance`, `trunc_error_closed_form`,
  `total_cov_error_sq_eq`, `total_cov_error_closed_form`, `exists_cholesky_truncFbmCovMatrix`,
  `exists_weak_approx_cholesky` (`Approximation.lean`).

## Source & Attribution

- **Title**: *Spectral Representation and Simulation of Fractional Brownian Motion*
- **Author(s)**: Konstantin A. Rybakov
- **Copyright**: Copyright © 2024 Konstantin A. Rybakov (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2412.12207 (`arXiv:2412.12207v2`); DOI: https://doi.org/10.3390/computation13010019; Computation 2025, 13(1), 19
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalization Notes

Source: Konstantin A. Rybakov, *Spectral Representation and Simulation of Fractional Brownian
Motion*, `arXiv:2412.12207v2` (*Computation* 2025, 13(1), 19,
DOI `10.3390/computation13010019`), compiled source
`Rybakov_arXiv_v2.tex`.

All items below are local statement discrepancies in compiled equations of `arXiv:2412.12207v2`
that do not affect the main theoretical results of the paper. Each item is accompanied by a
compiling counterexample theorem and a repaired theorem proved under standard Lean axioms.

---

### 1. Missing $1 / \Gamma(H + 1/2)$ factor in the hypergeometric kernel formula (Section 2)

- **Location**: `Rybakov_arXiv_v2.tex:131` (Section 2, `arXiv:2412.12207v2`).
- **Discrepancy**: The displayed formula
  $$k_H(t, \tau) = a_H (t - \tau)^{H - 1/2} \, {}_2F_1\!\left(\tfrac{1}{2} - H, H - \tfrac{1}{2}, H + \tfrac{1}{2}, 1 - \frac{t}{\tau}\right) 1(t - \tau)$$
  uses the constant $a_H$ defined on line 135 rather than $b_H = a_H / \Gamma(H + 1/2)$. Because
  the fractional integral normalization in the Molchan–Golosov kernel introduces a factor of
  $1 / \Gamma(H + 1/2)$, the printed formula is off by $\Gamma(H + 1/2)$ for every
  $H \in (0, 1) \setminus \{1/2\}$ (since $\Gamma(H + 1/2) \ne 1$ there).
- **Counterexample**: `Papers.arxiv_2412_12207.fbmKernel_hypergeometric_printed_false`
  (`Papers/arxiv-2412.12207/FbmCovariance.lean`), which shows that the printed identity cannot
  hold for all $H \in (0, 1)$ and $0 < \tau < t$ (evaluating at $t = 3/2$, $\tau = 1$
  for $H = 1/4$ and $H = 3/4$ forces $\Gamma(3/4) = \Gamma(5/4) = 1$, contradicting Euler's
  reflection formula).
- **Repair**: Dividing by $\Gamma(H + 1/2)$ (equivalently replacing $a_H$ by $b_H$) yields the
  exact identity for all $H \in (0, 1)$ and all $0 < \tau < t$ via the Pfaff analytic continuation
  `Real.ordinaryHypergeometricPfaff`, proved in
  `Papers.arxiv_2412_12207.fbmKernel_eq_hypergeometric` and
  `Papers.arxiv_2412_12207.fbmKernel_eq_hypergeometric_constB` (with the power-series corollary
  `Papers.arxiv_2412_12207.fbmKernel_eq_hypergeometric_series` on $0 < \tau < t < 2\tau$).

---

### 2. Inverted scaling factor $T/2$ instead of $2/T$ in the Legendre derivative recurrence (Section 4)

- **Location**: `Rybakov_arXiv_v2.tex:386` (Section 4, Eq. (24),
  `arXiv:2412.12207v2`).
- **Discrepancy**: The derivative recurrence for the orthonormal Legendre polynomials on $[0, T]$
  is printed as
  $$\frac{T}{2}\sqrt{2i + 1}\,\hat P(i, t) = \frac{1}{\sqrt{2i + 3}}\,\hat P'(i + 1, t) - \frac{1}{\sqrt{2i - 1}}\,\hat P'(i - 1, t).$$
  Under the affine change of variable $x = 2t / T - 1$, differentiation produces $dx / dt = 2 / T$,
  so the left-hand factor is $2 / T$ rather than $T / 2$. The subsequent integral recurrence
  Eq. (25) on line 391 already uses the correct factor $2\sqrt{2i + 1} / T$.
- **Counterexample**: `Papers.arxiv_2412_12207.scaledLegendre_deriv_recurrence_printed_false`
  (`Papers/arxiv-2412.12207/LegendreBasis.lean`), evaluated at $T = 4$, $i = 1$, $t = 4$
  (where the printed left-hand side equals $3$ while the right-hand side equals $3 / 4$).
- **Repair**: Proved with the corrected factor $2 / T$ in
  `Papers.arxiv_2412_12207.scaledLegendre_deriv_recurrence`.

---

### 3. Missing pole exclusion $(\alpha - i + 1)^{\overline{k}} \ne 0$ in the exponent-shift recurrence (Section 5)

- **Location**: `Rybakov_arXiv_v2.tex:515-520` (Section 5, Remark 2,
  Eq. (33), `arXiv:2412.12207v2`).
- **Discrepancy**: The $k$-step exponent-shift formula
  $$F_i^{\alpha + k} = \frac{T^k [(\alpha + 1)^{\overline{k}}]^2}{(\alpha - i + 1)^{\overline{k}} (\alpha + i + 2)^{\overline{k}}} F_i^\alpha$$
  is stated without excluding parameters where the rising factorial
  $(\alpha - i + 1)^{\overline{k}} = \prod_{m=1}^k (\alpha - i + m)$ vanishes. When $\alpha$ is a
  non-negative integer satisfying $i - k \le \alpha < i$, the denominator vanishes while
  $F_i^\alpha = 0$ and $F_i^{\alpha + k}$ can be nonzero.
- **Counterexample**: `Papers.arxiv_2412_12207.powerSpectralChar_shift_printed_false`
  (`Papers/arxiv-2412.12207/PowerSpectral.lean`), evaluated at $T = 1$, $\alpha = 0$, $i = 1$,
  $k = 1$ (where $F_1^1 = \sqrt{3} / 6 \ne 0$, while $F_1^0 = 0$ and the denominator vanishes).
- **Repair**: The pole-free multiplicative form
  $(\alpha - i + 1)^{\overline{k}} (\alpha + i + 2)^{\overline{k}} F_i^{\alpha + k} = T^k [(\alpha + 1)^{\overline{k}}]^2 F_i^\alpha$
  holds unconditionally (`Papers.arxiv_2412_12207.powerSpectralChar_shift_mul`); the rational
  form holds under $(\alpha - i + 1)^{\overline{k}} \ne 0$
  (`Papers.arxiv_2412_12207.powerSpectralChar_add_nat`), which is automatic whenever
  $\alpha \notin \mathbb{N}$ (`Papers.arxiv_2412_12207.powerSpectralChar_add_nat_of_not_int`).

---

### 4. Index typo $l_{jk}$ instead of $l_{ik}$ in the row expansion of $D_{i*}^{-\beta}$ (Section 6)

- **Location**: `Rybakov_arXiv_v2.tex:646` (Section 6, Remark 5,
  `arXiv:2412.12207v2`).
- **Discrepancy**: The row expansion for the right-sided fractional integration spectral matrix
  $D^{-\beta} = (P^{-\beta})^\top$ prints the shifted Legendre coefficient $l_{jk}$ inside the sum
  over $k = 0, \dots, i$:
  $$D_{i*}^{-\beta} = \frac{1}{\Gamma(\beta + 1)}\sqrt{\frac{2i + 1}{T}} \sum_{k=0}^i \frac{l_{jk}\,k!}{T^k (\beta + 1)^{\overline{k}}} [F^{\beta + k}]^\top.$$
  Transposing Proposition 3 (Eq. (36)) requires $l_{ik}$ rather than
  $l_{jk}$.
- **Counterexample**: `Papers.arxiv_2412_12207.fracIntRightSpectralChar_row_printed_false`
  (`Papers/arxiv-2412.12207/OperatorSpectral.lean`), evaluated at $T = 1$, $\beta = 1$, $i = 0$,
  $j = 1$ (where the true entry is $D_{0,1}^{-1} = \sqrt{3} / 6$, whereas replacing $l_{0,0} = 1$
  by $l_{1,0} = -1$ gives $-\sqrt{3} / 6$).
- **Repair**: Proved with $l_{ik}$ in
  `Papers.arxiv_2412_12207.fracIntRightSpectralChar_row_eq_sum`.

---

### 5. Missing pole exclusions in the stable product formulas for $A_{ij}^\alpha$ and $P_{ij}^{-\beta}$ (Section 7)

- **Location**: `Rybakov_arXiv_v2.tex:798-806` (Section 7, Eq. (43))
  and `Rybakov_arXiv_v2.tex:820-828` (Section 7, Eq. (44),
  `arXiv:2412.12207v2`).
- **Discrepancy**: Both computationally stable formulas are derived by substituting
  Eq. (33) into the column expansions of $A_{ij}^\alpha$ and
  $P_{ij}^{-\beta}$, and therefore inherit the unguarded denominator factors
  $\alpha - i + m$ and $\beta - i + m$ ($1 \le m \le k \le j$). When $\alpha \in \mathbb{N}$
  (respectively $\beta \in \mathbb{N}$) lies in $[i - j, i - 1]$, a denominator factor vanishes
  and $F_i^\alpha = 0$ (respectively $F_i^\beta = 0$) forces the printed right-hand side to $0$
  even when the matrix entry is nonzero.
- **Counterexamples**:
  - `Papers.arxiv_2412_12207.mulPowerSpectralChar_safe_printed_false`
    (`Papers/arxiv-2412.12207/StableAlgorithms.lean`), at $T = 1$, $\alpha = 0$, $i = 1$, $j = 1$
    (where $A_{1,1}^0 = 1$ while the printed right-hand side vanishes).
  - `Papers.arxiv_2412_12207.fracIntLeftSpectralChar_safe_printed_false`
    (`Papers/arxiv-2412.12207/StableAlgorithms.lean`), at $T = 1$, $\beta = 1$, $i = 2$, $j = 1$
    (where $P_{2,1}^{-1} = \sqrt{15} / 30 \ne 0$ while the printed right-hand side vanishes).
- **Repair**: Proved with explicit pole guards in
  `Papers.arxiv_2412_12207.mulPowerSpectralChar_eq_safe_sum`,
  `Papers.arxiv_2412_12207.mulPowerSpectralChar_safe_piecewise`,
  `Papers.arxiv_2412_12207.fracIntLeftSpectralChar_eq_safe_sum`,
  `Papers.arxiv_2412_12207.fracIntLeftSpectralChar_safe_piecewise`, and
  `Papers.arxiv_2412_12207.fracIntRightSpectralChar_eq_safe_sum`, together with unconditional
  non-integer corollaries `mulPowerSpectralChar_safe_piecewise_of_not_int` and
  `fracIntLeftSpectralChar_safe_piecewise_of_not_int` (which cover all non-Brownian fractional
  Hurst parameters $H \in (0, 1) \setminus \{1/2\}$).
