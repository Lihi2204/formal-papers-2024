# High-Order Contour Integral Methods for Strongly Continuous Semigroups (`arXiv:2408.07691`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Andrew Horning and Adam R. Gerlach, *"A family of high-order accurate contour integral methods for strongly continuous semigroups"* (`arXiv:2408.07691v2`).

## Overview

This formalization develops the complex Hille–Yosida–Feller–Miyadera–Phillips generation characterization, multi-pole rational regularizers $r(z) = \prod_{k=1}^m (s_k - z)^{-1}$ and differential operator inverses $r(A)^{-1} = \prod_{k=1}^m (s_k - A)$ on $D(A^m)$, regularized Bromwich contour representations for strongly continuous semigroups, uniform horizontal-strip $L^1$ bounds, explicit Banach-space trapezoidal quadrature discretization and truncation error bounds for both the second-order scheme $r(z) = (\delta + a - z)^{-2}$ and the arbitrary-order scheme $r(z) = (2\delta - z)^{-m}$ ($m \ge 2$), large-$N$ hypergeometric tail asymptotics, closed-form near-optimal quadrature parameter selection over a finite time horizon $(0, T]$, and *a posteriori* resolvent residual bounds.

All definitions and theorems are formalized under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) inside `namespace Papers.arxiv_2408_07691`.

## Module Map

- [`Papers/arxiv_2408_07691.lean`](Papers/arxiv_2408_07691/): Public umbrella module exporting all formalized declarations.
- [`Papers/arxiv_2408_07691/Generation.lean`](Papers/arxiv_2408_07691/Generation.lean): Complex Hille–Yosida generation theorem (`generation_iff_resolvent_bounds`, Section 2.1 Theorem 1), multi-pole rational regularizers (`poleRegularizer`, `polePolyInvOp`, Section 3.2 Eq. (11)), and resolvent-intertwining identities (`inv_sub_smul_resolvent_sub_apply`, `poleRegularizer_mul_resolvent_polePolyInvOp`).
- [`Papers/arxiv_2408_07691/BromwichCalculus.lean`](Papers/arxiv_2408_07691/BromwichCalculus.lean): Regularized Bromwich contour integrand and integral (`regBromwichIntegrand`, `regBromwichIntegral`, `regBromwichStripIntegrand`) and uniform horizontal-strip $L^1$ bounds (`strip_int_bound_of_width`, `uniform_int_bound`, Section 5.1 Lemma 1).
- [`Papers/arxiv_2408_07691/ContourVanishing.lean`](Papers/arxiv_2408_07691/ContourVanishing.lean): Cauchy contour-shift vanishing of symmetric vertical integrals of pole-prefix rational products (`tendsto_intervalIntegral_polePrefix_cexp`).
- [`Papers/arxiv_2408_07691/BromwichInversion.lean`](Papers/arxiv_2408_07691/BromwichInversion.lean): Regularized Bromwich inversion formula (`regBromwichIntegral_poleRegularizer_eq_realOperator`, Section 2.2 Eqs. (5)–(6), Section 3.2 Eq. (10), Section 5 Eq. (17)).
- [`Papers/arxiv_2408_07691/SimpleQuadrature.lean`](Papers/arxiv_2408_07691/SimpleQuadrature.lean): Second-order regularized trapezoidal scheme $r(z) = (\delta + a - z)^{-2}$ (`simpleTrapezoidalApprox`, `simpleInfiniteTrapSum`, Eqs. (7)–(8)) and explicit discretization/truncation error bounds (`simple_trap_rule_error`, Section 3.1 Theorem 2).
- [`Papers/arxiv_2408_07691/HighOrderQuadrature.lean`](Papers/arxiv_2408_07691/HighOrderQuadrature.lean): High-order scheme $r(z) = (2\delta - z)^{-m}$ (`highOrderTrapezoidalApprox`, Eq. (12)), explicit hypergeometric error bounds for all $m \ge 2$ (`high_order_trap_rule_error`, Section 3.3 Theorem 3), coincidence at $a = \delta, m = 2$ (`trap_rule_bounds_eq_at_order_two`), $\mathcal{O}(N^{-(m-1)})$ tail asymptotics (`asymptotic_truncation_bound`, Eq. (13)), near-optimal parameter selection (`chooseStepSize`, `chooseTruncationNodes`, `choose_parameters_uniform_error_le`, Eqs. (14)–(15)), and *a posteriori* residual bounds (`residual_error_bound`, `residual_error_bound_contraction`, Section 4 Eq. (16)).
- [`Papers/arxiv_2408_07691/Examples.lean`](Papers/arxiv_2408_07691/Examples.lean): Joint non-vacuity instantiation on the 2D skew-symmetric rotation semigroup (`rotationSemigroup2D`, `rotation_semigroup_satisfies_high_order_hypotheses`, Section 6 Example 3) and the $2 \times 2$ Jordan-block counterexample (`jordanSemigroup2D`, `residual_bound_unit_constant_counterexample`) supporting `## Formalization Notes`.
- `## Formalization Notes`: Mathematical notes on the missing growth constant $M \ge 1$ in Equation (16) for non-contractive semigroups and the strip/shift statement clarifications in Section 5.1 Lemma 1.

### Reusable Prerequisites in `PaperLib`

- `PaperLib.NumericalAnalysis.Approximation.BanachStripTrapezoidal`: Banach-space infinite strip trapezoidal quadrature bound and sharpness of the numerator constant `2` (Section 5.1 Theorem 4 / Appendix A Theorem 5).
- `PaperLib.Analysis.SpecialFunctions.Hypergeometric.NegativeHalfAsymptotics`: Analytic continuation `Real.pfaffHypergeometric` on $(-\infty, 0]$, definite and improper integrals of $(r^2 + v^2)^{-m/2}$, large-$R$ tail asymptotics, and the $m = 2$ $\arctan$ reduction (Appendix B).

## Scope Notes

- All mathematical definitions, lemmas, propositions, and theorems in Sections 2–5 and Appendices A–B are formalized.
- Theorem 3 (`high_order_trap_rule_error`) is proved for every integer order $m \ge 2$ (covering all even integers $m \ge 2$ as well as odd integers $m \ge 3$, as noted in Footnote 3 of the paper).
- Equations (14)–(15) (`chooseStepSize`, `chooseTruncationNodes`) are formalized verbatim with $1/\varepsilon$ as printed in the source, yielding individual discretization and truncation error bounds $\le M \varepsilon$ (and total error $\le 2 M \varepsilon$, or $\le \varepsilon$ when instantiated with tolerance $\varepsilon / (2 M)$).
- Empirical finite-difference grid convergence plots and numerical timings in Section 6 (Figures 1–6) are computational illustrations rather than mathematical theorems; the continuous 2D skew-symmetric rotation semigroup of Section 6 Example 3 is formalized in `Papers/arxiv_2408_07691/Examples.lean`.

## Formalization Notes

1. **Section 4, Equation (16) (lines 476–479 of `sn-article.tex`)**:
   - **Compiled statement**: Assuming $A$ generates a strongly continuous semigroup satisfying the growth bound $\|K(t)\| \le M e^{\omega t}$ with $\omega = 0$ (Theorem 1(a) and Section 2.1, line 229), for $\mathrm{Re}\,z_k = \delta > 0$, $\tilde u_k \in D(A)$, residual $r_k = (z_k - A)\tilde u_k - x$, and $u_k = R_A(z_k)x$, Equation (16) states:
     $$\|\tilde u_k - u_k\| \le \frac{\|r_k\|}{\delta}, \qquad \text{for} \qquad k = -N, \ldots, N.$$
   - **Note**: By Theorem 1(b) ($n = 1$), the resolvent bound on $\mathrm{Re}\,z_k = \delta > 0$ is $\|R_A(z_k)\| \le M / \delta$ rather than $1 / \delta$ whenever the semigroup growth constant satisfies $M > 1$. Thus Equation (16) omits the factor $M$: for contraction semigroups ($M = 1$, such as the Koopman semigroups in Section 6) the printed inequality $\|\tilde u_k - u_k\| \le \|r_k\| / \delta$ holds, whereas for general strongly continuous semigroups with $M > 1$ the inequality can fail by a factor up to $M$.
   - **Formal counterexample**: In [`Papers/arxiv_2408_07691/Examples.lean`](Papers/arxiv_2408_07691/Examples.lean) (`Papers.arxiv_2408_07691.residual_bound_unit_constant_counterexample`), we equip $X = \mathbb{C}^2$ with the $\ell^\infty$ norm and consider the $2 \times 2$ Jordan-block semigroup
     $$S(t) = e^{-t}\begin{pmatrix} 1 & 6t \\ 0 & 1 \end{pmatrix}, \qquad A = \begin{pmatrix} -1 & 6 \\ 0 & -1 \end{pmatrix},$$
     which satisfies $\|S(t)\|_\infty = e^{-t}(1 + 6t) \le 3$ for all $t \ge 0$ (so Theorem 1(a) holds with $M = 3 \ge 1$ and $\omega = 0$). Taking $\delta = 1 > 0$ ($z_0 = 1$), $x = (0, 1)$, and $\tilde u = (0, 0) \in D(A)$, the residual $r = (z_0 - A)\tilde u - x = (0, -1)$ has $\|r\|_\infty = 1$, whereas $u = R_A(1)x = (3/2, 1/2)$ gives
     $$\|\tilde u - u\|_\infty = \frac{3}{2} > 1 = \frac{\|r\|_\infty}{\delta}.$$
   - **Formalization**: In [`Papers/arxiv_2408_07691/HighOrderQuadrature.lean`](Papers/arxiv_2408_07691/HighOrderQuadrature.lean), `Papers.arxiv_2408_07691.residual_error_bound` proves the general bound $\|\tilde u_k - u_k\| \le \frac{M}{\delta}\|r_k\|$ for any $M \ge 1$, and `Papers.arxiv_2408_07691.residual_error_bound_contraction` records the contraction specialization ($M = 1$) matching Equation (16).

2. **Section 5.1, Lemma 1 (strip domain, shift range, uniform bound, and $t \ge 0$)**:
   - **Printed statement**: In `sn-article.tex`, Lemma 1 assumes that $r(z)$ is analytic in "the left half-plane $|\mathrm{Im}\,z| < 2\delta$" and writes the strip constant as
     $$C_f = \frac{2M}{\delta}\frac{e^{3\delta t/2}}{2\pi}\max_{|b-\delta|<\delta/2}\left[\int_{-\infty}^\infty |r(\delta - b + is)|\,ds\right]\|r(A)^{-1}x\|,$$
     leaving $t \ge 0$ implicit from Equation (17).
   - **Clarifications**: As the proof of Lemma 1 indicates, shifting the vertical contour $z = \delta + i(s + ib) = (\delta - b) + is$ across the strip $|\mathrm{Im}\,w| < \delta/2$ corresponds to the vertical strip $\delta/2 < \mathrm{Re}\,z < 3\delta/2$ (rather than the horizontal strip $|\mathrm{Im}\,z| < 2\delta$) and shift parameter $b \in (-\delta/2, \delta/2)$ (rather than $|b - \delta| < \delta/2$, which would move $\delta - b$ into $(-\delta/2, \delta/2)$ across the imaginary axis). Furthermore, over the open interval $b \in (-\delta/2, \delta/2)$, the $\max$ need not be attained (for $r(z) = (2\delta - z)^{-m}$ the supremum is approached at the boundary $\delta - b \downarrow \delta/2$), and $t \ge 0$ is needed for $e^{t(\delta - b)} \le e^{3\delta t/2}$.
   - **Formalization**: In [`Papers/arxiv_2408_07691/BromwichCalculus.lean`](Papers/arxiv_2408_07691/BromwichCalculus.lean), `Papers.arxiv_2408_07691.uniform_int_bound` formalizes Lemma 1 with these four repairs: analyticity of $r$ on $\delta/2 < \mathrm{Re}\,z < 3\delta/2$, shift parameter $b \in (-\delta/2, \delta/2)$, a uniform vertical $L^1$ bound $C_r$ replacing the open-interval $\max$, and explicit $0 \le t$, yielding the uniform strip $L^1$ bound $C_f = \frac{2M}{\delta}\frac{e^{3\delta t/2}}{2\pi} C_r \|y\|$.

## Source & Attribution

- **Title**: *A family of high-order accurate contour integral methods for strongly continuous semigroups*
- **Authors**: Andrew Horning, Adam R. Gerlach
- **Source**: [arXiv:2408.07691](https://arxiv.org/abs/2408.07691) (`arXiv:2408.07691v2`, `sn-article.tex`)
- **Copyright**: Copyright © 2024 Andrew Horning and Adam R. Gerlach
- **License**: Creative Commons Attribution 4.0 International ([CC BY 4.0](https://creativecommons.org/licenses/by/4.0/); legal code at <https://creativecommons.org/licenses/by/4.0/legalcode>), provided without warranties or representations of any kind (CC BY 4.0 §5).
- **Adaptation & Non-Endorsement Notice**: This Lean 4 formalization is an AI-generated adapted work translating and proving the mathematical statements of `arXiv:2408.07691v2`. No endorsement by the original authors is implied.
