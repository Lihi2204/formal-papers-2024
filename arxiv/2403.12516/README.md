# Relations Between Chebyshev, Fibonacci, and Lucas Polynomials via Trigonometric Sums

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Lejla Smajlović, Zenan Šabanac, and Lamija Šćeta, *Relations between Chebyshev, Fibonacci and Lucas polynomials via trigonometric sums* (`arXiv:2403.12516v1`).

## Formalization Notes

During formalization of Lejla Smajlović, Zenan Šabanac, and Lamija Šćeta, *Relations between Chebyshev, Fibonacci and Lucas polynomials via trigonometric sums* (`arXiv:2403.12516v1`), six minor sign, factor, parity, or index discrepancies were identified in the compiled preprint statements. Each discrepancy is shown not to hold as stated via counterexample on genuine mathematical carriers in `Papers/arxiv_2403_12516/Errata.lean` and paired with its amended theorem.

1. **Leading sign in Equations (2.12) and (2.13)**:
   - *Preprint statement*: For $n \ge 1$, the preprint writes $F_n(2x) = -(-i)^{n-1} U_{n-1}(ix)$, $P_n(x) = -(-i)^{n-1} U_{n-1}(ix)$, and $P_n = -(-i)^{n-1} U_{n-1}(i)$.
   - *Discrepancy*: At $n = 1$ and $x = 1$, $F_1(2) = 1$, whereas $-(-i)^0 U_0(i) = -1$ (`erratum_fib_chebyshev_sign_counterexample`).
   - *Amended statement*: Omitting the leading minus sign gives $F_n(2z) = (-i)^{n-1} U_{n-1}(iz)$, $P_n(z) = (-i)^{n-1} U_{n-1}(iz)$, and $P_n = (-i)^{n-1} U_{n-1}(i)$ for all $n \ge 1$ (`Polynomial.eval_fibonacciPoly_two_mul_complex`, `Polynomial.eval_pellPoly_complex`, `Polynomial.pell_complex_eq_chebyshev_U_I`).

2. **Phase exponent sign in Equation (3.1)**:
   - *Preprint statement*: For $\ell \in \{0, \dots, m - 1\}$, the right-hand side is written with prefactor $e^{2\pi i \beta \ell / m}$.
   - *Discrepancy*: For $m = 2$, $\ell = 1$, $\beta = 1/4$, and $s = 0$, the left-hand side is real (imaginary part $0$), whereas the stated right-hand side has imaginary part $\cos(\pi/4) + \sin(\pi/4) = \sqrt{2} \ne 0$ (`erratum_twisted_resolvent_phase_counterexample`). (All specializations in Section 4.1 set $\ell = 0$, where both prefactors equal $1$.)
   - *Amended statement*: Using $e^{-2\pi i \beta \ell / m}$ and requiring $T_m(s + 1) \ne \cos(2\pi\beta)$ yields the valid identity for all $0 \le \ell \le m$ (`Polynomial.Chebyshev.sum_twisted_circle_resolvent`).

3. **Missing factor $-2$ in Corollary 1.2**:
   - *Preprint statement*: For any positive integer $n$ and all $x \in \mathbb{R}$, the preprint states $T_n(x)(1 - T_n(2x^2 - 1)) = x(x^2 - 1) U_{n-1}(x) U_{n-1}(2x^2 - 1)$.
   - *Discrepancy*: At $n = 1$ and $x = 2$, the left-hand side equals $T_1(2)(1 - T_1(7)) = -12$, whereas the stated right-hand side equals $2(2^2 - 1) U_0(2) U_0(7) = 6$ (`erratum_chebyshev_corollary_factor_counterexample`).
   - *Amended statement*: Including the factor $-2$ gives $T_n(x)(1 - T_n(2x^2 - 1)) = -2x(x^2 - 1) U_{n-1}(x) U_{n-1}(2x^2 - 1)$ over every commutative ring (`chebyshev_functional_rel`, `chebyshev_functional_rel_real`).

4. **Parity condition in Proposition 5.5(iv)**:
   - *Preprint statement*: The first branch of Proposition 5.5(iv) states that $\mathrm{cFh}((3m - 6\ell - 2)/4) / \mathrm{sFh}(3m/4) = (\sqrt{5} F_{3m - 3\ell} + L_{3\ell}) / (\sqrt{5} F_{3m} - 2)$ for "$m$ not divisible by $4$, $\ell$ odd".
   - *Discrepancy*: When $m \equiv 2 \pmod 4$ and $\ell$ is odd (for instance $m = 6$, $\ell = 1$), the left-hand side equals $9/38 \in \mathbb{Q}$, whereas the stated right-hand side equals $(610\sqrt{5} + 4)/(2584\sqrt{5} - 2) \notin \mathbb{Q}$ (`erratum_prop2_iv_parity_counterexample`).
   - *Amended statement*: The stated right-hand side holds when $m$ is odd and $\ell$ is odd (`fib_hyperbolic_ratio_case4_odd_odd`), while for $m \equiv 2 \pmod 4$ and $\ell$ odd the ratio equals $(L_{3m - 3\ell} + L_{3\ell}) / (L_{3m} - 2)$ (`fib_hyperbolic_ratio_case4_two_mod_four_odd`), matching Equation (5.10) in the proof of Proposition 5.5.

5. **Numerator Fibonacci index in Proposition 5.5(i) and (iii)**:
   - *Preprint statement*: In Proposition 5.5(i) ($4 \mid m$, $\ell$ odd) and Proposition 5.5(iii) ($m \equiv 2 \pmod 4$, $\ell$ even), the numerator on the left-hand side is written as $F_{\frac{3m}{2} - 3\ell - 1}$.
   - *Discrepancy*: By Equation (2.16) ($\mathrm{cFh}(k) = F_{2k+1}$) applied at $k = (3m - 6\ell - 2)/4$, the odd Fibonacci index is $2k + 1 = \frac{3m}{2} - 3\ell$ rather than $\frac{3m}{2} - 3\ell - 1$. At $m = 4$, $\ell = 1$, $F_2 / F_6 = 1/8$, whereas the right-hand side $(L_9 + L_3)/(L_{12} - 2)$ equals $80/320 = 1/4$ (`erratum_prop2_i_iii_index_counterexample`).
   - *Amended statement*: Using $F_{\frac{3m}{2} - 3\ell}$ in the numerator yields the valid identities (`fib_hyperbolic_ratio_case1`, `fib_hyperbolic_ratio_case3`).

6. **Numerator Fibonacci index in Example 5.9**:
   - *Preprint statement*: For $N = L_{2k} + 2$ ($L_{2k}$ odd) and $\ell < (N + 1)/2$, the preprint writes $(F_{2Nk} + F_{2\ell k} - F_{2(N - 2\ell)k}) / ((L_{2Nk} + 2) F_{2k})$ on the left-hand side.
   - *Discrepancy*: Since $U_{2\ell - 1}(L_{2k}/2) = F_{4\ell k} / F_{2k}$ by Equation (2.8), the middle term has index $4\ell k$ rather than $2\ell k$ (as in Example 5.8, where $k = 2$ gives $F_{8\ell}$). At $k = 1$ and $\ell = 1$ ($N = 5$), the preprint's formula evaluates to $48/125$ whereas the right-hand side equals $50/125 = 2/5$ (`erratum_example_bejaia_index_counterexample`).
   - *Amended statement*: Replacing $F_{2\ell k}$ by $F_{4\ell k}$ gives the valid identity (`bejaia_lucas_two_mul_fibonacci_identity`).

### Domain and Convention Clarifications

- **Odd $N \ge 5$ condition in Corollary 5.7 (Equation (5.13))**: In `sum_sin_sq_div_sub_four_mul_sin_sq_eq_chebyshev` (and `sum_sin_sq_div_sub_four_mul_sin_sq_eq_bejaia` for Equation (5.12)), the formalization makes explicit the standing odd-$N$ assumption from Section 5.4 and requires $N \ge 5$ with $2\ell \le N$. At $N = 3$, both sides exhibit a $0/0$ singularity: the $n = 1$ summand denominator vanishes since $3 - 4\sin^2(\pi/3) = 0$, and the Chebyshev denominator vanishes since $2T_3(-1/2) - 2 = 0$. (At $N = 1$, there is no positive integer $\ell < (N + 1)/2$.)

## Source & Attribution

- **Title**: *Relations between Chebyshev, Fibonacci and Lucas polynomials via trigonometric sums*
- **Author(s)**: Lejla Smajlović, Zenan Šabanac, Lamija Šćeta
- **Copyright**: Copyright © 2024 Lejla Smajlović, Zenan Šabanac, Lamija Šćeta (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2403.12516 (`arXiv:2403.12516v1`); arXiv math.NT (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All definitions, propositions, theorems, corollaries, examples, and amended statement discrepancies from Sections 1–5 of `arXiv:2403.12516v1` are formalized unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

The formalization builds on `Mathlib` and the reusable number-theoretic modules `PaperLib.NumberTheory.FibonacciPolynomial.Basic`, `PaperLib.NumberTheory.FibonacciPolynomial.Lucas`, `PaperLib.NumberTheory.FibonacciPolynomial.ChebyshevRoots`, and `PaperLib.NumberTheory.FibonacciPolynomial.ChebyshevTrigSum`, which establish the algebraic properties of Fibonacci, Lucas, Pell, and Pell–Lucas polynomials, their formal derivatives, their complex roots and quadratic product factorizations, golden-ratio special evaluations of Chebyshev polynomials $T_n$ and $U_n$, and closed forms for twisted discrete-circle resolvent sums and hyperbolic cosine kernel sums. All paper-specific definitions and results live inside `namespace Papers.arxiv_2403_12516`.

## Module Overview

| Module | Paper Section(s) | Main Contents |
|:--- |:--- |:--- |
| `Papers/arxiv_2403_12516.lean` | Sections 1–5 | Top-level barrel module re-exporting all formalization modules. |
| `Papers/arxiv_2403_12516/Preliminaries.lean` | Sections 1, 2, 3.2, 4.2 | Companion Pell–Lucas numbers `companionPellLucas`, Fibonacci hyperbolic functions `sFh` and `cFh` (Equations (2.15)–(2.16)), Chebyshev evaluations at $-3/2$, cycle-resistance constant $C_N$ (Equation (1.5)), and Chair's two-point resistance formulas on $C_N(1, 2)$ (Equations (3.4), (3.5), and (4.5)). |
| `Papers/arxiv_2403_12516/MainTheorems.lean` | Sections 1, 4.1, 4.2 | Theorem 1.1 (Equations (1.3) and (1.4)) via logarithmic derivatives of quadratic product factorizations, intermediate sums (Equations (4.1)–(4.3)), Corollary 1.2 (functional Chebyshev relation), and Theorem 1.3 (Equation (1.6)). |
| `Papers/arxiv_2403_12516/FurtherIdentities.lean` | Sections 5.1–5.3 | Corollary 5.1 (Equations (5.1)–(5.3)), Corollary 5.3 (Equations (5.4)–(5.6)), Corollary 5.4 (Equations (5.7)–(5.9)), and Proposition 5.5 across all parity cases of $m$ and $\ell$. |
| `Papers/arxiv_2403_12516/BejaiaPisa.lean` | Section 5.4 | Bejaia numbers $\mathcal{B}_\ell(N)$, Pisa numbers $\mathcal{P}_\ell(N)$, odd-cycle resistance constant $D_N$, Chair's odd-cycle identity (Equation (5.12)), Corollary 5.7 (Equation (5.13)), Example 5.8 ($N = 9$), and Example 5.9 ($N = L_{2k} + 2$). |
| `Papers/arxiv_2403_12516/Errata.lean` | Sections 1–5 | Concrete counterexamples on genuine carriers refuting the six statement discrepancies documented in `## Formalization Notes`. |
