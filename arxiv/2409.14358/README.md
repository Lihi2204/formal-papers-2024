# Convolutions of second order sequences: A direct approach (`arXiv:2409.14358v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

The following five discrepancies were identified in `main.tex` (`arXiv:2409.14358v1`). For each item, a machine-checked counterexample on the paper's genuine sequence carriers is verified in `Papers/arxiv_2409_14358/ErrataExamples.lean`, and the sharp amended statement is proved in `SecondOrderConvolutions.lean` or `HoradamConvolutions.lean`.

1. **Chebyshev index shift in Section 2 (`main.tex:320`)**:
   - **Printed formula**: $\sum_{k=0}^n t_{rk}(x) u_{r(n-k)}(x) = \frac{x(n+1)}{\lambda + \gamma} u_{rn}(x)$.
   - **Note**: Substituting $A = B = x/(\lambda + \gamma) = 1/2$, $z = \lambda^r$, and $w = \gamma^r$ into Corollary 3 yields $A z^k + B w^k = t_{rk}(x)$, $A z^{n-k} - B w^{n-k} = \frac{\lambda - \gamma}{2}\, u_{r(n-k)-1}(x)$, and $A^2 z^n - B^2 w^n = \frac{\lambda - \gamma}{4}\, u_{rn-1}(x)$ (since $u_{m-1}(x) = (\lambda^m - \gamma^m)/(\lambda - \gamma)$, whereas `main.tex:289` prints $u_m(x)$ in place of $u_{m-1}(x)$). Canceling $\frac{\lambda - \gamma}{2}$ yields the right-hand side factor $1/2 = x/(\lambda + \gamma)$, so the printed equation's discrepancy is the omitted `- 1` index shift on both $u_{r(n-k)}(x)$ and $u_{rn}(x)$.
   - **Counterexample**: At $r = 1$, $n = 0$, $x = 2$ ($\lambda + \gamma = 4$), the left-hand side is $t_0(2) u_0(2) = 1$, whereas the right-hand side is $\frac{2 \cdot 1}{4} u_0(2) = \frac{1}{2}$ (`erratum1_counterexample`).
   - **Formalization**: $2 \sum_{k=0}^n t_{rk}(x) u_{r(n-k)-1}(x) = (n + 1) u_{rn-1}(x)$ (`conv_chebT_chebU_sub_one`).

2. **Even-index Chebyshev index shift in Section 2 (`main.tex:390`)**:
   - **Printed formula**: $\sum_{k=0}^n t_{2rk}(x) u_{2r(n-k)}(x) = (n + 1) t_{rn}(x) u_{rn}(x)$.
   - **Note**: For the same reason as item 1, $A z^{2n-2k} - B w^{2n-2k}$ evaluates to $\frac{\lambda - \gamma}{2}\, u_{2r(n-k)-1}(x)$ (and $A z^n - B w^n$ to $\frac{\lambda - \gamma}{2}\, u_{rn-1}(x)$) rather than $u_{2r(n-k)}(x)$ and $u_{rn}(x)$, so both $u$-indices require a `- 1` shift.
   - **Counterexample**: At $r = 1$, $n = 1$, $x = 0$, the left-hand side is $t_0(0) u_2(0) + t_2(0) u_0(0) = 1 \cdot (-1) + (-1) \cdot 1 = -2$, whereas the right-hand side is $2 t_1(0) u_1(0) = 0$ (`erratum2_counterexample`).
   - **Formalization**: $\sum_{k=0}^n t_{2rk}(x) u_{2r(n-k)-1}(x) = (n + 1) t_{rn}(x) u_{rn-1}(x)$ (`conv_chebT_chebU_even_sub_one`).

3. **Typo in $\gamma(r)$ of Theorem 9 and its $r = 2, 3$ specializations (`main.tex:496, 505, 506`)**:
   - **Printed formula**: $\gamma(r) = 2 - ((-1)^r + (-1)^r) L_r Q_r + (-1)^r Q_{2r} + (-2)^r L_r^2$, together with $12 \sum_{k=0}^n F_{2k} P_{2n-2k} = P_{2n} - 2 F_{2n}$ (`main.tex:505`) and $106 \sum_{k=0}^n F_{3k} P_{3n-3k} = 10 P_{3n} - 25 F_{3n}$ (`main.tex:506`).
   - **Note**: In Theorem 10 with $q_X = q_Y = -1$, the last term of $\gamma(r)$ is $q_Y^r {V_X}_r^2 = (-1)^r L_r^2$, not $(-2)^r L_r^2$. Using $(-2)^r$ yields $\gamma(2) = 36$ (leading to $36/3 = 12$ in `main.tex:505` instead of $9/3 = 3$) and $\gamma(3) = -212$ (leading to $212/2 = 106$ in `main.tex:506` instead of $100/2 = 50$).
   - **Counterexamples**: At $r = 2, n = 2$, `main.tex:496` gives $72 \neq 18$ (`erratum3_gamma_counterexample`) and `main.tex:505` gives $24 \neq 6$ (`erratum3_r2_counterexample`); at $r = 3, n = 2$, `main.tex:506` gives $1060 \neq 500$ (`erratum3_r3_counterexample`).
   - **Formalization**: Replace $(-2)^r L_r^2$ by $(-1)^r L_r^2$ (`thm_fib_pell`), with $3 \sum_{k=0}^n F_{2k} P_{2n-2k} = P_{2n} - 2 F_{2n}$ (`conv_fib_pell_r2`) and $50 \sum_{k=0}^n F_{3k} P_{3n-3k} = 10 P_{3n} - 25 F_{3n}$ (`conv_fib_pell_r3`).

4. **Typo in Theorem 11 (`main.tex:544`) and its $r = 1, 2, 3$ specializations (`main.tex:555–557`)**:
   - **Printed formula**: The second term on the right-hand side of `main.tex:544` reads $-P_{r(n+1)}(((-1)^r - Q_r j_r + j_{2r}) J_{2r} + Q_r J_{2r} - J_{3r})$, and its examples (`main.tex:555–557`) give $2 \sum_{k=0}^n P_k J_{n-k} = 2 J_n - J_{n+1} - P_n - P_{n+1}$, $28 \sum_{k=0}^n P_{2k} J_{2n-2k} = P_{2n} + 51 P_{2n+2} - 6 J_{2n+2} - 8 J_{2n}$, and $686 \sum_{k=0}^n P_{3k} J_{3n-3k} = 21 P_{3n} - 591 P_{3n+3} - 35 J_{3n+3} - 280 J_{3n}$.
   - **Note**: In Theorem 10 (`main.tex:528`), the factor multiplying $(q_X^r - {V_X}_r {V_Y}_r + {V_Y}_{2r})$ is ${U_Y}_r = J_r$, not ${U_Y}_{2r} = J_{2r}$. Additionally, `main.tex:555` omits the minus sign on the left-hand side (`-2` vs `2`) and flips the sign of $J_{n+1}$, while `main.tex:556` and `main.tex:557` propagate the $J_{2r}$-vs-$J_r$ error into the coefficients of $P_{2n+2}$ (`51` vs `3`) and $P_{3n+3}$ (`-591` vs `+21`).
   - **Counterexamples**: Verified at $r = 2, n = 0$ (`erratum4_thm_counterexample`, `erratum4_r2_counterexample`), $r = 1, n = 0$ (`erratum4_r1_counterexample`), and $r = 3, n = 0$ (`erratum4_r3_counterexample`).
   - **Formalization**: Replace $((-1)^r - Q_r j_r + j_{2r}) J_{2r}$ by $((-1)^r - Q_r j_r + j_{2r}) J_r$ (`thm_pell_jacobsthal`), with $-2 \sum_{k=0}^n P_k J_{n-k} = 2 J_n + J_{n+1} - P_n - P_{n+1}$ (`conv_pell_jacobsthal_r1`), $28 \sum_{k=0}^n P_{2k} J_{2n-2k} = P_{2n} + 3 P_{2n+2} - 6 J_{2n+2} - 8 J_{2n}$ (`conv_pell_jacobsthal_r2`), and $686 \sum_{k=0}^n P_{3k} J_{3n-3k} = 21 P_{3n} + 21 P_{3n+3} - 35 J_{3n+3} - 280 J_{3n}$ (`conv_pell_jacobsthal_r3`).

5. **Missing `+` operator in Theorem 13 (`main.tex:588`) and its $r = 3$ specialization (`main.tex:601`)**:
   - **Printed formula**: Line `main.tex:588` prints $+(-2)^r j_{rn}(2((-2)^r - j_r L_r + L_{2r}) j_r L_r - L_{2r})$ (omitting `+` before $j_r L_r$), and `main.tex:601` prints $140 \sum_{k=0}^n L_{3k} j_{3n-3k} = 35 L_{3n} + L_{3n+3} + 42 j_{3n+3} - 176 j_{3n}$.
   - **Note**: Theorem 12 (`main.tex:572`) requires $+(-2)^r j_{rn}(2((-2)^r - j_r L_r + L_{2r}) + j_r L_r - L_{2r})$. At $r = 3$, $\gamma(3) = 124$ (not $140$), and the identity simplifies to $124 \sum_{k=0}^n L_{3k} j_{3n-3k} = -35 L_{3n} - L_{3n+3} + 22 j_{3n+3} + 208 j_{3n}$.
   - **Counterexamples**: Verified at $r = 1, n = 0$ (`erratum5_thm_counterexample`, $12 \neq -2$) and $r = 3, n = 0$ (`erratum5_r3_counterexample`, $560 \neq 16$).
   - **Formalization**: Restore the missing `+` sign (`thm_lucas_jacobsthalLucas`) and the $r = 3$ coefficients (`conv_lucas_jacobsthalLucas_r3`).

## Source & Attribution

- **Title**: *Convolutions of second order sequences: A direct approach*
- **Author(s)**: Kunle Adegoke, Segun Olofin Akerele, Robert Frontczak
- **Copyright**: Copyright © 2024 Kunle Adegoke, Segun Olofin Akerele, Robert Frontczak (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2409.14358 (`arXiv:2409.14358v1`); arXiv math.GM (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This formalization covers all definitions, theorems, corollaries, and specialized sequence/polynomial examples of **Adegoke, Akerele, and Frontczak**, *"Convolutions of second order sequences: A direct approach"* (`arXiv:2409.14358v1`, `main.tex`), inside `namespace Papers.arxiv_2409_14358` under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`).

All sequence and polynomial identities are formalized directly over arbitrary fields `K` (with `[NeZero (2 : K)]` and nonzero second characteristic coefficient `q ≠ 0` where required) on canonical shared carriers:
- Two-sided Lucas sequences `LinearRecurrence.lucasUZ`, `LinearRecurrence.lucasVZ`, and one-sided Horadam sequences `LinearRecurrence.horadam` (`PaperLib.Algebra.LinearRecurrence.TwoSidedLucas`, `PaperLib.Algebra.LinearRecurrence.Horadam`).
- Chebyshev polynomials `Polynomial.Chebyshev.T` and `Polynomial.Chebyshev.U` (`Mathlib.RingTheory.Polynomial.Chebyshev`).
- Bernoulli polynomials `Polynomial.bernoulli` (`Mathlib.NumberTheory.BernoulliPolynomials`).

Five typographical or indexing discrepancies in the compiled source TeX (`main.tex:320`, `main.tex:390`, `main.tex:496/505/506`, `main.tex:544/555–557`, `main.tex:588/601`) are amended in the main formalization modules and accompanied by machine-checked counterexamples in `ErrataExamples.lean` (see `## Formalization Notes`).

## Module Map

- `Papers/arxiv_2409_14358.lean`: Top-level umbrella importing all five modules below.
- `Papers/arxiv_2409_14358/Basic.lean`: Core geometric progression convolutions (Theorems 1–2, Corollaries 3–6), two-sided Horadam sequences `horadamZ`, named sequences (`fibZ`, `lucasZ`, `jacobsthalZ`, `jacobsthalLucasZ`, `pellZ`, `pellLucasZ`, `balancingZ`, `lucasBalancingZ`), and Chebyshev evaluation bridges (`chebT`, `chebU`).
- `Papers/arxiv_2409_14358/SecondOrderConvolutions.lean`: Section 1 classical background convolutions (`main.tex:105–124`) and all Section 2 specialized Lucas, Fibonacci, Pell, Jacobsthal, balancing, and Chebyshev convolutions (`main.tex:229–417`), including the repaired Chebyshev identities from Corollaries 3 and 5.
- `Papers/arxiv_2409_14358/HoradamConvolutions.lean`: Section 3 general Horadam and Lucas convolution identities (Theorems 7–13, `main.tex:420–604`) and all `r = 1, 2, 3` examples, including the adjusted formulations of Theorems 9, 11, and 13.
- `Papers/arxiv_2409_14358/SymmetricWeights.lean`: Section 4 Carlitz-type symmetric-weight convolution identities (Theorem 14, `main.tex:605–773`) and all ten weight specializations (constant, linear/quadratic polynomial, quadratic Lucas/Chebyshev, binomial, squared binomial, bisected/trisected binomial, and Bernoulli polynomial weights via Agoh's identity).
- `Papers/arxiv_2409_14358/ErrataExamples.lean`: Concrete counterexamples over `ℚ` falsifying each of the five unedited source equations.

## Main Declarations

| Paper Reference (`arXiv:2409.14358v1`) | Lean Declaration (`Papers.arxiv_2409_14358`) | Module |
| --- | --- | --- |
| Theorem 1 (`main.tex:194–203`) | `thm_n3pubdo` | `Basic` |
| Theorem 2 (`main.tex:216–224`) | `thm_qn6huxt_ring`, `thm_qn6huxt` | `Basic` |
| Corollary 3 (`main.tex:293–298`) | `corr_y` | `Basic` |
| Corollary 4 (`main.tex:327–333`) | `cor_ytalcuq_ring`, `cor_ytalcuq` | `Basic` |
| Corollaries 5–6 (`main.tex:369–375`, `394–400`) | `cor_even_alt`, `cor_even_sym_ring`, `cor_even_sym` | `Basic` |
| Section 1 convolutions (`main.tex:105–124`) | `conv_fib_fib`, `conv_lucas_lucas`, `conv_lucas_fib`, `conv_jacobsthal_fib`, `conv_pell_fib`, `conv_lucas_jacobsthal`, `conv_fib2_balancing2` | `SecondOrderConvolutions` |
| Section 2 Theorem 2 examples (`main.tex:232–278`) | `conv_pell_pellLucas`, `conv_jacobsthal_jacobsthalLucas`, `conv_balancing_lucasBalancing`, `conv_chebT_chebU` | `SecondOrderConvolutions` |
| Section 2 Corollary 3 examples (`main.tex:306–320`) | `conv_lucasZ_fibZ`, `conv_lucasUZ_lucasVZ`, `conv_chebT_chebU_sub_one` (repaired) | `SecondOrderConvolutions` |
| Section 2 Corollary 4 self-convolutions (`main.tex:341–362`) | `self_conv_fibZ`, `self_conv_lucasZ`, `self_conv_lucasUZ`, `self_conv_lucasVZ`, `self_conv_chebT`, `self_conv_chebU` | `SecondOrderConvolutions` |
| Section 2 Corollaries 5–6 even convolutions (`main.tex:383–415`) | `conv_lucasUZ_lucasVZ_even`, `conv_chebT_chebU_even_sub_one` (repaired), `conv_lucasVZ_even`, `conv_chebT_even` | `SecondOrderConvolutions` |
| Theorem 7 (`main.tex:422–437`) | `gammaHoradam`, `thm_rtf6ne1` | `HoradamConvolutions` |
| Theorem 8 & examples (`main.tex:450–480`) | `thm_lwh48n4`, `conv_lucas_jacobsthal_r1`, `conv_lucas_jacobsthal_r2`, `conv_lucas_jacobsthal_r3` | `HoradamConvolutions` |
| Theorem 9 & examples (`main.tex:486–507`, repaired) | `thm_fib_pell`, `conv_fib_pell_r1`, `conv_fib_pell_r2`, `conv_fib_pell_r3` | `HoradamConvolutions` |
| Theorem 10 (`main.tex:521–537`) | `cor_4tzg84a` | `HoradamConvolutions` |
| Theorem 11 & examples (`main.tex:542–558`, repaired) | `thm_pell_jacobsthal`, `conv_pell_jacobsthal_r1`, `conv_pell_jacobsthal_r2`, `conv_pell_jacobsthal_r3` | `HoradamConvolutions` |
| Theorem 12 (`main.tex:565–580`) | `thm_lucasV_conv` | `HoradamConvolutions` |
| Theorem 13 & examples (`main.tex:585–602`, repaired) | `thm_lucas_jacobsthalLucas`, `conv_lucas_jacobsthalLucas_r1`, `conv_lucas_jacobsthalLucas_r2`, `conv_lucas_jacobsthalLucas_r3` | `HoradamConvolutions` |
| Theorem 14 (`main.tex:610–620`) | `thm_carlitz_lucas`, `thm_carlitz_cheb` | `SymmetricWeights` |
| Section 4 Examples 1–10 (`main.tex:638–772`) | `carlitz_cheb_one`, `carlitz_lucas_poly1`, `carlitz_cheb_poly1`, `carlitz_lucas_poly2`, `carlitz_cheb_poly2`, `carlitz_lucas_UU`, `carlitz_lucas_VV`, `carlitz_cheb_TT`, `carlitz_cheb_UU`, `carlitz_lucas_choose`, `carlitz_cheb_choose`, `carlitz_lucas_choose_sq`, `carlitz_cheb_choose_sq`, `carlitz_lucas_choose_2n`, `carlitz_cheb_choose_2n`, `carlitz_lucas_choose_3n`, `carlitz_cheb_choose_3n`, `agoh_bernoulli_conv`, `carlitz_lucas_bernoulli`, `carlitz_cheb_bernoulli` | `SymmetricWeights` |
