# Formalization of *The Jackson-Richmond 4CT Constant is EXACTLY 10/27* (`arXiv:2402.05938`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *The Jackson-Richmond 4CT Constant is EXACTLY 10/27*
- **Author(s)**: Shalosh B. Ekhad, Doron Zeilberger
- **Copyright**: Copyright © 2024 Shalosh B. Ekhad, Doron Zeilberger (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2402.05938 (`arXiv:2402.05938v1`, submitted Feb. 8, 2024); arXiv math.CO (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

This directory contains a formalization in Lean 4 (`v4.36.0`) of the compiled preprint
`main.tex` (`arXiv:2402.05938`).
All definitions and theorems are isolated in `namespace Papers.arxiv_2402_05938` and proved under
**standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero additional
axioms and zero `sorry`s.

**Scope & Notes:**
- Every compiled theorem, fact, lemma, first and second proof sketch, algebraic/ODE derivation,
  critique of `[JR]` Section 2.2, and Encore asymptotic/rational/decimal result in `main.tex` is
  formalized.
- At `main.tex:84`, the convergence domain $x \le 27/256$ omits the lower bound $-27/256 \le x$
  (counterexample $x = -1$); we formalize the sharp closed interval $|x| \le 27/256$ together with
  divergence for $|x| > 27/256$ (see [Formalization Notes](#formalization-notes)).
- External Maple output files linked via URL in `main.tex:111,147,168` (`Jackmond.txt`,
  `oJackmond1.txt`, `oJackmond1a.txt` listing closed formulas $A_r(n)$ for $5 \le r \le 18$) are
  outside the arXiv LaTeX archive; the universal finite-sum formula `jrRatio_eq_sum_range` in
  [`ExactRatios.lean`](Papers/arxiv_2402_05938/ExactRatios.lean) covers $A_r(n)$ for all $r \ge 1$ and $n \ge 1$, and
  `jrRatio_tendsto` in [`Encore.lean`](Papers/arxiv_2402_05938/Encore.lean) proves $B_r = r(5/27)^{r-1}$ for all $r \ge 1$.

## Module Map

| File | Contents |
| :--- | :--- |
| [`../arxiv-2402.05938.lean`](Papers/arxiv_2402_05938/) | Umbrella export re-exporting all submodules |
| [`Basic.lean`](Papers/arxiv_2402_05938/Basic.lean) | `jrCoeff`, `jrSeries`, `jrRatio`, constants `jrConst`/`jrCritArg`/`jrCritVal`, polynomials `jrAlgPoly`/`jrSqAlgPoly`, Lagrange–Bürmann parameterization `jrParamT` |
| [`AlgebraicEqAndSecondProof.lean`](Papers/arxiv_2402_05938/AlgebraicEqAndSecondProof.lean) | Quartic algebraic equations for $g(x)$ and $g(x)^2$, 3rd-order ODEs and `diffeqtorec` recurrences, and the second proof of `jrRatio 2 n` |
| [`ExactRatios.lean`](Papers/arxiv_2402_05938/ExactRatios.lean) | Universal finite-sum formula `jrRatio_eq_sum_range`, exact rational expressions $A_2(n), A_3(n), A_4(n)$, hypergeometric convolution recurrence (first proof), $0 \le A_2(n) < 1$, and $B_2, B_3, B_4$ |
| [`Encore.lean`](Papers/arxiv_2402_05938/Encore.lean) | Polynomial derivative identity `jrLagrangeBasePoly_weighted_sum`, general limit `jrRatio_tendsto` ($B_r = r(5/27)^{r-1}$ for $r \ge 1$), exact rational list and half-ulp decimal approximations for $2 \le r \le 11$ |
| [`ConvergenceAndCritique.lean`](Papers/arxiv_2402_05938/ConvergenceAndCritique.lean) | Convergence on $\|x\| \le 27/256$, divergence for $\|x\| > 27/256$ (and $x = -1$ erratum witness), radius $27/256$, evaluation $g(27/256) = 5/27$, and transcendence/$> 1$ critique of `[JR]` |
| [Formalization Notes](#formalization-notes) | Statement discrepancy at `main.tex:84` and compiling counterexample documentation |

## Key Formalized Results

- **Existence and exact value of the Jackson–Richmond constant (`main.tex:49-62`)**:
  `exists_pos_tendsto_jrRatio_two`, `jrRatio_two_tendsto`, `jrRatio_two_tendsto_rat`,
  `jrRatio_two_limit_eq` ($c = 10/27$).
- **Exact rational ratio and both proof sketches (`main.tex:66-78`)**: `jrRatio_two_eq` and
  `coeff_jrSeries_sq_div_coeff_eq` (via Lagrange–Bürmann and second-order recurrence
  `jrRatio_two_linear_rec`), and `coeff_jrSeries_sq_secondProof` / `jrRatio_two_secondProof` (via
  quartic algebraic equations `jrAlgPoly_jrSeries` / `jrSqAlgPoly_jrSeries_sq`, 3rd-order ODEs
  `jrOdePoly_jrSeries` / `jrSqOdePoly_jrSeries_sq`, and `diffeqtorec` uniqueness `eq_of_jrSqRec`).
- **Critique of `[JR]` Section 2.2 (`main.tex:81-104`)**: `radius_jrSeries`,
  `jrSeries_diverges_at_neg_one`, `jrAlgPoly_evalAt_of_abs_le`, `jrEval_crit` ($g(27/256) = 5/27$),
  `jrJR_B_transcendental`, `jrJR_c_transcendental`, `jrJR_c_ne_jrConst`, `jrJR_c_bounds`
  ($1.253754 < c_{\mathrm{JR}} < 1.253755$), `jrJR_c_gt_one`, `jrRatio_two_limit_le_one`, and
  `not_tendsto_jrRatio_two_jrJR_c`.
- **Encore (`main.tex:106-165`)**: `jrRatio_eq_sum_range`, `jrRatio_three_eq`, `jrRatio_four_eq`,
  `jrRatio_three_tendsto`, `jrRatio_four_tendsto`, `jrRatio_tendsto`,
  `jrEncoreLimit_list_two_to_eleven`, `jrEncoreLimit_decimal_forall₂`, and
  `jrEncoreDecimalTable_spec`.

## Formalization Notes

This document records statement discrepancies identified in the compiled LaTeX source
(`main.tex`, `arXiv:2402.05938`, submitted Feb. 8, 2024) during
formalization in Lean 4.

### 1. One-Sided Convergence Interval (`main.tex`, line 84)

- **Source statement**: In the section *Critique of section 2.2 of `[JR]`* (`main.tex:84`), the
  text characterizes the analytic convergence region of the formal power series
  $$g(x) = \sum_{n \ge 1} \frac{2(4n+1)!}{(n+1)!(3n+2)!}\,x^n$$
  as *"a convergent power series for $x \le \frac{27}{256}$"*.
- **Discrepancy**: As stated without a lower bound on $x$, the condition $x \le \frac{27}{256}$
  includes negative real numbers with $x < -\frac{27}{256}$, where the series diverges. Indeed,
  the ratio of consecutive coefficients satisfies
  $$\frac{a_{n+1}}{a_n} = \frac{4(4n+2)(4n+3)(4n+5)}{3(n+2)(3n+4)(3n+5)} \longrightarrow \frac{256}{27}
  \quad (n \to \infty),$$
  so the radius of convergence of $g(x)$ is $R = \frac{27}{256}$ (`radius_jrSeries`), and for
  every $|x| > \frac{27}{256}$ the general term $|a_n x^n|$ eventually increases and cannot tend
  to $0$.
- **Counterexample (`Papers.arxiv_2402_05938.jrSeries_diverges_at_neg_one`)**: Taking $x = -1$
  satisfies $-1 \le \frac{27}{256}$, yet both `¬ Summable (fun n ↦ (jrCoeff n : ℝ) * (-1 : ℝ) ^ n)`
  and `¬ (jrSeries ℝ).IsRestricted (-1)` hold in
  [`ConvergenceAndCritique.lean`](Papers/arxiv_2402_05938/ConvergenceAndCritique.lean).
- **Sharp repair**: Replace $x \le \frac{27}{256}$ by the closed interval $|x| \le \frac{27}{256}$.
  On $|x| \le \frac{27}{256}$, `jrCoeff_mul_crit_pow_le` yields the uniform bound
  $|a_n x^n| \le \frac{27}{64(n+1)^2}$, proving restrictedness (`isRestricted_jrSeries_of_abs_le`),
  absolute summability (`summable_norm_jrSeries_of_abs_le`), series evaluation (`hasSum_jrEval_of_abs_le`),
  and the algebraic identity `jrAlgPoly x (jrEval x) = 0` (`jrAlgPoly_evalAt_of_abs_le`).
