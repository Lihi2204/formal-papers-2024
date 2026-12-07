# Some Aspects of Higher Continued Fractions (`arXiv:2401.12859`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of Etan Basser, Nicholas Ovenhouse, and Anuj Sakarda, *"Some Aspects of Higher Continued Fractions"* (`arXiv:2401.12859`), proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Some Aspects of Higher Continued Fractions*
- **Author(s)**: Etan Basser, Nicholas Ovenhouse, and Anuj Sakarda
- **Copyright**: Copyright © 2024 Etan Basser, Nicholas Ovenhouse, and Anuj Sakarda (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2401.12859 (`arXiv:2401.12859v1`); arXiv math.NT (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Architecture

All declarations are isolated in `namespace Papers.arxiv_2401_12859` across the six modules under `Papers/arxiv_2401_12859/`:

- **`Papers/arxiv_2401_12859/Matrices.lean`**: multichoose identities (Hockey Stick, Pascal differences, negative-argument binomial formula, absorption identities), the $(m+1) \times (m+1)$ matrices $R_m, R_m^{-1}, L_m, W_m, \Lambda_m(a)$ ($a \in \mathbb{Z}$), finite products `prodLambdaMatrix` / `cfMatrixList`, normalized first columns `cfVecList` / `rList`, trailing-collapse invariance `[c, 1] ↔ [c + 1]`, and exponential convergence (`tendsto_rList_of_pos_digits`) of rational convergent ratios for any infinite stream of positive partial quotients (Theorem 1).
- **`Papers/arxiv_2401_12859/Defs.lean`**: global definition of the higher continued fraction maps `higherCF` ($r_{i,m} : \mathbb{R} \to \mathbb{R}$) and vectors `higherCFVec` ($\mathrm{CF}_m(x)$) on all of $\mathbb{R}$ (Definitions 1–2), evaluation on finite and infinite regular continued fractions, recursive $\Lambda_m(\lfloor x \rfloor)$-multiplication (`higherCFVec_rec`, `higherCF_rec`), integer-shift recurrences (`higherCF_add_one`, `higherCF_sub_one`), concrete Examples 1–6 and Remark 1 from Sections 1 and 4, and equivalence of the matrix extension and iterated backward-difference extension for $x < 1$ (Proposition 1).
- **`Papers/arxiv_2401_12859/Monotonicity.lean`**: multichoose $2 \times 2$ minor inequality (Lemma 1), ratio-reversing action of $\Lambda_m(a)$ on positive vectors (Lemma 2 and Corollary 1), consecutive ratio bounds in terms of $\lfloor x \rfloor$ (Lemma 3), multichoose bracketing (Corollary 2), consecutive ratio comparison when $\lfloor x \rfloor < \lfloor y \rfloor$ (Corollary 3), strict monotonicity of $r_{i,m}/r_{i-1,m}$ on $[1, \infty)$ (Lemma 4), and strict monotonicity of $r_{i,m}$ and $r_{m,m}/r_{i,m}$ on $[1, \infty)$ (Theorem 2).
- **`Papers/arxiv_2401_12859/Continuity.lean`**: convergence of partial quotients along convergent sequences at irrational and rational limits (Lemma 5), continuity of $r_{i,m}$ at integers (Lemma 6), on $[1, \infty)$ (Theorem 3), and globally on $\mathbb{R}$ (Corollary 4).
- **`Papers/arxiv_2401_12859/Inversion.lean`**: the reciprocal inversion identity $r_{i,m}(1/x) = r_{m-i,m}(x) / r_{m,m}(x)$ for $x \ge 1$ (Proposition 2) and its evaluation at $1/n$ (Example 7), and strict monotonicity and bijectivity of $r_{i,m}$ on $[0, \infty)$ (Theorem 4 and Section 1 remark).
- **`Papers/arxiv_2401_12859/Asymptotics.lean`**: asymptotic limit $\lim_{m \to \infty} r_{i,m}(x) = \multiset{\lceil x \rceil}{i}$ for $x > 0$ (Theorem 5), the generating polynomials `higherCFPoly` ($F_m(x, t) = \sum_{i=0}^m r_{i,m}(x) t^i \in \mathbb{R}[t]$, Definition 3), and pointwise convergence of $F_m(x, t)$ to $(1 - t)^{-N}$ on $(-1, 1)$ (Proposition 3).

## Source-to-Lean Correspondence

| Source item (`paper.tex`) | Lean declaration(s) |
|:--- |:--- |
| Section 1, $R_m, L_m, W_m, \Lambda_m(a)$ | `upperOnesMatrix`, `upperOnesInvMatrix`, `lowerOnesMatrix`, `antiDiagMatrix`, `lambdaMatrix`, `lambdaMatrix_nat_eq_pow_mul_antiDiag`, `lambdaMatrix_nat_eq_antiDiag_mul_pow` |
| Section 1, Definition 1 | `higherCF`, `higherCFVec`, `higherCF_finEvalList` |
| Section 1, Remark 1 | `higherCFVec_eq_smul_col_zero` |
| Section 1, Example 1 ($m = 1$) | `higherCF_m_one`, `higherCFVec_m_one` |
| Section 1, Example 2 ($x = 12/7$) | `ex_twelve_sevenths` |
| Section 1, Theorem 1 (cited from [MOSZ23]) & Definition 2 | `tendsto_rList_of_pos_digits`, `tendsto_higherCF_convergents`, `higherCF_infEvalInt` |
| Section 1, Example 3 (Fibonacci & golden ratio) | `ex_fibonacci_golden_ratio` |
| Section 1, Bijection on $[0, \infty)$ | `higherCF_bijOn_Ici_zero` |
| Section 2, Lemma 1 | `multichoose_cross_le`, `multichoose_cross_lt` |
| Section 2, Lemma 2 | `lambdaMatrix_mulVec_ratio_le`, `lambdaMatrix_mulVec_ratio_lt` |
| Section 2, Corollary 1 | `prodLambdaMatrix_mulVec_ratio`, `prodLambdaMatrix_mulVec_ratio_of_m_one`, `prodLambdaMatrix_nil_strict_counterexample` |
| Section 2, Lemma 3 | `higherCF_ratio_eq_of_nat`, `higherCF_ratio_lt_of_not_int`, `higherCF_ratio_bounds` |
| Section 2, Corollary 2 | `higherCF_div_bounds`, `higherCF_bounds` |
| Section 2, Corollary 3 | `higherCF_ratio_lt_of_floor_lt` |
| Section 2, Lemma 4 | `higherCF_ratio_strictMonoOn` |
| Section 2, Theorem 2 | `higherCF_strictMonoOn_Ici_one`, `higherCF_top_div_strictMonoOn_Ici_one` |
| Section 3, Lemma 5 | `tendsto_cfDigit_of_irrational`, `tendsto_cfDigit_of_rational` |
| Section 3, Lemma 6 | `continuousAt_higherCF_int`, `continuousAt_higherCF_nat` |
| Section 3, Theorem 3 | `continuousOn_higherCF_Ici_one` |
| Section 4, Extension to $\mathbb{R}$ & Examples 4–6 | `ex_lambdaMatrix_nonpos`, `higherCF_neg_nat`, `ex_neg_four_sevenths`, `higherCF_add_one`, `higherCF_sub_one` |
| Section 4, Proposition 1 | `backwardShift`, `higherCF_eq_backwardShift` |
| Section 4, Corollary 4 | `continuous_higherCF` |
| Section 4, Proposition 2 | `higherCF_inv`, `higherCF_inv_top` |
| Section 4, Example 7 ($x = 1/n$) | `higherCF_inv_nat`, `ex_inv_nat_m2`, `ex_inv_nat_m3` |
| Section 4, Theorem 4 | `higherCF_strictMonoOn_Ici_zero` |
| Section 5, Theorem 5 | `tendsto_higherCF_atTop` |
| Section 5, Definition 3 ($F_m(x, t)$) | `higherCFPoly`, `higherCFPoly_eval`, `higherCFPoly_coeff` |
| Section 5, Proposition 3 | `tendsto_higherCFPoly_eval`, `tendsto_higherCFPoly_eval_of_Ioc` |

## Formalization Notes

- **Corollary 1 strict-inequality guard (`prodLambdaMatrix_mulVec_ratio`)**: In the strict branch of Corollary 1, the formalization requires `l ≠ []` ($n \ge 1$) when $m \ge 2$ (and covers $m = 1$ unconditionally in `prodLambdaMatrix_mulVec_ratio_of_m_one`). For $n = 0$ (the empty product $M = I$) and any $m \ge 2$, assuming only $x_1 / x_2 > y_1 / y_2$ together with weak inequalities $x_i / x_{i+1} \ge y_i / y_{i+1}$ for $1 \le i \le m$ does not imply strictness for all $1 \le i \le m$, as formally verified in `prodLambdaMatrix_nil_strict_counterexample`. Requiring $n \ge 1$ ensures that Lemma 2 is applied at least once, yielding strictness for all $1 \le i \le m$ without affecting any downstream application in the paper.
- **Compiled numbering**: In the compiled paper, the convergence theorem cited from [MOSZ23] in Section 1 is numbered Theorem 1, so the main theorems of Sections 2–5 are Theorems 2, 3, 4, and 5, and the generating-function proposition in Section 5 is Proposition 3.
- **Additional proof details**: The formalization provides a self-contained proof of Theorem 1 (`tendsto_rList_of_pos_digits`), explicitly treats the integer-tail subcase $x' \in \mathbb{Z}_{\ge 2}$ in Lemma 3 (`higherCF_ratio_bounds`), and proves continuity at $a = 1$ in Lemma 6 (`continuousAt_higherCF_nat`, `continuousAt_higherCF_int`) via continuity at integers $\ge 2$ and the backward-shift identity (Proposition 1).
