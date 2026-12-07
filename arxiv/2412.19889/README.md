# Formalization of `arXiv:2412.19889v1` — Cauchy-Type Identities Through Collocation Matrices

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of every compiled definition, theorem, remark, and example in Pablo Diaz and Esmeralda Mainar, *"Cauchy-type identities through collocation matrices"* (`arXiv:2412.19889v1`, `main.tex`). All formalized claims, sharp source repairs, counterexamples (under standard Lean axioms), and joint non-vacuity witnesses are proved without `sorry` under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero extra or external axioms.

## Source & Attribution

- **Title**: *Cauchy-type identities through collocation matrices*
- **Author(s)**: Pablo Diaz, Esmeralda Mainar
- **Copyright**: Copyright © 2024 Pablo Diaz, Esmeralda Mainar (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2412.19889 (`arXiv:2412.19889v1`); arXiv math.CO (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` file are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Overview

The paper develops a unified analytic framework deriving Cauchy-type Schur-polynomial expansions from determinant expansions of collocation matrices $M_G(X) = \big(g(a_j x_i)\big)_{1 \le i,j \le n}$. This formalization covers 100% of the compiled paper:

- **Theorem 1 (Equation (1))**: proved under the repaired Maclaurin power-series / analyticity assumption (`cauchyTypeIdentity_of_hasFPowerSeriesOnBall`, `cauchyTypeIdentity_of_analyticOn`, `cauchyTypeIdentity_of_real_interval`), preserving every step (1)–(6) of the paper's proof.
- **Remarks (Section 2, `main.tex:167–176`)**: row/column permutation invariance and $a \leftrightarrow x$ exchange symmetry (`collocation_lhs_term_perm_*`, `collocation_rhs_perm_*`, `collocation_lhs_term_swap`, `collocation_rhs_swap`).
- **Even and odd partition classes (`main.tex:241–246`)**: `evenPartitions`, `oddPartitions`, and the parity reductions `cauchyTypeIdentity_of_even`, `cauchyTypeIdentity_of_odd`.
- **Algebraic Examples 1–5**: $n = 1$ Maclaurin expansion, classical Cauchy identity (Equation (2)) and repaired Cauchy determinant, bounded polynomial sums with sharp $m + 1 < n$ and $b_0 = 1$ conditions, single-partition $n$-monomial identity (Equation (4)), even Cauchy identity for $(1 - x^2)^{-1}$ (Equations (5) and (6)), and alternating even Cauchy identity for $(1 + x^2)^{-1}$ (Equation (7), proved both from Theorem 1 and from Example 4 via $a \mapsto ia$).
- **Transcendental Examples 6–8**: `exp` (general normed fields, `ℝ`, `ℂ`), `sinh`, repaired `sin`, and repaired `log (1 - x)`.
- **Source Adjustments & Joint Non-Vacuity**: seven minor source discrepancies in `main.tex` are formally witnessed under standard Lean axioms and sharply repaired in `Errata.lean` (see [Formalization Notes](#formalization-notes) below), alongside joint non-vacuity witnesses `nonvacuity_n2` and `nonvacuity_n3`.

## Module Structure

- [`Defs.lean`](Papers/arxiv_2412_19889/Defs.lean) — `collocationMatrix`, `vandermondeDet`, `collocationCoeff`, `hookFactorial`, `evenPartitions`, `oddPartitions`, Schur/bialternant evaluation APIs, `injectiveTupleEquiv`, `partitionBetaEquiv`, and Maclaurin/parity derivative lemmas.
- [`MainTheorem.lean`](Papers/arxiv_2412_19889/MainTheorem.lean) — Theorem 1 (determinant, restricted, full, `AnalyticOn`, and real-interval variants), remark symmetries, and general even/odd parity reductions.
- [`AlgebraicExamples.lean`](Papers/arxiv_2412_19889/AlgebraicExamples.lean) — Examples 1–5 (including sharp repairs for Cauchy determinant signs, polynomial degree threshold, and polynomial truncation, plus `(1 + x^2)⁻¹` sign exponent).
- [`TranscendentalExamples.lean`](Papers/arxiv_2412_19889/TranscendentalExamples.lean) — Examples 6–8 (`exp`, `sinh`, repaired `sin`, repaired `log (1 - x)`).
- [`Errata.lean`](Papers/arxiv_2412_19889/Errata.lean) — formal counterexamples for all seven source discrepancies and joint non-vacuity witnesses at $n = 2$ and $n = 3$.

## Correspondence with `main.tex`

| Paper item (`main.tex`) | Lean declaration(s) | Notes |
| :--- | :--- | :--- |
| Collocation matrix $M_G(X)$, $\|V_x\|$, $G_\lambda$, $C_\lambda$ (`main.tex:103–114`) | `collocationMatrix`, `vandermondeDet`, `collocationCoeff`, `hookFactorial` | `Defs.lean` |
| Proof steps (1)–(6) (`main.tex:117–164`) | `injectiveTupleEquiv`, `partitionBetaEquiv`, `diagramSchurPoly_eval_mul_vandermondeDet` | `Defs.lean`, `MainTheorem.lean` |
| Theorem 1 / Equation (1) (`main.tex:102–165`) | `cauchyTypeIdentity_det_of_hasFPowerSeriesOnBall`, `cauchyTypeIdentity_of_hasFPowerSeriesOnBall`, `cauchyTypeIdentity_of_analyticOn`, `cauchyTypeIdentity_of_real_interval` | Analyticity repair for `main.tex:102` (`Errata.lean` `erratum_1_smooth_not_sufficient`) |
| Remarks: permutation & exchange symmetry (`main.tex:167–176`) | `collocation_lhs_term_perm_{left,right}`, `collocation_rhs_perm_{left,right}`, `collocation_lhs_term_swap`, `collocation_rhs_swap` | `MainTheorem.lean` |
| Example 1: $n = 1$ Maclaurin series (`main.tex:179–185`) | `oneRowDiagram`, `oneRowDiagramEquiv`, `example1_maclaurin` | `AlgebraicExamples.lean` |
| Example 2: Cauchy identity, Equation (2) (`main.tex:186–200`) | `collocationCoeff_inv_one_sub`, `det_cauchySubMatrix_eq_vandermonde`, `det_collocationMatrix_inv_one_sub_div`, `example2_cauchyIdentity` | Sign repair `(-1)^(n*(n-1)/2)` at `main.tex:198` (`erratum_2_cauchy_det_sign`) |
| Example 3: polynomials & truncations (`main.tex:203–226`) | `boundedDiagrams`, `example3_polynomial_identity`, `example3_deg_add_one_lt_vanish`, `example3_truncated_cauchy` | Sharp `m + 1 < n` (`main.tex:223`, `erratum_3_poly_degree_lt_n`) and `b_0 = 1` (`main.tex:225`, `erratum_4_poly_b0_omitted`) |
| Example 3: Equation (4) (`main.tex:227–240`) | `example3_onepart_collocationCoeff`, `example3_onepart_of_mainTheorem`, `example3_onepart_direct` | Both Theorem 1 and direct bialternant proofs (Equation (3) is the unlabeled $G_\lambda$ formula in Example 3) |
| Even/odd parity classes $P_{n,\text{even}}$, $P_{n,\text{odd}}$ (`main.tex:241–246`) | `evenPartitions`, `oddPartitions`, `cauchyTypeIdentity_of_even`, `cauchyTypeIdentity_of_odd` | `Defs.lean`, `MainTheorem.lean` |
| Example 4: $(1 - x^2)^{-1}$, Equations (5) and (6) (`main.tex:247–267`) | `collocationCoeff_inv_one_sub_sq`, `vandermondeDet_sq`, `example4_even_cauchyIdentity` | `AlgebraicExamples.lean` |
| Example 5: $(1 + x^2)^{-1}$, Equation (7) (`main.tex:270–286`) | `example5_collocationCoeff`, `example5_cauchyIdentity`, `example5_cauchyIdentity_complex_of_example4` | $G_\lambda$ sign repair at `main.tex:279` (`erratum_5_*`); Equation (7) valid as stated |
| Example 6: `exp` and `sinh` (`main.tex:289–315`) | `collocationCoeff_{normedSpace_exp,exp,complex_exp,sinh}`, `example6_{normedSpace_exp,exp,complex_exp,sinh}_identity` | `TranscendentalExamples.lean` |
| Example 7: `sin` (`main.tex:317–332`) | `collocationCoeff_sin_of_mem`, `collocationCoeff_sin`, `example7_sin_identity` | Sign exponent `(2\|λ\| + n(n-3))/4` repair at `main.tex:325, 329` (`erratum_6_*`) |
| Example 8: `log (1 - x)` (`main.tex:335–347`) | `collocationCoeff_log_one_sub_of_colLen_{lt,eq}`, `example8_log_identity`, `example8_log_identity_of_real_interval` | Support `colLen 0 = n`, sign `(-1)^n`, and beta-number product repair at `main.tex:342–343` (`erratum_7_*`) |
| Joint non-vacuity ($n = 2, 3$) | `nonvacuity_n2`, `nonvacuity_n3` | `Errata.lean` |

## Formalization Notes

Seven localized mathematical discrepancies were observed in `main.tex` (`arXiv:2412.19889v1`), each admitting a direct local repair: every literal discrepancy has a formal counterexample proved under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) in `Papers/arxiv_2412_19889/Errata.lean`, together with its sharp repaired statement and all downstream consequences proved in `MainTheorem.lean`, `AlgebraicExamples.lean`, and `TranscendentalExamples.lean`.

| # | Source location (`main.tex`, `arXiv:2412.19889v1`) | Adjustment needed | Counterexample (`Errata.lean`) | Repaired Lean theorem(s) |
| :--- | :--- | :--- | :--- | :--- |
| 1 | Section 2, Theorem 1 (`main.tex:102`, `main.tex:117`) | Requires analyticity (`HasFPowerSeriesOnBall` / `AnalyticOn` matching Maclaurin radius) rather than $g \in C^\infty$ alone | `Papers.arxiv_2412_19889.erratum_1_smooth_not_sufficient` | `cauchyTypeIdentity_of_hasFPowerSeriesOnBall`, `cauchyTypeIdentity_of_analyticOn`, `cauchyTypeIdentity_of_real_interval` |
| 2 | Section 2, Example 2 (`main.tex:198`) | Cauchy determinant identity requires $(-1)^{n(n-1)/2}$ under the descending $\|V_x\|$ convention | `Papers.arxiv_2412_19889.erratum_2_cauchy_det_sign` | `det_cauchySubMatrix_eq_vandermonde`, `det_collocationMatrix_inv_one_sub_div` |
| 3 | Section 2, Example 3 (`main.tex:223`) | Vanishing holds for $m + 1 < n$ rather than $m < n$ | `Papers.arxiv_2412_19889.erratum_3_poly_degree_lt_n` | `example3_collocationMatrix_det_eq_zero_of_deg_add_one_lt`, `example3_deg_add_one_lt_vanish` |
| 4 | Section 2, Example 3 (`main.tex:225`) | Truncated Cauchy identity requires $b_0 = 1$ in addition to $b_1 = \dots = b_m = 1$ | `Papers.arxiv_2412_19889.erratum_4_poly_b0_omitted` | `example3_truncated_cauchy` |
| 5 | Section 2, Example 5 (`main.tex:279`) | $G_\lambda$ for $(1 + x^2)^{-1}$ has sign exponent $(2\|\lambda\| + n(n-1))/4$ rather than $(2\|\lambda\| - n(n-1))/4$ | `Papers.arxiv_2412_19889.erratum_5_inv_one_add_sq_coeff_sign`, `Papers.arxiv_2412_19889.erratum_5_inv_one_add_sq_sum_sign` | `example5_collocationCoeff`, `example5_cauchyIdentity` |
| 6 | Section 2, Example 7 (`main.tex:325`, `main.tex:329`) | $G_\lambda$ and series for $\sin(x)$ have sign exponent $(2\|\lambda\| + n(n-3))/4$ rather than $(2\|\lambda\| + n(n+1))/4$ | `Papers.arxiv_2412_19889.erratum_6_sin_coeff_sign`, `Papers.arxiv_2412_19889.erratum_6_sin_sum_sign` | `collocationCoeff_sin_of_mem`, `collocationCoeff_sin`, `example7_sin_identity` |
| 7 | Section 2, Example 8 (`main.tex:342`–`343`) | Formula for $\ln(1 - x)$ requires $l(\lambda) = n$, factor $(-1)^n$, and $\prod_{l=1}^n (\lambda_l + n - l)$ in place of $\prod_{i=1}^{l(\lambda)} \lambda_i$ | `Papers.arxiv_2412_19889.erratum_7_log_coeff_bot`, `Papers.arxiv_2412_19889.erratum_7_log_coeff_one`, `Papers.arxiv_2412_19889.erratum_7_log_coeff_two_one`, `Papers.arxiv_2412_19889.erratum_7_log_sum` | `collocationCoeff_log_one_sub_of_colLen_lt`, `collocationCoeff_log_one_sub_of_colLen_eq`, `example8_log_identity`, `example8_log_identity_of_real_interval` |

1. **Analyticity hypothesis in Theorem 1 (`main.tex:102`, `main.tex:117`, `arXiv:2412.19889v1`)**: Theorem 1 assumes only $g \in C^\infty$ with Maclaurin radius $R$, while line 117 identifies $g(x)$ with its Maclaurin series on $(-R/a_{\max}, R/a_{\max})$. For `Real.expNegInvSq`, all derivatives at $0$ vanish (so $R = \infty$), yet the series sums to $0$ while the collocation ratio at $n = 1, a = (1), x = (1)$ equals $e^{-1} \neq 0$ (`Papers.arxiv_2412_19889.erratum_1_smooth_not_sufficient`). (Line 107 also forms $-R/a_{\max}$, tacitly assuming $a_{\max} > 0$; stating $a_j x_i \in B(0, R)$ avoids dividing by $a_{\max}$.) Repaired in `cauchyTypeIdentity_of_hasFPowerSeriesOnBall`, `cauchyTypeIdentity_of_analyticOn`, and `cauchyTypeIdentity_of_real_interval`.
2. **Sign in the Cauchy determinant identity (`main.tex:198`, `arXiv:2412.19889v1`)**: Under the descending Vandermonde convention $|V_x| = \prod_{1 \le i < j \le n} (x_i - x_j)$ (used in `main.tex:160` and `main.tex:265`), the Cauchy determinant equals $(-1)^{n(n-1)/2} |V_x||V_y| / \prod_{i,j} (x_i - y_j)$. At $n = 2$, $x = (0, 1)$, $y = (2, 3)$ over $\mathbb{Q}$, the determinant is $-1/12$ while the unsigned RHS is $1/12$ (`Papers.arxiv_2412_19889.erratum_2_cauchy_det_sign`). In Equation (2) (`main.tex:194`), a compensating factor $(-1)^{n(n-1)/2}$ arises from pulling $a_i^{-1}$ out of $a_i^{-1} - a_j^{-1}$, so Equation (2) itself holds as written. Repaired in `det_cauchySubMatrix_eq_vandermonde`.
3. **Polynomial degree threshold for vanishing (`main.tex:223`, `arXiv:2412.19889v1`)**: For $g(x) = \sum_{k=0}^m b_k x^k$, vanishing holds for $m + 1 < n$ ($m \le n - 2$), not $m < n$. At $n = 2, m = 1$ with $g(t) = 1 + t$ and $a = x = (0, 1)$, `collocationCoeff 2 g ⊥ = 1 ≠ 0` and `(collocationMatrix g a x).det = 1 ≠ 0` (`Papers.arxiv_2412_19889.erratum_3_poly_degree_lt_n`). Repaired in `example3_collocationMatrix_det_eq_zero_of_deg_add_one_lt` and `example3_deg_add_one_lt_vanish`.
4. **Constant coefficient $b_0 = 1$ in polynomial truncation (`main.tex:225`, `arXiv:2412.19889v1`)**: Setting $b_1 = \dots = b_m = 1$ does not force $B_\lambda = 1$ when $l(\lambda) < n$, since $\lambda_n = 0$ makes the $l = n$ factor equal $b_0$. For $n = 2, m = 2, g(t) = t + t^2$, $B_\bot = b_1 b_0 = 0 \neq 1$ and `collocationCoeff 2 g ⊥ = 0 ≠ C_⊥` (`Papers.arxiv_2412_19889.erratum_4_poly_b0_omitted`). Repaired in `example3_truncated_cauchy` assuming `∀ k ≤ m, b k = 1`.
5. **Sign of $G_\lambda$ for $(1 + x^2)^{-1}$ (`main.tex:279`, `arXiv:2412.19889v1`)**: Since $g^{(2k)}(0) = (-1)^k (2k)!$, for $\lambda \in P_{n,\text{even}}$ with $l(\lambda) \le n$ we have $G_\lambda = (-1)^{(2|\lambda| + n(n-1))/4} C_\lambda$, not $(-1)^{(2|\lambda| - n(n-1))/4} C_\lambda$ (`Papers.arxiv_2412_19889.erratum_5_inv_one_add_sq_coeff_sign`, `Papers.arxiv_2412_19889.erratum_5_inv_one_add_sq_sum_sign`). Equation (7) (`main.tex:283`) holds as stated because $|V_{-a^2}| = (-1)^{n(n-1)/2} |V_{a^2}|$ supplies the compensating sign. Repaired in `example5_collocationCoeff`.
6. **Sign exponent for $\sin(x)$ (`main.tex:325`, `main.tex:329`, `arXiv:2412.19889v1`)**: Since $\sin^{(2k+1)}(0) = (-1)^k$, summing $(\lambda_l + n - l - 1)/2$ gives $(2|\lambda| + n(n-3))/4$ rather than $(2|\lambda| + n(n+1))/4$ (`Papers.arxiv_2412_19889.erratum_6_sin_coeff_sign`, `Papers.arxiv_2412_19889.erratum_6_sin_sum_sign`). Repaired in `collocationCoeff_sin_of_mem`, `collocationCoeff_sin`, and `example7_sin_identity`.
7. **Support, sign, and denominator for $\ln(1 - x)$ (`main.tex:342`–`343`, `arXiv:2412.19889v1`)**: Because $g(0) = \ln(1) = 0$ and $g^{(k)}(0) = -(k-1)!$ for $k \ge 1$, nonzero terms satisfy $l(\lambda) = n$, carry sign $(-1)^n$, and have denominator $\prod_{l=1}^n (\lambda_l + n - l)$ rather than $\prod_{i=1}^{l(\lambda)} \lambda_i$ (`Papers.arxiv_2412_19889.erratum_7_log_coeff_bot`, `Papers.arxiv_2412_19889.erratum_7_log_coeff_one`, `Papers.arxiv_2412_19889.erratum_7_log_coeff_two_one`, `Papers.arxiv_2412_19889.erratum_7_log_sum`). Repaired in `collocationCoeff_log_one_sub_of_colLen_lt`, `collocationCoeff_log_one_sub_of_colLen_eq`, `example8_log_identity`, and `example8_log_identity_of_real_interval`.

## Canonical Shared Carriers Reused

- Young diagrams, beta-numbers, and Schur/alternant polynomials: `YoungDiagram` (`Mathlib.Combinatorics.Young.YoungDiagram`), `YoungDiagram.betaNumber`, `TauCeti.betaDiagram`, `TauCeti.diagramSchurPoly`, `TauCeti.alternant`, and `TauCeti.diagramSchurPoly_mul_alternant`.
- Matrices and determinants: `Matrix.projVandermonde` (`Mathlib.LinearAlgebra.Vandermonde`) and `Matrix.cauchySubMatrix` (`PaperLib.LinearAlgebra.Determinant.Cauchy`).
- Power series and smooth non-analytic counterexample: `HasFPowerSeriesOnBall`, `FormalMultilinearSeries.ofScalars`, `AnalyticOn.hasFPowerSeriesOnSubball`, and `Real.expNegInvSq` (`PaperLib.Analysis.Calculus.DenseDiffeomorphism`).

## Verification

```bash
lake build
lake exe runLinter --no-build
lake exe module-system \
  Papers.arxiv_2412_19889.Defs \
  Papers.arxiv_2412_19889.MainTheorem \
  Papers.arxiv_2412_19889.AlgebraicExamples \
  Papers.arxiv_2412_19889.TranscendentalExamples \
  Papers.arxiv_2412_19889.Errata
```
