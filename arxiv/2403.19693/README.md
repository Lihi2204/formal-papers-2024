# Jordan-Type Inequalities and Stratification

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **Miloš Mićović and Branko Malešević**, *"Jordan-Type Inequalities and Stratification"*, *Axioms* 13(4), 1–25 (2024), 262 (`arXiv:2403.19693v2`).

## Formalization Notes

Source: Miloš Mićović and Branko Malešević, *"Jordan-Type Inequalities and Stratification"*, *Axioms* 13(4), 1–25 (2024), 262 (`arXiv:2403.19693v2`).

### 1. Statement 4(iv) — Right Endpoint $p = p_2 = 2/\pi^2$

- **Source location**: Section 4.1, Statement 4(iv) (`\label{statement_T1}`, `arXiv:2403.19693v2`, `arXiv.TeX` line 1206).
- **Compiled statement**: Asserts that for $p \in (p_1, p_2]$ with $p_1 = (\pi - 2)/\pi^2$ and $p_2 = 2/\pi^2$, each function $\varphi_{p, 1}(x) = \operatorname{sinc} x - \frac{2}{\pi} - p(\pi - 2x)$ has a unique maximum on $(0, \pi/2)$. (In the accompanying proof at `arXiv.TeX` line 1313, the authors analyze the open interval $p \in (p_1, p_2)$.)
- **Note**: At the boundary value $p = p_2 = 2/\pi^2$, the derivative on $(0, \pi/2)$ is
  $$(\varphi_{p_2, 1})'(x) = \frac{x \cos x - \sin x}{x^2} + \frac{4}{\pi^2},$$
  which is strictly decreasing on $(0, \pi/2]$ and vanishes at $x = \pi/2$. Consequently $(\varphi_{p_2, 1})'(x) > 0$ for all $x \in (0, \pi/2)$, so $\varphi_{p_2, 1}$ is strictly increasing on $[0, \pi/2]$ and attains neither a global maximum nor a local maximum on $(0, \pi/2)$. Conversely, at the left boundary $p = p_1 = (\pi - 2)/\pi^2$ (and more generally for every $p \in (0, p_2)$), $\varphi_{p, 1}$ does attain a unique global and local maximum on $(0, \pi/2)$.
- **Formal counterexample**: `Papers.arxiv_2403_19693.statementT1_part_iv_erratum_p2` in `Papers/arxiv_2403_19693/LinearFamily.lean`.
- **Amended statements**: `Papers.arxiv_2403_19693.statementT1_part_iv` ($p \in [p_1, p_2)$) and `Papers.arxiv_2403_19693.statementT1_part_iv_open` ($p \in (0, p_2)$) in `Papers/arxiv_2403_19693/LinearFamily.lean`.

### 2. Table 1, Row 1 — Sign of the Closed-Form Maximum Deviation

- **Source location**: Section 4.2, Table 1, Row 1 (`\label{table_upper_bounds}`, `arXiv:2403.19693v2`, `arXiv.TeX` line 1896).
- **Compiled statement**: Lists the maximum deviation of the upper bound $\frac{2}{\pi} + \frac{2}{\pi^2}(\pi - 2x)$ from $\operatorname{sinc} x$ on $(0, \pi/2)$ as $\frac{\pi - 4}{\pi} = 0.27323\ldots$.
- **Note**: Since $\pi < 4$, the symbolic fraction $\frac{\pi - 4}{\pi} = 1 - \frac{4}{\pi} \approx -0.27323954$ is strictly negative (equal to the signed endpoint value $\varphi_{2/\pi^2, 1}(0)$ rather than $|\varphi_{2/\pi^2, 1}(0)|$). Flipping the sign gives $\frac{4 - \pi}{\pi} = 0.27323954\ldots$, matching the positive decimal value printed in the table.
- **Formal counterexample**: `Papers.arxiv_2403_19693.table1_row1_erratum` in `Papers/arxiv_2403_19693/ApproximationErrors.lean`.
- **Formalized statement**: `Papers.arxiv_2403_19693.table1_row1_maxDeviation` in `Papers/arxiv_2403_19693/ApproximationErrors.lean`.

## Source & Attribution

- **Title**: *Jordan-Type Inequalities and Stratification*
- **Author(s)**: Milos Micovic, Branko Malesevic
- **Copyright**: Copyright © 2024 Milos Micovic, Branko Malesevic (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2403.19693 (`arXiv:2403.19693v2`); DOI: https://doi.org/10.3390/axioms13040262; Axioms 13(4), 1-25 (2024), 262
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers all mathematical definitions, lemmas, statements, remarks, introductory theorems, minimax equioscillation characterizations, and numerical approximation tables in Sections 1–4 of `arXiv:2403.19693v2`:

- **Canonical carriers**: Stated directly on `Real.sinc` (`Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc`, `PaperLib.Analysis.SpecialFunctions.Sinc`) and monotone L'Hôpital quotients (`PaperLib.Analysis.MonotoneRatio.LHopital`) inside `namespace Papers.arxiv_2403_19693`.
- **Certified numerical enclosures**: Every decimal constant and approximation error reported in Statements 1–7 and Tables 1–3 is formally verified from rational Maclaurin and `Real.pi` bounds.

## Section-to-Module Mapping

| Paper Section / Result (`arXiv:2403.19693v2`) | Lean Module | Key Declarations |
|---|---|---|
| Section 1, Theorems 1–6 (Jordan, Qi–Guo, Qi, Deng, Jiang–Yun, Li–Li) | `Papers/arxiv_2403_19693/DoubleJordan.lean` | `theorem_1_0` .. `theorem_1_5_part_2` |
| Section 2, Definitions & Lemma 1 (stratified families, minimax approximants, monotone L'Hôpital rule) | `Papers/arxiv_2403_19693/Defs.lean` | `IncreasinglyStratifiedOn`, `DecreasinglyStratifiedOn`, `supAbsError`, `IsMinimaxApproximantOn`, `strictMonoOn_div_of_tendsto_left` |
| Section 2 / Section 3, Lemmas 2–3 (`\varphi_{p, q}`, `\varphi_{A(q), q}`, `\varphi_{B(q), q}` stratification) | `Papers/arxiv_2403_19693/Defs.lean` | `jordanPhi`, `coeffA`, `coeffB`, `jordanPhiA`, `jordanPhiB`, `jordanPhi_decreasinglyStratified_param`, `jordanPhi_decreasinglyStratified_exp`, `jordanPhiA_decreasinglyStratified`, `jordanPhiB_increasinglyStratified` |
| Section 3.1, Statement 1(i)–(iv) (upper-branch bounds, threshold sharpness, extrema, interior root) | `Papers/arxiv_2403_19693/StatementA.lean` | `q1A`, `q2A`, `statementA_part_i` .. `statementA_part_iv`, `statementA_part_iv_q1`, `statementA_part_iv_q2` |
| Section 3.1, Statement 1(v) (upper-branch equioscillation & minimax approximant) | `Papers/arxiv_2403_19693/UpperBranchMinimax.lean` | `statementA_part_v`, `existsUnique_equioscillation_jordanPhiA`, `existsUnique_minimax_jordanPhiA` |
| Section 3.2, Statement 2(i)–(iv) (lower-branch bounds, threshold sharpness, unique maximum, interior root) | `Papers/arxiv_2403_19693/StatementB.lean` | `q1B`, `q2B`, `gB`, `strictAntiOn_gB`, `statementB_part_i` .. `statementB_part_iv` |
| Section 3.2, Statement 2(v) (lower-branch equioscillation & minimax approximant) | `Papers/arxiv_2403_19693/LowerBranchMinimax.lean` | `statementB_part_v`, `existsUnique_equioscillation_jordanPhiB`, `existsUnique_minimax_jordanPhiB` |
| Section 3.3, Statement 3 & Remarks 7–8 (double Jordan-type inequalities & `[0, \pi/2]` equality characterization) | `Papers/arxiv_2403_19693/DoubleJordan.lean` | `statement3_part_i`, `statement3_part_ii`, `remark7_eq_iff_first`, `remark7_eq_iff_second`, `remark8_specialization_nat` |
| Section 4.1, Statement 4 (`q = 1` linear family & minimax approximant) | `Papers/arxiv_2403_19693/LinearFamily.lean` | `p1T1`, `p2T1`, `jordanPhiT1`, `statementT1_part_i` .. `statementT1_part_v`, `statementT1_part_iv_erratum_p2` |
| Section 4.1, Statement 5 (`q = 2` quadratic family & minimax approximant) | `Papers/arxiv_2403_19693/QuadraticFamily.lean` | `p1T2`, `p2T2`, `jordanPhiT2`, `statementT2_part_i` .. `statementT2_part_v` |
| Section 4.1, Statement 6 (`q = 3` cubic family & minimax approximant) | `Papers/arxiv_2403_19693/CubicFamily.lean` | `p1T3`, `p2T3`, `jordanPhiT3`, `statementT3_part_i` .. `statementT3_part_v` |
| Section 4.1, Statement 7 (`q = 4` quartic family & minimax approximant) | `Papers/arxiv_2403_19693/QuarticFamily.lean` | `p1T4`, `p2T4`, `jordanPhiT4`, `statementT4_part_i` .. `statementT4_part_v` |
| Section 4.2, Coincidence identities & Tables 1–3 (upper/lower/minimax deviations) | `Papers/arxiv_2403_19693/ApproximationErrors.lean` | `bestUpperBound_T2_eq_A`, `bestLowerBound_A_eq_B`, `table1_row1_maxDeviation` .. `table1_row5_maxDeviation`, `table2_row1_maxDeviation` .. `table2_row5_maxDeviation`, `table3_row1_minimax` .. `table3_row6_minimax` |

## Source Notes

Two minor boundary/sign discrepancies in `arXiv:2403.19693v2` (the right endpoint $p = p_2$ in Statement 4(iv) and the sign of $(\pi - 4)/\pi$ in Table 1, Row 1) are documented with formal counterexamples and sharp amended statements in `## Formalization Notes`.
