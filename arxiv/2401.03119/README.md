# Repeatedly Applying the Combinatorial Nullstellensatz for Zero-Sum Grids to Martin Gardner's Minimum No-3-in-a-Line Problem (`arXiv:2401.03119v1`)

Lean 4 formalization of Seunghwan Oh, John R. Schmitt, and Xianzhi Wang, *"Repeatedly applying the Combinatorial Nullstellensatz for Zero-sum Grids to Martin Gardner’s minimum no-3-in-a-line problem"* (`arXiv:2401.03119v1`).

## Formalization Notes

Notes on statement and proof discrepancies encountered while formalizing Seunghwan Oh, John R. Schmitt, and Xianzhi Wang, *"Repeatedly applying the Combinatorial Nullstellensatz for Zero-sum Grids to Martin Gardner’s minimum no-3-in-a-line problem"*, `arXiv:2401.03119v1` (`No3_1mod4Case.tex`).

### 1. Sign of $\sum_{j=1}^{2k} \gamma_j$ in Equation `\label{f2coefficient}` and Row 2 of Matrix $A$ (Section 3, Case 2)

- **Source location**: `No3_1mod4Case.tex` (`arXiv:2401.03119v1`), Section 3, Case 2:
  - unnumbered equation `\label{f2coefficient}` (lines 377–380),
  - entry $(2, 7)$ of the $8 \times 8$ augmented matrix $[A \mid 0]$ and its row-reduced form (lines 539–578), and
  - Equation `\label{eqn:nullA}` (lines 584–588) in the Case 2 proof of Theorem 2 (`\label{theorem:1mod4}`, lines 198–200).
- **Note**: For the horizontal-slope Case 2 polynomial
  $$f_2(x, y) = (y - \beta_0) \prod_{j=1}^{2k} (x - \alpha_j)(y - \beta_j)(x - y - \gamma_j)(x + y - \delta_j),$$
  lines 377–380 deduce the $[x^{4k}y^{4k}]$ coefficient from $f_1(x, y)$ by swapping $x$ and $y$, writing
  $$C^{f_2}(4k, 4k) = (-1)^k \binom{2k}{k} \sum_{j=0}^{2k} (-\beta_j) + (-1)^k \binom{2k-1}{k-1} \sum_{j=1}^{2k} (-\gamma_j) + (-1)^k \binom{2k-1}{k-1} \sum_{j=1}^{2k} (-\delta_j).$$
  Under $(x, y) \mapsto (y, x)$, however, each positive-diagonal factor transforms as $x - y - \gamma_j \mapsto y - x - \gamma_j = -(x - y + \gamma_j)$, negating the $\gamma_j$ intercepts. Directly expanding the $\gamma_j$-erased homogeneous product
  $$x^{2k} y^{2k+1} (x - y)^{2k-1} (x + y)^{2k} = (x^{2k+1} y^{2k+1} + x^{2k} y^{2k+2})(x^2 - y^2)^{2k-1}$$
  at $x^{4k} y^{4k}$ selects $\ell = k$ in the second summand, yielding $(-1)^{k-1}\binom{2k-1}{k} = -(-1)^k\binom{2k-1}{k-1}$ (`Papers.arxiv_2401_03119.coeff_f2_gamma`). Multiplying by $-\gamma_j$ gives $+(-1)^k\binom{2k-1}{k-1}\sum_{j=1}^{2k}\gamma_j$, so entry $(2, 7)$ of $A$ is $-\omega / 2$ rather than $+\omega / 2$.

  Because $(x - y - (\alpha_0 - \beta_0)) = (x - \alpha_0) - (y - \beta_0)$ and $(x + y - (\alpha_0 + \beta_0)) = (x - \alpha_0) + (y - \beta_0)$, the four polynomials satisfy the algebraic identities $f_3 = f_1 - f_2$ and $f_4 = f_1 + f_2$. Consequently, rows 3 and 4 of the true $8 \times 8$ homogeneous system `caseTwoMatrix k *ᵥ x = 0` are linear combinations of rows 1, 2, 5, 6, 7, and 8; the matrix has rank $6$ (rather than $7$) and a $2$-dimensional nullspace
  $$\alpha_0 = -2 S_\alpha,\quad \beta_0 = -2 S_\beta,\quad \gamma_0 = -2(S_\alpha - S_\beta),\quad \delta_0 = -2(S_\alpha + S_\beta),\quad S_\gamma = S_\alpha - S_\beta,\quad S_\delta = S_\alpha + S_\beta,$$
  which is preserved as a subspace by $90^\circ$ counter-clockwise rotation $(S_\alpha, S_\beta) \mapsto (-S_\beta, S_\alpha)$ and therefore does not by itself force $(\alpha_0, \beta_0) = (0, 0)$ for $k \ge 2$.
- **Compiling counterexamples**:
  - `Papers.arxiv_2401_03119.exists_counterexample_paper_f2_coeff` (`CaseTwoLinearSystem.lean`): explicit $k = 1$ intercepts over $\mathbb{Q}$ (`β₀ = 0, α = ![1, -1], β = ![1, -1], γ = ![1, 0], δ = ![0, -1]`) where the actual $[x^4 y^4]$ coefficient of $f_2$ disagrees with equation `\label{f2coefficient}`.
  - `Papers.arxiv_2401_03119.cexPlacement9_counterexample` (`CaseTwoLinearSystem.lean`): the $9$-queen placement
    `cexPlacement9 = {(-4, 4), (-1, -1), (-1, 0), (0, -2), (0, 1), (1, -2), (1, 1), (2, -1), (2, 0)}`
    on `centeredBoard 4` ($9 \times 9$, $k = 2$) has `NoThreeInALine`, unique lonely queen `(-4, 4) ≠ (0, 0)`, $4$ defined lines in each of the four slopes, vanishing $[x^8 y^8]$ coefficients on all four Case 2 polynomials $f_1, f_2, f_3, f_4$ as well as on all four Case 2 polynomials of its $90^\circ$ rotation `cexPlacement9.image rot90`, and satisfies `caseTwoMatrix 2 *ᵥ caseTwoVec ℚ cexPlacement9 (-4, 4) = 0` while `paperCaseTwoMatrix 2 *ᵥ caseTwoVec ℚ cexPlacement9 (-4, 4) ≠ 0`.
- **Formalized repairs**:
  - `Papers.arxiv_2401_03119.coeff_caseTwoPoly_horizontal`, `caseTwoMatrix_mulVec_eq_zero`, and `caseTwoMatrix_mulVec_eq_zero_iff` prove the exact $[x^{4k}y^{4k}]$ coefficient of $f_2$ and the rank-$6$ nullspace of `caseTwoMatrix k`, yielding unconditional vanishing of the total queen-coordinate sum (`caseTwo_sum_fst_eq_zero`, `caseTwo_sum_snd_eq_zero`) and Equation `\label{eqn:nullA}` whenever `q₀ = (0, 0)` (`caseTwo_sum_intercept_eq_zero_of_lonely_zero`).
  - `Papers.arxiv_2401_03119.minNoThreeInALine_five_eq_six` (`theorem_oneModFour_five`) proves Theorem 2 unconditionally at $n = 5$ ($k = 1$, where Case 2 is vacuous by `five_le_card_nonLonely_of_all_slopes`), and `four_mul_add_two_le_card_centeredBoard` / `one_mod_four_card_ge_add_one` prove the sharp $n + 1$ lower bound for all $n \equiv 1 \pmod 4$ ($n \ge 5$) whenever any unique lonely queen lies at the center or outside `uncovPerimeter`.

### 2. Octant Coordinate Bound and Diagonal-Collision Condition for Nested Octagons (Section 4.1)

- **Source location**: `No3_1mod4Case.tex` (`arXiv:2401.03119v1`), Section 4.1, line 644.
- **Note**: For $n = 8k + 1$ on $\overline{B}_n = [-4k, 4k]^2$, line 644 specifies $k$ seed squares $(x_1, y_1), \ldots, (x_k, y_k)$ satisfying $0 < x_i, y_i \le 2k$, $y_i / x_i < 1$, pairwise distinctness of $x_1, y_1, \ldots, x_k, y_k$, and $y_i / x_i \neq y_j / x_j$ for $i \neq j$, before citing the $n = 9$ ($k = 1$) example `(4, 1)` as one of six possible placements.
  1. On $\overline{B}_{8k+1} = [-4k, 4k]^2$, the intended octant upper bound is $4k$ rather than $2k$ (for $k = 1$, $0 < y < x \le 2$ admits only `(2, 1)`, whereas $0 < y < x \le 4$ admits the $\binom{4}{2} = 6$ seeds including `(4, 1)`, verified in `card_validOctagonSeeds9`).
  2. For $k \ge 2$, distinct ratios $y_i / x_i \neq y_j / x_j$ do not prevent diagonal or antidiagonal collisions between distinct $D_4$ orbits: when $x_i + y_i = x_j + y_j$ (or $x_i - y_i = x_j - y_j$, or $x_i + y_i = x_j - y_j$), the two octagons share a slope-$\pm 1$ line containing four queens.
- **Compiling counterexample**: `Papers.arxiv_2401_03119.not_noThreeInALine_octagon_seed32_41` (`MainTheorem.lean`): for $k = 2$ ($n = 17$), the two seeds `(3, 2)` and `(4, 1)` satisfy $0 < y_i < x_i \le 2k = 4$, pairwise distinctness of `{3, 2, 4, 1}`, and $2 / 3 \neq 1 / 4$, yet `octagonPlacement {(3, 2), (4, 1)}` places the four queens `(1, 4), (2, 3), (3, 2), (4, 1)` on the antidiagonal $x + y = 5$, violating `NoThreeInALine`.
- **Formalization**: `Papers.arxiv_2401_03119.ValidOctagonSeeds` and `octagonPlacement_in_nullspace` (`MainTheorem.lean`) replace the upper bound by $4k$ and require pairwise distinctness of `{x_i - y_i, x_i + y_i}` across distinct seeds, proving `NoThreeInALine`, `lonelyQueensFinset = {(0, 0)}`, $4k$ defined lines per slope, and `caseTwoVec = 0` for all $k \ge 1$ (instantiated at $k = 1$ in `fig3Placement_properties` and at $k = 2$ on seeds `{(4, 1), (8, 2)}` in `exists_octagonPlacement_two_seeds_in_nullspace`). *(Minor caption note: the caption of Figure 3 at line 595 writes "10 queens", whereas `LQ0,0on9by9first.tex` and Section 4.1 line 644 place $8(1) + 1 = 9$ queens.)*

## Source & Attribution

- **Title**: *Repeatedly applying the Combinatorial Nullstellensatz for Zero-sum Grids to Martin Gardner’s minimum no-3-in-a-line problem*
- **Author(s)**: Seunghwan Oh, John R. Schmitt, Xianzhi Wang
- **Copyright**: Copyright © 2025 Seunghwan Oh, John R. Schmitt, Xianzhi Wang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2401.03119 (`arXiv:2401.03119v1`); DOI: https://doi.org/10.1016/j.ejc.2024.104095; *European Journal of Combinatorics* (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Shared mathematical foundations**: Chessboard carriers (`squareBoard`, `queenAdj`, `queenGraph`, `queenGraphTranslateIso`, `boardCol`, `boardRow`, `boardDiag`, `boardAntidiag`) are imported from `PaperLib.Combinatorics.Chessboard.{Basic,QueenLines}`; Alon's Combinatorial Nullstellensatz is imported from `Mathlib.Combinatorics.Nullstellensatz`; and Nica's Zero-Sum Grid Combinatorial Nullstellensatz (`MvPolynomial.IsZeroSumSubset`, `MvPolynomial.combinatorial_nullstellensatz_zeroSum`, `MvPolynomial.coeff_eq_zero_of_eval_zero_Icc_neg`) is imported from `PaperLib.Combinatorics.Nullstellensatz.ZeroSumGrid`.
- **Statement and proof repairs (`## Formalization Notes`)**:
  1. In Section 3, Case 2 (`No3_1mod4Case.tex`, equation `\label{f2coefficient}` and row 2 of matrix $A$), reflecting $f_1(x, y)$ across $y = x$ flips the sign of the positive-diagonal factors $x - y - \gamma_j$, so the true $[x^{4k}y^{4k}]$ coefficient of $f_2$ carries $+(-1)^k\binom{2k-1}{k-1}\sum_{j=1}^{2k}\gamma_j$ rather than $-(-1)^k\binom{2k-1}{k-1}\sum_{j=1}^{2k}\gamma_j$. Because $f_3 = f_1 - f_2$ and $f_4 = f_1 + f_2$, the repaired $8 \times 8$ linear system `caseTwoMatrix k *ᵥ x = 0` has rank $6$ and a $90^\circ$-rotation-invariant $2$-dimensional nullspace (`cexPlacement9_counterexample`), which unconditionally yields $\sum_{q \in Q} q = (0, 0)$ (`caseTwo_sum_fst_eq_zero`, `caseTwo_sum_snd_eq_zero`) and equal uncovered spans $b - a = b' - a' \ge 2k$ (`caseTwo_uncov_span_eq`), and yields equation `\label{eqn:nullA}` whenever the lonely queen is at `(0, 0)`. Consequently:
     - Theorem 1 (`\label{theorem:CPSW14}`, `cooper_pikhurko_schmitt_warrington`) is proved unconditionally for all $n \ge 1$;
     - Theorem 2 is proved unconditionally at $n = 5$ (`minNoThreeInALine_five_eq_six : minNoThreeInALine 5 = 6` and `theorem_oneModFour_five`) and unconditionally for all $n \equiv 1 \pmod 4$ ($n \ge 5$) on placements with `|lonelyQueensFinset Q| ≠ 1` (`one_mod_four_card_ge_add_one_of_lonely_ne_one`), and is proved in sharp placement-level form (`four_mul_add_two_le_card_centeredBoard` and `one_mod_four_card_ge_add_one`) whenever any unique lonely queen lies at the board center or outside `uncovPerimeter`.
  2. In Section 4.1 (line 644), the nested-octagon construction on $n = 8m + 1$ requires octant bound $0 < y_i < x_i \le 4m$ and pairwise distinctness of $\{x_i - y_i, x_i + y_i\}$ across seeds to prevent diagonal collisions (`not_noThreeInALine_octagon_seed32_41`, repaired in `octagonPlacement_in_nullspace`).
- **Computational background boundary**: Table 1 (`\label{table:1}`, summarizing known exact values of $m_3(n)$ for $1 \le n \le 27$ from OEIS `A219760` via integer linear programming and SAT solvers) is cited background data rather than a theorem of `arXiv:2401.03119v1`; the formalization verifies $m_3(0) = 0$, $m_3(1) = 1$, $m_3(5) = 6$, and $m_3(9) \le 10$ along with all four compiled chessboard/TikZ figures (`10on9by9.tex`, `lonelyQueen5by5.tex`, `LQ0,0on9by9first.tex`, `updated_tikz_image.tex`).

## Module Map

| Module | Contents |
|:--- |:--- |
| `Papers/arxiv_2401_03119/Defs.lean` | Centered boards (`centeredBoard`, `centeredSquareBoard`), `QueenSlope`, `QueenLine`, `NoThreeInALine`, `IsDefinedLine`, `definedLinesFinset`, `IsLonelyQueen`, `IsGoodPlacement`, and double-counting / fiber intercept-sum identities (Section 2). |
| `Papers/arxiv_2401_03119/Symmetries.lean` | `minNoThreeInALine` ($m_3(n)$), translation / $90^\circ$-rotation / transposition functoriality, odd-board centered reduction, $m_3(0) = 0$, $m_3(1) = 1$, Figure 1 (`fig1Placement`), Figure 2 (`fig2Placement`), and $m_3(5) \le 6$ (`goodPlacement5Card6`). |
| `Papers/arxiv_2401_03119/LinearFactors.lean` | `boardCoord`, `QueenSlope.homogPoly`, `QueenLine.poly`, top-degree and subleading product coefficient extraction, and exact binomial evaluations for Case 1, Case 2, Theorem 1, and Section 4.2. |
| `Papers/arxiv_2401_03119/CaseOneAndCPSW.lean` | Alon's Combinatorial Nullstellensatz (`alon_combinatorial_nullstellensatz`), Nica's Zero-Sum Grid Nullstellensatz (`nica_combinatorial_nullstellensatz_zeroSum`), line padding (`exists_padded_queenLines`), Theorem 1 (`cooper_pikhurko_schmitt_warrington`), Section 3 Case 1 (`caseOne_not_isGoodPlacement`), unconditional $m_3(5) = 6$ (`minNoThreeInALine_five_eq_six`), and Section 4.2 $n = 4k + 3$ bounds and barrier. |
| `Papers/arxiv_2401_03119/CaseTwoLinearSystem.lean` | `IsCaseTwoConfig`, `caseTwoPoly`, `[x^(4k) y^(4k)]` coefficient formulas and Nica vanishing, geometric equations `\label{lonelylocation1}`–`\label{eqn:slopesplus1B}`, `caseTwoMatrix` vs `paperCaseTwoMatrix`, unconditional coordinate-sum vanishing, and counterexamples (`exists_counterexample_paper_f2_coeff`, `cexPlacement9_counterexample`). |
| `Papers/arxiv_2401_03119/Perimeter.lean` | `uncovCols`, `uncovRows`, `uncoveredBoard` ($U$), `uncovPerimeter` (Figure 4), unconditional span equality `caseTwo_uncov_span_eq` ($b - a = b' - a'$), and perimeter diagonal parity contradiction (`caseTwo_not_isGoodPlacement_of_notMem_uncovPerimeter`, `caseTwo_perimeter_contradiction`). |
| `Papers/arxiv_2401_03119/MainTheorem.lean` | Amended Theorem 2 (`four_mul_add_two_le_card_centeredBoard`, `one_mod_four_card_ge_add_one`, and specializations), Section 4.1 nested octagons (`octagonPlacement_in_nullspace`), Figure 3 (`fig3Placement_properties`), and $9 \times 9$ / $17 \times 17$ non-vacuity and sharpness witnesses. |
